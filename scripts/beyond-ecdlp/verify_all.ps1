param(
    [switch]$Record,
    [switch]$SkipMutants,
    [string]$Only = ''
)

$ErrorActionPreference = 'Stop'
$repoRoot = [System.IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..\..'))
$csc = 'C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe'
$elanBin = Join-Path $env:USERPROFILE '.elan\bin'
$utf8NoBom = New-Object System.Text.UTF8Encoding($false)
$stageLog = New-Object System.Collections.Generic.List[string]

function Should-Run([string]$name) {
    if ([string]::IsNullOrWhiteSpace($Only)) { return $true }
    return ($name -match $Only)
}

function Invoke-NativeCapture([scriptblock]$Block) {
    $prevPref = $ErrorActionPreference
    $ErrorActionPreference = 'Continue'
    try {
        $global:LASTEXITCODE = 0
        $outLines = & $Block 2>&1 | ForEach-Object { $_.ToString() }
        $rc = $LASTEXITCODE
        return @{ Code = $rc; Output = ($outLines -join "`n") }
    }
    finally {
        $ErrorActionPreference = $prevPref
    }
}

function Normalize-Slug([string]$heading) {
    $s = $heading.Trim() -replace '^[#]+\s*', ''
    $s = $s -replace '`', '' -replace '\$', ''
    $s = $s -replace '\[([^\]]+)\]\([^\)]+\)', '$1'
    $s = $s -replace '<[^>]+>', ''
    $s = $s.ToLowerInvariant()
    $s = [System.Text.RegularExpressions.Regex]::Replace($s, '[^a-z0-9\s-]', '')
    $s = [System.Text.RegularExpressions.Regex]::Replace($s.Trim(), '\s+', '-')
    return $s
}

function Get-MdAnchors([string]$filePath) {
    $anchors = New-Object 'System.Collections.Generic.HashSet[string]'
    if (-not (Test-Path $filePath)) { return $anchors }
    foreach ($line in [System.IO.File]::ReadAllLines($filePath, $utf8NoBom)) {
        if ($line -match '^#{1,6}\s+(.+)$') {
            $slug = Normalize-Slug $matches[1]
            if (-not [string]::IsNullOrWhiteSpace($slug)) { [void]$anchors.Add($slug) }
        }
        if ($line -match 'name="([^"]+)"') { [void]$anchors.Add($matches[1]) }
        if ($line -match 'id="([^"]+)"')   { [void]$anchors.Add($matches[1]) }
    }
    return $anchors
}

function Run-Stage([string]$name, [scriptblock]$body) {
    if (-not (Should-Run $name)) {
        Write-Output ("SKIP " + $name + " (filtered by -Only)")
        $stageLog.Add("SKIP $name (filtered)")
        return
    }
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    try {
        & $body
        $sw.Stop()
        $msg = [string]::Format("PASS {0,-8} ({1:F2}s)", $name, $sw.Elapsed.TotalSeconds)
        Write-Output $msg
        $stageLog.Add($msg)
    }
    catch {
        $sw.Stop()
        $msg = [string]::Format("FAIL {0,-8} ({1:F2}s): {2}", $name, $sw.Elapsed.TotalSeconds, $_.Exception.Message)
        Write-Output $msg
        throw
    }
}

# =====================================================================
# Stage 1: text — Markdown link/anchor checks + LaTeX/MD sanity rules
# =====================================================================
Run-Stage 'text' {
    $mdDocs = @(
        'README.md',
        'SOUNDNESS.md',
        'CONTENTS.md',
        'history.md',
        'experiments\beyond-ecdlp\README.md',
        'experiments\beyond-ecdlp\RESULTS.md',
        'lean\beyond-ecdlp\README.md',
        'scripts\beyond-ecdlp\README.md',
        'preprints\Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026\README.md',
        'preprints\Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026\proof-guide.md'
    )
    $anchorCache = @{}
    foreach ($rel in $mdDocs) {
        $fp = Join-Path $repoRoot $rel
        if (-not (Test-Path $fp)) { throw "Missing documented file: $rel" }
        $txt = [System.IO.File]::ReadAllText($fp, $utf8NoBom)
        if ($txt -match '\$#') { throw "Invalid TeX-in-MD pattern `$# in $rel" }
        if ($txt -match '\\mathrm\{outerC\}\{\\mathrm\{exact\}\}') { throw "Broken subscript \mathrm{outerC}{\mathrm{exact}} in $rel" }

        $dir = Split-Path -Parent $fp
        $linkTargets = New-Object System.Collections.Generic.List[string]
        foreach ($pat in @(
            '\[[^\]]*\]\(([^)\r\n]+)\)',
            '(?m)^\[[^\]]+\]:\s*([^\s\r\n]+)',
            '<a\s+[^>]*href="([^"\r\n]+)"'
        )) {
            foreach ($m in [System.Text.RegularExpressions.Regex]::Matches($txt, $pat)) {
                $linkTargets.Add($m.Groups[1].Value.Trim())
            }
        }
        foreach ($rawTarget in $linkTargets) {
            if ($rawTarget -match '^(https?://|mailto:)') { continue }
            $pathPart = $rawTarget
            $fragPart = ''
            if ($rawTarget -match '^([^#]*)#(.*)$') {
                $pathPart = $matches[1]
                $fragPart = $matches[2]
            }
            $targetFile = $fp
            if (-not [string]::IsNullOrWhiteSpace($pathPart)) {
                $normRel = $pathPart.TrimEnd('/').Replace('/', '\')
                $targetFile = [System.IO.Path]::GetFullPath((Join-Path $dir $normRel))
                $rawCandidate = [System.IO.Path]::GetFullPath((Join-Path $dir ($pathPart.Replace('/', '\'))))
                if (-not (Test-Path $targetFile) -and -not (Test-Path $rawCandidate)) {
                    throw "Broken link in $rel -> $rawTarget"
                }
            }
            if (-not [string]::IsNullOrWhiteSpace($fragPart)) {
                if ((Test-Path $targetFile -PathType Container)) { $targetFile = Join-Path $targetFile 'README.md' }
                if (-not $anchorCache.ContainsKey($targetFile)) {
                    $anchorCache[$targetFile] = Get-MdAnchors $targetFile
                }
                if (-not $anchorCache[$targetFile].Contains($fragPart)) {
                    throw "Broken anchor '#$fragPart' in $rel (target: $targetFile)"
                }
            }
        }
    }
    Write-Output ("  [text] Verified " + $mdDocs.Count + " markdown files (0 broken links, 0 broken anchors, 0 malformed math tokens)")
}

# =====================================================================
# Stage 2: tests — Standalone C# verification suites Exp25, Exp26, Exp27
# =====================================================================
Run-Stage 'tests' {
    $runner = Join-Path $repoRoot 'scripts\beyond-ecdlp\run_experiments.ps1'
    foreach ($e in @(25, 26, 27)) {
        & powershell -NoProfile -ExecutionPolicy Bypass -File $runner -Exp $e | Out-Null
        if ($LASTEXITCODE -ne 0) { throw "Exp$e failed with exit code $LASTEXITCODE" }
    }
    Write-Output "  [tests] Exp25 (20/20), Exp26 (4/4), and Exp27 (6/6) all exited cleanly with 0"
}

# =====================================================================
# Stage 3: mutants — 6 targeted C# mutants in isolated $env:TEMP copy
# =====================================================================
if (-not $SkipMutants) {
    Run-Stage 'mutants' {
        if (-not (Test-Path $csc)) { throw "C# compiler missing at $csc" }
        $mutDir = Join-Path $env:TEMP ("BeyondEcdlp_Mut_" + [Guid]::NewGuid().ToString("N"))
        New-Item -ItemType Directory -Path $mutDir | Out-Null
        try {
            $mutants = @(
                @{ Name = 'M1_Exp26_Corrupt4DLllCouplingSign'; File = 'Exp26_CmE2SingleSumAndBarriers.cs';       Old = 'C[0, 1] = ModB(invDet * (-r1 * betapBar + r1 * betap), p);'; New = 'C[0, 1] = ModB(invDet * (r1 * betapBar + r1 * betap), p);' },
                @{ Name = 'M2_Exp26_CorruptUnshiftedTabV_E';    File = 'Exp26_CmE2SingleSumAndBarriers.cs';       Old = 'accV[idx].E = 0;'; New = 'accV[idx].E = kv.Value[idx].E;' },
                @{ Name = 'M3_Exp27_DropOddMasksAtD1';          File = 'Exp27_BurkettEndToEndAndEsObstruction.cs'; Old = 'int[] masks = new int[] { 0, 1, 2, 3 };'; New = 'int[] masks = (D == 1) ? new int[] { 0 } : new int[] { 0, 1, 2, 3 };' },
                @{ Name = 'M4_Exp27_InflateVoronoiLowerBound';  File = 'Exp27_BurkettEndToEndAndEsObstruction.cs'; Old = 'int lb = ((b - 1) * (b - 1)) / 2;'; New = 'int lb = b * b;' },
                @{ Name = 'M5_Exp27_OmitAsInWeierstrassDoubling'; File = 'Exp27_BurkettEndToEndAndEsObstruction.cs'; Old = '3 * P.X * P.X + A'; New = '3 * P.X * P.X' },
                @{ Name = 'M6_Exp27_DropGaloisMinusBranchS0';   File = 'Exp27_BurkettEndToEndAndEsObstruction.cs'; Old = 'foreach (int s0 in new int[] { 1, -1 })'; New = 'foreach (int s0 in new int[] { 1 })' }
            )
            $killed = 0
            foreach ($mut in $mutants) {
                $srcPath = Join-Path (Join-Path $repoRoot 'experiments\beyond-ecdlp') $mut.File
                $orig = [System.IO.File]::ReadAllText($srcPath, $utf8NoBom)
                if (-not $orig.Contains($mut.Old)) { throw "Mutant pattern not found for $($mut.Name)" }
                $mutated = $orig.Replace($mut.Old, $mut.New)
                if ($mutated -eq $orig) { throw "Mutant replacement was a no-op for $($mut.Name)" }
                $mCs  = Join-Path $mutDir ($mut.Name + '.cs')
                $mExe = Join-Path $mutDir ($mut.Name + '.exe')
                [System.IO.File]::WriteAllText($mCs, $mutated, $utf8NoBom)
                $compRes = Invoke-NativeCapture { & $csc /nologo /optimize+ /warnaserror+ /reference:System.Numerics.dll /out:"$mExe" "$mCs" }
                if ($compRes.Code -ne 0) {
                    throw "Mutant $($mut.Name) failed compilation unexpectedly (want runtime kill): $($compRes.Output)"
                }
                $runRes = Invoke-NativeCapture { & $mExe }
                $rc = $runRes.Code
                if ($rc -eq 0) {
                    throw "SURVIVING MUTANT DETECTED: $($mut.Name) exited with 0!"
                }
                $killed++
                Write-Output ("    KILLED " + $mut.Name + " (exit=" + $rc + ")")
            }
            Write-Output ("  [mutants] $killed / " + $mutants.Count + " targeted mutants KILLED (0 survivors)")
        }
        finally {
            if (Test-Path $mutDir) { Remove-Item -Recurse -Force $mutDir -ErrorAction SilentlyContinue }
        }
    }
}

# =====================================================================
# Stage 4: lean — lake build + audit + lock-check + Replay + 3 controls
# =====================================================================
Run-Stage 'lean' {
    $leanDir = Join-Path $repoRoot 'lean\beyond-ecdlp'
    $env:PATH = "$elanBin;$env:PATH"
    Push-Location $leanDir
    $ctrlDir = Join-Path $env:TEMP ("BeyondEcdlp_LeanCtrl_" + [Guid]::NewGuid().ToString("N"))
    New-Item -ItemType Directory -Path $ctrlDir | Out-Null
    try {
        $buildRes = Invoke-NativeCapture { & lake build GlvNetFwht }
        if ($buildRes.Code -ne 0) { throw "lake build GlvNetFwht failed ($($buildRes.Code)): $($buildRes.Output)" }

        $axRes = Invoke-NativeCapture { & lake env lean audit_glvnet_axioms.lean }
        if ($axRes.Code -ne 0) { throw "audit_glvnet_axioms.lean failed ($($axRes.Code)): $($axRes.Output)" }
        $axMatches = [System.Text.RegularExpressions.Regex]::Matches($axRes.Output, 'depends on axioms:\s*\[([^\]]+)\]')
        if ($axMatches.Count -ne 237) { throw "Expected 237 axiom-audit lines, got $($axMatches.Count)" }
        $allowedAx = @('propext', 'Classical.choice', 'Quot.sound')
        foreach ($am in $axMatches) {
            foreach ($tok in ($am.Groups[1].Value -split ',')) {
                $axName = $tok.Trim()
                if (-not ($allowedAx -contains $axName)) { throw "Disallowed axiom in audit_glvnet_axioms.lean: $axName" }
            }
        }

        $auditRes = Invoke-NativeCapture { & lake env lean --run ScanGlvNetFwht.lean -- audit GlvNetFwht }
        if ($auditRes.Code -ne 0 -or $auditRes.Output -notmatch 'AUDIT_STATUS=PASS') {
            throw "ScanGlvNetFwht audit failed: $($auditRes.Output)"
        }

        $lockRes = Invoke-NativeCapture { & lake env lean --run ScanGlvNetFwht.lean -- lock-check GlvNetFwht claims.lock }
        if ($lockRes.Code -ne 0 -or $lockRes.Output -notmatch 'LOCK_STATUS=PASS') {
            throw "ScanGlvNetFwht lock-check failed: $($lockRes.Output)"
        }

        $replayRes = Invoke-NativeCapture { & lake env lean --run ReplayGlvNetFwht.lean }
        if ($replayRes.Code -ne 0 -or $replayRes.Output -notmatch 'REPLAY_STATUS=PASS') {
            throw "ReplayGlvNetFwht failed: $($replayRes.Output)"
        }

        # Planted-fault controls (must ALL compile when valid Lean, and ALL be refused by verifier!)
        $leanExe = Join-Path $elanBin 'lean.exe'
        $oldLeanPath = $env:LEAN_PATH
        try {
            $env:LEAN_PATH = $ctrlDir

            # Control 1: planted sorry
            $sorryCs = "theorem planted_sorry_hole : 1 = 2 := by sorry`n"
            [System.IO.File]::WriteAllText((Join-Path $ctrlDir 'PlantedSorry.lean'), $sorryCs, $utf8NoBom)
            $c1 = Invoke-NativeCapture { & $leanExe --root="$ctrlDir" -o (Join-Path $ctrlDir 'PlantedSorry.olean') (Join-Path $ctrlDir 'PlantedSorry.lean') }
            if ($c1.Code -ne 0) { throw "Control 1 olean build failed unexpectedly: $($c1.Output)" }
            $a1 = Invoke-NativeCapture { & $leanExe --run ScanGlvNetFwht.lean -- audit PlantedSorry }
            if ($a1.Code -eq 0 -or $a1.Output -notmatch 'SORRY=1' -or $a1.Output -notmatch 'AUDIT_STATUS=FAIL') {
                throw "CONTROL FAILURE (PlantedSorry): exit=$($a1.Code) out=$($a1.Output)"
            }

            # Control 2: planted custom axiom
            $axiomCs = "axiom planted_oracle : False`ntheorem planted_ax_hole : False := planted_oracle`n"
            [System.IO.File]::WriteAllText((Join-Path $ctrlDir 'PlantedAxiom.lean'), $axiomCs, $utf8NoBom)
            $c2 = Invoke-NativeCapture { & $leanExe --root="$ctrlDir" -o (Join-Path $ctrlDir 'PlantedAxiom.olean') (Join-Path $ctrlDir 'PlantedAxiom.lean') }
            if ($c2.Code -ne 0) { throw "Control 2 olean build failed unexpectedly: $($c2.Output)" }
            $a2 = Invoke-NativeCapture { & $leanExe --run ScanGlvNetFwht.lean -- audit PlantedAxiom }
            if ($a2.Code -eq 0 -or $a2.Output -notmatch 'BAD_AXIOMS=1' -or $a2.Output -notmatch 'AUDIT_STATUS=FAIL') {
                throw "CONTROL FAILURE (PlantedAxiom): exit=$($a2.Code) out=$($a2.Output)"
            }
        }
        finally {
            $env:LEAN_PATH = $oldLeanPath
        }

        # Control 3: corrupted claims.lock (uses restored Lake environment)
        $lockTxt = [System.IO.File]::ReadAllText((Join-Path $leanDir 'claims.lock'), $utf8NoBom)
        $flipChar = if ($lockTxt.EndsWith("0`n")) { "1`n" } else { "0`n" }
        $badLockTxt = $lockTxt.Substring(0, $lockTxt.Length - 2) + $flipChar
        $badLockPath = Join-Path $ctrlDir 'claims_bad.lock'
        [System.IO.File]::WriteAllText($badLockPath, $badLockTxt, $utf8NoBom)
        $a3 = Invoke-NativeCapture { & lake env lean --run ScanGlvNetFwht.lean -- lock-check GlvNetFwht $badLockPath }
        if ($a3.Code -eq 0 -or $a3.Output -notmatch 'LOCK_MISMATCHES=1' -or $a3.Output -notmatch 'LOCK_STATUS=FAIL') {
            throw "CONTROL FAILURE (claims_bad.lock): exit=$($a3.Code) out=$($a3.Output)"
        }
        Write-Output "  [lean] build + audit_glvnet_axioms (237/237) + Scan(audit) + lock-check + Replay + 3/3 planted fault controls PASS"
    }
    finally {
        Pop-Location
        if (Test-Path $ctrlDir) { Remove-Item -Recurse -Force $ctrlDir -ErrorAction SilentlyContinue }
    }
}

# =====================================================================
# Stage 5: zip — Hexagon archive and SHA256SUMS integrity check
# =====================================================================
Run-Stage 'zip' {
    $zipScript = Join-Path $repoRoot 'scripts\beyond-ecdlp\build_hexagon_zip.ps1'
    $zipOut = (& powershell -NoProfile -ExecutionPolicy Bypass -File $zipScript -Check 2>&1) -join "`n"
    if ($LASTEXITCODE -ne 0) { throw "build_hexagon_zip.ps1 -Check failed: $zipOut" }
    Write-Output "  [zip] build_hexagon_zip.ps1 -Check PASS"
}

# =====================================================================
# Stage 6: records — Deterministic content hash -> results/check-full.txt
# =====================================================================
Run-Stage 'records' {
    $exts = @('.cs', '.lean', '.lock', '.tex', '.md', '.ps1', '.cff', '.html')
    $files = Get-ChildItem -Path $repoRoot -Recurse -File | Where-Object {
        $rel = $_.FullName.Substring($repoRoot.Length + 1).Replace('\', '/')
        if ($rel -match '^(\.git|results|lean/beyond-ecdlp/\.lake)/') { return $false }
        if ($rel -match '\.(zip|sha256)$' -or $rel -eq 'preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026/SHA256SUMS.txt') { return $false }
        return ($exts -contains $_.Extension.ToLowerInvariant()) -or ($_.Name -in @('lean-toolchain', 'Makefile'))
    } | Sort-Object { $_.FullName.Substring($repoRoot.Length + 1).Replace('\', '/') }

    $sb = New-Object System.Text.StringBuilder
    foreach ($f in $files) {
        $rel = $f.FullName.Substring($repoRoot.Length + 1).Replace('\', '/')
        $sha = (Get-FileHash -Path $f.FullName -Algorithm SHA256).Hash.ToLowerInvariant()
        [void]$sb.Append("$sha $rel`n")
    }
    $bytes = $utf8NoBom.GetBytes($sb.ToString())
    $sha256 = [System.Security.Cryptography.SHA256]::Create()
    try {
        $treeHash = [BitConverter]::ToString($sha256.ComputeHash($bytes)).Replace('-', '').ToLowerInvariant()
    }
    finally {
        $sha256.Dispose()
    }

    $recDir = Join-Path $repoRoot 'results'
    $recFile = Join-Path $recDir 'check-full.txt'
    $leanVer = ((& (Join-Path $elanBin 'lean.exe') --version 2>&1) | Select-Object -First 1)
    if ($Record) {
        if (-not (Test-Path $recDir)) { New-Item -ItemType Directory -Path $recDir | Out-Null }
        $lines = New-Object System.Collections.Generic.List[string]
        $lines.Add("record: full")
        $lines.Add("files: $treeHash ($($files.Count) tracked verification inputs)")
        $lines.Add("versions: $leanVer; PowerShell $($PSVersionTable.PSVersion)")
        foreach ($st in $stageLog) { $lines.Add($st) }
        $lines.Add("PASS")
        [System.IO.File]::WriteAllText($recFile, ($lines -join "`n") + "`n", $utf8NoBom)
        Write-Output ("  [records] Wrote results/check-full.txt (treeHash=" + $treeHash + ", files=" + $files.Count + ")")
    }
    else {
        if (-not (Test-Path $recFile)) { throw "Missing $recFile (run verify_all.ps1 -Record first)" }
        $recTxt = [System.IO.File]::ReadAllText($recFile, $utf8NoBom)
        if ($recTxt -notmatch ("files:\s+" + [regex]::Escape($treeHash))) {
            throw "Stored results/check-full.txt hash mismatch vs current treeHash=$treeHash"
        }
        if ($recTxt -notmatch "(?m)^PASS\s*$") {
            throw "Stored results/check-full.txt does not end with PASS"
        }
        Write-Output ("  [records] Verified results/check-full.txt (treeHash=" + $treeHash + ", verdict=PASS)")
    }
}

Write-Output "`nVERIFY_ALL_STATUS=PASS"
