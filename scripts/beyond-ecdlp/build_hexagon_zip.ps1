param(
    [switch]$Check
)

$ErrorActionPreference = 'Stop'
Add-Type -AssemblyName System.IO.Compression
Add-Type -AssemblyName System.IO.Compression.FileSystem

$repoRoot = [System.IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..\..'))
$pre = Join-Path $repoRoot 'preprints\Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026'
$buildDir = Join-Path $pre 'build'
$zipPath = Join-Path $pre 'hexagon-source.zip'
$zipShaPath = Join-Path $pre 'hexagon-source.sha256'
$sumsPath = Join-Path $pre 'SHA256SUMS.txt'
$utf8NoBom = New-Object System.Text.UTF8Encoding($false)

$expectedTex = @(
    'abstract.tex',
    'barriers.tex',
    'gaussian.tex',
    'genus23.tex',
    'glv.tex',
    'introduction.tex',
    'main.tex',
    'references.tex',
    'scope.tex'
)

function Get-Sha256Hex([string]$filePath) {
    return (Get-FileHash -Path $filePath -Algorithm SHA256).Hash.ToLowerInvariant()
}

if ($Check) {
    if (-not (Test-Path $zipPath)) { throw "Missing $zipPath" }
    $zip = [System.IO.Compression.ZipFile]::OpenRead($zipPath)
    try {
        $entryNames = @($zip.Entries | ForEach-Object { $_.FullName } | Sort-Object)
        if ($entryNames.Count -ne $expectedTex.Count -or (($entryNames -join ',') -ne ($expectedTex -join ','))) {
            throw "Unexpected ZIP entries: $($entryNames -join ', ')"
        }
    }
    finally {
        $zip.Dispose()
    }

    $zipShaLine = ([System.IO.File]::ReadAllText($zipShaPath, $utf8NoBom)).Trim()
    $parts = $zipShaLine -split '\s+', 2
    if ($parts.Count -lt 2) { throw "Malformed $zipShaPath" }
    $actualZipSha = Get-Sha256Hex $zipPath
    if ($parts[0].ToLowerInvariant() -ne $actualZipSha) {
        throw "hexagon-source.sha256 mismatch: expected $($parts[0]), got $actualZipSha"
    }

    $sumLines = [System.IO.File]::ReadAllLines($sumsPath, $utf8NoBom) | Where-Object { -not [string]::IsNullOrWhiteSpace($_) }
    foreach ($line in $sumLines) {
        $p = $line -split '\s+', 2
        if ($p.Count -lt 2) { throw "Malformed SHA256SUMS line: $line" }
        $rel = $p[1].Trim()
        $target = Join-Path $pre ($rel.Replace('/', '\'))
        if (-not (Test-Path $target)) { throw "Missing file from SHA256SUMS.txt: $rel" }
        $actual = Get-Sha256Hex $target
        if ($p[0].ToLowerInvariant() -ne $actual) {
            throw "Checksum mismatch for ${rel}: expected $($p[0]), got $actual"
        }
    }
    Write-Output ("CHECK PASSED: " + $expectedTex.Count + " root TeX entries in hexagon-source.zip, " + $sumLines.Count + " SHA-256 digests verified.")
    exit 0
}

if (Test-Path $zipPath) { Remove-Item -Force $zipPath }
$zip = [System.IO.Compression.ZipFile]::Open($zipPath, [System.IO.Compression.ZipArchiveMode]::Create)
try {
    foreach ($name in $expectedTex) {
        $src = Join-Path $buildDir $name
        if (-not (Test-Path $src)) { throw "Missing TeX file: $src" }
        [System.IO.Compression.ZipFileExtensions]::CreateEntryFromFile($zip, $src, $name, [System.IO.Compression.CompressionLevel]::Optimal) | Out-Null
    }
}
finally {
    $zip.Dispose()
}

$zipHex = Get-Sha256Hex $zipPath
[System.IO.File]::WriteAllText($zipShaPath, "$zipHex  hexagon-source.zip`n", $utf8NoBom)

$allFiles = Get-ChildItem -Recurse -File $pre | Where-Object { $_.Name -ne 'SHA256SUMS.txt' } | Sort-Object {
    $_.FullName.Substring($pre.Length + 1).Replace('\', '/')
}
$lines = New-Object System.Collections.Generic.List[string]
foreach ($f in $allFiles) {
    $rel = $f.FullName.Substring($pre.Length + 1).Replace('\', '/')
    $hex = Get-Sha256Hex $f.FullName
    $lines.Add("$hex  $rel")
}
[System.IO.File]::WriteAllText($sumsPath, (($lines -join "`n") + "`n"), $utf8NoBom)
Write-Output ("BUILT: hexagon-source.zip ($zipHex) and SHA256SUMS.txt ($($lines.Count) entries).")
