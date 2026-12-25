param(
    [ValidateSet("All", "Results", "Stage2", "Wu", "TrackB", "Kiltz")]
    [string]$Suite = "All",
    [switch]$CpuOnly
)

$ErrorActionPreference = "Stop"
$csc = "C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe"
if (-not (Test-Path $csc)) {
    throw "csc.exe not found at $csc"
}

$root = Split-Path -Parent $MyInvocation.MyCommand.Path

$manifest = @(
    @{ Group = "Results"; Cpu = $true;  Rel = "01_best_results\Frontier01_MasterScoreboard.cs" },
    @{ Group = "Stage2";  Cpu = $true;  Rel = "02_stage2_optimizations\Stage2_01_TheoremD_V143_CpuSuite.cs" },
    @{ Group = "Stage2";  Cpu = $true;  Rel = "02_stage2_optimizations\Stage2_02_SpaceCollapse_SchurDfs_Cpu.cs" },
    @{ Group = "Stage2";  Cpu = $false; Rel = "02_stage2_optimizations\Stage2_03_GpuPtx_TheoremD_ModeA_SharedH0_Gkp511.cs" },
    @{ Group = "Stage2";  Cpu = $true;  Rel = "02_stage2_optimizations\Stage2_04_TheoremD_LiveKeys_Exp22_Cpu.cs" },
    @{ Group = "Stage2";  Cpu = $true;  Rel = "02_stage2_optimizations\Stage2_05_V13LiveKeys_U7toU9_Barriers_Exp23_Cpu.cs" },
    @{ Group = "Stage2";  Cpu = $false; Rel = "02_stage2_optimizations\Stage2_06_GpuPtx_BigBitRns2640_s24.cs" },
    @{ Group = "Stage2";  Cpu = $true;  Rel = "02_stage2_optimizations\Stage2_07_WittIsotropic_GaussDual_Exp7_Cpu.cs" },
    @{ Group = "Stage2";  Cpu = $true;  Rel = "02_stage2_optimizations\Stage2_08_SmoothCrt_CosetConservation_Exp8_Cpu.cs" },
    @{ Group = "Stage2";  Cpu = $true;  Rel = "02_stage2_optimizations\Stage2_09_RadialCollapse_ThmCPlus_WeilWall_Exp11_Cpu.cs" },
    @{ Group = "Stage2";  Cpu = $true;  Rel = "02_stage2_optimizations\Stage2_10_SiegelReduce_3ZonePlateau_EisRadix_Exp12_Cpu.cs" },
    @{ Group = "Stage2";  Cpu = $true;  Rel = "02_stage2_optimizations\Stage2_11_MultiCoordPlateau_Bernstein_BkzJ0_Exp13_Cpu.cs" },
    @{ Group = "Stage2";  Cpu = $true;  Rel = "02_stage2_optimizations\Stage2_12_SchurSplit_SiegelKlein_1ParamWalls_Exp14_Cpu.cs" },
    @{ Group = "Stage2";  Cpu = $true;  Rel = "02_stage2_optimizations\Stage2_13_BlockArrowPartialSiegel_TateSvd_Exp16_Cpu.cs" },
    @{ Group = "Stage2";  Cpu = $true;  Rel = "02_stage2_optimizations\Stage2_14_Hub2DPoisson_Zeta5Deg_QuarticWall_Exp17_Cpu.cs" },
    @{ Group = "Wu";      Cpu = $true;  Rel = "03_stage1_wu\Wu_01_BlindEndToEnd_CpuSuite.cs" },
    @{ Group = "Wu";      Cpu = $false; Rel = "03_stage1_wu\Wu_02_GpuPtx_BlindGrid_220939.cs" },
    @{ Group = "Wu";      Cpu = $false; Rel = "03_stage1_wu\Wu_03_JacobiArtinCollapse_Exp38.cs" },
    @{ Group = "Wu";      Cpu = $false; Rel = "03_stage1_wu\Wu_04_UnitPade_IsqrtSphere_HexSturm.cs" },
    @{ Group = "Wu";      Cpu = $false; Rel = "03_stage1_wu\Wu_05_HighDShellAndTrinityAudit_Exp40.cs" },
    @{ Group = "Wu";      Cpu = $false; Rel = "03_stage1_wu\Wu_06_W4ConstX_MinkowskiP1_Gkp511_Exp41.cs" },
    @{ Group = "Wu";      Cpu = $true;  Rel = "03_stage1_wu\Wu_07_MultiLevelG2Blind_LnuDecoupling_GaloisWalls.cs" },
    @{ Group = "Wu";      Cpu = $false; Rel = "03_stage1_wu\Wu_08_AronholdC7_TeichmullerQe_HtStrip_PeHensel_Exp42.cs" },
    @{ Group = "Wu";      Cpu = $true;  Rel = "03_stage1_wu\Wu_09_SinhTrap_NonFlexE8_MultiA2Pos_GaloisHeight_Exp43.cs" },
    @{ Group = "Wu";      Cpu = $true;  Rel = "03_stage1_wu\Wu_10_ZeroShell_L3cub_E8Eisenstein_GaussEnv_Exp46.cs" },
    @{ Group = "TrackB";  Cpu = $true;  Rel = "04_stage1_track_b\TrackB_01_CmE2SingleSum_CpuSuite.cs" },
    @{ Group = "TrackB";  Cpu = $true;  Rel = "04_stage1_track_b\TrackB_02_BurkettEndToEnd_5Obstructions_Cpu.cs" },
    @{ Group = "TrackB";  Cpu = $false; Rel = "04_stage1_track_b\TrackB_03_ComplexLiftBlind_And_TeichmullerWall.cs" },
    @{ Group = "TrackB";  Cpu = $false; Rel = "04_stage1_track_b\TrackB_04_PadicCanonicalLift_And_Walls.cs" },
    @{ Group = "TrackB";  Cpu = $false; Rel = "04_stage1_track_b\TrackB_05_SemaevMixedCoset_And_FencedOracleRef.cs" },
    @{ Group = "TrackB";  Cpu = $true;  Rel = "04_stage1_track_b\TrackB_06_Genus2LiveDlp_And_FirstMoment_Exp19_Cpu.cs" },
    @{ Group = "TrackB";  Cpu = $true;  Rel = "04_stage1_track_b\TrackB_07_Genus3CobleLiveDlp_Exp20_Cpu.cs" },
    @{ Group = "TrackB";  Cpu = $false; Rel = "04_stage1_track_b\TrackB_08_CuspidalPencil_BinaryChain_BallMfix_Exp29_Gpu.cs" },
    @{ Group = "TrackB";  Cpu = $false; Rel = "04_stage1_track_b\TrackB_09_GpuCmE2_54679_And_QrrRole2G01.cs" },
    @{ Group = "TrackB";  Cpu = $true;  Rel = "04_stage1_track_b\TrackB_10_GlvEllipticNet_Omega2Chain_Exp1_Cpu.cs" },
    @{ Group = "TrackB";  Cpu = $true;  Rel = "04_stage1_track_b\TrackB_11_LowRankShells_HenselNtt868x_Exp4_Cpu.cs" },
    @{ Group = "TrackB";  Cpu = $true;  Rel = "04_stage1_track_b\TrackB_12_EisensteinShells_SnfDw_Exp6_Cpu.cs" },
    @{ Group = "TrackB";  Cpu = $true;  Rel = "04_stage1_track_b\TrackB_13_ShellElimDichotomy_Genus2FourChain_Exp18_Cpu.cs" },
    @{ Group = "TrackB";  Cpu = $true;  Rel = "04_stage1_track_b\TrackB_14_KummerCobleGates_StarSparsity_Exp21_Cpu.cs" },
    @{ Group = "Kiltz";   Cpu = $true;  Rel = "05_stage1_kiltz\Kiltz_01_UpgradedE4_A2ColumnMap_And_Audit.cs" }
)

$selected = $manifest | Where-Object {
    ($Suite -eq "All" -or $_.Group -eq $Suite) -and (-not $CpuOnly -or $_.Cpu)
}

$results = @()
$failures = 0

foreach ($item in $selected) {
    $src = Join-Path $root $item.Rel
    $base = [System.IO.Path]::GetFileNameWithoutExtension($src)
    $exe = Join-Path $env:TEMP ("frontier_" + $base + ".exe")
    $modeTag = if ($item.Cpu) { "CPU" } else { "GPU" }
    Write-Host ""
    Write-Host ">>> [$($item.Group)|$modeTag] $base" -ForegroundColor Cyan
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $status = "FAIL"
    $detail = ""
    try {
        $prevEap = $ErrorActionPreference
        $ErrorActionPreference = "Continue"
        $compileOut = & $csc /nologo /optimize+ /warnaserror+ /r:System.Numerics.dll "/out:$exe" $src 2>&1
        $cExit = $LASTEXITCODE
        $ErrorActionPreference = $prevEap
        if ($cExit -ne 0) {
            $detail = "COMPILE_ERR=$cExit"
            Write-Host ($compileOut -join "`n") -ForegroundColor Red
        } else {
            $prevEap = $ErrorActionPreference
            $ErrorActionPreference = "Continue"
            $runOut = & $exe 2>&1
            $rExit = $LASTEXITCODE
            $ErrorActionPreference = $prevEap
            if ($rExit -ne 0) {
                $detail = "RUN_ERR=$rExit"
                $runOut | Select-Object -Last 30 | ForEach-Object { Write-Host $_ -ForegroundColor Red }
            } else {
                $status = "PASS"
                $summaryLine = ($runOut | Where-Object { $_ -match 'COMPLETE|FINAL VERDICT|PASSED' } | Select-Object -Last 1)
                if ($summaryLine) { $detail = $summaryLine.ToString().Trim() } else { $detail = "EXIT=0" }
                Write-Host "  $detail" -ForegroundColor Green
            }
        }
    } finally {
        if (Test-Path $exe) { Remove-Item $exe -Force }
    }
    $sw.Stop()
    if ($status -ne "PASS") { $failures++ }
    $results += [PSCustomObject]@{
        Group   = $item.Group
        Mode    = $modeTag
        Suite   = $base
        Status  = $status
        Seconds = [Math]::Round($sw.Elapsed.TotalSeconds, 2)
        Detail  = $detail
    }
}

Write-Host ""
Write-Host "===================================================================================="
Write-Host "FRONTIER RUNNER SUMMARY ($($results.Count - $failures) / $($results.Count) PASSED, FAILURES=$failures)"
Write-Host "===================================================================================="
$results | Format-Table Group, Mode, Suite, Status, Seconds, Detail -AutoSize -Wrap

$leftoverExe = @(Get-ChildItem $root -Recurse -Filter "*.exe" -ErrorAction SilentlyContinue).Count
$leftoverTmp = @(Get-ChildItem $env:TEMP -Filter "frontier_*.exe" -ErrorAction SilentlyContinue).Count
Write-Host "EXE_LEFTOVER_FRONTIER=$leftoverExe  EXE_LEFTOVER_TEMP=$leftoverTmp"

if ($failures -gt 0 -or $leftoverExe -gt 0 -or $leftoverTmp -gt 0) {
    exit 1
}
exit 0
