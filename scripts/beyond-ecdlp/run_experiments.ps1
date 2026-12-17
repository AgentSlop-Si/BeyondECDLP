param(
    [int]$Exp = 22,
    [switch]$All,
    [string]$Csc = 'C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe'
)

$ErrorActionPreference = 'Stop'
if (-not (Test-Path $Csc)) { throw "C# compiler not found at $Csc" }

$repoRoot = [System.IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..\..'))
$expDir = Join-Path $repoRoot 'experiments\beyond-ecdlp'

if ($All) {
    $targets = Get-ChildItem $expDir -Filter 'Exp*.cs' | Sort-Object {
        if ($_.Name -match '^Exp(\d+)_') { [int]$matches[1] } else { 999 }
    }
} else {
    $targets = @(Get-ChildItem $expDir -Filter "Exp${Exp}_*.cs")
    if ($targets.Count -eq 0) { throw "No experiment matching Exp${Exp}_*.cs in $expDir" }
}

foreach ($src in $targets) {
    $exe = Join-Path $repoRoot ($src.BaseName + '.tmp.exe')
    Write-Output "=== Compiling and running $($src.Name) ==="
    try {
        & $Csc /nologo /optimize+ /warnaserror+ /reference:System.Numerics.dll /out:"$exe" "$($src.FullName)"
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
        & $exe
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    }
    finally {
        if (Test-Path $exe) { Remove-Item -Force $exe }
    }
}
