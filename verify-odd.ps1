# Run from PowerShell 7. The optional path is Ju's published level.inc.
[CmdletBinding()]
param(
    [string]$LevelTable,
    [switch]$Replay
)

$ErrorActionPreference = 'Stop'
if ($LevelTable) {
    $LevelTable = (Resolve-Path -LiteralPath $LevelTable).Path
}
Push-Location -LiteralPath $PSScriptRoot
try {
    & lake build
    if ($LASTEXITCODE -ne 0) { throw 'The Lean build failed.' }
    if ($Replay) {
        & lake env leanchecker --fresh -v PricePlacement
        if ($LASTEXITCODE -ne 0) { throw 'Kernel replay failed.' }
    }
    & python multi/check.py
    if ($LASTEXITCODE -ne 0) { throw 'The integer replay failed.' }
    & python multi/audit_tables.py
    if ($LASTEXITCODE -ne 0) { throw 'The table coverage audit failed.' }
    if ($LevelTable) {
        & python multi/audit_ju.py $LevelTable --lean
        if ($LASTEXITCODE -ne 0) { throw 'The external coefficient audit failed.' }
    } else {
        Write-Output 'No level.inc supplied. External coefficient audit skipped.'
    }
    Write-Output 'TableCoverage is proved. The unrestricted odd theorem still requires proof of the spectral inequalities or an independent argument.'
} finally {
    Pop-Location
}
