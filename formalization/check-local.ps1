param(
    [string]$LeanRoot = 'E:/lean-4.36.0-windows',
    [string]$MathlibRoot = 'E:/mathlib4-4.36.0'
)

$ErrorActionPreference = 'Stop'
$leanExe = Join-Path $LeanRoot 'bin/lean.exe'
$mathlibBuild = Join-Path $MathlibRoot '.lake/build/lib/lean'
$packages = Join-Path $MathlibRoot '.lake/packages'
$build = Join-Path $PSScriptRoot '.lake/build/lib/lean'
$libBuild = Join-Path $build 'Arctan'
New-Item -ItemType Directory -Force -Path $libBuild | Out-Null
$paths = @($build, $mathlibBuild)
$paths += Get-ChildItem -Directory -LiteralPath $packages | ForEach-Object {
    Join-Path $_.FullName '.lake/build/lib/lean'
}
$previousLeanPath = $env:LEAN_PATH
$env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
Push-Location -LiteralPath $PSScriptRoot
try {
    foreach ($module in @('Model', 'Hilbert', 'Recurrence', 'Tail', 'Threshold',
            'Compact', 'Fredholm', 'Isolation', 'WeylBands', 'Symmetry',
            'SpectralGapBound', 'Variational', 'Lattice', 'Quasimodes',
            'FourierParseval', 'KernelProjectionLimit', 'LatticeSpectrum', 'FourierMoments',
            'DiagonalCFC', 'ZeroBand')) {
        & $leanExe -DwarningAsError=true -o (Join-Path $libBuild "$module.olean") "Arctan/$module.lean"
        if ($LASTEXITCODE -ne 0) { throw "Lean failed in $module" }
    }
    & $leanExe -DwarningAsError=true -o (Join-Path $build 'Arctan.olean') 'Arctan.lean'
    if ($LASTEXITCODE -ne 0) { throw 'Lean failed in Arctan' }
    & $leanExe -DwarningAsError=true 'Arctan/Audit.lean'
    if ($LASTEXITCODE -ne 0) { throw 'Lean failed in the axiom audit' }
} finally {
    Pop-Location
    $env:LEAN_PATH = $previousLeanPath
}
