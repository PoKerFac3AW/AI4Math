param([Parameter(Mandatory=$true)][string]$TriangleDir,[Parameter(Mandatory=$true)][string]$WorkRoot)
$ErrorActionPreference = 'Stop'
$env:LEAN_PATH=(Resolve-Path -LiteralPath $TriangleDir).Path+';'+((Get-ChildItem "$WorkRoot/goldbach-work/lean/.lake/packages" -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'}) -join ';')
& "$WorkRoot/lean-toolchain/lean-4.36.0-windows/bin/lean.exe" -j2 (Join-Path $PSScriptRoot 'BlueArithmeticGap.lean')
exit $LASTEXITCODE
