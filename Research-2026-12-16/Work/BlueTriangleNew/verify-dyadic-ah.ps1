$base='C:/AI4Math/Codex研究/work'
$env:LEAN_PATH=((Get-ChildItem "$base/goldbach-work/lean/.lake/packages" -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'}) -join ';')
Set-Location $PSScriptRoot
& "$base/lean-toolchain/lean-4.36.0-windows/bin/lean.exe" -j2 -o BlueDyadicAH.olean BlueDyadicAH.lean 2>&1 | Tee-Object BlueDyadicAH.out
if ($LASTEXITCODE -ne 0) {exit $LASTEXITCODE}
$env:LEAN_PATH=".;../TriangleDec12;"+$env:LEAN_PATH
& "$base/lean-toolchain/lean-4.36.0-windows/bin/lean.exe" -j2 BlueAHCost.lean 2>&1 | Tee-Object BlueAHCost.out
exit $LASTEXITCODE
