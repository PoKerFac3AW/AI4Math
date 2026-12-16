$base='C:/AI4Math/Codex研究/work'
$env:LEAN_PATH=((Get-ChildItem "$base/goldbach-work/lean/.lake/packages" -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'}) -join ';')
Set-Location $PSScriptRoot
& "$base/lean-toolchain/lean-4.36.0-windows/bin/lean.exe" -j2 -o BlueParityMirror.olean BlueParityMirror.lean 2>&1 | Tee-Object BlueParityMirror.out
if ($LASTEXITCODE -ne 0) {exit $LASTEXITCODE}
$env:LEAN_PATH=".;"+$env:LEAN_PATH
& "$base/lean-toolchain/lean-4.36.0-windows/bin/lean.exe" -j2 BlueSemi.lean 2>&1 | Tee-Object BlueSemi.out
exit $LASTEXITCODE
