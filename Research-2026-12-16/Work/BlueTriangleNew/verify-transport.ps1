$base='C:/AI4Math/Codex研究/work'
$env:LEAN_PATH=((Get-ChildItem "$base/goldbach-work/lean/.lake/packages" -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'}) -join ';')
Set-Location $PSScriptRoot
& "$base/lean-toolchain/lean-4.36.0-windows/bin/lean.exe" -j2 BluePhaseTransport.lean 2>&1 | Tee-Object BluePhaseTransport.out
exit $LASTEXITCODE
