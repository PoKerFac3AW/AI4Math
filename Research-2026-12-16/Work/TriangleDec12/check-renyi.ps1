param([string]$name='TriangleRenyi')
Set-Location $PSScriptRoot
$base='C:/AI4Math/Codex研究/work'
$env:LEAN_PATH='.;'+((Get-ChildItem "$base/goldbach-work/lean/.lake/packages" -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'}) -join ';')
if ($name -eq 'RenyiLib') {
$f=Get-Content ../BlueDirectSeven/kc-cor127/lean/Migrated/lixiang90/AnalyticNumberTheory-Lean/AnalyticNumberTheory/SieveMethods/LargeSieve.lean -Encoding utf8
@('import Mathlib') + $f[33..36+41..4073] + @('end AnalyticNumberTheory.SieveMethods','end','#print axioms AnalyticNumberTheory.SieveMethods.renyi_prime_variance_large_sieve') | Set-Content RenyiLib.lean -Encoding utf8
}
& "$base/lean-toolchain/lean-4.36.0-windows/bin/lean.exe" -j4 -o "$name.olean" "$name.lean" > "$name.lean.out"
$ec=$LASTEXITCODE
Get-Content "$name.lean.out" -Tail 32
exit $ec
