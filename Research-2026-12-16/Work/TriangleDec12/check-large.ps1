$ErrorActionPreference='Stop'
Set-Location $PSScriptRoot
$base='C:/AI4Math/Codex研究/work'
$lean="$base/lean-toolchain/lean-4.36.0-windows/bin/lean.exe"
$lib=(Resolve-Path ../BlueDirectSeven/kc-cor127/lean).Path
$pkg='Conjectures/Goldbach/GouRatiosPointwiseContinuation'
$env:LEAN_PATH='.;'+((Get-ChildItem "$base/goldbach-work/lean/.lake/packages" -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'}) -join ';')
New-Item -ItemType Directory -Force $pkg | Out-Null
foreach ($name in @('PrimeProduct','DivisorBound','TrianglePrimitive','TriangleLarge')) {
  if (Test-Path STOP.json) {exit 2}
  $root=if ($name.StartsWith('Triangle')) {'.'} else {$lib}
  $mod=if ($root -eq '.') {$name} else {"$pkg/$name"}
  if ($name -ne 'TriangleLarge' -and (Test-Path "$mod.olean") -and ((Get-Item "$mod.olean").LastWriteTime -gt (Get-Item "$root/$mod.lean").LastWriteTime)) {continue}
  & $lean -j4 -R $root -o "$mod.olean" "$root/$mod.lean" | Tee-Object "$name.lean.out"
  if ($LASTEXITCODE -ne 0) {exit $LASTEXITCODE}
}
