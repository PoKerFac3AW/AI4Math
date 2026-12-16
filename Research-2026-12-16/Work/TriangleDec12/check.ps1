param([string]$Source='TrianglePhase.lean')
$base='C:/AI4Math/Codex研究/work'
$bin="$base/lean-toolchain/lean-4.36.0-windows/bin"
$env:Path="$bin;$env:Path"
$env:LEAN_PATH=(Get-ChildItem "$base/goldbach-work/lean/.lake/packages" -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'}) -join ';'
if (Test-Path STOP.json) {exit 2}
$job=Start-Process -FilePath "$bin/lean.exe" -ArgumentList '-M','16384','-j','4',$Source -WindowStyle Hidden -RedirectStandardOutput "$Source.out" -RedirectStandardError "$Source.err" -PassThru
while (!$job.WaitForExit(500)) {
  if ((Test-Path STOP.json) -or ($job.PrivateMemorySize64 -gt 16GB)) { $job.Kill(); exit 2 }
  $job.Refresh()
}
Get-Content "$Source.out","$Source.err"
exit $job.ExitCode
