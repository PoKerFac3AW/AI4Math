from pathlib import Path
import hashlib,zipfile,re
p=Path.cwd(); base=p.parent.parent/'TriangleDec12'
lib=Path('C:/AI4Math/Codex研究/work/goldbach-work/lean')
items={}
def put(k,t):
    items[k]=t if isinstance(t,bytes) else t.encode()
def add(m):
    if m.startswith("Mathlib"):return
    k=m.replace(".","/")+".lean"
    if k in items:return
    f=next(d/k for d in (p,p.parent/'lane3',base,lib) if (d/k).is_file())
    b=f.read_bytes()
    for z in re.findall(r"^import +([.\w]+)",b.decode('utf-8-sig'),re.M):add(z)
    put(k,b)
add("TurnCost")
print(len(items))
put("FULL_ORDER.txt","\n".join(items)+"\n")
for n in ['RelativeRH.log','GlobalAdd.log','LocalAdd.log','GridBridge.log','RHFar.log','Turn.log','TurnCost.log','LICENSE']:put(n,(p/n).read_bytes())
put("BlueCramer.out",(p.parent/'lane3'/'BlueCramer.out').read_bytes())
put("README.md","""# 全三角和的反对称双窗：剔除同相、反相及弱转向项

Lean 4.36.0，RH 为唯一数论假设。此处的反对称尺度带来自 TriangleOddScale.cascade，不是限制 N 或 a+b 的奇偶性。覆盖每个 N≥2、全体原始 Λ−1，包含素数幂。没有依赖光滑频段、轮筛或附加零点猜想。

在 h=2^k、0≤k<⌈log₂N⌉，令 M=N+2h，B(i)=∑_{i−h<n≤i,n≥1}(Λ(n)−1)，非正下标按零处理。对每个 i=0,...,M，取
 v=(B(i−h),B(i)),  w=(B(M−i),B(M−i−h)).
Turn.full_det 的实际 Lean 名为 TriangleSharp.BlueTurn.full_det。它证明 ∑det(v,w)=corr(N,h)−corr(M,h)，无边界误差。反向配对的次序不能颠倒。每尺度除以 4h，正好与原有反对称差分接上。

删除 log N·|det(v,w)|≤‖v‖²+‖w‖² 的项，保留其余项的符号。kept_zero 证明，若存在任意实 r 满足 (log N)²‖v−r w‖²≤‖v‖²，则该项必删；r 可随位置和尺度变化，正负均可。total_absolute 证明即使所有被删项在求和前分别取绝对值，合计也 ≤28224 C N log²N，其中 C 是第二阶段已由 RH 得到的正 Selberg 常数。初、末尺度由 diag_line、Cramér 及 coarse 直接控制。RH_turn_error 证明原三角和与剩余 signed N 相差 O(N log²N)。RH_turn_exact 直接证明原冻结命题 ↔ (RiemannHypothesis → TurnBound)。

仍需证明有显著转向的剩余项的有符号总和；这里既未声称有多少位置满足阈值，也未证明最后的界。新模块 Turn.lean、TurnCost.lean 已在原基线 .olean 上编译，最终定理仅列标准三公理。附完整源依赖树，旧基线没有在本轮从零重编。

解压到干净目录，在与工程一致的 Mathlib 环境中设置 LEAN_PATH 后，PowerShell 复验：

    $env:LEAN_PATH = "$PWD;" + $env:LEAN_PATH
    foreach ($src in (Get-Content FULL_ORDER.txt)) {
      lean -j 2 -M 5500 -o ([IO.Path]::ChangeExtension($src, 'olean')) $src
      if ($LASTEXITCODE -ne 0) { throw $src }
    }

来源：BlueRHBase.lean 基于 goldbach-proofs/lean/Conjectures/Goldbach/RhShortIntervalLarge.lean (原 SHA256 D45B7EA5E80CCA204B912ED9F904D85D3020D6F5E6549E7FE2189D143E6F701D)，只新增出处说明并将 integral_le_of_ae_limit_majorant、increment_spectral_sum 由 private 改为公开。Conjectures 子目录来自同一官方工程，许可证 Apache 2.0 见 LICENSE。Triangle*、RenyiLib、BlueCenteredPhysical 等来自原项目基线。
""")
put("SHA256SUMS.txt","".join(hashlib.sha256(b).hexdigest()+"  "+k+"\n" for k,b in items.items()))
w=p/'RH-Turn-Exact.zip'
with zipfile.ZipFile(w,"w",zipfile.ZIP_DEFLATED) as z:
    for k,b in items.items(): z.writestr(k,b)
print(w,w.stat().st_size,hashlib.sha256(w.read_bytes()).hexdigest())

