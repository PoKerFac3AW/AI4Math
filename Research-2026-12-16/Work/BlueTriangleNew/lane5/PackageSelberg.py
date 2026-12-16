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
add("RHSelberg")
core=list(items)
add("RHFar")
full=[k for k in items if k!='RHSelberg.lean']
put("CORE_ORDER.txt","\n".join(core)+"\n")
put("FULL_ORDER.txt","\n".join(full)+"\n")
for n in ['RelativeRH.log','GlobalAdd.log','LocalAdd.log','GridBridge.log','RHSelberg.log','RHFar.log','LICENSE']:put(n,(p/n).read_bytes())
put("BlueCramer.out",(p.parent/'lane3'/'BlueCramer.out').read_bytes())
put("README.md","""# 第二阶段：RH 推出完整的整数加法窗 Selberg 均方界

Lean 4.36.0，配套官方项目 Mathlib。最后两种终点独立运行，不要把两个同名声明一起 import。

* CORE_ORDER.txt：仅需七个模块，终点 RHSelberg.lean。TriangleSharp.RH_selbergInput (rh : RiemannHypothesis) : ∃ K : ℝ, 0 < K ∧ SelbergInput K。即对每个自然数 M,h，1 ≤ h ≤ M，积分 ∫₀ᴹ (ψ(x+h)−ψ(x)−h)² dx ≤ K M h (1+log(M/h))²。这里是实际 Chebyshev.psi，不是抽象序列。该版仅复写原项目的定义和积分离散化以最小化依赖。
* FULL_ORDER.txt：使用原 TriangleHaarFar 依赖树，终点 RHFar.lean，直接对原定义验证相同的 RH_selbergInput，再得到 TriangleSharp.RH_far_exact：冻结三角和目标 ↔ (RiemannHypothesis → DistinctHaarBound)。两个终点在本地编译均退出 0，#print axioms 仅列 propext、Classical.choice、Quot.sound。完整基线用已有 .olean；这里附相应源码供重建，没有逐个重建原有依赖。尚未证明远距有符号和，不是最终解答或投稿。

证明机制：RelativeRH 按可变相对窗 δ 保留频谱对数代价，RH 下当 x≥1.1·10^18、0<δ≤10^(-13)、1≤δx，给出 ∫_{x/100}^x (ψ((1+δ)y)−ψ(y)−δy)²dy ≤ 15000·δ·x²·log²(2.0001/δ)。BlueCramer 实现全局连续与整数 ψ 误差平方和界。GridBridge 的 M≤i<3M、2h≤t<4h 逐行用 j=ceil(16Mt/i) 单射进公共网格，取 δ=j/(16M)，在四分之一格保持两个 ψ 的取整，再按固定 δ 合并积分，故没有把变宽度塞进定宽度估计。LocalAdd 利用长度 t 与 h+t 的差恢复固定 h。GlobalAdd 对 M 取 ceil(M/2) 强归纳，大相对窗或有界规模由 Cramér 吸收；任意 M,h 均覆盖。最终积分等价采用整数格上常值性。

复验：解压到干净目录，用匹配版本的 Mathlib 环境先设好 LEAN_PATH（可用 lake env），再在 PowerShell 中逐行执行如下命令。将 CORE_ORDER.txt 换成 FULL_ORDER.txt 可重建完整基线，耗时较久。

    $env:LEAN_PATH = "$PWD;" + $env:LEAN_PATH
    foreach ($src in (Get-Content CORE_ORDER.txt)) {
      lean -j 2 -M 5500 -o ([IO.Path]::ChangeExtension($src, 'olean')) $src
      if ($LASTEXITCODE -ne 0) { throw $src }
    }

来源：BlueRHBase.lean 基于 goldbach-proofs/lean/Conjectures/Goldbach/RhShortIntervalLarge.lean (原 SHA256 D45B7EA5E80CCA204B912ED9F904D85D3020D6F5E6549E7FE2189D143E6F701D)，只新增出处说明并将 integral_le_of_ae_limit_majorant、increment_spectral_sum 由 private 改为公开。Conjectures 子目录两个依赖来自同一官方工程，许可证 Apache 2.0 见 LICENSE。Triangle*、RenyiLib、BlueCenteredPhysical 等来自原项目基线。RelativeRH 延伸原分析证明，δ 不再固定；本次新增模块的所有文件均包含在编译顺序中。
""")
put("SHA256SUMS.txt","".join(hashlib.sha256(b).hexdigest()+"  "+k+"\n" for k,b in items.items()))
w=p/'RH-Selberg-Far-Stage2.zip'
with zipfile.ZipFile(w,"w",zipfile.ZIP_DEFLATED) as z:
    for k,b in items.items(): z.writestr(k,b)
print(w,len(core),len(full),w.stat().st_size,hashlib.sha256(w.read_bytes()).hexdigest())
print(core,full[-5:])
