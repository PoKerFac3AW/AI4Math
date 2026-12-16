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
add("TrimGrowth")
print(len(items))
put("FULL_ORDER.txt","\n".join(items)+"\n")
for n in ['RelativeRH.log','GlobalAdd.log','LocalAdd.log','GridBridge.log','RHFar.log','TrimGrowth.log','TrimBound.log','TrimExact.log','LICENSE']:put(n,(p/n).read_bytes())
for n in ['BlueCramer.out','BlueArithmeticGap.out','BlueCount.out','BlueCountRH.out']:put(n,(p.parent/'lane3'/n).read_bytes())
put("README.md","""# 第三阶段：RH 下同时剔除超对数宽度近对与粗尺度，无外加参数条件

结论 TriangleSharp.BlueTrim.RH_center_exact：冻结三角和目标 ↔ (RiemannHypothesis → CenterBound)。
Centre 中的求和仍必须有符号估计，未证明原目标。此包仅含该项分支，不含其他方向的后续结果。

令 u=log N，d 为首个 d³>u² 的自然数。对任意 N≥16 和基线定义 admissible N L 的尺度，设 J=max(0,L−d)，G=min(2^J,2^d)。本包直接证明仅在 RH 下，原三角和与 coreSum N L 的差绝对值 ≤ K N u²，K 与 N、L 无关。coreSum 只保留 k<J 的 Haar 原质数项，去掉每个位置上距离不超过 G 的实际质数对。不是逐对上界。对于 u>8000，large_gap 证明必有 L≥2d、J+d=L、G=2^d；不依赖任何未证渐近。阈值仅为方便，不是优化目标。已给 u²<d³≤8u²，故该宽度比任何固定对数幂都快。

依赖：阶段二的 RHFar、BlueCramer 和原三角和工程；第三阶段的 BlueArithmeticGap.arithmetic_transfer 通过离散能量与原质数带对近对预算；BlueCountRH 仅用于有限小 N 的初等估计。TrimBound 检查四个尺度预算，包括 (L−J)(1+log(N/2^J))² ≤ 4000 log²N；TrimExact 接入 RH_selbergInput 并闭合原目标等价，TrimGrowth 证明大 N 的明确宽度。三个 Trim 文件均 Lean 4.36.0 通过，仅标准三公理。完整源码顺序见 FULL_ORDER.txt。原工程基线使用已有 .olean，并未在此阶段重建每个旧文件。

复验：干净目录解压，先配置与官方项目匹配的 Mathlib 的 LEAN_PATH，然后 PowerShell：

    $env:LEAN_PATH = "$PWD;" + $env:LEAN_PATH
    foreach ($src in (Get-Content FULL_ORDER.txt)) {
      lean -j 2 -M 5500 -o ([IO.Path]::ChangeExtension($src, 'olean')) $src
      if ($LASTEXITCODE -ne 0) { throw $src }
    }

来源：BlueRHBase.lean 基于 goldbach-proofs/lean/Conjectures/Goldbach/RhShortIntervalLarge.lean (原 SHA256 D45B7EA5E80CCA204B912ED9F904D85D3020D6F5E6549E7FE2189D143E6F701D)，只新增出处说明并将 integral_le_of_ae_limit_majorant、increment_spectral_sum 由 private 改为公开。Conjectures 子目录来自同一官方工程，许可证 Apache 2.0 见 LICENSE。Triangle*、RenyiLib、BlueCenteredPhysical 等来自原项目基线。
""")
put("SHA256SUMS.txt","".join(hashlib.sha256(b).hexdigest()+"  "+k+"\n" for k,b in items.items()))
w=p/'RH-Trim-Stage3.zip'
with zipfile.ZipFile(w,"w",zipfile.ZIP_DEFLATED) as z:
    for k,b in items.items(): z.writestr(k,b)
print(w,w.stat().st_size,hashlib.sha256(w.read_bytes()).hexdigest())

