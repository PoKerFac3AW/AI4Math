# 第二阶段核心：直接由 RH 证明任意小相对窗的 ψ 真实均方估计

- GoldbachShortInterval.RH_relative_moment：x、δ 为实数，x≥1.1·10^18、0<δ≤10^(-13)、1≤δx。仅在 RiemannHypothesis 下，
  ∫_{x/100}^x (ψ((1+δ)y)−ψ(y)−δy)²dy ≤ 15000·δ·x²·log²(2.0001/δ)。
- Lean 4.36.0 与官方项目匹配的 Mathlib。BlueRHBase.lean 源自 goldbach-proofs/lean/Conjectures/Goldbach/RhShortIntervalLarge.lean (原 SHA256 D45B7EA5E80CCA204B912ED9F904D85D3020D6F5E6549E7FE2189D143E6F701D；Apache 2.0 许可同包)。只增加由来说明并开放 integral_le_of_ae_limit_majorant、increment_spectral_sum 两个已有 private theorem。基础文件除 Mathlib 外无其他 import。
- RelativeRH.lean 对已有固定 δ=61.5 log²x/x 的相关解析论证作了扩展：保留真实频谱代价 log²(2.0001/δ)，平滑误差改为 8log x，利用 δx≥1 时 log²(δx)≤4δx 统一吸收；Fatou 极限及 RH 轮廓位移均使用实际分析证明，不设新的外部假设。两个模块均编译退出 0。RelativeRH.log 的 #print axioms 只列经典标准三公理。
- 复验（先进入文件夹，配置准确的 Lean 4.36 Mathlib 路径）：lean -j 2 -o BlueRHBase.olean BlueRHBase.lean，然后将当前目录加入 LEAN_PATH，运行 lean -j 2 RelativeRH.lean。若用 lake env，请确保当前目录也在 LEAN_PATH。
- 仍须把相对增量转成固定加法长度的 Selberg 窗以及证明最终有符号交叉界。绝不把变化 δ=h/y 当常数代入积分。
