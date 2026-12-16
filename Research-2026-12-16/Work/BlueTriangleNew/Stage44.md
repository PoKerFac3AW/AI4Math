# 第 44 阶段，交叉项与 Lean 原题接口

[解析稿](MixedConductor.md) 在固定中心、光滑内区频率壳上，设
\(K^\delta\le H\le K^{h_0},\ h_0+\sigma\le 1/20,\ UV\le K^{1/2-h_0-\sigma}\)，其中 δ,σ 固定为正。先按原始特征的导子分组，再对位移作 Poisson 变换。大导子采用乘法大筛，小导子保留倒数相位。结合第 43 阶段的第一类和估计，纸面推导给出
\[
 B(f,f)=B(T,T)+O(K^{1-\kappa}).
\]
这一段没有调用 AH。剩余问题包括第二类和的平方、其余频率、去光滑，以及整条解析证明在 Lean 中的实现。720 组有限特征和检查通过。

## Lean 4.36.0

BlueExact.lean 用 Mathlib 的 ArithmeticFunction.vonMangoldt、Möbius 与 Dirichlet 卷积定义两部分。为覆盖所有正整数，将截短的 Λ 补回 first，在解析稿的光滑支撑上这一修正为零。

* split_tri 对原始 a+b≤N 三角形给出精确恒等式。
* packet 对任意复权的有限和给出实际积分分解，要求相应可积性。
* rh_bridge 接到原始结论，仍显式要求锐截断下的 bounds。光滑壳上的纸面估计没有填上这个参数。
* BlueMixed.lean 检查三个代数步骤。两个文件分别直接依赖 Mathlib。编译结果和 #print axioms 在同名 .out 中。

验收时必须同时核对最终定理的完整类型和传递公理。目标仅以前提 RiemannHypothesis 推出原三角形估计，须消去 bounds 等所有额外参数，禁止 sorry、admit 及自设公理。当前是阶段性结果。

## AH 的用途

参考 [Baluyot 等的 AH-Pairs 公式 (1.3)](https://arxiv.org/pdf/2508.10857)。若归一化差 x=(γ−γ′)log T/(2π)=k/2+ε，则
\[
 |e^{2\pi i(\alpha+2)x}-e^{2\pi i\alpha x}|\le4\pi|\varepsilon|.
\]
当 α=2 时相位接近 1。这是检验绝对值估计可能遇到共振的模型。论文误差为 O((|k|+1)R(T))，固定 k 下趋零，扩展到增长的距离及全体零点对需额外控制。AH 没有进入 Lean 主线。
