# 第 41 阶段，高频段跨过 AB=K

[完整推导](InverseTransition.md) 沿用普通 RH 和前序分析引理。K 是固定中心，M 是频率尺度，A,B 是辅助素数的光滑二倍区间尺度。令 H=K/M。固定正数 δ,β，要求
\[
 K^\delta\le H\le K^{1/45-\beta}.
\]
取 \(r=\min(\delta/4,4\beta/5)\)。在 \(AB\le K^{1+r}\) 的所有完整盒子中，每盒先对互素余因子、素数和位移作带符号求和，再对盒子取绝对值求和，得到 \(O(K^{1-\kappa})\)，其中 \(\kappa>0\) 依赖固定参数。若单独要求 \(\max(A,B)\le K^{1-\eta}\) 且 η 固定为正，可取 \(r=4\beta/5\)。允许减去相同权重的局部预测。也适用于积分为零的固定 Schwartz 位移权。

例如 δ=β=1/100 时，\(K^{0.01}\le H\le K^{11/900}\)，完整乘积范围到 \(K^{1.0025}\)。若两侧均不超过 \(K^{0.99}\)，范围到 \(K^{1.008}\)。这些是渐近指数。

## 与母题的连接

在 [AllPowerActualDiscrepancy](AllPowerActualDiscrepancy.md) 的辅助素数上插入光滑二倍分割，令每盒的实际项减去局部项为 \(\mathcal D_{A,B}\)。两侧使用完全相同的分割，线性展开后，上述频率段满足
\[
 \int \varphi(m/M)e(-m)S_m(K)^2\,dm/M
 =\sum_{AB>K^{1+r}}\mathcal D_{A,B}+O(K^{1-\kappa'}).
\]
右侧按盒子尺度划分。因 \(dp,e'q\asymp K\)，剩下的余因子满足 \(de'\ll K^{1-r}\)。这一步把高频段的主要困难集中到较小的余因子乘积。按盒子分割时保留边界权重。

## 证明的关键

固定 \(D=nq-n'p\)。令 A 为较小尺度。接近平衡时把 \(n/p\) 的光滑窄窗连同相位一起作周期展开，套用 [Bettin–Chandee 定理 1](https://arxiv.org/pdf/1502.00769)。中间范围按 n 选取互异剩余类，应用 [Rényi 大筛](https://github.com/lixiang90/AnalyticNumberTheory-Lean/blob/main/AnalyticNumberTheory/SieveMethods/LargeSieve.lean)。较小范围采用 [DeepMind 的素数模数平均分布估计](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Sieve/BombieriVinogradov.lean)，正文附独立推导。两个筛法产生的平均项先对 D 求和，利用 b 在 (0,1) 内紧支撑，消去高乘积时的完整整数和。

## 核验状态

BlueInverseSieve.lean 核验剩余类单射和限制到这些剩余类的大筛。BlueTransitionExponents.lean 核验三个范围的指数余量和频率权转移。用 Lean 4.36.0 和 Mathlib，先编译随包的 RenyiLib.lean，再编译两个新文件。对应 .out 为本地输出。分析部分仍为纸面推导。更高乘积、其余频率和锐截断衔接仍需证明，母题未完成，未提交。
