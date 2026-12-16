# 第 50 阶段，共振尖峰预算与更强的频率传播
更新于 2026-12-13。下文条件 (D) 已由相邻高度的零点对计数判定为与 RH 不相容，详细论证见 [第 51 阶段](Stage51.md)。本页保留历史推导；继续研究采用第 51 阶段的修正。频率传播与有限共振预算的 Lean 定理保持有效。

日期为 2026-12-13。目标继续为 RH 下的原始 Goldbach 中心三角和 O(N log²N)。本阶段完成有限和的新证明，并给出接入 Stage47 条件 A 的纸面充分条件。原始三角和、AH 与 PCC 均尚未证明或证伪。

## 1. 已通过 Lean 的频率传播

BlueAHPropagation.lean 使用与 BlueAHProbe 相同的 F 和 D。对非负权重，先证明

F(t+2a)+F(t−2a) ≤ 2F(t)+4Σwᵢⱼ sin²(a(xᵢ−xⱼ))。

关键是余弦加法公式及 cos≥−1。对整数 k≥0，|sin(kx)|≤k|sin x|，从而相位误差至多放大 k² 倍。若反射频率满足 F(t−2k)≥0，则

F(t+2k) ≤ 2F(t)+4k²D。

frequency_upper_nat 是这条结论的 Lean 定理。输入中明确保留反射频率非负性。任意非负矩阵权重并不自动具有所有频率上的非负性。真实 Montgomery Lorentzian 权重的全频率非负性来自其傅里叶积分表示，尚未在本模块连接实现。

相较前一阶段的 |F(t+2)−F(t)|²≤4WD，此上界使用反射频率非负性，消去了误差项中的 W 因子。

## 2. 已通过 Lean 的共振预算

设 K:ℤ→ℝ 非负，且 ΣK(h) 与 Σh²K(h) 都收敛。对任意整数 j、任意有限高度集合 S⊂ℕ，以及任意共振族截止 m，resonance_budget 证明

Σ[1≤k<m] Σ[t∈S] t²K(j−2kt) ≤ j²Σ[h∈ℤ]K(h)+Σ[h∈ℤ]h²K(h)。

证明先使用 2k²t²≤j²+(j−2kt)²；固定 k 时 t↦j−2kt 是单射，因此可以将采样和控制为整数轴上的全和。最后使用 Σ[1≤k<m]1/k²≤2。

geometric_moments 与 geometric_budget 将其用于 K(h)=q^|h|，0≤q<1，得到与 m、S 无关的 C_q(j+1)² 上界。共振峰可有 t² 的高度，峰的累计贡献仍可处于二次预算内。

## 3. 接到高度层的条件 A

本段为纸面解析连接。令 T=2^t，X=2^j，t≥1，定义

F_T(α)=Σ[0<γ,γ′≤T] 4/(4+(γ−γ′)²) cos(α(γ−γ′)log T)，

D_T=Σ[0<γ,γ′≤T] 4/(4+(γ−γ′)²) sin²((γ−γ′)log T)。

零点按重数计入，D_T=(F_T(0)−F_T(2))/2≥0。在 RH 下使用 Montgomery 已证频带的统一上界

F_T(β)/T ≤ C(t+t²q^|βt|)，|β|≤1，q=1/4。

有限个低高度可通过扩大常数处理。需要使用此式的统一上界版本，而不只是固定 β 的极限。

对 1≤t≤j，选最近的正整数共振族

k=floor((j+t)/(2t))，β=j/t−2k。

于是 k≥1、kt≤j、|β|≤1。频率传播给出

F_T(j/t)/T ≤ 2C(t+t²q^|j−2kt|)+4k²D_T/T。

第一部分的全部高度和由 geometric_budget 控制。第二部分满足

Σ[t=1..j] k²D_(2^t)/2^t ≤ j² Σ[t=1..j] D_(2^t)/(2^t t²)。

因此一个足够的新增输入是

sup_j Σ[t=1..j] D_(2^t)/(2^t t²) < ∞。                 (D)

在 (D) 下，Σ[t=1..j]F(2^j,2^t)/2^t≪(j+1)²，即 Stage47 的条件 A。

BlueResonance.weighted_shift_budget 已验证误差项的上述有限和不等式。dyadic_budget_of_folded_bound 已验证从折回频带后的点态包络、共振族索引约束及加权误差预算，得到整个高度层的二次预算。实际零点、低频带定理及索引取整构造目前保留在纸面连接中。

## 4. 假设的范围与下一缺口

(D) 为一个充分条件，尚未从 RH 或现有 AH 假设推出。它要求针对带 Lorentzian 权重的整个相关和估计相位误差。固定归一化间距窗口的 AH 结论，仍需扩展其窗口与误差控制后才能用于这里。

本路线把 AH 型峰值的累计成本控制住了。当前需要估计真实零点的 D_T 加权总和，或对加权偏差大的高度层直接证明 Stage47 的相关和预算。此前的 periodicity_or_drop 分类覆盖有限配置；当前仅将相位偏差小的一支推进到新的充分条件。

原三角和的显式公式、局部能量归约及 Majorant 构造仍须完整形式化。已经检查的有限和定理不会自动完成该连接。

## 5. 验证记录

- BlueAHPropagation.lean，Lean 4.36.0 编译通过。frequency_upper_nat 的公理列表为 propext、Classical.choice、Quot.sound。
- BlueResonance.lean，Lean 4.36.0 编译通过。resonance_budget、geometric_moments、geometric_budget、dyadic_budget_of_envelope、dyadic_budget_of_folded_bound 的公理列表均为 propext、Classical.choice、Quot.sound。
- 对应日志为 BlueAHPropagation.out、BlueResonance.out。源文件没有 sorry 或 admit。
- 未提交官方证明，也未更改既有任务排程。

文献入口沿用 Stage47–49 的 Goldston–Suriajaya 与 AH 论文。本阶段复用本地 Mathlib 的 abs_sin_sum_le、sum_Ioo_inv_sq_le、summable_pow_mul_geometric_of_norm_lt_one 等定理。

