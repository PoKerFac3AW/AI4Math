# 第 51 阶段，高斯平均、聚集核及共振检验

日期为 2026-12-13。目标为官方 L-goldbach-centered-triangle-log-saving，在 RH 下证明原始中心三角和为 O(N log²N)。本阶段完成三个 Lean 模块中的有限配置定理。原始三角和的统一上界仍有解析缺口。

## 1. 更正第 50 阶段的全局偏差条件

第 50 阶段的条件 (D) 与 RH 下的固定长度零点计数不相容。该条件应停止作为真实零点的候选输入。频率传播和有限共振预算定理保留有效。

取同一批零点对，T/2 ≤ γ ≤ 3T/4，1 ≤ γ′−γ ≤ 2。RH 下的 Riemann–von Mangoldt 公式与 S(u)=O(log u/log log u) 给出该区域中 ≫T log²T 个有序对。它们同时进入高度 T 和 2T 的求和。

记 Δ=γ′−γ，A=Δ log T，B=Δ log 2。恒等式给出

sin²A+sin²(A+B) ≥ 1−|cos B| ≥ c > 0，

其中 B ∈ [log 2,2 log 2]，c 为绝对正常数，Lorentzian 权重 4/(4+Δ²) 也有绝对正下界。因此

D_T+D_(2T) ≫ T log²T。

对相邻二进制高度配对可见，Σ D_(2^t)/(2^t t²) 发散。这里使用的是纸面解析论证，零点计数与该发散结论尚未形式化。该结论针对条件 (D)，AH-Pairs 的固定归一化窗口仍按原论文处理。

参考 Carneiro–Chandee–Milinovich 的 [A note on the zeros of zeta and L-functions](https://arxiv.org/abs/1503.00955)。

## 2. 新增的 Lean 定理

### BlueGaussianAverage.lean

对任意有限实点集 x_i 和实权重 w_ij，设 F(v)=Σw_ij cos(v(x_i−x_j))，G=∫exp(−u²)du。

form_average 精确证明

∫exp(−u²)F(a+Hu)du
=G Σw_ij exp(−H²(x_i−x_j)²/4) cos(a(x_i−x_j))。

form_average_le 在 w_ij≥0 时去掉中心余弦，得到正的高斯近邻对上界。gaussian_cos 与 gaussian_cos_integrable 验证积分恒等式及有限和交换所需的可积性。证明直接使用当前 Mathlib 的复高斯 Fourier 积分。

### BlueClusterEnergy.lean

difference_kernel_bound 对任意有限整数区间指标集合、实数 c_m 和非负可和核 K 证明

Σ_(m,n) K(m−n)c_m c_n ≤ (Σ_z K(z)) Σ_m c_m²。

geometric_bound 给出 K(z)=q^|z|、0≤q<1 的版本。它允许先把靠近的零点装入小区间，再使用每个区间的质量。这里没有要求真实零点具有统一的最小间距。

### BlueGaussianLattice.lean

resonance 和 average_bound 对整数格分别证明，共振点的值为点数平方，而任意中心的高斯平均至多为一个固定常数乘以点数。

scaled_resonance 和 scaled_average_bound 扩展到 x_i=i/L 和 0≤w_ij≤1。lorentzian_weight_bounds 与 lorentzian_peak 保留真正的权重形式 4/(4+(x_i−x_j)²)。当整数指标的跨度至多 L 时，在频率 2πL 处有

F(2πL) ≥ (4/5)|s|²。

同一配置在宽度 L 的高斯平均下仍有 O(|s|) 上界。例如 s={1,…,n}、L=n。该模型检验说明，长区间平均界容许集中的高峰。将这些有限配置替换为真实 zeta 零点，需要额外的算术信息。

## 3. 对原题的实际影响

纸面上，以宽度 1/H 分箱，高斯衰减与聚集核上界把频率平均控制为 Σ c_m²。H≥log T 时，同箱对处于已知近零点窗口，Montgomery 已证频带可以控制其总数。此连接尚未形式化。

原始三角和的局部能量使用固定宽度的频率窗口。当前高斯工具在长窗口上的平均控制，仍需跨越窗口尺度的差异。整数格检验已经覆盖 Lorentzian 权重，直接从长平均推导所需的逐点估计会失效。

继续推进时，优先保留 Stage47 条件 B 中的有符号中间距贡献。高斯平均可用于隔离可控的近邻部分。剩余部分需要额外的相位信息，或素数端的算术结构。单独使用绝对值大筛或最小间距 Hilbert 界，需先核算其额外 log T 损失。

## 4. 代码库与论文的使用范围

- [Anthropic Montgomery–Vaughan 实现](https://github.com/anthropics/formal-math/blob/main/zeta23/Zeta23/MV/Final.lean)提供带权 Hilbert 不等式和 Hermitian 矩阵归约。当前本地副本使用 Lean 4.33.0-rc2，本阶段未将该库移植到 4.36.0。
- [Google 大筛实现](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Sieve/LargeSieve.lean)提供 Fejér 核、有限 Fourier 支撑及对偶性证明。当前本地副本为 Lean 4.36.0。新模块采用当前 Mathlib 高斯积分，Google 文件作为构造思路参考。
- [OpenAI 数学仓库](https://github.com/openai/math)及 [Goldbach 证明库](https://github.com/CGandGameEngineLearner/goldbach-proofs)延续为检索来源。本阶段采用的新增证明输入来自 Mathlib，尚未找到可直接填补原题统一有符号上界的定理。
- [AH 论文](https://arxiv.org/abs/2508.10857)的第 6 节也研究 F 的短区间平均。其固定窗口 AH 条件和短平均结论须保留各自量词。
- [Goldston–Suriajaya](https://catalog.lib.kyushu-u.ac.jp/opac_download_md/7377441/7377441.pdf)定理 5(B)要求一致的 F(x,T) 上界。普通固定范围 PCC 与所要求的增长范围仍有差别。

## 5. 核验和提交状态

三个模块均使用当前 Lean 4.36.0 编译，核验输出保存在同名 .out。关键导出定理的传递公理仅为 propext、Classical.choice、Quot.sound。源文件无 sorry、admit 或新增公理。

本阶段新增的是有限配置的完整辅助证明。真实零点的分箱连接、统一的有符号中间距估计及原始三角和的完整形式化仍待完成。官方提交与裁决保持未提交状态。
