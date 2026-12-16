# 第 48 阶段，微观零点对与 AH 的可检验缺口

日期为 2026-12-13。本阶段延续 Stage47 的原始锐三角形目标，新增两个有限和模块。原始目标仍未闭合，未提交官方证明。

## 已通过 Lean 的结果

- BlueMicroPairs.lean 以离散正核控制重复计数的极近零点对。从显式的采样相关和上界推出 microscopic_count、montgomery_microscopic_count、microscopic_dyadic_budget 与 signed_microscopic_budget。末一结论为带符号三角权重贡献的绝对值上界 36 J (J+1)。真实 zeta 零点满足输入采样界的解析连接尚待完成。
- BlueAHProbe.lean 的 defect_identity 给出 D=(W-F₂)/2，其中 D 为非负权重乘 sin²(xᵢ-xⱼ) 的总和，W 为总权重。exceptional_weight 控制固定相位阈值外的总权重。
- sin_normalized_eq_zero_iff 证明 sin(2πu)=0 当且仅当 u 是半整数。pair_le_defect 和 uniform_phase_bound 给出逐对控制所需的绝对误差尺度。saturated_pair 从 F₂=W 推出所有正权重对精确落在半整数格。
- exists_phase_separation 证明 F₂ < (1-2e²)W 时存在正权重对满足 |sin(xᵢ-xⱼ)|>e。用于 AH-Pairs 时，须选取固定有界归一化间距的权重，并在任意高区间证明固定正阈值的下降。

两个模块使用 Lean 4.36.0。BlueAHProbe.out 中列出的核心定理仅依赖 propext、Classical.choice、Quot.sound。局部有限和定理的成功不消去原题的解析输入。

## AH 与 Montgomery

AH 与完整对关联猜想的零点统计相冲突。Montgomery 已证的有限频带与 AH 相容；Lagarias–Rodgers 构造了半整数格模型，它能复制已知有限频带的高阶统计。参见 https://arxiv.org/abs/1905.12123 。

AH-Pairs 的精确定义见 https://arxiv.org/abs/2508.10857 ，式 (1.2)–(1.3)。归一化间距为 u=(γ-γ′)log T/(2π)，本模块对应 x=γ log T。D/W 很小首先控制加权例外比例。推至每对满足的 AH 还须更强的误差尺度和一致性。反方向若在固定有界 u 的局部权重上证明 F₂ 的固定比例下降，则可尝试反驳 AH-Pairs。当前没有这项真实零点估计。

## 三角和的优先路线

优先攻 Stage47 条件 A 的跨高度平均预算，或条件 B 的中等间距有符号上界。它们比完整零点统计要求更贴近原题。仅证伪 AH 的一个间距限制，尚不足以推出整个三角和上界。证明完整 Montgomery 的固定频率版本后，也须补充增长频率和一致误差控制。

Goldston–Suriajaya 定理 5(B)明确区分固定幂范围 T≤X≤T^A 与增长范围 T≤X≤T^(log T)。后者的 F(X,T)≪T log X 可给出 O(N log²N) 的平均 Goldbach 误差。参考 https://catalog.lib.kyushu-u.ac.jp/opac_download_md/7377441/7377441.pdf 。Stage47 条件 A 的推导目前仍为纸面解析稿；BluePair.triangle 是依赖 Majorant 的已验证条件定理。

后续可检验问题为固定紧支撑间距窗口上的频率 2 缺口，以及跨高度预算。两者均须引入真实零点的新解析信息。正核代数本身尚未提供超出已证频带的新估计。
