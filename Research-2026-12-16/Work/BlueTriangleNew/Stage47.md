# 第 47 阶段，Montgomery 对关联与原始锐三角形

[完整推导](DyadicPairTriangle.md) 直接接入 BlueCenteredPhysical.lean 的窗口能量上界。目标是普通 RH 下的原始三角形，边界 a+b=N 计入全权。本文给出两个可替代的充分条件，尚未从 RH 推出其中任何一个。

1. 条件 A 对每个二进制中心 X，要求所有二进制高度 T≤X 上 F(X,T)/T 的总和为 O(log² X)。F 使用未归一化的 Montgomery 定义。允许个别高度较大。
2. 条件 B 只需控制间距介于 1/log(2T) 和 1 之间的零点对。保留余弦的符号，先合计再取单侧上界。零点按重数计算。极近对用 Montgomery 已证区间处理，低高度和超高部分吸收到预算。
3. 纸面论证给出高度层到全部窗口的衰减权，不需要逐个光滑壳恢复锐截断。此前 WholeZeroArcCondition 的 A 类输入用于部分频率，本稿覆盖全部窗口，所要求的高度范围也更大。

[Goldston–Suriajaya 定理 5(B)](https://catalog.lib.kyushu-u.ac.jp/opac_download_md/7377441/7377441.pdf) 是相关文献依据。普通固定测试函数的极限对关联与这里需要的一致估计须区分。

Lean 4.36.0 下依次编译 BlueCenteredPhysical.lean、BlueWeightedOverlap.lean 和 BluePair.lean。BluePair.schur 证明几何核平方范数界 64。BluePair.triangle 从显式 Majorant 推出原始三角形估计。BluePair.rh_pair_bridge 仍要求从 RH 构造 Majorant。解析部分的 Lean 实现和缺失的零点抵消估计仍需完成。未增加公理，未提交。
