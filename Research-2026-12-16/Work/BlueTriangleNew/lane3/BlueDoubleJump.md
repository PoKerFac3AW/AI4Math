# 同侧双跳：不再限制小尺度

## 结论
在原项目记号下，h=2^k，M 依次取 N,N−h,N−2h，i+j=M，i,j>X。D(i) 是前后相邻两段各长 h 的真实素数 log p 权重和之差。E₂(M) 为 {i,i−h,i−2h} 内至少两个真素数，或 {j,j−h,j−2h} 内至少两个真素数的行；不要求另一侧是素数，也包括同侧三个端点全为素数的情形。设 S₂(M)=Σ_{E₂(M)}|D(i)D(j)|，Z_k=[11 S₂(N)+8 S₂(N−h)+2 S₂(N−2h)]/(12h)。

- TriangleSharp.BlueDouble.row_iff：形式定义与上述真实端点条件一致。
- RH_two_layer：只假设 RH，存在绝对常数 K>0，只要 N≥2、2h≤X，则 Z_k·(k+1)² ≤ K N log²N。
- RH_two_all：只假设 RH，存在绝对常数 K′>0，N≥2、2^J≤X 时，Σ_{k<J} Z_k ≤ K′N log²N。覆盖从 h=1 开始的全部尺度。与单跳结论的区别是没有 T²≤h、log N≤B log T 的大尺度限制。

## 证明
在长度 T=2^⌊k/2⌋ 的移动区间上，三类同侧端点配对对应差 h,h,2h。除 k=0 的 h 外位移均为正偶数，其全部素因子只能为 2，二维筛上界中的奇异因子恰为 1。对达到筛门槛且 k≥2 的层，log T≥(k+1)/8；其余层用个数≤T，吸入一个绝对常数 B。由此任意长度 T 区间的事件行数乘 (k+1)² 不超过 6BT，包含反向三个端点对。这一步与奇偶性筛下界无关。
因 T²≤h，平移误差平方至多 16 h log²N。逐行用前向 T 个相邻位置平均后交换求和，任一位置只参与至多 6BT/(k+1)² 个事件。用已验证的纯素数能量，再用 E₂ 对 i↔M−i 的对称性，同时控制两边平方。最后 1/(k+1)²≤2/(k+1)−2/(k+2)，求和无额外对数。
上界针对完整 Haar 乘积的绝对值，不是把其中每个素数对拆开分别取绝对值。可与大小筛选任意相交后再删去，并依此前统一掩码引理处理个别素数对的后续剔除。两个不同侧各仅一个素数、有更少跳跃的行及它们的符号净贡献不在本定理内。

## 复核和来源
在已有 BlueBrun、BlueHaarJump 依赖后，运行 lean -j2 -o BlueBrunTwo.olean BlueBrunTwo.lean 与 lean -j2 -o BlueDoubleJump.olean BlueDoubleJump.lean。均在 Lean 4.36.0 退出 0，打印的公理只有 propext、Classical.choice 和 Quot.sound。
BlueBrunTwo 为 CGandGameEngineLearner/goldbach-proofs 提交 cbc50640996a5a6369f6559695539366ca8a0263 的 lean/Conjectures/Goldbach/KcDeviationComparisonEquivalence/IntervalSieve.lean 中二维筛部分，仅切段并改 import 为 BlueBrun。原始文件 SHA256 2F005088AF5A2A09D97C6D2C1D122D92E121EB51A7DDE2660D84FED1EA1BC2B8，Apache 2.0，许可见 LICENSE-BluePair。