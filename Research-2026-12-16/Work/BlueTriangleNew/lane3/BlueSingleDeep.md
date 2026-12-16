# 单跳的长平移：乘积阈值提高到 h²/(1+log N)

## 通过 Lean 核验的范围
记 h=2^k，M=N,N−h,N−2h，i+j=M，i,j>X。D_i 为相邻两个长度 h 窗口中真实素数 log p 权重之差（keepH X h i）。至少一个端点 i,i−h,i−2h,j,j−h,j−2h 为素数。取 T=⌈h/(1+log N)⌉。保留的绝对预算涵盖满足 |D_iD_j|≤hT 的全部此类行，包括乘积≤h²/(1+log N) 的行；无需限制端点局部密度。设 B_M 为这些行的绝对乘积和。

BlueSingleShift.lean 中 TriangleSharp.BlueSingle.long_strip_bound：若所有 u 的 core 能量 ≤DNu log²N，则 M≤N、2≤N、4h≤X、h≤N 下，
B_M ≤ 6(69D+514)Nh log N。
更一般可取任意 1≤T≤h 且对每个自然数 u<T 有 u log N≤h。depth_spec 说明上述取整值满足这些条件；特别是 h 非常小时 T=1，唯一平移为 0。

BlueSingleDeep.lean 中 TriangleSharp.BlueSingle.RH_single_deep：以 RH 为唯一分析假设，2≤N、2·2^J≤X≤N、J≤Nat.clog 2 N，求和 k<J：
Σ (11 B_N +8 B_{N−h} +2 B_{N−2h})/(12h) ≤ K N log²N。
逐行可叠加任意实权 |w|≤1。与此前 T≈√h 可取两种行集合的并集，总常数相加即可；不能声称新范围在很小 h 时单独包含此前全部行。

## 平移误差为什么不会集中失控
对每个左侧跳点 p=i−d，d=0,h,2h，考虑 i→i+u，j→j−u，其中 0≤u<T。新旧乘积的处理使用
|D_iD_j|≤min(G,hT)+(D_{i+u}−D_i)²+(D_j−D_{j−u})²，
G 至少含平移后两个 Haar 平方的和。沿用 BlueSingle 的素数窗口权重与截断不等式来计 min(G,hT)，而不是假设每个短区间含素数数目均匀。

每个平移差是三个长度 u 的 core 窗口和之线性组合，系数 (1,−2,1)。Cauchy 后单侧有 6 倍三个平方；固定 u，各起点映射都为单射，各自的平方和可由全部窗口能量上界覆盖。故双侧合计 ≤36DNu log²N，平均 u<T 后 ≤36DNh log N。这里非负放大不把稀疏行当作均匀取样。i,j>X≥4h 确保 j−u≥2h，所有实际使用的窗口在 [1,N] 内；移位后的值使用未裁切 Haar，不假设 j−u>X。小 p²<N 时，一旦该类非空，p≥T 保证 T²≤N，故个数乘 T≤N，直接使用截断值。右侧三类端点通过反射处理。

这是单跳截断行的绝对估计，不证明无跳行或剩余特大单跳的符号相消，不等于原题。
复验：已有 BlueSingleAll 等依赖后，按顺序 lean -j2 -o BlueSingleShift.olean BlueSingleShift.lean 与 lean -j2 -o BlueSingleDeep.olean BlueSingleDeep.lean。Lean 4.36.0，本地退出 0；打印公理为 propext、Classical.choice、Quot.sound。