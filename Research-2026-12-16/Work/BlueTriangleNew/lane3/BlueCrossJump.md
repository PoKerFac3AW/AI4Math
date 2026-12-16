# 异侧同时出现真素数端点：互补两线性式

h=2^k，M 取 N、N−h、N−2h，i+j=M 且 i,j>X。D(i)=keepH X h i，即相邻两段长度 h 的素数 log p 权重和之差。事件为 i,i−h,i−2h 至少一个是素数，并且 j,j−h,j−2h 也至少一个是素数。stripMass 为事件上 |D(i)D(j)| 之和，jumpsHB 是三条线的 stripMass 以 11,8,2 合并再除 12h。

RH_cross_tail：只假设 RH；N≥2、0<r、log N≤2^r、r≤J、2·2^J≤X，则 r≤k<J 上 jumpsHB 之和 ≤ K N log²N。K 绝对。这是整个 Haar 乘积的绝对预算，允许再取任意行子集或乘模长≤1的实权。因此可与同侧双跳取并集且只计一次；不能由此对展开的窗口内各素数对逐项取绝对值。未覆盖无跳和仅单跳行上的整体符号问题。

每次从左右各挑一个端点，互补和 d=M−(a+b)h，a,b∈{0,1,2}。局部长度 T=2^⌊k/2⌋；若事件非空，4h≤X 强制两素数均>2，且所用区间在 [0,d] 内。用 x(d−x) 筛得大 T 时局部个数 ≤4114 T S(d)/log²T。奇异因子不视为常数：对 log d≤y、y≥2，singular_bound 给 S(d)≤6(1+8log y)。关键为逐素因子与 ∏(1+1/p) 比较，补偿乘积通过望远镜界≤3；再以权 1/t 对平方自由因子 t 求 log t 均值，得≤4log y，故至少一半质量留在 t≤y⁸，可用调和和。取 y=2^r，使得九种配对局部密度合计 ≪ (r+1)/(k+1)²。平移平均和反射令同一密度作用于两侧平方，RH 提供总能量；最后对 k≥r 求和正好消去 r+1。

依赖 BlueBrun、BlueDoubleJump 及其前序模块。按顺序 lean -j2 -o BlueComplement.olean BlueComplement.lean；lean -j2 -o BlueCrossJump.olean BlueCrossJump.lean。Lean 4.36.0 本地通过，只用 propext、Classical.choice、Quot.sound。
BlueComplement 改自 CGandGameEngineLearner/goldbach-proofs 提交 cbc50640996a5a6369f6559695539366ca8a0263 的 lean/Conjectures/Goldbach/KcDeviationComparisonEquivalence/IntervalSieve.lean，原 SHA256 2F005088AF5A2A09D97C6D2C1D122D92E121EB51A7DDE2660D84FED1EA1BC2B8，Apache 2.0，见 LICENSE-BluePair。改动：保留二维部分，修改导入和定理名，将同向平移改成互补反射并处理自然数截断与例外素数。

补充 BlueCrossAll.lean：lean -j2 -o BlueCrossAll.olean BlueCrossAll.lean；Lean 4.36.0 退出 0，三标准公理。RH_cross_all 在同样 N≥2、2·2^J≤X 下覆盖全部 0≤k<J。取最小满足 0<r 且 log N≤2^r 的 r，则 2^r≤4log N。小 k<min(r,J) 由 Chebyshev 和 Cauchy 控制，逐层 ≤70·2^k N log N，几何求和 ≤280 N log²N；余部正是 RH_cross_tail。short_energy 基于项目 BlueCenteredPhysical.cheb 改写为只含真素数的 core 0。