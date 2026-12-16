# 用相邻窗口的素数差研究 Goldbach 中心三角和

2026-12-12，接续 FixedMid.md。Lean 入口为 TriangleHaarFar.lean 的 TriangleSharp.rh_far_iff。原题 L-goldbach-centered-triangle-log-saving 仍开放。

## 剩下的问题是什么

记 u=1+log N。N≥3 时取符合以下条件的整数 L，令 H=2^L。L>0 时 X=2H，L=0 时 X=0。条件是 u²X≤N、N≤4u²H 和 L≤⌈log₂ N⌉。choose_hscale 证明这样的 L 总存在。

每个 h=2^k，0≤k<L，令

    D_h(i) = Σ_{i−h<p≤i} log p − Σ_{i−2h<p≤i−h} log p，i>X
    D_h(i) = 0，i≤X

两段的 p 都只取素数。对每个 M，把 Σ_{i=0}^M D_h(i)D_h(M−i) 展成有序素数对 (p,q) 的和，删去 |p−q|≤⌊(log N)²⌋ 的项，记结果为 F_h(M)。证明下面的式子对所有 N 和允许的 L 一致成立，即可解决核心剩余估计。

    | Σ_{k<L} [11 F_h(N) + 8 F_h(N−h) + 2 F_h(N−2h)]/(12h) | ≪ N log² N.

这就是 DistinctHaarBound。每个参与的素数都大于 X/2。两个相邻等长窗口相减使常数项精确消失。符号来自两个素数分别处于哪个半窗，三个外系数都是正的。

## 为什么会出现 11、8、2

记 A(N) 为官方三角和，B(n)=Σ_{j=0}^n A(j)，负下标取零。用

    V_h = [11 B(N) −18 B(N−h) +9 B(N−2h) −2 B(N−3h)]/(6h).

令 x 表示往前移 h 个位置，P(x)=11−18x+9x²−2x³。直接展开有

    2P(x)−P(x²) = (1−x)^4 (11+8x+2x²).

每个相邻窗口之差相对于前缀和产生 (1−x)²。两个因子恰好给出四次方。cubic_double 在原始 Λ−1 数据上证明 V_h−V_{2h} 的精确反射卷积表达式，cubic_series 在 k 上求和。最短尺度 V₁ 与 A(N) 的误差由两条单行和控制，最长尺度 V_H 用前缀误差均方控制。N=2 在 sharp_iff 中单独核验。

## 哪些估计已经落实

1. haar_transfer 控制从原权重到去掉端点和高次素数幂后的误差。逐尺度先取绝对值，之后相加仍是 O(N log² N)。
2. integral_J 把连续增量积分精确写成离散和。prefix_double 把区间分成两半，用后半段与前半段之差控制前缀均方。在 M=h 时，SelbergInput 给出增量平方和 ≤Ch²，递推得到任意 m 的前缀平方和 ≤8Cm²。由此省去了独立的 Cramér 输入。
3. sparse_cost 允许对每条 p+q=m 任意指定至多 2(1+log N)² 个有序对删除。固定窗口内偏移 d,e 后，p=i−d、q=M−i−e，故 p+q 固定，且 i 到 p 单射。偏移组合只有 4h² 种。每尺度删 B 个指定位置的代价至多 7hB log² N。几何求和给出总误差 ≤7N log² N。kept_iff 核验了最终严格间距条件。
4. rh_far_iff 给出双向归约。唯一显式分析前提是 RH 推出 SelbergInput。该前提在纸面上由 Goldston–Yang《The Average Number of Goldbach Representations》引理 6 式 (6.4) 得到，见 https://arxiv.org/pdf/1601.06902 。因为 M≥h，log(2M/h)≤1+log(M/h)。这里尚未把从 RH 推出该文献估计的证明写入 Lean。

## 后续最需要的突破

在实际素数上证明 DistinctHaarBound。两段区间等长只保证常数抵消，直接对每个反射卷积使用均方和 Cauchy 仍然会多一个 log N。需要控制保留下来的不同素数对的符号相关性。这个缺口和 RH 到 SelbergInput 的形式化缺口分开记录。没有提交官方裁决。

## 本地复核

在已有 TriangleFixedMid.olean 的目录中，按顺序用 ./check-renyi.ps1 加模块名编译。

    TriangleHaar TriangleHaarEnergy TriangleCubicEnds TriangleHaarCost
    TriangleHaarTarget TriangleOneInput TriangleSelbergIntegral TriangleHaarScale
    TriangleHaarIff TriangleHaarOffsets TriangleHaarSparse TriangleHaarFar
