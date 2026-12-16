# 固定截距三角和的有理方向跳幅

2026-12-13。纸面推导，无需 RH。沿用 SlopeTrace.md 的 S_N(s)，f=Lambda-1，L=log(2N)。取约分的 p/q，记 J(p,q)=S_N(p/q)-S_N(p/q+)，即经过这个方向损失的带符号质量。

## 结论

1. 对 1<=H<=sqrt N，去掉正中心，有

    sum_{0<|p/q-1|<=H/N} |J(p,q)|^2 << N (H+log L) L^2.         (1)

   因而 H>=log L 时为 O(N H L^2)。中心本身 J(1,1)=S_N(1)-S_{N-1}(1)，由二素数上界筛为 O(N log log(3N))。

2. 对 [1/2,2] 全部有理方向，有

    sum |J(p,q)|^2 = (3/4+o(1)) N^2 log^2 N.                    (2)

   这里统计阶梯函数各跳幅的平方，并非整个阶梯高度的平方。所有非零跳点都是有理数。式 (1) 不控制相邻跳点的交叉项，对原 S_N(1) 的估计未改进。

## 共同分解

边界整点恰为 (N-pk,qk)，1<=k<=K=floor((N-1)/p)。只考虑 K>=1。q>=2 时

    J = A - B + C,
    A=Lambda(q) f(N-p),   B=sum_{k<=K} f(N-pk),
    C=sum_{2<=k<=K} Lambda(qk) f(N-pk).

C 非零要求 q=r^i、k=r^j，r 素数且 i,j>=1。故 |C|<<L^2，因 sum_j log r<=log(2N)。并且 r^(i+1)<=2N。所有可用 q 至多 O(sqrt N L) 个，q<=2N；故全域 sum C^2 << N^(3/2)L^5。在局部窗内每 q 只有 O(H) 个可能 p，故 sum C^2 << H sqrt N L^5 << NH。q=1 时全域只有 p=1,2；两线用标准两线性式上界筛处理素数对（p=2 时 N 偶则第一变量为偶，直接处理），高次幂耗费 O(sqrt N L^2)，单个 Lambda 和由 Chebyshev 支付 O(N)。两线的局部修正至多常数乘 prod_{r|N,r>2}(1+1/(r-2)) << log log(3N)，最后一步用 Mertens 及 r>log N 的因子乘积有界。局部窗不含 q=1（N 足够大）。

## 局部窗

写 j=p-q 非零，则 |j|<=2H，q>=N/H，p>=N/(2H)。由 |f|^2<=O(L)(1+Lambda) 及 Lambda(q)^2<<L Lambda(q)，

    sum A^2 << L^2 sum_{0<|j|<=2H} sum_{1<=q<N-j} Lambda(q)(1+Lambda(N-j-q))
             << N L^2 (H+log L).

最后一行用二素数上界筛和局部修正的区间求和。对每个 N-j，大于 L 的素因子最多 O(L/log L) 个，相关因子乘积一致有界。把余下乘积按奇平方自由 d 展开，权 g(d)=prod_{r|d}1/(r-2)，仅取素因子均不超过 L 的 d。sum g(d)/d 有界，sum g(d)<<log L 由 Euler 乘积和 Mertens 得到。每个 d 命中 O(H/d+1) 次。高次幂如上。

对 B，按 P<=p<2P 分段，P>=N/(4H)。每 p 有 O(HP/N) 个 q。由 Cauchy 与 |f|^2 界，

    sum_{本段} B^2 << H L sum_{k<=N/P} sum_{P<=p<2P,pk<N}(1+Lambda(N-pk)).

内和 << P k/phi(k)。当 (N,k)=1 时用 Brun-Titchmarsh，模数 k 的区间长度可扩大至 2Pk，log P 与 L 同阶；高次幂在此等差数列中需另计。整个 [1,N] 上高次幂质量 O(sqrt N)=O(P)，足够。若 (N,k)>1，非零 Lambda 仅可能为同一素数的幂，花费 O(L)。由 sum_{k<=Y} k/phi(k)<<Y（展开平方自由因子）得每段 O(NHL)，总计 O(NHL^2)。这证明 (1)。

## 全域主项与余项

先算 A。忽略互素条件时，按 a=N-p 求和，q 在 [p/2,2p] 内。素数定理与分部求和给 sum_{n<=x} Lambda(n)^2 ~ x log x，sum_{n<=x} f(n)^2 ~ x log x。故归一化后为面积 int_0^1 (2x-x/2) dx=3/4；严格地可先在固定矩形上用两个一维极限，再以上下矩形和夹逼。非互素而 Lambda(q) 非零时 q=r^i 且 r|p，计数至多 sum_{r<=2N} (N/r) O(L)=O(N L^2)，乘 L^4 可忽略。

对 B，令 T=exp(L^(2/3))。p>N/T 时平凡界 |B|<<NL/p，每 p 的 q 有 O(p) 个，总平方 O(N^2 L^2 log T)。这里需要额外节省，改用局部窗证明中按 k 求和的技巧：每段 q 数 O(P)，故段成本 O(N^2 L)，共 O(1+log T) 段，得 O(N^2 L^(5/3))。p<=N/T 时，若 (N,p)=1，用 Brun-Titchmarsh 得素数一次幂部分 << (N/p)(p/phi(p)) L/log T；非互素时同上。对高次幂不能把 O(sqrt N) 用到所有 p。令 E_p=sum_{k<=K} e(N-pk)，其中 e 仅留高次幂。则 E_p<<NL/p，且 sum_{p<N} E_p<=sum_{m<N}e(m) tau(N-m)<<N^(1/2+o(1))，所以 sum p E_p^2 << N^(3/2+o(1))。最后 sum_{p<=N}(p/phi(p))^2/p << L，由展开非负平方自由因子及局部因子 1+O(1/r^2) 得到。总计 sum B^2 << N^2 L^(5/3)。结合 C 与 q=1 的界，三角不等式给 (2)。

## 引用与灵感

局部二素数上界筛参见 lane3/BluePair.lean 的 all_pair_upper 与 lane2/SeriesResidual.md 第 2 节。p=2 的双线性式使用通常的 Selberg 上界筛，相关背景 https://arxiv.org/abs/math/0405581 。光学与结构因子灵感来自 https://arxiv.org/abs/1804.06279 和 https://github.com/For-a-few-DPPs-more/structure-factor 。未采用素数对猜想。这里的跳幅平方和是自行定义的量，不是论文中的结构因子。
