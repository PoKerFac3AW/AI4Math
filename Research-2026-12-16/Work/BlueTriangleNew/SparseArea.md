# 稀疏单位改权的三次对数律

2026-12-13。普通 RH 下的纸面推导，未做 Lean 核验。这里估计的是原三角和的变化量。原序列本身的逐点界仍为本项目原来的三次对数界。

记 Q(u,v;t)=sum_{i,j>=1,i+j<=t} u(i)v(j)，S_u(t)=Q(u,u;t)，f=Lambda-1。
N 为充分大的二次幂，sqrt(N)<=M<=N，R=M/sqrt(N)。考虑仅在 [1,N] 中至多 M 个素数上非零、值为正负 1 的 a，要求对所有长度 1<=h<=N 的整数区间 I 有

    |sum_I a| <= C sqrt(h) ell(h),   ell(h)=1+log(N/h).             (A)

C 取充分大的固定绝对常数。则

    sup_a |S_{f+a}(N)-S_f(N)|  ≍_C  N (1+log R)^3.                (1)

下界中可让权重 Lambda+a 仍非负。R 趋于无穷时构造还满足 max_t |sum_{i<=t} a(i)|=o(sqrt N)。这里的 (A) 是改变量的限制，未对真实 f 假设逐区间平方根消去。两边的常数无关 N,M。

## 上界：把总变差和小区间振幅分开

令 B_h u(i)=sum_{j=0}^{h-1}u(i-j)，非正位置补零。以下二范数只在 1<=i<=4N 计算。沿用 lane5/TruePersistence.md 第 1 节的 RH 盒均方与 Cramer 前缀均方：

    ||B_h f||_2 << sqrt(Nh) ell(h),    sum_{i<=2N} |F(i)|^2 << N^2,

其中 F 为 f 前缀。由 (A) 和 ||B_h a||_1<=hM 得

    ||B_h a||_2 <= min(2C sqrt(Nh) ell(h), sqrt(C M h^(3/2) ell(h))).

对 u=f 或 a，取 Q(u,a;t) 在 t=N,...,N+2h-1 前后两半的平均差（后减前）。逐对计数得该差恰为

    h^(-1) sum_i B_h u(i) B_h a(N+2h-1-i).

两半平均之差的一半控制长度 h 与 2h 的左端平均之差。Cauchy 给每层代价

    <<_C N ell(h)^2 min(1, sqrt(R) (h/N)^(1/4)).                  (2)

写 h=N 2^(-j)。j<=2 log_2 R 的代价按 (1+j)^2 求和，其余用几何衰减，总计 O_C(N(1+log R)^3)。长度 N 的根平均由前缀卷积 (U*A)(2N-1)-(U*A)(N-1) 除以 N 给出，U,A 为 u,a 前缀。因 (A) 给 |A|<<_C sqrt N，Cramer 和 Cauchy 给 O_C(N)。展开 2Q(f,a)+Q(a,a) 即得上界。此处上界也允许任意实 a 满足 (A) 且一范数至多 M。

## 下界：相位锁定，再把质量送到素数上

D=N/2，b=N/4，J=max(1,floor(log_2(R)/5))，K=2^J << N^(1/10)。在 0<x<=D 置

    w(x)=c sum_{ceil(J/2)<=j<=J} j sqrt(2^j/D) cos(2 pi 2^j x/D + pi/4),

其中 c 是固定小正数。令 W(t)=int_0^t w，端点以外作常值延拓。W(D)=0。用不同整数频率的正交性，同频项的平均为 sin(pi/2)/2，得

    int_0^D w(x) W(D-x) dx = c^2 D/(4 pi) sum_j j^2 ≍ c^2 N J^3. (3)

每个频率在长度 h 的区间上的积分至多常数乘 c j min(h sqrt(2^j/D),sqrt(D/2^j))，在 2^j=D/h 处分开求和得 O(c sqrt(h) ell(h))；h>D 时直接用 O(c sqrt D)。且 ||W||_infty << c sqrt D (1+J) 2^(-J/4)。

记 B=c J sqrt(K/D)，则 ||w||_infty << B，总变差 << BK。在 b<p<=b+D 处赋予实质量 z(p)=w(p-b) log p。RH 给 theta(t)=t+O(sqrt N log^2 N)（此范围内），分部求和得到每个前缀与 W(t-b) 的偏差

    << E = B K sqrt N log^2 N.

在素数顺序上分别对正负质量累计取下整，再作相邻差，负部带回负号。因 B log N=o(1)，每处所得 a 在 {-1,0,1} 内。前缀新增误差至多 2，且

    ||a||_1 <= sum |z(p)| << BN << c sqrt N J sqrt K <= M

最后取 c 足够小，利用 J sqrt K/R 一致有界。所有改权素数均大于 e。

核对 (A)：任意长度 h 的整数区间上 a 与相应积分（以整数右端点计）之差同时为 O(1+E) 和 O(1+h B log N)，后者直接对 z 计数再计取整误差。两者取小得 O(1+sqrt(h E B log N))，且 E B log N << J^2 K^2 log^3 N/sqrt N=o(1)。这也说明前缀偏差 O(1+E)=o(sqrt N)。

最后将 a 视作坐标 p-b 上的原子测度。三角形条件恰是 x+y<=D。先把内前缀换成 W(D-x)，再对外层使用分部求和（W 的总变差至多积分 |w|），故 Q(a,a;N) 与 (3) 的差至多

    O((1+E) BN) = o(N),

因为 K<=2N^(1/10)。两种改权 +a、-a 的三角和变化量的平均等于 Q(a,a;N)，至少一种的绝对变化量达到 (3) 的量级。证毕。

## 解读与来源

在 (A) 下，M=sqrt N exp(O((log N)^(2/3))) 的所有改权仍在 N log^2 N 预算内；对任意固定 0<epsilon<1/2，M=N^(1/2+epsilon) 已能产生 N log^3 N 量级的变化。构造改变了素数的精确权重，不能用于断言真实 f 也出现此量级。它给出一项定量限制：仅凭素数位置、权重正性以及容许 (A) 改动的估计，无法区分这些序列。

思路来源：Danyu Yang, https://arxiv.org/abs/1204.0112 （临界变差与面积）；项目 LacunaryOddControl.md、BluePrimeWavelets.md、lane4/PrimeDiagnostic.md（相干波和素数改权）。本轮区别在于同时限制非零位置个数、单位整数改权并匹配上下界。未作首创性判断。

本轮另核对的 GitHub 文件，均未作为外部定理输入：

- https://github.com/openai/math/blob/main/lean/OAI/Analysis/MarkovType/ReversibleMartingales.lean
- https://github.com/anthropics/formal-math/blob/main/eth/proof/rates/ClauseBound/ParityChecks/Martingale.lean
- https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/GeneralisedGaussKuzmin/SkewSpectralGap.lean
- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Erdos/P838/PosetShiftEntropy.lean
