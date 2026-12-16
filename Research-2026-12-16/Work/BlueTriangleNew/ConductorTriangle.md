# 整数锐三角和：导子正交与非同频的直接抵消

2026-12-13。纸面推导。N>=3，L=log(2N)，e(x)=exp(2 pi i x)。
目标 S(N)=sum_{a,b>=1,a+b<=N}(Lambda(a)-1)(Lambda(b)-1)。
本文不使用 GRH、对关联或函数域等分布猜想。部分估计不需 RH。

## 1. 真实有限展开和结论

令 c_q(m)=sum_{x in R_q}e(mx)，R_q 是 (-1/2,1/2] 内分母恰为 q 的既约分数。
对 2<=q<=N 取

    b_q=sum_{k<=N/q} mu(kq) log(N/(kq))/(kq),   U=sum_{q=2}^N b_q c_q.

由 1_{d|m}=d^(-1) sum_{q|d} c_q(m)，以及 Möbius 反演，1<=m<=N 上精确有

    Lambda(m)-1=U(m)+b_1-1-log N 1_{m=1}.

这里 b_1 由同一公式定义。使用本项目 lane1/BlueCoprime.lean 的 coeff_smooth：
|b_q|<=7/phi(q)，因为所有素因子均整除 q 的整数倒数和为 q/phi(q)。

**精确消去常数通道。** 令 c=(1-b_1)/(sum_{N<d<=2N}1/d)，则 |c|<=16。
将 b_q 在 q>N 处补零，改用 beta_q=b_q+c sum_{N<d<=2N,q|d}1/d。
新增整除函数 c sum_{N<d<=2N}1_{d|m} 在整个 1<=m<=N 上为零，beta_1=1，
且 |beta_q|<=39/phi(q)，因为新增部分至多 |c| floor(2N/q)/N。
故 V=sum_{2<=q<=2N} beta_q c_q 在所需区间严格等于 f+log N 1_{m=1}。
于是 S(N)=Tri(V,V)-2 log N sum_{m<=N-1} f(m)-log^2 N。由 Chebyshev
端点修正 O(NL)，无需 RH。以下所有结论亦对 beta 及上限 2N 成立，
故可直接对完整中心化三角形使用，不遗留常数交叉项。

记 K(x,y)=sum_{a,b>=1,a+b<=N}e(ax+by)，x,y 非零。

* 全部分母 q<=N 的同频项 x=y，按每个 q 内合并后再取绝对值，总计 O(NL)。
* 对 2<=Q<=N，非同频项 x!=y、q,r<=Q 的带符号总和为 O(Q^2 log(2Q))。
  特别 Q=sqrt(NL) 时为 O(NL^2)。此结论还允许每边独立给每个分母乘任意
  模不超过 1 的系数。证明保留分子符号，未对任意分子掩码作此断言。
* 对分母很不平衡的部分，任意 Y>=2，qr<=Y 的非同频项按每个 (q,r) 合并后
  取绝对值，总计 O(Y log^3(2Y))。取 Y=N/L 也在 O(NL^2) 内。

先取方形，再从双曲线删掉重叠的分母对，最后取剩余同频项，三者可同时使用。

## 2. 函数域启发及同频项

Keating–Rudnick 用反转多项式把短区间接到同余类。这里迁移的是按精确导子
分组及完整周期正交。整数有进位，未采用数字反转保持乘法的假设。
在 l=lcm(q,r) 上，sum_{a=1}^l c_q(a)c_r(m-a)=l 1_{q=r} c_q(m)。
这由有限几何和直接得到。锐三角形内第 m 条线长度为 m-1，完整周期之外仍有尾段。
实际计算下面使用精确几何和，同时保留尾段。

若 x=y，sum_{x in R_q}K(x,x)=sum_{m=2}^N(m-1)c_q(m)。由
c_q(m)=sum_{d|q,d|m}d mu(q/d)，每个前缀绝对值 <=sigma(q)=sum_{d|q}d，
因为 q>1 时线性项精确消去。分部求和代价 O(N sigma(q))。
令 w(q)=q/phi(q)。sigma(q)<=q w(q)，任意固定 k>0 有 sum_{q<=Q} w(q)^k <<_k Q：
展开 w(q)^k=prod_{p|q}(1+O_k(1/p))，对平方自由除数求平均，得到收敛乘积。
故 sum |b_q|^2 N sigma(q) << N sum w(q)^3/q << NL。

## 3. 同量级频率：保留 Hilbert 核的符号

设 z=e(x), w=e(y), D(x)=z/(1-z)。对 x!=y 精确有

    K(x,y)=D(x)D(y) - D(y) w^N (z/w)/(1-z/w)
                       - D(x) z^N (w/z)/(1-w/z).                 (1)

这是生成函数 zw t^2/((1-t)(1-zt)(1-wt)) 在 t^N 的系数。
按 t/2<|x|<=t，t=1/2,1/4,... 分带。对相同或相邻带，记较大端为 t。
任一分母贡献的分子数 <=2qt，非空时 qt>=1。每带系数绝对值和 << Qt。
故 D(x)D(y) 的绝对成本每带 O(Q^2)。

对其余两项用 D(s)=-1/2+(i/2)cot(pi s)。在 |s|<1 上 cot(pi s) 减去
pi^(-1) sum_{k=-1}^1 1/(s-k) 后有界。常数余项每带代价 O(Q^2)。
对 k=0 用 Montgomery–Vaughan 带权 Hilbert 不等式，取 delta_x=1/(qQ)，
因为任意两个不同既约分数的距离至少 1/(qr)。对 k=±1，把第二份频率平移 k，
两份集合不交，仍有该间距；用不交支撑向量取出交叉块。去掉 x=y 时另付有界核成本。
在一个带内

    sum_x |b_q|^2/delta_x << sum_{q<=Q} qt w(q)^2 qQ/q^2 << t Q^2.

带有 D(y) 的一边再付 O(1/t) 的范数因子。故每对相邻带的双线性成本 O(Q^2)，
总计 O(Q^2 log(2Q))。此处用的是 Anthropic zeta23 的 PPOffDiag 思路：
把振荡移入两侧系数，避免对差分母逐项取绝对值。

## 4. 不同量级频率：正负分子合并

固定 q,r，按 |x| 落在 t 带、|y|<=t/4 分组，另一方向交换变量。
以下估计用 w_q=q/phi(q) 记算术权。对任意对称区间或对称环带 I，任意整数 M，

    |sum_{x in R_q intersect I} D(x)e(Mx)| << sigma(q).           (2)

证明：D(x)=i/(2 pi x)+O(1)。正负配对，主项为常数乘 q sum sin(2 pi M a/q)/a，
只取 (a,q)=1。容斥后代价 << q sum_{d|q}1/d=sigma(q)，因为任意区间的
sum sin(j theta)/j 一致有界（在 1/||theta/(2pi)|| 处分段，前段用正弦小量，
后段用几何和与分部求和）。q=2 的单点直接处理。

在 (1) 中 D(y-x)=-D(x)-1+O(|y|/t^2)，D(x-y)=D(x)+O(|y|/t^2)。
为避免对 D(y) 的误差累加损失，直接按 (1) 中的顺序分组：
对含 D(y) 的项，用 D(x-y)=D(x)+O(|y|/t^2)，其误差每对 O(1/t^2)；
含 D(x) 的项本来就为 O(1/t^2)。每组有 O(qr t^2) 对。剩余两项均为分离乘积，
用 (2) 得每组 O(sigma(q)sigma(r))。乘 |b_q b_r| 后为 O(w_q^2 w_r^2)。
每对分母至多 O(log(2 min(q,r))) 组。方形内求和即得远频所需界。

## 5. 悬殊分母的独立估计

对同带或邻带固定 q,r。若 t>=1/8，差频到最近整数的非零距离为 k/l，
l=lcm(q,r)，每个差频至多 gcd(q,r) 对，故倒数和 << qr log(2qr)。
若 t<1/8，按有符号分子 a,b 分组，差为 (ar-bq)/(qr)，令 g=gcd(q,r)。
设 q<=r（可交换），固定非零 k=(ar-bq)/g，每个 k 的解数 O(1+tg)。
当 tg>=1 时给出倒数和 O(t qr log(2qr))。当 tg<1 时不能直接丢掉 1。
因此该段改为对分母平均，以下给出细节。

令 q~A,r~B 表示 [A,2A),[B,2B)，tA,tB 至少常数。固定分子 |a|~tA,|b|~tB，
令 d=gcd(|a|,|b|)。固定非零 k=(ar-bq)/d 时，分母解数 O(1+d/t)=O(d/t)。
故不带权的 sum_{q,r} 1/|ar-bq| << log(2AB)/t。为处理 w_q w_r，需保留
除数权；这里给出可直接核对的保守版本：w_q w_r << (1+log log(3AB))^2
由 Mertens 得。乘两个 b 和 1/t，再求 O(t^2 AB) 个分子对，得到每带
O(AB log(2AB)(1+log log(3AB))^2)。因此先得带慢因子的上界。

去掉慢因子：既约性给出 gcd(ar-bq,qr) 的所有质因子恰是 q,r 的共有质因子。
更直接地，在分母解线上取参数 j，q=q0+(a/d)j，r=r0+(b/d)j。
由 (a,q)=(b,r)=1，任何整除步长的素数在相应分母上都被排除。
在长度 O(d/t) 的参数段内，只要 d/t>=log^4(2AB)，展开
w_q^2=sum_{s|q} c_s，c_s>=0，c_p=(1-1/p)^(-2)-1，平方自由支撑。
对可用 s，命中至多 O(d/(ts)+1) 次，sum_{s<=2A}c_s<<log^2(2A)，
sum c_s/s<<1。因此 sum_j w_q^2 << d/t，w_r 同理，Cauchy 即可。
若 d/t<log^4(2AB)，必有 t>log^(-4)(2AB)，只有 O(1+log log(3AB)) 个带，
用上段保守界，总附加慢因子被一个 log(2AB) 吸收。
故每个分母盒的全部非同频项按分母对取绝对值后为 O(AB log^2(2AB))。
对 AB<=Y 盒求和为 O(Y log^3(2Y))。此法也适用于切断盒内任意分母对。

## 6. 证明范围

采用 beta 后，剩下 x!=y、max(q,r)>sqrt(NL)、qr>N/L 的带符号总和。
该区仍含密集频率对，本文没有给出其目标上界。未作 Lean 形式化。

来源：本地 lane1/BlueCoprime.lean、lane1/BlueRoughTail.lean；
Keating–Rudnick https://arxiv.org/abs/1204.0708 ；
Anthropic https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/PrimeSideB/PPOffDiag.lean
及同提交 Zeta23/Hypotheses.lean 的 MVHilbert、Zeta23/MV/Final.lean 的 mv_hilbert。
