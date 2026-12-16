# 真实素数与自适应尖峰的交叉项：全尺度最大均方和尾界

2026-12-13。沿用 OddPeak.md 的整数约定。纸面证明，假定普通 RH。
本节处理一条由真实数据提取的尖峰链与完整 f 的乘积。位置可以在看到 n 后选取。

## 1. 定理

X=2^J 足够大，L=log(2X)，n 在 [X,2X)，p 在 [X/4,2X]，均为整数。
f=Lambda-1 限于 1 到 4X，F 为其前缀，负指标补零。以下 r,h 均取二次幂，
1<=r<=X/16，1<=h<=X/2。可将 r 限于 OddPeak 的 r>=sqrt X。

    A_r(p)=(2r)^(-1) sum_{j=-r}^{r-1} F(p+j),  b_r=A_r-A_{2r},
    U_p=sum_r b_r(p) a_r(.-p),  H_r(q)=(a_r*F)(q),
    G_rh=(P_h-P_{2h})*H_r,  ell_r=1+log(4X/r).

定义强于实际交叉项的量

    M(n)=sum_r max_p |b_r(p)| ( |H_r(n-p)| + sum_h |G_rh(n-p)| ).

最大值作用于整个乘积。由 OddPeak (1) 和双线性，

    max_p ( |S_{U_p,f}(n)| + X sum_h |g_h(U_p,f;n)| ) <= M(n).

即使每个 r 分别选择位置、删去任意尺度或对系数逐层变号，也满足同一上界。
记 M_{<=R} 为上式只取 r<=R。则对 1<=R<=X/16，

    ( X^(-1) sum_n M_{<=R}(n)^2 )^(1/2) << sqrt(XR) ell_R^2.       (1)
    ( X^(-1) sum_n M(n)^2 )^(1/2) << X.                           (2)
    X^(-1) # { n : M(n) >= t X } << exp(-c t^(1/3)),  t>=1.      (3)

特别取 t=B L^2 得比例 O(exp(-c B^(1/3) L^(2/3)))，B>=1。
对固定 n，若 r>X exp(-L^(2/3))，该段本身的贡献一致为 O(XL^2)。
还可对每个固定 n 同时估计所有位置的平方和，见第 4 节。

## 2. 两个支持估计

所有二范数为整数计数范数。用 lane5/TruePersistence.md 第 1 节的 RH 盒子输入

    ||F(.)-F(.-r)||_2 << sqrt(Xr) ell_r

在上端不超过 4X 的范围成立。令 D_r(x)=F(x)-F(x-r)，则

    H_r(q)=r^(-1) sum_{j=0}^{r-1} D_r(q+j),
    H_r(q+1)-H_r(q)=(D_r(q+r)-D_r(q))/r,
    b_r(p)=(H_r(p-r)-H_r(p+r))/4.

最后一式来自将四个相邻长度 r 的平均依次写为 A,B,C,D，差为 (B-A+C-D)/4。
因此对 W=b_r,H_r 都有

    ||W||_2 << K,  ||Delta W||_2 << K/r,  K=sqrt(Xr) ell_r.        (4)

这里 Delta 是向前差分。对 H_r 可在 [-3X,3X] 取范数，b_r 在 [0, 2X+2r] 即可。
对 G_rh 只需 q=n-p 及其 r 格扩张，即 [-X-r,7X/4+r]，卷积半径小于 X，
所有涉及的 H_r 和差分仍在上述范围。无须在硬上截口以外使用 RH 输入。

将整数按 [ir,(i+1)r) 分格，记 W_i^* 为格上模的最大值，只取与所需区间相交的格。
每格选平方最小点，沿格内求差，得到

    sum_i (W_i^*)^2 <= ||W||_2^2/r + 2 ||W||_2 ||Delta W||_2.      (5)

这里平方差用 |a^2-b^2|<=|a-b|(|a|+|b|)，再用 Cauchy，范数覆盖完整格。
因此 b_r,H_r 的格最大值向量二范数均为 O(sqrt X ell_r)。

对 h<=r，P_h-P_{2h} 零质量及平移差给出 ||G_rh||_2 << (h/r)K，
||Delta G_rh||_2 << K/r。代入 (5) 得格最大值向量二范数 << sqrt X ell_r sqrt(h/r)。
对 h>r，利用 P_h 的整数差分一范数 2/h 及卷积交换，得

    ||G_rh||_2 << K,  ||Delta G_rh||_2 << K/h.

此时 (5) 的第一项尚无衰减，需再用 H_r=a_r*F 的零质量。写

    H_r(q)=r^(-1) sum_{j=0}^{r-1} [F(q+j)-F(q+j-r)].

在 P_h*H_r 中将长度 r 的差移到 P_h 上。具体地，P_h 是两个长度 h 的
归一化正反盒卷积；一个盒子取长度 r 的差，等于长度 r 的盒子取长度 h 的差，
保留原分母 h。故 ||P_h*H_r||_2 << (r/h) sqrt(Xh) ell_h。
同理 P_{2h}，其中 2h>X/8 时可用 Cramer 前缀均方，所有指标至多 4X。
更直接地，定义 B_h^- F(q)=h^(-1) sum_{j=0}^{h-1}F(q-j)，则

    B_h^- D_r(q)=h^(-1) sum_{j=0}^{r-1}D_h(q-j).

对 2h=X 时取相同公式，最右指标在 q+r+2h 以内。故
||G_rh||_2 << sqrt(r/h) K。代入 (5) 得格最大值向量二范数 << sqrt X ell_r sqrt(r/h)。
两端几何级数可求和，故对 V_r=|H_r|+sum_h |G_rh| 有

    ||b_r^*||_2 + ||V_r^*||_2 << sqrt X ell_r.                   (6)

## 3. 乘积的位置选择与指数尾

记 U_i=b_{r,i}^*，V_j=V_{r,j}^*。若 n 在 k 格，p 在 i 格，n-p 必在 k-i 或 k-i-1 格。
令 m_r(n)=max_p |b_r(p)| V_r(n-p)。于是

    sum_n m_r(n)^2 <= 2r (sum_i U_i^2)(sum_j V_j^2) << r X^2 ell_r^4.

用的是 max 的平方至多各格平方和，按 n 的格求和后两个向量分离。
Minkowski 和 sum_{r<=R} sqrt r ell_r^2 << sqrt R ell_R^2 证明 (1),(2)。
又 (6) 给出 m_r(n) << X ell_r^2。按 j=log_2(X/r) 分层，j<=k 的总量
至多 C X (1+k)^3；j>k 的均方根由 (1) 至多 C X 2^(-k/2)(1+k)^2。
对充分大 t 取 k=floor(c0 t^(1/3))，c0 足够小使第一段至多 tX/2，
第二段用 Chebyshev 即得 (3)。若 k>=J 则第二段为空。小 t 调整绝对常数。

## 4. 固定中心的逐点结论与边界

对固定 n 定义 M_p(n)=sum_r |b_r(p)| V_r(n-p)。在每个 r，按 p 格用 Cauchy，

    sum_p |b_r(p)| V_r(n-p) <= 2r ||b_r^*||_2 ||V_r^*||_2 << r X ell_r^2.

故 sum_p M_p(n) << X^2，对每个 n 都成立。联合格最大值界还给出
sum_p M_p(n)^2 << X^3（先逐层用无穷范数乘一范数，再用 Minkowski）。
进一步，对 j>k 的短半径部分，其位置一范数至多 C X^2 2^(-k)(1+k)^2。
对 j<=k 仍用上一节逐点界，按同样方法选 k，于是对每个固定 n 一致有

    X^(-1) # {p : M_p(n)>=tX} << exp(-c t^(1/3)),  t>=1.        (7)

特别是可对每一个 n 同时选 p 和 q=n-p 都在 [X/4,2X]，使
M_p(n)+M_q(n)<<X，因为可选整数有至少 X/2 个。若还要求 p 是素数，
普通 RH 的素数定理给出至少常数倍 X/L 个选择，取 t=C(1+log L)^3，
对 p,q 两次用 (7)，可取 M_p+M_q << X(1+log L)^3。
此处 q 不要求是素数。

这一估计控制真实交叉项，尚未控制余项与余项的乘积。选普通位置使交叉项小，
并不能保证该位置恰是欲提取的最大尖峰。式 (3) 则允许每个尺度各自选最坏位置，
且只约束异常中心的数量。OddPeak 的反例说明仅凭这组均方输入应保留该区别。

输入来源：本目录 OddPeak.md、lane5/TruePersistence.md。GitHub 另核对
https://github.com/AIOvernight/rh-prime-error/blob/main/RHPrimeError/Sharp/Main.lean
中 von Koch 的接口；没有使用其外部依赖。本文的格最大值及乘积证明为独立推导。
