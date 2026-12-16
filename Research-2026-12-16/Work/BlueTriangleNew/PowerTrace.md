# 高次素数幂的几何迹估计与尖锐三角和修正

2026-12-13，普通 RH 下纸面推导。N 为整数，L=log(2N)。记 f=Lambda-1，F(t)=sum_{m<=t} f(m)，非正处补零；e(p^j)=log p (j>=2)，其余为零；g=f-e。Q(u,v;N)=sum_{a+b<=N}u(a)v(b)，S_u=Q(u,u;N)。

## 1. 绝对值估计

对每个 N 和每个实 r>=1，

    (N^(-1/2) sum_{m<=N} e(m) |F(N-m)|^r)^(1/r) << r^2 sqrt N.   (1)

特别是 Q(f,e;N) 逐项取绝对值（先合并 f 前缀）仍为 O(N)，去掉所有高次素数幂使三角和变化 O(N)。

证明。令 nu 在 N-m 处赋质量 e(m)/sqrt N，总质量 O(1)。任意 h 个连续整数上，nu(I)<< (h/N)^(1/4)：h<=sqrt N 时平方底数至多 1+sqrt h 个，其余每个指数至多 1+h^(1/3) 个，合计 O(sqrt h L^2/sqrt N)，可吸收对数；h>sqrt N 时立方及以上总质量 O(N^(-1/6)L)，平方底数落在长度至多 sqrt h+1 的区间，Brun-Titchmarsh 给加权质量 O(sqrt(h/N))。

令 H 为 [N,2N) 的二次幂，A_h(t) 为 F 在 t,...,t+h-1 的平均。Cramer 均方给 |A_H|<<sqrt N。写 D_h=A_h-A_{2h}。由 Jensen 与 lane5/GlobalAdd.lean 的 RH_all_D，

    |D_h(t)|^2 <= (4h)^(-1) sum_{i=t}^{t+h-1}|F(i+h)-F(i)|^2,
    ||D_h||_infty << sqrt N (1+log(H/h)),
    ||D_h||_{L^2(nu)}^2 << N (1+log(H/h))^2 (h/N)^(1/4).

最后一式交换求和，每个 i 仅遇到一个 h 窗。对 r>=2 插值，h=H/2^j 各层代价 O(sqrt N (1+j) 2^(-j/(4r)))，求和得 (1)；小 r 用有限质量。此法也适用于任意总质量有界、满足 nu(I)<< (h/N)^delta 的正测度，常数依赖 delta>0。

## 2. 保留符号的展开

定义 R_k(N)=sum_{a<=N} f(a)(N-a)^(1/k)，以及 C_23=int_0^1 (1-x^2)^(1/3) dx。则

    Q(f,e;N) = R_2(N)+R_3(N)+O(N^(3/4)L^3),                         (2)
    S_g(N)-S_f(N) = pi N/4 + 2 C_23 N^(5/6)
                      - 2 R_2(N) - 2 R_3(N) + O(N^(3/4)L^3).       (3)

R_k 为单变量项，RH 下 O_k(N^(1/2+1/k))。例如直接把 (1) 的测度换为 t=N-x^k 上 dx/N^(1/k) 的推前，先将 t 向下取整，窗质量至多 (h/N)^(1/k)，再用 R_k=int_0^(N^(1/k)) F(N-x^k) dx。

关键的实际抵消是，对每个固定整数 k>=2，

    |sum_{a+b^k<=N} f(a) f(b)| <<_k N^(1/2+1/(2k)) L^3.           (4)

以下从整数差分证明，既无平滑截断也无需外加零点假设。记 v_k(b^k)=f(b)，别处为零，V(i)=F(floor(i^(1/k)))，i<=0 时为零。固定 M=8N。对序列 U 定义

    E(U)=sum_{-M<=x<y<=M} |U(y)-U(x)|^2/(y-x)^2.

由 RH_all_D 对步长 d 求和，以及负半轴跨界部分由 sum_{i<=M} F(i)^2/i << M（Cramer 分块），E(F)<< N L^3。下面证明 E(V)<<_k N^(1/k)L^3。

把正整数按 I_b=[b^k,(b+1)^k) 分格。格 c>=b+2 时，所有格对的核权重和至多

    |I_b||I_c|/(c^k-(b+1)^k)^2 <<_k 1/(c-b)^2,

因为分母开方至少 (c-b-1)c^(k-1)。故跨非邻格部分由长度 floor(M^(1/k)) 上的 E(F) 型估计控制。邻格隔公共端点，每个距离 d 至多 d 对，核和 O(L)，乘 sum |f(b+1)|^2 << M^(1/k)L^2 即可。跨非正轴部分每格权重 O_k(1/b)，由 Cramer 同样控制。这就是半阶能量在变速网格下的离散估计。

再记 B_h U(i)=U(i)-U(i-h)。对 h=1,2,4,...,H/2 有

    sum_h h^(-1) sum_{i=1}^{4N}|B_h U(i)|^2 << E(U).

证明：h>=2 时在 i-h 到 i 之间对中点 i-j（h/4<=j<=3h/4 的整数）插入差分并平均。每个距离 d 落在 [h/4,3h/4]，所得系数 O(1/h^2)，只覆盖常数个 h。h=1 直接计。

Q(f,v_k;t) 在 t=N,...,N+2h-1 上后半平均减前半平均恰为

    h^(-1) sum_i B_h F(i) B_h V(N+2h-1-i).

沿左半平均逐层展开，跨 i,h 用 Cauchy 得 O(sqrt(E(F)E(V)))。根平均是 (F*V)(N+H-1)/H 减 (F*V)(N-1)/H。因 sum_{i<=4N} V(i)^2 <<_k N^(1+1/k)（按格长乘 Cramer），根平均 O_k(N^(1/2+1/(2k)))，证毕。

## 3. 端点及重数

令 w_k(b^k)=Lambda(b)。e-w_2-w_3 只在指数至少 5 的素数幂上有值，指数为 6 的倍数时修正重复计数，一范数 O(N^(1/5)L)。与 f 作三角和可由 von Koch 界支付 O(N^(7/10)L^3)。Q(f,w_k) 由 (4) 加 sum f(a) floor((N-a)^(1/k)) 给出。取整误差不能按 a 逐项估计：令 u(x)=1_{x 为正 k 次幂}-[x^(1/k)-(x-1)^(1/k)]，前缀模至多 1，至 4N 的一范数 O_k(N^(1/k))。长度 h 的滑窗和平方总量因而 O_k(h N^(1/k))，同上半平均展开与 f 配对耗费 O_k(N^(1/2+1/(2k)) L^2)，根平均 O(sqrt N)。于是得 (2)。

最后 Q(e,e) 中上述修正耗费 O(N^(7/10)L)，Q(w_3,w_3)=O(N^(2/3))。对 Q(w_2,w_k)，先以 psi(y)=y+O(sqrt y L^2) 替换内层，再对外层单调权分部求和，误差 O(N^(1/2+1/(2k))L^2+N^(1/4+1/k)L^2)。k=2,3 分别给四分之一圆及 C_23 的面积项。展开 S_g 即得 (3)。

## 范围

真实高次幂项在原项目已能用 von Koch 付 O(N L^2)。本轮精度提高至 O(N) 并给出有符号展开。对 k=1 两个能量同阶，证明仍给 N L^3，最难的素数与素数抵消没有解决。这里没有主张文献首创或完整 Lean 验证。

几何启发：临界半阶空间上的复合算子 https://arxiv.org/abs/1705.01279 。邻近数论工作：Languasco-Zaccagnini 的 Cesaro 加权素数幂问题 https://arxiv.org/abs/1806.04930 。另检查了 https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Vertex/FreeFermion/Wick.lean 的费米交换思路；原核对称，未用作证明输入。
