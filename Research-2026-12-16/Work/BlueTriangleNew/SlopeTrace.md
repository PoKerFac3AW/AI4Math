# 固定截距、变化斜率的完整中心三角和

2026-12-13。普通 RH 下的纸面推导。未作 Lean 认证或首创性判断。

设 N>=2 为整数，f=Lambda-1，F(x)=sum_{1<=a<=x} f(a)，

    S_N(s)=sum_{a+s b<=N} f(a) f(b),   a,b>=1,  1/2<=s<=2.

对每个 N，若概率测度 nu 在这个区间上满足 nu(I)<=A |I|^delta，0<delta<=1，则

    ||S_N||_{L^2(nu)} << sqrt(A) N delta^(-3).                    (1)

特别地，Lebesgue 均方根为 O(N)。每个 N 都使用原始尖锐边界、真实 Lambda、所有尺度。取任意正测度集合 E（Lebesgue 长度 m），在 E 上归一化，有 A=m^(-delta)。取 delta=1/log(e*2/m)，得

    (avg_E |S_N|^2)^(1/2) << N log^3(2e/m).                       (2)

故 |S_N(s)|>u N 的斜率长度至多 C exp(-c u^(1/3))。又因 s 属于 (1-1/(2N),1] 时 S_N(s)=S_N(1)，代回 (2) 得到的仍是 N log^3 N。此处 b<=2N，整点的下一条对角线相距 1。此方法尚未节省原题的对数。

## 直线对照

PowerTrace.md 的 b^k 可以换成整数 q b，1<=q<=N。令 V(i)=F(floor(i/q))，i<=0 补零。在该笔记同一能量中，格长全为 q。跨非邻格的核和 O(1/(b-c)^2)，邻格核和 O(log(2q))，跨非正轴对第 b 格权重 O(1/b)，零号格值为零。故 E(V)<< (N/q) log^3(2N)，根平均用 sum V(i)^2 << N^2/q。原证明给出

    |S_N(q)| << N q^(-1/2) log^3(2N)   (此处扩展斜率定义至 q>=1)。

q 取约 N^(1-1/k) 即得到 b^k 的同阶结果。上轮幂次来自点数，未检测到额外曲率收益。

## 两个 RH 输入

以下 L^2 若无标注均按 Lebesgue 测度。取 u=log s。将 b 轴的离散减项换成 dx，记 dM=sum Lambda(b) delta_b-dx。在 x>0 上

    S_N(s) = int F(N-sx) dM(x) + O(N).

误差恰为 sum_{a<=N} f(a) {(N-a)/s}，用 Chebyshev 控制。x<=4 的任意有界截口总成本 O(N)。其余用光滑二进分割 w(x/B)，w 支撑在 (1/2,2)，B>=4，B<=4N，遗漏部分仅在有界 x 上。令 mu_B 是 w(x/B)dM 在 v=log(x/B) 下的推前。则

    |hat mu_B(t)| << sqrt B log(2+|t|).                           (3)

证明：用 -zeta'/zeta 和 w 的 Mellin 变换 W，积分核 B^z W(z-it)。从 2 移至 -1，极点 1 恰好扣去 dx，零点项按 RH 为 sqrt B 乘 sum_gamma |W(1/2+i(gamma-t))|。每单位区间零点数 O(log(2+|gamma|)) 与 W 快速衰减给 (3)。-1 线上函数方程和绝对收敛给 O(B^(-1) log(2+|t|))；水平边取标准避零高度再趋于无穷。这里减去 dx 而非整数计数保证所有 t 上都有该界。

取固定光滑紧支撑 chi，在 [-log 4,log 4] 上为 1。置 G_B(y)=chi(y) F(N-B exp y)，J_B=1+log(4N/B)。有

    ||G_B||_2 << sqrt N J_B^2,                                    (4)
    ||hat G_B||_{T<=|t|<=2T} << sqrt(N/T) [J_B+log(2T)]
                                  + sqrt N J_B^2/T,   T>=1.      (5)

(4) 证明：在长度 O(B) 的区间上用 dyadic 前向平均 A_hF，自 h=1 至 H 属于 [N,2N) 的二次幂。根由 Cramer 得 O(sqrt N)。每层 A_h-A_{2h} 的局部均方根由 Jensen、lane5/GlobalAdd.lean 的 RH_all_D 及每个起点覆盖至多 O(min(B,h)) 次，得 O(sqrt N (1+log(H/h)) min(1,sqrt(h/B)))。负起点跨零部分由 Cramer 支付 O(h^2) 的差分平方和。求和得 (4)，因 y 换元密度 O(1/B)。

(5) 证明：对 |r|<=1/T 平均 ||G_B(.+r)-G_B||_2^2，Plancherel 给目标频带质量的常数倍上界控制（平均乘子在该带下有正下界）。chi 差分由 (4) 的扩大支撑版支付 O(N J_B^4/T^2)。其余令 x=N-B exp y, z=N-B exp(y+r)，雅可比逆 O(1/B^2)，|x-z|<=C B/T=:d。所得不超过

    C T/B^2 int_{|v|<=d} int_{|x|<=C' N} |F(x+v)-F(x)|^2 dx dv.

固定 0<|v|<=C''N，内积分 << N |v| (1+log(C''' N/|v|))^2。|v|>=1 时分为上下两个整数步长并用 RH_all_D，|v|<1 时每个整数跳跃只占长度 |v|，用 sum |f|^2 << N log^2(2N)。取足够大常数覆盖区间，负轴跨界同上。积分给 (5)。

## 斜率迹

第 B 块恰为 H_B(u)=int G_B(u+v) dmu_B(v)。故其 Fourier 变换为 hat G_B(t) hat mu_B(-t)。用 (3)-(5) 及 sum_B sqrt B J_B^2 << sqrt N，H=sum_B H_B 满足

    ||hat H||_{|t|<=1} << N,
    ||hat H||_{T<=|t|<=2T} << N T^(-1/2) log^2(2T).

对频率至多 2T 的函数 P，用等于 1 的光滑频率截口重建，Cauchy 得 |P(u)|^2 << int T(1+T|u-v|)^(-3)|P(v)|^2 dv。对 log 推前的 nu 积分，按距离分层，得 ||P||_{L^2(log_*nu)} << sqrt(A) T^((1-delta)/2) ||P||_2。应用于光滑二进频率分割的每层，相加用 sum_{j>=0} (1+j)^2 2^(-j delta/2) << delta^(-3)，即得 (1)。低通部分和在 H 的每个连续点收敛，H 在所需区间内至多有限个跳点，nu 无原子，Fatou 足够。

背景：Huang-Rudnick https://arxiv.org/abs/1803.03013 讨论曲边区域，本文用的是变化直线斜率；显式公式背景 https://arxiv.org/abs/1502.05658 第 2 节。短区间输入见 lane5/GlobalAdd.lean 与 PowerTrace.md。外部文献没有被当作 (1) 的直接证明。
