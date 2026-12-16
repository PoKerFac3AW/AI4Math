# 筛掉偏差不足或失衡的真实素数窗口

BlueCount.lean 只 import TriangleHaarFar；BlueCountRH.lean 再 import BlueCount 和 RHFar。按前置包核验 RHFar 后在 LEAN_PATH 加入当前目录，依次运行 lean -j2 -o BlueCount.olean BlueCount.lean 与 lean -j2 BlueCountRH.lean。命名空间 TriangleSharp.BlueCount。

## 新余项

令 U=log N，L 取原 admissible，X=2^L，并要求 N≤X²。不满足这个条件的 N 已证 ≤10^25，直接用逐项估计统一吸收，并不需要有限计算表。h=2^k，k<L。定义

    W_t(i) = #{素数 p: i−t<p≤i} − Σ_{i−t<a≤i} 1/log a
    Δ(i)=2W_h(i)−W_{2h}(i)   (i>2X)，其余为零
    P(i)=(log i) Δ(i).

把旧两个素数 Haar 和的乘积替换成 P(i)P(j)，j=M−i。只留同时满足下面条件的行：

    U |Δ(i)Δ(j)|>h，
    (UΔ(i))²>h  且 (UΔ(j))²>h，
    |P(i)|<U|P(j)| 且 |P(j)|<U|P(i)|。

其余一律剔除。保留乘积正负号，按 M=N,N−h,N−2h 权重 11,8,2 加和再除 12h，最后对 k<L 求和。这是 SignedCountBound 中需要控到 O(N log² N) 的唯一量。RH_signed_count_exact 给出带 RH 前提的原命题与该新估计的严格双向等价；不假定 SelbergInput，它由 RHFar 提供。此筛选作用于整行，跟此前逐个删除 |p−q| 小的素数对是两个不同归约，不在一个定理里同时使用。

## 为什么损失在预算内

对 f(a)=1_{a素} log a−1 与 B_t(i)=Σ_{0≤d<t} f(i−d)，令 w_d=log i/log(i−d)−1，则

    (log i)W_t(i)−B_t(i)
      = Σ_{d<t}(w_{d+1}−w_d)(B_t(i)−B_{d+1}(i)).

这是 Abel 求和；注意必须扣掉 Σ1/log a，不能直接以 h/log i 代替它。因 t≤X 且 i>2X，0≤w_{d+1}−w_d≤4/(XU)。从 RH 对应的短窗均方与高次素数幂质量推出 Σ B_t(i)² ≤ D N t U²。对上式用 Cauchy 并对每个短窗求和，得到替换单个 W_t 时误差的平方和 ≤64 D N t；再合并 h 和 2h，P 与真实 Haar 之差平方和 ≤768 D N h。这里只借助 Abel 系数差，不假设素数均匀分布。

对未保留的行有 U|P(i)P(j)|≤ hU²+P(i)²+P(j)²。对保留的行只付替换误差。row_cost 与 cv_cost 将两种成本合并，每个 M 的总误差 ≤(2+20000D)NhU，除以 h 后再累加至多 6U 层即可。所有边界按自然数截断，未引入额外外部假设。

## 未解决

仍需控制保留行在 i 与 k 上合计的带符号协方差。这里没有把双向归约当成原题的完成证明，也没有把“支付掉小偏差”当成对大偏差的消去。