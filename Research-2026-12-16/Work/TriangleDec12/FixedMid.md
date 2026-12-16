# 中心三角和的固定截断归约（2026-12-12）

承接 TriangleSharp.paired_transfer。冻结目标 L-goldbach-centered-triangle-log-saving 仍开放。本文区分 Lean 已核验的有限不等式和用文献补入的 RH 推导。

## 现在只需估计的量

令 z(n)=Λ(n)−1，A(N)=Σ_{a,b≥1,a+b≤N}z(a)z(b)。对充分大的 N，取 T=2N，u=1+log T，X=⌊N/u²⌋，L=⌊log₂ X⌋。定义

    W_h(i) = Σ_{i−h<p≤i, p prime} log p − h
    Q_h(M) = Σ_{X<i<M−X} W_h(i) W_h(M−i)
    S(N)   = Σ_{0≤k<L, h=2^k} [Q_h(N) − Q_h(N+2h)]/(4h).

在 RH 下，A(N)=S(N)+O(N log² N)。因而目标等价于对每个充分大的 N 证明 |S(N)|≪N log² N。所有窗口长度 h≤X/2，两个右端点都严格大于 X，每个参与的素数都大于 X/2。窗口没有残缺部分。扣掉 h 是精确定义的一部分。小 N 可用有限常数吸收。

## 有限估计怎样得到

记 B(n)=Σ_{0≤j≤n} A(j)，M_h=[B(N+h)−B(N−h)]/(2h)。设 C_h(m) 是右端点 i=0,...,m 上两个反射窗口的乘积和，窗口内使用 z 并在非正整数处补零。TriangleOddScale 证明

    M_h−M_{2h} = [C_h(N)−C_h(N+2h)]/(4h).

M_1=A(N)+line(N+1)/2。单行误差 ≤5T log T。B(m) 等于 E(i)=ψ(i)−i 与自身在 m 处的卷积，所以 |B(m)|≤Σ_{i≤m} E(i)²。最后一个均值的代价 ≤C T²/2^L。

TriangleMass 用非负序列的总质量控制每个尺度的窗口平方和。高次素数幂的总质量 O(√T)，足以移除。TriangleBandRemoval 利用极化恒等式保留交叉项。TriangleWholeWindows 通过加权不等式 2u|ab|≤u²a²+b²，仅在较短的端点区间使用权重 u²。TriangleFixed.fixed_bands 对每个尺度的替换误差取绝对值后再求和，仍能控制总误差。这里直接固定 X。早期 TrianglePrimeInterior 和 TriangleSignedInterior 中的存在性截断提供另一条路线。

TriangleFixedMid.fixed_mid 给出明确上界

    |A(N)−S(N)| ≤ 5T log T + (5C+6D)(L+1)Tu/2 + CT²/2^L.

D 是高次素数幂引理给出的绝对常数。因 2^L>X/2，三项都在目标范围。这个结论的 Lean 前提含下面的均方输入，Lean 中尚未从 RiemannHypothesis 构造这些输入。

## 文献到离散输入

Goldston–Yang, The Average Number of Goldbach Representations, Lemma 6 (6.3), (6.4), https://arxiv.org/pdf/1601.06902 。RH 给出 ∫₀ˣ E(t)²dt ≪ x² 以及 ∫₀ˣ (E(t+h)−E(t))²dt ≪ xh log²(2x/h)，1≤h≤x。

对整数 j 和 0≤s<1，E(j+s)=E(j)−s，故 E(j)²≤2E(j+s)²+2s²。逐段积分得 Σ_{j<m} E(j)²≪m²，也给出 m≤T 时 Σ_{j≤m} E(j)²≪T²。对正整数 h≤M，差 E(j+h+s)−E(j+s) 在单位区间内恒定，所以 Σ_{0≤j≤M−h}(E(j+h)−E(j))² 至多为上面第二个积分取 x=M 的值，h=0 时和为零。

TriangleSelbergBridge.discrete_identity 精确拆开窗口能量，前 min(t,M) 项是前缀误差平方和，其余是长度 min(t,M) 的增量平方和。discrete_selberg 因而在 M=X,T 时给出 windowBound M (Cu²)，取同一充分大的绝对常数 C。上述连续积分估计及其从 RH 的推导属于纸面引用。

## 剩余难点

对单个 h 直接使用 Cauchy 和 RH 均方，会给出 O(N log² T) 量级。对约 log N 个尺度直接求和多一个 log N。还需要利用两个相距 2h 的反射相关和之间或各尺度之间的抵消。逐项绝对值的成功仅针对替换误差。没有提交官方裁决。

## 复核

在本目录沿用现有 TriangleSharpSym 及其依赖，用 ./check-renyi.ps1 依次编译以下模块。新入口为 TriangleFixedMid.lean。

    BlueCenteredPhysical TriangleOddScale TriangleOddBridge TriangleOddTarget
    TriangleClip TrianglePolar TriangleInterior TriangleMass TrianglePrimeInterior
    TriangleBandRemoval TriangleSignedInterior TriangleSelbergBridge
    TriangleWholeWindows TriangleFixed TriangleFixedMid
