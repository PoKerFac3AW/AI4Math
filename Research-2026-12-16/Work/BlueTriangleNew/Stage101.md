# Stage 101　筛去随高度增加的小素数，得到素数与合数的负相关判据

沿用 Stage 95 的强 AH 和 Stage 100 的符号。第 2 节是无条件估计。第 3 节起用强 AH 得出必要条件。尚未得到违反条件的算术上界。

## 1. 判据

令 L=log T，0<δ<.01，Iδ={n: |log n/L−2|≤δ}，h_n=⌊n/T⌋。
    b_n(m)=1_{n+h_n<m≤n+2h_n}−1_{n<m≤n+h_n}，
    D_n(f)=Σ_m b_n(m) f(m)，
    ⟨f,g⟩=T/(2L²) Σ_{n∈Iδ} D_n(f)D_n(g)/n²，J(f)=⟨f,f⟩。
以下说某量趋于 c，除非另注，均指 lim_{δ↓0} limsup_{T→∞} |该量−c|=0。

取 P=P(T) 为不超过 L^(1/3) 的最大素数连乘积 2·3·5···z。特别地 z→∞，无需规定其增长速度。令 M(m)=1_{gcd(m,P)=1}，λ(m)=(-1)^Ω(m)，Ω 按重数计数。
    w(m)=Σ_{ab=m} λ(a) max(log b−log a,0)，
    E_P(m)=M(m) 1_{λ(m)=1} w(m)，O_P(m)=M(m) 1_{λ(m)=-1} w(m)，
    θ₀(m)=1_{m 为素数} log m.
强 AH 迫使
    J(E_P)→1， J(θ₀)→1， ⟨θ₀,E_P⟩→−1， J(θ₀+E_P)→0.               (1)
Stage 100 未筛的偶数部分具有 π²/6 的集中质量。筛后保留 1，对应平方伸缩 r=1。这里没有把未筛能量直接按密度相乘。

交叉项只含素数 p 与合数 m，所有 m 的素因子均 >z。两个整数位于同一长度 2h_n 的窗口内，故 p 与 m 互素（充分大 T 时 p>2h_n）；它们还是奇数。删去所有 |p−m|≤⌊δ^(-1/2)⌋ 的项后，极限仍为 −1。只要找到固定 c>0 和 δ_i↓0，使每个 δ_i 都有无界 T 序列令删后交叉项 ≥−1+c，就能证伪强 AH。无需证明相关项完全消失。

## 2. 随 T 增长的筛选与大筛

证明
    J(Mw) ≪ (δ+1/L)² + (1+δL) P²(1+log P)/L² + o(1).              (2)
第二项对固定 δ 趋零。尤其 limsup_T J(Mw) ≪ δ²，常数独立于 P、δ。下文不需强 AH。

取与 Iδ 相交的二进块 X≤n<2X，H=X/T，Q=⌊√(2X)⌋。Stage 100 第 3 节的冻结误差在乘 0–1 函数 M 后仍逐项成立。冻结后的权为
    M(m) Σ_{a≤√n,(a,P)=1} λ(a) log(n/a²) 1_{a|m}.
先展开括号内的整除函数，分母 q≤Q 且 (q,P)=1 的每个既约频率的系数是
    c_q(n)=2λ(q)/q Σ_{k≤Y,(k,P)=1} λ(k)log(Y/k)/k， Y=√n/q.
用 1_{(k,P)=1}=Σ_{d|gcd(k,P)} μ(d) 和 λ 的完全乘法性，限制和变成 Σ_{d|P,d≤Y} μ(d)λ(d)/d 乘相应的无条件内和（上限 Y/d）。Stage 100 的两个初等调和界同时适用于对数和及无对数和。因此
    |c_q|+X|c_q′| ≪ q^(-1) ∏_{p|P}(1+1/p)
在连续区间上成立，导数取几乎处处。系数在新增项出现时连续。

对 M 作有限 Fourier 展开。由逐素数展开 1−1_{p|m} 并用 CRT，每个既约分母 r|P 的系数为 (φ(P)/P)μ(r)/φ(r)。与前述频率相加后分母恰为 k=qr，两个分量由 CRT 唯一恢复。特别地没有多重计费。由
    ∏_{p|P}(1−1/p)(1+1/p) ≤ 1
合成后的每个系数及其 X 倍导数的绝对值均 ≪ 1/(qφ(r)) ≤ 1/φ(k)。分母 1 在等长窗口相减时消失。

为了跟踪常数，写 A(k)=(k/φ(k))²。由 (p/(p−1))²≤1+6/p 得
    Σ_{k≤Y} A(k) ≤ Y Σ_{d≥1,平方自由} 6^ω(d)/d² ≪Y，
右侧 Euler 乘积 ∏(1+6/p²) 收敛。故每个二进分母段 K≤k<2K 的 Σ A(k)/k 一致有界。

把分母分成 k≤Q 和 Q<k≤PQ 两组。第一组的间隔 ≥1/Q²，第二组 ≥1/(PQ)²。用对偶大筛时长度因子分别为 O(X) 和 O(P²X)。只在第二组支付 P²。
对任一组，把频率 α 放入 (-1/2,1/2]。
* |α|>1/H 时按等比和拆成三个端点，所需系数平方和至多
      C Σ_k A(k) Σ_{a>k/H} a^(-2) ≪ Σ_k A(k) min(1,H/k).
* 0<|α|≤1/H 时按 Stage 100 第 3 节将前缀长度连续化，积分后的系数平方和连同外部 H² 至多
      C H² Σ_k A(k)⌊k/H⌋/k² ≪ H Σ_{k≥H} A(k)/k.
  连续化逐点误差 ≤ C Σ_{k≤PQ}⌊k/H⌋/φ(k) ≪ PQ/H，由 A 的平均界和 Cauchy 得到。其平方 ≪ H，因为 Q²P²/H³=o(1)。伸缩后的低频仍留在零附近，间隔不减。变系数通过导数积分和 Minkowski 处理，端点的整数映射严格递增。
上述两项在第一组均 ≪ H(1+log⁺(Q/H))，第二组均 ≪ H(1+log P)。故每块平方和
    ≪ XH [1+log⁺(Q/H)+P²(1+log P)].
按 T/(2L²X²) 归一化并累加即得 (2)。若全程统一使用最差间隔，会丢掉所需的消去。

## 3. 筛后奇数部分只留下素数

本节在强 AH 下证明，对每个固定 δ，
    J(O_P−θ₀)=o(1)  (T→∞).                                        (3)
Stage 100 第 2 节给 O=1□*Λ−1□ log√n。用 M(r²a)=M(r)M(a) 展开卷积。r=1 给 MΛ。先比较 O_P 与 MΛ，剩余平方伸缩全部满足 r>z，另有平方数上的修正。

沿用 Stage 100 第 4 节，取固定光滑 D 支撑于 (-.01,.01)，在 [-δ,δ] 为 1。记
    P_f(t)=Σ f(n)D(log n/L−2)n^(-1/2−it)/L，
    U_M(t)=Σ M(a)Λ(a)B(log a/L)a^(-1/2−it)/L，
    R_*(t)=Σ_{1<r≤T^1.1,(r,P)=1} r^(-1−2it).
B 在 [0,2.01] 为 1，支撑于 (-.02,2.2)。取 D(v)=∫ K(u)exp(iuv)du。则 P_{O_P−MΛ} 在加回筛后平方修正后精确等于
    ∫ K(u) exp(-2iu) U_M(t-u/L) R_*(t-u/L) du.
令范数为任意长度和离零距离均与 Y 可比的区间上的归一化范数，T^.2≤Y≤T^4。
* Stage 100 第 4 节给 ‖U‖₄≪1。删去 p|P 的幂次至多付出 Σ_{p|P} log p/((√p−1)L) ≪ log P/L=o(1)，故 ‖U_M‖₄≪1。
* 对每一二进段 N≤r<2N 中任意子集，系数 1/r 的绝对和 O(1)，均方 ≪1/N+log(2N)/Y，逐项积分按下标差求和即可。故四次平均的四次根 ≪N^(-1/4)+(log(2N)/Y)^(1/4)。从 N>z/2 求和到 T^1.1 得 ‖R_*‖₄≪ z^(-1/4)+O(L^(5/4)T^(-.05))=o(1)。
* 对 |u|≤T^.1 直接用 Hölder，较大 u 用 K 的快速衰减和绝对值粗界。平方修正支持于 r²，r≥T^.995，系数 ≪1/r，同一均方估计给 o(1)。所以 ‖P_{O_P−MΛ}‖₂=o(1)，在所列 Y 内一致。

Stage 97 的 Haar 乘子和 Plancherel 将此结论传给 J。中段按二进时间求和，两个尾部由全轴 O(T^1.005 log T) 和 |ĝ(v)|²≪min(v²,v^(-2)) 控制。系数 |O_P−MΛ|≤2 log n，故硬窗口端点误差平方仍为 O_D(T^(-.99))。D 在目标区间为 1，使用非负平方即可，无需对变动 P 交换极限。

最后，在实际窗口 m≈X 内素数 p 均大于 z，故 MΛ−θ₀ 只涉及高次幂。长度 O(H) 内每个指数 k≥2 的幂次数量 ≪1+H/√X（底数相邻的 k 次幂间隔 ≫√X），故单窗绝对值 ≪ L²(1+H/√X)。归一化每块贡献 ≪ L²(1/H+H/X)，累加趋零，得到 (3)。

## 4. 混合相关与删除近距离

由 E_P+O_P=Mw、(2)、(3)，有
    limsup_T √J(E_P+θ₀) ≪ δ.
Stage 97 给 J(θ₀)→1+δ²（固定 δ）。三角不等式及
    |⟨θ₀,E_P⟩+J(θ₀)|² ≤ J(θ₀) J(E_P+θ₀)
给出 (1)。交叉项和原能量来自同一个平方和。要取得矛盾，仍需独立估计该交叉项。

对 |p−m|≤K 的交叉项，使用 2|ab|≤a²+b²。每个下标最多配 2K+1 次。Stage 100 式 (5) 给 Σ_{X≤m<3X} E_P(m)² ≪ X log X，Chebyshev 给 θ₀ 相同的界。每个 m 在 X 块至多出现 O(H) 次，因此删除代价 ≪(K+1)(δ+1/L)。取 K=⌊δ^(-1/2)⌋ 即得第 1 节结论。删后的相关和仍含大量不同的平移 h，不能直接代入固定平移的 Liouville 定理。

## 5. 来源及核验

- OpenAI 第 020 篇的筛选分解，把有限素数的局部限制和大素数尾项分开处理。https://github.com/openai/math/blob/main/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/02-sieve.tex
- OpenAI 第 007 篇的粗糙平移和算术秩证据，启发检查剩余相关项的因子限制。https://github.com/openai/math/blob/main/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/build/quantitative/05-rank-witness.tex
- Google DeepMind 的有限欧拉乘积与局部密度。https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/NilfactorGowers/EulerSieve.lean
- 对偶大筛沿用 Stage 100 的 Montgomery–Vaughan 形式。https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Analytic/LargeSieve/MontgomeryVaughan.lean

BlueRoughParity.lean 核验局部乘积损失、分母系数比较、totient 的单素数估计、平方因子的互素拆分、混合相关的有限 Cauchy 不等式。解析估计、显式公式与极限是纸面推导。verify-rough.ps1 使用本机 Lean 4.36.0 和 Mathlib。

