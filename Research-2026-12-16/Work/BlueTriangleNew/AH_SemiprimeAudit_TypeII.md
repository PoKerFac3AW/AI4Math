# 固定双色四点的双 Type II 化：所有含长平滑变量的项无条件消失

沿用 AH_NewObservable.md 及其 Local 补篇的 C_ij、W、F、θ（仅素数有 log 权）。取非交两色 u_p∈(.10,.15)、u_r∈(.35,.40)，光滑固定，0<δ<.01。以下等式的误差估计不假设 AH、RH、素数对猜想或独立性；这是纸面推导。最后与 AH 必要值 1 比较时才需要该假设。

## 1. 新的算术对象

定义对任意两个长端序列 A,B 的双线性式

    C[A,B] = L^(−4) Σ_{p,r} log p log r f_i(u_p) f_j(u_r)
       Σ_{q,s≥1} A(q) B(s) V(pq,rs−pq;p,r),

其中 p,r 为素数，q,s 遍历全部正整数，V 为 Local (A) 的原光滑核，**包括 h=rs−pq=0**。即
    V = f_i(2−u_q) f_j(2−u_s) Dδ(u_{pq}−2) Dδ(u_{rs}−2)
           F(T log(pq/(rs))) /√(pqrs).
于是 C[θ,θ]=C_ij，只有在原 θ 形式中才能自动排除 h=0 和所有重合标签。一般 A,B 中这些项必须保留。

对两色分别取 t_i=.41、t_j=.28，U=V₀=T^t。记
    b(m)=Σ_{d|m,d>V₀} μ(d),     a(d)=Σ_{ef=d,e≤V₀,f≤U} μ(e)Λ(f).
定义
    Z_t(q) = Σ_{mn=q, m>V₀,n>U} [ b(m)Λ(n) − P(m,n) ],
    P(m,n) = log ℓ   若 m=ℓ^⌊k/2⌋, n=ℓ^⌈k/2⌉，ℓ 素数、k≥2；否则 0。

**无条件结论：**

    C_ij = C[Z_.41, Z_.28] + O_{f,D,W,δ}(T^(−10)).                    (1)

这把原式变成只含两端复合数的符号和，右侧长端 m,n 都有明确的下界。没有把素数幂当作可忽略量。强 AH 若成立，右侧亦须趋于 1。该估计消掉除了双 Type II 外的全体项，并没有界住双 Type II 本身。

## 2. 精确算术分解

在各自支撑上 q>T^1.85 或 s>T^1.60。按 DeepMind 的 vonMangoldt_eq_vaughan_decomp：

    θ(q)=Z_t(q)+I_t(q),
    I_t(q)=Σ_{d|q,d≤V₀} μ(d)log(q/d) − Σ_{d|q,d≤UV₀} a(d).

理由：Λ_{≤U} 在这里消失，b(m) 在 m≤V₀ 时为零。若 q=ℓ^k，k≥2，唯一平衡拆分中 m,n≥q^(1/3)>T^t，故 P 精确减去 Λ(q)；非幂没有该项。所有序列在支撑内均 ≪_ε T^ε，由 τ(q)≪_η q^η 和 log q≪L。原始 θ 在素数处由 Type I 重建，Z_t 在素数处为零；(1) 是经过有符号光滑求和的等价，不是点态替换。

## 3. 与任意另一端的 Type I 消去

以第一色为例。固定 p,r,s,d，写 Y=rs，q=dk，K=Y/(pd)，B=K/T。若有贡献，T^(2−δ)≤Y≤T^(2+δ)，且 d≤T^.82，故 B≥T^(.03−δ)≥T^.02。第二色固定 pq 后同理，d≤T^.56，B≥T^(.04−δ)。这个余量来自分母 p 或 r 与 Vaughan 两个小变量的乘积；只考虑 q 的总长度不足以给出该结论。

去掉 Y^(−1)，待求和光滑函数为

    G(k) = (k/K)^(−1/2) F(T log(k/K)) f_i(2−u_{dk}) Dδ(u_{pdk}−2) l(k),

其中 l(k)=1 或 log k，另端固定有界因子略去。支撑 |k−K|≪B；每阶 j 的导数 ≪_j L B^(−j)，固定 δ 后常数一致。Poisson 非零频的总贡献 ≪_N L B^(1−N)，例如 N=701 足够。零频积分作 w=T log(k/K)，得到

    B ∫ F(w) e^(w/(2T)) f_i(2−u_{dK}−w/(TL))
       Dδ(u_Y−2+w/(TL)) l(K e^(w/T)) dw.

W 在 0 至少十二阶消失，故 ∫w^j F(w)dw=0（0≤j<12），由 Fourier 反演。括号内除 F 外的权在 |w|≤1 有十二阶导数 ≪L T^(−12)。Taylor 后零频 ≪B L T^(−12)。另一色将 F(w) 换 F(−w) 不影响。合并并恢复 Y^(−1)，每组贡献

    ≪ L T^(−13)/(p d).

用 Σ_{d≤UV₀} (1+|a(d)|)/d ≪ L³（对 e,f 分开求和即得），Σ_p 1/p≪L，Σ_{r,s:rs≤T^(2+δ)} |B₀(s)|≪_ε T^(2+δ+ε)L，其中 B₀ 可为任一支撑上 O_ε(T^ε) 的另一端序列。故 C[I_.41,B₀]≪T^(−10)，同样 C[A₀,I_.28]≪T^(−10)。依次取 B₀=θ、A₀=Z_.41 即得 (1)。这是逐个固定另一端的算术估计，不使用真实长素数的均方假设。

## 4. 范围与可复核点

- 所有求和均保留 F 的符号，不删除任何 CRT 剩余类。若在复合数上先去 h=0，该证明的 Poisson 步骤失效。
- 更一般地，两端都可以独立加减任意 Σ_{d|q,d≤T^α} c_d l(q/d)，只要 α+sup supp(f)<1−δ 且系数次幂小，l=1、log 或固定次数的 log 多项式；选足够多次分部积分即可。因而改变这类短除数权无法改变 1 的必要值。
- 为界住 (1) 仍需控制两端都没有长平滑变量的真实相关，尤其 b(m)Λ(n) 与另一端同类项，不能用非负筛上界代替符号。
- 核对了 [DeepMind 的 VaughanIdentity.lean](https://github.com/google-deepmind/formal-papers/blob/49b5d41e2a5d1ccbb67c171160a8a5edeb37b275/PaperLib/NumberTheory/Analytic/VaughanIdentity.lean) 中的 vaughanWeightA、vaughanWeightB 和 vonMangoldt_eq_vaughan_decomp。保留复合标签和重合项亦参照 [OpenAI 的 paths-trace](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/build/quantitative/04-paths-trace.tex)；没有从该论文引入未满足的固定平移前提。
