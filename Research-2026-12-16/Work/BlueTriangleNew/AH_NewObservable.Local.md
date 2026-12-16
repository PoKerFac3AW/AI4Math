# 四点判据补篇：不交颜色的局部模型极限为零

沿用 AH_NewObservable.md 全部记号，固定两色支撑不交，且 δ<min(.01,1−2b)。本篇的局部模型估计无条件成立；只有末尾把真实值与模型作对比时使用强 AH。没有假定 Hardy–Littlewood 猜想。

## 1. 精确比较对象

写 θ(n)=log n（素数）或 0（其余），u_y=log y/L，Dδ(v)=D(v/δ)，并令

    V(x,h;p,r) = f_i(2−u_{x/p}) f_j(2−u_{(x+h)/r})
                 Dδ(u_x−2) Dδ(u_{x+h}−2) F(T log(x/(x+h))) /√(x(x+h)),

在 x 或 x+h 非正时置零。固定短素数 p,r，必 p≠r。取 m=pq、m+h=rs，CRT 给 m≡0 (mod p), m≡−h (mod r)，称为类 A。于是

    C_ij = L^(−4) Σ_{p,r} log p log r f_i(u_p) f_j(u_r)
           Σ_{h≠0} Σ_{m∈A} θ(m/p)θ((m+h)/r) V(m,h;p,r).             (A)

这不是近似。颜色支撑已保证四素数互异，h=0 不可能。

沿 A 的参数 j，q=q₀+rj，s=s₀+pj。若 p|h 则 s 被 p 整除（长素数不可能），r|h 同理。其余情形在 p,r 各有一个禁类；在 ℓ∤pr 时，ℓ|h 有一个禁类，否则两个。故局部密度乘积为

    S_{p,r}(h) = 1_{(h,pr)=1} ∏_{v=p,r} (v−1)/(v−2) · S(h),
    S(h) = 2 C₂ 1_{2|h} Σ_{e|h} g(e),
    C₂ = ∏_{ℓ>2} (1−1/(ℓ−1)^2),   g(e)=∏_{ℓ|e} 1/(ℓ−2)

其中 g 只在奇无平方因子数上非零，ℓ 始终表示素数。定义 M_ij 为 (A) 中最内层 m 和改成 S_{p,r}(h)/(pr) ∫V(x,h;p,r) dx 的量；1/(pr) 正是 A 的密度。本篇证明

    M_ij = O(1/log T).                                               (B)

## 2. 四项容斥与非线性误差

固定有贡献的 x，令 H=x/T，T^(1−δ)≤H≤T^(1+δ)，H/(pr)≥T^(1−δ−2b)→∞。将 xV(x,h;p,r) 看成 z=h/H 的函数 G(z)。其支撑在 [−2,2]，任意固定阶导数一致有界。并且

    ∫G(z)dz=O(T^(−2)).

确实，作 w=T log(1+z/T) 代换，积分变成固定有界因子乘
    ∫ F(−w) exp(w/(2T)) f_j(2−u_{x/r}−w/(TL)) Dδ(u_x−2+w/(TL)) dw.
常数和一次项积分均为零（W(0)=0，F 偶），二阶 Taylor 余项给出上界。不能把变换的 O(1/T) 误差直接逐个位移作绝对值求和。

对 d|pr，置 Y=H/d。下一式的 O(1) 对上述所有参数一致：

    Σ_{k≠0} S(dk) G(k/Y) = −G(0) log Y + O(1).                     (C)

证明：d 为奇无平方因子数，a_d=∏_{v 素、v|d}(1+1/(v−2))，故
    S(dk)=2C₂ a_d 1_{2|k} Σ_{e|k,(e,d)=1}g(e).
对 e≤Y，Poisson 求和给
    Σ_{n≠0} G(2en/Y)=(Y/2e)∫G−G(0)+O((e/Y)^2).
e>Y 时原和为零。Stage95 §3 的绝对收敛卷积给 Σ_{e≤Y}g(e)=(2C₂)^−1 log Y+O(1)，Σ g(e)/e≪1，Σ_{e≤Y} g(e)(e/Y)^2≪1。排除 (e,d)>1 的调和代价 ≪Σ_{v 素、v|d}g(v) log(2Y)≪T^(−a)L；同样 a_d=1+O(T^(−a))。积分项贡献 ≪Y/T²=o(1)。合并得 (C)。

由容斥，

    Σ_{h≠0} S_{p,r}(h) G(h/H)
      = a_{pr} Σ_{d|pr} μ(d) [−G(0) log(H/d)+O(1)] = O(1).

最后等号来自 −log H + log(H/p)+log(H/r)−log(H/(pr))=0；四个尺度全趋无穷是必要条件。交换有限和与积分，∫dx/x≪L，两个短素数和各 Σ log p/p≪L，乘 L^(−4) 便得 (B)。

## 3. 独立的算术门槛

令 R_ij 为 (A) 中每个 h 都减去上述局部密度积分后的余项。强 AH 迫使 R_ij→1，而四个局部密度贡献合计趋零。若能证明某一对不交颜色 liminf R_ij<1 即足够；甚至只需沿无界高度证明 R_ij≤0.99。不要求每个位移上的 Hardy–Littlewood 误差为小量。现在还没有给出该单侧估计。

## 4. 代码库核对（对应主篇）

- [OpenAI sourceBlockMatrix_trace_expansion](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/OrdinaryCorrelations/AbsoluteDefect/SourceBlockMatrixTraceExpansion.lean)：矩阵展开，非本题的算术估计。
- [DeepMind tendsto_sum_primesLE_log_div_sub_log](https://github.com/google-deepmind/formal-papers/blob/49b5d41e2a5d1ccbb67c171160a8a5edeb37b275/PaperLib/NumberTheory/EulerProduct/MertensFirst.lean#L799)：主篇所需短素数测度的强版本。
- [Anthropic paperFT_pairTest 与 Gsummand_eq_mult_Hfn](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/XiPrime/ExplicitFormula/GramBridge.lean)：配对转换，仅借鉴结构。

