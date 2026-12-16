# 真双色双 Type II：跨过间距阈值的非零近共振区

这是实际 θ 经 Vaughan 展开后的一个完整平滑内区估计，非改权例子。全篇为纸面证明，不用 AH、RH、PCC 或素数对猜想。用 AH_SemiprimeAudit_TypeII.md 及 AH_ArithmeticDual.TypeII.md 的记号。这里的两次 Poisson 在 x,x' 上做，d 是这两次变换的精确整数误差，不与四次 Poisson 的 d 混称。

## 1. 区域及结论

取 bΛ 对 bΛ 项，p,r 为支撑在 (.10,.15)、(.35,.40) 的真实短素数，a≤T^.41、a'≤T^.28。m=ax,n=cy，另一端 m'=a'x',n'=c'y'。两端系数为 −μ(a)μ(c)log y 及 −μ(a')μ(c')log y'，原核为
    F(T log(Ayx/(By'x')))/√(Ayx By'x'),     A=pac, B=ra'c'.
保留两端的原始 L 归一、素数对数、颜色函数与 Dδ，δ 固定。以固定光滑 log_T 截断取以下开内区，允许任意更小的光滑子块：
    .50030 < u_A,u_B < .50032,
    .49978 < u_y,u_y' < .49980,
    .99986 < u_x,u_x' < .99988,
    u_c > .05.
Vaughan 下限自动满足。例：a=a'=1，u_p≈.11，u_r≈.36，u_c≈.39031，u_c'≈.14031；两侧总指数可在 2 下方任意接近 2。此处 AB>T^1.00060，先前依靠 AB<T^(1−δ) 的整数间距不适用。

对 x,x' 做 Poisson，频率记为 k,l，符号取 e(lx'−kx)，e(w)=exp(2πiw)。则所有
    d=k B y'−l A y ≠ 0
的贡献合计为 O_J((log T)^−J)，每个固定 J>0 均成立。所获结论涵盖 |d| 达一段 T 的正幂，不仅是有界或对数位移。d=0 未在此估计中；没有据此断言整个双 II 消失。

## 2. 前两次 Poisson 的精确权

作固定光滑二进分块，A,B,y,y',x,x' 尺度分别记 A₀,B₀,Y,Y',X,X'。其它外变量也作二进分块，块数是 log T 的固定幂。只需 A₀YX≍B₀Y'X'。写
    D=A₀Y/X'， T^.00020 ≪ D ≪ T^.00026.
这里 D 是间距尺度，不是 Dδ。置 w=T log(Ayx/(By'x'))，则
    x=By'x' e^(w/T)/(Ay)，   dx/√(Ayx By'x') = e^(w/(2T)) dw/(TAy).
每对频率的积分是
    ∫∫ F(w) e^(w/(2T)) Ψ · e(−d x'/(Ay) − kBy'x'/(Ay)(e^(w/T)−1)) dw dx'/(TAy),   (2)
Ψ 为其余权与截断，不含算术系数。其缩放后每固定阶导数最多损失 log T 的固定幂。w 在固定紧集，x'≈X'。

在 w 中积分分部，得到任意次 (1+|k|X/T)^−1；将 e(−dx'/(Ay)) 拿到外面后再对 x'/X' 积分分部，得到任意次 (1+|d|/D)^−1。后一步打在其余相位上只损失前一参数的固定幂，用更多次 w 分部吸收。故以小于任意 T 负幂的总代价可取
    |k|,|l|≤T^.00018，   0<|d|≤T^.00030.
理由是 l=(kBy'−d)/(Ay)，且 |l|X'/T≪|k|X/T+|d|/(DT)，外标签与截断内频率个数仅为多项式；两参数的任意次衰减也控制无限尾。此时 k,l 同号非零，只写正号。固定其二进尺度 K,L'，必有 KX≍L'X'。

## 3. 第三次 Poisson 与非零频

令 g=(kB,lA)，M=kB/g，N=lA/g，h=d/g，故 g≤T^.00030，(M,N)=1。
    My'−Ny=h，   y≡−h N⁻¹ (mod M)，    y'=(Ny+h)/M.
对 y 的这个剩余类 Poisson，频率 v 的相位（允许整体变号）为
    e(−vh N⁻¹/M) · e(−v y/M),
并有因子 1/M。以 y/Y 分部可将 |v| 截到 T^.00080，误差任意次幂小：M/Y≪T^.00072，d、k 的导数损失由 (2) 的两种快速衰减吸收。更具体地，把 h 固定，代入 y' 后 (2) 的两个相位就是
    −gh x'/(Ay) e^(w/T) + l x'(1−e^(w/T)).
因此可依次按 w、x'/X'、y/Y 分部，每一步前面的衰减指数任取。也可在所有外尺度变量中取任意固定阶缩放导数：损失至多为 1+|k|X/T、1+|d|/D、1+|v|Y/M 的固定幂，再多作上述分部即可。除了算术相位 e(−vh N⁻¹/M)，整个平滑权与这些导数均 ≪
    (log T)^C X' g / (T k A₀ B₀).                                  (3)
这是 (2) 的 X'/(TA₀Y) 再乘 Y/M。将外参数的光滑权在缩放后的固定矩形作 Fourier 展开，系数绝对和受 (3) 控制。矩形外加平滑延拓；不在此展开算术权、整除条件或互素条件。由此每个可分项按 M,N 合并，单个系数绝对值 ≪_ε T^ε，因为固定 k,l,g 后各个 A,B 唯一，内部标签仅有固定阶除数重数。

v≠0 且 h≠0 时用 Duke–Friedlander–Iwaniec 的双线性 Kloosterman 分数定理，形式见 [Bettin–Chandee, (1.1)](https://arxiv.org/pdf/1502.00769)。若 M,N 的二进长度为 M₀,N₀，则绝对界为
    ≪_ε T^ε (M₀N₀)^(1/2) (|vh|+M₀N₀)^(3/8) (M₀+N₀)^(11/48+ε).
这里 M₀,N₀≪T^.50050 且 ≫T^.50000，|vh|≤T^.00110，故该界 ≪T^(.991+O(ε))。乘 (3)（其幂次至多 −1.00042），即使对 k,l,g,h,v 的个数粗付 T^(.00036+.00030+.00030+.00080)，仍为 O(T^−.006)，吸收所有固定对数损失。此步不需 μ 的消去。关键是先固定共同因子，再在真实整数 M,N 上用逆元，而不是假定模合数时矩阵仍有满秩。

## 4. v=0，删去 h=0 后的主项

这里不能把 h=0 偷加回原题。先在 (2) 的非相位权 Ψ 内将 y'=(Ny+h)/M 换成 Ny/M，同时 x 的相应实变量也随之替换；**相位保留** −gh x'/(Ay)e^(w/T)+l x'(1−e^(w/T))。相对尺度变化 ≪|d|/(kB₀Y')≪T^−.999，故绝对误差是 (3) 乘 O(T^−.999)，即使对 A,B 及其余标签粗计也可忽略。没有移动任何算术因子；μ 只在 a,c,a',c' 上。扩回所有 h≠0，利用同一 x' 衰减。

若 g<D/20，固定 y,w 后对 x' 的光滑紧支撑积分用 Poisson：
    Σ_{h∈ℤ} ∫ ψ(x') e(−hg x'e^(w/T)/(Ay)) dx' = 0,
因为支撑上 0<g x'e^(w/T)/(Ay)<1（固定 dyadic 支撑 [1,2]；其它支撑相应缩小常数）。故 h≠0 合计恰是负的 h=0 积分。若 g≥D/20，直接按 (1+|h|g/D)^−2 求和即可。这两个情形的结果，包括固定 g 时对 c 的每阶缩放导数，都满足 (3) 再乘任意 (1+KX/T)^−j，因 w 的振荡保留。两种情况按块尺度而非按 c 实值切分。

最后严格处理 μ(c) 与 gcd。固定 l,p,a,k,B，记 t=(lpa,kB)，D₀=kB/t。g=t b，必 b|D₀，且 (c,D₀)=b。非零项 b 平方自由，c=b s，(s,bD₀/b)=1，即 (s,D₀)=1，μ(c)=μ(b)μ(s)。因为 b≤g≤T^.00030 而 c 尺度 C≥常数乘 T^.05，S=C/b≫T^.049。对任意固定 J，
    Σ_{s≈S,(s,D₀)=1} μ(s) φ(s/S) ≪_J S (log T)^−J                  (4)
对 D₀≤T²、固定光滑范数有界的 φ 一致成立。证明：用 μ 与仅含 D₀ 的素因子的整数指示函数作 Dirichlet 卷积。卷积中该整数 ≤√S 时，对另一变量用经典 Mertens 函数任意对数节省及分部求和；余下整数的倒数尾用 Rankin 指数 1/log log T，至多
    S^(−1/(2 log log T)) ∏_{p|D₀}(1−p^(−1+1/log log T))^−1.
乘积为 log T 的固定幂以内，因为不同素因子数 O(log T)，按大小排序用第 j 项 ≥j+1。经典 Mertens 界见 [New explicit bounds for Mertens function](https://arxiv.org/abs/2208.06141)，这里只用任意对数幂节省。

为避免把 (4) 的对数节省浪费到 T^ε，列出最后求和。原 (3) 中 g·C 经 c 求和变为至多
    (log T)^−J Σ_{b|D₀, tb≤T^.00030} tb·C/b ≤ (log T)^−J t C τ(kB)
（把原来的固定对数损失预先吸收进 J）。令 P,A₁ 为 p,a 尺度，A₀≍P A₁ C。按 n=lpa、m=kB 合并，其重数 ≤τ₃(n)τ₄(m)；额外 τ(kB) 亦受固定阶除数函数控制。于是
    Σ_{l,p,a,k,r,a',c'} t τ(kB) ≪ (L' P A₁)(K B₀) (log T)^C₁.
确实 (n,m)≤Σ_{d|n,d|m}d，用 τ_j(du)≤τ_j(d)τ_j(u)，并用固定阶除数函数及其固定次幂的调和和为对数幂。代回 (3) 后只余 X' L'/T≍K X/T，已被 (1+KX/T)^−j 吸收。取 J 任大覆盖所有二进块，证毕。

## 5. 证据边界与 GitHub 核对

本稿控制的是对应实际卷积中**非零** d 的和，不是估计单个绝对值。仍需其余尺度、全部精确零频和其它项。对 C[θ,θ] 整体无已证的固定偏差。此处查阅 [OpenAI math 的 05-rank-witness.tex](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/build/quantitative/05-rank-witness.tex) 及 [TupleRankWitness.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/TwoPoint/Walks/TupleRankWitness.lean)。实际处理保留同一个控制因子并先分离退化关系；文中的独立随机素数秩引理不能直接套在相关的 kB,lA 上。解析投入是上引 DFI 定理，非上述 GitHub 文件已形式化本结论。
