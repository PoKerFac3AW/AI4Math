# NearBC：四次 Poisson 后的超临界非零项，按逆元频率与移位的乘积求和

**结论。** 使用 AH_NewObservable.NearFull.md 的整个平均 Vaughan 双端 U×U 及同一 Poisson 外延。以下对子区域的估计无条件，不需 AH、RH。两端原权和 W 均保留。与 AH_SemiprimeAudit_Resonance.md 的两次 Poisson 整数差不同，本篇只用四次后的整数
    n=pac k₃k₄, m=ra'c' k₁k₂, h=m−n.
把 k₃,k₄ 中任一个选为 u，另一个为 u₀；k₁,k₂ 中任一个选为 v，另一个为 v₀。对固定选择令
    d=pac u₀, e=ra'c' v₀, n=du, m=ev.
在 n,m 可比的非零项上乘固定光滑 log 权，支撑满足
    x=log d/L, y=log e/L,    max(x,y)≤.58,    .70(x+y)+.25 max(x,y)≤.846,      (A)
    min(log n/L,log m/L)≥.99,    h≠0.
则合计为 O_J(L^−J)，任意固定 J>0。允许 x,y 同时达到 .512，允许明显不对称。可以取各固定选择下的有限光滑并集（容斥后交集仍满足其中一个选择），不在 4 个分解中重复计数。不可比项由 Near 的 (I) 自动消失。区域不是只给 h 的对数增长：例取 u_p≈.12,u_r≈.37，u_a=u_{a'}≈0，u_c≈.390，u_{c'}≈.140，四个 k 的指数分别取 .509、.001、.509、.001，得 x=y≈.511，log n/L≈log m/L≈1.020，光滑原变量指数 .491、.999、.491、.999，原乘积指数为 2，允许 |h|≈T^.020。例子展示实尺度内部，不声称某个给定 h 一定有整数解。

## 1. 带导数的权和可用尺度

用 T^.8≪Y≪T^1.01 的光滑 dyadic 高度段。n≈X，d≈D，e≈E，m 与 n 可比；d,e 的字母表示尺度时用大写。按 Near §2 在 z,t 积分后，对固定外标签 p,a,c,u₀,r,a',c',v₀ 和 n,h，权写成
    X^−1 (Y/T) w(Y/T) K(n/X,hY/X; 外标签).
μ 的符号单独留在外面。K 的第一变量在固定紧正区间，第二变量任意阶快速衰减，且两者的固定阶普通导数、外标签各固定阶缩放导数也满足相同界。这里 m=n+h，u=n/d，v=(n+h)/e 都以实变量代入，h=0 处采用同一光滑延拓。可比性用 m/n 的固定光滑函数截取，在 [3/4,4/3] 为 1，外部非驻相可忽略。以上断言直接来自 Near (I) 前的积分：设 s=n/X、z'=hY/X，t log(1+z'/(Ys)) 经这些导数只损失 (1+|z'|) 的固定幂，再多用联合场分部和四个 z 的二阶估计即可。对 K 的第二变量还成立
    ∫ K(s,z'; …) dz' ≪_J Y^−J,                                       (B)
对 s 和外标签的导数也如此。确实在取 t,z 积分前改用实变量 m/X=s+z'/Y，t log(m/n) 对其一阶导数 ≍Y，光滑幅度的该变量导数一致有界；分部任意多次吸收 dz' 的 Y 及原 t²，外标签微分不触及相位。条件 h≠0 只在求和时施加，不放入光滑权。全部算术标签可作光滑 dyadic 分块，个数是 L 的固定幂。

在支撑中，由原第一色的乘积 p q 和 z_j=2πk_j x_j/t 得
    u_{u₀}+u_{v₀}= x+y−u_m+2(log(t/(2π))/L−1)−(u_{pq}−2)+O(1/L).
这里使用 v=m/e，k₁k₂=v v₀。由 (A) 有 x+y≤.846/.825<1.026，故 u_m≤1.056+o(1)，可取 X≤T^1.06。且
    u_a+u_c=x−u_p−u_{u₀} ≥ .99−.58−.15−.03−o(1) ≥.229.
因此一项 μ 标签（a 或 c）尺度 ≥T^.11，可用平滑分割固定它。Y≤T^.98 的全部块用绝对值即可忽略：每个 n,m 的分解数 ≪_ε T^ε，由 K 衰减及 h≠0，块界为 ≪_ε T^ε w(Y/T) X/T ≪ T^−.17。下设 Y≥T^.98，故可舍 |h|>T^.085，误差任意幂小。

## 2. 进程 Poisson 与 Bettin–Chandee

令 g=(d,e)，M=d/g，N=e/g，h=g j，j≠0，故 g≤T^.085。对 u≡−j M⁻¹ (mod N) 做一次 Poisson。权成为
    (Y/T) w(Y/T) g/(de) · e(±l j M⁻¹/N)
        · ∫ K(s,g j Y/X;…) e(−l Xg s/(de))ds,                        (C)
其中 e(z)=exp(2πiz)，l∈ℤ，符号依变换惯例。因 K 的导数界，可以仅保留
    |j|≤T^.0005 X/(gY),    |l|≤T^.0005 DE/(gX)
误差任意幂小。对 l≠0，按 j,l 的绝对值分块并固定各自符号。除逆元指数外，归一后的平滑积分在所有 dyadic 缩放变量上有任意固定阶一致导数界：每个 u∂_u 产生的多项式因子由 K 衰减与 s 分部吸收。可在固定矩形 Fourier 分离，系数绝对和一致有界。

每一分离项按 M,N 分别合并外标签，保留 (M,N)=1。标签重数是固定阶除数函数，系数 ≪_εT^ε。把 |jl| 合并成第三个整数，权仍 ≪_εT^ε，尺度 R≪T^.001 DE/(g²Y)。注意不能把 j 与 l 两者都逐个绝对求和。设 M₀=D/g, N₀=E/g，P=M₀N₀, Q=max(M₀,N₀)。非零 j,l 保证 P≫Y T^−.001，R/P≪1。按 [Bettin–Chandee, Theorem 1 (1.2)](https://arxiv.org/pdf/1502.00769)，固定 g 和块的总界（含 g/(DE)，暂省 (Y/T)w）为
    ≪_ε T^ε /(gP) · (RP)^.5 · [ (RP)^.35 Q^.25 + (RP)^.375 (RQ)^.125 ]
    ≪_ε T^(.001+ε)/g · [ P^.70 Q^.25 Y^−.85 + P^.875 Q^.125 Y^−1 ].   (D)
第一项用 (A)，P^.70 Q^.25≤C T^.846；第二项 ≤C T^(.875·1.026+.125·.58)≤C T^.971。恢复 (Y/T)w 后每项均在 Y≈T 处最坏，仍有固定幂省。g 的调和和与各分块个数只花固定对数，故 l≠0 部分 ≪T^−.002，对充分大 T 成立。

## 3. l=0 时，不能忘记扣 j=0

对固定 g 恢复全部 j≠0。在 (C) 的积分内求和，得到对外标签各固定阶缩放导数一致 O(1) 的权。若 gY/X≥1，用快速衰减求和。若 gY/X<1，对全体 j 用 Poisson，零频由 (B) 给 O_J((X/(gY))Y^−J)，其余频率由 K 的 Schwartz 界求和为 O(1)，再扣 j=0 这一项。两种情形均不引入 X/Y 损失。

按第 1 节设大 μ 标签是 c≈C≥T^.11，另一情形交换名字。固定 w₀=p a u₀、e 及其标签，令 t₀=(w₀,e)，D₀=e/t₀。则 g=t₀ b，b=(c,D₀)，不超过 T^.085。非零 μ 项写 c=b s，b 平方自由，(s,D₀)=1，μ(c)=μ(b)μ(s)。对 S=C/b≫T^.024，任何上述归一化光滑权有
    Σ_{s∼S,(s,D₀)=1} μ(s) ψ(s/S) ≪_J S L^−J.
这是 AH_SemiprimeAudit_Resonance §4 同一个估计：受限 μ 是 μ 与仅含 D₀ 素因子的整数指示函数的卷积；卷积因子 ≤√S 用经典 PNT 的 Möbius 界与分部，余下用 1/loglog T 量级的 Rankin 指数及 ∏_{p|D₀}(1−p^(−1+1/loglog T))^−1≪L^C。若分割后 g 被固定，微分 c 时不微分 gcd。

于是 g 因子与 c 求和总成本 ≪_J t₀ C τ(e)L^−J。合并 w₀ 和 e 的重数至多 τ₃(w₀)τ₄(e)。按 (w₀,e)≤Σ_{q|w₀,q|e}q 和 τ_k(qv)≤τ_k(q)τ_k(v)，平均成本
    Σ_{w₀≈D/C,e≈E} τ₃(w₀)τ₄(e)τ(e)(w₀,e) ≪ (D/C) E L^O(1).
这正好抵消 C/(DE)。取 J 任意大可覆盖全部对数。a 是大标签时同理。由此证毕。

**限度。** 本稿削去 (A) 覆盖的真正非零超临界成分，未估计其余四端同时缺少接近半长度光滑因子时的贡献。没有把选定区域的消去当成整项消去。若要与 NearFull 的 min(n,m) 硬切并用，应先在整块估本篇，再用 Near 对固定光滑 log 掩膜的补集估近块；不要在 (B) 的 m/X 积分中插入一条移动硬边。


## 4. 重复标签与来源核查

同伴 Resonance 稿先对原 x,x' 做两次 Poisson，再看 kBy'−lAy。本篇先同时变换 x,y,x',y'，留下 n,m 的非零差，再对 u 的同余类作第五次 Poisson。固定 g、各符号和各二进块后，设某个 Fourier 分离项给 j、l 分别带权 J_j、L_l。第三个序列是
    ν_z=Σ_{|jl|=z} J_j L_l,     z≥1.
此处每个有序标签都保留；不能用单个代表、不能预设二者互素。每个 |j| 是 z 的一个除数且唯一确定 |l|，所以固定符号下 |ν_z|≤τ(z) sup|J| sup|L|，从而 ‖ν‖₂≪_ε R^(1/2+ε)。同样 M 固定后要合并 p a c u₀=gM 的所有分解（至多 τ₄(gM) 种），N 端相同。互素条件只保留 (M,N)=1；其余形状限制均在 Fourier 分离之前作为光滑函数处理。积分中 s 为共同实参数，可以先完成该平滑积分再分离，而不是假设取模后的复合权原本就可分。

核对 OpenAI math 固定提交 231fff3d84657fd4e36282e32c099d048bbe6b68 的 [04-paths-trace.tex](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/build/quantitative/04-paths-trace.tex#L224)、[HighTrace/Fiber.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/OrdinaryCorrelations/HighTrace/Fiber.lean) 的 fiber、multiplicity，以及 [BoundedMultiplicity.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/OrdinaryCorrelations/HighTrace/BoundedMultiplicity.lean) 的 encode_injective、encoded_sum_le。借鉴的是按标签纤维记账，未用该库的非负计数定理直接估计带符号相位。解析节省来自上引 Bettin–Chandee 定理；本文未做 Lean 形式化。

