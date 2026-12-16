# Beurling 检验：镜像相位锁定能否在满足 RH 的广义素数系中实现？

日期：2026-12-13。纯数学研究，不涉及 Lean，不下载任何东西。脚本与输出在 `D:\MathSolving\BlueTriangleNew_followup\beurling\`（见附录）。

**标记约定**（与 lemmaS_signed.md 相同）
- **[证明]**：本文给出完整论证，或只引用已标明的已知结果。
- **[证明·概要]**：关键步骤都已写出，常规记账从略。
- **[启发式]**：依赖模型、随机相位或数值。
- **[待证]**：明确的开放命题。
- **[二手]**：凭记忆引用、本次未核对原文的文献陈述。

**前置文件。** lemmaS_signed.md（下称 LS：系数分解 $c=a(\gamma_1)a(\gamma_2)b(\tau)$、镜像公式命题 4.1、A2/MSL 反模型 §5.2、统计屏障定理 5.2）；lemmaM2_second_moment.md §5（von Koch 屏障）；lemmaN_anti_alignment.md §6；newroute_circle_method.md（下称 NR，§4 奇异级数部分）；literature.md；项目纸面文件 `MirrorSignedLattice.md`（MSL）、`MirrorWarpedLattice.md`（MWL），只读。

**记号。**
- $\rho=\tfrac12+i\gamma$；$c(\gamma_1,\gamma_2)=\Gamma(\rho_1)\Gamma(\rho_2)/\Gamma(\rho_1+\rho_2+1)$；$\tau=\gamma_1+\gamma_2$；$L=\log N$。
- Beurling 系统 $\mathcal P$：素数测度 $d\Pi\ge0$，整数测度 $dN=\exp_*(d\Pi)$，$\zeta_{\mathcal P}(s)=\int x^{-s}dN$，$d\psi_{\mathcal P}=\log x\,d\Pi$。
- 加性统计量
$$S_{\mathcal P}(N)=\iint_{a,b\ge1,\ a+b\le N}\big(d\psi_{\mathcal P}(a)-da\big)\big(d\psi_{\mathcal P}(b)-db\big).$$
  （下限取 1 只为与 $\Lambda$ 支撑在 $n\ge2$ 对齐；改成 0 只改变 $O(N^{1/2}\log^3N)$。）

---

## 0. 结论速览

1. **结果：锁相被实现，正性与离散性都不阻止它。**
   - 对任意零点（纵坐标）多重集 $Z\subset(0,\infty)$，只要 $\#\{\gamma\le T\}\ll T\log T$，就存在**离散** Beurling 素数系 $\mathcal P$，满足：
     - $d\Pi_{\mathcal P}\ge0$，素数是离散点（也可做成整数值的变体）；
     - $\zeta_{\mathcal P}(s)\ne0$（$\sigma>\frac12$），且 $\psi_{\mathcal P}(x)=x+O(x^{1/2}\log^2x)$；
     - $N_{\mathcal P}(x)=\rho_{\mathcal P}x+O_\varepsilon(x^{1/2+\varepsilon})$；
     - 精确的截断显式公式 $\psi_{\mathcal P}(x)=x-\sum_{\gamma\in Z,\,X_\gamma\le x}2\Re\frac{x^\rho-X_\gamma^\rho}{\rho}+O(\log x\log\log x)$，截断点 $X_\gamma\ge\gamma^{A}$，$A>2$。
   - 这部分是 **[证明]**（连续系统，§2）加 **[证明·概要]**（随机离散化，§3）。
2. **加性统计量的转移。** $S_{\mathcal P}(N)=S_c(N)+O(N^{1/2+1/A}\log^4N)$ 几乎必然成立 **[证明·概要]**，其中 $S_c$ 是连续系统的同一统计量。在“干净”的 $N$ 处（§4.2 的截断跳跃技巧），
$$\frac{S_c(N)}N=2\Re\!\!\sum_{\gamma_1,\gamma_2\ \text{全激活}}\!\!c(\gamma_1,\gamma_2)N^{i\tau}+O(N^{-\eta}) .$$
   这正是 LS 研究的对象。
3. **定理 4.3（统计屏障的 Beurling 实现）[证明·概要，依赖 MSL 纸面定理]。** 取 $Z$ 为 MSL 点集，存在单个离散 Beurling 系统，满足上面全部性质，零点满足 LS 定理 5.2 列出的全部统计，并且沿一列 $N_k\to\infty$ 有
$$|S_{\mathcal P}(N_k)|\gg N_k\Big(\frac{\log N_k}{\log\log N_k}\Big)^3 .$$
   用 A2 啁啾格点则在单个 $N$ 处得到 $S\asymp NL^3$ 量级 [证明·概要 + 数值]。
4. **数值**（$N\le1.8\times10^7$ 的完整离散系统，以及 $\log N\le60$ 的零点对展开）：
   - 正性有大余量（$\min d\psi_c/dx=0.89$）；$|N_c-G(1)x|\le0.058\sqrt x$，$|N_{\mathcal P}-\rho_{\mathcal P}x|\le0.28\sqrt x$。
   - $|S_{\mathcal P}-S_c|/N$ 的标准差为 0.006–0.03，并随 $N$ 下降；$S_c/N$ 与零点对和的相关系数为 0.98–0.999。
   - A2 锁相系统 $S/N$ 随 $\log N=20,25,30,40$ 依次为 $2.2,\,4.6,\,8.7,\,13.2$，跟随 $0.052\sum_T\log^2T$ 增长；同样截断下真实零点 $|S/N|\le0.41$；$\psi$ 始终很小（$\max|D|\le0.7$）。
5. **意义（元定理 5.1）[证明·概要]。** 仅使用以下输入的论证，不能把 $S(N)\ll NL^3$ 改进到 $o\big(N(L/\log L)^3\big)$：
   - RH；
   - 素数测度的正性与离散性（甚至支撑在整数上）；
   - 整数计数误差指数 $\theta=\frac12+\varepsilon$；
   - 截断显式公式；
   - 零点统计。

   **必须使用 $\mathbb Q$ 特有、而 Beurling 系统没有的结构。**
6. **违反了 $\mathbb Q$ 的哪些性质（§5.2）。** 本构造只在以下几处与有理数不同，其他（正性、整数支撑、局部密度/奇异级数、全部零点统计）都可以模仿：
   - 整数计数是 $N(x)=\lfloor x\rfloor$，误差指数 $\theta=0<\frac12$；
   - 由此得到函数方程与越过临界线的解析延拓；
   - 零点的**全尺度可见性**：在 $\mathbb Q$ 中，高 $\gamma$ 的零点从 $x\approx1$ 起就出现在 $\psi(x)$ 里（Landau–Gonek、Weil 显式公式）；本构造中它只在 $x\ge\gamma^{2+}$ 才“开启”。

   最可信的新输入是后两者，即近似函数方程 / 全可见性 [启发式]。
7. **下一步（§6）[待证]。** 做 “$\theta<\frac12$ 的 Beurling 检验”：要么构造 $N_{\mathcal P}(x)=\rho x+O(x^{\theta})$（$\theta<\frac12$）、满足 RH 且镜像锁相的系统；要么证明 RH $+\ \theta<\frac12\Rightarrow S_{\mathcal P}\ll NL^{3-\delta}$。第一个可执行子问题：锁相所允许的**最小可见性指数** $A^*$（本文 $A^*\le2^+$，猜测 $A^*\le1^+$）。

---

## 1. 文献（任务 1）

以下全部为 **[二手，凭记忆]**；年份和细节可能有误，标“不确定”的尤其如此。

- **Beurling (1937)**：若 $N(x)=ax+O(x/\log^\gamma x)$，$\gamma>\frac32$，则广义 PNT 成立；$\gamma=\frac32$ 有反例（Diamond 的例子）。
- **Diamond–Montgomery–Vorhauer**（Math. Ann. 334 (2006) 1–36，“Beurling primes with large oscillation”）。
  - 结果：构造的系统满足 $N(x)=ax+O(x^\theta)$（某个 $\theta<1$），但 $\psi(x)-x=\Omega\big(x\exp(-c\sqrt{\log x})\big)$。所以 Landau 型的 de la Vallée Poussin 误差在 Beurling 框架下最优，RH 不成立。
  - 方法：先做连续模型，其 $\log\zeta$ 由“在 $x_k$ 处才开启”的振荡项 $x^{\beta_k-1}\cos(\gamma_k\log x)$ 组成，Mellin 变换出现 $E_1$ 型函数；再用概率方法离散化。本文 §2 的构造与之同型（$\beta=\frac12$）。细节不确定。
- **W.-B. Zhang**（Math. Ann. 337 (2007)，“Beurling primes with RH and Beurling primes with large oscillation”）：简化 DMV，并给出满足 RH（$\psi=x+O(x^{1/2+\varepsilon})$ 型）且 $N(x)=ax+O(x^{\theta})$ 的离散例子。具体指数不确定。
- **Hilberdink**（J. Number Theory 112 (2005)，“Well-behaved Beurling primes and integers”）：若 $N(x)=ax+O(x^\alpha)$ 且 $\psi(x)=x+O(x^\beta)$，则 $\max(\alpha,\beta)\ge\frac12$。他问 $(\frac12,\frac12)$ 是否可达。
- **Broucke–Vindas**（arXiv 2102.08478，“A new generalized prime random approximation procedure and some of its applications”）：改进 DMV/Zhang 的随机离散化。离散素数与给定连续 $F$ 的偏差有界，并且 Dirichlet 级数差在 $\sigma\ge\frac12$ 上只有 $\sqrt{\log|t|}$ 级增长。应用之一：存在同时满足 $N=ax+O(x^{1/2+\varepsilon})$ 与 $\psi=x+O(x^{1/2+\varepsilon})$ 的系统（回答 Hilberdink；能否去掉 $\varepsilon$ 不确定）。本文 §3 的“分层随机素数”与之同精神，证明独立给出（概要）。
- **Broucke–Debruyne–Vindas**（Adv. Math. 370 (2020)，“Beurling integers with RH and large oscillation”）：素数满足 RH，但 $N(x)-ax$ 有接近 $x$ 的振荡。即**素数侧的 RH 不能推出好的整数计数**。
- **Diamond–Zhang** 专著 *Beurling Generalized Numbers*（AMS Surveys 213, 2016）；**Hilberdink–Lapidus**（Acta Appl. Math. 2006）；**Révész** 等关于 Beurling $\zeta$ 零点密度与 Ingham–Pintz 型振荡的工作。细节不确定。

**对题问的回答。**
- **[证明]，本文 §2–§3：** “能否用 $d\Pi\ge0$、$N(x)=\rho x+O(x^\theta)$ 的 Beurling 系统实现任意合理的临界线零点集？” 在“截断显式公式”的意义下**可以**，且 $\theta=\frac12+\varepsilon$。我认为这是 DMV/Zhang 方法的直接推论，属于民间结果 [推断]。
- **[推断]：** 能否做到 $\theta<\frac12$，我**不知道任何文献**。已知 $\theta<\frac12$ 的离散例子只有算术来源：$\mathbb N$ 及其有限修改（$\theta=0$）、二次域理想（$\theta=\frac13$，其零点是 $\zeta$ 与 $L(s,\chi)$ 零点之并）。

---

## 2. 构造 I：带指定临界线谱的连续系统（任务 2(a)(b)(c)）

### 2.1 定义

给定 $Z$（$\gamma>0$ 的多重集），满足 $N_Z(T):=\#\{\gamma\in Z:\gamma\le T\}\le C_0T\log(T+2)$。截断点 $X_\gamma\ge\max(\gamma^A,X_*)$，其中 $A>2$，$X_*$ 为大常数。对 $x\ge1$ 定义
$$d\psi_c(x)=\Big(1-\frac1x\Big)dx-\sum_{\gamma\in Z}\mathbf 1_{[X_\gamma,\infty)}(x)\,\frac{2\cos(\gamma\log x)}{\sqrt x}\,dx,\qquad d\Pi_c=\frac{d\psi_c}{\log x}.$$
括号部分 $\big(1-\frac1x\big)\frac{dx}{\log x}$ 是“无零点系统” $\zeta_0(s)=s/(s-1)$ 的素数测度：由 Frullani 积分，$\int_1^\infty x^{-s}\frac{1-x^{-1}}{\log x}dx=\log\frac s{s-1}$，并且 $\exp_*$ 给出 $dN_0=\delta_1+dx$，即 $N_0(x)=x$。

积分得精确的截断显式公式：
$$\psi_c(x)=x-1-\log x-\sum_{\gamma:\,X_\gamma\le x}2\Re\frac{x^{\rho}-X_\gamma^{\rho}}{\rho}.\tag{2.1}$$

### 2.2 正性

**引理 2.1 [证明]。** 存在 $X_*=X_*(A,C_0)$，使得 $d\psi_c\ge\frac14dx$ 在 $[X_*,\infty)$ 上成立，且 $d\psi_c=(1-1/x)dx\ge0$ 在 $[1,X_*)$ 上成立。因而 $d\Pi_c\ge0$，$dN_c=\exp_*(d\Pi_c)\ge0$。

*证明。* 设 $x\ge X_*$。在 $x$ 处开启的零点满足 $\gamma^A\le X_\gamma\le x$，个数 $\le N_Z(x^{1/A})\le C_0x^{1/A}\log(x+2)$。所以零点项 $\le2C_0x^{1/A-1/2}\log(x+2)$，而 $A>2$ 时它 $\to0$。取 $X_*$ 使其 $\le\frac14$，并注意 $1-1/x\ge\frac12$。$x<X_*$ 时没有零点项。$\exp_*$ 保持正性。∎

**注。** 加大任何 $X_\gamma$ 只会减少开启的零点，所以正性对“截断点变大”单调保持。§4.2 要用到这一点。

### 2.3 ζ_c 的显式表示与 RH

**命题 2.2 [证明]。**
- (i) 对 $\sigma>1$，有
$$\log\zeta_c(s)=\log\frac s{s-1}-\sum_{\rho}E_1\big((s-\rho)\log X_\gamma\big),$$
  其中 $\rho$ 取遍 $\frac12\pm i\gamma$（$\gamma\in Z$），$E_1(z)=\int_1^\infty e^{-zv}\frac{dv}v$。
- (ii) 该级数在 $\sigma>\frac12$ 上内闭一致绝对收敛。因此 $\zeta_c$ 在 $\sigma>\frac12$ 上解析，除 $s=1$ 处的单极点外**无零点**（RH$_c$）。
- (iii) 记 $G(s)=\zeta_c(s)(s-1)/s$。对每个 $\delta>0$，$\sup_{\sigma\ge\frac12+\delta}|\log G(s)|<\infty$，并且 $\log G(\sigma+it)\to0$（$|t|\to\infty$，对 $\sigma\ge\frac12+\delta$ 一致）。

*证明。*
- (i) $\int_X^\infty x^{\rho-1-s}\frac{dx}{\log x}=\int_{\log X}^\infty e^{-(s-\rho)u}\frac{du}u=E_1((s-\rho)\log X)$。
- (ii) 对 $\Re z\ge0$、$z\ne0$，由 $e^zE_1(z)=\int_0^\infty\frac{e^{-zt}}{1+t}dt$ 分部积分得 $e^zE_1(z)=\frac1z-\frac1z\int_0^\infty\frac{e^{-zt}}{(1+t)^2}dt$，所以
$$|E_1(z)|\le2e^{-\Re z}/|z| .$$
  取 $z=(s-\rho)\log X_\gamma$，有 $\Re z=(\sigma-\frac12)\log X_\gamma\ge A(\sigma-\frac12)\log\gamma$。因而
$$\sum_\rho|E_1|\le\sum_\gamma\frac{4\gamma^{-A(\sigma-1/2)}}{|s-\rho|\,A\log\gamma}<\infty,$$
  因为 $N_Z(T)\ll T\log T$ 推出 $\sum\gamma^{-1-\eta}$ 收敛。每一项 $\exp(-E_1(z))=e^{\gamma_E}z\,e^{-\mathrm{Ein}(z)}$ 只在 $z=0$（即 $s=\rho$，在临界线上）为零。
- (iii) 在 $\sigma\ge\frac12+\delta$ 上把 $\gamma$ 分成四段：$|\gamma-t|\le1$、$1<|\gamma-t|\le t/2$、$\gamma\le t/2$、$\gamma\ge2t$。用 $|s-\rho|\ge\delta$ 与计数界逐段估计，总和 $\ll_{A,\delta}t^{-A\delta}\log t$，小 $t$ 时为 $O_\delta(1)$。∎

### 2.4 “临界线上的零点”是什么意思

**命题 2.3。**
- (i) **[证明]** 在 $\sigma>\frac12$ 上，$-\zeta_c'/\zeta_c(s)=\frac1{s-1}-\frac1s-\sum_\rho\frac{X_\gamma^{\rho-s}}{s-\rho}$。显式公式 (2.1) **精确**成立，其“谱”恰为 $Z$（每个 $\gamma$ 以 $Z$ 中的重数出现）。$\sigma>\frac12$ 中**没有其他零点**。
- (ii) **[启发式]** 当 $\sigma<\frac12$ 时，各项量级为 $\gamma^{A(1/2-\sigma)}/(|t-\gamma|\log X_\gamma)$，相位 $e^{-i(t-\gamma)\log X_\gamma}$ 伪随机，级数发散。因此一般情形下**临界线是 $\zeta_c$ 的自然边界**，$Z$ 中的点只是“边界零点 / 显式公式频率”，不是解析函数的内部零点。

这不影响 RH（$\sigma>\frac12$ 无零点），也不影响 $S$（$S$ 只依赖 $d\psi$）。但它正是本构造与 $\mathbb Q$ 的结构差异之一，见 §5.2。

### 2.5 整数计数

**命题 2.4。** 记 $d\Pi_1=d\Pi_c-d\Pi_0$（带符号），$dM=\exp_*(d\Pi_1)$，则 $dN_c=dN_0*dM$。
- (i) **[证明]**
$$N_c(x)=x\int_{[1,x]}\frac{dM(v)}v=G(1)x-x\int_{(x,\infty)}\frac{dM(v)}v .$$
- (ii) **[证明]** $N_c(x)=G(1)x+O_\varepsilon(x^{1/2+1/A+\varepsilon})$。
- (iii) **[证明·概要]** $N_c(x)=G(1)x+O_\varepsilon(x^{1/2+\varepsilon})$。

*证明。*
- (i) 由 $N_0(y)=y$（$y\ge1$）直接得到。
- (ii) $\int v^{-\sigma}|d\Pi_1|\le\sum_\gamma2X_\gamma^{1/2-\sigma}/((\sigma-\frac12)\log X_\gamma)$。当 $A(\sigma-\frac12)>1$ 时它有限；又 $|dM|\le\exp_*(|d\Pi_1|)$，所以 $x\int_x^\infty|dM|/v\le x^\sigma\int v^{-\sigma}|dM|$。
- (iii) 用 Perron 公式把尾积分移到 $\sigma=\frac12+\delta$，那里 $G$ 有界（命题 2.2(iii)）。用宽 $\eta=x^{-1/A}$ 的光滑化，再利用 $dM$ 的密度 $\ll v^{-1/2+1/A+\varepsilon}$ 去光滑。∎

**数值（`b1_ncheck_out.txt`，真实零点谱，$A=2.5$，$x\le1.8\times10^7$）。** 在每个二进段上 $\max|N_c-G(1)x|/\sqrt x$ 为 0.027–0.052，无增长；$G(1)=0.99969$，拟合常数与之相对误差 $<10^{-6}$。

---

## 3. 构造 II：分层随机离散化（任务 2，离散部分）

### 3.1 构造

令 $F(x)=\sum_{j\ge1}\frac{\mu(j)}j\Pi_c(x^{1/j})$，于是 $\Pi_c(x)=\sum_m\frac1mF(x^{1/m})$。
- $F'(1^+)=\sum\mu(j)/j^2=6/\pi^2>0$；大 $x$ 时 $F'=\pi_c+O(x^{-1/2})$。
- 所以 $F$ 递增 **[证明·概要]**；数值上全部检查为单调。

把 $[1,\infty)$ 切成单位 $F$-质量胞元 $I_k=F^{-1}([k-1,k))$。在每个胞元内按 $dF|_{I_k}$ 独立随机取一个素数 $p_k$（前有限个可以取确定点）。

### 3.2 基本性质

**引理 3.1 [证明]。**
- (a) $|\pi_{\mathcal P}(x)-F(x)|\le1$。
- (b) $\mathbb E\,d\Pi_{\mathcal P}=d\Pi_c$，$\mathbb E\,d\psi_{\mathcal P}=d\psi_c$。
- (c) $|\Pi_{\mathcal P}-\Pi_c|\ll\log\log x$，$|\psi_{\mathcal P}-\psi_c|\ll\log x\log\log x$。从而 $\psi_{\mathcal P}(x)=x+O(x^{1/2}\log^2x)$。

*证明。*
- (b) $\mathbb E\sum_k\sum_m\frac1m\delta_{p_k^m}=\sum_m\frac1m\,(y\mapsto y^m)_*dF=\sum_m\frac1m\,dF(x^{1/m})=d\Pi_c$。
- (c) 由 (a) 对每个 $m\le\log x/\log p_1$ 求和，再分部积分。
- $\psi_c$ 的界：(2.1) 中的零点和 $\le\sqrt x\sum_{\gamma\le x^{1/A}}2/\gamma\ll\sqrt x\log^2x$。∎

**命题 3.2。** 令
$$R(s)=\log\zeta_{\mathcal P}(s)-\log\zeta_c(s)=\sum_k\sum_m\frac1m\big(p_k^{-ms}-\mathbb E\,p_k^{-ms}\big).$$
- (i) **[证明]** 对胞元内的**任意**取点，$R$ 都延拓为 $\sigma>0$ 上的解析函数。
- (ii) **[证明·概要]** 几乎必然有 $\sup_{\sigma\ge\frac12,|t|\le T}|R(\sigma+it)|\ll\sqrt{\log T\log\log T}$。

*证明。*
- (i) $|y^{-ms}-y'^{-ms}|\le m|s||y-y'|\min(y,y')^{-m\sigma-1}$，且 $|I_k|\asymp\log p_k$。所以 $\sum_k|s|\log p_k\,p_k^{-\sigma-1}\asymp|s|\int x^{-\sigma-1}dx<\infty$；$m\ge2$ 的项更好。
- (ii) $R$ 的各项独立、均值为零、有界。在 $\sigma=\frac12$ 处，方差界为 $\sum_k\min(4p_k^{-1},t^2\log^2p_k\,p_k^{-3})\ll\log\log t$。用 Hoeffding 不等式、$T^{-3}$ 网格（导数有多项式界）和 Borel–Cantelli 即得。∎

**推论 3.3。**
- (a) **[证明]** $\zeta_{\mathcal P}=\zeta_c e^{R}$。所以 $\zeta_{\mathcal P}$ 在 $\sigma>\frac12$ 上无零点（RH$_{\mathcal P}$），并且在 $\zeta_c$ 能延拓到的任何 $\sigma>0$ 区域里，二者的零点与奇点完全相同。离散化**精确地保持谱**。
- (b) **[证明·概要]** $N_{\mathcal P}(x)=\rho_{\mathcal P}x+O_\varepsilon(x^{1/2+\varepsilon})$，其中 $\rho_{\mathcal P}=G(1)e^{R(1)}$。证明用 Perron 公式：$|\zeta_{\mathcal P}(\frac12+\delta+it)|\ll e^{C\sqrt{\log t\log\log t}}\ll t^\varepsilon$；$N_{\mathcal P}$ 单调，可直接夹逼去光滑。

### 3.3 S 的转移

**命题 3.4 [证明·概要]。** 对每个 $N\ge3$，
$$\mathbb P\Big(|S_{\mathcal P}(N)-S_c(N)|\ge N^{1/2+1/A}\log^4N\Big)\le N^{-3}.$$
因此几乎必然对一切充分大的整数 $N$ 成立。$A>2$ 时误差为 $o(N)$。

*证明。* 记 $d\varepsilon=d\psi_{\mathcal P}-d\psi_c=\sum_kd\varepsilon_k$，各项独立且均值为零。则
$$S_{\mathcal P}-S_c=2C+Q,\qquad C=\sum_k\int\nu_c(N-b)\,d\varepsilon_k(b),\qquad Q=\iint_{a+b\le N}d\varepsilon\,d\varepsilon,$$
其中 $\nu_c=\psi_c-(x-1)$。
- **$C$ 的估计。** $C_k$ 只依赖胞元 $k$。$|C_k|\ll\log p_k\cdot|I_k|\cdot\sup|\nu_c'|\ll L^2\,(N-p_k)^{1/A-1/2}L$，$m\ge2$ 的项类似。所以 $\sum_k|C_k|^2\ll L^5N^{2/A}$，由 Hoeffding 不等式，$C\ll L^3N^{1/A}$ 的概率 $\ge1-N^{-4}$。
- **$Q$ 的对角部分。** 若胞元盒完全落在 $a+b\le N$ 一侧，贡献 $=\mathrm{Var}(\log p_k)\ll L^2/p_k^2$，可求和。跨越 $a+b=N$ 的 $(k,m,m')$ 只有 $O(L^2)$ 个，每个贡献 $\le L^2$。
- **$Q$ 的非对角部分。** 完全在一侧的胞元对贡献 $(\sum_k\Delta W_k)^2$，其中 $\Delta W_k=\log p_k-\mathbb E\log p_k$，量级 $O(L^2)$。跨越直线的胞元对约有 $N/L$ 个（$m=m'=1$），度数有界，各对独立、均值为零、$|\cdot|\le L^2$。按有界度依赖图的鞅（Azuma）不等式，偏差 $\ll\sqrt{NL^3}\,L$。

  **分层是关键。** 若改用独立 Bernoulli（Cramér 型）取素数，对角部分会多出 $\sum_{2p\le N}\log^2p\approx\frac12NL$；分层抽样中每个胞元恰有一个素数，这一项被方差 $\mathrm{Var}(\log p_k)$ 抵消。∎

**注 3.5（整数值素数）[证明·概要]。**
- 在每个整数 $n$ 处以概率 $q_n=F(n+\frac12)-F(n-\frac12)$ 独立地宣布“素数”（Cramér 型），就得到**互不相同的整数素数**，$\Lambda_{\mathcal P}(n)\in\{0,\log n\}$。可以进一步只在与小素数互素的 $n$ 上取（Granville 型），以模仿局部密度。
- 这时：RH$_{\mathcal P}$ 成立（$R$ 只在 $\sigma>\frac12$ 解析，方差 $\sum q_nn^{-2\sigma}$）；$N_{\mathcal P}$ 的估计同上；用整数计数测度定义的 $S^{\rm int}_{\mathcal P}=\sum_{a+b\le N}(\Lambda_{\mathcal P}(a)-1)(\Lambda_{\mathcal P}(b)-1)$ 满足
$$S^{\rm int}_{\mathcal P}=S_c+\tfrac12NL+O\big(N(\log N)^{1/2+\varepsilon}\big)$$
  （以高概率；$\frac12NL$ 是 Cramér 对角项）。
- 代价是显式公式的误差从 $O(\log x\log\log x)$ 变成 $O(\sqrt{x\log x\log\log x})$。这些都不影响 $L^3$ 对 $L^{2}$ 的比较。

---

## 4. S_P 的计算（任务 3）

### 4.1 双线性展开与截断修正

$\nu_c=\nu_0+\sum_\rho\nu_\rho$，其中 $\nu_0=-\log x$，$\nu_\rho(x)=-\mathbf 1_{x\ge X}(x^\rho-X^\rho)/\rho$，$\rho$ 取遍 $\frac12\pm i\gamma$。$S_c$ 是这些分量的双线性型。对一对 $(\rho_1,\rho_2)$，
$$B(\rho_1,\rho_2):=\iint_{a+b\le N}d\nu_{\rho_1}\,d\nu_{\rho_2}=\int_{X_1}^{N-X_2}a^{\rho_1-1}\frac{(N-a)^{\rho_2}-X_2^{\rho_2}}{\rho_2}\,da .$$
无截断时为 $N^{\rho_1+\rho_2}\Gamma(\rho_1)\Gamma(\rho_2)/\Gamma(\rho_1+\rho_2+1)=N\cdot c\,N^{i\tau}$（LS 的系数）。逐项展开截断得：

**命题 4.1 [证明·概要]。**
$$\frac{B(\rho_1,\rho_2)}N=c\,N^{i\tau}-\frac{N^{\rho_2-1}X_1^{\rho_1}+N^{\rho_1-1}X_2^{\rho_2}}{\rho_1\rho_2}+\frac{X_1^{\rho_1}X_2^{\rho_2}}{N\rho_1\rho_2}+O\Big(\frac{X_1^{3/2}\gamma_2}{N^{3/2}\gamma_1}+\frac{X_2^{3/2}}{N^{3/2}\gamma_2^2}\Big).$$
第二项对 $(\rho_1,\rho_2)$ 求和后是**秩一**的：$-2\big(\sum_\rho N^{\rho-1}/\rho\big)\big(\sum_\rho X_\rho^\rho/\rho\big)$。$\nu_0$ 的交叉项为 $O(N^{-1/2}L\cdot|D|)$，其中 $D(y)=\sum y^{i\gamma}/\gamma$。

于是，若 $N$ 是**干净**的，即每个 $X_\gamma\le N$ 的零点都满足 $X_\gamma\gamma\le N^{1-\eta}$，则
$$\frac{S_c(N)}N=2\Re\!\!\sum_{\gamma_1,\gamma_2\in Z_N}\!\!c(\gamma_1,\gamma_2)N^{i\tau}+O_{A,\eta}\big(N^{-\min(\eta,1/(2A+2))}L^2\big),\qquad Z_N=\{\gamma:X_\gamma\le N\}.\tag{4.1}$$
异号零点对的贡献按 Stirling 公式为 $e^{-\pi\min|\gamma|}$ 量级，可忽略。秩一项绝对值 $\ll N^{-1/2}L^2\cdot N^{A/(2A+2)}$。

### 4.2 截断跳跃技巧

对一列稀疏的 $N_k$（$\log N_{k+1}\ge(A+2)\log N_k$），把“过渡窗” $W_k=\{\gamma:N_k^{(1-\eta)/(A+1)}<\gamma\le N_k^{1/A}\}$ 中零点的截断点改为 $X_\gamma=2N_k$。由引理 2.1 后的注，正性保持；命题 2.2–2.4、3.2–3.4 只用到 $X_\gamma\ge\gamma^A$，也都保持。改动后每个 $N_k$ 都是干净的，(4.1) 成立。

### 4.3 主定理

**定理 4.2（单个 $N$：A2 啁啾格点）[证明·概要，依赖 LS §5.2 的 A2 计算]。**
- 设 $N$ 大，$Z$ 由以下两部分组成：
  - 在 $[N^{1/(4(A+1))},N^{1/(2(A+1))}]$ 中的二进带 $[T/2,T)$ 上取 LS §5.2 的 A2 啁啾格点（按 RvM 密度随机占据，每带一个相位 $a_T$ 使 $2\Re\kappa_T>0$）；
  - 其余高度取任意“一般”零点，例如真实零点。
- 由 (4.1) 与 LS §5.2，$S_c(N)/N\ge c\sum_T\log^2T-O(\text{一般部分})\gg L^3/A^3$。
- 再由命题 3.4，离散系统的 $S_{\mathcal P}(N)\gg NL^3/A^3$，同时 $\psi_{\mathcal P}$ 满足 §3 的全部性质。
- A2 的 $\psi$ 在一切 $y$ 处都小（线性和只在 $\sqrt T$ 窗口内相干）。这一点是 LS 的 [证明·概要]，本文只给数值 [数值]。

**定理 4.3（统计屏障的 Beurling 实现）[证明·概要，依赖 MSL 纸面定理]。** 存在单个离散 Beurling 系统 $\mathcal P$（实数值素数，按 §3 分层抽样），满足：
1. $d\Pi_{\mathcal P}\ge0$ 离散，$|\pi_{\mathcal P}-F|\le1$；
2. RH$_{\mathcal P}$，$\psi_{\mathcal P}(x)=x+O(x^{1/2}\log^2x)$；
3. $N_{\mathcal P}(x)=\rho_{\mathcal P}x+O_\varepsilon(x^{1/2+\varepsilon})$；
4. 截断显式公式的谱 $Z$ 是 MSL 点集 $A$，满足 MLF 性质 1–4 与线性抵消 MSL(1)，即 LS 定理 5.2 列出的全部零点统计；
5. 沿 $N_k=X$（MSL 的选定二进整数）有 $|S_{\mathcal P}(N_k)|\gg N_k(\log N_k/\log\log N_k)^3$。

用 MWL 代替 MSL，则得到在整段整数 $N\in[Y,2Y]$ 上的 RMS 版本 $\gg(\log Y/\log\log Y)^{5/2}$。

*证明要点。*
- MSL 的第 $n$ 组只用高度 $\le2^{2n+1}=X^{o(1)}$ 的零点，所以组内零点在 $N=X$ 处全激活，Taylor 修正为 $X^{-1+o(1)}$；后续组的高度 $>X$，在 $N=X$ 处未激活。用 §4.2 让每个 $X$ 都干净。
- 于是 $S_c(X)/X$ 等于 MSL 平方和在激活零点上的截断（带修正系数的固定零点只出现在非选定壳中）加 $o(1)$。
- MSL 的“实验 II 减实验 I”论证只用到三点：被平均的量是零点构形的双线性型；组 $n$ 的跨半包对系数为 $cX^{i\tau}(1+O(\varepsilon^2))$；其余对在两个实验中边缘分布相同。这三点对 (4.1) 逐字成立，所以存在实现使 $|S_c(X)/X|\gg n^3$。
- 再由命题 3.4 与 Borel–Cantelli 转到离散系统。
- 性质 1–3 对任何满足计数界的 $Z$ 都成立（§2–§3），与组的选择无关。∎

### 4.4 数值（任务 3）

**(a) 完整离散系统**（`b1_model.py`，$N_0=2^e$，$A=2.5$）。分层随机素数：$2^{24}$ 时 $1.18\times10^6$ 个。$S_{\mathcal P}$ 按素数幂表精确计算；$S_c$ 在步长 8 的网格上用 FFT 卷积计算。三个谱模型：
- REAL：真实零点（截断到 $N_0^{1/A}$）；
- A2：在 $[16,128)$ 的带上换成锁定的啁啾格点；
- SLIP：同一格点，每 4 个格点随机滑移，不对齐。

| $e$ | 模型 | $\min\frac{d\psi_c}{dx}$ | $\max\frac{\lvert\psi_{\mathcal P}-x\rvert}{\sqrt x}$ | $\max\frac{\lvert N_{\mathcal P}-\rho x\rvert}{\sqrt x}$ | $S_c(N_0)/N_0$ | $S_{\mathcal P}(N_0)/N_0$ | 零点对和 (4.1) | sd$\frac{S_{\mathcal P}-S_c}N$ |
|---|---|---|---|---|---|---|---|---|
| 21 | REAL | 0.67 | 0.57 | 0.19 | +0.049 | +0.055 | +0.013 | 0.016 |
| 21 | A2 | 0.67 | 0.65 | 0.23 | **+0.683** | **+0.685** | +0.627 | 0.015 |
| 21 | SLIP | 0.67 | 0.77 | 0.20 | −0.030 | −0.030 | −0.076 | 0.016 |
| 24 | REAL | 0.89 | 0.60 | 0.19 | −0.189 | −0.183 | −0.124 | 0.006 |
| 24 | A2 | 0.89 | 0.67 | 0.20 | **+0.601** | **+0.605** | +0.664 | 0.008 |
| 24 | SLIP | 0.89 | 0.92 | 0.21 | +0.309 | +0.311 | +0.355 | 0.008 |
| 24（种子 2） | REAL | 0.89 | 0.59 | 0.20 | −0.189 | −0.193 | −0.124 | 0.008 |
| 24（种子 2） | A2 | 0.89 | 0.90 | 0.28 | **+0.855** | **+0.848** | +0.912 | 0.006 |

另外的观察：
- $|\psi_{\mathcal P}-\psi_c|\le26$（$\log x\log\log x\approx47$）。
- $\rho_{\mathcal P}=0.7463$，拟合值与 $G(1)e^{R(1)}$ 吻合到 $10^{-5}$。
- 在 $|\log N-\log N_0|\le0.02$ 的窗口内，$S_c/N$ 与 (4.1) 的相关系数为 0.87–0.999，rms 差 0.03–0.05。差值来自过渡零点（这些 $N$ 不干净）。
- 窗口内 $(S_{\mathcal P}-S_c)/N$ 的最大值 $\le0.045$（$e=21$）和 $\le0.022$（$e=24$，两个种子）。

结论：**离散化与截断都忠实地传递了零点对展开。** 但在这么小的 $N$ 上，锁定带只有 $T\le128$，信号（约 0.6）与真实零点的自然起伏（宽范围内 $\max|S_c/N|\approx0.74$）同量级。增长要看 (b)。

**(b) 大 $N$ 的零点对展开**（`b2_growth.py`；所有零点 $X_\gamma\gamma\le N/10$，即干净，(4.1) 适用）。锁定带为 $[T/2,T)$，$64\le T\le T_{\max}(\ell)$；其下用真实零点；对照组用同样截断的真实零点。

| $\ell=\log N$ | $T_{\max}$ | REAL：$S/N$ | A2：$S/N$ | $0.052\sum\log^2T$ | A2 $\max\lvert D\rvert$ | 秩一修正 |
|---|---|---|---|---|---|---|
| 20 | 128 | +0.41 | **+2.20** | 2.12 | 0.47 | $<3\times10^{-4}$ |
| 25 | 512 | −0.16 | **+4.61** | 5.75 | 0.61 | $10^{-4}$ |
| 30 | 2048 | +0.13 | **+8.72** | 11.3 | 0.63 | $<10^{-4}$ |
| 40 | 4096 | −0.20 | **+13.2** | 14.9 | 0.69 | $10^{-9}$ |
| 60 | 4096 | −0.34 | **+13.3** | 14.9 | 0.65 | $10^{-11}$ |

- A2 的逐壳值 $2\Re\kappa_T/\log^2T\approx0.03$–$0.058$，与 LS 的渐近常数 0.052–0.058 一致。
- $\ell=40,60$ 两行因计算量限制把 $T$ 截在 4096，所以不再增长。按 (4.1)，在 Beurling 系统中真正的上限是 $T\le N^{1/(A+1)}$。
- **$S/N$ 跟随 $\sum_{T\le T_{\max}}\log^2T\asymp(\log T_{\max})^3\asymp(L/(A+1))^3$ 增长，而 $\psi$ 始终很小。**

---

## 5. 解释（任务 4）

### 5.1 元定理

**元定理 5.1 [证明·概要；$S$ 的下界依赖 MSL 纸面定理]。** 设论证 $\mathcal A$ 对“素数”的使用，仅限于对满足以下 (H1)–(H5) 的**每一个**离散 Beurling 系统都成立的命题：
- (H1) RH$_{\mathcal P}$，且 $\psi_{\mathcal P}(x)=x+O(x^{1/2}\log^2x)$；
- (H2) $d\Pi_{\mathcal P}\ge0$，素数离散，与光滑 $F$ 的偏差 $\le1$（或在变体中：素数是互不相同的整数，$\Lambda_{\mathcal P}(n)\in\{0,\log n\}$，并可带局部密度）；
- (H3) $N_{\mathcal P}(x)=\rho_{\mathcal P}x+O_\varepsilon(x^{1/2+\varepsilon})$，$dN_{\mathcal P}\ge0$；
- (H4) 截断显式公式 $\psi_{\mathcal P}(x)=x-\sum_{X_\gamma\le x}2\Re\frac{x^\rho-X_\gamma^\rho}\rho+O(\log x\log\log x)$，$X_\gamma\ge\gamma^{2+}$；
- (H5) 谱 $Z$ 满足 LS 定理 5.2 的全部统计（RvM、壳上 sine 核对关联、直到 $A_0\log V$ 的形状因子、线性和抵消）。

那么 $\mathcal A$ 不能证明 $S(N)=o\big(N(\log N/\log\log N)^3\big)$，更不能证明 $S\ll N\log^{3-\theta}N$。

*证明。* 若能证明，就同样适用于定理 4.3 的系统，矛盾。∎

**与 LS 定理 5.2 的关系。** LS 的统计屏障说“只用零点统计不够”，但留下了“也许 $\Lambda\ge0$、素数的离散性会阻止 MSL”这一可能（LS §5.5 的“定理的边界”）。本文把这条退路**完全堵上**：
- 正性、离散性、整数计数（$\theta=\frac12+\varepsilon$）、截断显式公式都可以与锁相共存；
- 加性统计量 $S$ 对离散化不敏感（命题 3.4）。

### 5.2 Beurling 系统违反了 ℚ 的哪些性质

| $\mathbb Q$ 的性质 | 定理 4.3 的系统 | 是否构成障碍 |
|---|---|---|
| $\Lambda\ge0$，素数离散 | 有 | **否**（命题 3.4） |
| $\Lambda$ 支撑在整数上，$\Lambda(n)\in\{0,\log n\}$ | 有（注 3.5） | **否**：$S$ 只多出 $\frac12NL$ |
| 局部密度、奇异级数（模 $q$ 结构） | 可模仿（Granville 型）或缺失 | **否**：NR §4 证明 $q\ge2$ 部分 $M(N)\ll N\log N$；Beurling 侧没有这一项，结论不变 |
| RH、$\psi=x+O(\sqrt x\log^2x)$ | 有 | — |
| 零点统计（RvM、对关联、形状因子、线性和） | 有（MSL） | **否**（LS 定理 5.2） |
| 整数计数 $N(x)=\lfloor x\rfloor$，$\theta=0$ | **无**：$\theta=\frac12+\varepsilon$，且一般不可能 $<\frac12$（自然边界，命题 2.3(ii)） | **候选** |
| 函数方程、越过 $\sigma=\frac12$ 的亚纯延拓、近似函数方程（Riemann–Siegel） | **无** | **候选** |
| **全尺度可见性**：每个零点从 $x\approx1$ 起就出现在 $\psi(x)$ 中（Landau–Gonek：$x\le T$ 时 $\sum_{\gamma\le T}x^{i\gamma}\approx-\frac T{2\pi}\Lambda(x)x^{-1/2}$；Weil 显式公式：零点与 $\log$ 素数幂 Fourier 对偶） | **无**：零点 $\gamma$ 只在 $x\ge X_\gamma\ge\gamma^{2+}$ 才开启；小尺度的素数“尖峰”由无零点的因子 $e^{R(s)}$ 承载，而不是由高零点承载（推论 3.3） | **候选（我认为最可能）** |
| 加性封闭（$\mathbb N+\mathbb N\subset\mathbb N$，整数就是全体 $\mathbb N$） | **无** | 与 $\theta=0$ 同一件事 |

### 5.3 正性什么时候才会成为约束 [启发式]

本构造中正性很“便宜”，因为截断指数 $A>2$ 让开启的零点个数 $\ll x^{1/A}\log x=o(\sqrt x)$，零点项按绝对值就小于 1（引理 2.1）。若要求零点更早可见，即可见性指数 $A$ 更小：
- **$1<A\le2$：** 正性要求线性和满足 $|\sum_{\gamma\le x^{1/A}}x^{i\gamma}|\le\frac12\sqrt x$，即在 $x\in[T,T^2]$ 上有平方根抵消。
  - 对 $\mathbb Q$，Gonek 的一致 Landau 公式在 $x\ge T$ 时给出 $\ll\sqrt x\log x\log\log x$，大致满足 [二手]。
  - MSL 的 (1) 只给出 $V/\log^4V$，在 $A<2$ 时不够；但 MSL 型格点在这一尺度上并不共振，所以很可能仍然满足。
- **$A\le1$（Landau–Gonek 区间 $x\le T$）：** 正性加离散性迫使零点和在 $x\le T$ 上表现为“正的离散梳子减 1”，即零点集与某个正离散测度 Fourier 对偶（晶体型刚性）。在这一区间，随机或格点型的零点构形一般都会破坏 $\Lambda\ge0$。

所以，若正性要阻止锁相，只可能在可见性指数 $A\lesssim1$ 时发生。这需要 $\zeta_{\mathcal P}$ 越过临界线延拓，并带有某种对偶结构，即 $\theta<\frac12$ 以上的东西。这与 §5.2 的结论一致。

### 5.4 候选的新输入 [启发式]

1. **近似函数方程 / Riemann–Siegel 带限性。**
   - 在 $\mathbb Q$ 中，$Z(t)=2\sum_{n\le\sqrt{t/2\pi}}n^{-1/2}\cos(\vartheta(t)-t\log n)+O(t^{-1/4})$：零点由**整数** $n\le\sqrt{T/2\pi}$ 的频率决定。局部瞬时频率在 $[0,\frac12\log\frac T{2\pi}]$ 中，零点密度恰好饱和这一带宽。
   - A2 锁相条件 $\varphi(\gamma)+\gamma\ell-b_T\gamma\equiv a$ 可改写为 $\vartheta(\gamma)+\frac\gamma2\log\frac{2\pi N}{1.5T}\equiv a'\pmod\pi$。这是一个瞬时频率约为 $\frac12\log\frac{NT}{1.5T}\approx\frac12\log N$ 的“单项余弦”的零点格，而 $\frac12\log N$ **严格大于** RS 带宽上界 $\frac12\log\frac T{2\pi}$（对一切 $T<N$）。
   - 由此得到一个直观的猜测：$\zeta$ 的零点不能与带外的啁啾高度相关。但我**没有**把它变成证明。按 LS §7.4，这一相关在素数侧就等价于小弧指数和 $\sum\Lambda(n)e(n\beta)$（$\beta\approx T/N$）的带相位平方，形式上是循环的。新东西只能来自“零点由长 $\sqrt T$ 的整数 Dirichlet 多项式决定”这一刚性。Beurling 系统没有它，因为 $\theta\ge\frac12$，没有 Poisson 求和。
2. **全可见性 + 正性（Landau–Gonek 尺度的晶体对偶）。** 见 §5.3。

两者都源于 $N(x)=\lfloor x\rfloor$。

---

## 6. 结论与下一步（任务 5）

### 6.1 结果与强度

1. **[证明]** 任意计数 $\ll T\log T$ 的临界线谱都可以由连续 Beurling 系统在截断显式公式意义下实现：$d\Pi\ge0$，$\sigma>\frac12$ 无零点，$N_c=G(1)x+O(x^{1/2+1/A+\varepsilon})$（概要版为 $x^{1/2+\varepsilon}$）。
2. **[证明·概要]** 分层随机离散化：$\zeta_{\mathcal P}=\zeta_ce^R$，$R$ 在 $\sigma>0$ 解析，谱精确保持；$N_{\mathcal P}=\rho x+O(x^{1/2+\varepsilon})$；$S_{\mathcal P}=S_c+O(N^{1/2+1/A}\log^4N)$。
3. **[证明·概要]** 干净 $N$ 处的零点对展开 (4.1)，以及截断跳跃技巧。
4. **[证明·概要，依赖 MSL]** 定理 4.3：$|S_{\mathcal P}(N_k)|\gg N_k(L/\log L)^3$，且满足 (H1)–(H5)。A2 单点版本见定理 4.2，有数值支持。
5. **[证明·概要]** 元定理 5.1：带符号路线在 Beurling 公理下被**实现**而非被阻止。正性、离散性、整数支撑、局部密度、全部零点统计都不是能阻止锁相的输入。

### 6.2 对项目的含义

- 在 RH 下证明 $S\ll NL^{2}$（甚至 $o(NL^3/(\log L)^3)$），**必须**使用 $\mathbb Q$ 的乘法结构与加法结构的耦合：$N(x)=\lfloor x\rfloor$，及其推论函数方程、近似函数方程、全可见性。这类信息在“RH + 显式公式 + 统计”的框架里完全不出现。
- 项目现有的路线（能量、带符号、圆法、矩阶梯）都只用到 (H1)–(H5) 中的内容，因此**原则上不可能完成**。建议：
  - 把目标改写为条件定理，例如 RH + 引理 S₁（LS §8.3），或 RH + GS 型对关联假设；
  - 或者把攻击点明确转到近似函数方程这一层。

### 6.3 精确的下一步

1. **[待证，首选] θ<½ 的 Beurling 检验。**
   > **问题 6.1。** 是否存在离散 Beurling 系统，同时满足：$N_{\mathcal P}(x)=\rho x+O(x^{\theta})$（某个 $\theta<\frac12$）；RH$_{\mathcal P}$；其零点（此时是 $\sigma>\theta$ 上解析函数的真零点）实现 A2/MSL 锁相，使 $S_{\mathcal P}\gg NL^{2+\delta}$？
   - 若存在，项目目标连同函数方程以外的全部解析结构都不够，只剩函数方程或完全算术的输入。
   - 若不存在，阻止它的机制（$\theta<\frac12$ 推出越过临界线的延拓，加上 $d\Pi\ge0$）就是要找的引理。它对 $\mathbb Q$ 成立，因为 $\theta=0$。
   - 可执行的第一步：保持 $N=\lfloor x\rfloor+O(x^\theta)$，用**相干地移动有理素数**的办法（$p\mapsto p+\delta(p)$，$\delta\asymp\sqrt p/\log$），把 $\zeta$ 的零点移动不到一个网格步长（MSL 的移动量），从而实现锁相；然后检查 $\zeta_{\mathcal P}=\zeta\cdot\prod\frac{s-\rho'}{s-\rho}\cdot e^{R}$ 在 $\sigma=\theta$ 上的增长。初步估计 [启发式]：$R$ 含因子 $s$，可能有 $e^{c|t|}$ 级增长，这会破坏 $\theta<\frac12$。这正是“刚性”的候选来源，值得精确计算。
2. **[待证] 最小可见性指数。** 定义 $A^*$ 为下确界：使得存在满足 (H1)–(H5) 且截断 $X_\gamma\le\gamma^{A}$ 的锁相系统的 $A$。本文给出 $A^*\le2^+$ [证明]。§5.3 猜测 $A^*\le1^+$；若 $A^*>1$ 可证，就得到“Landau–Gonek 尺度的正性阻止锁相”这一真正的新引理。
3. **[数值，便宜]** 对真实零点，计算 LS 引理 S₁ 的胞元乘积相位与 §5.4 的“带外啁啾相关” $\sum_{\gamma\in I}e^{i(\vartheta(\gamma)+\frac\gamma2\log(2\pi N/1.5T))}$ 的分布，并与 RS 带内频率对照，检验 §5.4 的直观猜测。

---

### 附：文件（`D:\MathSolving\BlueTriangleNew_followup\beurling\`）

| 文件 | 内容 |
|---|---|
| `bcommon.py` | 复 $\log\Gamma$（取自 lemmaS 的实现）、$c(\gamma_1,\gamma_2)$、零点表读取（`lemmaM2\zeros_T100000.npy`）、Möbius 函数 |
| `b1_model.py` → `b1_e{18,21,24}_s1_out.txt`、`b1_e24_s2_out.txt`（及 `*_log.txt`、`*.npz`） | 完整的连续系统与分层随机离散系统：正性、$\psi$、$N_c$/$N_{\mathcal P}$（$u$ 网格上 FFT 求 $\exp_*$）、$S_c$（FFT 卷积）、$S_{\mathcal P}$（素数幂表精确计算）、零点对和 (4.1)；三个谱模型 REAL/A2/SLIP |
| `b1_ncheck.py` → `b1_ncheck_out.txt` | $N_c(x)-G(1)x$ 的离散化无关性检验（$u$ 网格 $2^{20}$–$2^{22}$） |
| `b2_growth.py` → `b2_growth_out.txt` | $\log N=20$–$60$ 的零点对展开：A2 对 REAL，以及秩一截断修正的大小 |
