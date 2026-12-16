# Lemma M₂（𝔉 的单位窗二阶矩）研究笔记：四点结构、RH 的能力边界与两个障碍定理

日期：2026-12-13。纯数学研究，不涉及 Lean。

**标记约定**
- **[证明]**：本文给出完整论证，或只引用标明出处的已发表定理、项目笔记中已标为 [证明] 的结果。
- **[证明·概要]**：关键不等式都已写出，常数和边界记账从略。
- **[启发式]**：依赖模型、随机相位或数值证据。
- **[待证]**：明确的开放命题。
- **[二手/凭记忆]**：未在本次工作中重新核对原文的文献陈述。

**与前文对齐。** 记号沿用 route2_peak_propagation.md（下称 R2）与 route1_pair_cancellation.md（下称 R1）。

- $F(x,T)=\sum_{0<\gamma,\gamma'\le T}x^{i\Delta}w(\Delta)$，其中 $w(u)=4/(4+u^2)$，$\Delta=\gamma-\gamma'$。
- $\mathfrak F(\alpha,T)=F(T^\alpha,T)\big/\big(\tfrac{T}{2\pi}\log T\big)$。这与 R2 §1.5、R1 的 $\mathbf F$ 是同一个量。
- R2 命题 5.2 需要的范围是 $1\le b\le\log T$，实际进入的是加权量 $\int_1^\infty\alpha^{-2}\mathfrak F(\alpha,T)^p\,d\alpha$（见 R2 §5.3 论证第 3 步）。
- Lemma M₂(η)：RH ⇒ 对 $1\le b\le\log T$，$\int_b^{b+1}\mathfrak F^2\ll(\log T)^{1-\eta}$。

---

## 0. 结论速览

1. **[证明] M₂ 并不是真正的平均型假设。** 由 $\mathfrak F$ 在 $1/\log T$ 尺度上的 Harnack 性质：
   - M₂(η) ⇒ $\sup_{1\le\alpha\le\log T}\mathfrak F(\alpha,T)\ll(\log T)^{1-\eta/2}$；
   - 反过来，$\sup\mathfrak F\ll(\log T)^{1-\theta}$ ⇒ M₂(θ)。

   对一般 $p>1$ 和 Orlicz 型矩也有同样的等价（§2）。因此 R2 §5.3 中“(M_p) 是平均陈述，严格弱于 GS 一致界”这句话需要更正：(M_p) 在指数意义下等价于 GS 定理 5(A) 型的**一致点态**节省。

2. **[证明] 第一个障碍：von Koch 屏障。** 把第 1 条与 R1 命题 5.3、定理 B，以及 Goldston–Suriajaya 的 (21) 式 $\psi(N)-N\ll\sqrt{\mathcal E(N)\log N}$（本次已对照 arXiv 原文）串起来：
   - RH + M₂(η) ⇒ $\psi(x)-x\ll\sqrt x(\log x)^{2-\eta/4}$；
   - RH + $\int_b^{b+1}\mathfrak F\log(e+\mathfrak F)\ll1$ ⇒ $\psi(x)-x=o(\sqrt x\log^2x)$。

   而仅凭 RH 改进 von Koch（1901）的 $\sqrt x\log^2x$，即便只是改成 $o(\cdot)$，据我所知都是公开问题 [二手/凭记忆：Gallagher–Mueller 需要另加对关联猜想]。所以 **Lemma M₂ 至少和“仅凭 RH 改进 von Koch 界”一样难。** 同样的结论适用于 R2 矩阶梯中**任何**带幂次节省的假设，也适用于任何通过绝对值优函数 $\mathcal E(N)$ 改进 LZ 的方法（§5）。

3. **[证明·概要] 第二个障碍：AH 格点。** 若零点满足格点形式的 Alternative Hypothesis（归一化零点差落在 $\tfrac12\mathbb Z$ 附近），则 $\int_{3/2}^{5/2}\mathfrak F^2\ge c\log T$，M₂ 失败。由此，RH ⇒ M₂ 蕴含 RH ⇒ ¬AH，这也是公开问题。
   - **[证明]** 在函数层面，存在显式的正定函数 $G_T$。它满足 RH 下关于 $\mathfrak F$ 的全部函数层面已知约束（Montgomery 定理、正定性、单位窗 $L^1$、CCCM 长窗常数、GGOS 下界、点态 $\le\log T$），但 $\int_{3/2}^{5/2}G_T^2\asymp\log T$。
   - 数值上，½ℤ 离散正弦过程的 $\int_{1.5}^{2.5}G^2\approx0.67\lambda$（$\lambda$ 对应 $\log T$），CUE 约为 1.04（§4）。

4. **[证明] 大值方法的上限。** 在对关联测度上做 Halász–Montgomery 对偶，再结合 Montgomery 定理，得到：$1/\log T$ 分离、且 $\mathfrak F\ge V$ 的点数 $\le C\log^2T/V^2$（$V\ge C\sqrt{\log T}$）。在关键范围 $V\le\log T$ 内，它**从不**优于 $L^1$ 给出的 $C\log T/V$。失败的根源是 $\mathfrak F(0)\asymp\log T$；AH 模型正好让两条界在 $V\asymp\log T$ 处同时取等（§3.1）。

5. **[证明] 矩转移真正需要的量。** $\sum_j(E_j/j^2)^2$ 中**同层及近邻层**（$|t-t'|\le K$）的部分，在 RH 下无条件 $\ll KJ$。缺口完全来自**跨层对齐**。另外：
   - $(H_p)$ ⇒ $\max_jE_j/j^2\ll J^{1/p}$，所以矩假设并不比相应的点态假设弱；
   - **[证明·概要]** 在 AH 模型中 M₂ 失败，而 $(H_\infty)$ 仍然成立，说明 M₂ 严格强于所需（§6）。

6. **数值（§7）。** 用 $T\le10^5$ 的 138069 个零点（自算，并与 mpmath 核对）：
   - $\mathfrak F(\alpha,T)\approx d_T:=N(T)/(\tfrac T{2\pi}\log T)$，即对角项，起伏约 $1.1/\sqrt T$；
   - $\int_b^{b+1}\mathfrak F^2\approx d_T^2\approx0.57$，而 $\log T=11.5$；
   - $\alpha=2$ 处没有尖峰，各层之间的相关接近 0。

   真实世界里 M₂ 是“平凡地”成立的，但这与可证性无关。

7. **结论。** 仅凭 RH 无法用现有工具证明 M₂ 或其任何幂次节省版本。下一步必须绕开 $\mathcal E$ 这个绝对值优函数，用到 $S$ 的**符号**（§8）。

---

## 1. ∫𝔉² 的四点表示与素数端表示（任务 1）

### 1.1 四点零点和

**[证明]** 设 $\phi\ge0$ 可积，$\hat\phi(\xi)=\int\phi(\alpha)e^{-i\alpha\xi}d\alpha$。由于 $\mathfrak F$ 为实值，$\mathfrak F^2=\mathfrak F\overline{\mathfrak F}$，展开得
$$\int\phi(\alpha)\mathfrak F(\alpha,T)^2d\alpha=\Big(\frac{2\pi}{T\log T}\Big)^2\sum_{\gamma_1,\gamma_2,\gamma_3,\gamma_4\le T}w(\gamma_1-\gamma_2)\,w(\gamma_3-\gamma_4)\;\hat\phi\big(-[(\gamma_1-\gamma_2)-(\gamma_3-\gamma_4)]\log T\big).\tag{1.1}$$
取 $\phi$ 为 $[b,b+1]$ 的光滑化，则 $\hat\phi(\xi)=e^{-i(b+\frac12)\xi}\,\hat\phi_0(\xi)$，其中 $\hat\phi_0$ 实质支撑在 $|\xi|\lesssim1$。因此 (1.1) 是对满足
$$|(\gamma_1-\gamma_2)-(\gamma_3-\gamma_4)|\lesssim1/\log T$$
的四元组求和，每项带相位 $T^{i(b+1/2)[(\gamma_1-\gamma_2)-(\gamma_3-\gamma_4)]}$。

用 R1 (2.1)–(2.3) 的核比较（$K\le C\,e^{-2|\cdot|}*(1+\cdot^2)^{-1}$ 及其反向），可以把 $w$ 换成 Fejér 权 $(1-|\Delta|)_+$，两者在 $\int_b^{b+1}$ 的上界意义下相差常数倍，并多出两个窗口平移。于是只需考虑 $|\Delta_{12}|,|\Delta_{34}|\le1$ 的四元组 **[证明·概要]**。

### 1.2 平凡界 ≍ log T 的两种读法

**[证明]**

- **点态读法。** $\mathfrak F(\alpha)\le\mathfrak F(0)=\log T\,(1+o(1))$（R1 中的 K2、K3），而 $\int_b^{b+1}\mathfrak F\ll1$（R1 引理 1.2）。所以 $\int_b^{b+1}\mathfrak F^2\le\sup\mathfrak F\cdot\int\mathfrak F\ll\log T$。
- **四点读法。** $|\Delta_{12}|\le1$ 的对约有 $T\log^2T$ 个。对每一对，满足 $\Delta_{34}\in[\Delta_{12}-c/\log T,\Delta_{12}+c/\log T]$ 的 $(\gamma_3,\gamma_4)$ 至多 $\ll T\log T$ 个（R1 引理 1.1，对任意 $|a|\le1$ 一致）。乘上归一化 $(T\log T)^{-2}$，得到 $\ll\log T$。

**饱和情形。** 平凡界在“质量 ≍1、高 ≍log T、宽 1/log T 的 δ 尖峰”处取到。$(\log T)^{-\eta}$ 的节省意味着：每个单位窗内，高度 $\ge(\log T)^{1-\eta/2}$ 的尖峰总质量必须 $\ll(\log T)^{-\eta/2}$。由 §2，这又等价于根本没有这样高的尖峰。

**期望大小 [启发式]。** 在 GUE 或 Montgomery 猜想（一致形式）下，$\alpha\ge1$ 时 $\mathfrak F=1+o(1)$，所以 $\int_b^{b+1}\mathfrak F^2\to1$。β=0 的窗口（$b\approx0$）中 $\int\mathfrak F^2\asymp\log T$，这是 $\alpha=0$ 处平均密度 δ 带来的，与 M₂ 无关（M₂ 只需要 $b\ge1$）。

### 1.3 素数端：短区间方差的“尺度间二阶矩”

**[证明·概要]**（Montgomery 1973 的显式公式，与 GS 的 (68) 式即 R1 的 K4。系数常数从略。）RH 下
$$2\sum_\gamma\frac{x^{i\gamma}}{1+(t-\gamma)^2}=-x^{-1/2}\sum_n\Lambda(n)a(n/x)\,(x/n)^{it}+x^{-1+it}\big(\log(|t|+2)+O(1)\big)+O\big(x^{-1/2}(|t|+2)^{-1}\big),$$
其中 $a(u)=u^{1/2}$（$u\le1$），$a(u)=u^{-3/2}$（$u>1$）。记 $D_x(t)=x^{-1/2}\sum_n\Lambda(n)a(n/x)n^{-it}$ 减去主项。则
$$F(x,T)=\tfrac{2}{\pi}\int_0^T Q_x(t)\,dt+O(\log^3T)\asymp\int_0^T|D_x(t)|^2dt+(\text{低阶项}).$$
它是 $-\zeta'/\zeta(\tfrac12+it)$ 在 $n\asymp x$ 处的光滑二进块的均方。按 Montgomery–Vaughan 展开、Gallagher 型对比（GM87 的方法），
$$\mathfrak F(\alpha,T)\ \approx\ \frac{V(x,h)}{h\log T},\qquad x=T^\alpha,\quad h=x/T=T^{\alpha-1},$$
其中 $V(x,h)$ 是 $\psi(y+h)-\psi(y)-h$ 在 $y\asymp x$（乘性宽度 $O(1)$ 的光滑窗）上的局部方差。Saffari–Vaughan 给出 $V\ll h\log^2(x/h)$，正对应平凡界 $\mathfrak F\ll\log T$。

于是，在固定 $T$ 下，$\alpha\in[b,b+1]$ 对应 $x\in[T^b,T^{b+1}]$，其中约有 $\log T/\log2$ 个二进块。记 $v_k=V(x_k,x_k/T)/(h_k\log T)\in[0,C\log T]$，则
$$\int_b^{b+1}\mathfrak F\approx\frac{\log2}{\log T}\sum_kv_k\ll1,\qquad \int_b^{b+1}\mathfrak F^2\approx\frac{\log2}{\log T}\sum_kv_k^2 .\tag{1.2}$$
所以：

- **M₂ ⟺ 在同一高度比 $x/h=T$ 下，沿 $\log T$ 个不同位置的“归一化短区间方差”的二阶矩为 $\ll(\log T)^{2-\eta}$。**
- 展开平方后，这是 $\Lambda$ 在短窗中的四点相关（“短窗加性能量”）：
  $$\sum_k\Big[\sum_{n,m\sim x_k,\ |n-m|\le h_k}(\Lambda(n)-1)(\Lambda(m)-1)\Big]^2 .$$
- 由 Cauchy–Schwarz，它被短区间素数计数的四阶矩 $M_4(x,h)=x^{-1}\int_x^{2x}|\psi(y+h)-\psi(y)-h|^4dy$ 控制。Montgomery–Soundararajan（在一致 Hardy–Littlewood 下）给出 $M_4\sim3h^2\log^2(x/h)$，对应 $v_k^2\approx3$，与 §1.2 的“期望 ≍1”一致。

**算术含义 [证明·概要，见 §2、§5]。** 在 $\alpha\in[1,\log T]$ 上的 $(\log T)^{-\eta}$ 节省，等价于（指数意义下）在 $h=x^{1-1/\alpha}$ 的整个范围内，把 Selberg / Saffari–Vaughan 的 $V\ll h\log^2(x/h)$ **一致地**改进一个 log 幂。

---

## 2. M_p 与一致点态界的等价（任务 3 的核心）

**引理 2.1（Harnack）[证明，即 R1 命题 5.3 的第一步]** 设 RH，T 充分大。对一切 α，
$$\mathfrak F(\alpha,T)\le C\log T\int_{|\alpha'-\alpha|\le1/\log T}\mathfrak F(\alpha',T)\,d\alpha'.$$

**命题 2.2 [证明]** 设 RH。

(a) 对 $p>1$ 和 $1\le\alpha\le\log T$，
$$\mathfrak F(\alpha,T)\le C(\log T)^{1/p}\Big(\sup_{b\in[\alpha-1,\alpha]}\int_b^{b+1}\mathfrak F^p\Big)^{1/p}.$$
特别地，M₂(η) ⇒ $\sup_{[1,\log T]}\mathfrak F\ll(\log T)^{1-\eta/2}$。

(b) 若 $\sup_{[1,\log T]}\mathfrak F\le(\log T)^{1-\theta}$，则 $\int_b^{b+1}\mathfrak F^p\le C(\log T)^{(p-1)(1-\theta)}$。取 $p=2$ 即 M₂(θ)。

(c)（Orlicz）设 $\Psi$ 凸、递增、$\Psi(0)=0$。若 $\int_b^{b+1}\Psi(\mathfrak F)\le B$，则 $\sup\mathfrak F\le C\,\Psi^{-1}(CB\log T)$。对 $\Psi(u)=u\log^\kappa(e+u)$，得到 $\sup\mathfrak F\ll\log T/(\log\log T)^\kappa$。

*证明.*
- (a)：引理 2.1 加 Hölder，$\int_{|\alpha'-\alpha|\le1/\log T}\mathfrak F\le(2/\log T)^{1-1/p}(\int\mathfrak F^p)^{1/p}$。
- (b)：$\int\mathfrak F^p\le(\sup\mathfrak F)^{p-1}\int\mathfrak F$，再用 R1 引理 1.2。
- (c)：对引理 2.1 的平均用 Jensen：$\Psi\big(\mathfrak F(\alpha)/C\big)\le\frac{\log T}2\int_{|\alpha'-\alpha|\le1/\log T}\Psi(\mathfrak F)\le\frac{\log T}2B$。∎

**推论 2.3（各种矩假设的效果）[证明]** 把命题 2.2 与 R1 命题 5.3 的证明结合。那里只用到 $\sup_{1\le\alpha\le\lambda^{1/3}}\mathfrak F(\alpha,y^{1/\alpha})\le g(\lambda/\alpha)$，代入 R1 (2.4) 与定理 B。得到：

| 假设（对一切大 T，$1\le b\le\log T$） | 由此得到的一致点态界 | $\mathcal E(N)$（⊇ $\lvert S(N)\rvert$） |
|---|---|---|
| RH 已知：$\int\mathfrak F\ll1$ | $\mathfrak F\ll\log T$ | $N\log^3N$（LZ） |
| $\int\mathfrak F\log^\kappa(e+\mathfrak F)\ll1$ | $\log T/(\log\log T)^\kappa$ | $N\log^3N/(\log\log N)^\kappa$ |
| (M_p)：$\int\mathfrak F^p\ll1$ | $(\log T)^{1/p}$ | $N\log^{2+1/p}N$ |
| M₂(η) | $(\log T)^{1-\eta/2}$ | $N\log^{3-\eta/2}N$ |
| $\int\mathfrak F^p\ll(\log T)^{p-1-\delta}$ | $(\log T)^{1-\delta/p}$ | $N\log^{3-\delta/p}N$ |

**回答任务 3。** 要通过任何 Orlicz 矩得到 $N\log^{3-\varepsilon}N$，必须有 $\Psi^{-1}(\log T)\le(\log T)^{1-\varepsilon}$，也就是 $\Psi(u)\ge u^{1/(1-\varepsilon)}$ 的**幂次**增长。$L\log L$ 型只能带来 $(\log\log)^\kappa$ 的节省。两条结论值得记下：

- 这张表与 R2 矩阶梯（R2 §5.2）给出的结论完全相同。但这里**不需要**矩转移定理：一致点态界经 R1 命题 5.3 直接给出同样的指数。所以在“对 𝔉 作水平矩假设”这一层，矩转移不带来任何额外收益。
- 表中每一行（包括 $L\log L$ 行），在 RH 下都是开放的。原因见 §5：它们都蕴含 von Koch 界的改进。

---

## 3. 逐一评估工具 (a)–(e)（任务 2）

### 3.1 (a) 大值估计：对关联测度上的 Halász 对偶

**命题 3.1 [证明]** 设 RH，$T\ge T_0$，$c>0$。设 $\alpha_1,\dots,\alpha_R\in[b,b+1]$ 两两距离 $\ge c/\log T$，且 $\mathfrak F(\alpha_r,T)\ge V$。则
$$R\,\big(V^2-(1+o(1))\log T\big)\le C_c\log^2T .$$
特别地，当 $V^2\ge2\log T$ 时，$R\le 2C_c\log^2T/V^2$。

*证明.*
1. 令 $\nu=\frac{2\pi}{T\log T}\sum_{\gamma,\gamma'\le T}w(\Delta)\delta_\Delta$。这是正测度，且 $\mathfrak F(\alpha)=\int T^{i\alpha u}d\nu(u)$，$\nu(\mathbb R)=\mathfrak F(0)$。
2. 记 $\Phi(u)=\sum_rT^{i\alpha_ru}$。由 Cauchy–Schwarz，
$$R^2V^2\le\Big(\int\Phi\,d\nu\Big)^2\le\nu(\mathbb R)\int|\Phi|^2d\nu=\mathfrak F(0)\sum_{r,s}\mathfrak F(\alpha_r-\alpha_s).$$
3. 差 $|\alpha_r-\alpha_s|\le1$ 落在 Montgomery 定理的范围内（R1 K2，一致）：$\mathfrak F(\beta)=(T^{-2|\beta|}\log T+|\beta|)(1+o(1))$。
4. 分离条件给出 $\sum_{s\ne r}T^{-2|\alpha_r-\alpha_s|}\log T\le2\log T/(e^{2c}-1)$。所以
$$\sum_{r,s}\mathfrak F(\alpha_r-\alpha_s)\le(1+o(1))\big[C_cR\log T+R^2\big],$$
而 $\mathfrak F(0)=(1+o(1))\log T$。整理即得。∎

**比较。** 由引理 2.1 和单位窗 $L^1$，平凡地有 $R\le C\log T/V$。当 $V\le\log T$ 时，$\log^2T/V^2\ge\log T/V$，所以命题 3.1 **从不更好**，只在 $V\asymp\log T$ 处与 $L^1$ 同阶，即 $R=O(1)$。

**失败机制 [证明]。** Cauchy–Schwarz 的代价是 $\nu(\mathbb R)=\mathfrak F(0)\asymp\log T$（全部对质量），而可用的信息只到 $|\beta|\le1$。§4 的 AH 模型让 $R=1$、$V=\log T$ 同时满足全部输入，所以这条路线不可能再改进。

**Landau–Gonek 版本。** 若改为对 $Z(v)=\sum_{\gamma\le T}e^{i\gamma v}$ 本身做 Halász（核为 $K(u)=Z(u)$，$|u|\le\log T$），Landau–Gonek 的误差 $O(e^{|u|/2}\log^2T)$ 在 $|u|\approx\log T$ 处达到 $\sqrt T$。只能控制 $|Z|\ge\theta N$、$\theta\gg(\log T)^{-1/2}$ 的“极端相干点”，其总质量本来就 $O(1)$，同样没有增益 **[证明·概要]**。

### 3.2 (b) 零点上的离散均值（Gonek / Landau–Gonek）

**[证明·概要 + 二手]** Gonek 型公式 $\sum_{\gamma\le T}|\sum_{n\le N}a_nn^{-i\gamma}|^2=N(T)\sum|a_n|^2-\frac T\pi\Re\sum(\dots)\Lambda+O(N\log^2N\cdots)$ 的误差项随长度 N 增长，只在 $N\le T^{1-\varepsilon}$ 时次于主项。

而 §1.3 中 $\mathfrak F(\alpha)$ 对应的多项式长度是 $x=T^\alpha\ge T$，误差恰好在 $\alpha=1$ 处开始占优。所以这条路线重新证明了 Montgomery 定理（$\alpha<1$），在 $\alpha>1$ 处停止。这正是所谓的“α=1 屏障”。

### 3.3 (c) Bombieri–Davenport / GGY / 平均 Hardy–Littlewood

**[证明·概要]** 由 (1.2)，$v_k$ 等于 $(h\log T)^{-1}\big[h\log x+\frac1x\sum_{0<|k|<h}(h-|k|)(\psi_2(x,k)-x)\big]$，其中 $\psi_2(x,k)=\sum_{n\sim x}\Lambda(n)\Lambda(n+k)$。要在 $v_k$ 上节省 $(\log T)^{-\eta}$，需要
$$\sum_{|k|<h}(h-|k|)\big(\psi_2(x,k)-\mathfrak S(k)x\big)=O\big(xh\log^{1-\eta}T\big),$$
相当于对 $k\le h=x^{1-1/\alpha}$ 的平均中，每个 $k$ 的相对误差约为 $\log T/h$：这是带幂次节省、近平方根抵消的平均 Hardy–Littlewood。

已知结果都远远不够 [二手/凭记忆]：
- Mikawa、Perelli–Pintz 的“几乎所有 k”结果要求平均长度 $H\ge x^{c}$，且误差只有 $\log^{-A}$；
- 线性平均形式在 RH 下恰好就是 Saffari–Vaughan，论证是循环的。

GM87 等价说明：平均 HL 的渐近 ⟺ 对关联猜想。

### 3.4 (d) Selberg 型方法

**[二手/凭记忆]** Selberg 的 $S(t)$ 矩、Fujii 的短区间零点计数中心极限定理，用的是长度 $T^{\varepsilon}$ 量级的短 Dirichlet 多项式逼近，能看到的 Fourier 支撑 $\ll1$。它们描述的是 $\alpha\to0$ 的介观区域（$\log\log$ 方差正来自 $\mathfrak F(\alpha)\approx\alpha$）。

我们的四点统计的频率向量是 $\alpha(1,-1,-1,1)$，$\sum|u_j|=4\alpha\ge4$，远超 Rudnick–Sarnak 已知的 $\sum|u_j|<2$。**不可用。**

### 3.5 (e) 算术：短区间四阶矩

**[证明]** RH 的点态界 $|\psi(y+h)-\psi(y)-h|\ll\sqrt x\log^2x$ 代入后得到 $M_4\le(\sqrt x\log^2x)^2V$，即 $v_k^2\ll T\log^4x\cdot(\dots)$，比平凡界还差。

**[二手]** 四阶矩的渐近只在一致 Hardy–Littlewood 假设下才有（Montgomery–Soundararajan）。

### 3.6 小结

所有工具都止步于以下三者之一：
- α=1 屏障（(a)(b)(d)）；
- 平凡的 Saffari–Vaughan（(c) 的线性平均）；
- 需要 Hardy–Littlewood（(c)(e)）。

§4、§5 说明这不是技术问题，而是两个结构性障碍。

---

## 4. 障碍 I：AH 格点（函数层面严格，零点层面依赖公开问题）

### 4.1 函数层面的反例

**命题 4.1 [证明]** 定义 2-周期函数
$$G_T(\alpha)=\sum_{m\in\mathbb Z}\Big[\,T^{-2|\alpha-2m|}\log T\Big]+\mathrm{tri}(\alpha),\qquad \mathrm{tri}(\alpha)=|\alpha-2m|\ \ (|\alpha-2m|\le1)。$$
它满足：

1. 在 $[-1,1]$ 上 $G_T=T^{-2|\alpha|}\log T+|\alpha|+O(T^{-2}\log T)$，即 Montgomery 定理的形状；
2. $G_T$ 正定，即它是 $\pi\mathbb Z$ 上正测度的 Fourier 变换，对应“归一化差 ∈ ½ℤ”；
3. $0\le G_T\le\log T+1$；单位窗质量 $\le2$；长窗平均 $\frac1\ell\int_b^{b+\ell}G_T\to1$，落在 CCCM 的 $[0.9278,1.3302]$ 内；在 $[1,3/2]$ 上满足 GGOS 下界 $G\ge3/2-\alpha$；
4. 在 $1/\log T$ 尺度上对数 Lipschitz（Harnack 形状）；
5. 但是 $\int_{3/2}^{5/2}G_T^2\ge\int T^{-4|\alpha-2|}\log^2T\,d\alpha=\frac12\log T$。

*正定性的验证.* 2-周期展开 $G_T=\sum_kc_ke^{i\pi k\alpha}$。三角波的系数为：$k=0$ 时 $\frac12$；k 为奇数时 $-\frac{2}{\pi^2k^2}$；k 为非零偶数时 0。周期化 δ 项的系数为 $\frac12(1+\pi^2k^2/(4\log^2T))^{-1}$。于是对奇数 k，
$$c_k=\frac{2\log^2T}{4\log^2T+\pi^2k^2}-\frac{2}{\pi^2k^2}.$$
它 $>0$ 当且仅当 $\pi^2k^2(\log^2T-1)>4\log^2T$，即 $k^2>4\log^2T/(\pi^2(\log^2T-1))\approx0.41$，这对一切 $k\ge1$（T 大）成立。例如 $k=1$ 时 $c_1\to\frac12-\frac2{\pi^2}=0.297$。偶数 k 的系数显然为正。

所以全部 $c_k>0$。其余各条直接计算。∎

**推论 4.2 [证明]** 任何只用以下输入的论证都证不出 M₂ 的任何节省（甚至证不出 $\int_{3/2}^{5/2}\mathfrak F^2=o(\log T)$）：
- 𝔉 的正定性、非负性；
- Montgomery 定理（$|\alpha|\le1$）；
- 单位窗 / 长窗 $L^1$ 界；
- 点态上界；
- Harnack 性质；
- 已知的下界。

命题 3.1 的对偶法就是这样一个论证。

### 4.2 零点层面

**命题 4.3 [证明·概要]** 设 $0<\varepsilon\le1/12$，$0<\eta_0\le0.1$。假设（格点 AH）：对充分大的 T，层 $(T/2,T]$ 中满足 $|\Delta|\le\eta_0$ 的零点对，除 $o(T\eta_0\log^2T)$ 个外，都有 $\mathrm{dist}\big(\Delta\log(\gamma/2\pi)/\pi,\mathbb Z\big)\le\varepsilon$。则对层函数 $\mathfrak F^{\rm lay}$ 有
$$\int_{3/2}^{5/2}\mathfrak F^{\rm lay}(\alpha,T)^2d\alpha\ge c\,\eta_0\log T,$$
因而对 $T'\in\{T,T/2\}$ 之一，$\int_{3/2}^{5/2}\mathfrak F(\alpha,T')^2\ge c'\eta_0\log T$。所以 M₂ 不成立。

*证明.*
1. 取 Fejér 型 $\varphi\ge0$，$\varphi(2)=1$，宽 $1/(\eta_0\log T)$，且 $\hat\varphi$ 支撑于 $|\Delta|\le\eta_0$。由 R1 K1 型恒等式，$\int\mathfrak F^{\rm lay}\varphi$ 等于层内 $|\Delta|\le\eta_0$ 的对和，权为 $\frac{w(\Delta)}{\eta_0\log T}\mathrm{tri}(\Delta/\eta_0)\,T^{-2i\Delta}$ 乘以 $\frac{2\pi}{T\log T}$。
2. 相位 $2\Delta\log T=2\Delta\log(\gamma/2\pi)+2\Delta\log(2\pi T/\gamma)$。前者在 $2\pi(\mathbb Z+[-\varepsilon,\varepsilon])$ 中；后者满足 $|\cdot|\le2\eta_0\log4\pi\le0.51$。所以 $\cos(\text{相位})\ge\cos(\pi/6+0.51)>0.3$。
3. 层中 $|\Delta|\le\eta_0/2$ 的对数无条件地 $\ge cT\eta_0\log^2T$：把层切成长 $\eta_0/2$ 的格子，对格子计数用 Cauchy–Schwarz。
4. 由 1–3 得 $\int\mathfrak F^{\rm lay}\varphi\ge c$。远处部分由单位窗 $L^1$ 控制，为 $O((\eta_0\log T)^{-2})$。再在 $[3/2,5/2]$ 上用 Cauchy–Schwarz，并注意 $\int\varphi^2\asymp(\eta_0\log T)^{-1}$。
5. 最后由 $F^{\rm lay}_T\le2F(\cdot,T)+2F(\cdot,T/2)$（R1 §2.4，层端点平移造成的 α 偏移为 $O(1/\log T)$）转到累积的 𝔉。∎

**地位 [二手/凭记忆]。** 由 Lagarias–Rodgers（2020）、Baluyot（2016）以及 Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh（2025），AH 在 RH 下目前不能排除。已知的“小间隙”结果都停在归一化间隙约 0.515 处，没有低于 1/2。因此 **RH ⇒ M₂ 会推出 RH ⇒ ¬(格点 AH)，这是公开问题。**

**关于 α∈[1,2) [启发式]。** 对 $\alpha_0\in(1,2)$，精确格点（周期 $\alpha_0$）会与 Montgomery 定理在 $[\alpha_0-1,1]$ 上产生 O(1) 的矛盾，所以窗口 [1,2) 中满质量尖峰或许能排除到常数倍。但这不影响 log 幂次，而 M₂ 本来就需要 $b\approx2$ 的窗口（权 $\alpha^{-2}$ 下仍贡献 $\frac14\cdot c\log T$）。

---

## 5. 障碍 II：von Koch 屏障（本笔记最主要的结论）

**事实（GS 2023 定理 2、3，本次已对照 arXiv:2110.14250 原文）。** 记
$$\mathcal E(N)=\int_0^1|\Psi(r,\alpha)-I(r,\alpha)|^2|I_N(1/r,-\alpha)|\,d\alpha ,$$
则有：
- $|E(N)|\le\mathcal E(N)$（GS (18)）；
- **$\psi(N)-N\ll\sqrt{\mathcal E(N)\log N}$**（GS (21)）；
- GS 定理 4 用同一个证明，同时得到 $E\ll N\log^3N$ 与 von Koch 的 $\psi(N)=N+O(\sqrt N\log^2N)$。

R1 定理 B 的右端实际上界住的是 $\mathcal E(N)$：其证明从 GS (18) 出发，对 $\mathcal E$ 作估计。

**定理 5.1 [证明，依赖 R1 定理 B、命题 5.3 与 GS (18)(21)]** 设 RH。

(i) 若 M₂(η) 成立，则 $\psi(x)-x\ll\sqrt x(\log x)^{2-\eta/4}$。

(ii) 若对某个 $p>1$，(M_p) 成立，则 $\psi(x)-x\ll\sqrt x(\log x)^{3/2+1/(2p)}$。

(iii) 若 $\int_b^{b+1}\mathfrak F\log(e+\mathfrak F)\ll1$，则 $\psi(x)-x\ll\sqrt x\log^2x/(\log\log x)^{1/2}$。

(iv) 若 R2 的 $(H_2')$ 成立，即 $\sum_{j\le J}(E_j/j^2)^2\ll J^{2-\eta}$，则 $\psi(x)-x\ll\sqrt x(\log x)^{2-\eta/4}$。（这一条是 [证明·概要]：需要把 R1 定理 A(ii) 的等价推广到幂次节省的形式，记账同 R1 §2.5。）

*证明.*
- (i)–(iii)：命题 2.2 加推论 2.3 得到 $\mathcal E(N)\ll N\log^{3-\theta}N$（或 $N\log^3N/(\log\log N)$），其中 θ 分别为 $\eta/2$、$1-1/p$。再代入 GS (21)。
- (iv)：$(H_2')$ ⇒ $\max_{j\le J}E_j/j^2\ll J^{1-\eta/2}$。由 R1 定理 A(ii) 的同一记账（`Central` ⟺ $\Phi_{\rm mid}$），得 $\Phi_{\rm mid}(y)\ll(\log y)^{3-\eta/2}$。再用定理 B 和 GS (21)。∎

**解读。** LZ 的 $N\log^3N$ 与 von Koch 的 $\sqrt x\log^2x$ 是同一深度的结果：同一个证明，经由 GS (21) 互相推出。所以：
- 任何通过 $\mathcal E$（绝对值优函数）把 LZ 改进一个 log 幂的方法，都会顺带改进 von Koch；
- 这包括 M₂、所有 (M_p)、R2 矩阶梯的 $(H_p)$/$(H_2')$、R1 的 $(SW_\theta)$ 与 `Central` 型条件。

据我所知，仅凭 RH 甚至 $\psi(x)-x=o(\sqrt x\log^2x)$ 都未被证明。Gallagher–Mueller（1978）、Heath-Brown 需要额外的对关联假设 [二手/凭记忆]。

**对项目总目标的含义 [证明，对 ℰ 型证明而言]。** 若沿 $\mathcal E$ 证得 $N\log^2N$，就会仅凭 RH 推出 $\psi(x)-x\ll\sqrt x\log^{3/2}x$。项目的 Lean 链（`peak_bound`、`Central` 等）是否也控制 $\mathcal E$，而不只是带符号的 $|S|$，我**没有核验** **[待证/待核]**。若是，那么整个 Lean 路线的终点同样受此屏障约束。

---

## 6. 矩转移真正需要的量：同层无害，跨层是全部难点

记 $d_{j,t}=\mathcal D_{2^j,2^t}/2^t\ge0$，于是 $E_j=\sum_{t\le j}d_{j,t}$。在 RH 下已知（R2 §0 表；R1 引理 1.3、定理 E1 的证明）：

- (D1) $d_{j,t}\le C(t+1)^2$；
- (D2) $\sum_{j\in[a,a+H]}d_{j,t}\le C(t+1)(H+t+1)$。

**命题 6.1（同层与近邻层）[证明]** 设 RH，K≥0。则
$$\sum_{j\le J}(j+1)^{-4}\sum_{\substack{t,t'\le j\\|t-t'|\le K}}d_{j,t}d_{j,t'}\le C(2K+1)(J+1).$$

*证明.*
1. 由 $d_{j,t}d_{j,t'}\le\frac12(d_{j,t}^2+d_{j,t'}^2)$，只需证明对每个 t，$\sum_{j\ge t}(j+1)^{-4}d_{j,t}^2\le C$。
2. 由 (D1)，$d_{j,t}^2\le C(t+1)^2d_{j,t}$。
3. 把 j 按 $[2^m(t+1),2^{m+1}(t+1))$ 分块，用 (D2)：$\sum_{j\ge t}(j+1)^{-4}d_{j,t}\le\sum_m(2^m(t+1))^{-4}\cdot C(t+1)\cdot3\cdot2^m(t+1)\le C'(t+1)^{-2}$。
4. 每个 t 至多有 2K+1 个伙伴 t′。∎

**推论 6.2 [证明]**
$$\sum_{j\le J}\Big(\frac{E_j}{(j+1)^2}\Big)^2=O(KJ)+\sum_{j\le J}(j+1)^{-4}\!\!\sum_{|t-t'|>K}d_{j,t}d_{j,t'} .$$
平凡界只给出右端 $\ll J^2$：先用 $\sum_td_{j,t}\le C(j+1)^3$，再用 R2 的 cubic 推出 $\sum_jE_j/j^2\ll J$。所以 $(H_2')$ **完全**等价于跨层对齐项的节省，也就是 R1 §6.3 的引理 N 的 $L^2$ 版本。

注意：R2 命题 5.2 用 Jensen 把 $(\sum_tw_ta_t)^2$ 放大成 $\sum_tw_ta_t^2$，把“沿双曲线的对齐”换成了“水平方向的尖峰”。这一步损失的恰好是同层部分。而同层部分本来就无害（命题 6.1）。

**命题 6.3（AH 模型下 M₂ 失败、$(H_\infty)$ 成立）[证明·概要，模型层面]** 设每一层的 $\mathfrak F_t$ 都取命题 4.1 的形状，尖峰位于 $\alpha\in2\mathbb Z$。对中心 j：
- 双曲线 $\alpha_t=j/t$ 与 $2m$ 处、宽 $1/t$ 的尖峰相交，需要 $|j-2mt|\le C$。对每个 m，这样的 t 只有 $O(1)$ 个，且 $t\approx j/(2m)$。
- 于是 $E_j/j^2\ll1+j^{-2}\sum_m(j/2m)^2\ll1$，对一切 j 一致成立，即 $(H_\infty)$；
- 而 M₂ 失败（命题 4.1）。

**结论：M₂ 严格强于矩转移所需**，至少在函数模型层面如此。但所需的 $(H_2')$ 本身仍受 §5 的 von Koch 屏障约束（定理 5.1(iv)）。

**$(H_p)$ 与点态 [证明]。** $\max_{j\le J}E_j/j^2\le(\sum_j(E_j/j^2)^p)^{1/p}$。所以 $(H_p)$ 推出点态的 $E_j/j^2\ll j^{1/p}$，而后者经 `peak_bound` 已经给出与 $(H_p)$ 相同的 $P_k\ll k^{1/p}$。**矩假设并不比相应的点态假设弱**；矩转移只额外提供稀疏性 $\#\{P_k>u\}\ll J/u^p$。

---

## 7. 数值（任务 4）

脚本与输出位于 `D:\MathSolving\BlueTriangleNew_followup\lemmaM2\`。

**零点。** `zeros_rs.py` 用向量化的 Riemann–Siegel（含 C₀、C₁ 项）配合二分法求零点，前 200 个用项目已有数据。共得到 $T\le10^5$ 的全部 **138069** 个零点，与已知值 $N(10^5)=138069$ 一致。$N(t)-(\theta(t)/\pi+1)$ 没有漂移（每 500 个零点的均值 $|\cdot|\le0.002$）。与 mpmath 的抽样对比误差 $\le1.4\times10^{-6}$。文件为 `zeros_T100000.npy`。

**𝔉 的计算。** `compute_F.py` 计算 $\mathfrak F(\alpha,T)$：对 $|\Delta|\le40$ 的对精确求和，在 Δ 上以 $10^{-4}$ 分箱。把截断从 D=10 改为 D=40，变化 $\le0.006$。主要结果（`compute_F_out.txt`）：

| T | log T | $d_T$ | $\int_b^{b+1}\mathfrak F^2$（b=1…7 的范围） | $\int_1^8\mathfrak F^2/\alpha^2$ | $\sup_{[1,8]}\mathfrak F$ | sup/log T | $\alpha=2$ 附近的最大值 |
|---|---|---|---|---|---|---|---|
| 10³ | 6.91 | 0.590 | 0.336–0.368 | 0.308 | 0.662 | 0.096 | 0.628 |
| 10⁴ | 9.21 | 0.692 | 0.475–0.483 | 0.422 | 0.733 | 0.080 | 0.705 |
| 10⁵ | 11.51 | 0.754 | 0.566–0.571 | 0.498 | 0.775 | 0.067 | 0.762 |

**起伏（`layers_F_out.txt`）。** $\mathfrak F-d_T$ 在 [1,8] 上的标准差 × $\sqrt T$ 依次为 0.83、1.06、1.09、1.14、1.23（T=10³…10⁵）。即 $\mathfrak F=d_T+O(T^{-1/2})$，其中 $d_T=\log(T/2\pi e)/\log T\to1$ 是对角项。这与随机相位模型 [启发式] 的预测一致：局部方差的经验平均有约 T 个独立块。

**跨层。** 层函数 $f_t(v)$（$\gamma\in(2^t,2^{t+1}]$，t=6..15）沿同一个 $v=\log x\in[16\log2,70\log2]$：
- 层间相关系数均值 0.006，相邻层相关在 −0.21 与 0.12 之间；
- 加权层平均 $A(v)=\sum_t t f_t/\sum t$ 的标准差为 0.0118，独立性预测为 0.0119；
- 真实零点中看不到跨层对齐。

**AH 模型对照（`ah_model_out.txt`）。** ½ℤ 上的离散正弦过程（投影 DPP，n=1000，HKPV 采样）与 CUE 对比，使用 Fejér 权，$\lambda$ 对应 $\log T$ 的角色：

| λ | 5 | 10 | 20 | 40 |
|---|---|---|---|---|
| AH：$\int_{1.5}^{2.5}G^2$ | 3.69 | 6.92 | 13.51 | 26.80 |
| CUE：$\int_{1.5}^{2.5}G^2$ | 1.04 | 1.04 | 1.04 | 1.05 |

AH 的比值 ≈ 0.67λ，与理论值 $\lambda\int\mathrm{sinc}^4=2\lambda/3$ 吻合；$G(2)=G(0)$。两模型在 [0.2,0.9] 上都符合 Montgomery 形状，偏差是有限样本噪声，两者相当。

**数值结论 [启发式/数值事实]。** 真实世界中 $\int_b^{b+1}\mathfrak F^2\approx d_T^2\to1$，与 log T 无关，比 M₂ 所需好得多。M₂ 的困难完全在于**可证性**：RH 允许的 AH 型世界里 M₂ 不成立，而且 M₂ 会改进 von Koch。

---

## 8. 结论

### 8.1 本笔记严格证明的内容

1. 四点表示 (1.1)，平凡界 ≍ log T 及其饱和机制；素数端的表示 (1.2) [证明·概要]。
2. M_p、Orlicz 矩与一致点态界的指数等价（命题 2.2），以及完整的“矩 → 结论”对照表（推论 2.3）。由此更正 R2 §5.3：(M_p) 不是真正的平均型条件。
3. 对关联测度上的 Halász 对偶（命题 3.1）及其不可改进性的模型证据。
4. 函数层面的 AH 反例 $G_T$（命题 4.1）；格点 AH ⇒ M₂ 失败（命题 4.3，概要）。
5. **von Koch 屏障（定理 5.1）**：M₂、(M_p)、L log L 矩、$(H_2')$ 中任何一个在 RH 下成立，都会改进 von Koch 1901 年的界。
6. 矩转移中同层与近邻层的贡献无条件为 $O(KJ)$（命题 6.1），缺口完全是跨层对齐；$(H_p)$ 不弱于点态假设。

### 8.2 精确缺口

仅凭 RH，**没有**找到 M₂ 的任何节省，并且证明了这样的节省至少和以下两件事一样难：
- 把 von Koch 界改进一个 log 幂（$\sqrt x\log^{2-\eta/4}x$）；
- 在 RH 下排除格点 AH。

更一般地，凡是经由绝对值优函数 $\mathcal E(N)$ 的证明（R1 定理 B、R2 矩阶梯、`Central` 型条件），都无法在不改进 von Koch 的前提下越过 LZ 的 $N\log^3N$。

### 8.3 下一步

1. **[待核，优先]** 核对项目 Lean 链（`peak_bound` → `fee` → `allCost` → $E_j$）界住的是带符号的 $|S(N)|$ 还是某个 ≥ $\mathcal E(N)$ 的量；具体是检查 `short_estimate` 和 `Local` 是否先取了绝对值。若链条控制 $\mathcal E$，则按定理 5.1，项目的 $N\log^2N$ 目标沿此链等价于（或强于）仅凭 RH 证明 $\psi(x)-x\ll\sqrt x\log^{3/2}x$，应据此重新评估目标。
2. **[待证] 下一个引理：带符号的壳抵消。** 要越过屏障，必须利用 $S$ 的符号。按 R2 §1.2–1.4，$E(N)/N=2\Re\sum_{\gamma_1,\gamma_2>0}c(\gamma_1,\gamma_2)e^{i(\gamma_1+\gamma_2)u}$（和频）。最小的非平凡目标是：
   > **Lemma S（有符号壳）.** RH 下，对二进壳 $V\le\gamma_1+\gamma_2<2V$，其有符号和在 u 上的某个**非绝对值**统计量（例如对 u 作长 $\gg1$ 的平均后的一阶矩、或与固定符号权的相关）为 $o(l^2)$，$l=\log V$。

   这类陈述不经过 $\mathcal E$，因此不受 GS (21) 约束。数据（R2 §1.3，以及项目中 $\max|S|/N\approx\sqrt{\log N}$）表明带符号的量远小于 $\mathcal E$。
3. **(可选)** 若仍想走零点能量路线，就应放弃一切仅凭 RH 的方案，改为条件定理：
   - RH + 跨层不相关（命题 6.1 之外的非对角部分有 $J^{-\eta}$ 节省）⇒ $N\log^{3-\eta/2}N$；
   - 或 RH + Gallagher–Mueller 型对关联上界 ⇒ 同样结论。

   这些都是对 GS 定理 5 的形式化弱化，可作为“条件结果”发表，但不是无条件进展。

---

### 附：文件

- `lemmaM2\zeros_rs.py`：Riemann–Siegel 零点计算，输出 `zeros_T100000.npy`（138069 个零点）。
- `lemmaM2\compute_F.py`：计算 𝔉(α,T)，输出 `frakF_T*.npy` 与 `compute_F_out.txt`。
- `lemmaM2\layers_F.py`：起伏标度与跨层相关，输出 `layers_F_out.txt`。
- `lemmaM2\ah_model.py`：½ℤ 离散正弦过程（AH）与 CUE 的对照，输出 `ah_model_out.txt`。
