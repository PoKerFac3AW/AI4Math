# 引理 N（反对齐）研究笔记：素数侧多尺度结构、跨层二阶矩、von Koch 屏障与带符号版本

日期：2026-12-13。仅依据 RH 与已发表结果，不涉及 Lean。标记约定沿用 route1：

- **[证明]**：完整论证，可引用 route1 的 K1–K10、引理 1.1–1.3、定理 A/B；
- **[证明·概要]**：关键不等式写全，只省略常规记账；
- **[启发式]**：未证明的论证或判断；
- **[待证]**：明确的开放命题；
- **[二手]**：文献内容只经由他人转述或项目文件得知，本人未读原文。

记号与 route1 相同：$\lambda=\log y$，$T=2^t$，$J_T=(T,2T]$ 中的零点纵坐标，$Z_T(v)=\sum_{\gamma\in J_T}e^{i\gamma v}$，$F^{\rm lay}_T(x)=\int e^{-2|\xi|}|Z_T(\log x+\xi)|^2d\xi$，以及
$$f_t(v):=\frac{F^{\rm lay}_{2^t}(e^v)}{2^t\,t},\qquad g_y(v):=\sum_{t\in\mathcal T(y)}t\,f_t(v),\qquad \mathcal T(y)=\{t:\ \lambda^{2/3}<t,\ 2^t\le 2y/\lambda^2\}.$$
在 RH 下有 $0\le f_t\le Ct$，且 $\int_a^{a+U}f_t\ll U+t$（route1 引理 1.3 的 $e^{-2|\cdot|}$ 版本）。目标（`Central`/$\Phi_{\rm mid}$）等价于对一切 $y$ 有 $g_y(\log y)\ll\lambda^2$，平凡界为 $\lambda^3$。见 §3.3 的推导。

脚本与输出在 `D:\MathSolving\BlueTriangleNew_followup\lemmaN\`。

---

## 0. 结论速览

1. **[证明] von Koch 屏障同样作用于引理 N（应协调者要求核验，§5）。** 引理 N 的每一种形式，包括 $\Phi_{\rm mid}\ll\lambda^{3-\theta}$、素数侧的 $\sum_hV(y,h)/h\ll y\lambda^{3-\theta}$，以及 §3 的跨层假设 $X_\beta$，都经由 route1 定理 B 界住的是绝对值优函数 $\mathcal E(N)$，而不只是 $|E(N)|$。再由 GS (21) 的 $\psi(N)-N\ll\sqrt{\mathcal E(N)\log N}$，得到：

   > 仅凭 RH 证明引理 N 的任何 $\log^\theta$ 节省，都会推出 $\psi(x)-x\ll\sqrt x(\log x)^{2-\theta/2}$，即改进 von Koch 界。

   我另给出一个素数侧的透明推导：$|\psi-x|\lesssim\sum_k\sqrt{M_k}\le(\#\text{壳})^{1/2}(\sum_kM_k)^{1/2}$。von Koch 的 $\sqrt x\log^2x$ 恰好就是“各壳平凡界 + 壳间 Cauchy–Schwarz”。所以**引理 N 至少与“仅凭 RH 改进 von Koch”一样难**，后者据我所知是公开问题。

2. **[证明] 素数侧精确多尺度结构（§2）。** 由带光滑权的 Gallagher–Plancherel 恒等式，固定 $y$ 时整族 $\{V(y,h)\}_h$ 由一个正测度 $\nu_y=|\hat m_y|^2d\xi$ 决定。记 $M_k$ 为 $\nu_y$ 在二进频壳 $|\xi|\asymp2^{-k}$ 上按 $d\xi/|\xi|$ 计的质量，则：
   - 尺度 $h=2^j$ 处平滑后的方差满足 $A(2^j)\asymp\sum_kM_k2^{-|j-k|}$，常数绝对；
   - $\sum_hV/h\lesssim\sum_kM_k$；
   - RH 的逐尺度界（Saffari–Vaughan）⟺ $M_k\ll y\,t_k^2$。

   倍长恒等式 $V(2h)=2V(h)+2C(h)$、尺度间的 Cauchy–Schwarz（即 $\sqrt V$ 次可加），在谱上都等价于 $\nu_y\ge0$，此外没有任何约束。$M_k=c\,y\,t_k^2$（对所有 $k$ 同时对齐）满足全部约束。**固定 $y$ 的 $L^2$ 多尺度约束不能推出引理 N。**

3. **[证明] 正性、Brun–Titchmarsh、Selberg 筛只在 $h\lesssim\lambda^2$ 有效（§2.5）**，即只覆盖 route1 已由筛法吸收的顶层。

4. **[证明·概要] 素数侧反模型（§2.6，并有数值）。** 构造随机序列 $a_n\in\{0,\log n\}$：Cramér–Granville 模型，在单个 $y_0$ 附近乘以多尺度余弦调制。它满足非负、筛法上界、$\psi_a(x)-x\ll\sqrt x\log x$、中段各尺度的 SV 界，以及对 $\log y$ 平均的界；同时在 $y_0$ 处让所有中段尺度同时尖峰。数值中，该模型在调制窗口的对齐得分为 1.72，其余窗口最大为 1.32；真实素数最大为 0.96。**route1 §4.3(d) 的反模型与 (1) 中列出的素数侧约束相容。**

5. **[证明] 零点侧（§3）。**
   - (a) 不同层的振幅精确正交（交叉项是 $\hat W$ 在 $\ge T'/2$ 处的值），但能量不正交：两层的低频部分都落在 $|\Delta|\lesssim1$。
   - (b) “一阶矩窗界 + Harnack + 点态上界”这组性质与完全对齐相容（显式例 $f_t=1+te^{-2|v-v_0|}$）。所以“用 Harnack 去掉平均”在一阶矩层面一无所得。
   - (c) **定理 C（RH）**：同层及近邻层的二阶矩无条件 $\ll\lambda^5$；只需跨层假设
     $$(X_\beta):\ \int_{\text{长 }\lambda\text{ 的窗}}f_tf_{t'}\ll\lambda\big[(tt')^{\beta/2}+\lambda^2/(tt')\big]\quad(|t-t'|>D),$$
     即得 $E(N)\ll N\log^{(5+\beta)/2}N$。层级关系：GS 定理 8 ⇒ $X_0$；M₂(η) ⇒ $X_{1-\eta}$；$X_1$ 无条件成立。这与 M₂ 笔记 §6 的结论（同层无害，跨层是全部难点）独立吻合。
   - (d) 但 $X_\beta$（$\beta<1$）本身也越过 von Koch 屏障；在项目的移动格点模型中它不成立。

6. **[证明·概要 / 启发式] 带符号版本（§6，协调者要求的转向）。**
   - 带符号的壳贡献 $G_V$ 以和频 $\gamma_1+\gamma_2\in[V,2V)$ 为频率，在 $u=\log N$ 的窗口上**精确正交**。这一点免费，给出 $L^2$ 层面的 $\log^2$（即项目的 OddLogRMS）。
   - 但带符号量**没有持续性**（没有 Harnack）：它在 $u$ 中以频率 $\sim V$ 振荡。
   - 能量量有持续性、无正交性，并受 von Koch 屏障约束；带符号量有正交性、无持续性。这就是精确的二分。
   - **[启发式]** 所有“能量对齐”的格点反模型对带符号目标**无害**：格点周期性给出 $|G_T(\log x_0)|=|G_T(0)|$，后者很小。
   - 由此提出两条不经过 $\mathcal E$ 的下一引理：**引理 K**（单点的跨壳 Khintchine 型相位非对齐）和**引理 R**（逐壳的反射去相关，对应项目的 Mirror 系列）。按我的检查，两者都不经由 $\mathcal E$，因而**不受**已知的 von Koch 屏障约束 [启发式]。

7. **数值（§4）。** 计算到 $y\le2^{27}\approx1.3\times10^8$：
   - 真实素数的 $V(y,h)$ 与 Montgomery–Soundararajan 主项之比在 0.85–0.97 之间，所有尺度都没有尖峰；
   - 跨尺度相关随 $|j-j'|$ 衰减。在 512 个细块上，$|j-j'|\ge7$ 时相关约为 0；在 56 个对数窗中，两个尺度同时位于前 10% 的条件概率在 $|j-j'|\ge8$ 时为 0；
   - 未发现对齐，并且真实素数比 Granville 随机模型更“去相关”。

---

## 1. 出发点

route1 的定理 A/B 把目标归约为
$$\boxed{\ \Phi_{\rm mid}(y)\ll\lambda^2\ \ \forall y\ }\iff g_y(\log y)\ll\lambda^2 .$$
等价号右边的推导见 §3.3 的步骤 0。引理 N 说的是：对同一个 $y$，满足 $f_t(\log y)\gg1$ 的层不能占正比例，并且这些层的加权和不能超过 $\lambda^2$。

本笔记先在素数侧刻画固定 $y$ 的全部 $L^2$ 约束（§2），再在零点侧研究跨层二阶矩（§3），然后检验反模型（§4）。接着核验 von Koch 屏障（§5），最后转向带符号量（§6）。

---

## 2. 任务 1：素数侧的精确多尺度结构

### 2.1 加权 Gallagher 恒等式 [证明]

取光滑 $w$，支撑在 $[1/4,2]$，在 $[1/2,1]$ 上 $w\ge1$。令
$$dm_y(u)=w(u/y)\,(d\psi(u)-du),\qquad D_h(x)=m_y((x,x+h]),\qquad \tilde V(y,h)=\int_{\mathbb R}D_h(x)^2dx .$$
由于 $D_h=m_y*\mathbf 1_{[-h,0)}$，Plancherel 给出**恒等式**
$$\tilde V(y,h)=\int_{\mathbb R}|\hat m_y(\xi)|^2\Big(\frac{\sin\pi h\xi}{\pi\xi}\Big)^2d\xi .\tag{2.1}$$

与无权的 $V(y,h)=\int_{y/2}^{y}\Delta_h^2$ 比较，其中 $\Delta_h(x)=\psi(x+h)-\psi(x)-h$。记 $E(u)=\psi(u)-u$，分部求和：
$$D_h(x)=w(\tfrac{x+h}y)\Delta_h(x)-\int_x^{x+h}\tfrac1yw'(\tfrac uy)\big(E(u)-E(x)\big)du .$$
于是 $|\Delta_h(x)|\le|D_h(x)|+O\big(\tfrac1y\int_0^h|\Delta_s(x)|ds\big)$。由 Minkowski 不等式与 RH 下的 $V(y,s)\ll sy\log^2(y/s)$（K6），得
$$V(y,h)\le2\tilde V(y,h)+O(h^3\lambda^2/y).$$
当 $h\le y/\lambda^2$ 时，误差项 $\le hy/\lambda^2$，可以忽略。∎

### 2.2 壳分解 [证明]

令 $\nu_y=|\hat m_y|^2d\xi$，壳 $\mathcal S_k=\{2^{-k-1}<|\xi|\le2^{-k}\}$（$k\in\mathbb Z$），并记
$$N_k=\nu_y(\mathcal S_k),\qquad M_k:=2^kN_k\asymp\int_{\mathcal S_k}|\hat m_y|^2\frac{d\xi}{|\xi|} .$$

> **命题 2.2。** 令 $A(h):=\int_h^{2h}\tilde V(y,u)u^{-2}du$。存在绝对常数，使得
> (i) $\tilde V(y,h)/h\le C\,A(h)$ 对一切 $h>0$ 成立；
> (ii) $A(2^j)\asymp\sum_kM_k\,2^{-|j-k|}$；
> (iii) $\int_0^\infty\tilde V(y,u)u^{-2}du=\sum_jA(2^j)\asymp\sum_kM_k$。

*证明。* 代入 (2.1)。令 $s=h|\xi|$，则
$$A(h)=h\int\nu_y(\xi)\,\kappa(h|\xi|)\,d\xi,\qquad \kappa(s)=\frac{G(s)}{\pi^2s^2},\qquad G(s)=\int_1^2\frac{\sin^2(\pi s\sigma)}{\sigma^2}d\sigma .$$

$\kappa$ 的大小：
- 当 $s\le1/2$ 时，$\sin(\pi s\sigma)\asymp s\sigma$，所以 $G\asymp s^2$；
- 当 $s\ge1/2$ 时，$\pi s\sigma$ 扫过长度 $\ge\pi/2$ 的区间，$\sin^2$ 的平均值有正下界，所以 $G\asymp1$。

因此 $\kappa(s)\asymp\min(1,s^{-2})$。

(i)：$\tilde V(h)/h=h\int\nu\,\kappa_0(h|\xi|)$，其中 $\kappa_0(s)=\sin^2(\pi s)/(\pi s)^2\le\min(1,(\pi s)^{-2})\ll\kappa(s)$。

(ii)：在 $\mathcal S_k$ 上 $h|\xi|\asymp2^{j-k}$，所以壳 $k$ 的贡献 $\asymp2^jN_k\min(1,4^{k-j})=M_k2^{-|j-k|}$。

(iii) 由 (ii) 对 $j$ 求和得到。∎

**解读。** 尺度 $h=2^j$ 的（平滑）方差，是各频壳质量 $M_k$ 与几何核 $2^{-|j-k|}$ 的离散卷积。目标量 $\sum_hV(y,h)/h$ 至多为 $C\sum_kM_k$。

**[启发式]** 由显式公式加驻相，频率 $|\xi|\asymp2^{-k}$ 对应零点高度 $T\asymp2\pi y2^{-k}$，并有 $M_k\approx y\,t\,f_t(\log y)$（$2^t\asymp y2^{-k}$）。其中“零点 ⇒ 素数”的上界方向就是 route1 引理 3.2。

### 2.3 两尺度恒等式及其全部推论 [证明]

由 $\Delta_{kh}(x)=\sum_{i<k}\Delta_h(x+ih)$，在边界项意义下精确成立：
$$V(kh)=kV(h)+2\sum_{i=1}^{k-1}(k-i)\,C_i(h),\qquad C_i(h)=\int\Delta_h(x)\Delta_h(x+ih)dx .$$
特别地 $V(2h)=2V(h)+2C_1(h)$。由此得：
- 归一化 $r_j=V(2^j)/2^j$ 满足 $r_{j+1}-r_j=C_1(2^j)/2^j$；
- 目标量 $\sum_jr_j=\sum_j\big(r_{j_0}+\sum_{i<j}c_i\big)$ 是相邻块协方差 $c_i$ 的加权和，权为 $t_i$。

恒等式每用一次，就引入一个新的未知量 $C_i$。它的唯一约束来自 Cauchy–Schwarz：$|C_i|\le V$，等价于 $\sqrt V$ 次可加，从而 $V(2h)\le4V(h)$。

谱表示让这一点变得精确：$\tilde V(h)=\int(1-\cos2\pi h\xi)\,d\mu(\xi)$，其中 $\mu=\nu_y/(2\pi^2\xi^2)\ge0$。即 $h\mapsto\tilde V(y,h)$ 是一个变差函数（Schoenberg 型）。所有关于 $\{\tilde V(y,h)\}_h$、对一切实测度 $m$ 都成立的线性或二次关系，都只是 $\mu\ge0$ 的推论。在壳坐标下，可容许的剖面恰为
$$\{A(2^j)\}_j=\{P*M:\ M_k\ge0\},\qquad P(k)\asymp2^{-|k|}.$$
例如，若 $P(k)=2^{-|k|}$ 精确成立，$M\ge0$ 等价于三尺度不等式 $A(2^{j+1})+A(2^{j-1})\le\frac52A(2^j)$。任何缓变剖面都满足它，包括对齐剖面 $A(2^j)\asymp y\,t_j^2$。

### 2.4 RH 的逐尺度信息与对齐剖面 [证明]

> **命题 2.4。** 在 RH 下，对 $2^j\le y$，以下两条相差绝对常数：
> - (SV)：$\tilde V(y,2^j)\ll2^jy\log^2(y/2^j)$ 对所有 $j$ 成立；
> - $M_k\ll y\,t_k^2$（$t_k=\log(y2^{-k})$）对所有 $k$ 成立。
>
> 在这组约束 $\{M_k\ge0,\ M_k\ll yt_k^2\}$ 下，$\sum_kM_k$ 的最大值为 $\asymp y\lambda^3$，且在对齐剖面 $M_k=cyt_k^2$ 处取到。

*证明。* 由命题 2.2(ii)：$M_k\le CA(2^k)$。又 $A(2^k)\ll\max_{u\in[2^k,2^{k+1}]}\tilde V(u)/u$，从而 $\ll yt_k^2$。反方向：$\sum_kyt_k^22^{-|j-k|}\ll yt_j^2$。∎

**结论 [证明]。** 固定 $y$ 时的 $L^2$ 信息（两尺度恒等式、Cauchy–Schwarz、正定性、逐尺度 RH 界）**不能**推出比 $y\lambda^3$（LZ）更好的结论。它们与对齐剖面相容，所以不能推出引理 N。

### 2.5 正性与筛法 [证明]

- 由 $\Lambda\ge0$，有 $\Delta_h\ge-h$。
- 由 Brun–Titchmarsh 再加上素数幂修正，有 $\Delta_h\le h(2\lambda/\log h-1)+O(\lambda)$。

所以 $|\Delta_h|\ll h\lambda/\log h$，$V(y,h)\ll yh^2\lambda^2/\log^2h$。它比对齐尖峰的大小 $yht^2$ 更小，当且仅当 $h\lesssim(t\log h/\lambda)^2\le\lambda^2$。Selberg 筛的对相关上界（K9）给出 $V\ll hy\lambda+h^2y$，它比 $yht^2$ 小当且仅当 $h\lesssim t^2$。

两者都只在 $h\lesssim\lambda^2$ 时起作用，也就是 route1 中已由筛法吸收的顶层 $T\ge y/\lambda^2$。在中段，对齐尖峰意味着 $\Delta_h\sim t\sqrt h$，而 $t\sqrt h\ll h$，正性与筛法都看不见。

### 2.6 素数侧反模型 [证明·概要；数值见 §4]

固定大的 $y_0$，令 $\lambda=\log y_0$，$h_k=2^k\in[\lambda^4,y_0e^{-\lambda^{2/3}}]$，$t_k=\log(y_0/h_k)$。令
$$M(n)=w(n/y_0)\sum_k\varepsilon_k\cos(\pi n/h_k+\phi_k),\qquad \varepsilon_k=c_0t_k/\sqrt{h_k}.$$
由于 $\sum_k\varepsilon_k\le c_0\lambda\sum_{h\ge\lambda^4}h^{-1/2}<1/2$，有 $1+M>1/2$。取 $P=\prod_{p\le z}p$（$z$ 固定），独立地令
$$a_n=\xi_n\log n,\qquad \Pr(\xi_n=1)=\min\Big(1,\ \frac{P}{\varphi(P)\log n}(1+M(n))\mathbf 1_{(n,P)=1}\Big).$$
以概率 $\to1$，对一切 $y\le y_0^2$ 同时有：

1. $a_n\ge0$，支撑在与 $P$ 互素的 $n$ 上；当 $h\ge\lambda^3$ 时 $\sum_{x<n\le x+h}a_n\le3\frac{P}{\varphi(P)}h$（Chernoff）。
2. $|\psi_a(x)-x|\ll\sqrt{x}\log x$。调制部分的贡献 $\ll\sum_k\varepsilon_kh_k\ll c_0\lambda\sqrt{y_0}$；随机部分用 Bernstein 不等式与极大不等式。
3. 当 $h\le ye^{-\lambda_y^{2/3}}$ 时 $V_a(y,h)\ll hy\log^2(y/h)$。理由：
   - $\mathbb EV_a=V_{\mathbb EM}+\sum\mathrm{Var}$；
   - 方差部分 $\asymp hy\log y\le hyt^2$，因为 $t\ge\lambda^{2/3}\ge\sqrt\lambda$；
   - 调制部分：一个周期上 $|\int_x^{x+h}\cos|\le\min(h,2h_k/\pi)$，所以 $\ll c_0^2hyt^2$；
   - 二次型的集中性由 Hanson–Wright 给出。
4. 对 $\log y$ 平均的界（route1 定理 E1/推论 E2 的素数侧版本）成立，因为调制只在 $\log y\in\log y_0+[-2,1]$ 内存在。
5. $V_a(y_0,h_k)\ge c\,c_0^2h_ky_0t_k^2$ 对所有 $k$ 同时成立，于是 $\sum_hV_a(y_0,h)/h\gg y_0\lambda^3$。

**注。** SV 只要求在 $h\le ye^{-\lambda^{2/3}}$ 内成立；更高的 $h$ 对应 `Central` 范围之外的低层。Cramér 型模型在 $h\asymp y$ 处会违反 SV，因为它给出 $\log y$ 而不是 $\log(y/h)$。

**[启发式] 变体。** 用真实素数 $a_n=\Lambda(n)(1+M(n))$，并随机化相位与频率，同样应当可行。但上界 3 需要一个“扭曲 SV”引理：$\hat E_w$ 在频率 $\beta_k$ 附近、分辨率 $1/h$ 下没有集中。我只能借 Hardy–Littlewood 极大函数为**某些** $\beta_k$ 给出它，并多损失一个 $t_k^2/t(h)^2$ 因子，所以不写成定理。

**结论。** 正性、筛法上界、带 RH 误差的 PNT、逐尺度 SV、对 $y$ 平均的界，全部与“在单个 $y_0$ 处所有中段尺度同时尖峰”相容。任何证明都必须用到 $\psi-x$ **恰好**是离散零点集上的和这一恒等式（显式公式），而不只是素数侧的不等式。

---

## 3. 任务 2：零点侧的两层四阶矩

### 3.1 振幅正交、能量不正交 [证明]

取窗 $W_H$，$\hat W_H(\zeta)\ll_A H(1+H|\zeta|)^{-A}$。当 $T'\ge4T$ 时，
$$\int W_HZ_T\overline{Z_{T'}}=\sum_{\gamma\in J_T,\gamma'\in J_{T'}}\hat W_H(\gamma'-\gamma)\ll_AN_TN_{T'}H(HT')^{-A}.$$
所以不同层的振幅在 $y$ 上几乎正交。

能量的交叉矩则是
$$\int W_Hf_tf_{t'}=\frac1{TtT't'}\sum_{\gamma_1,\gamma_2\in J_T}\sum_{\gamma_3,\gamma_4\in J_{T'}}w(\Delta_1)w(\Delta_2)\hat W_H(\Delta_1+\Delta_2)\qquad(\Delta_1=\gamma_1-\gamma_2,\ \Delta_2=\gamma_3-\gamma_4).$$
两层的差频测度 $\rho_T,\rho_{T'}$ 都集中在 $|\Delta|\lesssim1$，交叉矩是 $\langle\rho_T,\rho_{T'}*\hat W_H\rangle$ 在分辨率 $1/H$ 上的值。route1 引理 1.1 只控制分辨率 $1/\log T$ 上的 $\rho$。逐个固定 $\Delta_1$，用引理 1.1 数 $\Delta_2$（或者反过来），只能得到平凡界
$$\int_a^{a+H}f_tf_{t'}\ll\min(t,t')\,(H+\max(t,t')).$$
这个界也可以直接从 $f_t\le Ct$ 与一阶矩界得到。

### 3.2 一阶矩 + Harnack 不排除对齐 [证明]

RH 下已知的“函数层面”性质有四条：
- (a) $f_t\ge0$；
- (b) Harnack：$f_t(v+\delta)\ge e^{-2|\delta|}f_t(v)$；
- (c) $f_t\le Ct$；
- (d) $\int_a^{a+U}f_t\le C(U+t)$。

$f_t(v)=1+t\,e^{-2|v-v_0|}$ 同时满足这四条（(b) 对每一项分别成立），但 $g(v_0)\asymp\lambda^3$。因此**任何只用 (a)–(d) 的论证**都只能得到 LZ。“用 Harnack 去掉对 $y$ 的平均”最多把长 $H$ 窗的平均变成点态值，代价是乘以 $H$。而 (d) 中的 “$+t$” 说明单位窗内可以容纳一个满高尖峰。

### 3.3 定理 C：二阶矩、Chebyshev 与 Harnack [证明]

**步骤 0 [证明]。** 由 K4 单调性与 route1 (2.3)，
$$\Phi_{\rm mid}(y)\le12\sum_{k\le\log_2(2y/\lambda^2)}F^{\rm lay}_{2^k}(y)/2^k+O(1)\ll g_y(\log y)+\lambda^2 .$$
其中 $k\le\lambda^{2/3}$ 的低层用平凡界 $\sum k^2\ll\lambda^2$ 处理。

**步骤 1：持续性。** 把 $\mathcal T=\mathcal T(y)$ 固定下来。由 (2.2)，$F^{\rm lay}_T(xe^\delta)\ge e^{-2|\delta|}F^{\rm lay}_T(x)$，所以 $g_y(v+\delta)\ge e^{-2|\delta|}g_y(v)$。于是
$$g_y(v_0)^2\le\frac{e^4}{2}\int_{v_0-1}^{v_0+1}g_y^2\le\frac{e^4}{2}\int_{I}g_y^2,\qquad I=[v_0-\lambda/2,v_0+\lambda/2].$$

**步骤 2：同层与近邻层无条件可控。** 对 $|t-t'|\le D$，用 Cauchy–Schwarz、(c)、(d)：
$$tt'\int_If_tf_{t'}\le tt'\max_s\int_If_s^2\ll t^2\cdot t\,(\lambda+t).$$
求和得 $\ll D\lambda^5$。

**定理 C（RH）。** 设存在 $\beta\in[0,1]$、$D$、$C$，使得对一切大 $y$、$t,t'\in\mathcal T(y)$、$|t-t'|>D$，
$$(X_\beta)\qquad \int_{I}f_tf_{t'}\,dv\le C\lambda\Big[(tt')^{\beta/2}+\frac{\lambda^2}{tt'}\Big].$$
则 $g_y(\log y)\ll\lambda^{(5+\beta)/2}$，从而 $\Phi_{\rm mid}(y)\ll\lambda^{(5+\beta)/2}$，并且（route1 定理 B）$E(N)\ll N\log^{(5+\beta)/2}N$。

*证明。* $\int_Ig^2\ll D\lambda^5+\lambda\sum_{t,t'}tt'[(tt')^{\beta/2}+\lambda^2/(tt')]\ll\lambda^{5+\beta}+\lambda^5$。再用步骤 1 与步骤 0。∎

**层级关系。**

- **[证明]** $X_1$ 无条件成立：$\int_If_tf_{t'}\le\min(t,t')\cdot C(\lambda+\max)\ll\lambda\sqrt{tt'}$。
- **[证明]** GS 定理 8 加 Montgomery 定理 ⇒ 在 $I$ 上 $f_t\ll1+\lambda/t$ ⇒ $X_0$。
- **[证明]** M₂(η) ⇒ $\int_If_t^2\ll\lambda t^{1-\eta}$ ⇒（Cauchy–Schwarz）$X_{1-\eta}$。
- $X_\beta$ 是对 $\log y$ 窗口的平均陈述，所以在形式上弱于 GS 定理 8；它和 M₂ 都通向 $\log^{5/2}$。

**[证明·概要] $p$ 阶推广。** 若对 $k\le p$ 个互不相同的层，$\int_I\prod_if_{s_i}^{m_i}\le C^p\lambda\prod_is_i^{m_i-1}$（“互异层去相关，重复层用点态上界”），则 $\int_Ig^p\ll_p\lambda^{2p+1}$，从而 $g\ll\lambda^{2+1/p}$。

这与 M₂ 笔记的命题 6.1/推论 6.2 独立吻合：在 $L^2$ 方法中，**同层是无害的，跨层对齐是全部难点**。那里是对 $j$ 求和的版本，这里是固定 $y$、对 $\log y$ 开窗的版本。

### 3.4 $X_\beta$ 不能仅由零点统计推出 [证明·概要，依赖项目文件]

项目的 `MovingLatticeFormFactor.md`（纸面推导，未经 Lean 核验）构造了一个简单点集，具有以下性质：
- $N(v)$ 正确；
- 固定测试函数下的正弦核对关联正确；
- Montgomery 的 $F$ 在 $x\le V^A$ 上有斜坡与平台，相对误差 $O(1/\log V)$；
- 在 $s=j_n\log2$ 处，层 $t\in[n,2n]$ 的相位**全部**一致（共同网格 $2\pi/(j_n\log2)$）。

于是对这些层，在 $|v-j_n\log2|\le1/2$ 上 $f_t\asymp t$，从而 $\int_If_tf_{t'}\gg tt'\asymp\lambda^2/\log^2\lambda$。这对一切 $\beta<1$ 违反 $X_\beta$。

所以，凡是只用这些零点统计量的论证都推不出 $X_\beta$（$\beta<1$）。项目的强化版（短块各自随机平移）还满足大频率处的全局 $o(V)$ 抵消。

**阈值注记。** 按项目文件转述的 Ford–Soundararajan–Zaharescu (1.6) [二手]，对真实零点有
$$\Big|\sum_{T<\gamma\le2T}x^{i\gamma}\Big|\ll T\log x/\sqrt x+\sqrt x\log^2(Tx).$$
所以**整层**相干只可能在 $\alpha=\log x/\log T\gtrsim2$ 时出现。
- 格点模型的 $\alpha\approx\log n\ge2$，正好落在允许区内。
- 在素数侧，整层相干在 $h=x/T$ 尺度上产生 $\sqrt x\log T$ 的脉冲。当 $T\gtrsim\sqrt x$ 时，它超过 $h$，违反 $\Delta_h\ge-h$（或 Brun–Titchmarsh）。
- 这两个 “$\alpha=2$” 阈值是同一个现象。
- 短块相干只受 $\sqrt x$ 级的局部 Gonek 误差约束，不受上面的限制。

---

## 4. 任务 3：反模型检验与数值

### 4.1 理论检验

| 约束（来自 §2–§3） | route1 §4.3(d) 反模型（函数层面） | 素数侧调制模型 §2.6 | 移动格点（点集，项目文件） |
|---|---|---|---|
| 倍长恒等式、尺度间 CS、$\nu\ge0$ | 满足（壳质量 $M_k\asymp yt_k^2$） | 满足（是真实序列） | — |
| 逐尺度 SV / 单位窗 $\int\mathbf F\ll1$ | 满足 | 满足（中段） | 满足 |
| 正性、筛法 | 不涉及 | 满足 | 不涉及 |
| 对 $\log y$ 平均（E1/E2） | 满足（尖峰孤立） | 满足 | 满足 |
| Landau 固定 $x$ 主项 | — | 不适用（无零点） | **不满足**（项目已注明） |

结论：§4.3(d) 反模型**与 (1) 中的全部素数侧多尺度约束相容**，所以 (1) 中没有新输入。能区分各个反模型的只有显式公式本身：素数侧模型没有离散零点，格点模型不满足 Landau 主项。

### 4.2 数值（`lemmaN_multiscale.py`，约 70 秒；输出见 `lemmaN_multiscale_out.txt`）

$R(y,h)=V/\mathrm{MS}$。MS 是 Montgomery–Soundararajan 的猜想主项 $h[X(\log(X/h)+B)]_{X_1}^{X_2}$，$B=1-\gamma_0-\log2\pi$ [二手，仅用作归一化]。

**(A) 二进表**（真实素数，$y=2^k$，$k\le27$，$h=2^j$）：
- 中小 $h$ 上 $R\in[0.85,0.97]$；
- 大 $h$（$h\ge y/2^8$）的波动由低处零点主导，在 0.35–0.99 之间；
- 没有任何 $y$ 在多个尺度上同时偏大。

Granville 模型（$z=13$）在大 $h$ 上 $R$ 系统性增长到 2–20，因为它给出 $\log y$ 而非 $\log(y/h)$。这说明真实素数在大尺度上的方差**小于**随机模型，这正是 Hardy–Littlewood 奇异级数的抵消。

**(B) 56 个对数窗**（$[2^{20+i/8},2^{20+(i+1)/8})$，$h=2^1..2^{14}$）：

| 量 | 真实素数 | Granville |
|---|---|---|
| $\log R$ 相关，$\lvert j-j'\rvert=1,2,4,8,12$ | .90, .74, .50, .28, .31 | .89, .69, .25, −.25, −.53 |
| 两尺度同时前 10% 的条件概率，$d=1,4,8,\ge9$ | .68, .23, .03, 0 | .64, .28, .14, ≤.10 |
| 对齐得分 $S=\sum t_jR/\sum t_j$ 的 max/mean | 1.06 | 1.19 |

- 真实素数在远距离尺度上有约 0.3 的弱正相关。56 个窗的噪声约 ±0.13；这部分来自大 $h$ 由同一批低零点决定。但没有任何联合极端事件。
- 调制模型的第 40 窗：$R$ 在 $j=9..14$ 上为 2.5–3.4（同一随机抽样的 Granville 为 1.2–1.9），对齐得分 1.72，其余窗最大 1.32。相邻窗不受影响。
- SV 型检查 $\max R/\log(Y/h)$：真实 0.32，模型 0.99。

**(C) 512 个细块**（长 $2^{17}$，位于 $[2^{26},2^{27})$）：
- 真实素数相关随 $d$ 衰减：.85, .62, .41, .25, .13, .05，$d\ge7$ 时约为 0 或略负；
- 前 2% 联合超越率：$d=1..4$ 为 .50, .26, .09, .05，$d\ge5$ 约为 0；
- Granville 衰减稍慢（$d=6$ 时为 .15）。

**[启发式] 解读。** 在可计算范围内，大方差事件只在相邻约 3 个倍频程内相关。这与几何核 $2^{-|j-k|}$ 的泄漏一致（命题 2.2），没有超出泄漏的对齐。

但要注意：$\lambda\le19$，中段层数只有个位数，这些数据**不能**检验渐近的引理 N。它们只说明真实素数在现有尺度上表现为“跨层去相关”。

---

## 5. von Koch 屏障（协调者要求的核验）

**命题 5.1 [证明，依赖 route1 定理 B 与 GS (18)(21)；GS 式号据 M₂ 笔记的原文核对]。** 设 RH，$0<\theta\le1$。下列任一条件都推出
$$\mathcal E(N)\ll N\log^{3-\theta}N\quad\text{从而}\quad \psi(x)-x\ll\sqrt x(\log x)^{2-\theta/2}:$$
- (a) 引理 N 的弱形式：$\Phi_{\rm mid}(y)\ll\lambda^{3-\theta}$，或等价地 $g_y(\log y)\ll\lambda^{3-\theta}$；
- (b) 素数侧形式：$\sum_{h\ \rm dyadic,\ \lambda^2\le h\le y/8}V(y,h)/h\ll y\lambda^{3-\theta}$（对一切 $y$）；
- (c) 定理 C 的假设 $X_\beta$，此时 $\theta=(1-\beta)/2$。

*证明。* route1 定理 B 的证明从 GS 定理 2 (18)–(19) 出发：GS (18) 给出 $|E|\le\mathcal E$，(19) 再对 $\mathcal E$ 作估计。所以定理 B 的右端界住的是 $\mathcal E(N)$。
- (a) 代入定理 B 的右端，得 $\mathcal E\ll N\log^{3-\theta}N$。
- (b) 定理 B 的证明中，$\sum_{h\in\mathcal H_N}J(x,h)/h$ 正是经由 (b) 型的量被控制的，在那里替换即可。
- (c) 由定理 C 化为 (a)。

最后用 GS (21)：$\psi(N)-N\ll\sqrt{\mathcal E(N)\log N}$。∎

**素数侧的透明推导 [证明·概要]。** 用 §2.2 的记号。$\psi$ 在 $y$ 附近的偏差满足
$$\psi(x)-x\approx\int\hat m_y(\xi)\,\frac{e(x\xi)}{2\pi i\xi}\,d\xi .$$
按频壳拆开，再在每个壳上用 Cauchy–Schwarz，壳 $k$ 的贡献 $\le(\int_{\mathcal S_k}d\xi/|\xi|)^{1/2}(\int_{\mathcal S_k}|\hat m_y|^2d\xi/|\xi|)^{1/2}\asymp\sqrt{M_k}$。于是
$$|\psi(x)-x|\lesssim\sum_k\sqrt{M_k}\le(\#\{k\})^{1/2}\Big(\sum_kM_k\Big)^{1/2}.$$
低频 $|\xi|<1/y$ 由 $w$ 的光滑性截断。
- 代入平凡界 $M_k\ll yt_k^2$，得 $\sqrt y\cdot\lambda^{1/2}\cdot\lambda^{3/2}=\sqrt y\lambda^2$，**正是 von Koch**；
- 代入 $\sum M_k\ll y\lambda^{3-\theta}$，得 $\sqrt y\lambda^{2-\theta/2}$。

所以 von Koch 的 $\log^2$ 等于“逐壳平凡界 + 壳间 Cauchy–Schwarz”，而 LZ 的 $\log^3$ 等于“逐壳平凡界 + 壳求和”。**两者是同一件事。**

**解读。** 引理 N 的任何 $\log^\theta$ 版本，包括素数侧的多尺度形式，都会仅凭 RH 改进 von Koch（1901）。这被普遍认为是公开问题：Gallagher–Mueller 要额外假设对关联 [二手，凭记忆]。

这是**强证据**，说明引理 N 不能用现有方法仅从 RH 推出。但它不是不可证明性的证明。它还解释了 §2–§3 的全部负面结果：只要论证经过非负能量 $\mathcal E$，就等价于在改进 von Koch。

---

## 6. 带符号版本：精确正交与持续性的二分

### 6.1 带符号壳的精确正交 [证明·概要]

route2 §1.2 给出：$E(N)/N=2\Re\sum_{\gamma_1,\gamma_2>0}c(\gamma_1,\gamma_2)N^{i(\gamma_1+\gamma_2)}$ 加上可忽略项，$|c|\asymp\tau^{-3/2}$，$\tau=\gamma_1+\gamma_2$。按和频壳分组：
$$G_V(u)=\sum_{V\le\tau<2V}c\,e^{i\tau u},\qquad u=\log N .$$
$G_V$ 的 $u$-频谱在 $[V,2V)$ 中。取 $\hat W\subset[-1,1]$，$V\ge2$ 的二进壳，则
$$\int W\Big|\sum_VG_V\Big|^2=\sum_V\int W|G_V|^2+(\text{仅相邻壳的交叉项}).$$
不相邻壳的交叉项**精确为零**，这一点无需任何假设。代入项目的逐壳界 $|G_V|\ll l_V^2$（$l=\log V$；route2 表中的 MixedPeakPersistence 结论，纸面推导，我未核），得均方 $\ll\sum_Vl_V^4\asymp L^5$。对 $\log N$ 窗口平均，即均方 $\ll L^4$，即 rms $\ll L^2$。这就是项目的 OddLogRMS。

能量侧缺少的“跨层正交”，在带符号侧是免费的：能量侧的相关量是差频 $\Delta\approx0$，所有层的低频部分都堆在同一处；带符号侧的相关量是和频，各壳在频率上天然分离。

### 6.2 无持续性 [证明 + 数值事实]

$G_V$ 以频率 $\ge V$ 振荡，所以带符号的 $S(N)/N$ 在 $u$ 中没有 Harnack 型的持续性。route2 §2.2 的数据显示，块最大值的半峰游程只有 2 个整数。从 $L^2$ 到点态，只能用持续性（TruePersistence：半径 $L^2e^{cB}$）。route2 §4.2 已核算，这只能回到 LZ。

**二分（本笔记的核心结构结论）。**

| | 能量量（$\mathcal E$、$f_t$、$V(y,h)$） | 带符号量（$E$、$G_V$） |
|---|---|---|
| 持续性 | 有（Harnack，$\log y$ 中尺度 1） | 无（振荡频率 $\sim V$） |
| 跨层正交 | 无（差频都在 0 附近，见 §3.1） | 有，精确（和频壳分离） |
| 一阶矩 / 均方 | 平均为 $\lambda^2$（E1） | 均方为 $L^2$（OddLogRMS） |
| 改进点态界的代价 | 跨层去相关 $X_\beta$，受 **von Koch 屏障**约束 | 单点相位信息，**不经过** $\mathcal E$ |

### 6.3 能量对齐的反模型对带符号目标无害 [启发式]

若层 $J_T\subset\frac{2\pi}{\log x_0}\mathbb Z+s_T$（移动格点），则对一切 $v$：
- $Z_T(v+\log x_0)=e^{is_T\log x_0}Z_T(v)$；
- 层内和频部分 $G_T(v):=\sum_{\gamma_1,\gamma_2\in J_T}c\,e^{i(\gamma_1+\gamma_2)v}$ 满足 $|G_T(\log x_0)|=|G_T(0)|$。

而 $G_T(0)=\sum_{J_T^2}c(\gamma_1,\gamma_2)$。其相位 $\tau H(\gamma_1/\tau)$ 关于 $\gamma_1$ 的导数是 $\log(\gamma_1/\tau)\ne0$，没有驻点。用 Poisson 求和，格点和化为连续密度在 $m\log x_0$ 处的值之和，再加占据涨落，两者都远小于 $l^2$。

所以在能量尖峰处，带符号的层贡献仍是“典型大小”。要破坏带符号目标，需要另一种机制：“镜像相干”，即在驻点 $a^*=N\gamma_1/\tau$ 与 $N-a^*$ 处同时相干，见 route2 的驻相解释。**引理 N 的反模型不是带符号目标的反模型。**

### 6.4 两条不经过 $\mathcal E$ 的候选引理 [待证]

**无条件的起点 [证明，依赖逐壳界 $|G_V|\ll l^2$]。** 点态平方函数满足 $\sum_V|G_V(u)|^2\ll\sum_Vl_V^4\asymp L^5$。所以只要单点处各壳的相位不比 Cauchy–Schwarz 更对齐，就有 $|S|/N\ll L^{5/2+\theta'}$。

> **引理 K（单点跨壳 Khintchine）[待证]。** 存在 $\theta'<1/2$，使得对一切 $N$：
> $$\Big|\sum_VG_V(\log N)\Big|\ll L^{\theta'}\Big(\sum_V|G_V(\log N)|^2\Big)^{1/2}.$$
> 推出 $E(N)\ll N\log^{5/2+\theta'}N$。

平凡的 $\theta'=1/2$ 对应 Cauchy–Schwarz（$\sim L$ 个壳），即 LZ。

> **引理 R（逐壳反射去相关）[待证]。** 设 $f_V$ 为 $\Lambda-1$ 在壳 $V$ 上的带通。则
> $$\Big|\sum_{a\le N}f_V(a)f_V(N-a)\Big|\ll N\,l_V^{2-\theta}.$$
> 推出 $E(N)\ll N\log^{3-\theta}N$，并且**不需要**排除能量对齐。

平凡界 $l_V^2$ 就是 $\|f_V\|_2^2$，即 $\mathcal E$ 型界。引理 R 是项目 Mirror/Sharp 系列（`MirrorSimultaneousPeak.md` 等）的壳化版本。

**它们是否受 von Koch 屏障约束 [启发式]。** GS (21) 的推导经过 $|\cdot|^2$ 型的 $\mathcal E$。引理 K/R 只给带符号的 $E$ 的界，我找不到从 $E(N)$ 的 $\log$ 级界推出 $\psi-x$ 的途径：$E$ 的系数是 Beta 型的 $\Gamma(\rho_1)\Gamma(\rho_2)/\Gamma(\rho_1+\rho_2+1)$，与 $(\psi-x)^2$ 的 $1/(\rho_1\rho_2)$ 不同。Bhowmik–Ruzsa 型的“$E$ 小 ⇒ 零点”只在幂次层级成立。所以在我所知范围内，带符号路线**避开**了已知屏障。这不是证明。

---

## 7. 结论

### 7.1 本笔记证明的内容（RH 下）

1. 加权 Gallagher 恒等式与壳分解（命题 2.2）：$\sum_hV/h\lesssim\sum_kM_k$，$A(2^j)\asymp\sum_kM_k2^{-|j-k|}$，SV ⟺ $M_k\ll yt_k^2$。
2. 固定 $y$ 的全部 $L^2$ 多尺度约束（两尺度恒等式、CS、正定性、逐尺度 RH）等价于 $M\ge0$ 加逐壳上界，与完全对齐相容（命题 2.4）。正性与筛法只在 $h\lesssim\lambda^2$ 有效（§2.5）。
3. 素数侧反模型满足 (1) 的全部约束，但在单点对齐（§2.6，证明·概要，有数值）。
4. 一阶矩 + Harnack + 点态界与对齐相容（§3.2）。
5. **定理 C**：同层二阶矩无条件可控；跨层假设 $X_\beta$ ⇒ $E\ll N\log^{(5+\beta)/2}N$。GS 定理 8 ⇒ $X_0$，M₂(η) ⇒ $X_{1-\eta}$，$X_1$ 无条件成立。另有 $p$ 阶推广（概要）。
6. **von Koch 屏障**适用于引理 N 的一切形式及 $X_\beta$（命题 5.1）。素数侧看，von Koch 的 $\log^2$ 与 LZ 的 $\log^3$ 是同一个“逐壳平凡界”的两种求和方式。
7. 带符号壳的精确正交，以及能量 / 带符号的二分（§6.1–6.2）。

### 7.2 条件定理

- 定理 C（$X_\beta$，$\beta<1$）⇒ $N\log^{(5+\beta)/2}N$。$X_\beta$ 是对 $\log y$ 窗口平均的跨层四点陈述，形式上弱于 GS 定理 8。但它越过 von Koch 屏障，**不应期待**仅从 RH 证得。
- 引理 K ⇒ $N\log^{5/2+\theta'}N$；引理 R ⇒ $N\log^{3-\theta}N$（§6.4，已证的蕴含部分是常规的 [证明·概要]）。

### 7.3 精确缺口

- **能量路线**（引理 N、`Central`、$X_\beta$、M₂、$(H_p)$）：任何 $\log$ 幂节省都等价于或强于仅凭 RH 改进 von Koch。零点统计（移动格点）和素数侧 $L^2$/筛法（调制模型）各自都与对齐相容。缺的是能同时利用“零点离散”与“素数离散”的输入，而这正是改进 von Koch 所需的东西。
- **带符号路线**：均方是免费的，缺的是单点相位信息，即引理 K（跨壳）或引理 R（壳内反射）。数值上真实数据远好于需要：$|S|/N$ 大约是 $\log\log N$ 量级（route2 §2.2）。

### 7.4 下一步

1. **[待证，首选] 引理 R 的最小版本。** 对单个中段壳 $V$（$\log V\asymp L$），证明
   $$\Big|\sum_{\gamma_1,\gamma_2:\,V\le\gamma_1+\gamma_2<2V}c(\gamma_1,\gamma_2)N^{i(\gamma_1+\gamma_2)}\Big|=o(l^2),$$
   或者构造一个满足 RH 已知统计、但在该壳上达到 $l^2$ 的“镜像相干”模型。
   - 平凡界的推导是 $|\sum c\,N^{i\tau}|\le$（和频为 $N$ 的二次型）$\le$ 能量。要节省，就必须利用 $c$ 的 Stirling 相位 $e^{-i\tau H(\gamma_1/\tau)}$。
   - 已知能量对齐模型在这里无害（§6.3），所以这是第一个**不被现有反模型直接否定**的目标。
2. **[待证] 镜像相干反模型。** 若能构造，就说明带符号路线也需要新的算术。若构造被某个 RH 推论阻止，那个推论就是要找的新输入。
3. **[启发式] Beurling 型双离散反模型。** 若存在满足 RH 的广义素数系，其零点出现能量对齐（参照 Broucke–Debruyne–Vindas 一类 Beurling 构造 [二手，凭记忆]），就能严格说明：能量路线必须用到整数性或函数方程。
4. 数值：用 Odlyzko 高处零点直接计算 $G_V(\log N)$ 的单点相位分布，检验引理 K 的 $\theta'$；计算镜像相关 $\sum f_V(a)f_V(N-a)/\|f_V\|^2$。

---

### 附：文件

- `lemmaN\lemmaN_multiscale.py`：真实 $\Lambda$ 筛到 $2^{27}+2^{17}$；Granville（$z=13$）随机模型；单窗多尺度调制模型。计算 (A) 二进表、(B) 56 个对数窗的跨尺度相关、超越率、对齐得分、(C) 512 个细块。
- `lemmaN\lemmaN_multiscale_out.txt`：完整输出。
- `lemmaN\windows_{real,gran,modul}.npy`，`lemmaN\blocks_{real,gran}.npy`：$R$ 矩阵。
