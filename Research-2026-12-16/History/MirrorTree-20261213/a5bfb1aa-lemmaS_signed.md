# Lemma S（带符号路线）研究笔记：$Z_u^2$ 啁啾表示、匹配滤波、镜像相位锁定障碍

日期：2026-12-13。纯数学研究，不涉及 Lean，不下载任何东西。数值脚本与输出在 `D:\MathSolving\BlueTriangleNew_followup\lemmaS\`（见附录）。

**标记约定**
- **[证明]**：本文给出完整论证，或只引用已标明的已知结果。
- **[证明·概要]**：关键步骤都已写出，常规记账从略。
- **[启发式]**：依赖随机相位、模型或数值。
- **[待证]**：明确的开放命题。
- **[二手]**：凭记忆引用、未在本次核对原文的文献陈述。

**前置文件。** lemmaM2_second_moment.md §5（von Koch 屏障）、newroute_circle_method.md（下称 NR）§6.5 与定理 7.4、route2_peak_propagation.md（下称 R2）§1、route1_pair_cancellation.md、lemmaN_anti_alignment.md（下称 LN）§6，以及项目纸面文件 `MirrorSignedLattice.md`（下称 MSL）、`MirrorWarpedLattice.md`（下称 MWL），只读。

**记号。**
- $S(N)=\sum_{a+b\le N}(\Lambda(a)-1)(\Lambda(b)-1)$，$\ell=\log N$，$L=\log N$。
- $\rho=\frac12+i\gamma$，$\varphi(\gamma)=\gamma\log\gamma-\gamma$，$\tau=\gamma_1+\gamma_2$。
- $c(\gamma_1,\gamma_2)=\Gamma(\rho_1)\Gamma(\rho_2)/\Gamma(\rho_1+\rho_2+1)$。
- 和频壳 $\kappa_T(N)=\sum_{T\le\tau<2T}c\,N^{i\tau}$，对有序对 $\gamma_1,\gamma_2>0$ 求和。由 R2 §1，$S(N)/N\approx2\Re\sum_T\kappa_T(N)$。$l=\log T$。

---

## 0. 结论速览

1. **[证明] 精确分解与极坐标（啁啾）恒等式。**
   - 系数精确分解为 $c=a(\gamma_1)a(\gamma_2)b(\tau)$，其中 $a(\gamma)=\Gamma(\rho)e^{-i\pi\rho/2}$，$b(\tau)=ie^{-\pi\tau/2}/\Gamma(2+i\tau)$。对 $\gamma>0$ 有 $|a|^2=2\pi/(1+e^{-2\pi\gamma})$，所以模长只依赖 $\tau$（误差指数小），相位精确地分裂成 $\arg a(\gamma_1)+\arg a(\gamma_2)+\arg b(\tau)$。
   - 由此，对任意有限对称零点集，
   $$\sum_{\rho_1,\rho_2}c\,N^{i(\gamma_1+\gamma_2)}=\frac e\pi\,\Im\!\int_0^{\pi/2}e^{i(\cot u+2u)}\,Z_u(N)^2\,du,\qquad Z_u(N)=\sum_\rho a(\gamma)\,(N\sin u)^{i\gamma}e^{-u\gamma}.$$
   - 这是**带符号的平方** $Z^2$ 乘以啁啾 $e^{i\cot u}$。数值上两边差 $\le2\times10^{-5}$（§2）。
   - $Z_u(N)$ 就是圆法生成函数 $\sum_n(\Lambda(n)-1)e^{-nz}$ 在点 $z=(1+i\cot u)/N$ 处的归一化值（RH 下的显式公式，§2.3）。
   - 题设中“实 Laplace 表示 $\tau^{-3/2}=c\int u^{1/2}e^{-u\tau}du$”**不成立**于带相位的系数：$b(\tau)$ 的相位 $-\varphi(\tau)$ 无法由实权表示，必须用复的 $u$，而那正是圆法本身（命题 2.2）。

2. **[证明·概要] $u$ 积分是匹配滤波器。**
   - 零点对 $(\gamma_1,\gamma_2)$ 只在 $\cot u\approx\tau$ 处共振，宽度 $\sqrt\tau$（变量 $v=\cot u$）。
   - 把积分限制在 $v\in[V,2V]$，就精确对应和频壳 $\tau\in[V,2V]$；非共振部分经分部积分为 $O(V^{-A})$。
   - 取绝对值 $|\int e^{i\cot u}Z^2|\le\int|Z|^2$ 正好退回 $\mathcal E$ 型优函数，因此受 von Koch 屏障约束。

3. **[启发式 + 数值] 想法 2（相位旋转）不提供增益。**
   - $Z_u^2$ 的能量加权瞬时频率是 $\bar\Omega(v)=1+1/(\log(v/4\pi)-\gamma_E)+\cdots$，而啁啾频率恒为 1。两者只差 $1/\log v$，并且逐点散布 $\mathrm{sd}\approx0.8$ 远大于这个差。
   - 实测 $\bar\Omega=1.2$–$1.6$，与公式吻合。
   - 所以没有系统性的失配可供分部积分利用：旋转是**匹配的**，而不是失配的。

4. **[证明] 镜像分解。** 对同号零点对，
   $$c\,N^{i\tau}=\sqrt{2\pi}\,e^{-3\pi i/4}\,\tau^{-3/2}\Big(\frac{N\gamma_1}\tau\Big)^{i\gamma_1}\Big(\frac{N\gamma_2}\tau\Big)^{i\gamma_2}\big(1+O(1/\gamma_1+1/\gamma_2)\big).$$
   - 两个“底数”之和恰为 $N$，即镜像分拆 $a+b=N$。
   - 相位的 Hessian 秩为 1：径向线性，横向曲率为 $1/(\tau p(1-p))$。
   - 所以 $\kappa_T$ 是 $\sqrt T$ 尺度格子上局部 Landau 和乘积 $Y_I(pN)\,Y_J((1-p)N)$ 之和。这就是 LN 引理 R 的零点侧形式。
   - 推论：**带符号壳大 ⇒ 同一壳上的局部能量尖峰**，即 $\{S\text{ 大}\}\subset\{\mathcal E\text{ 大}\}$。反之不成立。

5. **[证明·概要 + 数值] 镜像相位锁定反模型；更正 LN §6.3。**
   - 格点 $\gamma\log(N/2)\equiv\theta\pmod{2\pi}$（按零点密度占据）给出
   $$2\Re\kappa_T(N)=\frac{\log2}{2\pi}\sin(2\theta)\,\log^2T\,(1+o(1)),$$
   对一切壳同时成立。因而 $|S(N)|\asymp N L^3$（$\sin2\theta\ne0$ 时）。数值：理论 0.053 对实测 0.054（$T=4096$）。
   - LN §6.3 说“能量对齐格点对带符号目标无害”，这只在 $N=x_0$ 处成立。同一格点在 $N=2x_0$ 处是镜像相干的。
   - 这个全局格点同时让 $\psi$ 在 $N/2$ 处达到 von Koch 极值。但项目的 MSL（包内成对锁相）与 MWL/本文的 A2（啁啾格点）在线性和保持很小的情况下，同样实现了镜像锁相。
   - 结论（**统计屏障**，基于 MSL 的纸面定理）：只用零点统计（RvM 计数、壳上的对关联、形状因子、线性和的抵消）的论证，连单壳的 $o(l^2)$ 都证不出。

6. **[数值] 真实零点。** 用 $\gamma\le10^4$（10142 个零点），$N\in[10^6,10^{12}]$：
   - 每壳 rms 与 LI 对角预测吻合到 3%；$\max|\kappa_T|/l^2\le0.012$，并且随 $T$ 下降。
   - 跨壳相位关系 $|\langle e^{i(\arg\kappa_{2T}-2\arg\kappa_T)}\rangle|\le0.05$，逐点相关系数 $\le0.005$。
   - Khintchine 比（均值 0.826，99% 分位 2.22）与“各壳独立高斯”基线（0.825，2.23）几乎完全一致。
   - **想法 4（带通分量之间的确定性相位关系）不存在**，在理论上也不可能，因为 MSL 可以任意对齐各壳。

7. **总判断。**
   - 本文没有在仅 RH 下改进 $N\log^3N$，也没有找到超出能量界的新的、可由 RH 推出的机制。
   - 精确障碍是“镜像相位锁定”：局部 Landau 和在镜像点对 $(pN,(1-p)N)$ 上的乘积相位被锁定。它与所有已知零点统计相容，不必经过 von Koch，但必然伴随能量尖峰。
   - 能阻止它的输入必须是**带相位的双线性素数信息**：中间尺度 $h\in[L^2,Ne^{-L^{2/3}}]$ 上带通的局部 Goldbach 平均。由恒等式，这与目标本身等价。
   - 下一引理与可执行的检验见 §8。

---

## 1. 题意与出发点

NR 定理 7.4 给出：RH 下 $S(N)=\sum_{h\in\mathcal H_{\rm mid}}\mathfrak b_h(N)+O(NL^2)$，目标等价于带符号中间尺度和 $\ll NL^2$。LN §6 证明了带符号壳在 $\log N$ 窗口上精确正交（均方免费），缺的是单点相位信息。本文按任务 1–5 检查“$Z_u^2$ 带符号平方 + 相位旋转”这一路线。

---

## 2. 精确分解与啁啾恒等式（任务 1）

### 2.1 系数的精确分解

**引理 2.1 [证明]。** 令 $a(\gamma)=\Gamma(\rho)e^{-i\pi\rho/2}$，$b(\tau)=ie^{-\pi\tau/2}/\Gamma(2+i\tau)$。则
- $c(\gamma_1,\gamma_2)=a(\gamma_1)a(\gamma_2)b(\gamma_1+\gamma_2)$，对任意符号精确成立；
- $|a(\gamma)|^2=2\pi/(1+e^{-2\pi\gamma})$；
- $|b(\tau)|^2=\sinh(\pi\tau)e^{-\pi\tau}/(\pi\tau(1+\tau^2))$。

由 Stirling 公式，对 $\gamma,\tau\to+\infty$：
- $a(\gamma)=\sqrt{2\pi}\,e^{-i\pi/4}e^{i\varphi(\gamma)}(1+O(1/\gamma))$；
- $b(\tau)=(2\pi)^{-1/2}\tau^{-3/2}e^{-i\pi/2}e^{-i\varphi(\tau)}(1+O(1/\tau))$。

*证明。* $e^{-i\pi\rho_1/2}e^{-i\pi\rho_2/2}\cdot e^{i\pi(\rho_1+\rho_2)/2}=1$，且 $e^{i\pi(1+i\tau)/2}=ie^{-\pi\tau/2}$。模长由 $|\Gamma(\frac12+iy)|^2=\pi/\cosh\pi y$ 与 $|\Gamma(2+iy)|^2=\pi y(1+y^2)/\sinh\pi y$ 得到。∎

所以题设的“模长只依赖 $\tau$、相位分裂为 $\varphi(\gamma_1)+\varphi(\gamma_2)+\psi(\tau)$”是**精确**的，且 $\psi=-\varphi-\frac{3\pi}4$。这与 R2 命题 1.1、1.2 一致。

### 2.2 为什么实 Laplace 表示不可用

**命题 2.2 [证明]。** 不存在 $(0,\infty)$ 上的实值（带符号）测度 $w$，使得对一切 $\tau>0$ 都有 $b(\tau)=\int e^{-u\tau}dw(u)$。

*证明。* 这样的积分对实 $\tau$ 是实数，而 $\arg b(\tau)=-\varphi(\tau)-\frac\pi2+O(1/\tau)$ 不是常数（mod $\pi$）。∎

正确的做法是 Hankel 表示 $N^{s}/\Gamma(s+1)=\frac1{2\pi i}\int_{(c)}e^{Nz}z^{-s-1}dz$。它使“Laplace 参数”成为复数，结果就是 §2.3 的圆法恒等式。若只用 $\tau^{-3/2}$ 的实 Laplace 表示而丢掉 $e^{-i\varphi(\tau)}$，得到的是另一个对象，与 $S$ 无关。

### 2.3 极坐标恒等式

**定理 2.3 [证明]。** 设 $\Gamma_0$ 为有限集，在 $\gamma\mapsto-\gamma$ 下对称（权重可取任意对称实权，这里取 1），$N>1$。则
$$\sum_{\gamma_1,\gamma_2\in\Gamma_0}c(\gamma_1,\gamma_2)N^{i(\gamma_1+\gamma_2)}=\frac e\pi\,\Im\int_0^{\pi/2}e^{i(\cot u+2u)}Z_u(N)^2du,\tag{2.1}$$
$$Z_u(N):=\sum_{\gamma\in\Gamma_0}a(\gamma)(N\sin u)^{i\gamma}e^{-u\gamma}.$$
等价地，令 $v=\cot u$：
$$=\frac e\pi\Im\int_0^\infty e^{iv}\frac{(v+i)^2}{(1+v^2)^2}Z(v)^2dv,$$
右端绝对收敛。

*证明。*
1. 对 $\Re s=1$，$\frac1{2\pi i}\int_{(1/N)}e^{Nz}z^{-s-1}dz=N^s/\Gamma(s+1)$，绝对收敛（$|z|^{-2}$）。
2. 又 $\Gamma(\rho)z^{-\rho}=\int_0^\infty x^{\rho-1}e^{-xz}dx$。由有限和交换次序，左端 $\times N$ 等于 $\frac1{2\pi i}\int_{(1/N)}e^{Nz}z^{-1}\mathcal Z(z)^2dz$，其中 $\mathcal Z(z)=\sum\Gamma(\rho)z^{-\rho}$。
3. 在 $y=\Im z>0$ 上写 $z=|z|e^{i(\pi/2-u)}$，$|z|=1/(N\sin u)$，$Ny=\cot u$，$dy=du/(N\sin^2u)$。于是
   - $e^{Nz}=e\cdot e^{i\cot u}$；
   - $z^{-1}=-iN\sin u\,e^{iu}$；
   - $\mathcal Z(z)^2=N\sin u\,e^{iu}Z_u^2$。
   
   上半直线的贡献为 $\frac{-ieN}{2\pi}\int_0^{\pi/2}e^{i(\cot u+2u)}Z_u^2du$。
4. 下半直线由 $\mathcal Z(\bar z)=\overline{\mathcal Z(z)}$（对称性）给出共轭。两者相加为 $2\Re(-iX)=2\Im X$。∎

**数值验证（`s1_identity_out.txt`）。** 取前 30 / 100 个零点及其负值，$N=10^6,10^9,10^{12}$：双和与 (2.1) 的差 $\le1.7\times10^{-5}$（来自离散化和尾部）。

**算术解释 [证明·概要；显式公式部分为 [二手]，即 LZ 2012 的引理，见 NR 命题 6.1]。**
- 由 $Z_u=(N\sin u)^{-1/2}e^{-iu/2}\mathcal Z(z)$，以及 RH 下的 $\mathcal Z(z)=-\big(\sum_n(\Lambda(n)-1)e^{-nz}\big)+O(1+|z|^{1/2})$，$Z_u(N)$ 就是光滑圆法生成函数在 $z=(1+i\cot u)/N$ 处的归一化值。这一点对应 $\beta=-\cot u/(2\pi N)$，即 Gallagher 壳 $h\approx Nu$、零点高度 $T\approx1/u$。
- 恒等式 $S(N)=\frac1{2\pi i}\int_{1/N-i\pi}^{1/N+i\pi}F(z)^2\frac{e^{(N+1)z}}{e^z-1}dz$（其中 $F=\sum f(n)e^{-nz}$；核中 $e^{2z}/(e^z-1)$ 那一项精确积出 0）是 GS 恒等式的 $z$ 形式。把核换成 $e^{Nz}/z$、把 $F$ 换成 $-\mathcal Z$，就得到 (2.1)，误差按 LZ/GS 的标准记账处理。
- 所以 **$Z_u^2$ 表示就是圆法本身，只是换成了极坐标**：$u$ 是到虚轴的角距，啁啾 $e^{i\cot u}$ 就是 Dirichlet 核里的 $e(-N\beta)$。

---

## 3. 匹配滤波与相位旋转（任务 2）

### 3.1 共振与泄漏

**命题 3.1 [证明·概要]。** 在 (2.1) 的 $v$ 形式中，一对零点 $(\gamma_1,\gamma_2)$（$\gamma_i>0$）的被积函数相位为
$$\Phi(v)=v-\tfrac\tau2\log(1+v^2),\qquad \Phi'(v)=1-\frac{\tau v}{1+v^2},\qquad \Phi''(\tau)\approx1/\tau .$$
所以它在 $v\approx\tau$ 处共振，宽度 $\sqrt\tau$；另一驻点 $v\approx1/\tau$ 被 $e^{-\tau\arctan(1/v)}$ 指数压掉。

设 $\chi_V$ 是支撑在 $[V,2V]$ 上的光滑二进截断，$\chi^{(j)}\ll V^{-j}$。则
$$\frac e\pi\Im\int e^{iv}\frac{(v+i)^2}{(1+v^2)^2}Z^2\chi_V\,dv=2\Re\sum_{\gamma_i>0}c\,N^{i\tau}\,\hat\chi_V(\tau)+O_A(V^{-A}),$$
其中 $\hat\chi_V(\tau)=\chi_V(\tau)+O(V^{-1/2})$（由驻相），并且当 $\tau\notin[V/2,4V]$ 时 $\hat\chi_V(\tau)\ll_A(1+|\tau-V|/V)^{-A}V^{-A}$。

*证明要点。*
- $\tau\ll V$ 时 $|\Phi'|\ge\frac12$，每次分部积分得一个因子 $V^{-1}$：振幅与 $\chi$ 的导数都 $\ll V^{-1}$，而 $(N/v)^{i\tau}$ 的导数 $\tau/v\ll1$ 已并入 $\Phi$。
- $\tau\gg V$ 时 $e^{-\tau/v}$ 指数小。
- $\tau\asymp V$ 时用驻相。
- $\tau\ll V$ 的零点对共 $\ll V^2\log^2V$ 个，每个 $|c|\le1$，被 $V^{-A}$ 吸收。∎

**数值（`s3_zu_out.txt`）。** 按 $v$ 壳计算的带符号值 signed$_V$ 与按 $\tau$ 壳计算的 $2\Re\kappa_T$ 在低壳一致；高壳差异来自相邻壳的泄漏，与命题吻合。

### 3.2 取绝对值就是 ℰ

**命题 3.2 [证明]。** $|\text{signed}_V|\le\text{abs}_V:=\frac e\pi\int|Z|^2\chi_V\frac{dv}{1+v^2}$。并且由 §2.3，$\sum_V\text{abs}_V=\frac1{2\pi N}\int|\mathcal Z(z)|^2|e^{Nz}/z|\,|dz|$，与 GS 的 $\mathcal E(N)/N$ 同型（核 $|e^{Nz}/z|\asymp\min(N,1/|\beta|)$）。

所以“$|S|\le\int w|Z_u|^2$”**正是** lemmaM2 §5 的绝对值优函数。把它压到 $NL^{3-\theta}$ 会改进 von Koch。**任何增益都必须来自 $\int e^{i\cot u}Z_u^2$ 本身的相位。**

**数值（$\gamma\le10^4$，$v\in[1,512)$，`s3_zu_out.txt`）。**

| $N$ | 总带符号值 | 总绝对值 | 比值 | 逐壳比值范围（$V\ge16$） |
|---|---|---|---|---|
| $10^6$ | −0.247 | 2.42 | 0.10 | 0.03–0.29 |
| $10^8$ | +0.337 | 2.41 | 0.14 | 0.09–0.42 |
| $10^{10}$ | +0.101 | 2.44 | 0.04 | 0.13–0.35 |
| $10^{12}$ | +0.064 | 2.22 | 0.03 | 0.06–0.29 |

逐壳的 abs$_V$ 随 $\log V$ 缓慢增长（0.12 → 0.9），带符号值在 ±0.25 之内随机变号。抵消**存在**，但在单壳内只是“随机相位”量级：比值约为 $(\text{零点对数})^{-1/2}$ 量级的统计涨落，**看不到系统性结构**。

### 3.3 相位旋转是匹配的，不是失配的

**命题 3.3 [证明]（导数恒等式）。** $Z(v)$ 关于 $v$ 的导数为
$$Z'(v)=\frac{1-iv}{1+v^2}Z^{(1)}(v),\qquad Z^{(1)}=\sum a(\gamma)\gamma(\cdots).$$
被积函数 $e^{iv}Z^2$ 的瞬时频率为 $1-\Omega(v)$，其中 $\Omega=-\frac{d}{dv}\arg Z^2=-2\Im(Z'/Z)$。

分部积分能带来增益，当且仅当 $|1-\Omega|$ 在被积函数的能量支撑上一致远离 0。

**命题 3.4 [启发式：对角/随机相位近似]。** 能量加权的平均频率为
$$\bar\Omega(v)=\frac{2}{v}\cdot\frac{\int\gamma\log\frac\gamma{2\pi}e^{-2\gamma/v}d\gamma}{\int\log\frac\gamma{2\pi}e^{-2\gamma/v}d\gamma}=1+\frac1{\log(v/4\pi)-\gamma_E}+\cdots$$
（用 $\int_0^\infty\gamma^k\log\gamma\,e^{-s\gamma}d\gamma=k!\,s^{-k-1}(\psi(k+1)-\log s)$）。所以 $\bar\Omega\to1$：**$Z_u^2$ 的平均旋转速度渐近等于啁啾的旋转速度**。这不是巧合：Laplace 权 $e^{-u\tau}$ 与 $1/\Gamma(2+i\tau)$ 的鞍点 $u\tau=1$ 来自同一个 $e^{Nz}$。

**数值（`s3_zu_out.txt`）。**

| $v$ 壳 | $[64,128)$ | $[128,256)$ | $[256,512)$ |
|---|---|---|---|
| 公式 $\bar\Omega$（壳中心） | 1.71 | 1.48 | 1.36 |
| 实测 $\bar\Omega$（4 个 $N$） | 1.42–1.85 | 1.42–1.62 | 1.22–1.41 |
| $\mathrm{sd}(\Omega)$ | 0.67–0.83 | 0.68–0.88 | 0.80–0.88 |
| 能量中 $\lvert\Omega-1\rvert<\frac12$ 的比例 | 0.26–0.48 | 0.31–0.51 | 0.46–0.56 |

**结论（任务 2）[证明·概要 + 启发式]。**
- 旋转是确定性的，但与啁啾**匹配**，并且逐点散布 $O(1)$。没有“单调旋转造成振荡积分抵消”的机制。
- 平均失配 $1/\log v$ 若能一致利用，至多带来 $1/\log$ 的因子。但散布远大于失配，而且共振对本身就占能量的正比例，所以连这一个 $\log$ 也拿不到。
- **能量型输入**：$\int_{u\text{-壳}}|Z_u|^2$，即 $\mathbf F$ / SV，RH 可用。**相位型输入**：共振对在壳内的相位分布，RH 不提供任何信息（§4、§5）。

---

## 4. 镜像分解：带符号壳的精确结构（与 LN 引理 R 对接）

**命题 4.1 [证明]。** 对 $\gamma_1,\gamma_2>0$，
$$c\,N^{i\tau}=\sqrt{2\pi}\,e^{-3\pi i/4}\tau^{-3/2}\,a_1^{\,i\gamma_1}\,a_2^{\,i\gamma_2}\,\big(1+O(\gamma_1^{-1}+\gamma_2^{-1})\big),\qquad a_j=\frac{N\gamma_j}{\tau},\quad a_1+a_2=N .$$

*证明。* 由引理 2.1，$\arg(cN^{i\tau})=\varphi(\gamma_1)+\varphi(\gamma_2)-\varphi(\tau)+\tau\ell-\frac{3\pi}4+O(\cdot)$。又 $\varphi(\gamma_1)+\varphi(\gamma_2)-\varphi(\tau)=\gamma_1\log(\gamma_1/\tau)+\gamma_2\log(\gamma_2/\tau)$，因为线性项相消。∎

**几何。** 记 $P(\gamma_1,\gamma_2)=\gamma_1\log a_1+\gamma_2\log a_2$。它关于 $(\gamma_1,\gamma_2)$ 是一次齐次加 $\tau\ell$，所以：
- 梯度为 $(\log a_1,\log a_2)$；
- Hessian 为 $\frac1\tau\big(\sqrt{\gamma_2/\gamma_1}\,d_1-\sqrt{\gamma_1/\gamma_2}\,d_2\big)^2$，秩为 1，半正定。

因此在径向（$p=\gamma_1/\tau$ 固定）上相位是**线性**的，横向相干宽度为 $\Delta p\asymp(\tau p(1-p))^{-1/2}$。

**推论 4.2 [证明·概要]（胞元分解）。** 把三角形 $\{\tau\in[T,2T)\}$ 切成边长 $\varepsilon\sqrt T$ 的方格 $I\times J$，中心 $(\gamma_1^0,\gamma_2^0)$，$p_0=\gamma_1^0/\tau_0$。则
$$\kappa_T(N)=\sqrt{2\pi}e^{-3\pi i/4}\sum_{I\times J}\tau_0^{-3/2}\,Y_I(p_0N)\,Y_J((1-p_0)N)\,(1+O(\varepsilon^2))+(\text{边界}),$$
其中 $Y_I(x)=\sum_{\gamma\in I}x^{i\gamma}$ 是长 $\varepsilon\sqrt T$ 的局部 Landau 和。

**这正是 LN 引理 R 在零点侧的形式**：壳 $T$ 的带符号值，等于镜像点对 $(pN,(1-p)N)$ 处局部零点波的乘积，再对 $p$ 和径向求和。物理侧就是 $\int D'_T(a)\,D_T(N-a)\,da$，即 R2 的驻相解释。

**推论 4.3 [证明·概要]（带符号大 ⇒ 能量尖峰）。** 在推论 4.2 中用 Cauchy–Schwarz，并注意 $p_0$ 均匀扫过 $(0,1)$ 时 $\log(p_0N)$ 集中在 $\ell-O(1)$：
$$|\kappa_T(N)|\ \ll\ \log T\cdot\bar{\mathfrak F}_T,$$
其中 $\bar{\mathfrak F}_T$ 是 $\mathfrak F(\cdot,T)$ 在 $\alpha_T=\ell/\log T$ 左侧长 $O(1/\log T)$ 的窗口上的平均。所以 $|\kappa_T|\ge\eta\log^2T$ 推出该处有高 $\gg\eta\log T$ 的能量尖峰。

也就是说，$\{S$ 达到 $NL^3\}\subset\{\mathcal E$ 达到 $NL^3\}$。这是严格包含：§5.3 的 ½ℤ-AH 格点和 §5.4 的“滑移”模型都在第二个集合里，却不在第一个集合里。**带符号问题要排除的是能量对齐构形的一个真子集，即“镜像锁相”的那一部分。**

---

## 5. 镜像相位锁定反模型（任务 4、5 的核心）

### 5.1 全局格点：S ∝ sin 2θ，并对 LN §6.3 的更正

**命题 5.1 [证明·概要]。** 设零点（在 $[T_0,T_1]$ 中）占据格点 $\Lambda_\theta=\{\gamma:\gamma\log(N/2)\equiv\theta\pmod{2\pi}\}$ 的一个子集，占据率为 $p(\gamma)=\log(\gamma/2\pi)/\log(N/2)$，即与真实零点密度一致（随机或 DPP 选取）。则对每个壳 $T\le T_1/2$，
$$2\Re\kappa_T(N)=\frac{\log2}{2\pi}\,\sin2\theta\,\log^2\!\Big(\frac{T}{c}\Big)\,(1+o(1)) .$$

*证明。*
1. 在格点上 $(N/2)^{i\gamma}=w:=e^{i\theta}$。由命题 4.1，$a_1^{i\gamma_1}a_2^{i\gamma_2}=w^2\,e^{i\tau(\log2-H(p))}$，且 $\log2-H(p)=2(p-\frac12)^2+O((p-\frac12)^4)$。
2. 对 $p$ 作 Fresnel 积分：$\int e^{2i\tau q^2}dq=\sqrt{\pi/2\tau}\,e^{i\pi/4}$。配合密度 $\rho^2\tau\,d\tau\,dp$（$\rho=\log(\tau/4\pi)/2\pi$），得
$$\kappa_T\approx\sqrt{2\pi}e^{-3\pi i/4}w^2e^{i\pi/4}\sqrt{\pi/2}\int_T^{2T}\rho^2\frac{d\tau}\tau=-i\pi\log2\,\rho^2w^2 .$$
3. 取 $2\Re$ 即得结论。
4. 格点 Poisson 展开中的 $m=0$ 项（光滑密度）没有驻点；占据涨落为 $O(\log T/\sqrt T)$。∎

**含义。**
- **$\sin2\theta\ne0$ 时，所有壳同号**，$S(N)/N\asymp\sum_T\log^2T\asymp L^3$。
- 同一构形在 $N'=N/2=x_0$ 处满足 LN §6.3 的条件 $J_T\subset\frac{2\pi}{\log x_0}\mathbb Z+s_T$。LN 只检验了 $N=x_0$ 处的 $|G_T(\log x_0)|=|G_T(0)|$。**在 $N=2x_0$ 处，同一格点是镜像相干的。** 所以“能量对齐格点对带符号目标无害”需要更正为：在 $N=x_0$ 处无害，在 $N=2x_0$ 处按 $\sin2\theta_T$ 有害。这正是 MSL 的网格 $h=2\pi/\log(X/2)$。
- 这个全局格点同时使 $|\sum_\gamma(N/2)^{i\gamma}/\gamma|\approx\sum1/\gamma$，即 $\psi$ 在 $N/2$ 附近达到 von Koch 极值。$\theta=\pi/2$（$\psi(N/2)-N/2$ 取最大实值）时 $S(N)$ 的主项反而为 0：$D$ 正比于 $\sin\theta$，而 $S$ 正比于 $\sin2\theta$。所以 von Koch 极值**不**强迫 $S$ 大；反过来，$S$ 大的全局格点版本**伴随** von Koch 极值。

### 5.2 不经过 von Koch 的锁相：MSL 与 MWL/A2

- **MSL [项目纸面定理，本文只读其陈述与证明结构]。** 在同一网格 $2\pi/\lambda$（$\lambda=\log(X/2)$）上，把每个长 $\varepsilon\sqrt T$ 的包分成两半，分别平移角度 $\theta$ 与 $\frac{3\pi}4-\theta$，$\theta$ 在包之间独立均匀。
  - 这样**只锁定乘积相位** $e^{i\lambda(t+u)}=e^{3\pi i/4}$，单个相位随机。
  - 结果：线性和有平方根抵消（MSL (1)），带符号平方 $\gg(\log X/\log\log X)^3$。
  - 同时满足 RvM 计数、壳上的 sine 核对关联、直到 $A_0\log V$ 的形状因子。MWL 还给出整段区间上的 RMS 版本 $(\log/\log\log)^{5/2}$。
- **A2 / MWL 型啁啾格点 [证明·概要]。** 在零点带 $[T/2,T)$ 上，令 $h(\gamma)-b_T\gamma\equiv a_T\pmod{2\pi}$，其中 $h=\varphi+\gamma\ell$，$b_T=\log(1.5T)$。
  - 由命题 4.1，配对相位变为 $b_T\tau+2a_T-\varphi(\tau)$，只依赖 $\tau$，在 $\tau=1.5T$ 处驻相。由此 $|\kappa_T|\approx\frac{\pi}{1.5}\rho^2\asymp\log^2T$，$a_T$ 可选来让各壳同号。
  - 线性和只在 $\sqrt T$ 窗口内相干，所以 $\psi$ 在任何点都**不**大。
  - 归一化网格间距为 $\log T/\log N=1/\alpha_T$。当 $\alpha_T\ge2$ 时，离散 sine 过程与 Montgomery 定理（$|\alpha|\le1$）相容（同 lemmaM2 命题 4.1 的论证）。

### 5.3 标准 ½ℤ-AH（Gram 型）格点无害

**[证明·概要]** 若零点满足 $\theta(\gamma)\in\frac\pi2\mathbb Z$，即 lemmaM2 的 AH 障碍构形，则对每个 $\gamma_j$ 作 Poisson 展开，第 $m$ 项的驻相条件是 $\log a_j=\log(N\gamma_j/\tau)=2m\log(\gamma_j/2\pi)$（命题 4.1 的梯度对上格点频率 $4\theta'(\gamma)$ 的 $m$ 倍）。$m=0$ 无解。对 $m=1$，这只在 $\gamma_1=\gamma_2=\gamma^*=\pi\sqrt{2N}$ 附近成立，且两个方向的相干窗都只有 $\sqrt{\gamma^*}$。贡献 $\ll\tau^{-3/2}(\sqrt{\gamma^*}\log\gamma^*)^2\ll N^{-1/4}\log^2N$。

所以 lemmaM2 的 AH 障碍**不**阻挡带符号路线。原因是：AH 的格点间距按 $1/\log\gamma$ 变化，而锁相需要按 $1/\log(pN)$ 变化（命题 4.1 的梯度）。

### 5.4 数值（`s4_models_out.txt`，$N=e^{60}$）

所有模型在 $[64,4096)$ 中放置约 3500 个零点，低于 64 的用真实零点。表中 $2\Re\kappa_T/\log^2T$ 对应 $T=128,\dots,4096$；$\max|D|=\max_{y\in[N/8,N]}|\sum y^{i\gamma}/\gamma|$（参照 $\sum1/\gamma=3.3$）；$\max F/\log T$ 是顶层带的局部对关联尖峰。

| 模型 | $2\Re\kappa_T/\log^2T$（6 个壳） | $\sum_T2\Re\kappa_T$ | $\max\lvert D\rvert$ | $\lvert D(N/2)\rvert$ | $\max F/\log T$ |
|---|---|---|---|---|---|
| 真实零点 | +.003 −.001 −.003 −.001 −.002 +.000 | −0.25 | 0.42 | 0.12 | 0.17 |
| Poisson | +.000 +.005 −.003 +.002 +.001 +.000 | +0.21 | 0.40 | 0.11 | 0.17 |
| 全局格点 θ=π/4 | +.032 +.043 +.040 +.052 +.054 +.056 | **+13.2** | 2.90 | 2.90 | 1.07 |
| 全局格点 θ=π/2 | −.002 −.005 +.002 +.001 +.000 −.000 | −0.05 | 3.02 | 3.02 | 1.07 |
| 全局格点 θ=0 | −.007 −.002 +.002 −.002 +.000 −.001 | −0.33 | 2.95 | 2.94 | 1.09 |
| MSL 型 ε=2 | +.006 −.008 +.028 +.016 +.020 +.018 | +4.2 | 0.66 | 0.27 | 1.01 |
| A2 啁啾格点 | +.010 +.046 +.047 +.054 +.053 +.052 | **+12.8** | 0.58 | 0.32 | 0.85 |
| A2，每 128 格滑移 | +.011 +.013 +.003 +.006 +.005 +.005 | +1.8 | 0.58 | 0.34 | 0.79 |
| A2，每 16 格滑移 | +.015 +.008 +.001 +.001 +.007 +.001 | +1.2 | 0.43 | 0.13 | 0.41 |

读数：
- 命题 5.1 的常数：理论值 $\frac{\log2}{2\pi}\log^2(T/4\pi)/\log^2T$ 在 $T=4096$ 时为 0.053，实测 0.054–0.056。A2 理论值约 0.058，实测 0.052。
- $\sin2\theta$ 规律得到确认：θ=π/2 与 θ=0 的全局格点虽然是 von Koch 极值，$S$ 却很小。
- A2 在 $D$ 不大的情况下达到与全局格点相当的 $L^3$ 型增长。
- MSL 型在本尺度下常数较小（Bernoulli 占据，$T\le4096$），但带符号偏差为正，且 $D(N/2)$ 很小，与 MSL 的渐近定理方向一致。ε=0.5、1、4 的结果见 `s4_msl_eps_out.txt`。
- **滑移**（局部能量尖峰保留，$F$ 仍约 0.8）使锁相迅速消失。这验证了 §4 的判断：带符号量需要**全局**（$\sqrt T$ 到 $T$ 尺度）相位一致；能量只需要局部（$|\Delta|\lesssim1$）一致。

### 5.5 统计屏障

**定理 5.2 [证明·概要，依赖 MSL 的纸面定理]。** 设论证 $\mathcal A$ 对零点的使用仅限于以下性质：
- Riemann–von Mangoldt 计数（误差 $O(\log V/\log\log V)$）；
- 二进壳上的 sine 核对关联；
- 直到 $A_0\log V$ 的累积形状因子；
- 线性和抵消 $\sup_{s\le c\log^2V}|\sum_{t\le V}e^{ist}|\ll V/\log^4V$。

那么 $\mathcal A$ 不能证明 $\big|\sum_{|\gamma_i|\le X}c\,X^{i\tau}\big|=O(\log^2X)$，从而也不能证明 $S\ll NL^{3-\theta}$ 或单壳 $o(l^2)$ 的一致版本。

*证明。* MSL 构造了一个满足全部这些性质的点集，其带符号平方 $\gg(\log X/\log\log X)^3$。若只证单壳，取 MSL 的单个壳即可（每壳 $\gg_\varepsilon k^2$）。∎

**定理的边界。**
- 定理 5.2 不说“RH ⇒ 目标”是假的。MSL 不满足 Landau 显式公式里固定素数幂的项，更不满足完整的显式公式（$\Lambda\ge0$、支撑在素数幂上）。
- 它说的是：**必须用到非统计的素数信息**。
- 与 lemmaM2 的两个障碍比较：
  - 带符号路线**不**受 von Koch 约束（MSL、A2 的 $\psi$ 都很小）；
  - 带符号路线**不**受 ½ℤ-AH 约束（§5.3）；
  - 但它受“镜像锁相”约束。这是一个与 AH 同类、但网格依赖 $N$ 的构形族。

---

## 6. 想法 4：带通分量之间是否有确定性相位关系

**[证明]（结构性否定）。** 由命题 4.1 与 §5.2，各壳的锁相可以由**互不相交**的零点带独立实现（A2 中壳 $T$ 只用 $[T/2,T)$ 的零点），也可以由同一网格上互不相交的包实现（MSL）。因此：
- 不存在由“$\mathfrak b_h$ 是同一个 $\nu*\nu$ 的不同频段”这一事实推出的相位约束；
- 单侧频谱（解析信号 / Hilbert 结构）也不约束跨壳相位。一族单侧带限函数可以在同一点同相聚焦，例如 $A_T(\ell)=\log^2T\cdot e^{iT(\ell-\ell_0)}\cdot$包络。

**[数值]（`s2_real_shells_out.txt`，真实零点 $\le10^4$，23056 个 $\ell\in[\log10^6,\log10^{12}]$）。**
- 每壳 rms 与 LI 对角预测吻合，例如 $[128,256)$ 为 0.1125 对 0.1112，$[4096,8192)$ 为 0.0510 对 0.0506。$\max|\kappa_T|/l^2\le0.0124$，并随 $T$ 递减（$T=8192$ 时 $7\times10^{-4}$）。
- 相邻壳：$2\Re$ 的相关系数 $|r|\le0.005$；$|\langle e^{i(\arg\kappa_{2T}-2\arg\kappa_T)}\rangle|\le0.045$，$|\langle e^{i(\arg\kappa_{2T}-\arg\kappa_T)}\rangle|\le0.035$，即无锁相。
- Khintchine 比 $|\sum_T x_T|/(\sum x_T^2)^{1/2}$（9 个壳）：均值 0.826，99% 分位 2.22，最大 2.76。独立高斯基线为 0.825 / 2.23。最大 50 个 $|\sum|$ 处的同号比例 0.82，基线 0.84。

真实零点的跨壳行为**与独立壳不可区分**。这与 LN 引理 K 的期望一致，但给不出证明工具。

---

## 7. 哪个 RH 推论能阻止镜像锁相？（任务 5）

逐项检查（[证明·概要] / [启发式]）：

1. **线性素数信息**（显式公式，Landau–Gonek，$x\le T^{1-\varepsilon}$ 的 $\sum x^{i\gamma}$）。MSL 已满足线性和抵消（直到 $s\le c\log^2V$）。A2 的线性和在任何 $x$ 处都只有 $\sqrt T$ 窗口相干。**阻止不了。**
2. **二次、相位盲的信息**（均值定理、大筛法、Selberg/SV、Montgomery 定理、单位窗 $L^1$）。由推论 4.3，它们只控制能量，而锁相构形与随机构形可以有相同的局部能量（参见滑移模型）。**阻止不了。**
3. **正性与筛法**（$\psi_2\ge0$，$g(n)\le Cn\mathfrak S(n)$）。只在 $h\lesssim L^2$ 有效（LN §2.5，NR 命题 7.1）。**阻止不了中间尺度。**
4. **双线性、带相位的素数信息。** 由命题 4.1 与驻相，推论 4.2 的胞元乘积求和后变成
   $$\sum_{n_1+n_2=m}\Lambda(n_1)\Lambda(n_2)\,e^{-i\tau(m-N)/N}$$
   这样的局部 Goldbach 相关。精确地说，$\mathfrak b_h(N)=\sum_m g(N-m)\Phi_h(m)$，其中 $\Phi_h$ 是长 $h$ 的积分小波权。
   - 所以“阻止锁相”**等价于**中间尺度带通局部 Goldbach 平均的 $l^{2-\theta}$ 界，即引理 R 本身。
   - 这里没有循环之外的新输入。现有关于“短区间 Goldbach 平均”的 RH 结果都停在相同的 $\log$ 层级 [二手，凭记忆，未核]。
5. **函数方程。** $Z_u$ 中的扭曲 $e^{i\varphi(\gamma)}$ 就是 $\chi(\rho)^{-1}$ 的相位。用 Gonek 型引理把扭曲零点和变回素数指数和 $\sum\Lambda(n)e(n\beta)$（§2.3），没有对偶变换 $u\mapsto u'$ 可用：$\sum\Lambda(n)e^{-nz}$ 没有模性。**[启发式] 阻止不了。**

**结论。** 锁相只能被“$\Lambda$ 支撑在素数上”这种**整数性**信息在双线性层面排除。一个可检验的旁证方向是 Beurling 广义素数：
- 若存在满足 RH 的 Beurling 系统，其零点实现 MSL/A2 型锁相，就能严格说明带符号路线必须用到整数性；
- 对 von Koch 的类比结果见 Broucke–Debruyne–Vindas 一类构造 [二手，凭记忆]。

---

## 8. 结论

### 8.1 本文证明的最强陈述（均不改进 $N\log^3N$）

1. **[证明]** 精确分解 $c=a(\gamma_1)a(\gamma_2)b(\tau)$；啁啾恒等式 (2.1) 对有限对称零点集精确成立（数值差 $\le2\times10^{-5}$）。实 Laplace 表示不可能（命题 2.2）。
2. **[证明·概要]** 匹配滤波：$v=\cot u$ 壳与和频壳一一对应，泄漏为 $O(V^{-A})$。取绝对值即 GS 的 $\mathcal E$。
3. **[证明]** 镜像公式（命题 4.1），以及秩为 1 的 Hessian、胞元分解（推论 4.2，概要）、包含关系 $\{S\text{ 大}\}\subsetneq\{\mathcal E\text{ 大}\}$（推论 4.3，概要）。
4. **[证明·概要]** 全局格点公式 $2\Re\kappa_T=\frac{\log2}{2\pi}\sin2\theta\log^2T$（命题 5.1，数值确认到 5%）。由此更正 LN §6.3：能量对齐格点在 $N=2x_0$ 处有害。½ℤ-AH 无害（§5.3）。
5. **[证明·概要，依赖 MSL]** 统计屏障（定理 5.2）。
6. **[启发式 + 数值]** 旋转匹配：$\bar\Omega=1+1/(\log(v/4\pi)-\gamma_E)$，没有可用的失配。真实零点的跨壳行为与独立壳不可区分。

### 8.2 有没有超出能量界的新机制？

**没有找到。** $Z_u^2$ 的带符号性是真实的：它丢掉了差频与非共振能量，实测比值为 0.03–0.14。但剩下的共振部分的大小由“镜像锁相”决定，而这件事：
- (a) RH 的统计推论看不到（定理 5.2）；
- (b) 线性与相位盲二次信息也看不到（§7）；
- (c) 它的算术等价物就是带通局部 Goldbach 平均，即目标本身。

### 8.3 精确缺口

> **引理 S₁（单壳镜像去锁相）[待证]。** RH 下，对 $e^{L^{2/3}}\le T\le N/L^2$，$|\kappa_T(N)|\le\varepsilon(T)\log^2T$，且 $\varepsilon(T)\to0$。等价地（推论 4.2），$\sqrt T$ 胞元乘积 $Y_I(pN)Y_J((1-p)N)$ 的相位在壳内不锁定在 $e^{3\pi i/4}$ 附近。

- S₁ 的 $\log^{-\theta}$ 版本对一切壳成立 ⇒ $S\ll NL^{3-\theta}$。
- S₁ 不受 von Koch 屏障约束（A2、MSL），也不受 ½ℤ-AH 约束，但受统计屏障约束：证明必须用到整数性。

### 8.4 下一步

1. **[待证，首选，纯理论] Beurling 检验。** 在 Beurling 广义素数框架中构造满足 RH 且零点（近似）实现 A2 型啁啾锁相的系统。
   - 若成功：严格证明“仅 RH + 解析结构”不够，必须用整数性。届时应把项目目标改为条件定理。
   - 若构造被 Beurling 系统的正性（$dN\ge0$、$d\Pi\ge0$）阻止：失败点就是要找的新输入。
2. **[待证] 双线性筛法在 $h=L^{2+\delta}$ 的推进。** 问题是：对带符号小波权 $\Phi_h$，能否把 $\sum_mg(N-m)\Phi_h(m)$ 的控制从 $h\lesssim L^2$ 推到 $h\le L^{2+\delta}$，并且保留 $\log^{-\theta}$ 增益？哪怕只覆盖最高的几个壳，也是第一个真正利用“$\Lambda$ 在素数上”的带符号结果。
3. **[数值，便宜] 高处零点检验。** 用 Odlyzko 高处零点表，在 $T\sim10^{20}$ 附近直接测胞元乘积相位 $\arg(Y_IY_J)$ 的分布，检验其在 $e^{3\pi i/4}$ 附近是否均匀。这是引理 S₁ 最直接的检验。本文 $T\le10^4$ 的数据显示完全均匀（§6）。

---

### 附：文件（`D:\MathSolving\BlueTriangleNew_followup\lemmaS\`）

| 文件 | 内容 |
|---|---|
| `lscommon.py` | 向量化复 $\log\Gamma$（已对照 mpmath，误差 $\le3\times10^{-11}$），$c$、$a(\gamma)$ |
| `s1_identity.py` → `s1_identity_out.txt` | 恒等式 (2.1) 的验证 |
| `s2_real_shells.py` → `s2_real_shells_out.txt` | 真实零点 $\le10^4$：和频分箱 + FFT 得 $\kappa_T(\ell)$；LI 对比；Khintchine 比；跨壳相位；数组 `s2_kappa.npy`、`s2_l.npy`、`s2_LIvar.npy` |
| `s3_zu.py` → `s3_zu_out.txt` | $Z(v)$ 网格：逐 $v$ 壳的带符号值 / 绝对值、瞬时频率 $\Omega$；独立高斯基线 |
| `s4_models.py` → `s4_models_out.txt`、`s4_msl_eps_out.txt` | 真实 / Poisson / 全局格点(θ) / MSL 型 / A2 / 滑移模型，$N=e^{60}$ |
