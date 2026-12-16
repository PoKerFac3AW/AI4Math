# 逐点反对称平方的端点互素筛

承接 MirrorTree.md §6，普通 RH 下的纸面推导。下面的筛选发生在**短区间端点**，不是把每个区间内的素数重新筛一次。对每个固定 n 一致，允许 n 依赖 X。

## 1. 结论

取 $X=2^J$，$X\le n<2X$，$L=\log(2X)$，$h=1,2,\ldots,X/2$ 只取二次幂，$0\le k<h$。仍记 $f=\Lambda-1$ 于正整数，其余补零，$B(i)=\sum_{r=0}^{h-1}f(i-r)$。定义
$$a=n-k+h-1,\quad b=n+k+h,\quad
w_i=\frac{B(i)(B(a-i)-B(b-i))}{2hX},\qquad 1\le i<b.$$
由上轮精确恒等式，$W=\sum_i w_i=d_h(n-k)-d_h(n+1+k)$，且 $Q=\mathcal Q_{\rm odd}(n)=\sum_{h,k} W^2/(4h)$。

令 $P_i$ 为 $i,a-i,b-i$ 三数中**非零数绝对值**的乘积。令
$$S_{hk}=\sum_{i,j:\ \gcd(P_i,P_j)\text{ 的素因子全在 }\{2,3\}}w_iw_j,\qquad
C_{hk}=\prod_{p\ge5}\left(1-\frac{\nu_p^2}{p^2}\right),\quad
\nu_p=\#\{0,a,b\}\pmod p.$$
这里 p 总取素数，$\nu_p$ 计不同剩余类。$0<c_*\le C_{hk}\le1$，因 $\nu_p\le3$。小素数 2、3 予以保留，避免局部密度为零。

**逐点结论。** 对每一固定 $\varepsilon>0$，
$$\boxed{\sum_{h,k}\frac1{4h}\left|W^2-\frac{S_{hk}}{C_{hk}}\right|
\ll_\varepsilon L^{5/2+\varepsilon}.}\tag{1}$$
还可在互素筛中额外排除任意集合 $\mathcal D_{hk}$，只须每一行 i 被排除的 j 至多 $\sqrt X/L^{5/2}$ 个。排除集合允许按 n,h,k 及实际数据任意选择，无需平移平均。特别可删 $|i-j|\le c\sqrt X/L^{5/2}$ 的窄带，或同等行预算的若干条带。

由 $||z|-W^2|\le|z-W^2|$，取任意 $0<\varepsilon<1/2$，有
$$ Q\ll L^3\quad\Longleftrightarrow\quad
\sum_{h,k}\frac{|S_{hk}^{\rm kept}|}{4h}\ll L^3.\tag{2}$$
右边可去局部密度分母，因为它一致有正下界。绝对值放在每个双重和**外**。右边推出真实 $|S(n)|\ll XL^2$。等价的是两个平方判据，点态三角和目标只使用充分方向。筛后的双重和仍待估计。

## 2. 所需的算术输入

令 $A=\min(L+h,L^2)$，所有序列在指标区间外补零。记 $\mathrm{TV}(w)=\sum_i|w_{i+1}-w_i|$。有
$$\|w\|_1\ll A,\quad \mathrm{TV}(w)\ll \sqrt{AL/h}=A\delta,\quad
\|w\|_\infty\ll\min(hL^2/X,L^4/h),\qquad \delta=\sqrt{L/(Ah)}\le1.\tag{3}$$

首先 $\sum_{1\le i\le4X} B(i)^2\ll XhA$。$L^2$ 分支见 lane5/TruePersistence.md §1 的 RH 短区间界。另一分支只需 $h\le L^2$。平方展开，零位移由 $\sum_{m\le4X}\Lambda(m)^2\ll XL$ 付 $O(XhL)$。其余位移 $1\le r<h$ 用
$$\sum_{m\le4X}\Lambda(m)\Lambda(m+r)\ll X\prod_{p\mid r,p>2}\left(1+\frac1{p-2}\right).\tag{4}$$
右侧乘积在 $r\le h$ 的总和 $O(h)$，直接展开除数并用 $\prod_{p>2}(1+1/(p(p-2)))<\infty$。每个位移至多 h 次，常数项亦只花 $O(Xh^2)$。

为明确 (4) 的一致性，给出初等 Selberg 上界筛推导。高次素数幂至多贡献 $O(\sqrt X L^3)$，奇 r 的素数对必含 2。偶 r 时取 $z=X^{1/20}$，筛 $p\le z$，$p\mid m(m+r)$ 的禁类数 $\omega_p$ 为 1 或 2。对平方自由 d 令 $g(d)=\prod_{p\mid d}\omega_p/p$，$u(d)=\prod_{p\mid d}\omega_p/(p-\omega_p)$，$G=\sum_{d\le z}\mu^2(d)u(d)$。在平方自由 $d\le z$ 取系数 $\lambda_d$，令
$$y_l=\sum_{l\mid d}\lambda_d g(d)=\mu(l)u(l)/G.$$
上三角反演给 $\lambda_1=1$，$|\lambda_d|\le1/g(d)\le d$。因 $1/g((d,e))=\sum_{l\mid(d,e)}1/u(l)$，筛平方主项为 $4X\sum_l y_l^2/u(l)=4X/G$。计数余项总量至多 $O(z^6)$，逐对用 $\omega([d,e])\le de$，其中 $\omega$ 乘法延拓。两素数之一不超过 z 的情形另付 $O(z)$。

取足够小的绝对常数 c，限制 G 只用 $p\le z^c$。按权 $u(d)$ 归一化全部这些素数的子集，$\mathbb E\log d=\sum_{p\le z^c}g(p)\log p\le 2\sum_{p\le z^c}\log p/p\le(\log z)/2$，最后用 Chebyshev 和分部求和。至少一半权在 $d\le z$。因此 $G\gg\prod_{p\le z^c}(1-g(p))^{-1}\gg L^2/\prod_{p\mid r,p>2}(1+1/(p-2))$。最后用 $(1-2/p)^{-1}\ge(1-1/p)^{-2}$ 对奇素数，截断 Euler 乘积支配调和和。给素数对加上权 $O(L^2)$ 即得 (4)。

现在对 $w_i$ 用 Cauchy 得第一界。对一阶差用乘积法则，$B(i+1)-B(i)=f(i+1)-f(i+1-h)$ 在所需范围的二范数 $O(\sqrt{XL})$。差分可在全整数上作，因为原乘积在范围外自然为零，涉及的非零指标最多 $4X+1$。得第二界。最后用 $|B(i)|\ll hL$ 及 RH 下 von Koch 界 $|B(i)|\ll\sqrt X L^2$ 得第三界。尤其 $\|w\|_\infty\le\mathrm{TV}(w)$。

## 3. 三个端点的联合筛

记 $R_d=\sum_{d\mid P_i}w_i$，$R_d^+=\sum_{d\mid P_i}|w_i|$。只取无 2、3 因子的平方自由 d，$\nu(d)=\prod_{p\mid d}\nu_p$。由 CRT 及每个等差类相对全体平均的误差至多总变差，
$$R_d=\frac{\nu(d)}d W+O(\nu(d)A\delta),\quad
R_d^+\ll A\nu(d)(1/d+\delta).\tag{5}$$
单类误差可按长度 d 的整数段逐段比较，误差总和不超过各段内变差之和。在 $i=a$ 处零因子被略掉，最多修正一项，其模受 (3) 控制。总变差论证对 $|w|$ 同样成立。

设 $z=(hL)^6$，先只筛 $5\le p\le z$。记这些素数的积为 M。有限 Möbius 展开恰为 $\sum_{d\mid M}\mu(d)R_d^2$。密度主项则为 $\sum_{d\mid M}\mu(d)(\nu(d)W/d)^2$。取 $D=1/\delta$。对 $d\le D$ 由 (5) 平方相减，误差总计
$$\ll A^2\delta\sum_{d\le D,\ d\mid M}\nu(d)^2/d\ll A^2\delta (hL)^\varepsilon.$$
同样密度主项的 $d>D$ 尾用 $1/d^2\le\delta/d$。这里及下文任意固定次幂的 $\log(2hL)$ 都可吸收到 $(hL)^\varepsilon$。

实际尾项的关键是只对一个因子用 (5)，另一个保留除数条件。令 $\omega_z(v)$ 计 $5\le p\le z$ 中整除 v 的不同素数。则
$$\sum_{d\mid M,d>D}|R_d|^2
\ll A\delta\sum_i|w_i|\sum_{d\mid(P_i,M)}\nu(d)
\le A\delta\sum_i |w_i|4^{\omega_z(P_i)}.\tag{6}$$

任取固定 $p_0>1$。由 $P_i$ 的三个因子、Hölder 以及每个非零绝对值至多重复两次，
$$\frac1X\sum_{1\le i<b}4^{p_0\omega_z(P_i)}
\ll_{p_0}(\log(2z))^{C(p_0)}.$$
确实每个单因子的 $4^{3p_0\omega_z(m)}$ 由除数展开求和，平均至多常数倍 $\prod_{p\le z}(1+(4^{3p_0}-1)/p)$，用 Mertens 素数倒数界。零因子改为 1。以 $|w|$ 为权再用 Hölder 及 (3)，得
$$\sum_i |w_i|4^{\omega_z(P_i)}
\ll_{p_0} A(hL^2/A)^{1/p_0}(\log(2z))^{C(p_0)}\ll_\varepsilon A(hL)^\varepsilon,$$
最后先取 $p_0>2/\varepsilon$ 再吸收对数。故 (6) 也在预算内。

对 $p>z$，只有 $p\le4X$ 能整除非零因子，每个 p 命中至多 $O(X/p)$ 个 i。用 (3) 的逐点界，未计共享大素因子的误差至多
$$\sum_{z<p\le4X}(R_p^+)^2\ll h^2 L^4/z.$$
密度尾花 $O(A^2/z)$。合计在每一 h,k 上有
$$|S_{hk}-C_{hk}W^2|\ll_\varepsilon A^{3/2}\sqrt{L/h}(hL)^\varepsilon + h^2L^4/z+A^2/z.\tag{7}$$

## 4. 尺度求和、稀疏删项和只保留一次素数

(7) 的主误差在 $h\le L$ 时至多 $O(L^2 h^{-1/2}(hL)^\varepsilon)$，在 $L<h\le L^2$ 时至多 $O(h\sqrt L(hL)^\varepsilon)$，在 $h>L^2$ 时至多 $O(L^{7/2}h^{-1/2}(hL)^\varepsilon)$。选内部指数 $0<\varepsilon'<\min(\varepsilon/4,1/4)$ 代替 ε，三段分别求二进几何和；两项大素数尾亦可直接求和。每层 k 的平均总权 1/4，所以得到 (1)。

每行最多删 R 项的绝对损失至多 $R\|w\|_1\|w\|_\infty$。由
$$\sum_h\min(hL^2/X,L^4/h)\ll L^3/\sqrt X$$
（在 $h=\sqrt X L$ 处分开），总损失 $\ll R L^5/\sqrt X$。选 $R\le\sqrt X/L^{5/2}$ 即可。若只要求误差 $O(L^3)$，可以放宽到 $R\le\sqrt X/L^2$。此处的行指标是盒子端点 i，尚未展开盒内的原始四元组。

**去除高次幂。** 写 $f^*(m)=1_{m\text{ 为素数}}\log m-1$ 于正整数，其他处为零。对同样的 w 定义 $w^*$，整个筛选、密度、删项规则均保持。对任意固定模至多 1 的两指标权，替换 $w_iw_j$ 为 $w_i^*w_j^*$ 的总误差（按上式先每层取绝对值，再平均 k、累加 h）为
$$O((1+\log L)^4).\tag{8}$$
证明：令 $E(i)=B_h(f-f^*)(i)$。由 Chebyshev，4X 以下高次素数幂的总权 $O(\sqrt X)$。长 h 的任意区间内，所有整数平方至多 $1+\sqrt h$ 个，所有三次及以上整数幂至多 $O(L(1+h^{1/3}))$ 个，按指数分别计数得到。因此
$$\sum_{1\le i\le4X}E(i)\ll h\sqrt X,\qquad
\|E\|_\infty\ll\min(\sqrt X,L^2\sqrt h),\quad
\frac{\|E\|_2}{\sqrt{Xh}}\ll\min(1,L(h/X)^{1/4})=:e_h.$$
令 $j=\log_2(X/h)$。由 RH 短区间界和 Cauchy，
$$\|w-w^*\|_1\ll (1+j)e_h,\quad
\|w\|_1+\|w^*\|_1\ll (1+j)^2.$$
故差的绝对代价至多 $C(1+j)^3\min(1,L2^{-j/4})$，在 $j=4\log_2 L$ 处分开得 (8)。如果筛选规则根据数据决定，须在比较的两边使用同一张已选的筛选表。局部密度倒数一致有界，不影响结论。

**直接回到三角和。** 令 $U_{hk}$ 是筛后再删薄集、再以 $w^*$ 替换的双重和。得
$$\left|Q-\sum_{h,k}\frac{|U_{hk}|}{4h C_{hk}}\right|\ll_\varepsilon L^{5/2+\varepsilon},$$
这里采用较窄行预算。由 MirrorTree.md §6，
$$\frac{|S(n)|}{X}\ll_\varepsilon 1+L^{7/4+\varepsilon}
+\sqrt{L\sum_{h,k}\frac{|U_{hk}|}{4h}}.\tag{9}$$
所以模型变换产生的误差在三角和层面已严格小于 $XL^2$。未知量是式 (9) 最后一项。筛选本身按正比例保留原平方量级，不可仅凭满足互素条件的对数较少就宣布节省。

## 5. 局限与复核

- 对任意筛后求和，所筛的是端点 i、a−i、b−i 与另一行的三个端点的交叉公共素因子。盒内仍逐项保留 $1_{m\text{ 素}}\log m-1$。筛选只用到正整数上的三个线性式、序列变差和模界，尚未利用盒内各素数的精细分布。不能把端点间的互素直接当成盒内素数间的独立性。
- GitHub 参考 [LeanSieve 的 Brun–Titchmarsh 文件](https://github.com/oddurs/lean-sieve/blob/f6a5e583e48351c7ad4861a4d19a5dc951321464/LeanSieve/BrunTitchmarsh.lean) 及其导入的 Selberg 筛路线。本文第 2 节另行给出两线性式的上界推导。OddSieve.lean 的两个独立有限代数恒等式分别核验有限加权筛的对角化与平方误差拆分。verify-OddSieve.ps1 和 OddSieveVerified.out 给出本机 Lean 检查。解析部分和算术代入仍在纸面层面。
- OddSieveCheck.py 用 Python 标准库。93 个小整数样本对照直接 gcd 枚举与 Möbius 平方展开；真实 Λ 测试为每个 X 选定 $n=X+\lfloor X/3\rfloor$，遍历全部 h,k。为便于复现，数值密度截在 p≤b，实际共享素因子检验是完整的。第一行整数测试累加三个不同中心。signed_sieve 是带符号归一化和，abs_error 是逐项误差绝对值的加权总和，negative_terms 是出现负数的次数。小样本的筛后量与原量差异明显，只用于检查恒等式和符号。
