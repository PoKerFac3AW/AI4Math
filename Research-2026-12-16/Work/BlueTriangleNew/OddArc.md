# 真实 Λ 的反对称项：主弧逐点节省与短尺度异常集

承接 OddSieve.md、MirrorTree.md。2026-12-13，纸面推导。目标是估计一整段真实贡献。除普通 RH 外，使用文末列出的经典定理和项目的 RH 短区间估计。没有施加 GRH、强对关联或素数对渐近假设。

## 1. 已得到的估计

令 $X=2^J$，$L=\log(2X)$，整数 $X\le n<2X$。沿用 $f(m)=\Lambda(m)-1$（正整数外为 0），$h\le X/2$ 为二次幂，$0\le k<h$。设
$$d_h(m)=\frac1{2X}\sum_{a,b\ge1} f(a)f(b)(1-|a+b-m|/h)_+,\quad
W_{hk}(n)=d_h(n-k)-d_h(n+1+k).$$
这是上一轮筛选前的真实镜像差。记 $Q_{\le H}=\sum_{h\le H}(4h)^{-1}\sum_k |W_{hk}|^2$，$g_h=(2h)^{-1}\sum_k W_{hk}$。

取固定 $0<\theta<5/24$，$R=X^\theta$。用下文指定的光滑截口分出非中心有理主弧项 M 和其余项 U。则有

1. **每个中心、每个尺度**，$|M_{hk}(n)|\ll_\theta L\min(1,R/h)$，所以主弧部分的全尺度平方和 $\ll L^3$。直接对振幅使用 RH 短区间上界对应 $O(L^2)$ 每项、$O(L^5)$ 全尺度平方预算，此处分别省一和两个对数因子。关键是混合导子与分子求和，下文未假定同号叠加会消失。
2. **完整短尺度**，$1\le H\le X/2$ 时
$$\frac1X\sum_{X\le n<2X}\sum_{h\le H}\frac1{4h}\sum_k|U_{hk}(n)|^2
\ll_\theta H X^{-\theta} L^{10}.\tag{1}$$
因此任取 $0<\beta<5/24$，$H=X^\beta$，有
$$\boxed{\frac1X\sum_n Q_{\le H}(n)\ll_\beta L^3.}\tag{2}$$
对任意 $0<\delta<5/24-\beta$，除了 $O_{\beta,\delta}(X^{1-\delta})$ 个整数，**同时**有
$$ Q_{\le H}(n)\ll L^3,\qquad
 \sum_{h\le H}|g_h(n)|\ll L^2.\tag{3}$$
由 OddSieve.md 的 (1)、(8)，筛后判据在同样的短尺度上也满足 (2)、(3) 的平方预算，包括上轮给定行宽的删项。向筛后转移只用逐项绝对误差的总和。无须对筛后的双重和作 Fourier 正交假设。
3. 一个方便的数字版本是 $H=X^{1/6}$，$\delta=1/32$，取 $\theta=1/5$ 即可。此时最多 $O(X^{31/32})$ 个例外。结论还给出任意长 $\ge X^{1-\delta/2}$ 的子区间中例外比例 $O(X^{-\delta/2})$。

这些结论不控制例外中心上的完整小弧贡献，也未估定 $h>X^\beta$ 的全部贡献。

## 2. 真三角和的截口与 Fourier 核

取 $Y=X/L^{32}$，平滑权 $0\le w\le1$ 在 $[2Y,3X]$ 为 1，支撑于 $[Y,4X]$，两端分别用固定轮廓按 Y、X 缩放。令 $P(\alpha)=\sum_m f(m)w(m)e(m\alpha)$，$e(t)=\exp(2\pi it)$。上端截口不影响算式，因为所有相关两数之和小于等于 $n+2h\le3X$。

记 $B_h v(i)=\sum_{0\le j<h}v(i-j)$。由 lane5/TruePersistence.md §1 的 RH 短区间界与 Cramér 前缀均方，对光滑截口有
$$\sum_i |B_h(fw)(i)|^2\ll Xh L^2.$$
具体地，长度 h 的盒子与任意固定前缀 $[1,V]$ 相交，完整盒用 RH 界，右端跨 V 的至多 h 个盒用 von Koch 的 $O(\sqrt V L^2)$ 会多出对数。为避免此损失，对上端平滑过渡直接用
$$ B_h(fw)(i)=w(i)B_h f(i)+\sum_{r=1}^{h-1}(w(i-r)-w(i-r+1)) B_{h-r} f(i-r)$$
其中第一项及差分展开可逐项核对。对只有上端过渡的权，差分 $O(1/X)$，Minkowski 给出所需界。下端误差单独处理如下。

下端删去的序列 v 是 f 乘支撑在 $[1,2Y]$ 的有界变差权。当 $h\le Y$，用上述前缀分解，完整盒和跨端盒共得 $\|B_h v\|_2^2\ll Yh L^4$；当 $h>Y$，至多 $3h$ 个盒，每个 $O(\sqrt Y L^2)$。由镜像卷积和 Cauchy，$d_h$ 的替换误差 $\ll\sqrt{Y/X}L^3+(Y/X)L^4\ll L^{-13}$。此处对未截口的 f 只取镜像卷积实际用到的有限指标。

设
$$D_h(\alpha)=h^{-1}|\sum_{0\le j<h}e(j\alpha)|^2\le\min(h,1/(4h\|\alpha\|^2)).$$
有 $W_{hk}=M_{hk}+U_{hk}+O(L^{-13})$，其中 M,U 分别在主弧和补集上积分同一表达式
$$\frac{1}{2X}P(\alpha)^2 D_h(\alpha)e(-n\alpha)
 [e(k\alpha)-e(-(k+1)\alpha)]\,d\alpha.\tag{4}$$
主弧取所有 $2\le q\le R,1\le a<q,(a,q)=1$ 的 $|\alpha-a/q|\le2R/(qX)$。补集包括原点弧。定义在 $[0,1]$ 上，两半对称。

## 3. 原始特征标的聚合界

沿 ActualPrimeMajorArcs.md §1 的显式公式，写
$$f_r=X^{-1}\sum_{\chi\bmod r}^{*}\bigg\|\sum_m\Lambda(m)\chi(m)w(m)e(um/X)\bigg\|_{L^2(|u|\le2R/r)}.$$
这里的 $f_r$ 是非负实数。需要
$$\sum_{r\le R}f_r\ll_\theta1.\tag{5}$$
补充原项目的导子高度分组，使这里能取 $\theta<5/24$。固定 $\theta<\theta'<5/24$，$Q=X^{\theta'}$。光滑显式公式保留高度 $|\gamma|\le Q/r$ 的非平凡零点。每个零点贡献为 $X^\rho\int w(Xt)t^{\rho-1}e(ut)dt$ 的负值。对 u 用 Plancherel，实部至少 0.8 的零点代价 $O(X^{\Re\rho})$，其余至多多固定次幂 L。极点只在导子 1 出现，代价 $O(X)$。

截尾细节：Mellin 反演由 2 移到 $-1/2$，按单位条内 $O(\log(r(2+|t|)))$ 的零点数选择避开零点的水平线。左线用函数方程和 $3/2$ 的绝对收敛；对 $|t|\le C(1+R/r)$ 直接估积分，其外对 $\log x$ 反复分部积分。每个特征标左线误差 $O(X^{-1/2}L^C(1+R/r))$，原点留数至多对数幂。被截的高零点因 $Q/R$ 为固定正幂，非驻相估计可任意幂小。共至多 $O(R^2)$ 个特征标，转 u 二范数至多多 $O(\sqrt R)$，归一后合计 $o(1)$。

对实部 $\ge0.8$，把导子分为固定个 $Q^{(i-1)/K}<r\le Q^{i/K}$ 段（第一段包括 1），高度放到 $Q^{1-(i-1)/K}$。Jutila 1977 第 46 页定理 1 式 (1.8) 给出总计数 $\ll_\epsilon Q^{(4+\epsilon)(1-\sigma)}$，因为每段的模数上限平方乘高度上限至多 $Q^{2+1/K}$。取足够大的固定 K。按距 1 每 $1/L$ 分层求和 $X^{\Re\rho-1}$，因 $(4+\epsilon)\theta'<1$，是收敛几何级数，包括潜在例外零点。

对 $1/2\le\sigma\le0.8$，同样分组，用经典 $12/5+\epsilon$ 总零密度界，得计数 $\ll_\epsilon L^C Q^{(24/5+\epsilon)(1-\sigma)}$。由 $(24/5+\epsilon)\theta'<1$ 且 $1-\sigma\ge1/5$，即使带固定对数幂仍有幂次节省。实部小于 1/2 时平凡计数 $O(Q^2 L)$ 已够。这证明 (5)。

## 4. 每层少一个对数的关键

写 $\alpha=a/q+u/X$，先考虑 $a\le q/2$。按 ActualPrimeMajorArcs.md §3 的原始特征标展开，去掉不与 q 互素的素数幂及替换诱导特征标，每点误差 $O(R L^2)$。原因是每次只涉及整除 q 的素数的幂，背景项由几何和及有界变差估计为 $O(q)$。诱导 Gauss 系数至多 $\sqrt r/\phi(q)$，且非零要求 $r\mid q,(q/r,r)=1$。由 (5) 和加权 Cauchy，主项的 u 二范数平方至多
$$\frac{CX^2}{\phi(q)^2}\sum_{r\mid q,(q/r,r)=1}r f_r.$$
误差平方在 (4) 的绝对预算中只花 $O(R^2 L^4/X)$，因 $\int D_h=1$。对 $h>R$ 还可用主弧上 $\|\alpha\|\gg1/R$ 得额外 $O(R/h)$。

令 $A(q,h)=\sum_{1\le a\le q/2,(a,q)=1}\min(h,q^2/(ha^2))$，它控制主弧的分子求和。粗界为 $A(q,h)\ll q\min(1,q/h)$，由在 $a=q/h$ 处分段即得。故待估的量为
$$\sum_{r\le R} f_r\left(\frac r{\phi(r)}\right)^2
\sum_{l\le R/r,(l,r)=1}\frac{l}{\phi(l)^2}\frac{A(rl,h)}{rl}.\tag{6}$$
统一去掉互素性会损失额外的慢增长因子，下面把它也消掉。

当 $q/h\ge\exp(\sqrt L)$，有 $A(q,h)\ll q\phi(r)/r$。只保留 r 的素因子中 $p\le L^{1/4}$ 的限制，容斥误差至多 $2^{L^{1/4}}$。较大素因子的倒数和一致有界：到 L 的部分用 Mertens，两者之间的对数比固定，超过 L 的部分用 r 的素因子数 $O(L)$。因此任意 $B\ge\exp(\sqrt L)$ 均有 $\#\{a\le B:(a,r)=1\}\ll B\phi(r)/r$。以 $B=q/h$ 起作二进分段得结论。又有
$$\sum_{l\le R/r,(l,r)=1} l/\phi(l)^2\ll L\phi(r)/r$$
由逐素数上界 $1+p^2/(p-1)^3=(1-1/p)^{-1}(1+O(1/p^2))$ 及 Mertens。两个因子抵消 (6) 的导子损失。

当 $1\le q/h<\exp(\sqrt L)$，只有 $O(1+\sqrt L)$ 个二进 l 段，每段 $\sum l/\phi(l)^2\ll1$。这是因为 $(l/\phi(l))^2=\sum_{d\mid l}c_d$，$c_d$ 支撑于平方自由数，乘法且 $c_p=(1-1/p)^{-2}-1=O(1/p)$，故 $\sum c_d/d<\infty$。在 $q<h$ 区间用额外权 $q/h$ 求几何和，至多 $O(\min(1,R/h))$。这两处乘以 $(r/\phi(r))^2\ll(1+\log L)^2$ 后仍为 $O(L\min(1,R/h))$。由 (5) 完成主弧估计。

准确说，节省来自每尺度 Fejér 核的分子求和及导子平均。这里只对反对称相位差用了绝对值上界 2，相同的节省也适用于单个帐篷项。没有把它归功于尚未证明的小弧相位抵消。

## 5. 其余弧的完整平方预算

在原点弧 $\|\alpha\|\le2R/X$ 上，RH、von Koch 及分部求和给 $|P|\ll\sqrt X(1+R)L^2$。其余补集用 Dirichlet 逼近，分母 $R<q\le X/R$ 且误差至多 $1/q^2$。Vaughan 的经典素数指数和上界加有界变差，给
$$\sup_{\rm 补集}|P|\ll (X/\sqrt R+X^{4/5})L^4\ll X L^4/\sqrt R.$$
因为 $\theta<1/3$，原点弧亦满足此界。此处只将全部非中心有理主弧一次剥去。

(4) 中 n 只在指数因子出现，故对所有整数 n 作 Bessel，注意 $D_h^2\le h D_h$：
$$\frac1X\sum_{X\le n<2X}|U_{hk}(n)|^2
\ll\frac{\sup_{\rm 补集}|P|^2}{X^3}
 h\int_0^1 |P|^2D_h
\ll h L^{10}/R.$$
最后的积分等于 $h^{-1}\sum_i|B_h(fw)(i)|^2\ll XL^2$。每个 h 对 k 的总权 1/4，二进 h 之和至多 2H，得 (1)。对 $H=X^\beta$ 选 $\beta+\delta<\theta<5/24$，Markov 排除小弧平方预算超过 1 的 n，数量 $O(X^{1+\beta-\theta} L^{10})=O(X^{1-\delta})$。其余 n 的完整平方量由主弧和截口界得 (3)，并由 $|g_h|^2\le\sum_k|W_{hk}|^2/(4h)$ 得出所写绝对和。

## 6. 核对、文献与边界

- 经典输入：[Jutila，On Linnik's constant，定理 1 (1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974)，[Koukoulopoulos，第二页式 (1.2) 后的经典总零密度界说明](https://arxiv.org/pdf/1405.6592)。取 $5/24$ 的来源是 $2\cdot12/5$ 的倒数。Vaughan 估计、显式公式和诱导特征标步骤参见项目 ActualPrimeMajorArcs.md。本文把导子和高度联动，且分子和使用单个尺度的平方核。
- GitHub 方法背景：[FourierMultiplier/Basic.lean](https://github.com/vltanh/lean4-harmonic-analysis/blob/c48172c3b93fabe0ba1042d157e7dacee17d1972/HarmonicAnalysis/FourierMultiplier/Basic.lean)。上面的数论推导独立于仓库，并未被 Lean 认证。
- OddArcCheck.py 使用 NumPy，真实 Λ 到 3X。有限测试直接取硬截口、16X 等距 FFT 网格，检验 (4) 中的反向平移相位、主弧和补集重建以及离散 Parseval。R 取 $\lfloor X^{1/5}\rfloor$。网格版本只检查代数，不用来估计连续弧极限或定理常数。
- 总三角和仍未取得全体整数上的对数节省。例外集估计只针对短尺度，和上轮涵盖全部尺度、阈值更高的指数尾界互有侧重。原项目已有的主弧总预算和平均短帐篷结论也不能自动给出每个 k 上的 (4) 主弧界。

## 7. 对所有 n 的额外相位节省

这里可以实际用到反对称相位，而非只取其模至多 2。对 $0<y\le1/2$ 有
$$\int_{\|\alpha\|\le y}|P(\alpha)|^2d\alpha\ll X y L^2.$$
当 $y\ge1/X$，取 $m=\max(1,\lfloor1/(2y)\rfloor)$，在此段 $D_m\gg1/y$，用第 2 节盒子界（同样适用于任意整数 m）。更小 y 用 RH 的部分和均方会有端点问题，这里直接用光滑权：对 $|\alpha|\le1/X$，将求和分部写成前缀误差乘光滑权之差。上端导数和指数振荡给 $O(1/X)$，下端给 $O(1/Y)$ 且支撑于 $[Y,2Y]$，用两区间各自的 Cramér 均方及 Cauchy 得 $P\ll\sqrt X$。

对任意频率子集 $E$，用 $W(E)$ 记 (4) 在该集合的积分。令 $0<\lambda\le1\le B$，由
$$|e(k\alpha)-e(-(k+1)\alpha)|\le 2\pi(2k+1)\|\alpha\|$$
得到一致估计
$$\begin{aligned}
|W(E\cap\{h\|\alpha\|\le\lambda\})|
 &\ll L^2\lambda^2(2k+1)/h,\\
|W(E\cap\{h\|\alpha\|\ge B\})| &\ll L^2/B .
\end{aligned}$$
第一式直接用 $D_h\le h$ 与上面的小区间积分，第二式在 $h\|\alpha\|\asymp 2^j B$ 逐段用 $D_h\ll h/(2^j B)^2$ 后求和。单个非差分帐篷在低端同一论证只给 $L^2\lambda$，多出的 λ 源于相位相减。

**全尺度后果。** 对每个 n，取 $\lambda=L^{-1/2}, B=L$。低、高两尾各至多 $O(L)$ 每项，合计平方预算 $O(L^3)$，对三角和绝对累加成本 $O(XL^2)$。因此非中心主弧及两尾三者的并集已经在目标内，先切主弧再取其余两尾即可避免重叠。更具体地，所有尺度上仍需处理的频率局限于
$$L^{-1/2}<h\|\alpha\|<L,\qquad \alpha\text{ 在非中心有理主弧之外}.$$
固定非零频率最多出现在 $O(1+\log L)$ 个这样的尺度内。这里没有断言各尺度的不同频率之间独立。

**短尺度的另一种统一估计。** 对 $h\le H$，所有 $\|\alpha\|\le1/H$ 的频率合计，逐项成本 $O(L^2(h/H)^2)$，按 h 求和是 $O(L^2)$，所以这部分对每个 n 都只花 $O(X L^2)$。在 $h\le H/L^{1/4}$ 的范围，上述频率的平方预算也只有 $O(L^3)$。
