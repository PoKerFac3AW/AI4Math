# 镜像平均后的高频节省与长尺度消去

2026-12-13。承接 OddArc.md、MirrorTree.md 和用户指定聊天中的工作。
本文新证明有限平均后的核界及其解析后果。RH 短区间均方沿用
lane5/TruePersistence.md。涉及非中心主弧与短尺度异常集的最终拼接，
另外沿用 OddArc.md 的纸面估计。

## 1. 本轮实际得到的上界

设 X=2^J，L=log(2X)，X<=n<2X，h 为 1 至 X/2 的二次幂。
沿用 f(m)=Lambda(m)-1，正整数外补零，以及

\[
d_h(m)={1\over2X}\sum_{a,b\ge1}f(a)f(b)(1-|a+b-m|/h)_+,
\qquad
g_h(n)={1\over2h}\sum_{k=0}^{h-1}[d_h(n-k)-d_h(n+1+k)].
\]

MirrorTree.md 给出 S(n)/X=O(1)+sum_h g_h(n)。
这里先完成 k 的有限平均，得到下列新预算。

* 对每个 n，一致地控制频率 h||alpha||>=B 的贡献，其每层上界为
  O(L^2/B^2)。OddArc.md 对单个镜像差的对应上界为 O(L^2/B)。
* 将全部尺度相加，高频绝对总贡献至多 O(L^3/B^2)。取 B=sqrt(L)
  即进入目标总预算 O(L^2)。乘回 X 后为 O(XL^2)。
* 对每个 n，全部 h>=X exp(-L^(2/3)) 的完整 g_h 绝对总和为 O(L^2)。
  此项直接使用 RH 短区间均方，保留完整真实算术序列。

因此每个 n 尚需处理的区域可限制为

\[
  1\le h<Xe^{-L^{2/3}},\qquad
  L^{-1/2}<h\|\alpha\|<L^{1/2}.
  \tag{1}
\]

最后一个区域仍含尚未估定的带符号贡献。本文没有给出 S(n)=O(XL^2)
的完整证明。有限恒等式和几何尾和已通过 Lean；解析积分及 RH 代入为纸面证明。

## 2. 精确核及两端上界

取实权 w，使其在 1<=m<=3X 时为 1，在 m>=4X 时为 0，
在 [3X,4X] 使用固定光滑过渡，导数为 O(1/X)。记

\[
 P(\alpha)=\sum_m f(m)w(m)e(m\alpha),\quad
 D_h(\alpha)={\sin^2(\pi h\alpha)\over h\sin^2(\pi\alpha)}.
\]

上端截口不改变所需卷积，因为 n+2h<=3X。
直接对 k 求和，令 x=pi alpha，得到

\[
 {1\over2h}\sum_{k=0}^{h-1}
 [e(k\alpha)-e(-(k+1)\alpha)]
 =i e^{-ix}{\sin^2(hx)\over h\sin x}.
\]

于是 g_h 的精确核为

\[
 K_h(\alpha)=i e^{-i\pi\alpha}
 {\sin^4(\pi h\alpha)\over h^2\sin^3(\pi\alpha)},
 \qquad
 g_h(n)={1\over2X}\int_{-1/2}^{1/2}
 P(\alpha)^2 e(-n\alpha)K_h(\alpha)\,d\alpha.
 \tag{2}
\]

alpha=0 处取连续值 0。这个连续值亦等于原始有限和。
在 t=||alpha||>0 处，|sin(pi alpha)|>=2t。
用几何和模至多 h，以及 |z^h-1|<=h|z-1|，分别得到

\[
 |K_h(\alpha)|\le \pi h^2t,\qquad
 |K_h(\alpha)|\le {1\over8h^2t^3}.
 \tag{3}
\]

第二式多出的 (ht)^(-1) 就是实际节省的来源。
它来自保留 k 平均的符号。全过程使用原有矩形和帐篷权，没有更换待证三角和。

Lean 中令 z=e(alpha)，B=sum_{k<h}z^k，得到

\[
 {B\over h}\Big(\sum_{k<h}z^{-k}\Big)
 {1\over2h}\sum_{k<h}(z^k-z^{-k-1})
 ={z(z^h-1)^4\over2h^2(z^h)^2(z-1)^3}.
\]

OddAverage.fourth_power_kernel 检查该有限代数恒等式，使用非零参数 t
表示分母中的 h。代入正整数 h 后参数条件成立。z=1 单独由原有限和得零。

## 3. 谱质量输入与尾积分

这里只需以下非负测度估计，其中常数 C 与 X、y 无关。

\[
 d\mu(\alpha)={|P(\alpha)|^2\over2X}\,d\alpha,
 \qquad \mu\{\|\alpha\|\le y\}\le C L^2 y
 \quad(0<y\le1/2).
 \tag{4}
\]

说明 RH 代入。若 y>=1/X，取整数 m=max(1,floor(1/(2y)))。
在 ||alpha||<=y 上 D_m(alpha)>=c/y。
Parseval 将 int |P|^2 D_m 化为 m^(-1)sum_i |B_m(fw)(i)|^2。
RH 短区间均方给出 O(XL^2)。权 w 的处理使用离散分部求和。
主项的二范数为 O(sqrt(Xm)L)，差分项的系数和至多 O(m/X)，
每个长度 r<=m 的盒子的二范数至多 O(sqrt(Xr)L)。
因 m<=X，差分项亦在 O(sqrt(Xm)L) 内。

若 y<1/X，用 F(v)=sum_{a<=v} f(a) 及 Cramer 均方
sum_{v<=4X}F(v)^2=O(X^2)。离散分部求和中，
w(v)e(v alpha) 的差分为 O(1/X)，支撑长 O(X)，所以
|P(alpha)|<=O(X)*O(X^(-1/2))=O(sqrt(X))。
这给出更强的 mu([-y,y])=O(y)，补齐 (4) 的小频率端。

对任意可测 E，记 g_h(E;n) 为 (2) 在 E 上的积分。
这个记号允许 E 随 h、n 变化。由 (3)、(4)，对 0<lambda<=1，B>=1，

\[
 |g_h(E\cap\{ht\le\lambda\};n)|
 \le\pi h^2 {\lambda\over h}\mu\{t\le\lambda/h\}
 \ll L^2\lambda^2.\tag{5}
\]

超过半圆的上限按 1/2 截断，估计保持成立。
高频分成 r_j<=t<2r_j，r_j=2^j B/h。空壳直接去掉。
每个非空壳由 (3)、(4) 得

\[
 \int_{r_j\le t<2r_j}|K_h|\,d\mu
 \le{1\over8h^2r_j^3}\mu\{t<2r_j\}
 \ll {L^2\over B^2}4^{-j}.
\]

若 2r_j>1/2，使用总质量 O(L^2) 也满足同一上界。
几何级数相加即得

\[
 |g_h(E\cap\{ht\ge B\};n)|\ll L^2/B^2.\tag{6}
\]

有限几何和版本由 OddAverage.high_tail_budget 检查。
因为 J=O(L)，将 (5)、(6) 对所有 h 求绝对和，得到

\[
 \sum_h |g_h(E_h\cap\{ht\le\lambda\};n)|
 +\sum_h |g_h(E_h\cap\{ht\ge B\};n)|
 \ll L^3(\lambda^2+B^{-2}).\tag{7}
\]

lambda=L^(-1/2)、B=L^(1/2) 给出目标预算。
这里即使 E_h 取主弧补集，全部估计仍成立。

## 4. 最大尺度的完整贡献

对真实 f，RH 盒子均方与 Cauchy 给出

\[
 |d_h(m)|\ll(1+\log(4X/h))^2
 \quad(n-h<m\le n+h).
\]

故 |g_h(n)| 亦满足该界。对二次幂 h>=H，

\[
 \sum_{h\ge H}|g_h(n)|
 \ll (1+\log(4X/H))^3.\tag{8}
\]

取 H=X exp(-L^(2/3)) 得 O(L^2)。非二次幂门槛按首个不小于 H
的二次幂处理，只改变绝对常数。
这一项在所有中心成立，使用的是完整 g_h。

## 5. 与 OddArc 的拼接

本节明确继承 OddArc.md 的主弧估计和短尺度异常集估计。
对主弧采用该文的下端光滑截口，(2) 的替换误差每尺度为 O(L^(-13))。
式 (4) 对该截口仍成立，或将其与上端截口的盒子误差分开估计。

主弧上 t>=c/R，k 平均因子模至多 min(1,C R/h)。
对 OddArc 主弧绝对包络的证明追加这个因子，得到

\[
 |g_h(\mathfrak M;n)|\ll L\min(1,(R/h)^2).
 \tag{9}
\]

因此主弧的全部绝对和为 O(L^2)。式 (9) 需要该文对积分绝对包络的
估计，单凭已完成积分后的 |M_hk| 上界无法追加一个频率乘子。
该绝对包络正是 OddArc 第 4 节分子求和使用的量。

任取 0<beta<5/24 与 0<delta<5/24-beta，沿用 OddArc 第 1、5 节，
在至多 O_{beta,delta}(X^(1-delta)) 个中心以外，
sum_{h<=X^beta}|g_h(n)|=O_{beta,delta}(L^2)。
先移除这些完整短尺度与第 4 节的完整长尺度，
再对剩余尺度移除主弧及两尾，避免重复计算。
得到

\[
 S(n)=X\sum_{X^\beta<h<Xe^{-L^{2/3}}}
 g_h\big(\mathfrak M^c\cap
 \{L^{-1/2}<h\|\alpha\|<L^{1/2}\};n\big)
 +O_{\beta,\delta}(XL^2).\tag{10}
\]

例如 beta=1/6、delta=1/32 可沿用原文 theta=1/5。
式 (10) 的例外中心也仍享有第 3、4 节的确定性估计。
最终未估定的是 (10) 中的带符号和，以及例外中心上的完整短尺度。

## 6. 复核与来源

GitHub 检索通过本机 gh search repos、gh repo view 和 gh api 完成。

* Mathlib 的几何级数定理 geom_sum_eq、geom_sum_inv 实际用于本机证明。
  参考固定提交
  https://github.com/leanprover-community/mathlib4/blob/52aa05ef6593d24ba15f7b297b0d20ca83bafcc4/Mathlib/Algebra/Field/GeomSum.lean
* Google DeepMind 的 BochnerFejer.lean 用于核对有限几何和的归一化及
  fejer1D_le_of_dist_ge 的远端衰减做法。本轮使用其有限核视角，
  没有使用该文件的逼近结论，也没有导入 PaperLib。
  https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Fourier/BochnerFejer.lean

OddAverageVerified.out 记录本机 Lean 4.36 检查。五个打印的定理仅依赖
propext、Classical.choice、Quot.sound，无 sorry 或新增公理。
Lean 还通过 complex_kernel_high 核验了单位圆上的高频模界
8/(h^2 delta^3)，其中 delta<=|z-1|。代入 |e(alpha)-1|>=4||alpha||
就给出 (3) 的高频常数 1/8。
连续积分、低频模界、RH 输入、(8)--(10) 的数论拼接仍为本文纸面论证。

OddAverageCheck.py 使用真实 Lambda，X=1024、4096、16384，
逐一检查全部整数中心和全部二次幂尺度。FFT 网格长度为 16X，
有限卷积支撑不绕回被检查的系数。
另用每尺度 384 个非网格点检查公式和两侧包络。
重建误差最大 8.882e-16。高频数值记录展示实际规模，
渐近估计的依据是第 3 节的测度论证。

运行数值检查需 NumPy。本机使用 Codex 配套 Python，
通用 py 命令所指的 Python 3.14 没有安装 NumPy。
