# 非负密度的可见性下界 · 短平移与最大部分和

2026-12-13。接 VisibilityEndpoint.md 第二部分。以下是纸面推导。只在显式公式逐点生成连续模型密度的意义下谈正性。引用的统计为 MovingLatticeFormFactor.md（MLF）开头第 1 和第 3 条，强度须保留。

## 命题

正频率 t 的每个单位区间点数为 $O(\log(2+t))$。假定对各固定 $A\ge1$，$0\le s\le A\log U$ 一致有
$$F(s,U)=\sum_{t,u\le U}\frac{4e^{is(t-u)}}{4+(t-u)^2}
=\frac{U}{2\pi}[(\log U)^2 e^{-2s}+\min(s,\log U)](1+O_A(1/\log U)).$$
设谱无限，开启点 $Y_t$ 随 t 非降，大 t 时 $Y_t\ge t^b$，某固定 $b>0$。假定几乎处处
$$p(x)=1-1/x-x^{-1/2}\sum_{Y_t\le x}2\cos(t\log x)\ge0.$$
则对所有充分高的谱点
$$\boxed{Y_t\gg t\log t.}$$
不要求 p 有上界、局部高阶矩或特殊的线性指数和界。结合 VisibilityAstar.md 的纸面构造，此模型类的可行幂次下确界为 1，线性端点不可行。上界的存在性仍依赖 MLF 和 MirrorSignedLattice.md 的构造，下界独立于构造。

## 1. 固定频率上限的局部平移公式

写 $P_U(s)=\sum_{t\le U} e^{its}$，$B_U=2\Re P_U$，$L=\log T$。在 $\beta L\le s_0\le 2L$ 中取窗，$\beta>0$ 固定。对固定光滑紧支权 $w(s)=w_0(s-s_0)$，$U\asymp T$，
$$\int w|P_U|^2=\frac{U}{2\pi}\min(s_0,\log U)\int w+O_{w_0,\beta}(U).\tag{1}$$
确实 $F=e^{-2|\cdot|}*|P_U|^2$，把 $1-\partial_s^2/4$ 移至 w，使用 $\int w''=0$ 即得。误差对窗中心一致。下文对固定比例的有限多个 U 先令 T 趋于无穷。

对相邻或分离的两个互不相交频段，频率均在 $[0,2T]$，带权交叉内积为 $O_w(L^2)$，即使其中一项平移亦然。沿分界点两侧按单位分箱，用 $|\widehat w(v)|\ll_w(1+|v|)^{-4}$ 和 $\sum_{i,j\ge0}(1+i+j)^{-4}<\infty$。异号频率同理取分界点 0。因此频段 $(aT,dT]$ 的二次矩由 (1) 在两端相减得到，固定 $0\le a<d\le2$ 时主项是
$$(d-a)D\int w,\qquad D= T\min(s_0,L)/(2\pi),$$
误差 $o(TL)$。端点 0 对应空和。

对任意固定实 c，得到
$$\int w(s) B_T(s)B_T(s+c/T)ds=2D\int w\,\frac{\sin c}{c}+o(TL).\tag{2}$$
严格推法如下。对 $P_T(s+c/T)\overline{P_T(s)}$ 展开，按第一个频率的比例 $t/T$ 作分部积分。对任意 $0\le v\le1$ 定义
$$G_T(v)=D^{-1}\int w P_{vT}\overline{P_T}.$$
由交叉界和 (1)，$G_T(v)\to v\int w$（按窗中心一致）。且全区间有界。对小 $vT\le\sqrt T$，用单位分箱和 Fourier 衰减得内积 $O_w((1+\sqrt T)L^2)$，其余范围用 (1) 的同一推导，$s_0\le4\log(vT)$。于是将 $\int_0^1e^{icv}dG_T(v)$ 分部积分，支配收敛给极限 $\int w\int_0^1 e^{icv}dv$。这个步骤避免逐对取绝对值。取共轭相加，异号项按上述分界点估计。特别地 $c=3\pi/2$ 时系数为 $-2/(3\pi)$。

## 2. 处理移动的频率上限

取固定 $0<h<1/4$，$0<\epsilon<1/4$。令 $I=[s_0,s_0+h]$，$R=(1+\epsilon)T$。在 I 中有
$$\int_I\sup_{T\le u\le R}|P_u-P_T|^2\le C\epsilon hD+o_{h,\epsilon,\beta}(TL).\tag{3}$$
其中 C 与 h、ε 无关。这一点让后面可以先选 ε 再选 h。

取光滑 $0\le\chi\le1$ 在 I 上为 1，支撑于同心长 2h 的区间，以中心为原点将 $f=\chi(P_R-P_T)$ 延为 $2\pi$ 周期函数。由 (1) 和频段相减，$\|f\|_2^2\le2h\epsilon D+o(TL)$。用圆周上 Carleson–Hunt 的强型最大不等式
$$\|\sup_{n\ge0}|S_nf|\|_2\le C_0\|f\|_2,$$
其中 $S_n$ 取整数 Fourier 模式 $|k|\le n$。此处需要最大不等式的定量版。

核对实频率与整数截断的区别。单项 $\chi e^{its}$ 的第 k 个系数模 $\ll_h(1+|t-k|)^{-4}$。取 $n=\lfloor u\rfloor$，若 $t\le u$ 估计丢掉的系数，若 $t>u$ 估计保留的系数，各自之和均 $\ll_h(1+|t-u|)^{-3}$（距离小于 2 时用常数）。因此在 I 上 $S_nf$ 与 $P_u-P_T$ 相差至多 $O_h(L)$，对所有 u 一致。平方积分后此误差可吸收，得到 (3)。没有把非整数频率视为正交系。

## 3. 非负性排除慢增长窗口中的过早开启

令 $T(s)=\max\{t:Y_t\le e^s\}$。在充分大的 s 有定义，且 $T(s)\le e^{s/b}$。若
$$T=T(s_0),\qquad T(s_0+h)\le(1+\epsilon)T,$$
则 I 内的已开启和为 $H(s)=B_{T(s)}(s)$。由 (3) 得 $\|H-B_T\|_{L^2(I)}^2\le C_1\epsilon hD+o(TL)$。取固定形状光滑权 $0\le w\le1$，支撑于 I 中间一半，$\int w=c_0h>0$。写 $r=3\pi/(2T)$，充分大时权支撑和平移后均落在 I 内。由 (1) 加外包光滑权得 $\int_I B_T^2\le C_2hD+o(TL)$，常数独立于 h。Cauchy–Schwarz 与 (2) 给
$$\int wH(s)H(s+r)ds\le -\frac{4c_0}{3\pi}hD+C_3\sqrt\epsilon hD+o(TL).$$
先固定充分小 ε，使右侧至多 $-c_1 hD$。这里与下文均在固定 h 后令 T 充分大。正性给 $H(s)\le e^{s/2}$，因而 $\|H_+\|_{L^2(I)}\le\sqrt h e^{(s_0+h)/2}$。乘积的负贡献只能来自异号项。再用 $\|H\|_{L^2(I)}\ll\sqrt{hD}$，得
$$c_1 hD\le 2\|H_+\|_2\|H\|_2\ll h\sqrt{e^{s_0}D}.$$
故 $e^{s_0}\gg D\gg_\beta T\log T$。这一步只用一侧界。

## 4. 从慢增长窗口回推至每个开启点

取 $\beta=\min(b,1)/2$。上一步固定 ε 后，选 h 满足
$$0<h<\min(1/4,\min(b,1)\log(1+\epsilon)/2).$$
对任一大谱点 t，从 $s=\log Y_t$ 开始。如 $s>2\log T(s)$，结论立即成立。否则每当 $T(s+h)>(1+\epsilon)T(s)$ 就前进 h。此时 $s\le2\log T(s)$ 保持，$e^s/(T(s)\log T(s))$ 单调下降，且 $s\ge b\log T(s)$。这一过程必在有限步停止，否则 T 的几何增长超过 $e^{s/b}$。停止窗口适用第 3 节，故初始比值也有正下界。由 $T(\log Y_t)\ge t$ 得命题。

同一证明允许有限个例外开启次序。若一般非单调，(3) 只控制连续频率前缀，不能自动用于任意子集。上一份文稿的累计公式重写没有逐点正性保证，且开启点可以低于任何正幂，因此与此处结论相容。


## 5. 允许开启次序局部打乱

仍令 T(s) 为最高已开频率。若对某固定整数 m，所有充分大的 s 均满足以下条件，则同一下界成立。

1. 截至 T(s) 尚未开启的谱点位于 $[(1-\eta(s))T(s),T(s)]$，其中 $\eta(s)\to0$。
2. 这些缺口是至多 m 个频率区间与谱的交。

在第 3 节的慢增长窗口内，充分大时所有缺口都落在 $[(1-\epsilon)T,(1+\epsilon)T]$。任意一个区间和是两个前缀和之差。把 (3) 的下端改成 $(1-2\epsilon)T$，上端仍取 $(1+\epsilon)T$，用同一证明。于是 $\|H-B_T\|_2^2\le C(m+1)^2\epsilon hD+o(TL)$，ε 按 m 选小即可。第 4 节只用最高已开频率随 s 不减，仍适用。

## 6. 来源、适用性和检查

- 用户文献包共 9 份。beurling_test.md 与上一包同名笔记 SHA256 一致。lemmaN_anti_alignment.md §3.1、§6 的频段正交和 lemmaS_signed.md §4 的带符号视角启发了这里的短平移。本文的差频平移不等于三角和中的镜像反射。lemmaM2_second_moment.md §6 讨论的跨层能量障碍在这里通过限定固定窗口和薄频带处理，没有得到真实 ζ 的跨层矩估计。ah_criterion.md 讨论的 AH 反饱和条件也未被采用。尤其 MLF 的形状因子输入已经强烈限制尖峰，不能直接从 RH 代入。
- [Carleson 项目，固定版本](https://github.com/fpvandoorn/carleson/blob/3778cdb71233370b1f651dbb138ce27e058be476/Carleson/Classical/CarlesonHunt.lean) 用于核对圆周归一化和部分和定义。其文件末尾给出几乎处处收敛。这里真正调用的是经典 Carleson–Hunt 强型最大不等式，见 [Freiburg 讲义](https://home.mathematik.uni-freiburg.de/mathphys/lehre/WS26/topics_mathphys/skript.pdf) 与 [Aistleitner 文中对最大部分和的应用](https://www.stat.tugraz.at/philipp_volume/aistleitner.pdf)。本稿没有做 Lean 编译。
- VisibilityLagCheck.py 依赖 NumPy 和原始 bcommon、零点表。在 $s_0=\log T$、窗长 0.16、权为六次正弦的窗口测试，平移量为 $3\pi/(2T)$。输出先列冻结和的加权平移相关除以加权平方范数，再列移动上限 $e^s$ 的相对均方根差和正部能量比例。这里使用有限真实零点，未假定其满足本文全套模型条件。正弦权的零延拓有足够阶导数用于 (1)–(2)。两种网格只检查数值稳定性。
