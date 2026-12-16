# 硬截断镜像和的单点必要条件

接 literature_input/lemmaS_signed.md §4、lemmaN_anti_alignment.md 引理 R 和 VisibilityLag.md。纸面推导，未做形式化认证。这里 F 的第一参数是对数，与 MLF 一致。T 足够大，$L=\log T$。仅假设正频谱每个单位区间点数 $O(\log(2+t))$，允许重数。记
$$P_U(s)=\sum_{0<t\le U}e^{its},\qquad
F(s,U)=\int e^{-2|v|}|P_U(s+v)|^2dv.$$
定义 $\rho_t=1/2+it$ 以及带反向平移的正正频硬壳
$$K_T(s,d)=\sum_{T\le t+u<2T}
 \frac{\Gamma(\rho_t)\Gamma(\rho_u)}{\Gamma(2+i(t+u))}
 e^{i(t+u)s+i(t-u)d}.$$
和式始终取正 t,u。$K_T(\log N,0)$ 就是所要检验的单壳量。

## 1. 结果

令 $E_\pm=F(s\pm d,2T)+L^2$，$q_\pm=E_\pm/(TL^2)$。则对所有实 s,d 一致有
$$|K_T(s,d)|\ll L^2(q_+^{1/2}q_-^{1/6}+q_-^{1/2}q_+^{1/6}+T^{-1/2}).\tag{A}$$
特别地，对 $d=0$，
$$|K_T(s,0)|\ll L^2\left[\left(\frac{F(s,2T)}{TL^2}\right)^{2/3}+T^{-1/2}\right].\tag{B}$$
若 $|K_T(s,0)|\ge\eta L^2$ 且 $\eta\ge C T^{-1/2}$，则 $F(s,2T)\gg\eta^{3/2}TL^2$。这只用了一个高度一个中心的 F。反向推理仍缺少相位信息。对于 $d=h/T$、固定 h，两中心的 F 由积分定义至多相差因子 $e^{4|h|/T}$。

更细的分频段估计见 (F)。它给出两项应用。
- 在 MLF 固定范围形状因子下，对任意固定 $0<a<A$ 和 $aL\le s\le AL$，$|d|\le1$，有 $K_T(s,d)\ll_{a,A}L$。这涵盖该模型的中段硬壳。MSL 锁相反例所用 $s/L\to\infty$，落在此范围之外。
- 对真实 ζ 零点在 RH 下，$N\ge T$，$Q=N/T\le L$，$|d|\le1$，有 $|K_T(\log N,d)|\ll Q L$。特别地 $Q=o(L)$ 给 $o(L^2)$。此区间靠近最高频端，原稿 S₁ 要求的 $T\le N/(\log N)^2$ 仍待攻克。

## 2. 硬边界和乘子

原稿推论 4.2 的胞元 Taylor 误差作用于每个点对。内部发生抵消时，逐项相对误差不能直接提出成为胞元和的相对误差。这里先保留完整 Gamma 因子。

取光滑窗 $w_T$ 支撑于 $[T,2T]$，在 $[T+1,2T-1]$ 为 1，两端为固定宽度 1 的光滑阶跃。硬和与窗和相差 $O(T^{-1/2}L^2)$，因为边缘只有 $O(TL^2)$ 对，每项由 Stirling 至多 $CT^{-3/2}$。定义
$$a(t)=e^{\pi t/2}\Gamma(1/2+it)e^{-it\log T},\quad
m(v)=w_T(v)e^{-\pi v/2}e^{iv\log T}/\Gamma(2+iv).$$
于是 $a(t)a(u)m(t+u)$ 精确给出带窗 Gamma 比值。写 $m(v)=\int k(y)e^{iyv}dy$，有
$$|k(y)|\ll T^{-1},\qquad |k(y)|\ll T^{-3/2}(1+|y|)^{-2}\quad(|y|>4).\tag{C}$$
证明如下。用带导数的 Stirling 公式把相位写成 $v\log T-v\log v+v-yv$，常数相位并入振幅。去窗振幅的 j 阶导数为 $O_j(T^{-3/2-j})$。二阶相位导数为 $-1/v$，二阶 van der Corput 界乘以振幅的上确界加总变差给 $O(T^{-1})$。远区相位导数模至少 $|y|-\log2$，两次分部积分，窗的一、二阶导数的 L¹ 范数均为 O(1)，得到第二界。

令 $Z_I(v)=\sum_{t\in I}a(t)e^{itv}$。设 $H=[T/2,2T], B=(0,T/2), D=(0,2T]$。两个低频相加小于 T，故窗和精确为
$$\int k(y)[Z_H(s+d+y)Z_D(s-d+y)+Z_B(s+d+y)Z_H(s-d+y)]dy.\tag{D}$$
这是反向平移和镜像和的共同表示。乘积没有共轭。每个 Z 在任意单位窗的平方积分为 $O(TL^2)$，由光滑外包、Fourier 衰减和单位分箱即得。故 (D) 中 $|y|>4$ 的部分由 Cauchy–Schwarz 和 (C) 给 $O(T^{-1/2}L^2)$。

## 3. 局部转移

令 $I\subset[R,2R]$ 为任意区间，$R\ge2$，$2R\le U$ 或更一般 $I\subset(0,U]$，$U\ge R$。写 $\ell_R=\log(2R)$，$v_0=v+\log(R/T)$。则
$$\|Z_I(v+\cdot)\|_{L^2[-4,4]}
\ll \min\{\sqrt R\ell_R,\sqrt{F(v_0,U)}+\log(2U)\}.\tag{E}$$
第一项由单位分箱。第二项分两步。

**频段投影。** 对任意固定长度窗口中心 $v_0$，用固定光滑函数 $\chi$ 外包窗口，令 $f(y)=\chi(y)P_U(v_0+y)$。把 f 的连续 Fourier 变换正交投影到 I，逆变换后与 $\chi(y)\sum_{t\in I}e^{it(v_0+y)}$ 的差在每点均为 $O(\log(2U))$。单个 t 的误差由 $\widehat\chi$ 在距零至少 $\operatorname{dist}(t,\partial I)$ 处的绝对积分控制，逐单位段求和即可。投影本身的二范数由 Plancherel 至多 $C\sqrt{F(v_0,U)}$。

**去除线性平移后的乘子。** 取固定光滑 $\xi$ 支撑于 $(1/2,3)$，在 [1,2] 等于 1。作用于 $\sum_{t\in I}e^{it(v_0+y)}$ 的符号
$$b_R(t)=\xi(t/R)e^{\pi t/2}\Gamma(1/2+it)e^{-it\log R}$$
给出的正是 $Z_I(v+y)$。符号有界，故把输入截在 $|y|\le12$ 后可用上一步和 Plancherel。其逆变换核在 $|y|>7$ 为 $O_j(R^{1-j}|y|^{-j})$，因为缩放 $t=Rz$ 后相位为 $R(z\log z-z+yz)$，$|\log z+y|\gg |y|$，振幅各阶导数一致有界。输入在全线上至多 $O(R\ell_R)$，取 j=4 控制截去的尾部。这证明 (E)，区间两端可任取开闭。

## 4. 求和和应用

H 用两个可比段，D 或 B 用 $R=T,T/2,T/4,\ldots$ 分割，最后 $t<4$ 的有限项直接计算。由 (C)–(E)，令
$$A_R(v;U)=\min(\sqrt R\ell_R,\sqrt{F(v+\log(R/T),U)}+\log(2U)).$$
对每段自行选 $U_R\ge2R$，并写 $M(v)=1+\sum_{2\le R\le T}A_R(v;U_R)$，$J(v)=A_T(v;U_T)+A_{T/2}(v;U_{T/2})$，求和只取上列二进段。则
$$|K_T|\ll T^{-1}[J(s+d)M(s-d)+J(s-d)M(s+d)]+T^{-1/2}L^2.\tag{F}$$

统一取 $U_R=2T$。由正核定义 $F(v+\log(R/T),2T)\le(T/R)^2F(v,2T)$。所以 $J(s\pm d)\ll\sqrt{E_\pm}$。归一化后 M 的段和由
$$\sum_{r=1,1/2,\ldots}\min(\sqrt r,\sqrt q/r)\ll q^{1/6}$$
控制，在 $r=q^{1/3}$ 拆开为两段几何级数。常数项因 $q\ge1/T$ 可吸收。代回即 (A) 和 (B)。

对 MLF 模型，令 $\delta=\min(a/2,1/2)$。$R<T^{1-\delta}$ 的总成本 $O(T^{(1-\delta)/2}L)$。其余段取 $U_R=2R$，中心 $s\pm d+\log(R/T)$ 介于正的固定倍数 $\log R$ 和有限固定倍数 $\log R$ 之间，故 $F\ll R\log R$。几何求和给 $M,J\ll\sqrt{TL}$。

对真实 ζ 零点，使用 RH 下 Montgomery 的单位带公式，$U^{1/3}\le X\le U$ 时 $F(\log X,U)\ll U\log U$。取 $R\ge\sqrt T$，$U_R=4QR$，则 $X=e^{\pm d}QR$ 位于该区间，较小段用平凡界。故 $M,J\ll\sqrt{QTL}$，得所列结论。相同计算其实适用 $1\le Q\le T$，在 $Q>L$ 时改取平凡 $O(L^2)$ 更好。

## 5. 正性的使用边界

VisibilityLag.md 使用的是实信号的差频相关，负值依赖两个实因子异号。(D) 是复信号的双线性乘积。即使 d=0 也涉及 $Z^2$ 而非 $|Z|^2$。把所有 a 同乘 $i$ 会保持所有共轭能量并反转 (D) 的符号。这个代数检验只说明差频能量信息缺少整体相位，未构造新的 ζ 谱。上一轮的正性负相关论证无法直接替代 (D) 中的相位控制。

本稿提供的是必要条件和条件上界。单点 F 仍然是能量型输入。真正绕开能量障碍的下一步应在大 F 情形直接研究 (D) 的非共轭乘积。尤其，(B) 允许把研究限制在 $F(s,2T)\ge\eta^{3/2}TL^2/C$ 的情形，而其余情形已满足相应的单壳节省。

## 6. 大值窗口的计数及可复现检查

对任一长 L 的 s 窗口及其中间距至少 1 的点 $s_j$，
$$\sum_j F(s_j,2T)\ll TL^2$$
对真实 RH 谱成立。证明是用长 L 的非负光滑外包估计 $\int|P_{2T}|^2$。为说明所需的局部密度，取 $K(x)=(\sin(x/2)/(x/2))^2$。由 Montgomery 单位带对 F 积分，$\int_{-L}^L F(s,2T)ds\ll TL^2$，乘以三角权 $(1-|s|/L)_+$ 后展开即得
$\sum_{t,u\le2T}4K(L(t-u))/(4+(t-u)^2)\ll TL$。
它给出宽 $1/L$ 分箱计数的平方和 $\sum n_j^2\ll TL$。任意平移的长 L 光滑外包积分按箱距 d 求和，Fourier 衰减及 $\sum n_j n_{j+d}\le\sum n_j^2$ 给 $O(TL^2)$。把单位间隔中心的指数核相加，在窗口内有界，外侧指数下降，故求和界成立。这里采用单位带公式的标准上界 $F(s,2T)\ll T(L^2e^{-2|s|}+L)$。

由 (B) 得上述点中满足 $|K_T(s_j,0)|\ge\eta L^2$ 的点数 $\ll\eta^{-3/2}$（$\eta\ge CT^{-1/2}$）。因此每个固定 T 的大值中心可用这么多长 2 的区间覆盖。不同 T 的例外区间可以重叠，此计数没有自动排除同一 N 的多壳锁相。另有直接对 (D) 积分的方法可加强到 $O(1/\eta)$。具体地，令
$$W_I(v)=\int_{-4}^4|Z_I(v+y)|^2dy.$$
对 $I=H,B,D$，有 $\sum_j W_I(s_j)\ll TL^2$，因为重叠次数有界并且上述分箱证明允许带一致有界的复系数。对 (D) 内部用 Cauchy–Schwarz，再对 j 使用一次，得到 $\sum_j |K_T(s_j,0)|\ll L^2$，其中远区和边缘总成本 $O(L^3/\sqrt T)$。从而 $O(1/\eta)$ 个长 2 区间足够。

- 外部来源：[Baluyot、Goldston、Suriajaya、Turnage-Butterbaugh，Montgomery 单位带公式](https://arxiv.org/abs/2306.04799)。本文对真实谱使用 RH，将实部固定为 1/2。
- GitHub 参考 [FourierMultiplier/Basic.lean](https://github.com/vltanh/lean4-harmonic-analysis/blob/c48172c3b93fabe0ba1042d157e7dacee17d1972/HarmonicAnalysis/FourierMultiplier/Basic.lean) 的乘子定义。本稿以角频率写积分，采用的局部转移估计在第 3 节给出，未调用该仓库的定理。
- SharpMirrorCheck.py 使用包内真实零点，取 $N=T^2$，$d=h/T$。输出列依次为 T、h、点数、硬壳模、窗边差、Gamma 分解误差、有限 Fourier 重建误差。数值用单位宽余弦肩窗和周期 4T 的有限 Fourier 级数，测试分解、符号和截断，实现与连续积分的分析证明分开。运行需 NumPy。
