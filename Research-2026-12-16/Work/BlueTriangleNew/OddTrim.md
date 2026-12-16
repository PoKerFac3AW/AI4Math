# 直接作用于原三角和的逐点删项与多格最大界

2026-12-13。普通 RH，纸面证明。沿用 OddAverage、OddPeakMax 的约定。
令 X 为充分大的二次幂，L=log(2X)，X<=n<2X，h=1,2,4,...,X/2。
定义 f=Lambda-1 于 [1,4X]，其他处为零，F 为前缀，T_h(j)=(1-|j|/h)_+。

    H_h=T_h*f,  E_h(q)=H_h(q)-H_h(q+1),
    C_h(p,n)=H_h(p) E_h(n-p)/4,  m=sqrt(X)L.

## 一、对每个中心删去每层最大的 m 个位置

对于每个 n 和每个 h，任意选取至多 m 个整数 p 组成 D_h(n)，则

    sum_h sum_{p in D_h(n)} |C_h(p,n)| << X L^2.                 (1)

选择允许依赖系数、中心和尺度，包括按模取最大值。原三角和满足

    S(n)=sum_h sum_{p not in D_h(n)} C_h(p,n) + O(X L^2).        (2)

这里直接作用于 S，完全保留位置上的符号；没有提取尖峰后的余项乘积。
式 (1) 也适用于固定常数倍 m 的位置，常数相应变化。p 是平滑后的卷积位置，
与原始素数对或 OddSieve 的双重和行指标不同。

### 核对精确系数

P_h=T_h/h，S 是 f*f 的前缀。由 P_{2h}=(2P_h+P_h(.+h)+P_h(.-h))/4，
以及 T_h 的二阶差为 (delta_{-h}-2delta_0+delta_h)/h，

    (P_h-P_{2h})*S(n) = ((H_h*H_h)(n)-(H_h*H_h)(n+1))/4
                      = sum_p C_h(p,n) = X g_h(n).

求和望远镜得到 S(n)-(P_X*S)(n)。因 S 的前缀为 F*F，Cramer 均方给出
在 0 到 3X 上 |F*F| << X^2，P_X 的总变差为 2/X，故根项 O(X)。
非零乘积只需 p,q=n-p 在 [-h,2X+h]。下文在实际支撑及所需整数格上计算。

### 短尺度的算术估计

令 W_h 为 [1,4X] 内任意至多 2h+2 个连续整数的 |f| 质量上确界。
总有 W_h << hL。h>=X^(1/4) 时 W_h << h：对素数用 Brun–Titchmarsh
区间筛，取长度 y=2h+2，z=sqrt y，得到素数个数 O(h/log h)，再乘 L。
对 k>=2 的幂，每个指数在区间内至多 1+(2h+2)^(1/k) 个整数底数；
O(L) 个指数及权重 L 的代价 O(sqrt h L^2)=O(h)。常数序列代价 O(h)。
跨越零点的区间先限制到正整数，再从 1 起扩大为上述长度。
由帐篷的斜率 |H_h|<=W_h，|E_h|<=W_h/h。故

    sum_{h<=m} sum_D |C_h| << m (X^(1/4)L^2 + m) << X L^2.

### 长尺度的局部平方估计

记 D_h^F(q)=F(q)-F(q-h)，ell_h=1+log(4X/h)。由 TruePersistence 第 1 节
的 RH 盒子均方及长尺度 Cramer 界，||D_h^F||_2 << sqrt(Xh) ell_h，
取所需指标至 4X，负指标为零。直接有

    H_h(q)=sum_{j=0}^{h-1} D_h^F(q+j)/h,
    E_h(q)=(D_h^F(q)-D_h^F(q+h))/h.

故 ||H_h||_infty << sqrt X ell_h，||E_h||_2 << sqrt(X/h) ell_h。
对 h>m 的选中位置先对 E_h 用 Cauchy，得到每层 << X ell_h^2 sqrt(m/h)。
按二次幂求和为 O(XL^2)，证明 (1)。此处只在稀疏位置付均方代价。

### 更强的逐点删项数

令 lambda_h=1+|log_2(h/m)|。式 (1),(2) 允许在每一层把 m 换成

    h<=m: max(m, X log^2(2h)/(h lambda_h^2)),
    h>m:  max(m, h/lambda_h^4).

非整数向下取整。短端先从 f 中去掉高次素数幂，记去掉的非负序列为 e，
H^e,E^e 为其对应量。Chebyshev 给出 ||e||_1 << sqrt X，故
||H^e||_1 << h sqrt X，||E^e||_1 << sqrt X。对 h<X^(1/4) 两个乘积因子
分别用 O(hL),O(L) 的平凡界，替换的全位置绝对误差每层 << h sqrt X L，
在该段总计 << X^(3/4)L。对 X^(1/4)<=h<=m 直接使用原 W_h << h。
这样短端有效的质量界统一为 O(hL/log(2h))，因为只留素数一次幂时可对所有
h>=2 使用区间筛，h=1 直接处理。故短端新增位置的成本逐层至多
O(X L^2/lambda_h^2)，长端由平方根估计也是此界。按层求和收敛。

例如 h 约 X^(1/3) 时允许删去约 X^(2/3) 个位置，h 约 X^(3/4) 时允许
删去约 X^(3/4)/L^4 个位置。以上都是对每个 n 同时成立的结论。

## 二、允许按贡献挑选整格的上界

将 p 轴分成 I_i=[ih,(i+1)h) 的整数格。定义 Z_h(n) 为任取至多 K_h 格，
将格内 |C_h| 全部相加的最大值。K_h>=1 为预定整数，可随尺度变化。则

    (sum_n Z_h(n)^2/X)^(1/2) << X ell_h^2 sqrt(K_h h/X).          (3)

证明：只留与 [-h,2X+h] 相交的格，定义 U_i=max_{I_i}|H_h|，
V_i=sum_{I_i}|E_h|，范围外设零。H_h 的正反盒公式和 Cauchy 给出
U_i^2 <= h^(-1) sum_{I_i union I_{i+1}} |D_h^F|^2，V_i^2 <= h sum_{I_i}|E_h|^2。
因此 sum U_i^2 + sum V_i^2 << X ell_h^2。最右所需下标至多 2X+3h<=4X。
若 n 属于 I_k，p 属于 I_i，则 n-p 位于 I_{k-i} 或 I_{k-i-1}。
先在所选格上用 Cauchy，再去掉选择限制，得到

    16 Z_h(n)^2 <= 2 K_h sum_i U_i^2 (V_{k-i}^2+V_{k-i-1}^2).

每个 k 至多 h 个 n。按 k 求和后两个平方和分离，即得 (3)。

取固定 0<=a<1，K_h=floor((X/h)^a)。令 Z=sum_h Z_h。
设 j=log_2(X/h)，(3) 的右边为 O(X(1+j)^2 2^(-(1-a)j/2))。
故 ||Z||_{RMS} <<_a X。逐点又有 Z_h << X ell_h^2（直接对 U,V 用 Cauchy）。
对 j<=k 用逐点和 O(X(1+k)^3)，j>k 用上述几何均方尾；取 k=floor(c t^(1/3))，
c 充分小，再用 Chebyshev，得到

    # {n : Z(n)>=tX}/X <<_a exp(-c_a t^(1/3)),  t>=1.           (4)

可进一步令 K_h=floor((X/h)/(1+j)^(6+epsilon))，允许为零。由 (3) 和
sum (1+j)^(-1-epsilon/2)<infty，仍有 ||Z||_{RMS} <<_epsilon X。
此时不沿用 (4) 的指数尾。所有计数结论只针对选中格的贡献。

## 三、对原问题的含义

在 (2) 中还可用 OddAverage 的完整尺度界删去 h>=X exp(-L^(2/3))，
用 LatestResults 的短尺度界删去 h<=L^2，先删完整层再删位置。
剩下是中间尺度删去最大 m 项之后的带符号和。若再使用 (4)，可在例外中心外
额外删去每层的 K_h 个整格。各项绝对预算覆盖相交选择，无需把位置删项和
Fourier 主弧投影交换。本稿没有控制全部剩余位置的带符号和。

GitHub：逐项核对 oddurs/lean-sieve 的区间筛陈述及其证明入口，固定版本：
https://github.com/oddurs/lean-sieve/blob/f6a5e583e48351c7ad4861a4d19a5dc951321464/Challenge/BrunTitchmarsh.lean
https://github.com/oddurs/lean-sieve/blob/f6a5e583e48351c7ad4861a4d19a5dc951321464/LeanSieve/BrunTitchmarsh.lean
输入为 2y/log z + 6z(1+log z)^3，本文只用 z=sqrt y 的后果。
本轮未导入该库。上述解析拼接未做 Lean 认证。
