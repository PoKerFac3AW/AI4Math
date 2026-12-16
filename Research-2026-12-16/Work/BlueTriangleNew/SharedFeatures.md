# 从尖锐 Goldbach 三角和到共享频率与无重复编号的模关系

2026-12-13。纸面推导，基础输入为普通 RH 下的短区间均方和 Cramér 前缀均方。未作 Lean 验证或首创性判断。

## 1. 原始三角和的统一逼近

X 为充分大的二次幂，M=8X，L=log(2X)，f(n)=Lambda(n)-1（n>=1，其他为零），F 为其前缀。S(n)=sum_{a+b<=n} f(a)f(b)。

在所有 0<=n<=X 上，同一组 m 个频率 k_j mod M、四分之一圈标记 b_j mod 4 和一个非负实数 W 即可给出
    S(n)= W/m sum_{j<=m} cos(2 pi k_j n/M + pi b_j/2) + O(X L³ sqrt(L/m))。    (1)
W << X L³，不随 n 变化。m=ceil(L^5) 时全段误差 O(X L)，m=ceil(L³) 时 O(X L²)。可由下述独立采样以至少 1-X^(-3) 的概率实现。这里是存在性与随机表示，构造分布仍使用整段素数数据。

设 w(t)=min(1,max(0,2-t/X))，G(t)=w(t)F(t)，g(t)=G(t)-G(t-1)。在模 M 的循环群上以整数下标放置 g（支撑 [1,2X]）和 D=1_[0,X]。取非归一化正变换 hat g(k)=sum_t g(t)e(-kt/M)，e(x)=exp(2 pi i x)。令
    c_k=hat g(k)^2 hat D(k)/M，P(n)=sum_k c_k e(kn/M)。
卷积最大下标 5X<M，不会绕回，g=f 在 [1,X]，故 P(n)=S(n) 对 0<=n<=X 精确成立。

### 谱总量

对 1<=h<=X，有
    sum_t |G(t)-G(t-h)|² << X h L²。
展开为 w(t)(F(t)-F(t-h)) 与 (w(t)-w(t-h))F(t-h)。前者由 lane5/GlobalAdd.lean 的 RH_all_D、t<h 部分的 Cramér 均方得出；后者由 (h/X)² sum_{t<=3X} F(t)² << h²。正向差分窗口不绕回非零支撑。记 u=||k/M||。于是
    (1/M) sum_{u<=1/(2h)} |hat g(k)|² << X L²/h，
因为该范围长度 h 的几何和模 >=2h/pi。对 u<=1/(2X) 取 h=X，|hat D|<=X+1；对 1/(4h)<u<=1/(2h) 取二次幂 h<X，用 |hat D|<<h。每层绝对预算 O(X L²)，故 sum |c_k| << X L³。

### 四种标记

置 W=sum_k (|Re c_k|+|Im c_k|)。把每个 c_k 拆为沿 1,-1,i,-i 的非负质量，除 W 得 (k,b) 的概率分布，方向为 i^b。若 W=0 直接取零。单次余弦的均值为 P(n)/W。Hoeffding 与 M 个点的联合界给出概率至少 1-delta 的全圆误差
    W sqrt(2 log(2M/delta)/m)。
取 delta=X^(-3) 得 (1)。除谱总量估计之外，这个数据依赖的误差界不需要 RH。SharedFeatures.cpp 对 [0,X] 报告的 99% 界将 2M 换成 2(X+1)。

## 2. 一个只检查无重复编号关系的等价问题

先将 P(n) 乘以窗 T(n)=(1-|n-H|/H)_+，H=X/2，n=0,...,M-1。T 是长度 H 区间的自相关除以 H 再平移。归一化 Fourier 系数绝对和为 1，由 Parseval 即得。于是在第 1 节中将 c 换成 c 与窗的归一化 Fourier 系数的卷积，W 重新计算，仍有 W<<XL³。现在全圆目标为 T(n)S(n)，窗外为零。在 [X/4,3X/4] 上 T>=1/2，这些区间随 X 遍历二次幂覆盖所有大整数。

取 m=ceil(L³)，d=2ceil(log M)。按新分布抽取 m 个带编号的 (k_j,b_j)。只取满足第 1 节全圆误差界（delta=X^(-3)）的样本，称为合格。称 C_r 为满足以下条件的组合数：
* 从 m 个编号中选 d 个不同编号，得到集合 A。每个选中编号给一个符号 epsilon_j=±1。
* sum_{j in A} epsilon_j k_j=0 mod M，sum_{j in A} epsilon_j b_j=r mod 4。

定义
    Z=(C_0-C_2)/(2^d binom(m,d))，Z_+=max(0,Z)。
则对每一组合格样本，
    max_n |T(n)S(n)| << W Z_+^(1/d) + X L²，
    W Z_+^(1/d) << max_n |T(n)S(n)| + X L²。                       (2)
因此原 RH 目标等价于沿所有大二次幂 X 有 W Z_+^(1/d) << X L²（每个 X 任取一组合格样本，常数一致）。也可去掉合格筛选，要求每个大 X 以至少 1/2 概率成立，常数一致。反方向只需与合格事件有交集。Z <= (C/L)^d 是充分条件，W 较小时 (2) 所需的条件更弱。

### 去重引理的证明

在每个 n 令 y_j=cos(2 pi k_j n/M+pi b_j/2)，s=sum y_j，e_r 是 y 的 r 次初等对称多项式。展开余弦并对 n 正交求和，得到
    Z=(1/M) sum_n e_d(y(n))/binom(m,d)。
这里不同编号可以抽到相同频率。Z 可以为负，不能直接当作普通偶次矩。

对任意 |y_j|<=1，设 R=max(|s|,sqrt(md))。在半径 rho=d/(2R)<=1/2 上，
    |prod(1+y_j z)| <= exp(|s|rho + 2m rho²) <= exp(d)。
Cauchy 系数估计与 binom(m,d)>=(m/d)^d 给出
    |e_d|/binom(m,d) <= (2e R/m)^d。                                (3)

若 |s|>=4 sqrt(md)，同时翻转符号使 s>0，因 d 偶数而 e_d 不变。Newton 恒等式
    r e_r=s e_{r-1}+sum_{i=2}^r (-1)^(i-1) p_i e_{r-i}，p_i=sum y_j^i。
归纳证明 e_r >= s e_{r-1}/(2r)>0。余项模至多
    m e_{r-1} sum_{i=2}^r (2r/s)^(i-1) <= (4mr/s)e_{r-1} <= (s/4)e_{r-1}。
故 e_d/binom(m,d)>=(s/(2m))^d。令 B=max_n |s(n)|/m。若 B>=4 sqrt(d/m)，取最大点保留这一正贡献，其他大点非负，剩下点用 (3)。于是
    Z >= (B/2)^d/M - (8e sqrt(d/m))^d。
结合 (3)、M^(1/d)<=sqrt(e)，得 B << Z_+^(1/d)+sqrt(d/m)，反向也有 Z_+^(1/d) << B+sqrt(d/m)。乘 W，使用 sqrt(d/m)<<1/L 和合格误差界便得 (2)。

### 剩余困难

当 W 达到 XL³ 量级时，所需的正向不平衡比例至多 (C/L)^d。单单估计模 M 返回的总概率到 1/M 仍太大，因为 d 约 2 log M。还需用素数决定的相位标记控制两类返回的差。不允许将给定频率后的 b_j 当作独立均匀标记。本文没有证明这个差的目标界。精确计数的动态规划规模依赖 M，表达式短不等于检验快速。

## 3. 实验

SharedFeatures.cpp 使用真实素数幂筛、固定随机种子及 FFT。X=4096 时所有端点直接核对，另两个 X 抽查 65 个等距端点及 X-1。误差最大值和均方根则均与完整 FFT 在所有 n=0,...,X 上对照。单个种子的观察没有用于证明概率界。
DistinctWalk.py 在 X=128 时使用带窗版本，整数 DP 分别计数 C_0 和 C_2，复数 Fourier 配合 Newton 递推独立核对 Z。数据规模仅作代数检查。

编译 g++ -O3 SharedFeatures.cpp -o SharedFeatures.exe；运行 SharedFeatures.exe 和 python DistinctWalk.py。

## 4. 跨领域来源

* https://github.com/gwgundersen/random-fourier-features/blob/HEAD/kernelapprox.py 及 Rahimi–Recht https://papers.nips.cc/paper_files/paper/2007/hash/013a006f03dbc5392effeb8f18fda755-Abstract.html 提供共享随机频率的思路。这里的系数带符号，未假设正定核。
* https://github.com/0xmichalis/signedgraph 及 Estrada–Benzi https://strathprints.strath.ac.uk/68212/1/Estrada_Benzi_PRE_2014_a_walk_based_measure_of_balance_in_signed_networks_detecting_a_lack_of_balance.pdf 提供正负闭合游走比较的思路。本文使用模 4 标记与不重复编号。
* https://github.com/aditya03lal/sigma-delta-modulator/blob/HEAD/main.py 参考积分后差分的信号处理结构。本地 lane3/PrimeCrossingArea.md 已有单中心格路径近似。本轮使用同一频率表覆盖所有端点。
