# 每 b 个素数取一个：把原三角和化成整数序列上的带符号面积

2026-12-13。普通 RH 下的纸面推导。未作 Lean 验证或首创性判断。X 是充分大的二次幂，X<=N<2X。记 b=ceil(log X)，D=b²，K=floor((2X-1)/D)，m=floor(N/D)。以下所有常数与 N,X 无关。正整数以外的输入均补零。

## 1. 结论和数据量

令 P(t)=pi(t) 为素数个数，J(t)=sum_{2<=n<=t} 1/log n。定义整数
    C_j=floor(P(jD)/b)-floor(J(jD)/b)， c_j=C_j-C_{j-1} (j>=1)。
以 Q_m(c)=sum_{i+j<=m} c_i c_j，f=Lambda-1，S(N)=Q_N(f)，有
    S(N)=D² Q_m(c)+O(X D)。                                            (1)
因此原题等价于每个 X 的全部 floor(X/D)<=m<=K 上 |Q_m(c)|<<K。反向和正向都用 D² K 与 X D 同阶，且 m 的每个值都出现。

只要记录第 b,2b,... 个素数各自落在哪个 D 格。每格把命中次数写成同样个数的 1 再接一个 0，长度 K+floor(P(KD)/b)=O(K) 位。J 与 X 决定的基准独立于素数。数值实验也可多保留末尾不足 D 的一格。第 5 节的多尺度公式可用同一规则把记录延长到 8K 格，位数仍为 O(K)。这里是数学上的信息量；计算这份记录仍须取得真实素数数据。

## 2. 去掉高次幂与 log p

g(n)=1_{n prime} log n -1 对 n>=2，g(1)=0。u(n)=b(1_{n prime}-1/log n) 对 n>=2，u(1)=0。记 r=u-g，故 r(n)=(b/log n-1)g(n)。本节字母 Q_N(a,c) 表示双线性三角和。

在 [1,32X] 上 f-g 的一范数 O(sqrt X)，因为高次素数幂总质量 O(sqrt X)。RH 前缀逐点界及 Cramér 均方给出 g 的前缀 G 满足
    |G(t)|<<sqrt(t) log²(2t)，sum_{i<=Y} |G(i)|²<<Y²。
故 Q_N(f)-Q_N(g)=O(X b²)。以 B_h a(i)=sum_{i-h<n<=i}a(n)，对 1<=h<=16X，右端点 i<=32X，
    sum_i |B_h g(i)|² << X h b²。                                     (2)
这由 lane5/GlobalAdd.lean 的 RH_all_D、跨零前缀均方以及 ||B_h(f-g)||_2<=sqrt h ||f-g||_1 得到。下文可对固定倍数扩大范围。

令 ell_h=1+log(64X/h)。需要扣权误差比 g 少一次对数。对 1<=h<=X 有
    ||B_h r||_2 << sqrt(Xh)+h b ell_h，                                 (3)
范数取 1<=i<=4X。证明如下。在 n~Y 的二进段且 n>=2 上，因子 b/log n-1 的上确界和总变差均 << ell_Y/log(2Y)。用 G 的逐点界分部求和，各段贡献 << sqrt Y log(2Y) ell_Y。几何相加得前缀 |sum_{n<=t} r(n)| << sqrt t log(2t) ell_t。于是 i<=2h 的范数 <<h b ell_h。对 i>2h 按 i~Y 分段，窗口内 n>=Y/2（n=1 单独略去）。离散分部求和将加权窗表示成一个 B_h g 和长度 l<h 的后缀 B_l g 的线性组合。末端权的绝对值和各相邻权差的上确界之和 << ell_Y/log(2Y)，因导数绝对值 << b/(Y log²(2Y)) 且 b/log(2Y)<<1+ell_Y/log(2Y)。将 (2) 以 Y 替换 X，b 替换为 O(log(2Y))，用 Minkowski 得每段范数 << sqrt(Yh) ell_Y。平方求和得 (3)。

令 A_h 为 Q_{N+d}(a,c) 在 0<=d<h 的平均。逐对计数有
    A_h-A_{2h}= -sum_i B_h a(i) B_h c(N+2h-1-i)/(2h)。
取 a=r，c=g 或 r。从 h=1 到 X/2 按二次幂相加，(2),(3) 和 Cauchy 给
    << X sum_h [ b(1+sqrt(h/X)b ell_h)+(1+sqrt(h/X)b ell_h)^2 ] << X b²。
这里 sum_h sqrt(h/X) ell_h 和 sum_h (h/X) ell_h² 均有界。根 A_X 是两前缀卷积的差除 X，由上述 G 均方与 r 前缀上界 O(sqrt X b) 得 O(X b²)。展开双线性式即 Q_N(g)-Q_N(u)=O(X b²)。

## 3. 只留每 b 个素数中的一个

令 v 的前缀为 D(floor(P(t)/b)-floor(J(t)/b))。因 u 前缀为 b(P(t)-J(t))，两前缀差至多 D。且 ||u||_1+||v||_1<<X（限制到 [1,32X]），由 Chebyshev 及 J(32X)<<X/b。先替换内层再换外层得到 Q_N(u)-Q_N(v)=O(X D)。此步不需要 RH。

把每个 n 提到格右端 D ceil(n/D)。第 j 格 v 的总质量为 D c_j，移位后的三角和恰为 D² Q_m(c)。设 V_j 为格内 |v| 之和。对 j<=8K+2，
    V_j <= b(P(jD)-P((j-1)D)+J(jD)-J((j-1)D))+2D，
    sum_j V_j² << X D。                                                 (4)
解释：头 sqrt X 内及接触其端点的格，粗界 O(bD) 的平方求和足够。其余格的 J 增量 <<D/b，b 倍素数数目 << 该格的 Lambda 总和。后者平方和 << XD，可把格内展开到全区间，距离 <D 的同格对只算一次；对角为 O(X b)，非零位移的二素数上界筛平均为 O(X D)，见 OddSieve.md 第 2 节。只有格指标和在 m+1,m+2 上可能改变归属。由 (4) 和 Cauchy，移位代价 O(XD)，得 (1)。

## 4. 压缩后仍满足短窗能量界

对 1<=h<=2K，取右端 i<=6K，记 C_i=0 对 i<=0。则
    sum_i |C_i-C_{i-h}|² << K h。                                       (5)
证明：由 (2),(3) 及 sqrt(h/X) ell_h 有界，B_d u 在原尺度的平方和 << X d b²（适用固定倍数 X 内的 d，扩大上界常数即可）。以 d=hD 取每格内的右端 t，比较 D(C_i-C_{i-h}) 与 B_{hD}u(t)，误差至多 2D 加上第 i、i-h 格的 |u| 总量。与 (4) 同证，这些格质量的平方和 << XD。每格对 t 平均，再对 i 求和，得除 D² 前为 O(X h b² + XD)。用 b²=D 即得 (5)。此处不能直接将滑动窗均方除以 D 来控制固定网格，格内平均是必要步骤。

## 5. 每个尺度只用相邻三点

沿整条整数轴放向量 z_i=(c_i,c_{m-i})。对 h=1,2,4,... 定义
    Z_{h,j}=sum_i (1-|i-jh|/h)_+ z_i=(x_{h,j},y_{h,j})。
定义带半权对角的三角和
    A_h=sum_{j<k} x_{h,j} y_{h,k} + (1/2) sum_j x_{h,j}y_{h,j}。
实际非零配对有限，x 只在 j>=0 非零，y 只在 j<=ceil(m/h) 可能非零。取 H 为不小于 K 的最小二次幂，m<=K。设 det(a,b)=a_1 b_2-a_2 b_1。每个 j 取 a=Z_{h,2j-1}, v=Z_{h,2j}, d=Z_{h,2j+1}，有精确公式
    Q_m(c)= (1/2) sum_i c_i c_{m-i} + A_H
             + (1/16) sum_{h<H} sum_j det(a-d,4v+a+d)。                 (6)
h 只取二次幂。实际上 Z_{2h,j}=v+(a+d)/2，即偶点不动，奇点各分一半给两邻点。对原来相距一格的有序点对，分配后落到同一位置的比例 1/2；相距两格且均为奇点时比例 1/4；其余为零。并点后顺序权由 1,0 变成 1/2,1/2，净差为相邻行列式的 1/4 以及隔一格奇点行列式的 1/8。按偶点合并就是 (6)。可先有限截断到 [m-8K,8K]，相关项不变。

对 h<=H，利用三角帽是 h 个长度 h 窗的平均，Jensen 给相关 j 的 Z_{h,j} 模平方和 <<K：同一方向的平均起点各用一次，故上界为 (5) 除 h，反射方向相同。只需取与 (6) 配对有关的 j，所需正指标不超过 m+2H+2<=6K（小 K 单独处理）。因此每层所有行列式的绝对值和 <<K；根只剩常数个位置，成本 O(K)，对角用 (5) 的 h=1 亦为 O(K)。于是原目标等价于
    |sum_{h<H} sum_j det(a-d,4v+a+d)| << K。                           (7)
总相关位置数 O(K)。逐层取绝对值仍为 O(K log K)。若对每个位置识别局部两向量的角度，满足 |sin(angle)|<=1/log(2K) 的全部项可任意删除，总代价 O(K)。还需控制其余正负旋转的合计。(7) 的缺口尚未解决。

## 6. 计算和出处

PrimeClock.cpp 对 N=X,...,2X-1 的每一步变换分别用 FFT 计算最大误差，各列可在不同 N 取到。max|S|/X 是原值最大绝对值除 X，total/X 是直接比较首末后的最大绝对误差除 X，total/(XD) 再除 D。末尾部分格一并编码，且基准 J 以长双精度求和。ClockArea.py 以浮点基准生成 c 后，改用任意精度整数逐层核对 (6)，缩放因子为 h，三角面积乘 16H²。两套程序没有对所有 floor 作区间算术认证，数值实验验证有限算法，理论定义用精确实数。编译 g++ -O3 PrimeClock.cpp -o PrimeClock.exe；另运行 python ClockArea.py。

* 小波提升与局部合并参考 https://github.com/gt1/LiftingWaveletTransform 。这里推导的三点行列式来自顺序权并点。
* 脑电分析中带符号量与绝对量分开累加，参考 https://github.com/mne-tools/mne-connectivity/blob/HEAD/mne_connectivity/spectral/epochs_bivariate.py 的 WPLI 实现。没有引入神经信号统计独立假设。
* 单调整数压缩灵感 https://github.com/amallia/go-ef 。本文具体编码为简单一元计数。剪切波方向选择 https://github.com/grlee77/PyShearlets 和张量列车 https://github.com/sonnerm/ttarray 另作探索，无外部定理用于推出 (7)。
* 本地依据 lane5/GlobalAdd.lean、lane5/TruePersistence.md 与 OddSieve.md。上述完整证明是纸面推导，局部 Lean 文件仅涉及相应既有输入。
