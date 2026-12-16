# 镜像调频实验与定理

2026-12-13，纸面推导。普通 RH 仅用于搬到素数位置，以及引用 SlopeTrace 的真实序列界。所有常数对 N 一致。下文只改变辅助序列，没有改变原题。未作 Lean 验证或优先权认定。

## 1. 结论

取 N 为充分大的二次幂，L=log N，J=floor(log_2(N)/10)，K=2^J。记 Q_s(a)=sum_{m+sn<=N}a(m)a(n)，正整数下标。存在两列 a_+,a_alt，支撑于 [N/4,3N/4] 中至多 O(N^.55 L) 个素数，值为 0,1,-1，以下性质同时成立。

* 任意整数区间 I 长 h<=N 上，|sum_I a| << sqrt(h)(1+log(N/h))。
* 全部实数 t 上 |sum_I a(p)(p/N)^{it}| << sqrt N log(2+|t|)。全部实数 |u|<=N^.3 上 |sum_I a(p)e(up/N)| << sqrt N log(2+|u|)，e(x)=exp(2 pi i x)。
* 令 Z_a(k)=sum a(n)e(-kn/(2N))。任取区间 B 属于 [1,N)，记
    E_B(a)=sum_{k in B odd} |Z_a(k)|² / (N sin(pi k/(2N)))。
  则一致有 |E_B(a_+)-E_B(a_alt)|=o(N)，包括任意选取两个截止点。这里比较的是两个能量和的差。
* 在 |s-1|<=1/K 上，一致有
    Q_s(a_+) = c N sum_{ceil(J/2)<=j<=J} j² + O(N L²)，
    Q_s(a_alt) = O(N L²)，c>0。
  尤其前者为 Theta(N L³)。在 s=1 时两式可分别写成 c N sum sigma_j j² + o(N)，其中 sigma_j 为 1 或 (-1)^j。

因此即使有上述全部区间的 Mellin 界、低频加法界和连续频带能量精度，仍存在相差一整次对数的模型。两者能量本身没有被证明与真实素数一致。

## 2. 脉冲

取固定非零实光滑函数 g，紧支撑于 (1/4,3/8)。记 phi(x)=x+x²/2，k_j=2^j，t_j=2 pi k_j phi，j 范围同上。对实坐标 y=Nx 定义左、右密度

    l_j(Nx) = j sqrt(k_j/N) (g(x) sin(t_j(x)))' / (2 pi k_j),
    r_j(N(1-x)) = j sqrt(k_j/N) g(x) sin(t_j(x)).

导数对 x 取。令 w=sum(l_j+sigma_j r_j)，振幅 << D=L sqrt(K/N)，总变差 << DK。任意区间上单层积分 << j min(h sqrt(k_j/N),sqrt(N/k_j))，用分部积分即可。按 k_j=N/h 分开作几何求和，得到第一条的连续版。前缀绝对值 << sqrt N L K^(-1/4)。

左左全收，因左积分为零而消失，右右全空。交叉项用左原函数精确积分，得

    N/pi sum_{i,j} sigma_i i j sqrt(k_i/k_j) int g² sin(t_i) sin(t_j) dx.

异频用 |k_i-k_j|>=max(k_i,k_j)/2 反复分部积分，同频取一半常数项，故 c=int g²/(2 pi)。斜率变化的代价 << D² N² |s-1|，得到所述误差。

对每一层乘 e(uy/N) 或 (y/N)^{it} 后在任意区间积分。外频大小 V 与 k_j 不可比时，归一化相位一阶导绝对值 >> max(V,k_j)，分部一次给出 O(j sqrt(N k_j)/max(V,k_j))。可比时加法相位二阶导量级 k_j。Mellin 情形改用 z=log(y/N)，左相位曲率因子为 x+2x²，右相位为 -(1-x)(1+x)+(1-x)²=-2x(1-x)，均远离零。二阶导检验给 O(j sqrt N)。求和即得第二条连续版，适用任意外频。

## 3. 搬运和整数取整

先在素数上赋 z_p=w(p) log p。由 RH 下 theta 的前缀误差 O(sqrt N L²)，分部求和给任意区间的未扭转搬运误差 O(DK sqrt N L²)，加法扭转 |u|<=N^.3 时为 O(D(K+N^.3)sqrt N L²)。

Mellin 扭转可覆盖无限频率。对光滑固定截口 chi（在支撑上为一，支撑于正半轴紧区间），用 SlopeTrace.md (3) 的光滑显式公式，
    |int chi(y/N)(y/N)^{iv} (sum Lambda(n) delta_n-dy)| << sqrt N log(2+|v|)。
将区间端点置于半整数，在 y 坐标宽 1/4 内光滑过渡，整数值不变，连续误差 O(D)。设 b(z) 为 w(N exp z) 乘此截口（区间过渡）。有 ||b||_1 << D，||b'||_1 << DK，||b''||_1 << D(K²+N)。故
    int |hat b(v)| log(2+|v|) dv << DK L²，
按 1,N 分段，用零、一次、二次分部积分。Fourier 反演配合上述显式公式，误差 << sqrt N DK L² log(2+|t|)。删去高次幂只耗 O(D sqrt N L²)。

独立地以概率 |z_p| 取 sign(z_p)，否则取零。每个区间的方差 <= C h D L，全局 <= C ND。对所有区间及 |t|<=exp(N^.1)、|u|<=N^.3 的步长 N^(-3) 网格，Bernstein 不等式分别用于实部和虚部，偏差超过 N^.36 的概率至多 4 exp(-c min(N^.72/(ND),N^.36))，可作联合界。网格延拓用导数 O(N)。同时非零总数 O(ND) 由 Markov，网格之外的超大 t 用此总数。未扭转的所有区间再单独用 Bernstein 得 O(sqrt(h D L²)+L)，对 h<=L² 用平凡 h，故取整误差满足第一条。搬运误差另有 O(h D L) 界，与 DK sqrt N L² 取几何平均即为 O(sqrt h)。以上事件同时成立的概率为正。

所得原子测度与连续模型的任意前缀差 <= O(N^.36)，总变差各 O(ND)。三角形先换内层，再用分部求和换外层，总代价 O(N^.36 ND)=o(N)，对 s 一致。

## 4. 任意连续频带

先把原子变换换为连续 w 的变换。差测度前缀 O(N^.36)。核
    H_B(x)=sum_{k in B odd} e(-kx/(2N))/(N sin(pi k/(2N)))
在 [-N,N] 上总变差 O(L)。确实，导数的系数 k/(N² sin(pi k/(2N))) 单调且 O(1/N)，几何求和与分部求和给 |H'_B(x)| << min(1,1/dist(x,N Z))。核本身 O(L)。故展开能量、逐边替换的误差 O(N^.36 ND L)=o(N)。

连续情形将 Z 写为左变换 U 与右变换 V 之和。左自项完全相同。右自项对角不变，异层乘积可忽略：正频 k 的驻相区间是 [2.5 k_j,2.75 k_j]，略放宽为 [2.4 k_j,2.9 k_j] 后仍互斥。区间外任意 A 次分部积分得 O_A(j sqrt(N k_j)(k+k_j)^(-A))。每对异层至少一项有此界，其余用 O(ND)，取 A=10 后加总权 O(L) 仍为 o(N)。

左右交叉用支撑分离。记 d=(y-z)/N，左减右落在 [-1/2,-1/4]。对任意连续奇数段 [a,b]（端点奇），
    sum_{k=a,a+2,...,b} e(-kd/2)=(e(-ad/2)-e(-(b+2)d/2))/(1-e(-d))。
分母倒数在所需区间上可延拓为光滑周期 1 函数，Fourier 系数绝对可和。故未加权的 sum U(k) conj(V(k)) 由两端点平移后的变换乘积控制，总计 O(N L²)，因为连续模型对任意实加法频率的变换上界为 O(sqrt N L)（第 2 节，可比层 j<=J）。对 k>=sqrt(K) 用单调权分部求和得 O(N L²/sqrt K)。其余 k 全在驻相区外。于是交叉也是 o(N)。以上三项给出第三条。

## 5. 真实序列、斜率尾界与可检测量

令 f=Lambda-1。在每个 s，Q_s(f+a)+Q_s(f-a)-2Q_s(f)=2Q_s(a)。取 a=a_+，三者至少一个绝对值 >= |Q_s(a)|/2。故对每个充分大 N，存在一个固定选择，在长度至少 2/(3K) 的斜率集合上绝对值 >> N L³。三列加回 1 都非负，改权只涉及素数。可将改权在 [1,N] 外置零。

三列都保留 SlopeTrace 所需输入：光滑 Mellin 界由区间界分部求和（与改动相交的二进块 B 与 N 可比），前缀均方由前缀界，短区间均方由第一条逐区间界；小于 1 的步长用原子平方和。平滑主项扣除、取整误差同样适用。故在允许这些输入的序列族中，尾界 C exp(-c u^(1/3)) 的指数不能统一增大：代 u=c' L³ 将与上述 exp(-O(L)) 下界冲突。此为按 N 选序列的统一估计障碍，未判断真实 f 的尾指数。

对实列 a（截在 1,...,N-1），长度 2N 循环卷积不会绕回，N 偶时精确有
    Q_1(a)=Z(0)²/2 + sum_{1<=k<N odd} Re[(-1+i cot(pi k/(2N))) Z(k)^2]/N。
这是对 t=1,...,N 求几何和再合并共轭项。真实 f 的零频可能较大，不能直接删去。中频的 -1 部分由 Parseval 为 O(N log N)，关键观测量为 Re Z(k) Im Z(k) 的带符号加权和。雷达匹配滤波给出的具体区别是两个正交分量是否同时同向，普通功率读数只看两者平方和。后续若做逐点估计，须同时处理零频或先作去均值修正。

## 6. 复现实验与来源

RadarTriangle.cpp 使用 g=sin^4(8 pi (x-1/4)) 在左区间内、外面置零，直接采样实值波，j=5,...,log_2 N-5 以便小样本观察。此为数值演示，未按渐近定理取 J 或在素数上取整。Lambda-1 行按素数幂筛精确选取支撑，权重用双精度。mid 取 64<=k<=N/8 的奇数，signedFraction=mid/midBudget，peakRatio 是该区间 max |Z(k)|/(sqrt N log(2+k))。直接前缀求和与 FFT 交叉检验，输出见 RadarTriangle.txt。命令 g++ -O3 RadarTriangle.cpp -o RadarTriangle.exe 后运行程序。

* 二次相位训练序列代码 https://github.com/nitinjmyers/Globecom2018_spatial_Zadoff_Chu/blob/master/main.m
* 雷达调频与驻相设计 https://link.springer.com/article/10.1186/s13634-022-00884-1
* 原问题背景 https://arxiv.org/abs/2110.14250
* 本地 SparseArea.md、SlopeTrace.md。镜像配对、频带比较与取整推导为本轮所作。
