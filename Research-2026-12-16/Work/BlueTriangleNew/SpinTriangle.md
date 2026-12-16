# 两个固定旋转速度检测尖锐 Goldbach 三角和

2026-12-13。纸面证明，未作 Lean 核验。普通 RH。以下建立等价判据，尚未证明判据中的一致间隔。

## 1. 只读素数的构造

L=log(2N)，H 为不小于 N 的最小二次幂。令 g(n)=1_{n 为素数} log n - 1（n>=1，非正处为零），f=Lambda-1 同样补零。记
    S_u(N)=sum_{a+b<=N}u(a)u(b)，R_N=S_f(N)/(N L²)。
在单位四元数中用 I,J,K 表示三个虚单位，IJ=K。距离为四维欧氏距离。对 h=1,2,4,...,H/2 及 1<=i<=N+2h-2，取
    B_h(i)=sum_{i-h<n<=i}g(n)，i'=N+2h-1-i，
    x=t B_h(i)/(2 sqrt(Nh) L)，y=-t B_h(i')/(2 sqrt(Nh) L)，
    C(x,y)=exp(Ix) exp(Jy) exp(-Ix) exp(-Jy)。
把全部 C 按任意顺序相乘得 U_N(t)。同一对镜像区间在 i 和 i' 各自出现，不能删去其中之一。测量
    D_N=max( |1+U_N(1)|, |1+U_N(2^(1/4))| )。

结论：
    S_f(N)=O(N log² N)   当且仅当   liminf D_N > 0。                 (1)
甚至只沿任一递增整数序列 N_j，N_{j+1}-N_j=o(log² N_j) 测量右端即可。检验参数无待定常数，乘法顺序可依 N、t 变化。-1 是单位四元数中的负单位，保留整体符号，不能先投影到 SO(3)。

## 2. 控制全程误差

记 A_h(N)=h^(-1) sum_{d=0}^{h-1} S_g(N+d)，G 为 g 前缀。逐对计数给
    A_h-A_{2h}= -sum_i B_h(i) B_h(N+2h-1-i)/(2h)。
具体地，右侧未除 2h 的卷积对 a+b=r 的计数是 (h-|r-(N+h)|)_+，正好是后 h 项与前 h 项之差。故 sum 2xy=t²(S_g(N)-A_H(N))/(N L²)。又
    H A_H(N)=(G*G)(N+H-1)-(G*G)(N-1)。
由 Cramér 前缀均方及高次素数幂质量 O(sqrt N)，有 sum_{n<=4N} G(n)² << N²，故 A_H=O(N)。PowerTrace.md 第 1 节给 S_g-S_f=O(N)。只要判据 (1) 时也可用下文的短区间均方分层控制高次幂。

每个门满足 |C-exp(2Kxy)| << (|x|+|y|)^3，由二阶 Taylor 展开，模大时平凡。所有因子均为单位，逐个替换的距离损失至多为各误差之和。RH 给
    max_i |B_h(i)| << min(h L, sqrt N L²)，
    sum_i B_h(i)² << N h L²。
第二条对 f 用 lane5/GlobalAdd.lean 的 RH_all_D 及 Cramér（i<h）；对高次幂区间质量用最大值 O(sqrt N) 乘总和 O(h sqrt N)。于是每层 sum(x²+y²) << t²，且
    max(|x|+|y|) << |t| min(sqrt(h/N), L/sqrt h)。
在 h=sqrt N L 分开求几何级数，得到对所有实 t 和任意排列同时成立的
    |U_N(t)-exp(K t² R_N)| << |t|³ N^(-1/4) sqrt L + t²/L²。      (2)
保留精确的 S_g-A_H 时右端只需第一项。此处没有用矩阵乘积的随机性。

## 3. 固定双速判据

设 d(r)=max(|1+exp(Kr)|, |1+exp(K sqrt(2) r)|)。d 无零点，因为两个奇数的比值不能为 sqrt(2)。更定量地，取距离 r/pi、sqrt(2)r/pi 最近的奇数 a、b，弦长与角距可比，得
    1 <= |2a²-b²| <= C(1+|r|) d(r)。
因此 R_N 有界时，由 (2) 即有一致间隔。已知的 O(L) 界仅给出 D_N >> 1/L（也可由第 2 节逐层 Cauchy 得到 R_N=O(L)），距离目标还差一整个 L。

反过来，先看递增采样点。lane5/TruePersistence.md (3) 的二素数上界筛给 |S_f(N+h)-S_f(N)| << N(h+L)，1<=h<=N/8。连同 R_N=O(L) 及分母变化，说明步长 o(L²) 内 R 的改变量为 o(1)。故全体无界时采样点也无界，且相邻采样值的差趋于零。

取 (1+sqrt(2))^(2m+1)=b_m+a_m sqrt(2)。a_m,b_m 为正奇数（乘 3+2 sqrt(2) 归纳），b_m²-2a_m²=-1。于是 d(±pi a_m)<=pi/(sqrt(2)a_m+b_m)。若采样值向上无界，取第一次越过 pi a_m 的采样点。因步长趋零，其实际值与阈值相差 o(1)。向下无界则取负阈值。由 (2) 得 liminf D_N=0，证毕。这里用显式 Pell 数列就够了。

进一步，若无界，任何固定小 epsilon>0 都有无穷多个长至少 c epsilon log² N 的连续整数区段，整段满足 D_n<epsilon。取上述越过点使 D_N<epsilon/4，再用同一上界筛和 (2) 向右扩展，c 为充分小的绝对常数。故排除这种连续接近也足够。

## 4. 能做什么，缺什么

矩阵乘积把第三个对数的问题变成两组固定参数的乘积能否同时逼近 -1。式 (2) 也说明单靠调整门的排列顺序、估计高阶非交换项，无法产生所需节省。一般有界的 R 也可能让单速读数触及 -1，所以这里采用双速。尚需利用真实素数的算术结构给出一致间隔或排除整段接近。尚无从量子算法直接推出该性质的论证。

## 5. 代码及出处

SpinTriangle.cpp 同时测试 f 和 g。检验两个固定参数，另外用 t=5 放大误差。actualAngle 是直接累加的 2xy，identityError 核对前缀卷积与 A_H 的精确关系。gateError、reverseError 是正、反乘法顺序与 exp(K sum 2xy) 的四维距离，未把根平均与高次幂修正算入。编译 g++ -O3 SpinTriangle.cpp -o SpinTriangle.exe。

* https://github.com/ichuang/pyqsp/blob/master/pyqsp/sym_qsp_opt.py 参考按次序构造酉矩阵的代码，未调用其求解器。
* https://arxiv.org/abs/1211.4945 Childs–Wiebe，交换子指数的乘积公式。此处仅需直接展开的二阶项。
* https://arxiv.org/abs/0808.0337 Friz–Oberhauser，迭代 Lie 括号产生漂移的跨领域背景。
* https://github.com/trichter/polycoherence/blob/master/polycoherence.py 另检查了双谱路线。整体平移保持 Z(j)Z(k)conj(Z(j+k))，而指定位置的三角形会变化，故单用此量缺少绝对位置。
* 本地依赖 PowerTrace.md、lane5/GlobalAdd.lean、lane5/TruePersistence.md、SparseArea.md。没有首创性认定。

