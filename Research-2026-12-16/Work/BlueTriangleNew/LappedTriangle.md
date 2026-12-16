# 音频重叠窗与可变频率网格：尖锐 Goldbach 三角和的逐起点公式

2026-12-13。普通 RH 下的纸面推导。未作 Lean 核验或首创性判断。使用真实 f(n)=Lambda(n)-1，n<=0 时为零。S(N)=sum_{a+b<=N} f(a) f(b)，等号计全权。

## 1. 逐点结论

X 为充分大的二次幂，X<=N<2X，L=log(2X)。H<=X 为二次幂，M=2H，R>=1，log(8XR/H)<<L^(2/3)，U=floor(M/L²)。例子见程序。选择任意整数 r，取所有起点 s=r mod H，长度 M 的窗与 [1,N-1] 相交时纳入。定义
    w(t)=sin(pi(t+1/2)/M)  (0<=t<M)，其余为零，
    x_s(t)=w(t) f(s+t)，y_s(t)=w(t) f(N-s-t)，
    A_s(u)=sum_t x_s(t) e(-ut/M)，B_s 同理，e(v)=exp(2 pi i v)，
    C_s(u)=A_s(u) conj(B_s(u))。
每个窗口任意取 theta_s in [0,1)，分别在 u in (Z+theta_s) intersect [-M/2,M/2) 上采样。并允许每个频点独立取 |tau_su|<=L²。置
    T=sum_s sum_{R<|u|<U} Im(C_s(u) e(u tau_su/M))/(2 pi u)。
则
    |S(N)-T| << X L²。                                                  (1)
常数对 N、r、全部 theta、tau 一致。允许看过素数数据后选择这些参数。上一轮 SeismicBlocks.md 用不重叠矩形格，这里改用两倍长的正弦窗，逐起点估计针对新表达式。无须随机选格或取中位数。证明还给出：固定 r 时，令 T_s 表示各窗口贡献，
    sum_s sup_{theta_s,tau_s} |T_s(theta_s,tau_s)-T_s(1/2,0)| << X L²。   (2)
因此用频率网格微调来改变主要项的能力有限。通带自身的带符号总和仍待估计。

## 2. 短区间偏差的离散分解

记 q(d)=min((1+log(16X/d))²,L+d)，1<=d<=X。B_d f(i)=sum_{a=0}^{d-1} f(i-a)。对本文用到的范围（例如 -8X 到 8X），
    ||B_d f||_2² << X d q(d)，sum |f|² << X L。
见 lane5/GlobalAdd.lean 的 RH_all_D 与 Cramér 前缀均方、OddSieve.md 第 2 节对小 d 的两素数上界筛。以下范数只覆盖有关支撑和所需平移。令 F 为前缀，Delta v(i)=v(i)-v(i-1)，
    f=p_d+Delta v_d， p_d=B_d f/d， v_d(i)=F(i)-d^(-1) sum_{a=0}^{d-1} F(i-a)。
由 Jensen 与 sum_{a<=d} a q(a) << d² q(d)，
    ||p_d||² << X q(d)/d， ||v_d||² << X d q(d)。                       (3)
反射 f(N-i) 有同样分解，直接用反射后的序列作短窗即可。

若一个有限核 K(i,j) 支撑在 |i-j|<=C d，满足 |K|<<1，两方向一阶差分 <<1/d，混合差分 <<1/d²，且坐标位于本文范围，则
    |sum K(i,j) f(i) f(N-j)| << X q(d)。                               (4)
展开 (3)，差分分部移到核上。核及相应差分的行、列绝对和分别为 O(d), O(1), O(1/d)，用 Schur 不等式即得。可始终给核乘两侧的平滑截口，等于一在 [0,2X]，支撑 [-X,3X]，变化尺度 X；对下文 i<=j 的原双线性和没有影响。

## 3. 正弦窗如何消去分块边界误差

记 w_h 是长度 2h 的同型窗，步长 h。写
    W_h(i,j)=sum_{s=r mod h} w_h(i-s) w_h(j-s)。
每点两个非零窗。sin²+cos²=1 给 W_h(i,i)=1。向量 v(i)=(w_h(i-s))_s 为单位向量，||v(i+1)-v(i)||<<1/h，包括窗外接缝。故 W_h 的一阶、混合差分满足 (4) 的尺度要求，并且
    1-W_h(i,i+1)=||v(i+1)-v(i)||²/2 << 1/h²。
对 h=H,2H,...,X/2，核 1_{i<=j}(W_{2h}-W_h) 有宽 O(h)，过对角线的混合差分只用到零对角和 O(1/h²) 的邻线值，故符合 (4)。根核 1_{i<=j}(1-W_X) 乘上述截口后同样符合 (4)，尺度 X。

将 S(N) 写成 sum_{i<=j} f(i)f(N-j)，逐层望远镜得到
    |S(N)-sum_s Q(x_s,y_s)| << X(1+log(16X/H))³，
    Q(x,y)=sum_{0<=i<=j<M} x_i y_j。                                   (5)
未纳入的窗对 Q 为零。各层用 (4) 后再取和，(5) 的代价为 O(X L²)。这一段没有平均 r，甚至各层可采用不同偏移。

## 4. 窗口内任意频率网格的精确公式

暂省 s，令 A0=sum x_i，B0=sum y_i。对 0<theta<1，有
    Q(x,y)=(A0 B0+sum x_i y_i)/2
           + sum_u cot(pi u/M) Im(C(u))/(2M)。                         (6)
在移位 Fourier 基上解差分方程 P_i-P_{i-1}=x_i，边界 P_{-1}=e(-theta)P_{M-1}。解是通常的含端点前缀加 A0/(e(theta)-1)，附加常数实部为 -A0/2。频域乘子为 1/(1-e(-u/M))=1/2-i cot(pi u/M)/2。与 y 配对取实部即得 (6)。theta=0 时用连续极限，u=0 项为
    sum_i (i/M)(A0 y_i-B0 x_i)。
若 -M/2 取代 M/2，余切项均为零。

以下简记 sum_s 为所有相关窗。对于在各窗中均满足 |a_s(t)|<=C、零延拓后 |Delta a_s(t)|<=C/M 的窗权，有
    sum_s |sum_{0<=t<M} a_s(t) f(s+t)|² << X q(H)。                     (7)
用 (3) 取 d=H，差分分部后在每窗 Cauchy，再用有界重叠。反射侧亦然。适用于 |u|<=1 时的 A_s(u)、B_s(u) 及其 u 导数，常数一致，允许每窗独立选择 u。因此 (6) 中 A0 B0 总绝对成本 O(X q(H))。|u|<1 时 Im C(0)=0，取导数的上确界再用 (7) 得所有近零项的总绝对成本 O(X q(H))，包括 theta 任意接近零的情形。内积项成本 O(XL)。把其余 cot(pi u/M)/(2M) 替换为 1/(2 pi u)，单个系数误差 O(1/M)，移位 Parseval 与有界重叠给总绝对成本 O(XL)。

## 5. 不依赖起点与频率网格的频带估计

K=1,2,4,...,M/4，取 d=M/(4K)。在 K<=|u|<=2K 上，长 d 几何和模 >> d。把各窗数据按准周期 x(t+M)=e(theta_s)x(t) 延拓，用移位 Parseval 得
    sum_s sum_{K<=|u|<=2K} |A_s(u)|²/K
       << (1/d) sum_s sum_{t=0}^{M-1} |B_d x_s(t)|² << X q(d)。            (8)
最后一步证明：在单窗的零延拓上，写 x_s=w p_d + Delta(w v_d) - (Delta w) v_d(.-1)，各输入按窗起点平移。前后两项的 B_d 二范数分别至多 d||w p_d||、d||(Delta w)v_d(.-1)||。中项望远镜后至多 2||w v_d||。用 (3)、|Delta w|<<1/M、d<=M 和有界重叠，平方求和为 O(X d q(d))。改为准周期时，一个 d 窗至多接触两份零延拓数据，各乘单位复数，平方代价至多常数倍。反射侧亦然。两侧 Cauchy 即得逐项绝对值版本
    sum_s sum_{K<=|u|<=2K} |C_s(u)|/|u| << X q(d)。

低端 1<=|u|<=R 按带求和得 O(X(1+log(16XR/H))³)。高端 |u|>=U 用 d<<L²，求和得 O(X(L log(2L)+L²))。通带内相移的每带额外因子 O(K L²/M)，几何求和给 O(X L²)。所有尾部误差都先对各窗取绝对值再相加，且对任意逐窗选择都一致成立。因此
    sum_s sup_{theta_s,tau_s}|Q(x_s,y_s)-T_s(theta_s,tau_s)| << X L²，
连同 (5) 证明 (1)、(2)。通带绝对预算用 (8) 仍为 O(XL³)。

## 6. 与原始矩形窗的联系

令 Z_s(k) 为相同长度 M 上不乘正弦窗的 f(s+t) 的 DFT，eta=exp(pi i/(2M))。由正弦展开，
    A_s(k+1/2)=(eta Z_s(k)-conj(eta) Z_s(k+1))/(2i)。
B 同理。因此半频格版本只需要普通 FFT 的相邻频点差分。要研究的部分可以直接用未加窗的相邻复振幅表示。两条相同的相位差分相乘不会自动抵消，剩余量是两个差分之间的带符号虚部。

## 7. 验证与来源

LappedTriangle.cpp 使用真实素数幂筛，H=X/2^ceil(0.45 L^(2/3)/log 2)，R=ceil(exp(0.25 L^(2/3)))，tau=0。对每窗试 theta=0,1/8,1/2,7/8，独立选取使简化通带最大和最小的网格，再统计所有试验起点的极值。maxBlockReconstructionError 是逐窗 (6) 对直接前缀的最大误差，maxTelescopeError 是独立计算 F 减去重叠前缀投影所得余项与直接三角和减去局部 Q 之差的误差。均除以 X。后者核对总残差恒等式，未检验逐层 Schur 常数。小规模通带较窄，误差项可以超过原值。编译 g++ -O3 LappedTriangle.cpp -o LappedTriangle.exe。

* GitHub 音频压缩正弦窗 https://github.com/Tim-Zemljina/mdct_audio_comp/blob/HEAD/mdct_audio_comp.cpp ，滤波器组 https://github.com/NLeSC/polyphase-filter-bank-generator 。本文使用复 Fourier 变换，借用的是重叠窗权平方互补原则。
* 重叠窗的工程背景 https://arxiv.org/abs/1602.05526 。
* 另看了射电干涉 https://github.com/achael/eht-imaging 和声学互补序列 https://github.com/joshuahhh/resonance 。三个站点的闭合相位会消去单站相位，原题需要保留镜像相对相位。互补自相关恒等式约束的是特制序列，真实 f 未知有同类性质。
* 项目输入 SeismicBlocks.md、OddSieve.md、lane5/GlobalAdd.lean，FFT 例程沿用本地 SeismicBlocks.cpp。
