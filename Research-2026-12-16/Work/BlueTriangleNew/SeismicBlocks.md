# 地震干涉与去趋势分析：真实三角和的分块互谱

2026-12-13。普通 RH 下的纸面推导，未作 Lean 核验或首创性判断。使用原始正整数权重 f=Lambda-1（保留素数幂，非正处补零）。没有对素数相位作随机性假设。

## 1. 结论

X 为充分大的二次幂，X<=N<2X，L=log(2X)。取二次幂 H<=X 及 R>=1，要求 log(4XR/H) << L^(2/3)，并令 U=floor(H/L²)。例子：H 为 X exp(-0.45 L^(2/3)) 下方最大的二次幂，R=ceil(exp(0.25 L^(2/3)))。把整数轴按偏移 r mod H 分成 [s,s+H-1]，s=r mod H。只保留与 [1,N-1] 相交的块，不截断块本身。每块定义
    x_i=f(s+i)，y_i=f(N-s-i)，0<=i<H，
    A_s(k)=sum_i x_i exp(-2 pi i k i/H)，B_s(k) 同理使用 y。
同一边各块互不重叠。定义
    T_r(N)=sum_s sum_{R<k<U} Im(A_s(k) conj(B_s(k)))/(pi k)。

给每个 s,k 独立选任意实数 tau_sk，|tau_sk|<=L²，把上式的复乘积再乘 exp(2 pi i k tau_sk/H)，所得记作 T_r(N;tau)。证明
    (1/H) sum_{r=0}^{H-1} sup_tau |S(N)-T_r(N;tau)| << X L²，          (1)
其中 S(N)=sum_{a+b<=N} f(a)f(b)。这里平均的是分块起点；每个 N 均成立。tau 取同一块内相同整数时对应循环移位，一般 tau 只是各频率独立的相位调整。

进一步，可预先选出 O(log X) 个偏移（允许重复），同一份清单对全部 N 同时有效：每个 N 至少 3/4 的清单项满足 sup_tau |S(N)-T_r(N;tau)| << X L²。因此原目标等价于这些清单上 T_r(N) 的中位数的一致 O(X L²) 界。也可直接取所有 H 个偏移的中位数。短清单的存在性用概率法，不声称已为任意 X 算出一份清单。

## 2. 跨块部分

写 S=sum_{a<=j} f(a) f(N-j)，所以自动有 1<=a<=j<=N-1。记 E_r 为整个 r mod H 的均值。令
    V(h)=sum_{i=1}^{6X}|sum_{i-h<n<=i} f(n)|²，
    q(h)=min((1+log(8X/h))²,L+h)。
对 1<=h<=2X，有 V(h)<<Xh q(h)。见 lane5/GlobalAdd.lean 的 RH_all_D 与 Cramér（负轴跨界），以及 OddSieve.md 第 2 节的两素数上界筛。扩大终点只改变绝对常数。对于 r mod h 均匀的 h 格，所有与 [1,N-1] 相交的格上，格和平方总量的期望 <=V(h)/h；反射侧同样成立。

为了估计跨块项，将 r 均匀提升到 mod 2X，使用相同左端点偏移的嵌套二进格。最上层长度 2X，若出现跨格项，存在唯一切点 c（右格起点，2<=c<=N-1），其总和为 F(c-1)F(N-c)，F 为前缀。故绝对值期望由 Cramér 与 Cauchy 为 O(X)。每次把父格分成长度 h 的左右子格，新增跨格项为左 x 总和乘右 y 总和。只要其中一个子格不交 [1,N-1] 且处于相应外侧，乘积为零。按所有父格的绝对值求和再平均，用上面的格和平方界得 O(X q(h))。于是跨块项的绝对值期望
    << X + X sum_{h=H,2H,...,X} (1+log(8X/h))²
    << X(1+log(8X/H))³ << X L²。
只在证明时提升偏移，最终跨块总量仅取决于 r mod H。

## 3. 去趋势与时间顺序

设局部 Q(x,y)=sum_{0<=i<=j<H} x_i y_j，A=sum x_i，B=sum y_i，x'=x-A/H，y'=y-B/H。则
    Q(x,y)-Q(x',y') = (B/H) sum_i (H-i)x_i
                      +(A/H) sum_j (j+1)y_j - AB(H+1)/(2H)。
第一项中与 B 相乘的是 x 的前缀和平均。按 Jensen、对偏移平均以及求和，
    E_r sum_s |(1/H) sum_i (H-i)x_i|²
       <= H^(-2) sum_{d=1}^H V(d) << X(1+log(8X/H))²。
另一边用后缀。与格和配对，均值修正逐块取绝对值总成本的期望 << X(1+log(8X/H))²。这里先取前缀再扣线性趋势，等价于直接扣除输入均值。

对 x' 前缀作循环 Fourier 变换，因为末端为零，非零频率的乘子为 (1-exp(-2 pi i k/H))^(-1)。合并共轭项，精确得到
    Q(x',y')=sum_i x'_i y'_i /2
      + sum_{1<=k<H/2} cot(pi k/H) Im(A_s(k) conj(B_s(k)))/H。           (2)
Nyquist 项已计入内积。第一项的绝对值总和为 O(XL)，因为格互不重叠，扣均值不增二范数，sum_{n<=4X} |f(n)|²<<XL。用 1/(pi k) 替换 cot(pi k/H)/H 的逐项代价为 O(|A_s(k)B_s(k)|/H)，故由 Parseval 总计 O(XL)，对全部偏移成立。

## 4. 局部频谱包络，包含循环接缝

对 K=1,2,4,...,H/4，取 d=H/(4K)。对 K<=k<2K，长 d 几何和模 >> d。因此对格内循环窗口 W_d，Parseval 给
    sum_{K<=k<2K} |A_s(k)|²/K << (1/d) sum_{i=0}^{H-1}|W_d x(i)|²。
对 s 求和，未跨接缝部分每个终点至多一次，成本 <=V(d)/d。跨接缝时是长 l 的后缀与长 d-l 的前缀，1<=l<d。平方拆开，对格起点平均后总成本
    << (1/(dH)) sum_{l<=d} V(l) << X(d/H) q(d)。
最后一步分别对两个上界求和，取小。相同论证适用于反射的 y。于是
    E_r sum_s sum_{K<=k<2K} |A_s(k) B_s(k)|/k << X q(H/(4K))。           (3)
这一步允许对格和频率逐项取绝对值，整个通带相加仍会耗费第三个对数。

低端 k<=R 用 (3)，按 K 求和得 O(X(1+log(8XR/H))³)。高端 k>=U 时 d<<L²，按 d 求和用 L+d，成本 O(X(L log(2L)+L²))。独立相移的代价在每带再乘 O(min(1,K L²/H))。在保留的频带 q(d)<<L²，几何求和得 O(X L²)。所有代价都先做绝对值控制，故上确界可以放在平均号之内。合并即得 (1)。

由 Markov 放大常数使每个 N 的坏偏移比例 <=1/16。独立有放回抽取 C log X 个偏移，坏项超过 1/4 的概率按 Hoeffding 为 exp(-c C log X)。对全部 N 求联合界证明共享清单。

## 5. 进一步排除相位接近实轴的项

记 C_sk=A_s(k)conj(B_s(k))。在原始通带中，允许任意删除满足 |Im C_sk|<=|C_sk|/L 的项，(1) 仍成立。因为 (3) 的全部带之和为 O(XL³)，再除 L 即可。若同时相移，额外成本仍由上节估计。此结论只说近实轴项贡献小；在虚轴附近即使绝对相位分布看似均匀也可能相互叠加。未证明剩余带符号总量为 O(XL²)。

## 6. 实验与文献

SeismicBlocks.cpp 直接用真实素数幂筛，按 s 构造两列局部数据，分别核对跨块项、均值修正、内积与余切公式相加后的结果与前缀直接求和。最小 X 遍历全部 512 个偏移，更大 X 测试 31 个固定偏移，不是上述概率法保证的清单。medianMid 是简化带内公式的样本上中位数，medianErr 是其绝对误差的样本上中位数，maxIdentityErr 是完整恒等式的最大误差。全部除以 X。有限试验不检验渐近常数。编译 g++ -O3 SeismicBlocks.cpp -o SeismicBlocks.exe。

* 时间序列的去趋势思路 https://arxiv.org/abs/0709.0281 、https://github.com/CNelias/DCCA.jl 、https://github.com/LRydin/MFDFA 。这里使用前缀两端的连线，未直接采用最小二乘算法。
* 地震互谱代码 https://github.com/shujuanmao/dt-wavelet/blob/HEAD/My_Wxspectrum_TO.m ，参考其复共轭乘积与相位测量。
* 项目输入 lane5/GlobalAdd.lean、OddSieve.md、lane5/TruePersistence.md。外部代码与论文均未直接提供本题的上界。
