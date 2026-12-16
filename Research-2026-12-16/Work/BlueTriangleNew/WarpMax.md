# 全部拟对称边界的尖锐三角和：双尺度最大值与整块例外

2026-12-13。普通 RH 下的纸面证明，未作 Lean 核验或首创性认定。直接用真实 f=Lambda-1，保留高次幂和边界等号。依赖项目 DyadicPairTriangle.md、DyadicMaximalAverage.md 中的窗口能量估计。原来直线的单尺度块最大平均已见后者。

## 1. 双尺度结论

设 X=2^j、Y=2^k，j,k>=1，X/2<A<=X，Y/2<B<=Y。令 phi 为 R 上严格递增同胚，phi(0)=0，phi(1)=1，且每对等长相邻区间的像长比介于 1/K 与 K 之间。K>=1 固定。定义
    Q(A,B,phi)=sum_{a,b>=1, phi(a/A)+b/B<=1} f(a)f(b)。
令 M_jk 为 |Q| 除以 sqrt(XY)(1+j+k)^2 后对 A,B,phi 取上确界。则存在仅依赖素数数据的同一列 u_j>=1，使
    M_jk <<_K sqrt(u_j u_k)，  u_j << j+1，  sum_{j<=J} u_j << J。          (1)
从而
    sum_{j,k<=J} M_jk² <<_K J²，
    sum_{j<=J} M_{j,pi(j)} <<_K J    （任一 1,...,J 的排列 pi）。           (2)
第一条允许在平面中至多 O_K(J²/lambda²) 对尺度出现 M_jk>lambda。对角线要用第二条，例外数 O_K(J/lambda)。允许看到数据后选边界，且每对尺度可选择不同边界。对 j=k，(1) 还说明同一批好块同时控制所有上述形变。

对每个固定实数 r>=1，这给出
    sum_{j<=J} sup_{2^(j-1)<N<=2^j} |sum_{a+b^r<=N} f(a)f(b)|
                        / (N^((1+1/r)/2) (1+j)^2) <<_r J。             (3)
用 phi(s)=sign(s)|s|^r，交换变量，取截距 N^(1/r),N；前者的尺度指标落在 ceil(j/r) 附近且重数 O_r(1)。幂映射在 R 上拟对称，按区间长度缩放为 1 后，像长比连续且无穷远趋于 1。由 Cauchy 和 (1) 得证。小指标按常数处理。这把 PowerTrace.md 的逐点三次对数降到块最大平均的二次对数。

## 2. 真正依赖素数的量

F(i)=sum_{1<=a<=i}f(a)，i<=0 补零。令
    H_j=sum_{h=1,2,4,...,X} (1/h) sum_{i=1}^{4X} |F(i)-F(i-h)|²，
    u_j=1+H_j/(X(1+j)^2)。
RH_all_D 与 Cramér 给 u_j<<1+j。平均省一个对数的理由如下。对 T=2^t 写
    P_t(v)=sum_{T<gamma<=2T} exp(i gamma v)，
    D_lt=int_{|v-l log 2|<=2}|P_t(v)|² dv，E_l=sum_{t<=l,t>=0} D_lt/2^t。
DyadicPairTriangle.md 第 3、4 节给出
    H_j << sum_{l=0}^{j+2} 2^l (E_l+(1+l)^2)。                         (4)
具体而言对 i in [2^l,2^(l+1)) 和 h=2^m<2^l，把窗口二范数除以 sqrt(h)。每个 t<=l 的贡献至多
    C 2^(l/2) 2^(-|m+t-l|/2) (sqrt(D_lt/2^t)+2^(-t/2))。
这由显式公式中该高度层的原函数与导数局部二范数取小得到；t>l 用单位间隔零点数和几何尾，成本 O(2^(l/2)(1+l)2^(-m/2))。平方求和用可和卷积核。h>=2^l 时 Cramér 直接给平方成本 O(2^(2l)/h)。这一步用的是三角和之前的窗口上界，单靠直线三角和平均本身无法推出 (4)。

DyadicMaximalAverage.md 第 2 节：对 t<=J 有 sum_{l=t}^J D_lt << J 2^t (1+t)。理由为用宽 8J 的三角权盖住频率窗口，变换后以 1/(4J) 为格长分组，格间核 << (1+格距)^(-2)。格人数平方和由 Montgomery 已证范围给出的间距 <=1/log(2T) 的零点对数 O(T log(2T)) 控制。小 T 单独吸收。故 sum_{l<=J} E_l << (1+J)^3。按 l+1 分二进段得 sum_{l<=J} E_l/(1+l)^2 << 1+J。代入 (4)，交换非负和并求 2^(l-j) 的几何尾，得到 (1) 的 u 平均。这里没有假设对关联猜想。

## 3. 极细单侧插值，保留整点

记 d=(2+X+Y)^(-C_K)，指数稍后选。以每个 [a-d,a] 上常密度 f(a)/d 代替对应原子，所得前缀为 U。乘截口 w_X(x)=min(1,max(0,2-x/X)) 得 U_X=w_X U；同样构造 U_Y。它们在各自截距之前不受截口影响，在负轴为零。证明
    ||U_X||_{dot H^(1/2)}² << H_j + X(1+j)(1+log(1/d))。                (5)
使用等价的积分 int_{h>0} ||U_X(.)-U_X(.-h)||_2² dh/h²。Cramér 给 ||U_X||²<<X²，h>=X 成本 O(X)。由 Chebyshev，sum_{a<=3X}|f(a)|²<<X(1+j)。h<d 用导数二范数平方 O(X(1+j)/d+1)；d<=h<=1 时每个窗接触至多两个原子斜坡，每个斜坡影响长度 <=h+d，故成本 O(X(1+j) log(1/d)+1)。截口变动的平方成本每步 O(h²)，用未截口 U 在 [0,3X] 的二范数平方 O(X²)。

1<=h<X 时写 h 为整数部分的不同二次幂加小数。整数步长 q 的未截口差分在 [0,2X] 的二范数至多 (sum_{i<=4X}|F(i)-F(i-q)|²)^(1/2) 乘绝对常数，因为线性过渡在整数平移下严格对齐。小数步长成本的二范数 << sqrt(X(1+j))。逐步向左平移，所有区间不超出上界，负轴为零。分 2^m<=h<2^(m+1)，除以 2^(m/2) 后，各 q=2^l 的标准化二范数带权 2^(-(m-l)/2)，平方求和用可和核即可。截口改变共 O(X)，得 (5)。

## 4. 形变和边界

定义 R(x)=B(1-phi(x/A))。考虑
    I=int_R U_X'(x) U_Y(R(x)) dx。
x>A 时第二因子为零，x<0 时第一因子为零。故这正是把两轴原子替换为单侧斜坡后的区域积分。所有原先满足 <= 的整点均保留全权。只有外侧原子可能多计。

拟对称性给 [0,2] 上 |phi(s)-phi(t)|<=C'_K |s-t|^alpha，alpha=log_2(1+1/K)，由每次二分子像长度至多父像的 K/(K+1) 得到。反函数也一致拟对称：从公共点起将较短原区间在同侧反复加倍，像长每次至少乘 1+1/K，初始像长至少为对侧等长区间像长的 1/K。因此对侧像等长时，原长比有只依赖 K 的上界。反射和平移不改变相邻区间性质。

若 X<=Y，固定可能多计的 a（a<=A+d），则 b 落在 (R(a),R(a-d)+d] 内，长度 <=C'_K B(d/A)^alpha+d。取 C_K 足够大使其 <1。若 X>Y，用归一化的反函数边界 s -> 1-phi^{-1}(1-s) 交换两轴，同理。故
    |Q-I| << min(X,Y)(1+j)(1+k)。
这里选择 d 依赖两轴，避免细长区域按长轴付费。

由 Fourier 对偶，
    |I| << ||U_X||_{dot H^(1/2)} ||U_Y o R||_{dot H^(1/2)}
        <<_K ||U_X||_{dot H^(1/2)} ||U_Y||_{dot H^(1/2)}。
第二行用拟对称复合定理。其一致常数来自 Beurling–Ahlfors 拟共形延拓，畸变仅依赖 K；把边界数据的调和延拓与之复合，二维 Dirichlet 能量至多乘畸变常数，再用迹范数的最小能量表示。反射和仿射缩放在此半范数下等距。截口函数为紧支撑连续分段线性函数，复合后的函数紧支撑连续，积分可由光滑逼近解释。

由 (5)，较精确地有
    |Q| <<_K sqrt(XY) sqrt([(1+j)^2 u_j+(1+j)(1+j+k)]
                           [(1+k)^2 u_k+(1+k)(1+j+k)])。
因 u>=1，取较粗的共同因子 (1+j+k)^2 即为 (1)。

## 5. 数值对照与文献

WarpMax.cpp 取 A=B=X，边界高度从 X 走到 0，横向每前进一步，高度减少 1/2、1 或 3/2，线性插值后在区间外作单位斜率延拓。对应 phi 的斜率在 [1/2,3/2]，可取 K=3。以高度的两倍为状态，转移收益 f(i)F(floor(y/2))，在所有可行路径中分别求最大和最小值。回溯核对得分，X=8、16 另作全穷举。输出不能外推为渐近估计。编译 g++ -O3 WarpMax.cpp -o WarpMax.exe 后运行。

* Montgomery 已证区间见 Goldston–Suriajaya https://arxiv.org/pdf/2110.14250 第 5 页 (22)–(25)。只使用 (23) 的范围。
* 拟对称复合算子见 Schippers–Staubach https://ems.press/content/serial-article-files/24836 定理 3.1，及 https://uu.diva-portal.org/smash/get/diva2:1751299/FULLTEXT01.pdf 的 Vodop’yanov–Nag–Sullivan 定理。
* GitHub 图像配准及保角几何的思路参考 https://github.com/jefferykclam/QCLR-Algorithm 和 https://github.com/garyptchoi/multiply-connected-quasiconformal-map 。使用了畸变有界这一原则，未复用代码。
* 解析基础 DyadicPairTriangle.md、DyadicMaximalAverage.md、PowerTrace.md、BlueMaximalBridge.md。原直线单尺度结论已在项目中出现。全体整数的统一二次对数上界仍缺排除例外块的步骤。
