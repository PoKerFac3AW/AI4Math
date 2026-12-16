# Goldbach 中心三角和：最近成果与验证范围

整理日期：2026-12-13。

目标是在普通 RH 下，对真实 f(m)=Lambda(m)-1 的原始三角和
S(n)=sum_{a+b<=n} f(a)f(b)，证明 S(n)=O(n log^2 n)。
完整目标目前仍未证明。本文件区分已取得的上界、形式化范围与研究安排。

## 1. 本轮新增的主要上界

具体定义、条件和推导见 OddAverage.md。令 X=2^J，L=log(2X)，
X<=n<2X，h 为不超过 X/2 的二次幂，t=||alpha||。

镜像平均的精确 Fourier 核为

    K_h(alpha)=i exp(-i*pi*alpha) sin^4(pi*h*alpha)
               / (h^2 sin^3(pi*alpha)).

在 alpha=0 处取连续值 0。由此得到

    |K_h(alpha)| <= pi*h^2*t,
    |K_h(alpha)| <= 1/(8*h^2*t^3).

结合已有 RH 谱质量输入，每个尺度的高频贡献满足

    |g_h(E intersect {h*t>=B}; n)| << L^2/B^2,  B>=1.

这里 E 可以是任意可测频率集合。此前单个镜像差的对应上界为
O(L^2/B)。对全部尺度求和得 O(L^3/B^2)，取 B=sqrt(L)，
乘回 X 后即为目标预算 O(XL^2)，且对全部中心一致成立。

低频 h*t<=L^(-1/2) 的全部尺度贡献也在 O(XL^2) 内。

另由 RH 短区间均方得到

    sum_{h>=H} |g_h(n)| << (1+log(4X/H))^3.

因此 h>=X exp(-L^(2/3)) 的完整贡献在 O(XL^2) 内，
同样对全部中心成立。

## 2. 从已有筛界直接得到的统一短尺度结论

这是一项纸面推论，所需输入写在 OddSieve.md 第 2 节。
该文给出真实盒子和的能量上界

    sum_i B_h(i)^2 << X*h*min(L+h,L^2).

对定义 d_h 的两个盒子应用 Cauchy-Schwarz，再代入 g_h 的有限平均，
得到 |g_h(n)| << min(L+h,L^2)。对二次幂 h<=L^2 求和，
h<=L 的部分为 O(L log(2L))，L<h<=L^2 的部分由几何和为 O(L^2)。
故全部中心均有

    sum_{h<=L^2} |g_h(n)| << L^2.

这一步沿用 OddSieve 的纸面数论输入，尚未新增 Lean 形式化。

## 3. 已有成果如何接入

- MirrorTree.md 给出原始三角和的镜像增量表示与反对称平方判据。
- OddSieve.md 给出端点互素筛的误差预算及真实盒子能量估计。
- OddArc.md 给出非中心主弧控制，以及带异常集的较长短尺度控制。
- OddAverage.md 给出本轮核、两端频率和最大尺度的确定性上界。

主攻方向选为直接控制真实序列的带符号中频总和，保留左右镜像差。
这个选择属于研究安排，尚未产生完整中频上界。

## 4. 验证范围

OddAverage.lean 的五个定理已经用本地 Lean 4.36 检查通过。
OddAverageVerified.out 记录了以下结果的公理依赖：

- inverse_box
- signed_box
- fourth_power_kernel
- complex_kernel_high
- high_tail_budget

打印依赖只有 propext、Classical.choice、Quot.sound。
形式化覆盖有限几何和、精确核恒等式、高频复模界及条件有限尾和。
连续积分、RH 输入、长尺度及数论拼接属于纸面论证。

OddAverageCheck.py 对真实 Lambda 在 X=1024、4096、16384 上检查
全部整数中心与二次幂尺度，最大重建误差为 8.882e-16。
数值结果用来核对公式与实现，渐近上界依据纸面证明。

## 5. 剩余问题

完整 RH-only O(n log^2 n) 定理仍未闭合。
统一移除上述短尺度、长尺度、主弧及两端频率后，仍需估计

    L^2<h<X exp(-L^(2/3)),
    L^(-1/2)<h*||alpha||<L^(1/2)

内的真实带符号贡献。使用 OddArc 的更长短尺度结果时，
其异常中心条件须一并保留。

本轮没有进行外部提交。

## 6. 文件与复现

- 详细新证明：OddAverage.md
- Lean 源码：OddAverage.lean
- Lean 运行脚本：verify-OddAverage.ps1
- 数值源码与输出：OddAverageCheck.py、OddAverageCheck.txt
- 范围记录：OddAverageAudit.json
- 本轮成果包：Goldbach-ThisRound-20261213.zip

本轮包只包含新证明、源码、验证记录、本说明和文件校验清单。
本文引用的早期稿件、历史压缩包和 Lean 编译环境未打入本轮包。
运行 Lean 脚本需要原项目的本地 Lean 4.36 与 Mathlib 环境；
数值脚本需要 Python 与 NumPy。包内清单与 SHA-256 用于核对文件完整性。
