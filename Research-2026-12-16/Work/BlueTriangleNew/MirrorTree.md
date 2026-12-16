# 真实三角和的镜像增量与跨尺度异常集

以原项目 f(n)=Λ(n)−1（正整数以外补零）、$S(n)=\sum_{a+b\le n}f(a)f(b)$ 为准。本稿直接研究整数中心，沿用 lane5/TruePersistence.md §1 的恒等式和 RH 短区间输入。这里的尺度是连续整数区间的二等分，与 SharpMirror.md 的零点硬壳不同。无需强对关联猜想或新增谱模型。

## 1. 结论

假定普通 RH，令 $X=2^J$，$L=\log(2X)$。存在绝对常数 c,C>0，使任意 $B\ge1$ 满足
$$X^{-1}\#\{X\le n<2X: |S(n)|\ge BXL^2\}\le C\exp(-cB^2/L).\tag{1}$$
下文还会同时控制树上所有中途均值。令 $Z$ 充分大，$L_Z=\log(2Z)$。再用项目 lane2/OddLogRMS.md 式 (1) 的纸面定理，得到更强的对数加权估计
$$\frac1{\log Z}\sum_{\substack{\sqrt Z\le n\le Z\\ |S(n)|\ge Bn\log^2(2n)}}\frac1n
\ll B^{-2}\exp(-c B^2/L_Z).\tag{2}$$
这是两个因子的乘积。对 $0<\delta<1/2$，在 [X,2X) 中，超过 $X L^{3-\delta}$ 的比例至多 $C\exp(-c L^{1-2\delta})$。固定 $\eta>0$ 时超过 $\eta X L^3$ 的整数个数 $\ll X^{1-c'\eta^2}$。此处没有给出点态节省。式 (2) 对 $B\lesssim\sqrt{L_Z}$ 与原均方量级一致。

## 2. 实际的镜像相关生成一棵树

在 [X,2X) 均匀取一个整数，逐次读出其相对 X 的二进制位。记 $M_j$ 为所在深度 j 区间的 $S/X$ 均值，$M_J=S(n)/X$。对父区间 $[m-h,m+h)$，写 $B_h(i)=\sum_{r=0}^{h-1}f(i-r)$，左右子均值恰为 $M_j-d,M_j+d$，其中
$$d=\frac1{2hX}\sum_i B_h(i)B_h(m+h-1-i).\tag{3}$$
因为右半总和减左半总和给 $f*f(k)$ 的权 $(h-|k-m|)_+$，等于两个长度 h 的盒子卷积。d 可正可负。子区间的选择等概率，无需假设素数独立。令
$$Q_j=\sum_{r<j}d_r^2,\quad Y_j=M_j-M_0.$$
对任意实序列，逐节点都满足
$$\mathbb E Q_J=\mathbb E Y_J^2,\quad
\Pr\{\exists j:\ |Y_j|\ge b,\ Q_j\le v\}\le2\exp(-b^2/(2v))\quad(b\ge0,v>0).\tag{4}$$
第一式由左右平方平均得出。第二式取 $a\ge0$，用 $\cosh(ad)\le\exp(a^2d^2/2)$，使 $\exp(aY_j-a^2 Q_j/2)$ 在子层的条件均值不增加。首次越界即停，未越界则到叶子。取 $a=b/v$，正负方向相加。MirrorTree.lean 中的 hit 是首次满足两个条件的分支比例，tail 对应单侧版本。有限树结论与解析数论输入分开。

由 (4) 直接得到可观测的尺度抵消判据。把 $v_0<Q_j\le v_1$ 二进分组，$K=\lceil\log_2(v_1/v_0)\rceil$，则
$$\Pr\{\exists j:\ v_0<Q_j\le v_1,\ |Y_j|>u\sqrt{Q_j}\}\le2K e^{-u^2/4}.$$
故当 $v_0=1,v_1=C L^5$，任意固定 $0<\theta<1/2$，除比例 $O(\log(2L)\exp(-L^{2\theta}/4))$ 外，所有满足该范围的前缀同时有 $|Y_j|\le L^\theta\sqrt{Q_j}$。若 $Q_j\le1$，另由 (4) 得同类的加性误差 $L^\theta$。这是物理侧的几乎处处版本。它与原稿 lemmaN_anti_alignment.md 里逐点频率壳的引理 K 有不同的分解和量词。

## 3. RH 输入和确定性预算

记 $F(k)=\sum_{i\le k}f(i)$，非正处为零。RH 下 Cramér 均方 $\sum_{k\le x}F(k)^2\ll x^2$。因此
$$\sum_{n\le m} S(n)=\sum_{i=0}^m F(i)F(m-i)\ll m^2$$
（这里及下文对带符号和的界取绝对值）。端点相减给 $|M_0|\ll1$。由 TruePersistence §1 的 RH 短区间估计
$$\sum_{i\le4X}B_h(i)^2\ll Xh(1+\log(4X/h))^2$$
对 $h\le X/8$ 成立，更长的 h 直接对 $F(i)-F(i-h)$ 用 Cramér。代入 (3) 用 Cauchy–Schwarz，两边有关正指标均不超过 4X。因此 $|d_j|\ll(j+1)^2$，$Q_J\ll (1+J)^5$。取 $b\asymp BL^2$ 得 (1)，也适用于 $\max_j |M_j|$。更一般地，对任意父节点以下从深度 r 到深度 k 的过程，预算仅需 $C\sum_{r\le j<k}(1+j)^4$，与到达父节点前的路径无关。

## 4. 首次越界把均方因子乘进尾界

在单块上令 $b=BL^2$，暂设 B 大于充分大的绝对常数。首次到 $|M_j|\ge b/2$ 的节点互不包含。由 Jensen，它们的总概率至多 $4\mathbb E M_J^2/b^2$。每一步至多 $C_0 L^2$，故到达时 $|M_j|\le3b/4$。在每个这样的节点下重新使用 (4)，继续到 $|M_k|\ge b$ 需要偏移至少 $b/4$。条件概率至多 $2\exp(-c B^2/L)$。相乘得
$$\Pr\{\max_j|M_j|\ge BL^2\}\ll \frac{\mathbb E M_J^2}{B^2L^4}e^{-c B^2/L}.\tag{5}$$
有界 B 直接用 Jensen 并调整常数。对覆盖 $[\sqrt Z,Z]$ 的所有二进块求和，$X\asymp n$，$L\asymp L_Z$，$\sum_X\mathbb E M_J^2\ll\sum_{\sqrt Z/2\le n\le2Z}|S(n)|^2/n^3\ll L_Z^5$，最后一步用 OddLogRMS 的固定下幂版本。这证明 (2)。

更直接的高矩形式为任意实 $p\ge 2$，
$$\frac1{\log Z}\sum_{\sqrt Z\le n\le Z}\frac1n
 \left(\frac{|S(n)|}{n\log^2(2n)}\right)^p
 \ll (C\sqrt{p L_Z})^{p-2}.$$
对 $p\ge3$ 可由 (2) 的层饼积分与 Gamma 界得到；$2\le p\le3$ 用二阶和三阶矩插值。特别地四阶矩上界为 $O(L_Z)$，直接把二阶矩和 $O(L_Z)$ 的归一化逐点界相乘只能给 $O(L_Z^2)$。

## 5. 定位仍待证明的点态问题

以 $B=L^{1-\delta}$ 为例，若某个叶子有 $|S(n)|\ge BXL^2$，取 $D=C_0L^2$，则该路径上必有
$$\sum_j |d_j|\ge BL^2-O(1),\qquad Q_J\gg B^2L^3.$$
第二式由 Cauchy–Schwarz。进一步，以叶子的最终符号为正方向，至少 $cB$ 层的实际增量同向且 $\ge c B L$，因为更小增量总和至多 $JcBL$，大增量每次不超过 D。这是对同一条嵌套路径的真实素数反射相关的必要条件。独立处理每一层的例外集合会丢掉嵌套条件。

纯树反例说明剩余距离。只在全右路径的深度 j 节点取 $d_j=(j+1)^2$，其余节点取 0，根为零。此时 $\mathbb E Q_J=\sum_{j<J}2^{-j}(j+1)^4=O(1)$，最右叶子仍达 $\asymp J^3$。所以即使把总体均方大幅改进，仍须用 (3) 中不同父节点由同一 Λ 生成的约束。这个例子只反驳抽象树推理。

## 6. 消去二进制路径，得到局部平方判据

还有一个逐点推论。固定 $n\in[X,2X)$，对每个 $r=0,\ldots,X-1$ 以 $[n-r,n-r+X)$ 为根区间，沿 n 所在路径展开。根均值除以 X 后一致为 $O(1)$，由第 3 节的前缀恒等式给出。式 (3) 定义 $d_h(m)$，在每层 $h=X/2,X/4,\ldots,1$，包含 n 的父节点中点为
$$m=n+h-(r\bmod 2h).$$
所以平均后这一层恰好均匀遍历 $m=n-h+1,\ldots,n+h$。取
$$\mathcal Q(n)=\sum_h\frac1{2h}\sum_{m=n-h+1}^{n+h}|d_h(m)|^2.$$
在每条路径上用 Cauchy，再对 r 平均，严格得到
$$ (|S(n)|/X-C)_+^2\le J\mathcal Q(n).$$
因此只要对所有 n 有 $\mathcal Q(n)\ll L^{5-2\delta}$，就得到 $|S(n)|\ll XL^{3-\delta}$。目标 $XL^2$ 对应充分条件 $\mathcal Q(n)\ll L^3$。大峰要求在与各层尺度匹配的整个邻域里有足够平方质量。此处允许每一层的中心不同。不能把全区间均方直接换成这些局部均方。

保留符号则更精确。令 $g_h(n)=(2h)^{-1}(\sum_{m=n-h+1}^{n}d_h(m)-\sum_{m=n+1}^{n+h}d_h(m))$。有
$$S(n)/X=O(1)+\sum_h g_h(n),\qquad
g_h(n)=\frac1{2h}\sum_{k=0}^{h-1}(d_h(n-k)-d_h(n+1+k)).$$
可把上述平方判据中的 $\mathcal Q$ 进一步降为
$$\mathcal Q_{\rm odd}(n)=\sum_h\frac1{4h}\sum_{k=0}^{h-1}|d_h(n-k)-d_h(n+1+k)|^2\le\mathcal Q(n).$$
因此在局部关于 $n+1/2$ 对称的镜像能量会精确消去。剩下的是同宽镜像相关的反对称部分。这一步不需要 RH，除根均值的常数界外均为有限恒等式。

## 7. 复核与使用

- GitHub 方法参考 [FormalMartingales 的指数越界引理](https://github.com/Robby955/formal-martingales/blob/1e49307ce983fe472b35400a79052bb607298123/FormalMartingales/Martingale/Concentration.lean)。本地直接对二叉树归纳，未引入外部仓库依赖。
- MirrorTree.lean 用 verify-MirrorTree.ps1 在本机 Lean 4.36 和项目 Mathlib 环境通过，类型和公理打印在 MirrorTreeVerified.out。公理为 propext、Classical.choice、Quot.sound。仅核验 (4) 的有限树单侧界；真实算术的代入、RH 输入、(1)(2) 与第 6 节仍在纸面层面。
- MirrorTreeCheck.py 需要 NumPy。先以小整数精确复核 (3)，再对真实 Λ 用 FFT 计算有序三角和，逐层抽查第一个父节点的镜像公式、全叶路径重建和总体方差恒等式。浮点实验仅检验实现。
