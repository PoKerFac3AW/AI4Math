# Goldbach 三角和：截去粗尺度，并把近对角线带宽提高到次指数级

## 已核验的内容

入口是 BlueWideHaar.lean 的 TriangleSharp.BlueWide.wide_transfer、wide_uniform。
这是在原 TriangleDec12 项目上使用的增量补丁，不是整题的证明或官方投稿。本机 Lean 4.36.0 只引用三个标准公理。保留原来唯一的解析前提 SelbergInput C（C 非负）；没有在 Lean 中从 RH 证明它。这个输入只用于推导下面的**归约**，不是剩余有符号估计。

令 A(N)=Σ_{a,b≥1, a+b≤N}(Λ(a)−1)(Λ(b)−1)，取 N≥3，L 满足原项目 admissible N L，X=cutoffH L。固定 0≤J≤L，取每个反对角线 m 上一个集合 S(m)，至多 B 个位置，满足 2^J B≤N。在 k<J、h=2^k 的各层，只保留 i>X 且 M−i>X 的两个相邻窗之差的乘积。展开为有序素数对 p=i−d、q=M−i−e，其中 0≤d,e<2h，符号各由所在半窗给出；删除 p∈S(p+q) 的项。在 M=N,N−h,N−2h 分别用系数 11、8、2 加权，除以 12h 然后对 k 求和。记所得的量为 W，即 Lean 的 wide。

原项目以 L 控制截断高度并以 log²N 控制近对角线删除宽度。现在把物理截断 X 与最高保留尺度 2^J 解耦。已核验：

    |A(N)−W| ≤ K N log²N + 63 C N (L−J) [1+log(N/2^J)]².

K 与 N,L,J,B 和具体的删点方式无关。若取 S(m) 为 |p−q|≤G 的位置，B=2G+1 够用。只要 (L−J)[1+log(N/2^J)]²≤A log²N（A 为固定常数），误差即为 O_(C,A)(N log²N)。

## 为什么有改进

fine_energy **不把** log(N/h) 粗化成 log N。利用原项目的离散 Selberg 分解与前缀平方和界，得到长度 h 的原始窗口能量 ≤9 C N h [1+log(N/h)]²。Haar 差的能量至多再乘 4；反射乘积用 Young/Cauchy；三项系数和 21 除以 12h，得到 63 C N [1+log(N/h)]²。于是只在粗段 k∈[J,L) 花费这个逐层绝对值预算，得 coarse_cost。其余细段用原项目的 haar_transfer 移走素数幂和端点；对每个偏移每行至多删 B 个位置，逐层删点代价 ≤7·2^k B log²N，故 drop_cost ≤7N log²N。wide_transfer 合并以上三项和原 cubic_target 的两端误差。

## 参数选择（下面是纸面推论，不是单独形式化的极限命题）

对充分大 N 取 t=(log N)^(2/3)，J=⌊log₂(N exp(−t))⌋，G=⌊(exp(t)−1)/2⌋。
由于 exp(t) 最终大于 4(1+log N)²，有 2^J≤N exp(−t)≤2^L，从而 J≤L。
2^J(2G+1)≤N。又 2^J>N exp(−t)/2，2^L≤N，故
L−J≤1+t/log 2，而 1+log(N/2^J)≤1+t+log 2。两式相乘（后者平方）为 O(t³)=O(log²N)。
因此可以**同时**去掉所有 h≥N exp(−t) 的粗尺度，并把 |p−q| 的删除宽度从 log²N 提高到约 exp(t)/2。在剩余项中连 p+q 也限在 N−3N exp(−t)<p+q≤N（因 0≤N−M≤2h 且 d+e<4h，h≤2^(J−1)）。

## 尚缺什么

对保留下来的有符号素数对和 W 仍然需要 O(N log²N)，尤其是同量级而不接近对角线的交叉项。逐项绝对值并没有得到这一步。另需从 RH 在 Lean 中推出原来的 SelbergInput，或提供等价替代。没有使用假设性结论替代这两个缺口。

## 复验

本包为已有 TriangleDec12 的增量；其中 TriangleHaarFar.olean 及其依赖须已按原项目构建。本包不用改动原目录。PowerShell 在解压目录中执行：
    
    ./verify.ps1 -TriangleDir '.../work/TriangleDec12' -WorkRoot '.../work'

WorkRoot 是装有 lean-toolchain/lean-4.36.0-windows 和 goldbach-work/lean/.lake/packages 的工作根。其他系统请将原项目与 Mathlib 4.36 库加入 LEAN_PATH，再运行 lean -j2 BlueWideHaar.lean。Lean 原始核验输出保存在 BlueWideHaar.out。
