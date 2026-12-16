# 三角和 Haar 归约：用真实素数支撑再扩大间距

## 结论与边界
这是本方向前三步的合并源码。入口 TriangleSharp.BluePrimeGap.arithmetic_transfer。首行只导入现有项目的 TriangleHaarFar；不需要另外加载前两份增量。编译工具为 Lean 4.36.0。十八项 #print axioms 输出只有 propext、Classical.choice、Quot.sound。结论依赖显式 SelbergInput C；它不是 RH 已在 Lean 导出的结果，不声称整题已证。

令 A(N)=Σ_{a,b≥1, a+b≤N}(Λ(a)−1)(Λ(b)−1)。沿用原项目 admissible N L，X=cutoffH L。固定非负 C,A₀ 且 SelbergInput C。对 N≥16、J≤L、H=2^J、8H≤N，取整数 1≤G≤H，使

    HG ≤ N(log N)²,    (L−J)(1+log(N/H))² ≤ A₀(log N)².

对 h=2^k，0≤k<J，取 M=N、N−h、N−2h。以 i 与 M−i 为两个窗口终点，两者均须 >X。定义相邻窗差为右 h 项中素数的 log 权重和减去左 h 项中的，展开这两个窗差的乘积，再只保留 |p−q|>G 的有序素数对。分别按 11、8、2 合并，对每层除以 12h，再对 k 求和，记作 W。严格有：

    |A(N)−W| ≤ K(C,A₀) N(log N)².

precise 验证了过滤谓词对真实素数对恰好是上述严格间距。与先前按整数位置删除的尺度预算 2^J(2G+1)≤N 不同，现在是 HG≤N(log N)²。这一改进利用的是实际算术权重，不是调小常数。

## 证明

1. 保留 Selberg 原有的 log(N/h)，从离散增量平方和得到粗层 k≥J 的预算 63 C N (L−J)(1+log(N/H))²。原项目的两端及高次素数幂替换仍支付 O(N log² N)。
2. 对距离 R=N−m+1 的反对角线 m，固定 h 和 M 后窗口偏移至多 R 对，且有贡献必 R≤6h。势函数 P_k=min(6,R/2^k) 给出逐层支付 2(P_k−P_{k+1})，总和至多 12。故删除任意逐行集合 S(m) 的代价 ≤21(log N)² Σ_m #S(m)。
3. 取 S(m) 为 N≤m+3H、p+q=m、p,q 为素数、|p−q|≤G 的有序对（用 p 编码）。每个实际命中的 m 自动满足上述下界。此时 p,q≥N/4≥√N。对每个 j=0,…,G−1，令 i=max(p,q)+j。这样 p,q 同属 (i−2G,i]，且 i 在 [⌊N/2⌋−2H,⌊N/2⌋+2H] 中。映射 (m,p,j)↦(i,p,q) 单射。若该窗中 ≥√N 的素数数目是 b_i，则

    G Σ_m #S(m) ≤ Σ_{i 中心} b_i².

4. 每个此类素数的 Λ 权重至少 log N/2。因此 b_i²(log N)² ≤ 8(win raw N (2G) i)²+32G²。只把**中心化**的平方项扩展到全长，用原 Selberg 输入；未中心化的 32G² 项只计至多 5H 个窗口。得到

    (log N)² Σ_m #S(m) ≤ 512 C N(1+log N)² + 160 HG.

结合第 2 步和 HG 预算，删除误差 ≤(96768C+3360)N(log N)²。注意这里是对全部细层的绝对误差求和。

## 参数应用（纸面推论）
充分大 N 时，t=(log N)^(2/3)，取 J=⌊log₂(N exp(−t))⌋、G=⌊exp(t)(log N)²⌋。此时 H≤N exp(−t) 且 H>N exp(−t)/2，故 HG≤N(log N)²，G≤H，8H≤N。由 admissible 有 N≤4(1+log N)² 2^L，故 J≤L。又 L−J≤1+t/log 2，1+log(N/H)≤1+t+log 2，所以第二预算为 O(t³)=O(log²N)。
剩余真实素数对一律满足 N−3N exp(−t)<p+q≤N、|p−q|>⌊exp(t)(log N)²⌋。

**未闭合**：剩余窗口的有符号素数相关仍需 O(N log² N)。即便近对角线带已扩大，远离对角线的实际有符号相关不能通过单独对每层取绝对值得到。还须从 RH 形式化推出 SelbergInput 或找到独立替代。

## 复验
在原 TriangleDec12 的 TriangleHaarFar.olean 和关联库已构建的前提下，PowerShell 在解压目录执行：

    ./verify.ps1 -TriangleDir '.../work/TriangleDec12' -WorkRoot '.../work'

WorkRoot 包含 lean-toolchain/lean-4.36.0-windows 和 goldbach-work/lean/.lake/packages。其他系统可把原项目和 Mathlib 4.36 加入 LEAN_PATH，再运行 lean -j2 BlueArithmeticGap.lean。仅使用此合并文件，不要再重复加载 BlueWideHaar 和 BlueTotalHaar。
