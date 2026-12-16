# 将短反对角带、近对角和素数计数行筛选合并到同一个真实 Haar 余项

## Lean 结论

BlueHaarMask.lean，只导入 BlueHaarShort 和 BlueCountRH。主定理 TriangleSharp.BlueMask.RH_joint：若 RH 成立，对固定 A≥0 存在 K>0 与 Y，对所有满足以下条件的整数 N,L,J,G,H，

    N≥max(Y,16)，admissible N L，N≤(2^L)²，
    J≤L，8·2^J≤N，1≤G≤2^J，2^J·G≤N log²N，
    6H≤N，H≤2 log²N，
    (L−J)·(1+log(N/2^J))²≤A log²N，

有 |A(N)−joint(N,L,J,G,H)|≤K N log²N。A(N) 是原 Λ−1 三角和。注意 H 在这个文件专指贴近 p+q=N 的短带宽参数，粗尺度高度是 2^J；不要跟别处的 H 记号混淆。

## 剩下什么

记 X=2^L，U=log N。对 k<J，h=2^k，M=N,N−h,N−2h，i+j=M，i,j>2X。先用完整的两侧素数计数行筛选：

    W_t(i)=#{p 素数 : i−t<p≤i} − Σ_{i−t<a≤i} 1/log a，
    Δ(i)=2W_h(i)−W_{2h}(i)，P(i)=log(i)·Δ(i)。

保留 U|Δ(i)Δ(j)|>h、(UΔ(i))²>h、(UΔ(j))²>h，且 |P(i)|<U|P(j)| 与 |P(j)|<U|P(i)| 同时成立的行。筛选后**仍用真实 log p · log q 乘积**，不是用近似计数模型代替它。

逐行展开 d,e=0,…,2h−1，p=i−d，q=j−e 都为素数。d<h 取正号，其余取负号，e 同理。删除 |p−q|≤G 或 p+q>N−3H 的有序对。于是所有非零项都满足

    N−3·2^J < p+q ≤ N−3H，|p−q|>G，h>H/2.

最后一项因为 N−p−q=(N−M)+d+e<6h，同时 N−p−q≥3H。取 H=⌊2 log²N⌋ 可排除 h≤⌊log²N⌋。M 的权重为 11,8,2，和除以 12h，最后按 k 求和。

## 为什么能安全合并

- adaptiveW 在最内层就把额外行权 w(h,M,i) 以 |w|≤1 估计，没把原来有正有负的总和当成子集上界。每个和 m 的有序对仍由同一个望远镜预算控制，跨尺度只付一次。
- choose_transfer 在被筛掉的行运用 BlueCount.row_cost；保留行误差为零。筛选用的完整窗口统计在删除有序对之前计算。
- uniform_drops 对两类被删素数对取并集，并用两个已证基数预算，不使用两者独立性。窄和带使用无条件 Selberg 素数对上筛；近对角使用 RH 下的短窗方差。
- RH_joint 用 RHFar 的 RH_selbergInput 和 BlueWide.wide_transfer 链接精确原命题。程序中参数条件和误差结论已形式化，非零支撑的上述解释由定义直接推出。尚无保留项的有符号估计，不能当作整题已解。

## 复验

先在对应 Lean 4.36.0 / Mathlib 编译前置模块 BlueHaarShort 和 BlueCountRH（及它们的依赖），然后在已配置 LEAN_PATH 的目录中运行 lean -j2 -o BlueHaarMask.olean BlueHaarMask.lean。退出码 0，四条打印结果均只有 propext、Classical.choice、Quot.sound。