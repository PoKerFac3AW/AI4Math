# 三角和・第 5 路・新结果 02：无条件完成极短窗口

在第一包的双二进归约之上，已用 Lean 完成一段**真正不依赖 RH** 的 Selberg 方差估计。

- short_bound：所有正整数 h ≤ M、h ≤ 1+log(M/h)，离散增量平方和 J(M,h) ≤ 40 M h (1+log(M/h))²。除了 Mathlib 中的 Chebyshev ψ 上界，不假设新的数论猜想。先用 Cauchy–Schwarz 把每个增量的平方放到 h 倍的原始平方和，交换 j、i 的次序，应用既有 Chebyshev 二次量界，得到 J(M,h)≤20Mh²log(2M)。由 h 的条件有 log(2M)≤2(1+log(M/h))，结论即得。
- reduced_grid_iff：一般 Selberg 方差界等价于只在长窗口 h > 1+log(M/h) 且 M,h 都是二的幂时建立离散界。此处等价指“存在统一常数”的两个命题等价。
- 文件 TriangleShortGrid.lean 是独立只依赖 Mathlib 的完整复验版，包含上一步和原工程已有的 log_lower、cheb；新增末尾 err_step、J_short_raw、short_bound 和 reduced_grid_iff。使用 Lean 4.36.0 及原工程对应 Mathlib，运行 lake env lean TriangleShortGrid.lean；退出 0，日志见附，#print axioms 仅标准三公理。
- 仍未从 RH 推出长窗口方差界，仍未证明全局有符号剩余项，不能作完整三角和定理提交。
