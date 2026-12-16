# Goldbach 三角和：逐行自适应删除的总预算

新文件 BlueTotalHaar.lean。Lean 4.36 本机通过。仅用原 TriangleDec12 项目中的 TriangleHaarFar 及其依赖，不需要第一包。下列不等式无需 RH，也无需 SelbergInput。

## 已交叉核验的结论

令每个 m∈{0,…,N} 有任意有限集合 S(m)，表示希望删去满足 p+q=m、p∈S(m) 的有序对。取 2·2^k≤X（对每个 0≤k<J 均成立）。记 T_k 为原 primeHBand 层，T'_k 为删去这些有序对之后的 farHB 层。这些层都是原项目的同一 11、8、2 加权 Haar 反射和。严格得到

    Σ_{k<J} |T_k−T'_k| ≤ 21 (log N)² Σ_{m=0}^N #S(m).

特别地允许 Σ_m #S(m)≤N，无逐行相同上界的要求。与前一个包中 2^J sup_m #S(m)≤N 相比，可以把想删除的异常集中在任意子集上，不因其他行的空位而受损。

## 不重复收费的机制

给定 m，设 R=N−m+1。一层内 h=2^k，M=N、N−h 或 N−2h。对固定窗口偏移 d,e∈[0,2h)，有 m=M−d−e，d 一旦选定 e 就唯一，且 d≤R−1。因此一条反对角线在每个 M 上至多有 R 组偏移；若有命中必有 R≤6h。每组偏移内 i↦i−d 单射，每个被删点的绝对代价 ≤log²N。

定义 P_k(R)=min(6, R/2^k)。若有命中，则 R/2^k=2(P_k−P_{k+1})，若无命中右边仍非负。故所有层上归一化（除以 h 后）的偏移数合计至多 12。对三种 M 应用上述逐层控制，再乘以 (11+8+2)/12 得到常数 21。pay_total、count_hits、strip_term、one_shift、one_layer、adaptive 六项都有 #print axioms 记录。

## 应用与边界

例如任取 h₀，把全部删除预算集中到最后 h₀ 条反对角线上，每条可以删除 floor(N/h₀) 个位置。或令 B_r=floor(N/((r+1)(1+log(N+1))))，r=N−m，按调和级数上界 Σ B_r≤N；于是越贴近 p+q=N，允许剔除的例外越多。这里没有得到其余素数对的符号抵消，也没有证明原完整命题。应用示意为纸面推论。

## 复验

本包为现有 TriangleDec12 项目的增量；先确保原 TriangleHaarFar.olean 及 Mathlib 4.36 可用。PowerShell 解压目录中：

    ./verify.ps1 -TriangleDir '.../work/TriangleDec12' -WorkRoot '.../work'

WorkRoot 是装有 lean-toolchain/lean-4.36.0-windows 和 goldbach-work/lean/.lake/packages 的工作根。其他系统可将原项目和 Mathlib 加入 LEAN_PATH，再运行 lean -j2 BlueTotalHaar.lean。未对原项目作改动。
