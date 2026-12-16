# LocalCRT 与 Rebalanced：同一选择下的低导子

使用 AH_NewObservable.LocalCRT (1)，只取 r∤k a' c' l A，保留原始高度与双驻相截断。令 Z 为 (1) 在全部原标签的总和，Z_hi 仅保留 (r,q)=1、q>T^(1/2−η) 的导子，0<η<.1 固定。则
    Z−Z_hi = Pδ^sel(T)+O_{η,H,δ}(L^−H)，    limsup_T |Pδ^sel(T)|≪δ
对任意 H>0 成立。Pδ^sel 指同一选择下的全局主角色，不是 LocalCRT (2) 的 χ₀ 项。无需 RH。证明如下。

1. 主角色：在 AH_ArithmeticDual.Principal §§3–5 固定 p,r 后，条件 r∤k a' c' l A 只改变强制素数 r 这一处局部表。此处两端外积的 r 赋值恰为 (0,1)，只留下 r 被分配到 J,R,S,E 之一的项。每项大小 O(1/r)，正实部平移最多付 exp(O(log r/L))，局部抽取修正一致有界。所有普通素数的有符号表不变，于是该稿 (6)–(8) 的积分界原样适用。不能仅以 r|g 稀少为由去掉其余情形，因为 1/g 可能只付一次 1/r。

2. 低导子 q≤L^B 非主：AH_ArithmeticDual.LowConductors §3 在指定 k,r,a',c',g 后，可直接要求 r∤ka'c'g。因 r|M 且 (N,M)=1，自动 r∤lA；q<r 自动成立。没有新限制进入长变量求和。

3. 中导子 L^B<q≤T^(1/2−η)、r∤q：在 AH_ArithmeticDual.Rebalanced 式 (3) 后固定 g,J,R,S,E。由 M=qJRSE，r 必然是 JRSE 的素因子，且恰一次。先枚举 JRSE 中 T^.35 以上的这些素因子 r，仅 O(1) 种。保留 r∤g，并仅在 q 外权保留 r∤q；在 gM=kra'c' 的标签分解中指定该 r，自动 r∤ka'c'。另一端 (N,M)=1 自动强制 r∤lA。故直接约束只有固定模 JRSE 的原互素条件，绝无随 q 变化的附加内系数。Rebalanced §§2–4 的拆叶、长自由标签估计、大筛与误差求和不变。特别 q 外的筛选只在取绝对值前保留；延长大筛的非负平方和时可以去掉它。

以上 (1)–(3) 是证明步骤，非额外的投影分量。结论使 LocalCRT 的整体等式在先 T 后 δ 的极限中精确定位到高导子、r 局部主分量；不说明其本身已小。
