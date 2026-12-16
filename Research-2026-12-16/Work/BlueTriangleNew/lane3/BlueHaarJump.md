# 单跳域：六个实际素数端点之一跳变的行

BlueHaarJump.lean 中 RH_jumps：记 h=2^k，M=N,N−h,N−2h，i+j=M，X 为物理截断。E(M) 包含 i,j>X 且 i,i−h,i−2h,j,j−h,j−2h 中至少有一个是素数的行。D(i)=最近 h 个整数中素数 log p 之和减去再往前 h 个整数中素数 log p 之和。定义 S(M)=Σ_{i∈E(M)} |D(i)D(j)|。

在 RH 下，存在绝对 K>0、T₀。对 N≥2、T≥T₀、B≥0、log N≤B log T、J≤⌈log₂N⌉、2^J≤X，有

    Σ_{k<J, T²≤2^k} [11 S(N)+8 S(N−h)+2 S(N−2h)]/(12h)
      ≤ K B N log²N.

因此固定 α>0 时可取 T=⌊N^(α/2)⌋、B=4/α，对充分大 N 覆盖 h≥N^α 的所有层。这一参数选择为纸面说明；精确机器命题用 T,B。估计的是整行乘积的绝对值，不把它误作展开后每个素数对的绝对值。与近对角、短带删除合用时，应先在完整 D(i)D(j) 上使用行掩码，再用 BlueMask.uniform_drops 统一支付掩码下的两类删点成本。

## 证明要点
1. 由移位区间的一维 Brun–Titchmarsh 上界，每个长度 T 的窗口里最多 600T/log T 个事件。反向端点同样通过单射计数；自然数减法不会产生多重原像，因为结果是正素数。
2. 对事件行 i，附近 i≤j<i+T 的全部位置仍满足 X<j≤N：另一端 >X，且 T≤h。每个半窗前后移除、添加的权重至多 (j−i)log N，故 |D(i)−D(j)|≤4(j−i)log N。平均 D(i)²≤2D(j)²+32h log²N。用第一步计数，只有 1/log T 密度的能量需要支付。
3. 同一个 E 在 i↔M−i 反射下不变，所以两边的平方和同时稀疏，|ab|≤(a²+b²)/2 完整省去一 log。未使用只省平方根的单边 Cauchy。这里的 D 已是纯素数，不含素数幂；回到原始 Λ 时必须沿用已有 Haar 转换预算。
4. 仍剩大尺度的非端点行、较小尺度以及全局有符号问题；没有证明全部目标。

## 复验与来源
BlueBrun.lean 保留 CGandGameEngineLearner/goldbach-proofs 提交 cbc50640996a5a6369f6559695539366ca8a0263 的 lean/Conjectures/Goldbach/KcDeviationComparisonEquivalence/IntervalSieve.lean 一维部分（原 SHA256 2F005088AF5A2A09D97C6D2C1D122D92E121EB51A7DDE2660D84FED1EA1BC2B8），改 import BluePair；Apache 2.0，沿用 LICENSE-BluePair。在相同工具链编译 BluePair、BlueHaarMask 后，运行 lean -j2 -o BlueBrun.olean BlueBrun.lean 再 lean -j2 -o BlueHaarJump.olean BlueHaarJump.lean。两文件均退出 0，打印的公理只有三条标准公理。