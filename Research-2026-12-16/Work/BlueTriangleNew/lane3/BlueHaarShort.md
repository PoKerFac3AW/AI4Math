# 剔除真实素数 Haar 细尺度 h ≤ log² N：无需 RH

## 结论

在原项目 TriangleSharp 记号下，X 是物理端点的截断值。存在绝对常数 K>0 与 Y，N≥Y、6·2^J≤N、2^J≤X 时，

    ∑_{k<J} |primeHBand N X (2^k)| ≤ K N (9·2^J + 1 + log N).

取 2^J 为严格大于 log² N 的最小二次幂，即可覆盖 h≤log² N 全部 Haar 细层。Haar_short_log_sq 使用明确条件 2^J≤2·log² N；不需要 RH。这里 k<J，h=2^k，M 取 N,N−h,N−2h，物理坐标 i,M−i 均须 >X。不包含更大 h 的有符号和估计。此前 BlueCut-high.md 曾用筛上界研究频谱高通，当前是直接针对真实素数 Haar 各层绝对值之和的 Lean 证明。

## 素数对的短区间上界

1. BluePair.lean 的 CentralSelberg.all_pair_upper 保留 Selberg 筛给出的**全部有序素数对基数**上界：对足够大偶数 m，#{(p,q):p+q=m} · log² m ≤ C m S(m)。不是把中央三分之一区间的结论外推。证明直接截取原有筛在限制到中央三分之一区间之前的强结论，奇数 m 只可能有 p=2 或 q=2。
2. 对每个 p>2，将 (p−1)/(p−2) 分成 (1+1/p) 乘修正因子 p(p−1)/((p+1)(p−2))。修正因子 ≥1，可以从素因子扩展到全部整数 3…N，望远镜乘积为 3(N−1)/(N+1)≤3。因此对 0<m≤N，
   
       S(m) ≤ 3 ∏_{p|m,p>2} (1+1/p) ≤ 3 Σ_{d|m} 1/d.

   调用 TrianglePrimitive.dw_average 得长度 H 的区间总和 O(H+log N)，不要求每个 m 的奇异级数有常数上界。
3. Haar 乘积展开后，非零素数对满足 m=p+q=M−d−e，0≤d,e<2h，故 N−3·2^J<m≤N。一次性取这整条带中的所有有序素数对，借助 BlueTotal.adaptive 给每个有序对跨尺度只收费一次。内部误差估计未使用跨行的符号抵消，但此文件的正式结论是每层先求和再取绝对值，未把任意掩码的强化当作已证。

## 来源和复验

- BluePair.lean 改编自 CGandGameEngineLearner/goldbach-proofs 仓库 lean/Conjectures/Goldbach/CentralSieveUpper.lean。工作树 HEAD cabe678014f9b023a86f9b76210a5e03327bc8f5，原文件最后变更 bda6b09d27a8fb11511be83d7b648d1b9a91e6c5，无本地修改，原始 SHA256 5287C558BE3035BF1D97C594FDF0405A9546F3BE4E8CE3BC7166F188B5A3EB43。保留上游注释及 Apache License 2.0。其内部适配了 OpenAI openai/math，版本 3344da59991ed94f9ba711217b29c1d760badfa6，lean/OAI/NumberTheory/EgyptianFractions 下的有限筛与光滑数 Euler 乘积估计。
- Lean 4.36.0，配置原项目对应 Mathlib 和当前目录为 LEAN_PATH。已构建 TriangleDivMean、TriangleHaarFar 与 BlueArithmeticGap 后，先 lean -j2 -o BluePair.olean BluePair.lean，再 lean -j2 -o BlueHaarShort.olean BlueHaarShort.lean。两次退出码 0，BluePair.out 中有旧语法弃用提示；所有打印的定理仅有 propext、Classical.choice、Quot.sound 三条标准公理。
