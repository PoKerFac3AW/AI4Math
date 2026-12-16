# Goldbach 三角和 / AH / Montgomery：交接索引（2026-12-13）
任务：L-goldbach-centered-triangle-log-saving。设 S(N) = Σ_{a,b≥1, a+b≤N}(Λ(a)−1)(Λ(b)−1)。原目标是在普通 RH 下对每个 N 证明 |S(N)| = O(N log² N)，最终通过 Lean 核验。当前未完成；未证明或推翻 AH、Montgomery 配对相关猜想。
推荐阅读顺序（旧 ZIP 是经核验的阶段快照，不是当下工作目录中可能继续修改的草稿）：
1. Stage63：BlueRHTriangle.maximal_average（每个二进尺度取最大再平均）；uniform_of_central（仍需 Central 输入）。另含 Lean 的真实局部归约。区分形式化条件推导和整题。
2. Stage86：实际 Λ 的强峰总量、高频均方，以及真实窗逐共同因子取正平方多损一重对数的下界。这不是原带符号三角和的反例。
3. Stage89–90：在固定中心控制完整分母方块、部分跨界；平方区域外，两边分母都大且接近的配对仍未一般解决。Stage92 是均方的反向窄带归约。
4. Stage93：Haar 同宽平方的均方归约；TrueTrace 保留真实未满周期核并诊断旧谱估计的预算缺口。
5. Stage94：Hecke 成组纸面界仅覆盖确定因子筛，保留原硬截断及全部公因子，不涵盖两个约 T^(2/7) 的素因子乘极小余因子的难块。GL1 是原真实权的 Mellin/字符恒等式，独立硬截断仍有修正，不是解析上界；附件 Lean 只核有限角色正交和局部代数。十二素数六环：重复素数项受控，全异带相位主环待估。ActualProgressionRank 是均方的双向判据，尚未证明存在好步长；Lean 仅核有限平移 Gram 不等式。MirrorHalfGridTrace 是 AH 的半格测试，需在真实零点上证明严格偏离；没有得到证伪。
建议接手：先核验能否在原固定 N、原硬边界下保留两侧大分母的相位与符号，不重复穷举分割。若试 AH 或 Montgomery，先核具体量词与真实 ζ 输入，不把模型、均方或数值结果当逐点证明。区分普通 RH 和额外的 Dirichlet GRH。
