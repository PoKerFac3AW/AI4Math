# 三角和・第 5 路・新结果 01：把 Selberg 方差降为双二进网格

**级别**：核验通过的独立解析归约，不是主定理的完整证明，也不是从 RH 形式化推出 Selberg 方差。

- DyadicStandalone.lean 只依赖 Mathlib。Lean 4.36.0、匹配项目的 Mathlib，在环境中运行 lake env lean DyadicStandalone.lean。正文开头 err、Jbound、deltaPsi 和积分离散化复用原项目 TriangleSelbergBridge、TriangleOneInput、TriangleSelbergIntegral，后续 BlueDyadic 是新证明。
- DyadicInput.lean 为原工程接线版，使用上一轮 TriangleHaarFar 等原始 .olean 环境，在 TriangleDec12 加入 LEAN_PATH 后执行 lean DyadicInput.lean；它在独立版之外把结论接入冻结题目的等价归约，不需要同时导入两个版本。两个日志均为 Lean 4.36.0 真实退出码 0；#print axioms 仅三条标准公理。
- 文献对齐：[Goldston–Yang, Lemma 6 (6.4), p.6](https://arxiv.org/pdf/1601.06902#page=6) 给出在 RH 下、1≤h≤x 的积分界 J(x,h)≪xh log²(2x/h)。gy64_to_selberg 只使用整数参数 x=M，log 2≤1，常数无需放大。原文是纸面数学，未作为 axiom 置入 Lean。
- 新定理 selberg_grid_iff：只需 M=2^k，h=2^d，0≤d≤k，证明对所有此类 k,d 成立的离散增量平方和 ≤ C M h (1+log(M/h))²，即推出所有整数 M,h 的连续积分版本，显式常数 311040 C。正向无损。没有增加 log 次数。
- 证明：在固定 T=2^(⌊log₂M⌋+2) 上选择 h 的最大二进块 H，剩余 r=h−H<h/2。先放 r，再平移 H；由非负性，平移后长块费用不超过 J(T,H)。权重 w(T,h)=h(32+log(T/h))²；log² x≤4x 导出 w(T,r)≤(2/3)w(T,h)、w(T,H)≤2w(T,h)。Young 分拆系数 5/4 和 5 后，(5/4)·60·(2/3)+5·2=60，归纳闭合。T≤4M 并还原对数得到 60·4·36²=311040。
- 仍缺 RH 推出双二进方差的无外部假设 Lean 证明，以及各尺度剩余有符号相关的全局界。仅靠文献这一界无法自动省掉最后一个对数。

