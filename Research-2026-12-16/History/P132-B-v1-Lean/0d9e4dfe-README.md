# P132：内部边数上界 v1

- ProofMesh 冻结节点：`L-erdos-p132/p132_interior_edge_budget`（v1）。
- 文件：`P132B_v1.lean`。最终定理：`BlueP132V1Assembly.p132_interior_edge_budget_v1`。
- 证明按直径边图是否包含奇环分两支，证明内部点之间距离为第二大距离的有序点对数加 4，不超过边界点数的两倍。
- 复核：Lean 4.36.0，Mathlib v4.36.0（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。把 Lean 文件放进该 Mathlib 项目，执行 `lake env lean P132B_v1.lean`。不需要项目私有模块。
- 这是该冻结节点的证明，不是整个 P132 的证明，也不是 ProofMesh 审核回执。
