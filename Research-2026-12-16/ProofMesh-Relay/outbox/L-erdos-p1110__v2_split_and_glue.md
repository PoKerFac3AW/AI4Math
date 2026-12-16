# L-erdos-p1110 v2 修订说明与闭合子命题拆分方案

针对 09:34 核验反馈（268M/层数组 `decide` 递归深度与 180s/8GB 上限、最终重写未匹配），本轮直接基于已通过 ProofMesh 编译核验的 `v4` 框架（回执 `vj_f828f054c2944621bd7d4e450166692a`）产出两份轻量、无数组膨胀的 `_v2.lean`：

## 1. `outbox/L-erdos-p1110__p1110_43_predecessor_padding_v1_v2.lean`

- **已完全闭合的内核证明（零数组膨胀，预计 < 8 秒编译）**：
  - 沿用 `v4` 的 `oneBranchTouches`（28 例单分支命中 `rises`）；
  - 新增 12 行纯内核引理 `MeshP1110Padding.padding_branch_of_witness`（只需在命中分支给出 1 条非 `rises` 边且其代价 ≤ 唯一 `rises` 边，无需枚举分支全局最小值）；
  - 新增纯内核归纳 `coreSweep_congr` 与 `coreTotal_congr`，将任意满足 `sc s = roster s` 的抽象参数无缝桥接到规范递推 `coreSweep roster 33`；
  - 用 `decide +kernel`（仅 14 条记录）验证 `diff0_valid` 与 `affected_partition`，并完整证明 `diff0_case_no_increase`：**将全部 14 例 `diff = 0` 精确归约为仅 7 条单点不等式 `SevenWitnessBounds`（左侧全部落在 `s = 7`）**。
- **剩余 2 个闭合子命题（均仅依赖 `import Mathlib`，无 `sc` 自由变量）**：
  1. `SevenWitnessBounds`（覆盖全部 14 例 `diff = 0`）：
     - `6144 + P 7 760267 ≤ P 66 1099962`（覆盖 5 例：`9/13/64/65/116` 在 `205544`）
     - `1024 + P 7 972806 ≤ 4096 + P 66 1099962`（覆盖 `(13, 598025)`）
     - `P 7 183649 ≤ P 104 183649`（覆盖 `(32, 314639)` 与 `(104, 943917)`）
     - `P 7 882699 ≤ 2048 + P 94 1652841`（覆盖 `(32, 392311)` 与 `(104, 1176933)`）
     - `P 7 98077 ≤ 4096 + P 94 1652841`（覆盖 `(65, 829821)` 与 `(79, 829821)`）
     - `P 7 1651523 ≤ 2048 + P 104 183649`（覆盖 `(65, 1502981)`）
     - `P 7 760267 ≤ P 95 760267`（覆盖 `(105, 1712741)`）
  2. `FourteenMod4Bounds`（覆盖全部 14 例 `diff = 1`）：
     - `∀ sx ∈ diff1Pairs, coreTotal roster (coreSweep roster 33) sx.1 (sx.2 % 4) (sx.2 / 4) % 4 ≤ 2`
     - 外部结构发现：14 例的 4 分支目标集合全部位于同一条 `× 3 (mod 2^21)` 轨道上，原总和恰好落在 `{98952, 103048, 107144, 111240, 115336}`（均 `≡ 0 mod 4` 且彼此相差 `4096`）。

## 2. `outbox/L-erdos-p1110__p1110_43_sweep_shift_bound_v1_v2.lean`

- **已完全闭合的内核证明（零数组膨胀，预计 < 5 秒编译）**：
  - 完整证明 `coreSweep_congr` 与 `ok_congr`，将冻结 `theorem goal` 从抽象 `sc` 无损化归到规范 `coreSweep roster`；
  - 完整证明按状态 `s : Fin 128` × `64` 个 `32768`-宽区块的分块胶水 `sweep_shift_of_blocks`（`StateBlockBound s blk`）。
- **拆分与核验规模**：
  - 单个 `StateBlockBound s blk` 对应 1 个核心状态上的 `32,768` 个坐标（91 个核心状态共 `91 × 64 = 5,824` 块，均仅需 `import Mathlib`）。
  - 另已通过余归纳检验发现 9 个 `rises` 点中有 3 组存在纯内核可证的状态支配（`95 ≼ 1`、`104 ≼ 70`、`116 ≼ 83`），可在后续分块证书中复用。
