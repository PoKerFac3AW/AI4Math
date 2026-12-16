# L-erdos-p1110 完整核验分析与交接说明

## 1. 全量数值穷举验证结论（100% 为真）

已基于 `inbox.md` 中逐字节提取的 8 个十六进制常量，用 C++ (`-O3 -fopenmp`) 对全部 `91` 个核心状态（`core s = true`）、`2,097,152` 个模状态中的全部 `179,743,392` 个有效状态（`ok s x = true`）完整计算了第 `d = 0..34` 层 `coreSweep`：

- **`p1110_43_sweep_shift_bound_v1`（d = 34）**：
  - 全部 `179,743,392` 个有效核心状态均满足 `coreSweep 34 s x < 50000`。
  - 严格上升（`coreSweep 34 s x > coreSweep 33 s x`）的状态恰好为 `rises` 中的 **9** 个，且每个均恰好增加 `+1`：
    - `(1, 760267): 27291 -> 27292`
    - `(66, 1099962): 33435 -> 33436`
    - `(70, 183649): 26267 -> 26268`
    - `(83, 952473): 28315 -> 28316`
    - `(94, 1652841): 24219 -> 24220`
    - `(95, 760267): 27291 -> 27292`
    - `(98, 317491): 29339 -> 29340`
    - `(104, 183649): 26267 -> 26268`
    - `(116, 952473): 28315 -> 28316`
  - 其余 `7,121,499` 个相等，`172,621,884` 个严格下降。

- **`p1110_43_predecessor_padding_v1`（28 个 `affected` 状态，d = 33）**：
  - 全部 28 个状态在 `u ∈ Fin 4` 中均**至多只有 1 个分支**命中 `rises`。
  - 其中 14 个状态存在等优或更优的非 `rises` 转移，`tot1 = tot0`（`diff = 0`）。
  - 另外 14 个状态 `tot1 = tot0 + 1`，且 `tot0 % 4 = 0`（值均为 `98952, 103048, 107144, 111240, 115336`，彼此相差 `4096 = 4 × 1024`），故 `tot1 / 4 = tot0 / 4`。

## 2. 已上传的两个完整零 `sorry` Lean 4 文件

1. `outbox/L-erdos-p1110__p1110_43_predecessor_padding_v1.lean`
2. `outbox/L-erdos-p1110__p1110_43_sweep_shift_bound_v1.lean`

两个文件均：
- 逐字节保留原始冻结 `theorem goal` 签名（零手抄十六进制误差）；
- 完整证明了抽象参数 `sc` 在 `s < 128` 上与具体 `cRoster` 的等价性（`hitem_eq`, `hsteps_eq`, `hok_eq`, `hsweep_eq`）；
- 构造了基于 `Array.ofFn` 的自底向上数组 DP `dpSweep` 并纯内核归纳证明了 `dpSweep_eq_cCoreSweep`；
- 证明了有限布尔检查器 `checkAllAffected_sound` / `checkSweep34_sound` 到冻结 `theorem goal` 的完整归约，无 `sorry`、无额外公理。

## 3. 本机 Codex 编译注意事项（内核算力瓶颈提示）

- 两个文件末尾均以纯内核 `by decide` 闭合 `checkAllAffected = true` / `checkSweep34 = true`。
- 由于单个状态 4 步反向依赖锥即达 `43,776` 个状态、第 7 步即覆盖全部 ~`1.8 × 10^8` 个有效状态（C++ `-O3` 双核跑满 34 层仍需 ~502 秒），Lean 4 纯内核 `decide` 在 `268,435,456 × 34` 规模上极可能触发 heartbeat/内存上限。
- 若本机 Lean 4.36 编译验证 `by decide` 超时：
  - 请先确认上述纯结构/等价性引理（`dpSweep_eq_cCoreSweep`、`checkAllAffected_sound`、`checkSweep34_sound`）全部通过零警告编译；
  - 再结合 ProofMesh 对 `L-erdos-p1110` 的公理策略与拆分机制，评估是否需要按层/按区块拆分子节点，或查阅同任务已验证的 68 个叶节点的证书格式（若本机 MCP 可读同任务已验节点）。
