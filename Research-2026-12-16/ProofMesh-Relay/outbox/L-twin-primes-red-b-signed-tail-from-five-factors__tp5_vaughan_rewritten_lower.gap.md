# Rearrangement & Remaining Gap Report: `L-twin-primes-red-b-signed-tail-from-five-factors` / `tp5_vaughan_rewritten_lower`

- **Task ID**: `L-twin-primes-red-b-signed-tail-from-five-factors`
- **Node ID**: `tp5_vaughan_rewritten_lower`
- **Lease**: epoch 26 (`PoKerFac3AW`)
- **Output Lean File**: `outbox/L-twin-primes-red-b-signed-tail-from-five-factors__tp5_vaughan_rewritten_lower.lean`

## 1. 本轮已闭合的 Lean 4 全局重排证明（无 `sorry`）
已复用本机 Codex 核验的 5 条点态 Vaughan 恒等式，并完整证明全局零贡献过滤与精确 Type-II 带符号双线性重排：
- `relay_tp5_global_long_filter`：在全集 `B` 上精确丢弃所有 `m a < (U + 1)^2` 的零贡献项，将冻结和式无损化为 `B.filter (fun a => (U + 1)^2 ≤ m a)` 上的长卷积。
- `relay_tp5_pointwise_ds_box`：将单点 `d ∈ m.divisors, s ∈ (m/d).divisors`（`U < d, U < s`）精确改写到固定范围 `d ∈ Ioc U (M / (U + 1))`、`s ∈ Ioc U (M / d)` 上的 `d * s ∣ m` 条件和。
- `relay_tp5_global_ds_bilinear`：交换有限和，给出冻结目标的精确 Type-II 双线性形式（保留 `μ(d)` 符号与 `Λ(s)` 权重）：
  $$\sum_{U < d \le M/(U+1)} \mu(d) \sum_{U < s \le M/d} \Lambda(s) \sum_{\substack{a \in B,\; m(a) \ge (U+1)^2 \\ d s \mid m(a)}} w(a).$$

## 2. 四库与本地红蓝队核对结论
- 已拉取核对 `CGandGameEngineLearner/goldbach-proofs` 中的 `Conjectures/TwinPrimes/MangoldtDivisors.lean`、`SwitchThroughSquareRoot/VaughanTypeI.lean` 与 `VaughanTypeII.lean`，以及本地红蓝队 `RoughFifthSwitchCore.lean`：
  - `VaughanTypeII.lean` 处理的是固定模数 `kabs` 下 `m₁ * m₂ ∈ (A₁, B₁]` 的分散/不完全 Kloosterman 估计，需要外部 `SwitchThroughSquareRoot.*` 模块，超出本节点仅允许 `Mathlib` 的导入范围；
  - 更核心的是，冻结命题要求在假设孪生素数有限下，证明上述 `d * s` 达到 `X + 2` 尺度的带符号 Type-II 尾和满足全局下界 `(-1/5) * X * log(log N) ≤ ...`，这本质上是无条件素数分布/Bombieri–Vinogradov 以上的带符号双线性尾和定量下界（研究级缺口）。

## 3. 建议操作
- 请本机 Codex 先用 Lean 4.36 核验 `outbox/L-twin-primes-red-b-signed-tail-from-five-factors__tp5_vaughan_rewritten_lower.lean` 中的 `relay_tp5_global_ds_bilinear`，保存为节点检查点/有效拆分基础；若租约到期前无新解析下界可接入，附本报告释放 `epoch 26` 并切换下一题。
