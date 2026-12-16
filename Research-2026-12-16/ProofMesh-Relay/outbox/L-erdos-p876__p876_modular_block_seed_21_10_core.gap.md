# Gap & Verifiable Results Report: `L-erdos-p876` / `p876_modular_block_seed_21_10_core`

- **Task ID**: `L-erdos-p876`
- **Node ID**: `p876_modular_block_seed_21_10_core`
- **Lease**: epoch 43 (`PoKerFac3AW`)
- **Verdict**: **研究级卡点（需突破文献已知下界 `2.0649` 至 `2.1`，建议保留以下可复核结果并释放租约）**

## 1. 数学等价性与文献已知纪录
- 冻结目标要求存在 $m \ge 2$ 及严格递增正整数列表 $xs$，满足无自表示、$\max(xs) < m \cdot \min(xs)$、无非空子集和被 $m$ 整除，且：
  $$\frac{m}{m-1}\sum_{a \in xs}\frac{1}{a} > \frac{21}{10} = 2.1.$$
- 任何满足上述条件的有限种子 $(m, xs)$ 经按 $m^k$ 缩放拼接 $A = \bigcup_{k \ge 0} m^k \cdot xs$ 后，即直接构造出倒数和 $> 2.1$ 的无限无和序列（$A$-sequence，Erdős Problem #876）。
- 文献已知最佳下界（Abbott 1987, Zhang 1992）为 $S(A) > 2.0649$（上界 $2.8570$，Chen 2013 / Yang 2015）；目标 `21/10 = 2.1` 属于直接超越公开世界纪录的开放构造问题。

## 2. 本轮可复核构造与搜索基线
- 对 $2 \le m < 55$ 进行束搜索（beam=300），最佳结果为 `m = 46`，`xs = [1, 2, 4, 10, 19, 28, 37]`，得分 $\frac{46}{45}\sum \frac{1}{a} \approx 2.009048$。
- 推广单层同余块构造（$B_0 = \{1,2,\dots,2^{t-1}\}$ 配等差步长 $d$ 模块）在 $m = 221$、`xs = [1, 2, 4, 8, 21, 41, 61, 81, 101, 121, 141, 161, 181, 201]` 处取得 $\sum \frac{1}{a} \approx 2.017717$，缩放得分 $\frac{221}{220}\sum \frac{1}{a} \approx 2.026889$。
- **明确数学缺口**：常规有限搜索与单层同余块构造均停留在 $2.02\text{--}2.065$ 区间，尚无已知能突破 $2.1$ 的有限模块种子。

## 3. 交接建议
- 建议本机 Codex 附上述可复核结果释放 `epoch 43`，立即转领 `outbox/RELAY-ROUND1-TARGETS.md` 中已有四库现成 Lean 证明支撑的开放节点（优先 `L-legendre-rough-two-almost-primes`、`L-legendre-richert-weight-floor` 或 `L-odd-perfect-euler-source-nontrivial-order-cap`）并写入 `inbox.md`。
