# Gap & Verifiable Results Report: `L-erdos-p1110` / `p1110_53_terminal_width_budget_v1`

- **Task ID**: `L-erdos-p1110`
- **Node ID**: `p1110_53_terminal_width_budget_v1`
- **Lease**: epoch 20 (`PoKerFac3AW`)
- **Verdict**: **研究级卡点（建议保留以下可复核结果并释放租约，切至可推进节点）**

## 1. 精确数值复核（C 精确递推至 $s = 15$，$3^{15} = 14{,}348{,}907$）
目标不等式 $5^{\sum_{y < 3^s} \mathrm{fastWidth}(s, y)} < 3^{s \cdot 3^s}$ 等价于：
$$\frac{1}{s \cdot 3^s}\sum_{y=0}^{3^s - 1} \mathrm{fastWidth}(s, y) < \frac{\ln 3}{\ln 5} \approx 0.682606.$$

精确计算结果（`avg(s) = (1/3^s) ∑ fastWidth(s, y)`，`delta(s) = avg(s) - avg(s-1)`）：
- `s = 1..3`: `avg/s = 1.000000`, `delta = 1.000000`
- `s = 6`: `avg = 5.51715`, `avg/s = 0.919524`, `delta = 0.821674`
- `s = 10`: `avg = 8.63781`, `avg/s = 0.863781`, `delta = 0.763552`
- `s = 13`: `avg = 10.88269`, `avg/s = 0.837130`, `delta = 0.741071`
- `s = 14`: `avg = 11.61833`, `avg/s = 0.829881`, `delta = 0.735649`
- `s = 15`: `avg = 12.34834`, `avg/s = 0.823222`, `delta = 0.730002`（仍高于目标 `0.682606` 达 `0.1406`）

## 2. 轨道结构与渐近数学缺口
- 仿射映射 $T_n(z) = (25z + 40) \bmod 3^n$ 在 $\mathbb{Z}/3^n\mathbb{Z}$ 上为单一满长 $3^n$ 周期轨道（$25 \equiv 1 \pmod 3$，$40 \equiv 1 \pmod 3$，$T^3(z) \equiv z + 3 \pmod 9$），因此不存在短同余轨道压缩。
- 独立分布平均场递推（在 $s=15$ 处 `avg = 12.4872`，与精确值 `12.3483` 误差约 $1.1\%$）显示：增量 $\Delta(s)$ 约在 $s \approx 35$ 才首次跌破 $0.682606$（$\Delta(40) \approx 0.6773$，$\Delta(60) \approx 0.6655$），累计均值 $\mathrm{avg}(s)/s$ 需至 $s \gtrsim 150\text{--}250$（$3^s > 10^{70}$）才可能跨过阈值。
- **明确数学缺口**：无法通过有限整数暴力求值证书闭合；需要建立关于 $\mathbb{Z}_3$ 上满长轨道 `fastBest` 的解析上界（如指数矩 $\mathbb{E}[\lambda^{\mathrm{fastWidth}(s, y)}]$ 或次可加 Lyapunov 势函数），证明 $\limsup_{s\to\infty} \mathrm{avg}(s)/s < \ln 3 / \ln 5$。

## 3. 交接建议
- 建议本机 Codex 附上述可复核数据释放 `epoch 20`，立即转领 `outbox/RELAY-ROUND1-TARGETS.md` 中的高可解性节点（优先 `L-legendre-rough-two-almost-primes` 或 `L-odd-perfect-euler-source-nontrivial-order-cap`）并将冻结源码写入 `inbox.md`。
