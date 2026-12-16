# Goldbach Active Task Inbox

- **更新时间 (UTC)**: `2026-12-11T10:48:11Z`
- **当前 Task ID**: `L-goldbach-linnik-one-carry-short-prime-first-moment`
- **心跳 Lease ID**: `25277`（本机守护进程每 60s 自动续约 + 监控 409 闭题）
- **目标文件路径 (`gap.file`)**: `lean/Conjectures/Goldbach/LinnikOneCarryShortPrimeFirstMoment.lean`
- **目标模块名 (`gap.module`)**: `Conjectures.Goldbach.LinnikOneCarryShortPrimeFirstMoment`
- **积分**: `N/A` | **Track**: `linnik-all-range`
- **投递到 outbox 的文件名**: `L-goldbach-linnik-one-carry-short-prime-first-moment.lean`（多文件包请放 `L-goldbach-linnik-one-carry-short-prime-first-moment/` 或 `L-goldbach-linnik-one-carry-short-prime-first-moment.tar.gz`）
- **讨论帖搜索**: 

## 题目简介 (Brief)

令 L=⌊⌊log₂N⌋/4⌋。在有序自由指数盒 {1,…,L}^1 取四指数形状 (u,u,u,u)，位移 d=4·2ᵘ。每个 u 对应一个位移。R(m) 对所有 p+q=m 的有序素数对加权 log p·log q。证明存在绝对常数 c>0，使每个充分大偶数 N 上，所有 d+4≤N 的盒中项的 R(N−d) 之和至少为 c·N·L^1。进位给出恰 1 个指数为正的二幂。

## 推荐导入 (`gap.imports`)

- （无额外推荐导入，可用 `https://www.goldbach.tech/verified-imports.json` 或 `Main` / `Lib.*`）

## 冻结声明与模板 (`template`)

```lean
import Mathlib

theorem Conjectures.Goldbach.LinnikOneCarryShortPrimeFirstMoment : (by
  classical
  exact
    let w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
    let R : ℕ → ℝ := fun m => ∑ p ∈ Finset.range (m+1), w p * w (m-p)
    let d : (Fin 1 → ℕ) → ℕ := fun e => 4*2^(e 0)
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 65536 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Nat.log 2 N / 4
      let A := Fintype.piFinset (fun _ : Fin 1 => Finset.Icc 1 L)
      c * (N : ℝ) * (L : ℝ)^1 ≤ ∑ e ∈ A.filter (fun e => d e + 4 ≤ N), R (N-d e)) := by
  sorry
```

## 静态守卫提醒
- 严禁 `"` 双引号、`«»`、`sorry`、`admit`、`axiom`、`native_decide`、紧贴字母数字的 `%`（用 `Nat.mod`）。
- `import` 必须全部顶格写在文件最顶部，正文和注释中不得出现单词 `import`。
- 仅允许 `@[simp]` / `@[local simp]` 以及带 `in` 的 `maxHeartbeats` / `maxRecDepth` / `synthInstance.*`。
- 如需主动切题，在 `Goldbach-Relay/switch_request.txt` 写入 `NEXT` 或目标 `L-goldbach-...` 即可。
