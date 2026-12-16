# AI4Math 交接：中心三角形对数节省（暂停，未提交）

- **题号**：`L-goldbach-centered-triangle-log-saving`
- **官网**：https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-centered-triangle-log-saving
- **冻结哈希**：`d076a20ad9de42857027806c0cea202443f7d0bc18055e31fd67d03ba36fb88f`
- **冻结 Lean 文件**：`lean/Conjectures/Goldbach/CenteredTriangleLogSaving.lean`；`Mathlib`，Lean 4.36.0。
- **目标**：仅假设 RH，对 `z(n)=Λ(n)−1` 的锐截断三角和 `Σ_{a,b≥1,a+b≤N} z(a)z(b)` 证 `O(N log² N)`。
- **交接边界**：Alvin 要求暂停，仅转存研究成果。未证明冻结母题，未提交；不要把这些文件作为完整证明向 Goldbach 或 ProofMesh 提交。上次实查约 13:50 HKT，官网仍开放、6,750 分、0 份待核验；分数非实时。

## 已本地核验的 Lean 成果（独立模块，不是完整证明）
1. `ai4math/CenteredTriangleBlue1/Transfer.lean`：三角卷积展开、对角与边界恒等式；带明示缺口的条件拼接。`Edge.lean`、`Finish.lean` 是边界和另一条精确条件拼接。
2. `ai4math/verify/CenteredTriangleNearBlue2.lean`：四分之一频率移位精确 DFT 和 Parseval；无条件证明远频误差 ≤ `18 N log² N`。
3. `ai4math/verify/Blue4End.lean`：去直流、交错余切核和 Abel 分部求和；该文件的频率前缀上界是额外前提，不是 RH 的已证结论。
4. `BlueCenteredPhysical.lean`：物理空间 dyadic 滑窗归约；证明该正能量路线的预算会推出比通常 RH 上界更强的点态素数定理误差，不能当现成输入。
5. `BlueCut.lean`：长度 `⌊log N⌋+1` 的平滑差商到锐截断的误差 ≤ `9N log²N`；差商的有符号上界仍待证。

各 Lean 文件中带条件的桥只证明蕴含关系。合并版和阶段版保留供复查；不宜把所有文件同时导入或当作独立的冻结证明。其中若有 `#print axioms`，属于本地诊断。

## 数学推导（纸面，不是已通过 Lean 或官网验收）
- `Ranges.md`、`TypeII.md`：4N 平滑采样；低频至 `exp((log N)^(2/3))` 和高频自 `N/log²N` 可处理，保留中频。去左端、Vaughan Type I 项后得到带符号 Type II；均匀阈值平均恰好回到原式。
- `Farey.md`、`SmallDet.md`：有理频率精确展开、同一原子自乘至 `O(N log²N)`；部分非平衡且小行列式的交叉项有幂次节省。自然尺度、近等长大模数的交叉仍未控。
- `Blue2SignedFarey.md`：带有符号端点的非零狭义有理弧范围，至 `q≤N^(1/10000)`；不是覆盖整个中频。
- `BlueCenteredTypeI.md`、`BlueCenteredSignedBands.md`、`BlueCenteredTypeIIPowers.md`、`BlueCenteredFirstPrime4.md`：小因子、奇核、指定范围的高次素数幂和较小素数层；仅在文中参数限制下剥离。
- `BlueCut-zeros.md`、`BlueCut-high.md`、`BlueCut-angle.md`：零点对频带分解、全角高端以及单个窄角窗的纸面估计。不可将窄窗的界直接相加后当全角结论。
- `BlueCut-obstruction.md`、`Blue4PhaseBarrier.md`：说明仅靠通用短和、均方、相位与对称性不足的模型反例；并非真实 ζ 零点或 Λ 的反例，不反驳母题。

## 下次续做的唯一优先缺口
只用 RH，从真实 Λ（或精确 Vaughan 权重）的算术结构证明中频带符号交叉项再省一个对数。请优先处理规模相近的大分母 `q,q′` 及自然长度 `|a q′−a′q|≈qq′/N` 的近碰撞。当前的小行列式、大尺度分离、典型 N 平均或零点配对额外假设均不足以补齐。不能加 GRH、强零点对相关或未经核验的数学引理充当冻结结论。
