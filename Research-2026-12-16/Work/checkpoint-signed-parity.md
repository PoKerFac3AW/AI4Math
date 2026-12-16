# AI4Math 导子奇偶修正

- 题号 `L-goldbach-alpoge-route-signed-parity-euler-product`
- 定理 `Conjectures.Goldbach.AlpogeRouteSignedParityEulerProduct`
- 冻结证明入口 `lean/Conjectures/Goldbach/AlpogeRouteSignedParityEulerProduct.lean`
- 本地提交 `b0d07305c733a1826b400ffee67364d7d4dbed0f`
- 2026-12-09 北京时间 21:39 左右保密提交。平台锁定 4 分，提交 ID `2fc58ebe8eaba7249804dff8d536418f95fc8e29`，等待官方裁决。交付记录在 `submit-signed-parity.json`，同一提交的裁决写入 `status-signed-parity.json`。
- Lean 4.36.0 已逐字核验冻结陈述，仅依赖 propext、Classical.choice、Quot.sound。计算时用乘法性把除数和分解到素数幂。奇素数只留一次幂，素数 2 只留平方项，两类局部因子分别化简。
- 提交登记后已停止本题报备续约。下一项优先核对 `L-goldbach-alpoge-route-signed-parity-central-budget` 是否仍开放且低于 100 分。该题可直接复用此乘积，再估计分母和指数差。对奇素数 p≥5 用反三角不等式，对 p=3 用中心带的余弦非负；复指数在左半平面上的导数范数至多 1。
- 另有未登记的 `PrimePowersBetweenSquares.lean`，本地已核验相邻平方之间高次素幂数目、von Mangoldt 误差以及素数对数权上下界的四个引理。

## 中心区估计

- 题号 `L-goldbach-alpoge-route-signed-parity-central-budget`
- 定理 `Conjectures.Goldbach.AlpogeRouteSignedParityCentralBudget`
- 冻结证明入口 `lean/Conjectures/Goldbach/AlpogeRouteSignedParityCentralBudget.lean`
- 本地提交 `34a28ae8c5de678227291957c0a3786ff37e87b4`。独立检出目录为 `C:/Users/56488/.codex/worktrees/ai4math-central-budget/goldbach-work`。
- Lean 4.36.0 核验通过，只有 propext、Classical.choice、Quot.sound。中心区估计复用第一题已本地验证的乘积证明，将其放在同一文件内供本次独立核验。
- 保密提交 ID `260ae6b54856fb87c7c9fca34e4a7d7f2848de81`，锁定 8 分。裁决等待输出在 `status-central-budget.txt`。避免重复报备或提交；两次上传已成功。

## 倒数除数和单侧误差

- 题号 `L-goldbach-alpoge-route-parity-divisor-sum-one-sided`
- 定理 `Conjectures.Goldbach.AlpogeRouteParityDivisorSumOneSided`
- 冻结证明入口 `lean/Conjectures/Goldbach/AlpogeRouteParityDivisorSumOneSided.lean`
- 本地提交 `d62aa20dc8ee2b5e6745155185a62fe7a7cc29b6`，独立检出在 `C:/Users/56488/.codex/worktrees/ai4math-divisor-sum/goldbach-work`。
- Lean 4.36.0 逐字核验通过，只有标准三项基础公理。将倒数除数和按乘积纤维重排，并以单调函数的积分检验控制每一行的求和误差，再以平方倒数控制大除数尾。
- 保密提交 `f467485a229825621d11ac882230de38451a824e`，锁定 6 分。裁决日志 `status-divisor-sum.txt`，结束报备。
- 这三个提交分别启动了同提交的 `status --wait`。下一次先查看裁决文件和正在运行的进程。状态 submitted_v4 时保留当前提交，继续寻找低于 100 分的新题。

## 狄利克雷系数归一化绝对和

- 题号 `L-goldbach-alpoge-route-parity-dirichlet-normalized-l1`，定理 `Conjectures.Goldbach.AlpogeRouteParityDirichletNormalizedL1`。
- 冻结证明入口 `lean/Conjectures/Goldbach/AlpogeRouteParityDirichletNormalizedL1.lean`，当前提交 `c70cccbb464561521577353b643f73d2e8d76a76`，独立检出在 `C:/Users/56488/.codex/worktrees/ai4math-normalized-budget/goldbach-work`。
- Lean 4.36.0 已通过逐字冻结版本验证，只有标准三项公理。用欧拉乘积、八个小素数因子的显式上界以及大素数四次根余量验证整体 9000 常数。
- 本地首次预检命中以 `add_` 开头的语法检查，改为逐项列不等式后重新通过 Lean。保密上传随后遭遇网络超时和两次 HTTP 503，尚无上传回执，已停止报备。服务恢复后在该提交按官方 CLI 重试，登记成功后运行 `status --wait`。

## 2026-12-09 22:20 前后

- 首份 `Conjectures.Goldbach.AlpogeRouteSignedParityEulerProduct` 获官方 Leck/Lean `ACCEPTED`，确认 4 分，提交 `2fc58ebe8eaba7249804dff8d536418f95fc8e29`。裁决日志 `status-signed-parity.json`（CLI 的人类可读输出）。
- 第四份归一化绝对和的同一提交在随后多次重试仍获 HTTP 503。保留 `c70cccbb464561521577353b643f73d2e8d76a76`，服务可写时继续保密上传。
- 新完成显式三线插值 `Conjectures.Goldbach.AlpogeRouteRatiosExplicitStripInterpolation`。冻结文件 `lean/Conjectures/Goldbach/AlpogeRouteRatiosExplicitStripInterpolation.lean`，由高斯权把多项式增长变成带界，再应用 Hadamard 三线定理，Lean 4.36.0 核验通过，只有标准三项公理。本地提交 `cabe678014f9b023a86f9b76210a5e03327bc8f5` 在旧 `goldbach-work` 检出的 `proof/alpoge-ratios-strip-interpolation` 分支。首次上传获 HTTP 503，保留证据，报备已停止。
- 用户允许分数超过 100，优先选预计可较快证明的小题。原聊天每半小时的自动化已同步该偏好。

## 2026-12-09 23:45 前后的定时跟进

- 本轮没有新增完整证明。官方 CLI 新确认中心区估计提交 `260ae6b54856fb87c7c9fca34e4a7d7f2848de81` 为 `ACCEPTED`，8 分，`ci_stage=superseded`，已公开 SHA `318a8c6ab450bb8a5ddb4018987ff78fbe347868`。倒数除数和单侧误差提交 `f467485a229825621d11ac882230de38451a824e` 为 `ACCEPTED`，6 分，`ci_stage=accepted`。回执分别更新到 `status-current-central-budget.json` 和 `status-current-divisor-sum.json`。
- 已实际重跑本机 Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Mathlib 锁定 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。`ExplicitStripInterpolation.lean` 和 `NormalizedParityBudget.lean` 均在 `autoImplicit=false`、`relaxedAutoImplicit=false` 下退出 0，两个导出定理仅依赖 `propext`、`Classical.choice`、`Quot.sound`。摘要见 `lean-recheck-normalized-and-strip.log`。
- 两份未成功收件的原 SHA 继续保留。正确配置的官方 CLI 重试中，归一化绝对和返回 `409 task_closed`，显式三线插值返回读取超时，均没有新增上传回执。`catalogue-status-current.json` 的官方目录版本 `944da691d2d02f918c8112399310a7a406da20d1` 已将两题标为 `proved=true`。个人本地验证和全站任务关闭均已记录，个人官方 ACCEPTED 仍待有效回执。下轮先查询目录和同一提交的记录，任务重新开放时再按原 SHA 重试。
- 独立 `goldbach_cli.py` 默认站点为 `https://www.movan.tech/goldbach`，本项目实际使用 `https://www.goldbach.tech`。原成员授权位于 `C:/Users/56488/Documents/Codex/2026-12-09/gh-auth-login-hostname-github-com/work/goldbach-state`。后续调用显式设置 `GOLDBACH_SITE=https://www.goldbach.tech` 和 `XDG_STATE_HOME=<上述 goldbach-state>`，复用现有授权。一次默认站点调用触发设备授权等待，两个等待进程均已结束。凭据未输出。
- ProofMesh 已读分解指南、模型目录和活动租约，实际模型 `gpt-6.2-sol`，成员 `PoKerFac3AW`。初始与最终活动租约均为 0。领取过 `L-erdos-p669` 节点 `micro_9592de400c6b4a88b32ad87237c1abbe_2`，epoch 31，完整回执保留为 `proofmesh-p669-claim.json`。审查了冻结命题和既有检查点，跨尺度富直线密度比较仍是缺口。随机半取样对恰含四点的直线保留概率趋于 1/16，保持二次密度所需比例为 1/4。本轮没有新增该节点的 Lean 证明。
- 已按优先短证明的偏好保存交接并释放该研究级节点，提交标识 `codex-p669-screen-31-20261209`，服务回执 `saved=true, released=true`，保留 `proofmesh-p669-handoff.json` 及 `proofmesh-p669-handoff-receipt.json`。定向筛选 13 个解析引理返回 `no claimable open nodes`。后续避免重复领取 #669 与既有 #195 核心节点，除非获得新数学路线。
- Codex 自动化工具已读取并确认原有 heartbeat 排程。`AI4Math 每半小时证明跟进` 处于 ACTIVE，每小时整点和半点执行。原对话解析为 `01a2568b-29b5-75a1-ba6b-c13031224121`，标题 `AI4Math`。保留现有排程与用户完整指令。四素数题继续搁置。

## 2026-12-10 后续跟进

- ProofMesh 成员 `PoKerFac3AW` 无遗留活动租约。领取 `L-erdos-p552` 的 `micro_40b6fe657ca24a1e8628db61dcf119ca_1` 后，复用节点已有邻域计数引理，并新增推论 `localDegreeProductBound`：无 C4 的 `Fin m` 图且最小度至少为 d 时，对每个顶点 u 有 `G.degree u * (d - 1) ≤ m - 1`。ProofMesh 草稿核验 `vj_9e3eccb0d1c846e4993078bfd2ee4a0d` 返回 `compiler_checked=true`。主命题仍含 `sorry`，未计作完成题目。检查点提交 `codex-p552-local-degree-cap-1122-20261210` 已保存并释放。
- 快速审阅其他优先节点后保留并释放既有检查点：`L-goldbach-dyadic2k-lit-ri-narrow-strip-sieve` 缺三个解析筛法模块的实质形式化；`L-erdos-p195` 的全局矛盾未完成；`L-erdos-p33` 留有稀疏平方平移覆盖推出正密度碰撞的核心缺口；`L-erdos-p468` 尚缺 singleton owners 与 large complements。相关筛选回执均已写入 ProofMesh，未重复他人草稿。
- Goldbach 官方目录状态缓存显示签名乘积仍为 `submitted_v4`，中心区估计与倒数除数和为 `ACCEPTED`。本轮 CLI 在当前分支未取得签名乘积和显式三线插值的直接回执，归一化绝对和状态查询返回 `401 invalid_lease`。网络裁决状态待后续用可用的原提交接口复查。没有重复上传。
- 已更新原对话 heartbeat `AI4Math 每半小时证明跟进`，应用回执为 `ACTIVE`，时间仍为每小时整点和半点。新口径允许挑战完成路线清楚的高难题，也允许提交 Lean 核验的有效子目标，并在开始前估计成功路径和成本。

## 2026-12-10 官方题库与平方根权累计卷积

- AI4Math 全项目改走官方题库，现有聊天与归档列表中只有原 AI4Math 聊天属于该项目。原聊天自定义安排仍在整点和半点启用，选到路线清楚的开放题便动手，主要时间用于证明。四素数题继续搁置。
- 领取题目 L-goldbach-alpoge-route-ratios-sqrt-principal-cumulative，领取时为 3 分。冻结文件 lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtPrincipalCumulative.lean，定理 Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalCumulative，本地提交 0520bbff1a1c1b17fdb351826b2fa601b35273ed。工作树 C:/Users/56488/.codex/worktrees/ai4math-normalized-budget/goldbach-work，分支 goldbach/L-goldbach-alpoge-route-ratios-sqrt-principal-cumulative/4284783d。
- 完整冻结命题通过 Lean 4.36.0，autoImplicit=false，relaxedAutoImplicit=false，传递公理 propext、Classical.choice、Quot.sound。证据 lean-sqrt-principal-cumulative.log。证明用有限求和与积分交换、两次 Abel 误差传递与 Beta 积分，得到原式两项常数，对所有实数 t≥0 成立。
- 原租约保密上传返回 410 lease_released，同一提交的官方直传返回 409 task_closed，目录 proved=true；没有个人提交 ID 或官方裁决。保留本地提交，关闭期间无需重试，可用于后续主特征选择器积分。

## 2026-12-10 恢复 ProofMesh 协作选题

- 原聊天整点、半点的安排恢复 ProofMesh 优先。快速筛少量节点，选到路线清楚的题立即推导并实现。仅在无适合 Mesh 节点时从官方题库选新题。继续按原渠道处理已领取的独立任务及裁决。
- 已领取 Goldbach 加权除数和重排 L-goldbach-alpoge-route-ratios-principal-weighted-divisor-reindex。工作树 C:/Users/56488/.codex/worktrees/ai4math-principal-reindex/goldbach-work，分支 goldbach/L-goldbach-alpoge-route-ratios-principal-weighted-divisor-reindex/e635f205。当前源码采用正因子对到除数纤维的双射，保留至核验和提交。

- 加权除数和重排完整冻结定理 Conjectures.Goldbach.AlpogeRouteRatiosPrincipalWeightedDivisorReindex 已通过 Lean 4.36.0 严格核验，仅依赖 propext、Classical.choice、Quot.sound。提交 e69a0e653e3f40f2e5272f55554ce30d5ca454ca。官方上传返回 410 lease_released，同一提交直传返回 409 task_closed，未获个人裁决。证据 lean-principal-weighted-divisor-reindex.log。

- 恢复协作后，ProofMesh 分派 Erdős #359 节点 p359_forbidden_mass_estimate。现有归约 B(k)=a(k)-k-1 仍留下两个序列增长极限，节点已释放，回执 OPEN，原服务端证明草稿保留。本轮 Mesh 无新增核验成果。后续快速选题时跳过该核心节点，除非出现新的数学路线。

## 2026-12-10 ProofMesh Erdős #560

- 新增 work/ProofMeshP560Padding.lean。padFiniteRamseyGraph 证明补入 k 顶点的不交团后保留双团 Ramsey 性质和最小度，且恰增加 choose(k,2) 条边。cubicRamseyBound_highDegree_iff 证明取 k=n²+2 后，是否要求最大度超过 n² 给出等价的渐近边数下界。
- 两个声明通过本机 Lean 4.36.0，传递公理仅为 propext、Classical.choice、Quot.sound。ProofMesh 草稿核验 vj_d0aaa2ab3296472aba0215a8f93d9b2a 通过，检查点 codex-p560-clique-padding-checkpoint-18-20261210 已保存并释放。主节点尚缺带最小度条件的 Ω(n³2ⁿ) Ramsey 边数下界。
- #902、#616、#1045、#368、#969 的现有检查点已保留，未新增完整证明。签名欧拉乘积此前个人官方裁决为 ACCEPTED，中心区估计和倒数除数和同为 ACCEPTED。

## 2026-12-10 接续 AI4Math * 的 Erdős #789

- 在 work/ProofMeshP789BoundedArc.lean 证明 PM789RationalArc.passingAnchors_nonempty_iff。固定 A,m，枚举有界分数 u/q 和锚点 a∈A，检查 r_a≤r_x、m*r_x<q、m*(r_x−r_a)<r_a 的成员数是否至少 m。充分性从该余数桶取 m 个元素；必要性取见证子集中的最小余数为锚点。q 的上界为 2((2m+1) maxAbs(A)+1)。
- Lean 4.36.0 严格核验通过，两个有界余数声明只依赖 propext、Classical.choice、Quot.sound。另在临时 Lean 文件核验三个具体输入：{1,4}, m=2 为真；{-1,1}, m=2 为假；空集, m=1 为假。
- ProofMesh 的 Erdős #789 节点 micro_9e9776ec19664cd78e230cf39699c8de_1，草稿 vj_7400c922817f44fd90a85705e338a8be 通过，联合证明代码见 work/proofmesh-p789-anchor-verify.json。唯一占位目标 uniform_integer_count 是保留三条排除条件和 m≳√n 后的统一余数桶下界。服务端检查点 codex-p789-anchor-count-checkpoint-17-20261210 返回 saved=true、released=true。冻结命题仍未解决。
- 随后筛到 Erdős #669 的富直线极限叶子，仍是研究级极限存在性问题，原检查点已保留并释放。复查 Goldbach 低分候选，多项为 Mellin 积分、ζ 函数或其他成熟深结果的大规模形式化，本轮无完整新题提交。

## 2026-12-10 接续聊天的 ProofMesh Erdős #188

- 当前接续聊天为 01a25b37-6762-7e22-8964-bf4bbdded632。用户离开后继续 Mesh 研究。heartbeat b6be5b93-7870-406e-b040-b4b18645ac4b 已实际更新为 ACTIVE，绑定当前接续聊天，每小时整点、半点运行，接续原 AI4Math 的工作和官方独立提交。旧 heartbeat 3d93b602-6a00-4943-ab69-c921ed2c13f3 保持 PAUSED。
- 领取 L-erdos-p188 节点 p188_six_distinct_progression_core，epoch 24。新增完整辅助证明保存于 work/ProofMeshP188SixSelection.lean。existsSeedsWhenTransverse 与 hitSixAfterSeeds 完成六条八项数列在指定横截方向条件下的独立击中集构造。修正原 add_div 名称被服务端禁用的问题后，Mesh 草稿 vj_9fee8702053e4678a0ede46ceb24e6a4 通过。
- 新增 PM188.hitLatticeWithOneOutlier。对任意有限 P，若 P 包含于一个平移、旋转的三角晶格加一个任意点 p，且 p∈P，则 P 存在无单位距离点对的集合，击中 P 内全部单位步长八项数列。证明使用晶格坐标 a+2b 模 3 染色，每条晶格数列提供相距 3 的同色候选，其中一个避开 p 的单位邻域。由数列首两项的晶格坐标差构造其方向，因此覆盖晶格所有单位方向，数列数量无上限。
- Lean 4.36.0 对完整辅助文件编译退出 0，全部导出声明的传递公理只有 propext、Classical.choice、Quot.sound。最终 Mesh 草稿 vj_9e76c3fa478047ea8ea0e98fb30107fb 返回 ok=true、compiler_checked=true。请求 codex-p188-lattice-outlier-draft-24-20261210 与回执分别保存在 work/proofmesh-p188-outlier-verify-24.json 和 work/proofmesh-p188-outlier-job.json。
- 冻结主命题的任意混合晶格情形仍缺全局论证，主声明保留一个 sorry，整题尚未闭合。32 KiB 的检查点接口上限通过抽取独立的晶格证明依赖解决。有效检查点 codex-p188-lattice-checkpoint-24-20261210 返回 saved=true、released=true，完整参数与回执在 work/proofmesh-p188-lattice-checkpoint-24.json 和 work/proofmesh-p188-lattice-checkpoint-receipt-24.json。六数列证明仍完整保存在 Lean 文件及先前草稿中。

## 2026-12-10 03:42 后续 ProofMesh Erdős #840

- 本轮起始活动租约为 0。快速读到 #629 的 Property B 超图上界核心，保留原有加权平衡染色检查点并释放，提交 codex-p629-preserve-14-20261210。其目标需要将经典 k²2^k 上界中的幂指数严格降低，本轮未新增该题证明。
- 随后领取 L-erdos-p840 的 p840_quasi_sidon_linear_loss_core，epoch 19。完成 work/ProofMeshP840TranslateLoss.lean 的四项证明。separatedTranslates_loss 对 B⊆[1,m]、m<t、A=B∪(B+t) 证明 loss(A)≥choose(card B,2)。从每个 b<c 删除数对 (b,c+t)，保留具有相同和的 (c,b+t)，删除后和集不变。该论证适用于任意 B。
- separatedTranslates_card 给出 card A≤2+sqrt(8 loss(A))。separatedTranslates_subsqrt 由 loss(A_n)=o(n) 推出 card A_n=o(sqrt n)。separatedTranslates_excludesCandidate 将结论接到冻结目标的 K_n、正系数 q 和渐近等价，证明分离同向双平移构造无法提供该目标的见证。
- 四个声明通过本机 Lean 4.36.0，传递公理只有 propext、Classical.choice、Quot.sound。额外核验空集 loss=0 与 {1,2,4,5} 的 loss=1。日志 work/lean-p840-translate-check19.log。最终 Mesh 草稿 vj_aeae38bae39a4eb1a5294991f9f581ae 返回 ok=true、compiler_checked=true。请求与回执见 work/proofmesh-p840-obstruction-verify-19.json 和 work/proofmesh-p840-obstruction-job-19.json。
- 检查点 codex-p840-translate-checkpoint-v2-19-20261210 已保存并释放，saved=true、released=true，完整参数在 work/proofmesh-p840-translate-checkpoint-v2-19.json。任务笔记 1838 已共享该数学结论。主目标仍缺 q²>4/3 且线性损失为 o(n) 的一般构造，主声明保留 sorry。
- 两份原 Goldbach 独立题以现有成员状态执行 status 查询，当前检出的提交均无对应直传回执。原始已核验提交与既有裁决材料继续保留。本轮没有新增个人官方裁决。

## 2026-12-10 04:13 ProofMesh Erdős #854

- 用户要求打开跟进，已在应用打开现有 `AI4Math 每半小时证明跟进` 排程卡片。当前排程 `b6be5b93-7870-406e-b040-b4b18645ac4b` 接续本聊天，保持每小时整点、半点执行。
- 先保留并释放 #1100 与 #40 的原检查点，随后在 `p854_rational_gap_ratio`、epoch 11 研究实际互素间隔的 CRT 延拓。新增完整辅助证明文件 `work/ProofMeshP854GapPersistence.lean`。
- `PM854.gap_persists` 从实际旧 gapSet 成员提取相邻互素端点、内部素数覆盖，接入既有 CRT 支撑证书，证明任何大于 2 的偶数间隔在加入筛素数后继续出现。`PM854.primorial_gap_persists` 对正层数的素数阶乘自动推导偶性，给出任意后续层数的间隔保留。
- `PM854.even_gap_of_large_index` 为每个内部位置分配一个指数超过 g 的筛素数，通过 CRT 构造端点，证明每个大于 2 的偶数 g 在 k≥2g+1 时属于实际非循环 gapSet(P_k)。`PM854.eventually_all_small_even_gaps` 将该结论接到任意固定有界偶数集合的最终全部出现。参数 k 仍为冻结目标中的素数个数。
- 本机 Lean 4.36.0 在 autoImplicit=false、relaxedAutoImplicit=false 下退出 0，以上四个导出声明只有 propext、Classical.choice、Quot.sound，源码无 sorry。日志 `work/lean-p854-persistence-check11.log`。Mesh 草稿 `vj_134f0173977046388255ceae6a329e0f` 返回 DONE、ok=true、compiler_checked=true，草稿主目标保留 sorry。
- 检查点 `codex-p854-gap-persistence-checkpoint-11-20261210` 保存并释放，saved=true、released=true。请求、回执分别在 `work/proofmesh-p854-persistence-checkpoint-11.json` 与 `work/proofmesh-p854-persistence-checkpoint-receipt-11.json`。任务笔记 1854 已共享结果。整题仍缺在最大间隔尺度取得正比例不同间隔长度的定量下界，尚无整节点提交与裁决。

## 2026-12-10 04:24 ProofMesh Erdős #831

- 本轮继续领取 `p831_rational_exponent_saving`、epoch 8，将已有正抛物线代数证明接到冻结命题的实际欧氏点集。源码 `work/ProofMeshP831GeneralPosition.lean` 保留先前 quartic、半径乘积、除数纤维 helpers，并补齐以下完整声明。
- `PM831.positive_parabola_genpos` 证明任意有限严格正参数的抛物线点集无三点共线、无四点共圆。`PM831.exists_genpos_card` 构造任意自然数 n 对应的恰 n 点一般位置点集，包含 n=0 的情形。
- `PM831.parabola_circumcircle` 给出显式欧氏圆心和半径。`PM831.parabola_radius_unique` 由三个不同参数的实际等距条件唯一确定该半径。`PM831.radii_parabola_eq` 将冻结 radii 集合等同于三个不同参数的有限半径公式像，`radii_parabola_finite` 和 `radii_parabola_ncard` 证明有限性并接通 ncard。
- `PM831.integer_metric_radius_fiber` 将实际整数参数的欧氏半径碰撞接到原有除数对纤维界。`PM831.minRadiusCount_le_parabola` 将构造、一般位置、基数和 radii 全部连接到冻结 h(n) 的 sInf，得到候选点集对应的合法上界。
- 本机 Lean 4.36.0 在 autoImplicit=false、relaxedAutoImplicit=false 下退出 0，11 个导出声明仅依赖 propext、Classical.choice、Quot.sound，两个本轮 Lean 文件均无 sorry、axiom 或 native_decide。证据 `work/lean-p831-genpos-check8.log`。
- 最终 Mesh 草稿 `vj_49ef7fa1e3a34d08ba7ea0466bc96893` 返回 DONE、ok=true、compiler_checked=true。请求 `work/proofmesh-p831-geometry-v2-verify-8.json`，回执 `work/proofmesh-p831-geometry-v2-job-8.json`。主目标保留 sorry，仍缺对一般位置点集半径数取得正幂次节省的构造。
- 检查点 `codex-p831-actual-geometry-checkpoint-8-20261210` 保存并释放，saved=true、released=true，任务笔记 1862 已共享结果。当前两题均无遗留研究租约，暂无新增完整原题或官方裁决。后续优先选择新的 Mesh 路线，#831 与 #854 获新定量路线后再接续，原有 helpers 已完整保留。
- 已核实本机自动化配置，排程仍为 ACTIVE、整点及半点运行。本轮打开排程卡片，并将最终 Lean 证明文件加入当前聊天面板，文件打开请求由应用排队展示。

## 2026-12-10 接续星标聊天的 ProofMesh Erdős #838

- 星标聊天最后领取的奇完全数节点当前无可接续租约，就绪列表为空。按 Mesh 优先流程领取 Erdős #838 节点 p838_erdos_hammer_exponent_core，epoch 12。
- 新增 work/ProofMeshP838ConvexSubsetCounting.lean。PM838.choose_le_count_mul_choose 通过覆盖计数给出 choose(n,k) ≤ Cₖ(P) × choose(m,k)。PM838.choose_le_minimum_mul_choose、PM838.power_le_minimum、PM838.log_minimum_ge_of_scale 将固定 m 点配置的凸 k 子集存在性接到冻结最小值和对数下界。PM838.convexPos_of_not_collinear_three、PM838.count_eq_pow_of_card_le_three 核验三点及以下的子集计数。
- Lean 4.36.0 严格构建退出 0，六项声明的传递公理仅为 propext、Classical.choice、Quot.sound。Mesh 草稿 vj_265b390d433e4ff4995bfbf3a42e9201 已通过，保留 Ruixi 先前的单调性证明，检查点 codex-p838-count-transfer-checkpoint-12-20261210 已保存并释放。请求与回执见 work/proofmesh-p838-counting-verify-12.json 和 work/proofmesh-p838-counting-receipt-12.json。
- 冻结主命题仍缺跨规模匹配的上下界，无法从当前结果推出 log(f(n))/(log n)^2 收敛。本轮无新增整题提交。按用户要求沿用已绑定的安排。

## 2026-12-10 ProofMesh Legendre 中央零点带

- 已打开「AI4Math 每半小时证明跟进」卡片 b6be5b93-7870-406e-b040-b4b18645ac4b，确认星标聊天的整点和半点安排处于 ACTIVE。沿用已有绑定。
- 快速筛查 Richert 半区素因子和 Red B 三因子下界两个节点，均缺定量筛法，保留其原检查点并释放。继续研究 rh_central_zero_density_sum_core。
- work/ProofMeshCentralZeroPhase.lean 给出逐项相位近似、零点带有限性、精确中心余弦权及 PMCentralZeros.central_scale_phase_error。以重数计数，误差至多 8/(n lo) 乘带内总重数。PMCentralZeros.multiplicity_error_eventually_small 证明若带内总重数有 C*n*log n 上界，则误差趋于 0。
- Lean 4.36.0 用相关 Mathlib 模块严格核验，七个审计声明的传递公理仅为 propext、Classical.choice、Quot.sound。ProofMesh 草稿 vj_472cbcb64ae240dab9bde6de6dba4d48 已通过，并接到原冻结式。检查点 codex-central-zero-phase-count-checkpoint-7-20261210 保存并释放。请求与回执在 work/proofmesh-legendre-central-zero-phase-verify-7.json 和 work/proofmesh-legendre-central-zero-phase-receipt-7.json。
- 剩余输入为零点带的重数上界与带权余弦和严格低于 1/2 的大尺度估计。本轮无完整原题提交。

## 2026-12-10 ProofMesh 中央零点带的分部求和与重数上界

- 在 work/ProofMeshCentralZeroPhase.lean 新增 PMCentralZeros.weightedSum_le_of_heightPrefixes、cosineBand_le_of_prefix、central_cosine_le_of_prefix。证明截断无平滑的带符号余弦和若统一 ≤ D*n，则平滑余弦和 ≤ D。只用单侧上界，允许负的截断余弦和。
- 在 work/ProofMeshCentralZeroCounting.lean 新增 PMCentralZeroCount.sum_multiplicity_le_jensen、zeta_norm_ge_quarter_on_two、band_count_le_mul_log_of_zeta_envelope、zeta_envelope_of_pole_removed。半径 13/8 和 7/4 的 Jensen 圆配合整数高度单位分段，给出 C*n*log n。复用 Apache-2.0 的 Goldbach 源码 AlpogeRouteRatiosPoleSubtractedZetaEnvelope.lean 的 PoleSubtracted.norm_zetaF_le，出处 CGandGameEngineLearner/goldbach-proofs commit 38c487f8a8ca922e4a0e70a962339d951662cc05。PMCentralZeroCount.eventual_frozen_count 已接入原题，无新增计数假设。
- PMCentralZeros.central_cutoff_eq_raw_difference 将带内截断和写成两个尖锐截断零点和的差，准确相位为 log(n*(n+1))。PMCentralZeros.centered_integer_vonMangoldt_eq_zero 证明 n≥2 时该整数的 von Mangoldt 项为零。
- 本地 Lean 4.36.0 核验相位模块，传递公理仅 propext、Classical.choice、Quot.sound。Mesh 草稿 vj_f1973696e0264939897074954600e707 已通过，包含完整计数和相位证明。整题唯一保留的占位是有符号差值在大尺度的 D*n 上界，D<1/2。完整请求与回执见 work/proofmesh-legendre-central-raw-cutoff-verify-9.json 和 work/proofmesh-legendre-central-raw-cutoff-receipt-9.json。
- 检查点 codex-central-zero-raw-cutoff-phase-checkpoint-9-20261210 已保存并释放。服务器辅助源码上限 32768 字节，检查点保存相位部分，完整已核验输入保存在上面的 JSON。已有计划继续接续。
- 已核对 Gonek 的一致 Landau 公式 Theorem 1（https://www.sas.rochester.edu/mth/people/faculty/gonek-steve/assets/pdf/8-landau-form.pdf），在 x≈n²、T≤n 下，主项消失后，一致误差除以 √x 仍含 n*log n*log log n 级的上界，不能直接闭合固定 D<1/2 所需的单侧界。

## 2026-12-10 ProofMesh 中央零点带短窗口与平滑比较

- ProofMesh 节点 rh_central_zero_density_sum_core 的 epoch 10 草稿 vj_fef48676b367484791e280d4de9011d1 通过 Lean elaboration。请求 proofmesh-legendre-central-wide-window-verify-10.json，回执 proofmesh-legendre-central-wide-window-receipt-10.json。
- ProofMeshCentralZeroCounting.lean 的 window_count_le_mul_log_of_zeta_envelope 给窗口重数界。ProofMeshCentralZeroSmoothing.lean 与 ProofMeshCentralZeroAnalyticBridge.lean 证明 raw_difference_analytic_error、comparison_budget_eventually_small，验证平滑替换的 o(n) 误差。short_window_eventually 对宽度不超过 (log(14/13)/96)n/log n 的截断差给出完整的 n/4 上界。超过此宽度只剩有限平滑余弦和的统一带符号上界 D*n，D<1/2。
- ProofMesh 检查点已经保存相位部分（辅助源上限 32768 字节），后续租约已到期。无完整整题提交。桥接文件末尾另有平滑窗高端单位增量与几何级数界草稿，最后按远端诊断对齐两种 multiplicity 定义，尚待重新核验该新增段。已通过版本可由上述请求重建。
- 后续转回星标聊天当前优先的 Blue 和 Red A 两个官方题，检查点在 work/BlueDirectSeven/checkpoint-official-three.md。

