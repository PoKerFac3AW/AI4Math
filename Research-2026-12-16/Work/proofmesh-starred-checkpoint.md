# 带星 AI4Math 的 ProofMesh 检查点

这个聊天按每 5 分钟的独立排程推进。红蓝两题的研究档案和四个 GitHub 库供查阅。

- 狄利克雷特征修正 `micro_c6f0122a716b4707b2bda5012e60e026_4` 经 Mesh 正式核验通过，回执 `vj_cd9a908f37794d55b4b0539c6fb0225b`。源码 `work/MeshConductorCorrection.lean`。
- 孪生素数切换 `pm_switch_large_modulus_short_prime_gaps` 已保存偶数步长归约和单列有符号恒等式，再释放租约。交接回执 `switch-prime-gap-even-centered-e9-handoff-20261211`。源码 `work/MeshSwitchPrimeGap.lean`。大模数段的总误差估计仍待证明。
- 当前续作 `L-quadratic-primes-red-b-harmonic-nonresidues-mod-229` 的 `qp229_von_mangoldt_mass`，租约 epoch 22。当前源码 `work/MeshQuadratic229.lean`。优先将三重和按原变量重排，再处理余因子为高次素数幂的贡献。
- Mesh 已保存四条本地 Lean 核验的辅助引理。三重和可精确重排为对原变量 (m) 的求和，余因子严格大于 (2m)。每个余因子若为素数幂，至多对应一个 (m)。当 (229mid m) 且较小素因子为非二次剩余时，余因子不能为平方。接下来用唯一性控制指数至少为 3 的素数幂，再处理定量素数下界。整节点尚未闭合。
- 本轮 higher_power_mass_le 已严格编译，Mesh 已更新检查点并保留租约。指数至少为 3 的余因子总权重至多为 nthRoot 3 M * Nat.log 2 M * Real.log M，其中 M = 16*n^2+1，量级为 n^(2/3) (log n)^2。下一步接到原和，利用 229 整除 m 时的非平方结论隔离素数贡献。定量下界仍开放。
- 本轮新增并严格核验 nonsquare_mass_le_prime_mass_add_error、higher_power_error_eventually_le、progression_mass_eventually_le。对原变量可被 229 整除的子族，原权重至多是素数余因子的对数权重加任意 εn。余因子权重的线性下界仍缺，Mesh 已保存完整归约并释放租约，回执 qp229-e22-progression-mass-handoff-20261211。
- 短查 Erdős 959 节点 micro_f32ffc350fa340cc91027b737046aa4a_2 后释放，已知反射法缺失一次延拓数量的上界。当前已认领 L-goldbach-dyadic2k-lit-ri-narrow-strip-sieve 的 zb_ri_signed_block_discrepancy_863e，epoch 173。已有 e172-packed-budget-v1 与 e171-tilt-hidden-v1。先核对组合扰动的振幅预算与支撑压缩；现有检查点尚无原命题证明或反例，复用失败就换到其他就绪节点。
- 窄带筛节点 epoch 173 已在 Mesh 保存 work/MeshSieveSupport.lean。四条辅助引理均严格 Lean 核验。mesh_sieve_sparse_test_iff 通过 Carathéodory 压缩到 low.card+M+2 个非零原子，同时精确保留粗数权重、每个低模数余差和每个高模数有符号分块。因此若构造到任意支撑的非负反例测度，可以事后压缩，原目标的支撑限制已无额外障碍。仍缺在任意大尺度构造足够幅度的扰动，或证明原目标的定量下界。e172-packed-budget-v1 和 e171-tilt-hidden-v1 是此前的扰动路线。当前租约保留。
