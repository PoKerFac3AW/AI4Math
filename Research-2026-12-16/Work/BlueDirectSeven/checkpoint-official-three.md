# Goldbach 官方三题

## 2026-12-10 20:21 北京时间 · 蓝队反向展开

- 最后一次官方查询显示 3208 分、proved=false、claims_closed=false、pending_verifications=0。独立导入入口核验成功，已打印反向素数行上界、互素支撑、正向等价式及两素数跨界范围的传递公理。

- `RoughFifthBlueRowSign.lean` 的 `blue_two_prime_crossing_modulus` 进一步定位上一节的正行。令 a=uv、Y=⌊D/a⌋。当 p,q≤Y<pq 且 D²≤N 时，实际跨越截止的模数满足 D<apq<N^(3/5)，因为 a·apq≤D² 而 a⁵>N²。
- `RoughFifthBlueReverseBV.lean` 的 `blue_count_reverse_blocks` 将原盒的第三因子 w 保持为真素数，在反射数 n=N−uvw 上展开 Möbius 除数和。短项与长项之和超过实际计数的量介于 0 与 ⌊√N⌋·⌊log₂ N⌋ 之间，这一估计覆盖所有 D。
- `blue_reverse_bv_quarter` 对每行可独立选取的中央端点证明总前缀误差为 o(N/log²N)。`blue_reverse_prime_rows_quarter` 已接到官方实际的素数 w 区间：对全部 Blue 行和 d≤N^(1/4) 的约化剩余类求和，Σ_{w 素数，d | N−uvw} log w 与精确整数区间长度/φ(d) 之差的绝对值之和为 o(N/log²N)。`blue_reverse_quarter_support` 证明这个范围内所有真实的 d 都自动与 uvN 互素。前向路线的模数 m=uvd 和此处反射数的除数 d 是不同变量。
- 核验日志为 `rough-fifth-blue-reverse-bv-lean.log`。两路复用同一个冻结题面。反向路线下一项是对 (1−log d/log(N−uvw))/log w 作逐行分部求和，将上述 log w 权误差传到反向短项，并评价反向长项。正向路线仍需对真实反射素数下的中间模数带证明单侧抵消。整题未提交。

## 2026-12-10 20:15 北京时间 · 官方蓝队

- 官方题号 `L-goldbach-blue-rough-fifth-small-product-switch`，本轮接口显示 3205 分、`proved=false`、`claims_closed=false`、待核验数 0。最近的研究报备号 19979 已通过官方 CLI 续报。尚无本机整题提交。两条 AI4Math 自动跟进在本轮读取时均为 PAUSED。
- `RoughFifthBlueLogLevel.lean` 的 `blue_count_main_logLevel_tail` 对某个固定 B>0，把实际计数减整个官方奇异主项的误差归到 D 以上的带符号和，绝对误差为 o(N/log²N)。D 可在旧截止和 √N/(log N)^B 之间统一选取。`rpow_eventually_le_blueLogLevel` 验证任意固定 θ<1/2 最终都被新截止覆盖。中央窗的统一截止由官方 `OAI.LargePrimeGaps.roughFifthBV` 在 A=2 时的 b 加 4 得到，普通 Möbius 前缀沿用 DeepMind 已编译的 Mertens 定理。
- `RoughFifthBlueCofactors.lean` 的 `longModulusMass_eq_primeCofactors` 保留 k≥2、k 与 N 互素及真实的反射素数。偶数 N 的 9m≥2N 整段贡献为零，15m≥2N 的区间只可能保留 k=3。`blue_superHalf_factor_range` 证明 √N<m=uvd≤N^(3/5) 的自然分解严格满足 N^(1/12)<d<N^(1/5)<u。结合这两端，`blue_official_upper_iff_middle_tail` 用官方 roughWindow 基数作预算，与 ⌊√N/(log N)^B⌋<m<2N/9、平方自由且与 N 互素的模数和上界严格等价。
- `RoughFifthBlueRowSign.lean` 的 `long_divisor_row_identity` 给出另一种精确分解。对 w>1，Y=⌊D/(uv)⌋，r 为 w 中不超过 Y 的不同素因子之积。长行和等于 (Λ(w)−Λ(r)−1_{r=1}log w)/log w 加上 d|r、d>Y 的原 Möbius 权之和。前一项非正。`long_divisor_row_nonpos` 因而逐行处理 r≤Y。`blue_count_main_le_overflow_rows` 把 r>Y 的筛选直接接回实际计数与完整主项，给出上界。删去非正行可能放宽上界，需要时应使用精确分解保留这些行的抵消。
- `long_divisor_row_two_primes` 对 r=pq（p≠q，两素数均≤Y且 Y<pq）精确给出 log(w/(pq))/log w。`blue_positive_divisor_row` 核验真实反射选择 N=20205032、u=29、v=31、D=4495、w=10515，反射点 10752047 是素数，Y=5，行余项为 log701/log10515>0。此例是第三因子除数展开中的整数行。
- 核验使用 Lean 4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842、`-DautoImplicit=false -DrelaxedAutoImplicit=false`。三份日志为 `rough-fifth-blue-log-level-lean.log`、`rough-fifth-blue-cofactors-lean.log`、`rough-fifth-blue-row-sign-lean.log`。从独立标准输入文件导入 `RoughFifthBlueRowSign` 后，已打印两个下游定理和正行证书的传递公理，均在 propext、Classical.choice、Quot.sound 范围内。
- 剩余研究是中间带在真实反射素数筛选下的单侧抵消。另一条路线先处理恰有两个可见素因子的正行，用带两个指定大素因子的模数 uvpq 做分散估计，同时保留精确公式中的负项。可引用 Mathlib 的 `sum_moebius_mul_log_eq` 和 DeepMind 的 `exists_mertens_poly_bound`。普通 Mertens 的模数权没有反射素数条件，仍需新的相关估计。

## 2026-12-10 19:39 北京时间 · Red A 与 Blue

- 官方 CLI 当轮复查均为 `proved=false`，两题没有整题提交及官方裁决。工作区的旧摘要称排程 ACTIVE；当轮查看到已有的“AI4Math 证明跟进”是 PAUSED。直接按本轮续做指令推进证明。
- 截图指向的 `hB₂` 已经在主文件核验。这一轮同步修补导出包的旧 `draft/RoughFifthMainComparison.lean`，按草稿自己的入口独立编译退出 0。
- `RoughFifthLongProgression.lean` 的 `long_modulus_sum_eq_reduced` 严格消去 3m≥N、与 N 不互素以及非平方自由的模数项。`modulus_pair_card_by_level` 和 `longModulusMass_le_prime_count_by_level` 证明每个模数对应至多六个有序素数对，在 m≤N^(3/5) 以及 m≤N^(4/5) 各段分别至多一个和三个。`longModulusMass_upper_band` 对 m≥N^(4/5) 的平方自由模数精确删去关于 k 的互素过滤。此时 k 小于每个候选 u，所有参与的素数对只由 m 决定。
- `RoughFifthShortBV.shortPrimeActual_model_subHalf`（声明命名空间 `RoughFifthSwitch`）与 `switchCount_model_plus_long_subHalf` 将短模型误差的截止从 N^(9/20) 推到任意固定 θ<1/2、θ>0 的 N^θ。`RoughFifthLongProgression.lean` 的 `red_modulus_band_subHalf` 无条件证明 Red A 在任意 0≤D₁≤D₂≤N^θ 区间的实际带符号和等于短模型增量，加上一致的 o(N/log²N)。
- `RoughFifthBlueMertens.lean` 的 `moebiusPrefix_log_saving` 已无条件接入 DeepMind 的 `ArithmeticFunction.exists_mertens_poly_bound`。formal-papers 固定提交 49b5d41e2a5d1ccbb67c171160a8a5edeb37b275，TauCeti 固定提交 d91980bdc255e6e50506be147ad9bcb88eb9fcc0。102 个相关外部模块已从源码编译。Blue 的 `blue_modulus_band_subHalf` 证明对固定 9/20<θ<1/2 且任意 N^(9/20) 截止以上、N^θ 以下的上端点，这段真正带符号的模数和为 o(N/log²N)。`blue_count_main_subHalf_tail` 把剩余尾和接回官方实际计数和整个奇异主项。
- 严格编译、导出入口与上述定理的传递公理均已核对，只有 propext、Classical.choice、Quot.sound。源码包包含外部 Lean 源文件、上游许可证和复现入口。现有本机日志为 `rough-fifth-{short-bv,long-residual,short-asymptotics,long-progression,blue-mertens}-lean.log` 和 `goldbach-two-progress-lean.log`。
- 剩余研究：Blue 取 θ=0.49，需在 N^0.49<m<N/3 的真实素数进程权重下获得单侧抵消。任意固定 θ<1/2 都可这样取；θ=1/2 端点仍开放。Red A 同一段需控制尾和超过官方奇异主项减短模型的量。两题都先保留平方自由模数的 Möbius 符号；普通未加权前缀估计与逐模数六倍计数界单独不足以控制该反射素数相关。

## 2026-12-10 Blue 与 Red A 的最新核验

- 官方 CLI 再次查询两题，均为 `proved=false`。无整题提交及裁决。
- `RoughFifthMainComparison.lean` 的 `switchSingularMain_density_eventually_le` 通过核验。在普通 Möbius 前缀任意对数节省假设下，`blue_short_model_main_error` 证明 Blue 的短模型覆盖整个官方奇异主项，`blue_count_minus_main_minus_long` 将剩余误差归到原始长块。
- `RoughFifthLongDual.lean` 的 `long_prime_row_abel`、`divisorPrimeBlock_long_eq_columns`、`long_column_abel`、`long_block_le_column_prefix` 已通过。固定 k 时先对所有 uv 行求和，随后只需要该共同前缀的单侧上界。实际前缀的足够强上界仍待证明。
- `RoughFifthLongCoprime.lean` 的 `sharedFactorDivisorMass_le` 给出公因子部分全部除数重数的上界 16 N (1+log N)³/s，其中 s 是每行 u 的统一下界。取 s=N^(1/5)，`coprimeThird_error_eventually_le` 证明任意除数截断下删去 gcd(uv,w)>1 的贡献为 o(N/log² N)。这一估计没有 Möbius 前缀假设。
- `coprime_long_eq_modulus_sum` 将互素长块按 m=uvd 精确改写为 Σ μ(m) W_N(m)，`longModulusMass_nonneg` 证明 W_N(m)≥0。模数范围是 D<m≤N，W_N(m) 包含真实反射素数指示。`blue_count_main_modulus_error`（普通 Möbius 前缀为输入）与 `red_count_short_model_modulus_error`（无此输入）已将该和接到两道实际计数。Red A 还需比较长和与官方奇异主项减短模型的差。
- 三个模块的严格编译日志分别为 `rough-fifth-main-comparison-lean.log`、`rough-fifth-long-dual-lean.log`、`rough-fifth-long-coprime-lean.log`。上述结论的传递公理仅有 `propext`、`Classical.choice`、`Quot.sound`。下次从实际 W_N(m) 入手，把 w=dk 与 N−mk 的素数条件写成关于 k 的同余进程；主攻 D<m 的带符号单侧抵消。已有官方 Davenport 到本机前缀界的端到端导入仍待接通。

## Blue 短除数密度主项

- `RoughFifthCorrectionUniform.lean` 的 `moebius_moments_log_rate` 已通过严格 Lean。用 `X=⌊Y/(log Y)^(k+1)⌋`，在任意对数节省的普通 Möbius 前缀界输入下，两矩分别逼近 0 与 −1，误差为任意对数次幂倒数。官方 Davenport 已证明，现有连接仍以其精确签名的前缀推论作为显式输入，因此尚未做携带该官方模块的本机完整导入验证。
- `RoughFifthShortAsymptotics.lean` 的 `short_moments_uniform_of_prefix`、`blue_short_moments_uniform`、`switchPairs_totient_reciprocal_le` 和 `blue_shortPrimeModel_density_eventually_le` 已严格通过 Lean。对 Blue 所有乘积行，短模型的两个矩统一逼近 0 与 `−2*C₂*D(N)`。在 `N/log²N` 尺度，整个短模型与 `2*C₂*D(N) * Σ_{a,p} 1/(φ(a) log(p) log((N−p)/a))` 的误差可忽略。源码中的和对实际有序半素数乘积行及中央窗口的所有整数求和。日志 `rough-fifth-short-asymptotics-lean.log`，传递公理只含标准三项。
- 下一步将题面真实第三素数 `w` 的主项对齐。先在每行 (N/(3a)<w<2N/(3a)) 用一维素数定理和 Abel 求和，把素数指示换成 `1/log(w)`。再用 `sum_reflected_progression` 把 w 的整数和改写成 p≡N (mod a) 的步长和。单剩余类计数的前缀误差 ≤1，结合平滑权重的变化控制，将该和换成全窗口的 1/a 倍。同时用 `singularFactor_div_vs_totient` 比较 `D(a)/a` 与 `1/φ(a)`，用 `correction_sum_eq_singular` 及零阶范数界控制 `2*C₂*D(N)`。蓝题之后仍剩长除数带符号估计。Red A 的长除数核心未闭合。
- 官方 CLI 本轮复查两题均开放。无完整个人提交或裁决。

## 2026-12-10 18:23 普通 Möbius 矩的定量传递

- 官方目录两题开放，尚无整题提交与裁决。五分钟跟进处于 ACTIVE。
- `RoughFifthCorrectionUniform.lean` 的 `moebiusMoment_one_le_of_prefix`、`harmonic_quotient_error`、`moebiusMoment_log_error_of_prefix`、`moebiusPrefix_le_of_davenport` 已严格通过 Lean 4.36.0，传递公理仅为 `propext`、`Classical.choice`、`Quot.sound`。日志 `rough-fifth-correction-uniform-lean.log`。
- 对 `0≤X<Y`，以前缀绝对值在 `[X,Y]` 的最大值 B 控制两矩。第一矩误差不超过 `(1+X)/Y+4B/(X+1)`。第二矩相对 −1 的误差不超过第一界乘 `1+log Y`，再加 `2X/Y + 4(1+log Y)B/(X+1)`。直接分别对 `Y/m` 和 `⌊Y/m⌋` 作 Abel 求和即可，无需显式划分商值区间。第二矩的小段取欧拉常数，调和余项 ≤ `2m/Y`。
- `Davenport1937UniformMobiusExponentialSum.lean` 对应官方已证明题，零频特化与 `moebiusPrefix_le_of_davenport` 的输入形状一致。该连接当前以显式输入核验，原 Davenport 的编译依赖未在常用缓存找到。下一步用 `X=⌊Y/(log Y)^K⌋` 及 Davenport 任意对数节省导出普通两矩的统一定量界，再接已核验的 `short_moments_error` 和 Blue 的多项式切断。
- 检查了 OpenAI `OrdinaryCorrelations/Elliott/BinaryCorrectedElliott.lean`、`AbsoluteDefect/Complete.lean`，DeepMind `FullBombieriVinogradov.lean`、`BilinearLargeSieve.lean` 及 Anthropic `zeta23/ThmE/EFLitChi.lean`。已检查的声明分别适用于有界乘法函数的固定移位、Dirichlet 级数恒等式、单素数平均进程、质数模角色平均或显式公式。两题长除数项需要 `μ(d)` 与反射素数 `N-(uv)kd` 的带符号平均，仍无可直接套用的声明。

## 续做：主项对齐与普通 Möbius 矩

- 最新 Goldbach CLI 确认 Blue 和 Red A 均开放，原每 5 分钟排程为 ACTIVE。本轮没有整题提交或裁决。
- `RoughFifthShortMoments.lean` 的 `singularFactor_div_mul_totient`、`singularFactor_div_vs_totient` 确认对有序素数 `u<v`、`u≥4`，把 `1/φ(uv)` 换成冻结主项的 `D(uv)/(uv)` 只会增加系数，相对增幅至多 `6/u²`。这为短主项与冻结主项的比较给出了所需方向和一致误差。
- `RoughFifthCorrectionUniform.lean` 的 `mobiusMoment_one_eq_fractional`、`mobiusMoment_log_eq_harmonic` 用精确有限形式的 `μ*1=δ₁` 分别把普通 Möbius 两矩写成小数部分和、调和数余项和。对数矩中的常数 `−1` 来自有限 Möbius 反演。上述四项均严格通过 Lean 4.36.0，传递公理只有标准三项。
- 接续第一个矩时，把小数部分和在 `m≤Y/(log Y)^K` 用绝对界处理，其余按 `⌊Y/m⌋` 分组，在每组内利用 `Y/m` 的单调性及现有普通 Möbius 前缀节省做分部求和。第二个矩取 `c=γ`，在同一区分中使用调和余项 `O(m/Y)`，大 `m` 区间按同一商值分组。仍需接上定量界、第三因子窗口素数定理及完整主项比较。两题无现成的长除数相关关闭证明。

## 2026-12-10 短除数模型的主项系数

- Goldbach CLI 当轮复查 Red A 和 Blue 均为 `proved=false`。两整题尚未提交。
- `RoughFifthCorrectionUniform.lean` 的 `correction_sum_eq_singular` 已把修正系数的绝对收敛和认定为偶数 `N` 的准确奇异级数 `2*C₂*D(N)`。复用 `reflectedEulerProduct` 的局部因子恒等式。`truncatedMoebiusTotient_one`、`truncatedMoebiusTotient_log` 把短模型的有限切断化为普通 Möbius 矩与可控修正卷积。
- `correction_weighted_prefix_error` 核验了有限部分加权误差与绝对尾误差。`short_moments_error` 将普通 Möbius 矩的输入界直接转为短模型两个矩对 0 与 `-2*C₂*D(N)` 的一致误差预算，并明确原始矩的切断阈值 `Y/X`。全部在 Lean 4.36.0 严格核验，传递公理仅 `propext`、`Classical.choice`、`Quot.sound`。见 `rough-fifth-correction-uniform-lean.log`。
- 令 `X=⌊√Y⌋`，使用既有 `correction_norm_log_bound` 与 `correction_norm_quarter_bound`。下一项是接上普通 Möbius 两个矩的定量前缀界，再应用到 Blue 的统一多项式切断。Red A 和 Blue 的长除数带符号相关仍是核心缺口。`BlueMoebiusReflectedPrefixes` 的公开结论只覆盖对数级模数，不能直接应用到 `RoughFifthLongDual` 的模数 `a*k`。
- 按当前用户要求恢复原每 5 分钟的 `AI4Math 证明跟进`，工具返回 ACTIVE。继续沿用该安排及本检查点。

## 最新执行顺序

- 按用户最新要求，优先完成 Red A 三因子切换与 Blue 小乘积切换。两项完成，或官方闭题等实际情况迫使切题时，保存本机成果并回到 ProofMesh。有限截断零点相关保留现有进展，既有官方提交继续追踪同一回执。
- 已更新现有跟进，当前每 5 分钟唤起。回到 ProofMesh 后复用原成员身份和租约，快速选择父任务仍开放且可推进的节点。适合拆分的先查拆分指南并提交有明确数学接口的请求。完整证明经 Mesh 验证并提交后继续下一项。研究型阻塞保留可核验结果，再推进合适的其他节点。
- 追加通过 `RoughFifthSwitch.reflectedEulerProduct`。对任意互素的正乘积 `a*N` 和偶数 `N`，实际反射线性式的所有局部筛密度的收敛乘积恰等于冻结题面的 `2*C₂*D(a*N)`。奇素数和素数 2 的局部结论也各自核验。严格验证已通过，最终传递公理仍只有标准三项。下一项是带符号总误差的上界。

## 两端 von Mangoldt 加权

- `RoughFifthMangoldt.lean` 的 `higherPrimePowers_card_le`、`reflected_mangoldt_error`、`switchPairs_card_le`、`rowIntegers_thirdFactorBound`、`weightedBox_error` 已在 Lean 4.36.0 严格核验，传递公理仅标准三项。日志 `rough-fifth-mangoldt-lean.log`。
- 两个素数指标可一起换为 `Λ/log`。加权计数至少为真实计数，差至多 `⌊√N⌋ (⌊log₂N⌋ + ⌊√W⌋⌊log₂W⌋)`，其中 `W=(⌊N^(1/5)⌋+1)^3`。此式为两种不等式共用的显式误差预算。反射端对整个盒只计一次，第三因子端按至多 `⌊√N⌋` 个不同半素数乘积计。
- 最新官方快照两题均开放，本轮无整题提交。继续把显式预算接到 `N/(log N)^2` 尺度，随后推进 von Mangoldt 双线性加权和相对于准确奇异主项的单侧界。
- 续做已通过 `weightedBox_budget_le` 与 `weightedBox_budget_eventually_le`。误差至多 `(13/log 2) N^(4/5) log N`，并形式化证明最终小于任意正倍的 `N/(log N)^2`。 `red_signed_upper_iff_weighted`、`blue_signed_upper_iff_weighted` 用官方已证明的 `RoughFifthMass` 型质量下界作为显式输入，把原素数指标的单侧界等价转成双 von Mangoldt 权的单侧界，保持同一个主项及各自截断。
- `RoughFifthFourier.lean` 的 `weightedBox_fourier` 已严格通过 Lean，公理仅标准三项。对任意整数模数 `q>2N`，加权盒等于乘积指数和与素数指数和的归一化傅里叶配对。模数范围确保等式提取是在整数上成立。日志 `rough-fifth-fourier-lean.log`。
- 下一个实际估计是 Blue 小乘积段的联合相关。通常的 Bombieri–Vinogradov 只控制单个素数和。固定乘积 `a` 后若对第三因子做筛，素数进程模数变成 `ad`。在小乘积上沿 `d` 的可用水平约为 `N^(1/12)`，远小于需要区分第三因子是否为素数的平方根水平。保留作为对照，同时用傅里叶配对或乘积系数的双线性离散法寻找抵消。Red A 使用同一 Fourier 表示，保留完整奇异级数。最新官网再次确认两题开放。

## 2026-12-10 16:11 跟进

- 官网两项切换题均为 `proved=false`。暂无两题的个人整题提交与官方裁决。固定截断零点题亦开放。归一化绝对和与显式三线插值的官网均已标为已证明，保留原提交记录。
- `RoughFifthSwitchCore.lean` 新增 `red_sum_eq_rows`、`blue_sum_eq_rows`，Lean 4.36.0 严格编译退出 0，传递公理仅有 `propext`、`Classical.choice`、`Quot.sound`。对两盒且 `N ≥ 32`，固定 `a=uv` 后第三素数的精确区间为 `⌊N/(3a)⌋+1 ≤ w ≤ ⌊(2N−1)/(3a)⌋`，`v<w` 及 `w≤N` 由窗口和乘积界自动推出。任意实值原求和都等于按 `(u,v)` 再按该区间的素数行求和。
- 下一项是把每行的素数指标接到 von Mangoldt 权。反射像全局无重数，可用平方及更高次素数幂的计数控制反射端误差。第三因子端可按 `a` 的幂次范围控制误差。剩余核心是两盒的加权双线性素数相关超过主项的总量上界。

## 2026-12-10 16:08

- 官方 CLI 已核对当前三题均为 `proved=false`，Petrow–Young 仍为 `proved=true`。每 5 分钟的跟进仍处于 ACTIVE，已换成新三题，并保留按既有提交号查询裁决的流程。本机本轮无新增官方提交或裁决。
- 两个切换盒共用 `RoughFifthSwitchCore.lean`。Lean 4.36.0 严格核验 `RoughFifthSwitch.red_signed_sum_eq`、`blue_signed_sum_eq`、`normalized_weight_bounds`、`red_blue_disjoint` 和 `reflected_root_count`。实际计数改写成无重数像集的基数，确认两盒的素数像互不相交，拆分 `D(uvN)=D(N)D(uv)`，并给出归一化主项权重的一致上下界。对反射两线性式 `w,N-aw`，互素条件下模素数 `ℓ` 的坏根在 `ℓ∣aN` 时恰为一个，其余恰为两个。上述定理的传递公理为 `propext`、`Classical.choice`、`Quot.sound`。日志在 `rough-fifth-switch-core-lean.log`。
- DeepMind `PaperLib/NumberTheory/Sieve/TwoStepPrime.lean` 的 `twoStepPrimeCount_le` 处理正斜率的粗上界。反射行可借用 `LinearFormSieve.lean` 的局部因子和 CRT 思路。下一项是两盒上真实素数数目超过精确主项的总量估计，普通上界筛的常数尚达不到题面。
- 零点题继续复用已通过官方核验的固定截断尾界。Anthropic `zeta23/Zeta23/ThmE/EFLitChi.lean` 的 `explicitFormulaPaperChi_of_lit` 是本原 Dirichlet 字符显式公式的对应入口。OpenAI `lean/docs/003.md` 及 `OAI.NumberTheory.DirichletL.Nonvanishing` 覆盖 `Re(s)>7/8` 的统一无零区和实零点排除。低零点带符号相关仍待新估计。

## 2026-12-10 16:02

- 官方 CLI 已确认 Petrow–Young 的整题为 `proved=true`。归档本机已核验的 `proof-live-0506/PetrowYoungBlueHighPrimeGood.lean`、`PetrowYoungBlueHighBurgessAverage.lean`、`PetrowYoungBlueHighBurgessWindow.lean` 和 `PetrowYoungBlueCubicCritical.lean` 及其审计日志。新增完整分支 `PetrowYoungHigh.frozen_cubefree_burgess` 覆盖无立方因子模数的所有阶。 `PetrowYoungHigh.frozen_burgess_iff_cubic_critical` 将一般 Burgess 剩余缺口限于含立方素因子的模数、`r=3`、`q^(1/3)<H<q^(11/24)`。本机没有该整题的个人提交回执。
- Weyl 的备用路线使用 `lsernau/grh-lean` 的 `LFunction_ne_zero_of_half_lt_re`。Goldbach 本机迁移源码已含声明。Anthropic `formal-math/zeta23` 有零点比例和显式公式，后续可用于仍开放的零点相关工作。Weyl 的解析桥没有形成已核验成果。
- 替换题为 `L-goldbach-blue-rough-fifth-small-product-switch`。官方预备接口返回冻结题面，文件 `L-goldbach-blue-rough-fifth-small-product-switch-prepare.json`。它与 Red A 三因子盒共用有序三素数、互素模数、反射窗口和奇异级数，按 `(uv)^12 ≤ N^5` 划分。下文初始 Petrow–Young 行仅为归档。
- 三因子盒仍开放。`RedARoughFifthThreeFactorBox.lean` 中 `RedAThreeFactorBox.image_tripleBox`、`sum_tripleBox_eq_multiplierBox`、`reflected_window` 已严格通过 Lean。按 `(a,w)=(uv,w)` 无重数换元，并验证反射点属于规定窗口及模 `a` 的约化剩余类。剩余估计是实际素数行相对于奇异级数主项的带符号抵消。
- 有限截断零点相关仍开放。已定位同一截断及零点重数的官方已验证文件 `petrow-young/lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget.lean`，可复用 `tail_bound`、`product_bound`、`budget`。低零点带符号相关仍待上界。

2026-12-10 使用官方 CLI 查询，以下三题在目录修订 `944da691d2d02f918c8112399310a7a406da20d1` 均为 `proved=false`。保留目录快照 `catalogue-official-current.json`。三因子盒与零点相关的冻结命题已用官方 CLI 取回。

| 题目 | 官方题号 | 本机证据及下一步 |
| --- | --- | --- |
| Petrow–Young Weyl 与 Burgess | `L-goldbach-petrow-young-2023-weyl-subconvexity-and-burgess-character-sums` | `petrow-prepare.json`。已有 `proof-live-0506/PetrowYoungBlueFrozenBurgessTwo.lean` 的 `PetrowYoungAll.frozen_burgess_two`，覆盖全模数和全区间。`PetrowYoungBlueHighUniformField.lean` 中的 `PetrowYoungHigh.field_bound` 已核验任意阶的素数模孤立简单零点情况。现有 `PetrowYoungBlueCorrCRT.lean` 提供组合接口 `Good`。把新素数模结果接到实际相关和，再用素数平方与较高素数幂结果。Weyl 有 `weyl-proof3-integration/verified` 的矩到点值归约，仍缺矩上界或可接入冻结题的 GRH 子凸桥梁。 |
| 三因子切换盒 | `L-goldbach-red-a-rough-fifth-three-factor-after-first-band` | `L-goldbach-red-a-rough-fifth-three-factor-after-first-band-prepare.json`。冻结目标为切换盒中实际素数计数减奇异级数主项的单侧小误差。截图显示此前做到大除数的带符号和，需定位对应 Lean 文件并继续抵消。 |
| 固定截断零点相关 | `L-goldbach-alpoge-route-ratios-sqrt-finite-zero-correlation-bound` | `L-goldbach-alpoge-route-ratios-sqrt-finite-zero-correlation-bound-prepare.json`。以显式 `2^47` 截断识别。截图显示高零点尾界及交叉项恒等式已经核验，需定位对应本机源码并继续低零点的带符号相关。现有公开 Lean 模块 `AlpogeRouteRatiosSqrtFiniteZeroCorrelationToDeficit` 是结果的下游接口。 |

当前三题均无完整个人提交回执。核验或投稿前查官站 `proved`，正式确认被抢先时保存源码和核验证据，在本表登记替换的开放官方题。证明运行期间复用原工作目录和原提交标识。

## 2026-12-10 15:52

- 新增 `proof-live-0506/PetrowYoungBlueHighPrimeGood.lean`。五项完整定理已通过 Lean 4.36.0 严格核验，传递公理只有 `propext`、`Classical.choice`、`Quot.sound`。核验日志 `proof-live-0506/audit-logs/petrow-HighPrimeGood-current.log`。
- `PetrowYoungHigh.prime_good_general` 将任意阶素数模结果接到 `corrQ` 的实际完整相关和。通过平移处理孤立分子点，通过交换与反特征处理孤立分母点，模素数碰撞由权因子吸收。`prime_square_good_general` 接通已核验的驻相估计。 `cubefree_good_general` 经 CRT 覆盖任意无立方因子模数。
- `weighted_moment_general` 汇总孤立移位和例外多重组， `cubefree_moment_general` 在 `B=floor(q^(1/(2r)))` 取得常数乘固定次幂除数函数再乘 `q B^r` 的完整矩界。下一项为放大后的短区间上界、非本原特征和冻结题面。任意模数的 r=3 尚缺高素数幂处理，Weyl 尚缺矩或 GRH 到次凸的解析桥。
- 官方目录二次检查三题仍为 `proved=false`。原有跟进已更新为每 5 分钟核对官方结果并在确认被抢先后切换；通知仅在有关键核验进展、裁决或切题时发出。

## 2026-12-10 16:39 Blue 与 Red A 接续

- Goldbach 官方目录仍显示 Blue（L-goldbach-blue-rough-fifth-small-product-switch）和 Red A（L-goldbach-red-a-rough-fifth-three-factor-after-first-band）均未解决，CLI 对当前提交均无直传回执。实际研究时已经报备 Blue 并续报，令牌记录在 blue-switch-report-latest.json。继续使用星标聊天已有排程。
- RoughFifthBlueLowerEdge.lean 中 blue_bounded_ratio_signed_eventually_le 已证明 Blue 的 a=uv≤C(⌊N^(1/5)⌋+1)^2 部分在 N/log² N 尺度可忽略，对每个固定自然数 C 都成立。即使把该段全部三元组计入，Chebyshev θ 上界也给出至多 4000(log 4)^3 C² N/log³ N。blue_split_at_ratio 精确拆分原求和，blue_above_fixed_ratio_suffices 接通已知粗糙窗质量下界。可固定任意 C 后专攻余下的 Blue 谱段。
- 同一文件的 red_upper_product_corner_eventually_le 闭合 Red A 的角区三元组计数，R=⌊N^(1/4)⌋+1，约束 R²≤Cuv 和 v≤CR。该角区至多 2000(log 4)^3 C³ N/log³ N，因奇异主项非负，计数界也给该角区的单侧上界。
- RoughFifthShortDivisor.lean 中 weightedBox_eq_divisor_blocks 把实际双 von Mangoldt 加权和按模数 ad≤D 精确分割。modulus_unique、shortDivisorRows_abs_sum_le、reflected_prime_coprime_of_square_level 证明 D²≤N 时模数唯一确定 (u,v,d)，约化同余类以外没有真实反射素数，汇总一个素数进程余项至多计一次。short_reflected_row_sum、reflected_row_modEq 接通实际短除数进程。
- long_weightedRow_eq_moebiusPrime 把 ad>D 部分换成按 k=w/d 排列的 Möbius–素数相关，严格有 3Dk<2N。核心尚缺这个带符号相关相对于相应主项的统一控制。row_rough_card_le_two 另给出实际窗口中粗糙第三因子至多有两个素因子（计重），可用于奇偶拆分。
- 下一段解析推导可从已核验 RoughFifthMass.lean 的 roughFifthBVSubHalf 出发。短项令 m=ad，反射点 p∈(N/3,2N/3)，换成 Λ(p) 后的平滑系数是 [1−log d/log((N−p)/a)]/log p。取 D≤N^(9/20) 时整个窗内系数为 O(1/log N)，导数为 O(1/(N log² N))；应把跨模数的 BV 和放入 Abel 积分内部，直接使用同一端点的界。该解析估计尚未在 Lean 接入，且长项仍需独立抵消。
- 两个新增文件均已用 Lean 4.36.0 在 autoImplicit=false、relaxedAutoImplicit=false 下编译，日志 rough-fifth-blue-lower-edge-lean.log 和 rough-fifth-short-divisor-lean.log 所列导出定理只依赖 propext、Classical.choice、Quot.sound。无整题提交。


## 2026-12-10 17:05 短除数接回 Blue 和 Red A

- RoughFifthShortWeights.lean 的 shortPrimeWeight_nonneg_le、shortPrimeWeight_difference 给出中央窗权重 ≤2/log N 和离散差分 ≤36 Δp/(N log² N)。RoughFifthShortAbel.lean 的 sum_abs_weighted_prefix_errors 允许先在每个共同端点对模数求和，再使用 Abel 求和。RoughFifthShortProgression.lean 精确核对反射进程的两端。
- RoughFifthShortError.lean 的 shortPrimeActual_error 把加权误差界写成 (4/log N + 36/log² N) 乘统一端点误差。RoughFifthShortBV.lean 的 central_primePrefixError_bv 复用官方 RoughFifthMass.lean 的 roughFifthBVSubHalf 和素数幂误差。shortPrimeActual_model_eventually_le 对 D≤N^(9/20) 证明实际短除数块减短模数主项为 o(N/log² N)。
- 在 RoughFifthShortReindex.lean，divisorPrimeBlock_short_eq 将短进程块接回实际素数计数的单端 von Mangoldt 归约。RoughFifthLongResidual.lean 的 switchCount_model_plus_long_eventually_le、blue_signed_upper_iff_long、red_signed_upper_iff_long 已用项目的 RoughFifthMass 下界将两整题等价化为长块减去（原奇异主项 − 短除数主项）的单侧估计。
- RoughFifthShortMoments.lean 的 shortPrimeModel_eq_moments 把短模数主项写成每行上限 Y=⌊D/(uv)⌋ 的两个 Möbius–totient 矩：A_N(Y)=Σ_{d≤Y,(d,N)=1} μ(d)/φ(d)，B_N(Y)=Σ μ(d)log d/φ(d)。blue_short_model_range 证明 Blue 在 D=⌊N^(9/20)⌋ 时 Y≥ N^(1/30)/2 最终统一成立。至此仍需估计 Y 在多项式尺度时两个矩的主项，以及长除数相关。
- 所列声明均用 Lean 4.36.0 核验，传递公理仅 propext、Classical.choice、Quot.sound。官方目录两题仍开放，尚无整题提交。继续使用星标原有排程。


## 2026-12-10 17:20 长除数支持集与短模型算术因子

- RoughFifthLongDual.lean 的 divisorPrimeBlock_long_eq_reduced 对整个混合加权长块完成精确换元。互补变量 k=w/d 满足 k≥2、3Dk<2N、gcd(k,N)=1，内层 d 平方自由且 gcd(d,N)=1。真实素数 p 的反射点 n=N-p 为合数，中央窗有 n<2p。若 gcd(n,N)>1，则 p∣n 并推出 n=p，与合数条件矛盾。证明去除了对应零项，未用渐近假设。
- RoughFifthMoebiusTotient.lean 的 moebiusTotient_eq_convolution、moebiusTotientCorrection_multiplicative、moebiusTotientCorrection_local_sum 已通过。令 h_N 为修正函数。μ(d)1_{(d,N)=1}/φ(d)=(μ(n)/n)*h_N，星号为 Dirichlet 卷积。对素数 p 及 j≥1，p∣N 时 h_N(p^j)=p^{-j}，否则为 -p^{-j}/(p-1)。局部和相应为 p/(p−1) 与 1−1/(p−1)^2。最后一次 Lean 编译退出 0，日志 rough-fifth-moebius-totient-lean.log。上述导出声明只含标准公理。
- Blue 短模型主项的纸面接续：取 0<α<1/2。按局部绝对系数求和，Σ|h_N(m)|m^α ≤ exp(O_α((log(2N))^α))，而 α=0 的绝对和是 log(2N) 的固定幂上界。p∤N 的因子超出 1 的量是 1/((p−1)(p^(1−α)−1))。p∣N 的对数和用 p≤log(2N) 的整数和与其余素因子个数 ≤log N/log log(2N) 分开。此全局收敛和统一估计尚待形式化。
- 有了上一步，卷积按 m=√Y 分开。由经典 Möbius 前缀任意对数次节省经分部求和，两个基础矩 Σ_{n≤T} μ(n)/n 与 Σ μ(n)log n/n 分别为 0 和 −1 加任意对数次误差，常数由 ζ(s+1) 在 s=0 的极点确定。m≤√Y 时内部上限 ≥√Y，m>√Y 用 α 次绝对和压尾。由于 Blue 的 Y≥N^(1/30)/2，这给 A_N(Y)=O_A(log^{-A}N)、B_N(Y)=−2C₂D(N)+O_A(log^{-A}N)，整个 Blue 范围一致。先接通基础 Möbius 矩的现有证明或添加定量分部求和。这里是纸面推导，Lean 目前只验证了卷积和局部因子。
- 短模型与实际冻结主项的最后匹配用第三因子窗 w≈N/a 的通常素数定理。Blue 有 w≫N^(7/12)，一元分部求和将原奇异主项换成 p 中央窗的积分，权重是 1/(log p · log((N−p)/a))。乘子 1/φ(a) 与 D(a)/a 的相对差为 O(N^(-2/5))，因为 a=uv 且 u,v>N^(1/5)。完成这一步后，Blue 长块只需证明单侧 ≤o(N/log² N)。Red A 的 a>D 子区全在长块，继续使用原长块相对于余下主项的估计。
- Goldbach CLI 最新续报成功，Blue 与 Red A 最新目录均未解决。两整题尚无保密直传回执。接续这两个节点，原定时安排已存在。


## 2026-12-10 21:03 蓝队中央五次根筛的小乘积三因子切换余项

- 官方节点 `L-goldbach-blue-rough-fifth-small-product-switch` 仍为开放，已在实际研究期间报备。无整题提交、无本题裁决。
- `RoughFifthBlueReverseBalance.lean` 已核验精确的逐行分解与 `blue_prime_count_sub_short_exact`。设 n=N−uvw、D=⌊N^(1/4)⌋、R 为 n 的不同且不超过 D 的素因子之积。长的可见除数和减去两项明确费用：没有可见素因子的合数扣 1，仅有一个可见素因子 p 时扣 log(p)/log(n)。无可见素因子的合数在中央窗恰有两个或三个素因子，允许重复。
- `reverse_tail_semiprime_nonpos` 覆盖全部半素数和素数平方。`blue_central_triple_pos_iff` 给出中央窗三因子 n=pqr（p≤q≤r）的完整正号判据 p≠q 且 q≤D<pq；在这个区域长项为 log(r)/log(n)。N=13017330，(u,v,w)=(29,31,7001)，n=11·13·47017，D=60，为 Lean 核验的实际正项。
- `RoughFifthBlueBalanceScale.lean` 的 `blue_official_upper_iff_sieve_balance` 组合已核验的 BlueRoughFifthExplicitMass 与 BlueRoughFifthUpperMass，将原题等价为上述带符号和在 singularFactor(N)·N/log²N 尺度上满足任意小的单侧上界。
- `RoughFifthBlueSquareTail.lean` 的 `blue_large_square_abs_power_saving` 无条件消去含 d²∣n、d>D 的整块。绝对贡献为 O(N^(7/8))。`blue_log_square_abs_bound` 用官方 Ramanujan1916Wilson1922DivisorSquareSummatory、反射映射单射性和 Cauchy–Schwarz，将 d 的门槛降到 Z=⌈(log N)^9⌉，绝对贡献为 O(N/log³N)。`blue_official_upper_iff_without_log_squares` 将原题等价为仅保留所有平方除数 d² 均满足 d≤Z 的长除数和。原长除数截断 D 未变。三份 strict Lean 4.36 核验日志以 rough-fifth-blue-reverse-balance、rough-fifth-blue-balance-scale 和 rough-fifth-blue-square-tail 命名，导出结果仅依赖 propext、Classical.choice、Quot.sound。
- 接续时直接处理余下行的总和。先将平方自由三素因子中的正项按模数 pq 和剩余素因子 r 分组，与粗半素数、粗三素数及单可见素因子的负项比较。四个及以上素因子的符号仍需共同控制。平方因子截断的总误差已经闭合。旧版逐项非正路线有上述实际反例。
- `blue_frozen_iff_without_log_squares` 已直接连接官方 CLI prepare 中的原始命题，保留 N₀≥4、偶数条件、局部因子和完整有限集。work/source-catalog/goldbach-proved-100-plus.csv 存有 5,790 条 API v1 任务分值至少 100 且 proved 的目录记录，5,680 条有该 GitHub 固定版本的源码链接。结算分用各题详情的 settled_points 核对。

## 2026-12-10 蓝队正项的上端乘积区间

- `RoughFifthBlueCrossing.lean` 中 `crossing_sum_by_pq` 按有序反射三素数的 b=pq 与素数 r 精确重排实际正项。原盒三元组与反射三元组分别由其乘积唯一确定。对任意已筛去平方因子的子集也成立。
- `crossing_cell_log_mass` 使用 Mathlib 的 Chebyshev θ 界，将任意一对倍增区间的三重对数加权和压到 4(log 4)^3 N。`upper_crossing_rows_bound` 给出 2^J pq ≥ D² 部分的实际权重和 ≤ 2048(log 4)^3(J+1)^2 N/log³ N，条件是 8(J+1)log 2 ≤ log N。D=⌊N^(1/4)⌋。
- `upper_crossing_rows_negligible` 已无条件证明取 J=max(⌊(log N)^(1/3)⌋−1,0) 时上述正项总和为 o(N/log² N)。`blue_frozen_iff_after_upper_crossings` 已将这一删除接到官方冻结命题和已有的平方因子删除。严格 Lean 4.36.0 退出 0，日志 `rough-fifth-blue-crossing-lean.log`，所列 6 项结果均只用 propext、Classical.choice、Quot.sound。无整题提交。
- 接下来需处理 D<pq<D²/2^J 的三素因子正项，以及四因子以上反射数与负项的净和。优先解析有三个不同可见素因子的局部权重，再做真实行上的比较。

## 2026-12-10 21:38 蓝队固定双乘积上的素数对上界

- `RoughFifthBlueThreeVisible.lean` 的 `reverse_tail_three_visible_formula`、`reverse_tail_three_visible_pos_iff` 对恰有三个不同可见素因子 p<q<r≤D、n=pqrk 的所有行（k 可含重复素因子）证明了精确长项公式与正项判据 D<qr。`blue_four_factor_positive_reflection` 给出真实反例：N=149342，原盒 (11,13,349)，反射数 99435=3·5·7·947，D=19。严格核验退出 0。
- 从 GitHub 的 `Conjectures.TwinPrimes.CofactorTwoLinearSieve`（Goldbach 95b327d）直接复用有限 Selberg 筛、任意偏移区间的周期计数和平方自由局部因子。上游源于 `openai/math` 的 `lean/OAI/NumberTheory/EgyptianFractions`（3344da5）。已用本机 Lean 4.36 编译该 GitHub 文件到 verified-deps。其他线索：DeepMind 的 `PaperLib/NumberTheory/Sieve/BilinearLargeSieve.lean` 中 primeModulus_globalBilinear_le 需素数模数与特征平均，未替代本题合数模数的带符号估计。Lichtman arXiv:2309.08522 的分布结果还需要核对具体权重的可分解性及随 N 变化的移位。
- `RoughFifthBlueCrossingSieve.lean` 的 `crossing_line_data`、`crossing_line_param` 在真实原盒和反射盒证明 aw+br=N、a⊥b、ab⊥N，其中 a=uv、b=pq。整数解唯一由 (w+bj,r−aj) 给出。对素数 ℓ∣abN 恰排除一类，其余素数恰排除两类；`switch_root_count_eq_goldbach` 对任意平方自由 d 精确匹配 GitHub 已验证根数，`blue_crossing_interval_discrepancy` 界住区间截断误差。
- `blue_crossing_uniform_prime_pair_upper` 证明任意充分长 H 上同时为素数的实际参数至多 4114·S(abN)H/log²H，计入小素数。`blue_crossing_full_fiber_bound` 进一步对每个充分大的偶数 N、所有 a,b 同时证明实际该组第三素数个数乘 ab log²N 至多 4739328·N·S(abN)。从最小 w 开始，H=⌊r/a⌋+1，已证明 abH≤2N 且 N<(3H)^12。`blue_crossing_sector_bound` 对任意有限乘子对集合 P 给整组上界 75829248·N·S(N)·Σ_{P}1/(ab)/log²N。十项导出定理严格编译退出 0，仅有 propext、Classical.choice、Quot.sound。日志 `rough-fifth-blue-crossing-sieve-lean.log`。
- 下一步用最后一个界消去新的窄区间。可优先做固定小 p 的实际正项：D/p<q≤D，在该范围按 Chebyshev 算 Σ1/q=O_p(1/log N)；原盒的 u,v>N^(1/5)，可用 GitHub `RoughFifthThreePrimeFirstBand20002.lean` 的 `RoughFifthThreeHelper.mertens_band` 得 Σ1/(uv)=O(1)。还需接回实际 matchedRows 总和。组间中部抵消和四因子以上净贡献仍开放，暂无整题直传。

## 2026-12-10 蓝队乘积两端和中间区间的实际权重

- `RoughFifthBlueSmallCrossings.lean` 中 `blue_small_crossing_negligible` 消去反射数为三个不同素数 pqr、p<q≤D<r、D<pq 且 p≤Y 的正项。取 D=⌊N^(1/4)⌋、Y=⌊exp(√log D)⌋、B=⌊exp((log D)^(1/4))⌋。
- `blue_product_edge_bound` 和 `blue_product_edges_negligible` 把 p>Y 且 D<pq≤DB 的下端、以及 Ypq>D² 的上端总贡献同时压到任意 ε·#roughWindow，适用于所有充分大的偶数 N 和任意原盒子集。`blue_frozen_iff_after_product_edges` 与官方冻结题面等价。编译记录在 `rough-fifth-blue-small-crossings-lean.log`。
- `surviving_crossing_range` 证明余下三素因子交叉行满足 p>Y、DB<pq≤D²/Y。`surviving_crossing_weight` 证明 Y≥2 时每一条实际余行的权重严格介于 1/2 与 3/4。`surviving_crossing_population_bounds` 把余下带符号总和夹在 R+T/2 与 R+3T/4 之间，T 为剩余三素因子交叉原行的个数，R 为补集原行的精确带符号总和。上述结果均通过 Lean 4.36 严格编译，传递公理为 propext、Classical.choice、Quot.sound。
- 核心未决义务是 R 加实际交叉权重和对所有充分大的偶数 N 都不超过 ε·#roughWindow。R 包括不同大素数组成的半素数的 −1 贡献，以及四因子以上反射数等其他带符号项。下一步在相同原盒控制 R 与交叉行数的差，可先用 `crossing_sum_by_pq` 按 b=pq 对真实计数加权。只给交叉行数固定常数倍上界还未得到任意 ε 的结论。
- 本轮官方目录 Blue、Red A 都为 proved=false。蓝队报备已恢复有效，无整题提交。原 AI4Math 聊天的整点和半点跟进读取本检查点。

## 2026-12-10 22:05 蓝队按乘积计数、精确负项与四素因子正项

- `RoughFifthBlueSmallCrossings.lean` 的 `blue_all_crossing_mass_bound` 对所有充分大的偶数 N、原盒任意子集证明全体真正三素因子交叉正项之和 ≤ (75829248·28800)·blueSingularScale(N)。在最小素因子 p≤√D 时控制 q 的倒数和，在 p>√D 时同时控制 p、q 的倒数和。
- 新入口 `RoughFifthBlueCrossingCounts.lean`。设 n=pqr、b=pq、w=log(r)/log(n)。`crossing_weight_at_multiplier` 和 `crossing_mass_by_multiplier` 证明可按 b 汇总真实 r 个数，每项采用 v=1−log(b)/log(N)，有 w≤v≤(1+2log(3)/log(N))w。`blue_counted_mass_error` 证明替换造成的总增长 ≤ ε·#roughWindow，统一覆盖所有充分大的偶数、原盒任意子集。
- `rough_non_prime_power_weight` 给每个 n>1、minFac(n)>D、n 非素数幂的反射行精确权重 −1。`blue_frozen_iff_counted_balance` 把蓝队官方题面接到「按 b 加权的交叉计数 − 这批真实负行的个数 + 补集原行的实际带符号和」。该等价已编译；这个合计量的统一任意小上界仍开放。
- `blue_two_visible_residual_four` 处理余下原行中恰有两个可见素数 p<q≤D、p>⌈(log N)^9⌉、pq>D、权重为正的情形。剥离已计数的三素因子交叉行后，必有 n=pqrs、D<r<s，r、s 均为素数，且权重精确等于 log(rs)/log(n)。证明从真实原行的平方约束、可见根基与四次根截断导出。
- `RoughFifthBlueCrossingSieve.lean` 的 `reflected_multiplier_line`、`primitive_rough_line_upper` 将两线性式的 Selberg 筛接到合成余因子。`blue_four_prime_offsets_upper` 给出有限区间不等式，`blue_four_prime_offsets_log_bound` 对充分大的 H≤N、满足余因子非负的任意偏移区间，在真实蓝队乘子直线上证明四素因子候选偏移数乘 log²H ≤ 4114·H·S(abN)，a=uv、b=pq。范围只涉及指定的两个可见素因子类及对大素因子的筛选。三个相关模块 Lean 4.36 编译退出 0。公理均为 propext、Classical.choice、Quot.sound。日志见 `rough-fifth-blue-crossing-counts-lean.log`、`rough-fifth-blue-small-crossings-lean.log`、`rough-fifth-blue-crossing-sieve-lean.log`。
- 下一步在同一 N 的真实行上控制 `countedBlueBalance`，重点比较按 b 汇总的正项与 `roughNegativeRows` 的负计数。四素因子区间上界可从固定 a,b 的最小 w 开始，取 H=⌊k/a⌋+1（k=rs），转成整组上界。尚需处理 p 不超过平方截断及三种以上可见素因子的剩余配置，再控制整体抵消。官方 Blue 和 Red A 本轮目录均为 proved=false，蓝队仍开放，暂无整题提交。沿用原 AI4Math 整点、半点跟进。

## 2026-12-10 蓝队的全部双可见计数与三可见负项

- RoughFifthBlueTwoVisible.lean 已修复实际系数对的换元，严格编译通过。two_prime_denominator_comparison 对删去 p,q 的 Selberg 分母给出因子 4 的比较；blue_two_visible_full_fiber_bound 包括重复因子和合成余因子。blue_small_two_visible_card_negligible 对 p≤⌊exp(√log D)⌋、D<pq 的全部双可见原行证明任意小预算，blue_frozen_iff_after_small_two_visible 消去该块。
- RoughFifthBlueVisibleCounts.lean 的 blue_two_visible_population_bound 和 blue_two_visible_count_error 对全体恰有两个可见素因子、p<q≤D<pq 的实际原行成立。按 b=pq 计数，单行将 log(n/b)/log n 替换为 1−log b/log N 后，增加量介于 0 与 log 3/log N；单组不限制 n/b 的因子或重数。归并误差统一为 o(#roughWindow)。blue_frozen_iff_visible_count_balance 将官方题面等价为双可见加权计数减去粗合数中非素数幂的真实个数，再加其余原行的精确带符号和。相关乘子覆盖在 RoughFifthBlueSmallCrossings.lean 的 blue_all_multiplier_cover。
- RoughFifthBlueThreeVisibleCredit.lean 的 blue_three_visible_negative_weight 与 blue_three_visible_negative_credit 证明，恰有三个可见素因子 p<q<r 且 qr≤D<pqr 时，每行权重满足 (8w+5)log n ≤ 3log 3；N≥3^16 时 w≤−3/5。visible_balance_le_with_three_credit 已从同一 S 的余额扣除这批行的 3/5 计数。还需要实际负计数或和式的共同抵消估计。三个模块核验日志分别为 rough-fifth-blue-two-visible-lean.log、rough-fifth-blue-visible-counts-lean.log、rough-fifth-blue-three-visible-credit-lean.log。传递公理均为 propext、Classical.choice、Quot.sound。
- Blue 与 Red A 的官方目录均为 proved=false；本轮蓝队报备 ID 20645，无整题提交。接续以 visibleCountBalance 与剩余原行作为入口，沿用原聊天整点和半点安排。

## 2026-12-10 22:36 蓝队固定素因子配对与超过四次根的进展

- RoughFifthBlueRowSign.lean 的 fixed_prime_tail_interval 适用于任何 n>1、p≤D 且 p∣n 的素数 p，不要求平方自由。把短除数 d 与 pd 配对后，仅需 1≤d≤D、d∣n、p∤d。pd≤D 时两项的对数差为 log p，pd>D 时保留 log(n/d)；统一乘 μ(d)/log n。完整长项等于 normalizedMangoldt n 减去该短和。若不同可见因子的乘积 R>D，normalizedMangoldt n=0，见 visible_prime_paired_interval。R≤D 的行也有精确式。RoughFifthBlueThreeVisibleCredit.lean 的 reverse_tail_eq_paired_reflection 和 blue_frozen_iff_paired_count_balance 已把这些式子接入官方题面的等价归约，余集的可见素因子数任意。
- blue_fixed_prime_progression_columns 对任意固定 p≤D、原盒子集 S，直接在 p∣n 的全部原行上求和。得到 normalizedMangoldt 总和减去按 d 分组的带符号列，每列仅数满足 pd∣n 的实际原行，保留对数权重。跨 p 求和会重复计入含多个指定素因子的行，须使用不交分组或去重权重。
- RoughFifthBlueReverseBV.lean 的 blue_reverse_bv_thirteen_fiftieths、blue_reverse_prime_rows_thirteen_fiftieths 把蓝队实际素数行的 BV 有效模数提高为 N^(13/50)。各原行端点 t≥N^(26/45) 与单行的 t^(9/20) 上限给出此范围。blue_fixed_prime_column_bv 因而覆盖每个固定 p≤N^(1/100) 的全段 d≤⌊N^(1/4)⌋；它估计的是原盒素数行的对数加权前缀误差，逐个 p 一致。尚需对实际分组中的 p 合计误差，并处理 pd 超过 N^(13/50) 的列和最终正负差。勿把逐 p 的 o(N/log²N) 相加视作统一总误差。
- 相关模块在现有 Lean 4.36.0 环境以 strict 选项及 warningAsError 编译退出 0。导出定理仅依赖 propext、Classical.choice、Quot.sound。有限枚举例 N=2^26，D=90，原盒 5472 行，双可见且 pq>D 的行有 570 条，三可见且 qr≤D<pqr 的行有 158 条；这些是 Python 整数枚举。
- 下一步从 blue_fixed_prime_progression_columns 和 blue_fixed_prime_column_bv 联合入手，先对固定 p 的变化对数权做分部求和，保留两个端点。再处理跨 p 去重、聚合模数与 signed balance。官方程序当前暂无完整证明提交，原 AI4Math 每半小时续接此检查点。

## 2026-12-10 22:40 小素因子列的联合前缀误差已闭合

- 新证明 blue_joint_small_prime_column_bv（RoughFifthBlueThreeVisibleCredit.lean）将全部 p≤Y≤N^(1/100)、1≤d≤⌊N^(1/4)⌋、p∤d、gcd(pd,uvN)=1 的 |reversePrefixError(N,uv,pd,T(u,v))| 同时求和，结果对任意 ε>0 最终 ≤ εN/log²N。重复模数按实际可选的 p 计数，由 ω(m)≤log N/log 2 控制。RoughFifthBlueReverseBV.lean 的 blue_reverse_bv_log_weighted 用单行 BV 的第五次对数节省，吸收这整个重复因子。两文件严格编译退出 0，导出定理仅含标准公理。上一节中逐 p 的前缀误差聚合义务至此已闭合。
- 尚待把这个共同端点的结果应用到 blue_fixed_prime_progression_columns 的两种随 w 变化的对数权。已有 RoughFifthBlueReverseShort.lean 的 signed_abel_bound 和 reverse_kernel_bounds 可复用：在 C=(log N)/4 时，内段 log(p)/(log n log w) = (log p/C)(reverseKernel(0)−reverseKernel(C))；外段 (1−log d/log n)/log w 是 reverseKernel(0)、reverseKernel(C) 的凸组合。还需计算算术主项、连接互斥的实际原行，控制更大模数的带符号余项与负行数量。该联合定理本身只估计前缀误差。原聊天的半小时自动跟进读取本节，官方整题尚未提交。
- 本轮最后一次官方研究报备 ID 20777，gap_status=open，pending_verifications=0。

## 2026-12-10 22:55 蓝队带权列与两个截断点的共同主项

- 用户最新指示只做蓝队 L-goldbach-blue-rough-fifth-small-product-switch。原聊天每小时整点与半点的活动跟进已同步为仅做此题。
- RoughFifthBluePairedAbel.lean 的 blue_joint_weighted_prime_columns 已严格编译。对所有 p≤Y≤N^(1/100)、d≤D=⌊N^(1/4)⌋、p∤d、pd 与 aN 互素的列，在整段实际原行取分部求和，将带有原对数权的素数列质量减去精确的 φ(pd) 模型。三重总和对每列先取绝对值，仍为 o(N/log²N)。复用 RoughFifthBlueReverseShort.lean 中已编译的 blue_two_kernel_abel。
- RoughFifthBluePairedMoments.lean 的 blue_paired_model_two_cutoffs 和 blue_paired_moment_cancellation 已通过严格 Lean，两个端点 D 和 D/p 在同一模数 q=aNp 上，有完全相同的对数矩奇异主项。差 B_q(D)−B_q(D/p) 以及两个零阶矩均有任意次对数节省。本轮列出的定理仅使用 propext、Classical.choice、Quot.sound。
- 其余模数与未筛去的反射行仍有带符号的单侧上界待证。蓝队官方目录 proved=false，租约 20817 报告 open，暂无完整原题提交。

- 22:59 又完成两次汇总。RoughFifthBluePairedMoments.lean 的 blue_joint_paired_models_negligible 在 (u,v)、p 与 w 的整个范围，即使先对同一 w 的配对模型取绝对值，仍得 o(N/log²N)。RoughFifthBluePairedActual.lean 的 blue_paired_actual_reflected_rows 在每个原始素数行将实际列和精确还原到归一化 Mangoldt 权减长除数和；blue_joint_paired_actual_negligible 及 blue_joint_small_prime_long_tails 证明，按 (u,v,p) 对 p 整除反射数的原行求和，所得长项的绝对值再对所有 (u,v,p) 合计仍为 o(N/log²N)。素数幂只计入其唯一素数底数。严格编译退出 0，公理核查均为标准三项。下一步从该定理接入冻结题面的实际全盒余额，明确保留小素因子相交时的系数。

## 2026-12-10 23:29 蓝队剔除两可见素因子大小接近的整段正项

- 本机先前已通过 `blue_frozen_iff_adjusted_long` 和 `blue_arbitrarily_large_uncovered_rows`。允许的小素因子线性调整保留交集的实系数。对任意阈值 H，都可以构造 N≥H 的实际偶数例子，使某个原行调权后仍至少有 1/3 的正权。这给出对逐行方法的限制，整题要求估计总和。
- 新定理 `blue_close_multiplier_cover` 在 `RoughFifthBlueSmallCrossings.lean`。令 D=⌊N^(1/4)⌋、2≤B、B²≤D。若反射数有 p<q≤D<pq 且 q≤Bp，则 D<p⁴ 且 D<q²。固定 p 以后，q 的倒数和至多 16 log B/log D。合计 p 与原盒乘子 a=uv 后，实际所需系数对构成一个公共覆盖，其倒数和至多 12800 log B/log D。`blue_close_multiplier_cover_negligible` 取 B=⌊exp(√log D)⌋ 并接到官方粗数窗尺度。
- `RoughFifthBlueTwoVisible.lean` 的 `blue_close_two_visible_negligible` 对每个充分大的偶数和任一原盒子集，将恰有这两个可见素因子且 q≤Bp 的实际原行总权重与总行数同时压到任意 ε·#roughWindow。余因子允许合数及重复素因子。`blue_frozen_iff_after_close_two_visible` 将剔除这批原行后的带符号上界接回冻结官方命题。两份源码以本项目 Lean 4.36.0 严格选项编译退出 0，公理为 propext、Classical.choice、Quot.sound。记录见 `rough-fifth-blue-close-multiplier-lean.log` 与 `rough-fifth-blue-close-two-visible-lean.log`。
- 接下来聚合余下的双可见跨界正行（q>Bp），用 b=pq 给同一 N 的实际行分组，以权重 1−log b/log N 比较反射粗合数非素数幂的 −1 贡献，保留其他行的带符号余项。能否达到任意 ε 界仍开放。
- 本轮官方目录 proved=false，研究报备 21011，gap_status=open，pending_verifications=0。当前官方工作树无本题整题直传回执。原 AI4Math 每半小时跟进已开启。

## 2026-12-10 23:47 蓝队共同大素因子列

- `RoughFifthBlueCommonPrime.lean` 在上轮删去接近因子的原行集合上，证明双可见跨界正行和粗合数非素数幂负行都可按同一个整除反射数 n=N−uvw 的素数 r>D 汇总。D=⌊N^(1/4)⌋。每次关联的权重恰为 log r/log n。`blue_square_cut_le_small_prime_limit` 联结对数平方截断与小素因子截断，保证这两类余行平方自由。`blue_common_prime_balance_exact` 是有限总和的精确等式，对所有充分大的 N 成立。`blue_frozen_iff_common_prime_balance` 接入原官方题面，保留两类以外原行的带符号和。
- `blue_common_column_classes` 对每条实际关联将两类的判别降到 m=n/r。正类的可见根基为 p*q，其中 p<q≤D<pq；负类满足 m>1 且 minFac(m)>D。在 m≤D² 时正类恰为 m=pq，负类恰为素数 m>D。`blue_small_cofactor_classes` 给出两个方向；`blue_high_column_by_cofactor` 对 2N≤3rD² 的整列给出实际对数权和式。
- 设 B=⌊exp((log D)^(1/4))⌋。`blue_top_prime_columns_nonpositive` 无条件证明对充分大的 N，若 r>D 为素数且 2N≤3rDB，则上面这两类的第 r 列正质量等于零，正负差非正。`blue_split_common_prime_balance` 在精确总余额中扣除这整段真实负质量。中段 r 的总差以及另外保留的原行仍需共同估计。
- 本机 Lean 4.36.0 严格编译通过，十个导出定理只使用 propext、Classical.choice、Quot.sound。记录在 `rough-fifth-blue-common-prime-lean.log` 与 `rough-fifth-blue-common-prime-import.log`。官方目录仍为 proved=false，本题尚无整题提交。实际研究报备 21098，gap_status=open，pending_verifications=0。
- `common_prime_column_sample.py` 的整数枚举在 N=2²⁸ 走遍原盒 5295 行，在 391 个非空高列中找出 4 个含双可见跨界正行且没有对应粗合数负行的列。r=108917 时，原行 (53,59,47147) 反射到 121006787=11·101·108917。下一步对中段 r 作成组比较，并保留其余原行的实际符号。有限样本只说明该量级存在正列。
- 用户指定 GitHub 使用私有仓库 PoKerFac3AW/AI4Math。初始源码与核验快照已推送，公开的 PoKerFac3AW/01 未推送研究文件。后续以本检查点继续蓝队。


## 2026-12-11 00:02 蓝队的成组素因子计数与特殊列

- `RoughFifthBlueColumnWitness.lean` 已修复并严格编译。`blue_concrete_prime_column` 与 `blue_concrete_column_positive` 证明 N=2²⁸、r=108917 的整个原盒仅有 (53,59,47147) 落入此列，实际反射长权为 log(108917)/log(121006787)>0。
- `RoughFifthBlueRectangleCounts.lean` 的 `blue_prime_batch_rectangle_exact` 将任意素数批次的实际关联，按 r>k 与 n≤x 两个条件，写成带符号整数计数的非负线性组合。`blue_rectangle_weight_mono` 保留原符号的单侧单调性。`blue_frozen_iff_rectangle_balance` 保留其他全部原行，将精确恒等式接回冻结题面。思路来源为 OpenAI 的加权分部求和，原文件见 https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/OrdinaryCorrelations/AbsoluteDefect/WeightedPartialSumBound.lean 。
- 同文件的 `blue_batch_endpoint_error` 与 `blue_batch_endpoint_negligible` 将分母由 log n 冻结到 log N。一个正行的全部选定素因子的对数之和至多 log n，因此误差最多 log 3/log N。负行的替换只抬高上界。一次处理任意一整批 r，截断点允许随 N 选取，实际总误差上界为任意 ε 乘官方粗数窗。逐批累加该 ε 上界需要另行分配误差。
- `RoughFifthBlueExceptionalColumn.lean` 的 `blue_third_prime_above_sqrt` 证明对 N≥3¹² 原盒第三素数 w>√N。`blue_ramified_incidence` 证明同时整除 N 和 n=N−uvw 的素数 r 必等于 w。两个超过 √N 的不同素数不能同时整除 N。把原行映到余因子 m=n/r 后得到单射，`blue_ramified_batch_card` 给出整批关联数至多 ⌊√N⌋。`blue_ramified_batch_negligible` 得到任意两个原盒子集的该批带符号质量绝对值为 o(#roughWindow)。`blue_frozen_of_coprime_endpoint` 给出回到官方题面的充分条件，尚需证明其中的输入 `coprimeEndpointBalance` 单侧界。
- 3 个源码模块严格编译退出 0。新进程独立导入两个入口并打印所有 12 个导出结论的传递公理，仅为 propext、Classical.choice、Quot.sound。记录见 `rough-fifth-blue-rectangle-import.log`。
- `common_prime_column_sample.py 268435456 --batch 65536 131072` 枚举原盒 5295 行。此区间内共有 3 次正关联和 63 次负关联，实际净权重约 −36.5194，冻结分母后约 −35.2434。计数使用整数，对数数值为浮点近似。含该孤立正列的此样本中全部矩形计数均≤0。多组结果留在 `rough-fifth-blue-rectangle-sample.log`。
- 下一步处理 r 不整除 N 的原始关联。先固定原乘子 a=uv 和反射余因子 m，保留 aw+mr=N 的共同区间与互素剩余类，在已验证的高列小余因子范围对 m=pq 与素数 m 的带符号整数计数作分部或切换。共同模数下的素数相关性，以及其他原行的带符号余额，仍需要统一上界。官方题号 L-goldbach-blue-rough-fifth-small-product-switch，研究报备 21165，open，pending_verifications=0，整题未提交。原 AI4Math 聊天的半小时排程为 ACTIVE，最近一次调用收到 HTTP 403 地区错误。

## 2026-12-11 00:22 蓝队在外侧素因子大小接近的区域绕开奇偶比较

- 官方蓝队题面名为“估计中央五次根筛的小乘积三因子切换余项”。局部模型的系数为 1，误差预算为任意 εM，其中 M=#roughWindow。官方把此盒与 #7989 的大乘积盒并列，全窗 3M/10 预算还涉及主项和其他盒。参考题面位于 petrow-young/research/problems/goldbach/routes/rough-fifth-parity/tasks/L-goldbach-blue-rough-fifth-small-product-switch.json。
- RoughFifthBlueSmallCrossings.lean 的 blue_moving_multiplier_cover 允许把 pq 的乘法区间移到任意端点 H。更强的 blue_row_power_window_cover 对每个原乘子 a=uv 可独立指定 H(a)。若 k≥2、B≥2、B^(k²)≤D，覆盖 H(a)/B<pq≤H(a)、p<q≤D<pq 的 (a,pq) 对的倒数总和至多 6400/k。按 p≤B^k 与 p>B^k 切分。前一部分利用 pq>D 强制的 q 区间，后一部分利用 q 落在 H(a)/p 附近的窄区间。两部分各给 32/k 的余因子倒数界。
- RoughFifthBlueCommonPrime.lean 的 blue_high_power_band_official 对任意 ε>0 选定 k。凡 2N≤3AD²、(2J)^(k²)≤D 的素数批次 A≤r≤JA，双可见跨界正关联的总权重≤εM。端点允许随 N 选择。用这个统一估计覆盖整段时仍要计算批次数及其总误差。
- 同文件的 blue_comparable_outer_negligible 对每个固定 J≥1 无条件证明，在现有双可见跨界正行中，只要有大素数 r 整除 n=N−uvw，且 w≤Jr、r≤Jw，这些实际原行的总数及全部长权重都是 o(M)。中央窗给 aw/2<n<2aw，因此余因子 m=n/r 落在 a/(2J)<m<2Ja；小乘积盒保证充分大的 N 有 2Ja≤D²。此时 m=pq 并等于可见素因子之积。取 H(a)=2Ja、B=(2J)²，应用上一条逐 a 的覆盖。blue_frozen_iff_without_comparable_outer 保留原目标等价性和其他所有原行的符号，可直接剔除这个区域。
- RoughFifthBlueOuterResidue.lean 的 blue_large_outer_residue 在每个满足 2w≤r 的实际原行给出 (a,r)=1、m<a，以及 m=(N*r⁻¹ mod a)、w=(N−rm)/a。blue_large_outer_fiber_card 证明每个固定 (a,r) 至多产生一条原行。blue_large_outer_residue_classes 在平方截断和 m≤D² 的既有范围用这个可计算的 m 判别正类 p*q 和负类素数。两个类的联合总量仍开放。
- 以上三个模块严格编译、新进程独立导入退出 0。rough-fifth-blue-outer-import.log 打印本轮 12 个新导出结论、前一轮的蓝队充分条件及全部传递公理。仅见 propext、Classical.choice、Quot.sound。rough-fifth-blue-outer-sample.log 的有限枚举在 N=2²⁸ 的 5295 个原行上重建了 r≥2w 的 4 次正关联与 210 次负关联，4 个选定正行中有 2 个满足 J=3，3 个满足 J=4。样本只用于检验变量切换。
- 下一轮从 blue_frozen_iff_without_comparable_outer 取 J≥2。优先估计相隔较远的一侧 r>Jw：固定 a 后，m 由 N*r⁻¹ mod a 唯一给出，还须保留 r、w 同为素数、原行属于幸存盒，以及 m=pq 和 m 为素数的相对数量，再和 r<w/J 一侧及其他原行统一计账。分布估计需要控制同一个反射方程中的素数相关性。2026-12-11 本轮官方查询 proved=false，最近研究报备 21267，gap_status=open，pending_verifications=0，尚无整题提交。原 AI4Math 半小时排程为 ACTIVE，上次运行因 HTTP 403 地区限制失败。

## 2026-12-11 00:38 蓝队移动分界、真实余因子直线与双素因子配对

- RoughFifthBlueCommonPrime.lean 的 blue_comparable_outer_power_budget 对每个 ε>0 给出统一 K 和 N₀。凡 N≥N₀ 为偶数且 (2J)^K≤D，双可见跨界正行中有某个大素因子 r 与 w 相差至多 J 倍的整批行，其行数和长权重都 ≤ εM。blue_frozen_iff_without_sqrt_log_outer 取实际的 J=⌊exp(√log D)⌋ 并证明删行后的命题等价于官方题面。D=⌊N^(1/4)⌋，M=#roughWindow N。
- RoughFifthBlueOuterLines.lean 的 blue_outer_signed_lines 对任意幸存行子集、任意大素数批次、任意权重，按 (a,m) 重排 r≥2w 一侧的两类真实关联，保留原始素数 w、r=(N−aw)/m 为批内素数、整除性、删行条件与精确端点 (a+2m)w≤N。实际符号只依赖 m。blue_outer_deep_full_window 证明 4m≤a 时这个端点自动满足。blue_outer_line_primitive 和 blue_outer_line_local_roots 给出原直线的互素性、奇异因子分解和逐素数坏剩余类的精确个数。
- RoughFifthBlueOuterPairs.lean 的 blue_pair_cofactor_classes 处理集合中共同整除 n 的一对不同大素数 r<s。令 b=n/(rs)，从 N<(D+1)^4 得 b<(D+1)^2。正类恰为 b=pq 且 p<q≤D<pq；负类恰为 b=1 或 b 是大于 D 的素数。blue_three_blocks_separated 对 n=msr、s,m>D 的真实行证明 (3J)^12≤N 时 Jr<w。对双大因子正行和三大因子负行，互换 r,s 同样适用。
- 同模块 blue_paired_row_mass、blue_paired_column_mass、blue_frozen_iff_paired_columns 已把不重复的大素数对接回冻结题面。含 k≥2 个选定大素数的实际行，将每对的 log(rs)/log n 除以 k−1 后加总，恰好保留原列总权；单因子行保留原权。固定同一对 r,s 可比较余因子 pq、1 和大素数 P。对三大素因子负行，每对系数为 1/2。
- RoughFifthBlueCofactorModel.lean 的 blue_model_cofactor_density、blue_model_outer_lower、blue_model_outer_positive 证明了连续倒数密度模型的公式与正下界。原盒上的联合素数分布仍待证明。outer_cofactor_sample.py 独立按 (a,m) 枚举并与原枚举核对。N=2²⁸ 的原始双素数关联为正 242、负 210，原始净对数权约 +26.02；删行后变为正 4、负 210，净权约 −138.79。N=2²⁸+2、2²⁸+34 在删行前就有负净权。整数计数为穷举，对数为浮点值。记录在 rough-fifth-blue-cofactor-sample.log。
- 下一步以 blue_frozen_iff_paired_columns 进入低 r 区域。对同一批 rs 在 aw+b·rs=N 中合计 b=pq、b=1、b=P 的原行和系数。保留单大素因子的行及两类以外的有符号余项，再证明对所有充分大偶数的共同单侧上界。模逆与区间的参考是 Goldbach 的 TwinPrimes/SwitchThroughSquareRoot/IncompleteKloosterman 和 DeepMind 的 Sieve/Kloosterman；SemiprimeSieve/BilinearApprox 处理 Selberg 双线性模型。OpenAI 的 WeightedPartialSumBound 可在获得前缀界后恢复权重。Anthropic zeta23 的临界线零点比例目前尚无接入本盒联合素数估计的推论。官方研究报备 21353，gap_status=open、pending_verifications=0。尚无整题提交。

- Lean 4.36.0 在 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true 下严格编译通过。另一进程一起导入 OuterLines、OuterPairs、CofactorModel，核验 18 个导出定理的类型和传递公理，只有 propext、Classical.choice、Quot.sound。详见 rough-fifth-blue-pair-import.log。

## 2026-12-11 蓝队实际双素数权重、精确负计数与零贡献区间

- RoughFifthBluePairDispersion.lean 已严格编译。blue_actual_bulk_far_bound 对每个 ε>0 以及所有充分大偶数 N，将低于等于 N/(D+1) 的实际配对净权平方界为 εM² 加远距且原乘子互素的加权相关和。D=reverseLevel N，M=#roughWindow N。blue_selected_prime_families 证明每列任取一个大于 1 的因子，命中原乘子的合计行数为 o(M)。blue_pair_modulus_above_root 给出 N<(rs)²。
- RoughFifthBluePairCredit.lean 的 blue_above_bulk_weight、blue_above_bulk_credit 在 rs>N/(D+1) 上把实际净权化为反射值 n=rs 的负整数计数，逐个权重为 -1。blue_pair_gap_weight_zero 在 2N≤3(D+1)rs 且 3rs≤N 的整个区间给出逐行零权重。使用 blue_square_cut_le_small_prime_limit 已证明的充分大 N 的截断条件。由 N/3<n<2N/3，余因子 b=n/(rs) 同时大于 1 且至多为 D，两种符号都不出现。
- 两模块在 Lean 4.36.0 严格编译通过，另外通过新进程 import RoughFifthBluePairCredit 核验以上三个主要导出声明及其传递公理，只有 propext、Classical.choice、Quot.sound。输出见 rough-fifth-blue-pair-dispersion.log、rough-fifth-blue-pair-credit.log、rough-fifth-blue-credit-import.log。
- 仍待估计的是低 rs 区间中的远距互素行对，或者直接估计低区净权减去高区实际半素数计数的单侧上界。冻结题面还保留未配对单大素因子项及其余原行。OpenAI 的 weighted_partial_sum_bound 要求所有前缀的消去界，DeepMind 的 abs_selbergS2BilinForm_sub_integral_le 对 Selberg 权重成立，当前没有从两条参考定理推出本盒的联合素数估计。官方研究报备 21474，open，pending_verifications=0，整题尚未提交。

## 2026-12-11 蓝队选题决定

根据用户本轮要求评估时间与成功可能性后，结束对 L-goldbach-blue-rough-fifth-small-product-switch 现有路线的主动投入。已通过 Lean 的配对归约和高区精确负计数作为阶段成果保留，原题未闭合、未提交。两条 AI4Math 跟进在作出决定时均处于暂停状态。重启的数学依据是，出现可应用于真实低区素数行的统一单侧估计，或能直接控制整盒净贡献的新论证。

## 2026-12-11 官方题库复用筛选

- 官方可领接口的 compact 视图共 360 条。以已有 Red A 短模数、Blue 原盒零区间、精确负计数及近距行对估计为匹配条件，对最相关的候选再读取 prepare 的冻结命题。没有发现可直接闭合的开放题。
- 三因子早段 Blue 最贴近 Red A，仍要求真实反射素性与理论密度的系数 1 单侧界。高乘积偏斜和均衡两题使用系数 6/5，要求 a^2>N，现有 Red A 短模数归约无法给这个区间的整盒估计。
- 小根数偶数的平方自由首因子带负部预算（1082 分）是相邻方向的候选，仍缺逐个最小素因子的局部有符号估计。已核验 KcRadicalMoebiusOnPrimes 的全素数窗结果允许不同首因子的正负相消，目标先逐个取负部。与之配套的二阶矩题也需要控制远距相关。
- 半素数尾部两道 606 分题要求 q>N^0.201 的实际整段上界。官方已有首段和 0.201 到 0.202 的第二段估计。Blue 的高区精确负计数是幸存切换盒的子集计数，对整窗尾部没有所需上界。
- 官方 prepare 返回 Red A 与小乘积 Blue 关闭新增拆分。已核验成果仍可随真正闭合的后续引用项使用。本轮无新增整题 Lean 证明、官方提交或裁决。

## 2026-12-11 ProofMesh 半小时续作

- 原 AI4Math 每半小时跟进已启用，改为 Mesh 优先。首选 Mertens 节点认领时已不开放，DeepMind 乘积模块也在该任务签名范围之外。Twin Primes 的原近似候选当轮无就绪节点。红蓝已核验源文件继续本地保留。
- Mesh 派发无假设的 False 节点，已报告命题问题并释放。随后认领 L-twin-primes-red-b-signed-tail-from-five-factors 的 micro_c6f0122a716b4707b2bda5012e60e026_4（租约 epoch 5）。work/MeshConductorCorrection.lean 已在本机严格编译，只有 propext、Classical.choice、Quot.sound。证明用按素因子分组的同类技术；本节点无需导入红蓝研究稿。Mesh 草稿复核 vj_da7226f9e4184003af00454a468acb2f 已通过，正式提交标识 conductor-correction-proof-e5-20261211。
- 正式提交 vj_cd9a908f37794d55b4b0539c6fb0225b 已 DONE、ok=true、compiler_checked=true，Mesh 编译了冻结命题。
- 已随后认领 L-twin-primes-switch-through-square-root / pm_switch_large_modulus_short_prime_gaps（epoch 9）。work/MeshSwitchPrimeGap.lean 严格编译，sum_block_even 把所有奇数步长精确剔除，pairCount_eq_zero_at_cutoff 进一步剔除 4pj d≥X 的计数。Mesh 已保存检查点，租约保留。原节点仍需剩余偶步长的有符号抵消。这轮暂未拆分，因为已闭合的重排可直接进辅助引理，剩余估计仍是一个分析问题。

## 2026-12-11 ProofMesh 大模数分列恒等式

- 在同一孪生素数切换节点 pm_switch_large_modulus_short_prime_gaps 上，严格核验 double_shift_count_add_diag 和 signed_column_eq_centered，源码 work/MeshSwitchPrimeGap.lean，日志 work/mesh-switch-prime-gap-lean.log。正步长和精确等于同余列中递增素数对的数量；原单列带符号表达式等于 (H-Q/φ)^2 - (1-2/φ)H - Q/φ²。H 为命中该同余类的素数数，Q 为全窗素数数。切换求和次序后可应用到实际全式。需要对保留了对角扣除项的全式给出对数节省，原节点未完成。
- 当前任务不允许导入 PaperLib.NumberTheory.Sieve.FullBombieriVinogradov；该定理的平方根水平也低于当前大模数段。五分钟排程保持启用，优先引用红蓝已核验结果及 google-deepmind/formal-papers、anthropics/formal-math、openai/math、CGandGameEngineLearner/goldbach-proofs。Mesh 已保存新增证明检查点，租约保留。
