import GoldbachTwoFrozenTargets
import RedARoughFifthThreeFactorBox
import RoughFifthBlueLowerEdge
import RoughFifthFourier
import RoughFifthLongDual
import RoughFifthLongCoprime
import RoughFifthBlueMertens

/-!
# Goldbach 官方两题的 Lean 进展（2026-12-10）

* Red A：三因子切换盒，乘积位于第一条带之后。
* Blue：粗糙五次根小乘积切换盒。

`GoldbachTwoFrozenTargets.lean` 保留官方 CLI 返回的两个冻结命题。
2026-12-10 通过官方 CLI 复查时，两题的 `proved` 均为 `false`。
本机记录无整题提交及裁决。

## 已核验的主要结果

* 两题：逐行换元、反射计数、局部筛密度乘积、von Mangoldt 加权、
  短长除数分割，以及归约到长除数超额。Red A 的乘积角区和 Blue 的
  固定倍数下边缘也有独立的小误差界。
* Blue：用 DeepMind 的 `ArithmeticFunction.exists_mertens_poly_bound` 无条件证明
  普通 Möbius 前缀节省。两边的有限求和范围在自然数端点恰好相等。
* `RoughFifthMainComparison.lean` 已证明整个奇异主项与中央密度的比较。
  `RoughFifthBlueMertens.lean` 把短模型、前缀节省和实际 Blue 计数接在一起。
* `RoughFifthLongDual.lean` 在固定互补因子 k 时，先合并各行的带符号
  前缀，再进行分部求和，得到实际长块的单侧上界。
* `RoughFifthLongCoprime.lean` 无条件证明，删去 gcd(uv,w)>1 的行内项
  的总代价为 o(N/log² N)。互素部分按完整模数 m=uvd 收集成
  μ(m) 乘以非负权重。Blue 需控制这个带符号和的上侧。
  Red A 还要计入官方奇异主项与短模型之差。

对两盒，正贡献的模数满足 3m<N 且与 N 互素，带符号求和只需平方自由模数。
每个模数最多来自六个有序素数对，在 m≤N^(3/5) 时至多一个，在 m≤N^(4/5) 时至多三个。
对 m≥N^(4/5) 的平方自由模数，互补因子 k 小于所有行的首个素数；
此时参与的素数对只取决于 m，互素过滤可精确删去。
对 Blue 和每个固定的 9/20<θ<1/2，N^(9/20)<m≤N^θ 这一段的有符号总和
为 o(N/log² N)，均匀覆盖这一段的全部前缀。更大模数的单侧抵消仍待证。
对 Red A，任意两个小于固定平方根次幂的截断之间，有符号和等于短模型增量
加 o(N/log² N)。剩余尾和需与官方奇异主项减去相应短模型的差比较。

## 复现

工作区使用 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。
在该 Mathlib 的 Lake 环境运行 `lake env python /本包路径/verify.py`。
按依赖次序编译此入口。包内有官方 `Conjectures/Goldbach/RoughFifthMass.lean`，
以及 DeepMind formal-papers 49b5d41e2a5d1ccbb67c171160a8a5edeb37b275
与 TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0 中用到的 Lean 源文件和许可证。
-/

#check GoldbachTwoFrozenTargets.RedARoughFifthThreeFactorAfterFirstBand
#check GoldbachTwoFrozenTargets.BlueRoughFifthSmallProductSwitch

#print axioms RedAThreeFactorBox.sum_tripleBox_eq_multiplierBox
#print axioms RoughFifthSwitch.red_sum_eq_rows
#print axioms RoughFifthSwitch.blue_sum_eq_rows
#print axioms RoughFifthSwitch.reflectedEulerProduct
#print axioms RoughFifthSwitch.red_signed_upper_iff_weighted
#print axioms RoughFifthSwitch.blue_signed_upper_iff_weighted
#print axioms RoughFifthSwitch.weightedBox_fourier
#print axioms RoughFifthSwitch.red_upper_product_corner_eventually_le
#print axioms RoughFifthSwitch.blue_bounded_ratio_signed_eventually_le
#print axioms RoughFifthSwitch.shortPrimeActual_model_eventually_le
#print axioms RoughFifthSwitch.divisorPrimeBlock_long_eq_reduced
#print axioms RoughFifthSwitch.red_signed_upper_iff_long
#print axioms RoughFifthSwitch.blue_signed_upper_iff_long
#print axioms RoughFifthSwitch.moebiusPrefix_le_of_davenport
#print axioms RoughFifthSwitch.blue_shortPrimeModel_density_eventually_le
#print axioms RoughFifthSwitch.rowPrimes_density_uniform
#print axioms RoughFifthSwitch.switchSingularMain_density_eventually_le
#print axioms RoughFifthSwitch.blue_short_model_main_error
#print axioms RoughFifthSwitch.blue_count_minus_main_minus_long
#print axioms RoughFifthSwitch.long_prime_row_abel
#print axioms RoughFifthSwitch.divisorPrimeBlock_long_eq_columns
#print axioms RoughFifthSwitch.long_column_abel
#print axioms RoughFifthSwitch.long_block_le_column_prefix
#print axioms RoughFifthSwitch.sharedFactorDivisorMass_le
#print axioms RoughFifthSwitch.coprimeThird_error_eventually_le
#print axioms RoughFifthSwitch.coprime_long_eq_modulus_sum
#print axioms RoughFifthSwitch.longModulusMass_nonneg
#print axioms RoughFifthSwitch.long_block_modulus_error_eventually_le
#print axioms RoughFifthSwitch.blue_count_main_modulus_error
#print axioms RoughFifthSwitch.red_count_short_model_modulus_error
#print axioms RoughFifthSwitch.longModulusMass_eq_progression
#print axioms RoughFifthSwitch.long_modulus_sum_eq_reduced
#print axioms RoughFifthSwitch.modulus_pair_card_by_level
#print axioms RoughFifthSwitch.longModulusMass_le_prime_count_by_level
#print axioms RoughFifthSwitch.longModulusMass_upper_band
#print axioms RoughFifthSwitch.shortPrimeActual_model_subHalf
#print axioms RoughFifthSwitch.red_modulus_band_subHalf
#print axioms RoughFifthSwitch.moebiusPrefix_log_saving
#print axioms RoughFifthSwitch.blue_count_main_reduced_modulus_error
#print axioms RoughFifthSwitch.blue_modulus_band_subHalf
#print axioms RoughFifthSwitch.blue_count_main_subHalf_tail
