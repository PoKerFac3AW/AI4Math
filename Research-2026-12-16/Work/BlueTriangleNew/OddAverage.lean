import Mathlib.Algebra.Field.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open Finset
namespace OddAverage
theorem inverse_box {K : Type*} [Field K] (z : K)
    (hz : z ≠ 0) (h1 : z ≠ 1) (h : ℕ) :
    (∑ k ∈ range h, z⁻¹ ^ k) = z * (∑ k ∈ range h, z ^ k) / z ^ h := by
  rw [geom_sum_inv h1 hz, geom_sum_eq h1]
  have hp : z ^ h ≠ 0 := pow_ne_zero h hz
  have hm : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  simp only [inv_pow]
  field_simp
theorem signed_box {K : Type*} [Field K] (z : K)
    (hz : z ≠ 0) (h1 : z ≠ 1) (h : ℕ) :
    (∑ k ∈ range h, (z ^ k - z⁻¹ ^ (k + 1))) =
      (z ^ h - 1) * (∑ k ∈ range h, z ^ k) / z ^ h := by
  simp only [sum_sub_distrib, pow_succ, ← sum_mul]
  rw [inverse_box z hz h1 h]
  have hp : z ^ h ≠ 0 := pow_ne_zero h hz
  field_simp
theorem fourth_power_kernel {K : Type*} [Field K] (z t : K)
    (hz : z ≠ 0) (h1 : z ≠ 1) (ht : t ≠ 0) (h : ℕ) :
    ((∑ k ∈ range h, z ^ k) * (∑ k ∈ range h, z⁻¹ ^ k) / t) *
      ((∑ k ∈ range h, (z ^ k - z⁻¹ ^ (k + 1))) / (2 * t)) =
      z * (z ^ h - 1)^4 / (2 * t^2 * (z ^ h)^2 * (z - 1)^3) := by
  rw [signed_box z hz h1 h, inverse_box z hz h1 h, geom_sum_eq h1]
  have hp : z ^ h ≠ 0 := pow_ne_zero h hz
  have hm : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp
theorem geometric_quarter (n : ℕ) :
    (∑ j ∈ range n, (1 / 4 : ℝ)^j) ≤ 4 / 3 := by
  have hg := geom_sum_mul (1 / 4 : ℝ) n
  have hp : 0 ≤ (1 / 4 : ℝ)^n := pow_nonneg (by norm_num) _
  nlinarith

theorem complex_kernel_high (z : ℂ) (t delta : ℝ) (h : ℕ)
    (hz : ‖z‖ = 1) (h1 : z ≠ 1) (ht : 0 < t)
    (hd : 0 < delta) (hzd : delta ≤ ‖z - 1‖) :
    ‖((∑ k ∈ range h, z ^ k) * (∑ k ∈ range h, z⁻¹ ^ k) / (t : ℂ)) *
      ((∑ k ∈ range h, (z ^ k - z⁻¹ ^ (k + 1))) / (2 * (t : ℂ)))‖ ≤
        8 / (t^2 * delta^3) := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  rw [fourth_power_kernel z (t : ℂ) hz0 h1 ht0 h]
  have hn : ‖z ^ h - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖z ^ h‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hz]
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, htwo, hz, one_pow, one_mul, mul_one,
    abs_of_pos ht]
  calc
    _ ≤ 2^4 / (2 * t^2 * delta^3) := by gcongr
    _ = _ := by ring
theorem high_tail_budget (n : ℕ) (a : ℕ → ℝ) (C B : ℝ)
    (hC : 0 ≤ C) (_hB : 0 < B)
    (ha : ∀ j ∈ range n, a j ≤ (C / B^2) * (1 / 4 : ℝ)^j) :
    (∑ j ∈ range n, a j) ≤ 4 * C / (3 * B^2) := by
  calc
    _ ≤ ∑ j ∈ range n, (C / B^2) * (1 / 4 : ℝ)^j := sum_le_sum ha
    _ = (C / B^2) * ∑ j ∈ range n, (1 / 4 : ℝ)^j := by rw [mul_sum]
    _ ≤ (C / B^2) * (4 / 3) :=
      mul_le_mul_of_nonneg_left (geometric_quarter n) (div_nonneg hC (sq_nonneg B))
    _ = _ := by ring
#print axioms inverse_box
#print axioms signed_box
#print axioms fourth_power_kernel
#print axioms complex_kernel_high
#print axioms high_tail_budget
end OddAverage
