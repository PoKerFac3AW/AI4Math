import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open Filter
theorem blueFloor16 :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ ⌊(1/16:ℝ)*(n:ℝ)/Real.log n⌋₊ ∧
      ∀ r : ℕ, r^4 < n → r ≤ ⌊(1/16:ℝ)*(n:ℝ)/Real.log n⌋₊ := by
  have hlim := (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1/2 by norm_num)).bound
    (show (0:ℝ) < 1/16 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlim,
    eventually_ge_atTop (2:ℕ)] with n hn hn2
  have hpos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have he : Real.log (n:ℝ) ≤ 1/16 * Real.sqrt (n:ℝ) := by
    rw [Real.rpow_one, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hpos.le, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
    exact hn
  have haux : ∀ r : ℕ, r^4 < n → r ≤ ⌊(1/16:ℝ)*(n:ℝ)/Real.log n⌋₊ := by
    intro r hr
    have hsq : r^2 ≤ n := by
      by_cases h : r = 0
      · simp [h]
      · exact (Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 2 ≤ 4)).trans hr.le
    have hsr : (r:ℝ) ≤ Real.sqrt (n:ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hsq)
    apply Nat.le_floor
    apply (le_div_iff₀ hpos).mpr
    have hmul := mul_le_mul hsr he hpos.le (Real.sqrt_nonneg _)
    rw [mul_left_comm, Real.mul_self_sqrt (by positivity)] at hmul
    exact hmul
  exact ⟨haux 1 (by rw [one_pow]; omega),haux⟩
#print axioms blueFloor16