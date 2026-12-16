import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
theorem blueZeroSupport : ∀ b q : ℝ, ∃ s : Finset ℂ, ∀ z : ℂ,
    riemannZeta z = 0 ∧ z.re = 1/2 →
    Real.smoothTransition ((|z.im|-b)*q/b) * Real.smoothTransition (2*(b*q-|z.im|)/(b*q)) ≠ 0 →
    z ∈ s := by
  classical
  intro b q
  have hf := (isCompact_closedBall (0 : ℂ) (|b|+|b*q|+1)).inter_riemannZetaZeros_finite
  refine ⟨hf.toFinset, ?_⟩
  intro z hz hn
  have him : |z.im| < |b| + |b*q| := by
    by_contra! h
    by_cases hq : 0 < b*q
    · have ht : 2*(b*q-|z.im|)/(b*q) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg b, le_abs_self (b*q)]) hq.le
      exact hn (by rw [Real.smoothTransition.zero_of_nonpos ht, mul_zero])
    · have hqb : q/b ≤ 0 := by
        by_cases hb : b = 0
        · simp [hb]
        have he : q/b = b*q/b^2 := by field_simp
        rw [he]
        exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hq) (sq_nonneg b)
      have ht : (|z.im|-b)*q/b ≤ 0 := by
        rw [mul_div_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [abs_nonneg (b*q), le_abs_self b]) hqb
      exact hn (by rw [Real.smoothTransition.zero_of_nonpos ht, zero_mul])
  rw [Set.Finite.mem_toFinset]
  refine ⟨?_, hz.1⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [hz.2, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith
#print axioms blueZeroSupport