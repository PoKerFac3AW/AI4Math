import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open scoped Classical
theorem blueZeroSupport : ∀ b q : ℝ, 0 < b → 0 < q → ∃ s : Finset ℂ, ∀ z : ℂ,
    (if riemannZeta z = 0 ∧ z.re = 1/2 then
    Real.smoothTransition ((|z.im|-b)*q/b) * Real.smoothTransition (2*(b*q-|z.im|)/(b*q)) else 0) ≠ 0 →
    z ∈ s := by
  classical
  intro b q hb hq
  have hf := (isCompact_closedBall (0 : ℂ) (b*q+1)).inter_riemannZetaZeros_finite
  refine ⟨hf.toFinset, ?_⟩
  intro z hn
  by_cases hz : riemannZeta z = 0 ∧ z.re = 1/2
  case neg => exact (hn (if_neg hz)).elim
  rw [if_pos hz] at hn
  have him : |z.im| < b*q := by
    by_contra! h
    have ht : 2*(b*q-|z.im|)/(b*q) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact hn (by rw [Real.smoothTransition.zero_of_nonpos ht, mul_zero])
  rw [Set.Finite.mem_toFinset]
  refine ⟨?_, hz.1⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [hz.2, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith
#print axioms blueZeroSupport