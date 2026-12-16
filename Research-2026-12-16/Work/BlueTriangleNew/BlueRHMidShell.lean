import BlueRHCounterBudget
import BlueMidShell
open BlueActualZeroBudget BlueMidShell Filter Finset
namespace BlueRHMidShell
noncomputable section

theorem mid_two_centers (hRH : MGWLS.RHyp) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ w : ℝ,
      c * (2:ℝ)^t * (t:ℝ)^2 ≤ mass ((2:ℝ)^t) w + mass ((2:ℝ)^t) (w+Real.log 2) :=
  uniform_pair_of_error (BlueRHCounterBudget.littlewood hRH)

theorem mid_two_centers_mathlib (hRH : RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ w : ℝ,
      c * (2:ℝ)^t * (t:ℝ)^2 ≤ mass ((2:ℝ)^t) w + mass ((2:ℝ)^t) (w+Real.log 2) :=
  mid_two_centers (rh_strip hRH)

/-- At every high shell, one of any two neighboring test frequencies
has a definite positive defect even after the fixed medium-gap cut. -/
theorem mid_either (hRH : RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ w : ℝ,
      c * (2:ℝ)^t * (t:ℝ)^2 ≤ mass ((2:ℝ)^t) w ∨
      c * (2:ℝ)^t * (t:ℝ)^2 ≤ mass ((2:ℝ)^t) (w+Real.log 2) := by
  obtain ⟨c,hc,h⟩ := mid_two_centers_mathlib hRH
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [h] with t ht
  intro w
  by_contra! hsmall
  linarith [ht w, hsmall.1, hsmall.2]

#print axioms mid_two_centers
#print axioms mid_two_centers_mathlib
#print axioms mid_either
end
end BlueRHMidShell

