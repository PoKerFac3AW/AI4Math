import BlueBudgetPartial
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.FinalCoreA

open BlueActualZeroBudget BlueLittlewoodWindows Filter Finset
namespace BlueRHCounterBudget
noncomputable section
set_option maxHeartbeats 800000

theorem nz_eq (T : ℝ) : count T = MGWLS.Nz T := rfl

theorem littlewood (hRH : MGWLS.RHyp) :
    ∃ A T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      |count T - main T| ≤ A * (Real.log T / Real.log (Real.log T)) :=
  MGWLS.Serr_littlewood hRH

/-- The Stage 50 conjectured uniform bound fails for the genuine zeta zeros. -/
theorem refute_D (hRH : MGWLS.RHyp) :
    ¬ ∃ C : ℝ, ∀ J : ℕ, partialBudget J ≤ C :=
  partial_unbounded_of_error (littlewood hRH)

theorem linear_D (hRH : MGWLS.RHyp) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ J : ℕ in atTop, c * J ≤ partialBudget J :=
  partial_linear_of_error (littlewood hRH)

theorem adjacent_D (hRH : MGWLS.RHyp) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t : ℕ in atTop, b ≤ budget t + budget (t+1) :=
  budget_adjacent_of_error (littlewood hRH)

theorem tendsto_D (hRH : MGWLS.RHyp) : Tendsto partialBudget atTop atTop :=
  partial_tendsto_of_error (littlewood hRH)

theorem not_summable_D (hRH : MGWLS.RHyp) : ¬ Summable budget :=
  not_summable_of_error (littlewood hRH)

theorem refute_D_mathlib (hRH : RiemannHypothesis) :
    ¬ ∃ C : ℝ, ∀ J : ℕ, partialBudget J ≤ C :=
  refute_D (rh_strip hRH)

theorem linear_D_mathlib (hRH : RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ J : ℕ in atTop, c * J ≤ partialBudget J :=
  linear_D (rh_strip hRH)

#print axioms MGWLS.Serr_littlewood
#print axioms nz_eq
#print axioms refute_D
#print axioms linear_D
#print axioms adjacent_D
#print axioms tendsto_D
#print axioms not_summable_D
#print axioms refute_D_mathlib
#print axioms linear_D_mathlib
end
end BlueRHCounterBudget

