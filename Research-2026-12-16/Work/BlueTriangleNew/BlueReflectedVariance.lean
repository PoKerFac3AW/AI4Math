import Mathlib

open MeasureTheory

namespace BlueReflectedVariance

/-- The algebraic step in the reflected short-window variance identity.
    It makes no estimate of the remaining mixed integral. -/
theorem difference {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (P Q : α → ℝ)
    (hP : Integrable (fun x => P x ^ 2) μ)
    (hQ : Integrable (fun x => Q x ^ 2) μ)
    (hPQ : Integrable (fun x => P x * Q x) μ) :
    (∫ x, (P x + Q x) ^ 2 ∂μ) - (∫ x, (P x - Q x) ^ 2 ∂μ) =
      4 * (∫ x, P x * Q x ∂μ) := by
  have hplus : Integrable (fun x => (P x + Q x) ^ 2) μ := by
    apply ((hP.add (hPQ.const_mul (2 : ℝ))).add hQ).congr
    filter_upwards [] with x
    simp only [Pi.add_apply]
    ring
  have hminus : Integrable (fun x => (P x - Q x) ^ 2) μ := by
    apply ((hP.add (hPQ.const_mul (-2 : ℝ))).add hQ).congr
    filter_upwards [] with x
    simp only [Pi.add_apply]
    ring
  rw [← integral_sub hplus hminus]
  calc
    (∫ x, (P x + Q x) ^ 2 - (P x - Q x) ^ 2 ∂μ) =
        ∫ x, (4 : ℝ) * (P x * Q x) ∂μ := by
          congr 1
          funext x
          ring
    _ = _ := integral_const_mul _ _

end BlueReflectedVariance

#print axioms BlueReflectedVariance.difference

