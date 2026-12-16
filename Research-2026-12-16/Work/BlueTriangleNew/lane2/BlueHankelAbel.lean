import Mathlib
/- Finite, exact partial summation for a dyadic reciprocal-phase multiplier.
The cancellation bound on prefixes is an input, not an axiom or a claim of
a verified oscillatory integral estimate. -/
open Finset
namespace BlueHankel
noncomputable section

def pref (f : ℕ → ℂ) (n : ℕ) : ℂ := ∑ j ∈ range n, f j

theorem abel (f w : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range n, f j * w j) =
      pref f n * w n +
      ∑ j ∈ range n, pref f (j+1) * (w j - w (j+1)) := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have e : pref f (n+1) = pref f n + f n := sum_range_succ f n
    rw [sum_range_succ, ih, sum_range_succ (fun j => pref f (j+1) * (w j - w (j+1))), e]
    ring

theorem weighted (f w : ℕ → ℂ) (n : ℕ) (B V : ℝ) (hb : 0 ≤ B)
    (hp : ∀ k, k ≤ n → ‖pref f k‖ ≤ B)
    (hv : ‖w n‖ + ∑ j ∈ range n, ‖w j - w (j+1)‖ ≤ V) :
    ‖∑ j ∈ range n, f j * w j‖ ≤ B * V := by
  rw [abel]
  refine (norm_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hv hb))
  rw [mul_add, mul_sum, norm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right (hp n le_rfl) (norm_nonneg _))
    ((norm_sum_le _ _).trans (sum_le_sum ?_))
  intro i hi
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hp (i+1) (mem_range.mp hi)) (norm_nonneg _)

def reciprocal (g : ℕ) (x : ℝ) (j : ℕ) : ℂ :=
  (ArithmeticFunction.moebius (g+j) : ℂ) *
    Complex.exp (-(2 * Real.pi * x / (↑(g+j : ℕ) : ℝ) : ℝ) * Complex.I)

theorem multiplier (g n : ℕ) (x B V : ℝ) (w : ℕ → ℂ)
    (hb : 0 ≤ B) (hp : ∀ k, k ≤ n → ‖pref (reciprocal g x) k‖ ≤ B)
    (hv : ‖w n‖ + ∑ j ∈ range n, ‖w j - w (j+1)‖ ≤ V) :
    ‖∑ j ∈ range n, reciprocal g x j * w j‖ ≤ B * V :=
  weighted _ _ _ _ _ hb hp hv

end
end BlueHankel
#print axioms BlueHankel.multiplier
