import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Real FourierTransform SchwartzMap
namespace BlueModulusGrid

/-- Use f(x) = G(8 D x), x = log n / (8 D). On the full truncated Euler
range n ≤ exp(6 D), no aliases enter and the reflected image is zero. -/
theorem no_alias (f : 𝓢(ℝ, ℂ))
    (lo : ∀ t : ℝ, t ≤ 1/16 → f t = 0) (hi : ∀ t : ℝ, 1/8 ≤ t → f t = 0)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 3/4) :
    (∑' n : ℤ, 𝓕 f n * fourier n (x : UnitAddCircle)) = f x ∧
    (∑' n : ℤ, 𝓕 f n * fourier n ((-x : ℝ) : UnitAddCircle)) = 0 := by
  have aux (y : ℝ) (a : -(3/4) ≤ y) (b : y ≤ 3/4) :
      (∑' n : ℤ, 𝓕 f n * fourier n (y : UnitAddCircle)) = f y := by
    rw [← SchwartzMap.tsum_eq_tsum_fourier, tsum_eq_single (0 : ℤ)]
    · simp
    intro n hn
    rcases lt_or_gt_of_ne hn with h|h
    · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      exact lo _ (by linarith)
    · have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact hi _ (by linarith)
  exact ⟨aux x (by linarith) hx', (aux (-x) (by linarith) (by linarith)).trans
    (lo _ (by linarith))⟩

end BlueModulusGrid
#print axioms BlueModulusGrid.no_alias
