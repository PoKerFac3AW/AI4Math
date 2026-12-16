import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
theorem fourBlockInt (i j k l : ℤ) (hi : 0 ≤ i) (hik : i < j) (hj : j < 8)
    (hk : 0 ≤ k) (hkl : k < l) (hl : l < 8) (hij : j ≤ i+2) (hkl' : l ≤ k+2)
    (h1 : i ≠ k) (h2 : i ≠ l) (h3 : j ≠ k) (h4 : j ≠ l) :
    ((i+j-k-l)^2 + (4-(j-i)^2) + (4-(l-k)^2) - 12)^2 ≠ 4*(4-(j-i)^2)*(4-(l-k)^2) := by
  intro hh
  let M := i+j-k-l
  have sq12 : M^2 ≠ 12 := by
    intro h
    rcases (show M ≤ -4 ∨ (-3 ≤ M ∧ M ≤ 3) ∨ 4 ≤ M by omega) with h' | h' | h'
    · nlinarith
    · nlinarith [mul_nonneg (show 0 ≤ M+3 by omega) (show 0 ≤ 3-M by omega)]
    · nlinarith
  have sq9 : M^2 = 9 → M = 3 ∨ M = -3 := by
    intro h
    have he : (M-3)*(M+3) = 0 := by nlinarith
    rcases mul_eq_zero.mp he with h'|h' <;> omega
  change (M^2 + (4-(j-i)^2) + (4-(l-k)^2) - 12)^2 = _ at hh
  have hx : j-i = 1 ∨ j-i = 2 := by omega
  have hy : l-k = 1 ∨ l-k = 2 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] at hh <;> norm_num at hh
  · have hp : M^2 * (M^2-12) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with h|h
    · have h0 : M = 0 := by nlinarith
      unfold M at h0
      omega
    · exact sq12 (by omega)
  · have he := sq9 (by nlinarith)
    unfold M at he
    omega
  · have he := sq9 (by nlinarith)
    unfold M at he
    omega
  · exact sq12 (by nlinarith)
#print axioms fourBlockInt
