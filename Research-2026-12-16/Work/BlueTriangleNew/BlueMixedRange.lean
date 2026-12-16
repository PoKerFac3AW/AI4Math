import Mathlib
namespace MixedRange
theorem saving (a b h c : ℝ)
    (ha : 488/1000 ≤ a) (hb : a ≤ b)
    (ht : a+b ≤ 1012/1000) (hh : h ≤ 1/100) (hc : c ≤ 1/10000) :
    let d := a+b-1+c
    h+17*d/20+c-3*(a+b)/20+b/4 ≤ -1/3000 ∧
    h+d+c-a/8 ≤ -1/3000 := by
  dsimp
  constructor <;> linarith
theorem no_zero (p x k l : ℕ) (cp : p.Coprime x)
    (hk : 0 < k) (hu : k < p) : k*x ≠ l*p := by
  intro he
  have h : p ∣ k*x := by rw [he]; exact dvd_mul_left _ _
  exact (not_le.mpr hu) (Nat.le_of_dvd hk (cp.dvd_of_dvd_mul_right h))
end MixedRange
#print axioms MixedRange.saving
#print axioms MixedRange.no_zero
