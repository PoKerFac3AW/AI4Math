import Mathlib
namespace BluePeak
theorem same_base (p q a b k l : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hk : 0 < k) (hs : k < p^a) (he : k*q^b = l*p^a) : p = q := by
  by_contra hn
  have h : Nat.Coprime (p^a) (q^b) :=
    ((Nat.coprime_primes hp hq).mpr hn).pow _ _
  have dv : p^a ∣ k*q^b := by rw [he]; exact dvd_mul_left _ _
  exact (not_le.mpr hs) (Nat.le_of_dvd hk (h.dvd_of_dvd_mul_right dv))

theorem spacing (h y g σ : ℝ) (hy : y+σ ≤ max h (1/2))
    (hg : g ≤ σ/4) (hs : 0 < σ) :
    y+g < h-σ/2 ∨ 2*y+g < 1-σ := by
  rcases le_max_iff.mp hy with e|e
  · left; linarith
  · right; linarith
end BluePeak
#print axioms BluePeak.same_base
#print axioms BluePeak.spacing
