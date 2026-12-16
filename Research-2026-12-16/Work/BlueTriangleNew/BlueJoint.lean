import Mathlib
open Finset
namespace BlueJoint
theorem margins (a b h r β c : ℝ) (hc : 0 < c)
    (hg : 100*c ≤ β-38*r/45) (hr : 0 < r) (hh : 0 ≤ h)
    (hu : h ≤ 1/45-β) (ht : a+b ≤ 1+r) :
    let d := a+b-1+2*c
    let z := (1-h)/2-5*c
    (z ≤ a → h+17*d/20+2*c < 3*(a+b)/20-b/4 ∧ h+d+2*c < a/8) ∧
    (a ≤ z → 1/4 ≤ a →
      h+c+d-a < -2*c ∧ h+c+d+a-b < -2*c ∧ h+d-a < -c ∧ h+d-b/2 < -c) := by
  dsimp
  constructor
  · intro h1
    constructor <;> linarith
  · intro h1 h2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem collision_budget {ι P : Type} (s : Finset ι) (pr : Finset P)
    (f : ι → ℤ) (rel : P → ι → ι → ℝ) (L J : ℝ)
    (he : ∀ i ∈ s, ∀ j ∈ s, f i = f j → ∑ p ∈ pr, rel p i j ≤ L)
    (hn : ∀ i ∈ s, ∀ j ∈ s, f i ≠ f j → ∑ p ∈ pr, rel p i j ≤ J)
    (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (T : ℝ) (ht : ∀ i ∈ s, (∑ j ∈ s, if f i = f j then (1:ℝ) else 0) ≤ T) :
    (∑ p ∈ pr, ∑ i ∈ s, ∑ j ∈ s, rel p i j) ≤
      (s.card:ℝ)*(T*L + s.card*J) := by
  rw [sum_comm]
  apply le_trans _ (show (∑ _i ∈ s, (T*L + s.card*J)) ≤ _ by simp [mul_add])
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ s, ((if f i = f j then (1:ℝ) else 0)*L + J) := by
      refine sum_le_sum fun j hj => ?_
      split
      · next e => simpa using (he i hi j hj e).trans (le_add_of_nonneg_right hJ)
      · next e => simpa using hn i hi j hj e
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (ht i hi) hL) le_rfl
theorem optimum (h r : ℝ) (h1 : r ≤ h) (h2 : 45*h+38*r < 1) : r < 1/83 := by
  linarith
theorem small (a b c r : ℝ) (hr : r < 1/38) (hc : 100*c ≤ r)
    (gap : b+100*c ≤ 1) (hp : 0 < c) (ha : a ≤ 1/4)
    (ht' : a+b ≤ 1+r) :
    let d := a+b-1+2*c
    d+2*c < a ∧ d+2*c < b/20 ∧ d+2*c < b/2-a := by
  dsimp
  exact ⟨by linarith, by linarith, by linarith⟩
theorem prime_hits (pr : Finset ℕ) (x y : ℕ)
    (h : y < x) :
    (∑ p ∈ pr, if x ≡ y [MOD p] then (1:ℝ) else 0) ≤
    ((x-y).divisors.card:ℝ) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hmem
  obtain ⟨_,he⟩ := mem_filter.mp hmem
  exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' h.le).mp he.symm, Nat.sub_ne_zero_of_lt h⟩
end BlueJoint
#print axioms BlueJoint.prime_hits
#print axioms BlueJoint.small
#print axioms BlueJoint.optimum
#print axioms BlueJoint.margins
#print axioms BlueJoint.collision_budget
