import Mathlib

namespace BlueMirrorSigned
open Finset

/-- Exact lifts force equal reduced ratios and equal Fourier shifts. -/
theorem collision (X h h' k k' v v' : ℤ)
    (hX : 0 < X) (hn : k * v' ≠ 0)
    (hsmall : |h * (k * v') - h' * (k' * v)| < X)
    (he : (X+h) * k * v' = (X+h') * k' * v) :
    k * v' = k' * v ∧ h = h' := by
  have ht : h * (k * v') - h' * (k' * v) = X * (k' * v - k * v') := by
    linear_combination he
  rw [ht, abs_mul, abs_of_pos hX] at hsmall
  have h0 : k * v' = k' * v := by
    by_contra h
    have hb : 1 ≤ |k' * v - k * v'| := by
      have hp := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))
      omega
    exact (not_lt_of_ge (by simpa using mul_le_mul_of_nonneg_left hb hX.le)) hsmall
  have hk : (h-h') * (k * v') = 0 := by
    rw [← h0, sub_self, mul_zero] at ht
    rw [sub_mul]; exact ht
  exact ⟨h0,sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right hn)⟩

/-- Sum the lift lengths before averaging, without pretending
    a short interval contains its expected number of multiples. -/
theorem lift_average {α β ι : Type*} (G : Finset α) (H : Finset β)
    (C : Finset ι) (a : α → ι → ℝ) (b : β → ι → ℝ) (B D : ℝ)
    (hB : 0 ≤ B) (hb : ∀ h ∈ H, ∀ c ∈ C, 0 ≤ b h c)
    (ha : ∀ c ∈ C, ∑ g ∈ G, a g c ≤ B)
    (hd : ∀ h ∈ H, ∑ c ∈ C, b h c ≤ D) :
    (∑ g ∈ G, ∑ c ∈ C, a g c * (∑ h ∈ H, b h c)) ≤ H.card * (B * D) := by
  rw [sum_comm]
  simp_rw [← sum_mul]
  calc
    _ ≤ ∑ c ∈ C, B * (∑ h ∈ H, b h c) := by
      exact sum_le_sum fun c hc =>
        mul_le_mul_of_nonneg_right (ha c hc) (sum_nonneg fun h hh => hb h hh c hc)
    _ = ∑ h ∈ H, B * (∑ c ∈ C, b h c) := by
      rw [← mul_sum, ← mul_sum, sum_comm]
    _ ≤ ∑ _h ∈ H, B * D :=
      sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hd h hh) hB
    _ = _ := by simp

theorem oriented_threshold (γ : ℝ) (hg : 4/91 < γ) :
    1/7 - 7*γ/4 - 3*γ/2 < 0 := by linarith

#print axioms collision
#print axioms lift_average
#print axioms oriented_threshold
end BlueMirrorSigned