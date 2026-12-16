import Mathlib

namespace BlueMirrorGL1

/-- The unreduced numerator can be nonunit; only the lifted comparison is a unit.
Weights may carry either Fourier sign and the original outer phase. -/
theorem resolve {m : ℕ} [NeZero m] {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → ZMod m) (b : κ → ZMod m)
    (ha : ∀ i, IsUnit (a i)) (U : ι → ℂ) (V : κ → ℂ) :
    (∑ χ : DirichletCharacter ℂ m,
       (∑ i, U i * χ ((a i)⁻¹)) * (∑ j, V j * χ (b j))) =
    ∑ i, ∑ j, U i * V j * (if a i = b j then (m.totient : ℂ) else 0) := by
  classical
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ (ha i) (b j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

/-- Local equality including the discrepancy of the extra sharp denominator shift. -/
theorem local_gate {A B D : ℂ} (h : 1 - A ≠ 0) :
    (1 - D) / (1 - A) - B = (1 - B + (A * B - D)) / (1 - A) := by
  field_simp
  ring

theorem local_match {A B : ℂ} (h : 1 - A ≠ 0) :
    (1 - A * B) / (1 - A) - B = (1 - B) / (1 - A) := by
  rw [local_gate h, sub_self, add_zero]

#print axioms resolve
#print axioms local_gate
#print axioms local_match
end BlueMirrorGL1
