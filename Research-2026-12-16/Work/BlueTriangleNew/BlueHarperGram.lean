import Mathlib

namespace BlueHarperGram
open Finset

theorem sparse_row {β : Type*} (P : Finset β) (f : β → ℂ) (D : ℕ)
    (hd : (P.filter fun p => f p ≠ 0).card ≤ D) :
    ‖∑ p ∈ P, f p‖ ^ 2 ≤ (D : ℝ) * ∑ p ∈ P, ‖f p‖ ^ 2 := by
  classical
  let S := P.filter fun p => f p ≠ 0
  have hf : ∑ p ∈ P, f p = ∑ p ∈ S, f p := by
    apply Eq.symm
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    by_contra hne
    exact hn (mem_filter.mpr ⟨hp, hne⟩)
  have hc : (S.card : ℝ) ≤ D := by exact_mod_cast hd
  rw [hf]
  calc
    _ ≤ (∑ p ∈ S, ‖f p‖)^2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (S.card : ℝ) * ∑ p ∈ S, ‖f p‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun p => ‖f p‖)
    _ ≤ _ := by
      apply mul_le_mul hc _ (by positivity) (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p _ _ => sq_nonneg _)

theorem block_creation {α β : Type*} (V : Finset α) (P : Finset β)
    (f : α → β → ℂ) (φ : α → ℝ) (r : β → ℝ) (D : ℕ) (A G : ℝ)
    (hφ : ∀ v ∈ V, 0 ≤ φ v)
    (hd : ∀ v ∈ V, (P.filter fun p => f v p ≠ 0).card ≤ D)
    (hcol : ∀ p ∈ P, ∑ v ∈ V, φ v * ‖f v p‖^2 ≤ r p * (A^2 * G^2)) :
    ∑ v ∈ V, φ v * ‖∑ p ∈ P, f v p‖^2 ≤
      D * ((∑ p ∈ P, r p) * (A^2 * G^2)) := by
  classical
  calc
    _ ≤ ∑ v ∈ V, φ v * (D * ∑ p ∈ P, ‖f v p‖^2) := by
      exact sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_left (sparse_row P (f v) D (hd v hv)) (hφ v hv)
    _ = D * ∑ p ∈ P, ∑ v ∈ V, φ v * ‖f v p‖^2 := by
      rw [sum_comm (s := P), mul_sum]
      apply sum_congr rfl
      intro v hv
      rw [← mul_sum, mul_left_comm]
    _ ≤ _ := by
      rw [sum_mul]
      exact mul_le_mul_of_nonneg_left (sum_le_sum hcol) (by positivity)

#print axioms sparse_row
#print axioms block_creation
end BlueHarperGram