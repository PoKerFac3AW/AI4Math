import Mathlib
open Finset
namespace BlueVisibleBessel

theorem sparse_projection {σ β : Type*} (S : Finset σ) (B : Finset β)
    (C : σ → β → ℂ) (F : β → ℂ) (A : ℝ) (D : ℕ)
    (hA : 0 ≤ A)
    (hr : ∀ s ∈ S, ∑ b ∈ B, ‖C s b‖ ^ 2 ≤ A)
    (hc : ∀ b ∈ B, (S.filter (fun s => C s b ≠ 0)).card ≤ D) :
    ∑ s ∈ S, ‖∑ b ∈ B, C s b * F b‖ ^ 2 ≤
      A * D * ∑ b ∈ B, ‖F b‖ ^ 2 := by
  classical
  let G (s : σ) (b : β) := if C s b ≠ 0 then ‖F b‖ else 0
  have hrow (s : σ) (hs : s ∈ S) :
      ‖∑ b ∈ B, C s b * F b‖ ^ 2 ≤ A * ∑ b ∈ B, G s b ^ 2 := by
    have h : ‖∑ b ∈ B, C s b * F b‖ ≤ ∑ b ∈ B, ‖C s b‖ * G s b := by
      apply (norm_sum_le B _).trans
      refine sum_le_sum ?_
      intro b _
      by_cases he : C s b = 0
      · simp [G, he]
      · simp [G, he, norm_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    apply (sum_mul_sq_le_sq_mul_sq B (fun b => ‖C s b‖) (G s)).trans
    exact mul_le_mul_of_nonneg_right (hr s hs) (by positivity)
  have hcol (b : β) (hb : b ∈ B) :
      ∑ s ∈ S, G s b ^ 2 ≤ (D : ℝ) * ‖F b‖ ^ 2 := by
    calc
      _ = ∑ s ∈ S.filter (fun s => C s b ≠ 0), ‖F b‖ ^ 2 := by
        rw [sum_filter]
        refine sum_congr rfl ?_
        intro s _
        by_cases he : C s b = 0 <;> simp [G, he]
      _ = ((S.filter (fun s => C s b ≠ 0)).card : ℝ) * ‖F b‖ ^ 2 := by
        simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc b hb) (by positivity)
  apply (sum_le_sum hrow).trans
  rw [← mul_sum, sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  rw [mul_sum]
  exact sum_le_sum hcol

end BlueVisibleBessel
#print axioms BlueVisibleBessel.sparse_projection