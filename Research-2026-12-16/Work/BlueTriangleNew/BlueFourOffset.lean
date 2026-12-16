import Mathlib
open Finset
namespace BlueFourOffset

theorem moving_schur {ι κ σ : Type*}
    (I : Finset ι) (J : Finset κ) (N : Finset σ)
    (p : σ → ℝ) (C : σ → ι → κ → ℂ)
    (A : σ → ι → ℂ) (B : σ → κ → ℂ)
    (D : ℝ) (hp : ∀ n ∈ N, 0 ≤ p n)
    (hr : ∀ n ∈ N, ∀ i ∈ I, ∑ j ∈ J, ‖C n i j‖ ≤ D)
    (hc : ∀ n ∈ N, ∀ j ∈ J, ∑ i ∈ I, ‖C n i j‖ ≤ D) :
    ∑ n ∈ N, p n * ‖∑ i ∈ I, ∑ j ∈ J, C n i j * A n i * B n j‖ ≤
      D / 2 * ∑ n ∈ N, p n * ((∑ i ∈ I, ‖A n i‖ ^ 2) +
        ∑ j ∈ J, ‖B n j‖ ^ 2) := by
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [mul_left_comm (D / 2)]
  apply mul_le_mul_of_nonneg_left _ (hp n hn)
  have row :
      ∑ i ∈ I, ∑ j ∈ J, ‖C n i j‖ * ‖A n i‖ ^ 2 ≤
        D * ∑ i ∈ I, ‖A n i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr n hn i hi) (sq_nonneg _)
  have col :
      ∑ i ∈ I, ∑ j ∈ J, ‖C n i j‖ * ‖B n j‖ ^ 2 ≤
        D * ∑ j ∈ J, ‖B n j‖ ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc n hn j hj) (sq_nonneg _)
  apply (norm_sum_le I _).trans
  apply le_trans _ (show
      ((∑ i ∈ I, ∑ j ∈ J, ‖C n i j‖ * ‖A n i‖ ^ 2) +
       (∑ i ∈ I, ∑ j ∈ J, ‖C n i j‖ * ‖B n j‖ ^ 2)) / 2 ≤
       D / 2 * ((∑ i ∈ I, ‖A n i‖ ^ 2) + ∑ j ∈ J, ‖B n j‖ ^ 2) by
         linarith only [row,col])
  rw [← sum_add_distrib, sum_div]
  refine sum_le_sum fun i _ => ?_
  apply (norm_sum_le J _).trans
  rw [← sum_add_distrib, sum_div]
  refine sum_le_sum fun j _ => ?_
  simp only [norm_mul]
  nlinarith only [mul_nonneg (norm_nonneg (C n i j))
    (sq_nonneg (‖A n i‖ - ‖B n j‖))]

theorem translated_subtraction {ι : Type*} (I : Finset ι)
    (a phase : ι → ℂ) (z : ℂ) :
    (∑ i ∈ I, a i * phase i) - z * (∑ i ∈ I, a i) =
        ∑ i ∈ I, a i * (phase i - z) := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

#print axioms moving_schur
#print axioms translated_subtraction
end BlueFourOffset
