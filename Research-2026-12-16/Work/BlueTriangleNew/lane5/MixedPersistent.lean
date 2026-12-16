import MixedThreshold

/-! Simultaneous, not one-deletion-set-per-center, version. -/
namespace BlueMixed
open Finset
variable {ι α : Type*}
theorem persistent (S : Finset ι) (x a e : ι → ℝ)
    (y w : α → ι → ℝ)
    (hx : ∀ i ∈ S, |x i| ≤ a i) (he : ∀ i ∈ S, 0 ≤ e i)
    (hy : ∀ j i, i ∈ S → |y j i - x i| ≤ e i)
    (hw : ∀ j i, i ∈ S → w j i ≤ a i + e i)
    {M b t B : ℝ} (hM : ∑ i ∈ S, (a i)^2 ≤ M)
    (hb : 0 ≤ b) (ht : 0 < t) (hB : 0 ≤ B)
    (hpeak : B + S.card * b + M / t + 2 * ∑ i ∈ S, e i ≤ ∑ i ∈ S, x i) :
    ∃ D : Finset ι, D ⊆ S ∧ B^2 ≤ (D.card : ℝ) * M ∧
      ∀ j i, i ∈ D → b / 2 < y j i ∧ w j i ≤ 3 * t / 2 := by
  let T := S.filter (fun i => b < x i ∧ a i ≤ t)
  let D := T.filter (fun i => 2 * e i ≤ x i)
  have htS : T ⊆ S := filter_subset _ _
  have hdS : D ⊆ S := (filter_subset _ _).trans htS
  have hh : ∑ i ∈ T, |x i| ≤ ∑ i ∈ D, |x i| + 2 * ∑ i ∈ S, e i := by
    calc
      _ ≤ ∑ i ∈ T, ((if 2 * e i ≤ x i then |x i| else 0) + 2 * e i) := by
        apply sum_le_sum
        intro i hi
        have hp := he i (htS hi)
        have hq : b < x i := (mem_filter.mp hi).2.1
        rw [abs_of_nonneg (le_trans hb hq.le)]
        split <;> linarith
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, ← mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg htS (fun i hi _ => he i hi)) (by norm_num))
  have hsum := trim S x a hx hM hb ht
  change _ ≤ (∑ i ∈ T, |x i|) + _ + _ at hsum
  have hD : B ≤ ∑ i ∈ D, |x i| := by linarith only [hpeak, hh, hsum]
  refine ⟨D, hdS, le_trans (pow_le_pow_left₀ hB hD 2) (sparse_sq hdS hx hM), ?_⟩
  intro j i hi
  obtain ⟨hiT, hiE⟩ := mem_filter.mp hi
  obtain ⟨hiS, hxi, hai⟩ := mem_filter.mp hiT
  have h1 := (abs_le.mp (hy j i hiS)).1
  have h2 := hw j i hiS
  have h3 := (le_abs_self (x i)).trans (hx i hiS)
  constructor <;> linarith
#print axioms persistent
end BlueMixed

