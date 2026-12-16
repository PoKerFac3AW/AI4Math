import Mathlib

/-! Finite weighted consequences only. The index may label distinct copies
of the same zero. For a complex response use a = norm, x = signed Im. -/
namespace BlueMixed
open Finset
variable {ι : Type*} {S D : Finset ι} {x a : ι → ℝ} {M : ℝ}

theorem sparse_sq (hD : D ⊆ S) (hx : ∀ i ∈ S, |x i| ≤ a i)
    (hM : ∑ i ∈ S, (a i)^2 ≤ M) :
    (∑ i ∈ D, |x i|)^2 ≤ (D.card : ℝ) * M := by
  have he : ∑ i ∈ D, (x i)^2 ≤ M := by
    refine le_trans (b := ∑ i ∈ D, (a i)^2) (sum_le_sum ?_) ?_
    · intro i hi
      have h := hx i (hD hi)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x i)) h 2
    · exact le_trans (sum_le_sum_of_subset_of_nonneg hD (by intros; positivity)) hM
  have hcs := sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) (fun i => |x i|)
  simp only [one_mul, one_pow, sq_abs, sum_const, nsmul_eq_mul, mul_one] at hcs
  exact le_trans hcs (mul_le_mul_of_nonneg_left he (by positivity))

theorem sparse (hD : D ⊆ S) (hx : ∀ i ∈ S, |x i| ≤ a i)
    (hM : ∑ i ∈ S, (a i)^2 ≤ M) :
    ∑ i ∈ D, |x i| ≤ Real.sqrt ((D.card : ℝ) * M) := by
  simpa only [Real.sqrt_sq (sum_nonneg (s := D) (f := fun i => |x i|)
    (by intros; positivity))] using Real.sqrt_le_sqrt (sparse_sq hD hx hM)

theorem trim (S : Finset ι) (x a : ι → ℝ) (hx : ∀ i ∈ S, |x i| ≤ a i)
    (hM : ∑ i ∈ S, (a i)^2 ≤ M) {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) :
    ∑ i ∈ S, x i ≤
      ∑ i ∈ S.filter (fun i => b < x i ∧ a i ≤ t), |x i| +
        S.card * b + M / t := by
  rw [sum_filter]
  calc
    _ ≤ ∑ i ∈ S, ((if b < x i ∧ a i ≤ t then |x i| else 0) + b + (a i)^2 / t) := by
      apply sum_le_sum
      intro i hi
      have hn : 0 ≤ (a i)^2 / t := by positivity
      split
      · linarith [le_abs_self (x i)]
      · rename_i h
        by_cases hsmall : x i ≤ b
        · linarith
        have hbig : t < a i := lt_of_not_ge (fun ha => h ⟨lt_of_not_ge hsmall, ha⟩)
        have hp : a i ≤ (a i)^2 / t := by
          rw [le_div_iff₀ ht, sq]
          exact mul_le_mul_of_nonneg_left hbig.le (ht.trans hbig).le
        linarith [le_abs_self (x i), hx i hi]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hM ht.le)

theorem aligned (S : Finset ι) (x a : ι → ℝ) (hx : ∀ i ∈ S, |x i| ≤ a i)
    (hM : ∑ i ∈ S, (a i)^2 ≤ M) {b t B : ℝ} (hb : 0 ≤ b) (ht : 0 < t)
    (hB : 0 ≤ B) (hpeak : B + S.card * b + M / t ≤ ∑ i ∈ S, x i) :
    B^2 ≤ ((S.filter (fun i => b < x i ∧ a i ≤ t)).card : ℝ) * M := by
  have hh : B ≤ ∑ i ∈ S.filter (fun i => b < x i ∧ a i ≤ t), |x i| := by
    linarith only [trim S x a hx hM hb ht, hpeak]
  exact le_trans (pow_le_pow_left₀ hB hh 2) (sparse_sq (filter_subset _ _) hx hM)

#print axioms sparse
#print axioms trim
#print axioms aligned
end BlueMixed

