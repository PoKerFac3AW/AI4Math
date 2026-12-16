import TriangleHaar
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def power2 (f : ℕ → ℝ) (M : ℕ) := ∑ i ∈ range (M+1), f i ^ 2

lemma power_mono (f : ℕ → ℝ) {M T : ℕ} (hm : M ≤ T) : power2 f M ≤ power2 f T :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => sq_nonneg _)

lemma power_haar (f : ℕ → ℝ) (M h : ℕ) :
    power2 (haar f h) M ≤ 4*energy f M h := by
  let a := boxW f h
  have z : a 0 = 0 := by simp [a,boxW,win]
  have e : power2 a M = energy f M h := by
    unfold power2 energy
    refine sum_congr rfl fun i hi => ?_
    rw [box_eq f M h i (Nat.le_of_lt_succ (mem_range.mp hi))]
  have b : (∑ i ∈ range (M+1), a (i-h)^2) ≤ power2 a M := by
    rw [← sum_range_add_sum_Ico _ (show min h (M+1) ≤ M+1 from min_le_right _ _)]
    rw [sum_eq_zero (s:=range (min h (M+1))) (by
      intro i hi
      have := mem_range.mp hi
      simp [show i-h=0 by omega,z]),zero_add]
    apply le_trans _ (power_mono a (Nat.sub_le M h))
    rw [← sum_image (f:=fun i : ℕ => a i ^ 2) (g:=fun i : ℕ => i-h) (by
      intro i hi j hj eq
      simp only [mem_coe,mem_Ico] at hi hj
      change i-h=j-h at eq
      omega)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have := mem_Ico.mp hj
      rw [mem_range]; omega
    · intros; positivity
  calc
    _ ≤ ∑ i ∈ range (M+1), (2*a i^2 + 2*a (i-h)^2) := by
      refine sum_le_sum fun i hi => ?_
      change (a i - a (i-h))^2 ≤ _
      nlinarith [sq_nonneg (a i + a (i-h))]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      unfold power2 at b e
      linarith

def keepH (X h i : ℕ) := if X < i then haar (core 0) h i else 0
def lostH (X h i : ℕ) := haar raw h i - keepH X h i

lemma lost_power (M X h : ℕ) :
    power2 (lostH X h) M ≤ 4*energy raw X h + 4*energy (tailLoss 0) M h := by
  have a (i : ℕ) : haar raw h i - haar (core 0) h i = haar (tailLoss 0) h i := by
    rw [core_eq]
    simp only [haar,boxW,mix_win]; ring
  apply le_trans _ (add_le_add (power_haar raw X h) (power_haar (tailLoss 0) M h))
  calc
    _ ≤ ∑ i ∈ range (M+1), ((if i ≤ X then haar raw h i ^ 2 else 0) + haar (tailLoss 0) h i ^ 2) := by
      refine sum_le_sum fun i hi => ?_
      unfold lostH keepH
      by_cases e : X < i
      · rw [ite_eq_left e,ite_eq_right (not_le.mpr e),zero_add,a]
      · rw [ite_eq_right e,ite_eq_left (le_of_not_gt e),sub_zero]
        exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter]
      apply add_le_add _ le_rfl
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)) (fun _ _ _ => sq_nonneg _)

end
end TriangleSharp
#print axioms TriangleSharp.lost_power
