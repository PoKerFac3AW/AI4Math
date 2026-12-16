import TriangleOddTarget
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def clip (R a : ℕ) := if a ≤ R then raw a else 0

lemma clip_win (R N X h i : ℕ) (hr : R ≤ X) (hx : X ≤ N) :
    win (clip R) N h i = win raw X (h-(i-R)) (min i R) := by
  unfold win
  symm
  calc
    _ = ∑ a ∈ Icc 1 X, if a ≤ i ∧ i < a+h then clip R a else 0 := by
      refine sum_congr rfl fun a ha => ?_
      unfold clip
      split_ifs <;> first | rfl | omega
    _ = _ := by
      refine sum_subset (Icc_subset_Icc le_rfl hx) fun a ha hb => ?_
      simp only [mem_Icc] at ha hb
      simp [clip,show ¬ a ≤ R by omega]

lemma clip_energy (R N X h : ℕ) (hr : R ≤ X) (hx : X ≤ N) :
    energy (clip R) N h ≤ energy raw X h + ∑ t ∈ range h, win raw X (h-t) R ^ 2 := by
  unfold energy
  rw [← sum_range_add_sum_Ico _ (show R+1 ≤ N+1 by omega)]
  apply add_le_add
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (range_mono (show R+1 ≤ X+1 by omega)) (fun _ _ _ => sq_nonneg _))
    refine sum_le_sum fun i hi => ?_
    have hi' : i ≤ R := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [clip_win R N X h i hr hx,Nat.sub_eq_zero_of_le hi',Nat.sub_zero,min_eq_left hi']
  · have e : ∑ i ∈ Ico (R+1) (N+1), win (clip R) N h i ^ 2 =
        ∑ i ∈ (Ico (R+1) (N+1)).filter (fun i => i-R<h), win (clip R) N h i ^ 2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hb
      rw [mem_filter] at hb
      have u : h ≤ i-R := le_of_not_gt fun lt => hb ⟨hi,lt⟩
      rw [clip_win R N X h i hr hx,Nat.sub_eq_zero_of_le u]
      unfold win
      rw [sum_eq_zero (fun a _ => if_neg (by omega)),zero_pow (by decide : 2 ≠ 0)]
    rw [e]
    let s := (Ico (R+1) (N+1)).filter (fun i => i-R<h)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show s.image (fun i => i-R) ⊆ range h from by
        intro t ht; obtain ⟨i,hi,rfl⟩ := mem_image.mp ht; exact mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ => sq_nonneg _))
    rw [sum_image (by
      intro i hi j hj eq
      change i-R=j-R at eq
      simp only [s,mem_coe,mem_filter,mem_Ico] at hi hj
      omega)]
    refine sum_le_sum fun i hi => ?_
    have u := mem_Ico.mp (mem_filter.mp hi).1
    rw [clip_win R N X h i hr hx,min_eq_right (by omega)]

theorem average_clip (N X h : ℕ) (hx : X ≤ N) (B : ℝ) (hB : 0 ≤ B)
    (e : ∀ t ≤ h, energy raw X t ≤ B*(min t X:ℕ)) :
    (∑ R ∈ Ioc (X/2) X, energy (clip R) N h) ≤ ((Ioc (X/2) X).card + X : ℝ)*B*h := by
  apply (sum_le_sum fun R hR => clip_energy R N X h (mem_Ioc.mp hR).2 hx).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  calc
    _ ≤ ((Ioc (X/2) X).card:ℝ)*(B*h) + ∑ _t ∈ range h, B*X := by
      refine add_le_add (mul_le_mul_of_nonneg_left ((e h le_rfl).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) hB)) (by positivity)) (sum_le_sum fun t ht => ?_)
      apply le_trans _ ((e (h-t) (Nat.sub_le _ _)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _)) hB))
      exact sum_le_sum_of_subset_of_nonneg (fun R hR => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hR).2)) (fun _ _ _ => sq_nonneg _)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

end
end TriangleSharp
#print axioms TriangleSharp.average_clip
