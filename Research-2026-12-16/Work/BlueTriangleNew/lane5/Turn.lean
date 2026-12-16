import RHFar
open Finset BlueCenteredPhysical
namespace TriangleSharp.BlueTurn
noncomputable section
set_option maxHeartbeats 600000

def left (h i : ℕ) : ℝ := boxW raw h (i-h)
def right (h i : ℕ) : ℝ := boxW raw h i
def det (M h i : ℕ) : ℝ :=
  left h i * left h (M-i) - right h i * right h (M-i)
def size (M h i : ℕ) : ℝ :=
  (left h i)^2 + (right h i)^2 + ((right h (M-i))^2 + (left h (M-i))^2)
def keep (N h i : ℕ) : ℝ :=
  if Real.log N * |det (N+2*h) h i| ≤ size (N+2*h) h i then 0 else det (N+2*h) h i
def turn (N h : ℕ) : ℝ :=
  (∑ i ∈ range (N+2*h+1), keep N h i) / (4*h)
def signed (N : ℕ) : ℝ :=
  ∑ k ∈ range (Nat.clog 2 N), turn N (2^k)

lemma full_det (N h : ℕ) :
    (∑ i ∈ range (N+2*h+1), det (N+2*h) h i) = corr raw N h - corr raw (N+2*h) h := by
  have z : boxW raw h 0 = 0 := by simp [boxW,win]
  unfold det
  rw [sum_sub_distrib]
  change cv (left h) (left h) (N+2*h) - cv (boxW raw h) (boxW raw h) (N+2*h) = _
  unfold left
  rw [cv_shift _ _ _ _ z,cv_swap,cv_shift _ _ _ _ z,show N+2*h-h-h=N by omega,cv_box,cv_box]

lemma size_total (M h : ℕ) :
    (∑ i ∈ range (M+1), size M h i) ≤ 4*energy raw M h := by
  have e : power2 (right h) M = energy raw M h := by
    unfold power2 energy right
    refine sum_congr rfl fun i hi => ?_
    rw [box_eq raw M h i (Nat.le_of_lt_succ (mem_range.mp hi))]
  have l : power2 (left h) M ≤ energy raw M h := by
    rw [←e]
    let a := right h
    have z : a 0 = 0 := by simp [a,right,boxW,win]
    change (∑ i ∈ range (M+1), a (i-h)^2) ≤ power2 a M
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
  have rev (f : ℕ → ℝ) : (∑ i ∈ range (M+1), (f (M-i))^2) = power2 f M := by
    refine sum_bij (fun i _ => M-i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; simp
    · intro i hi j hj eq; simp only [mem_range] at *; omega
    · intro i hi; exact ⟨M-i, by simp, by have := mem_range.mp hi; omega⟩
  unfold size
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,rev,rev]
  unfold power2 at *
  linarith

lemma turn_cost (N h : ℕ) (hn : 2 ≤ N) (hh : 0 < h) :
    Real.log N * |band N h - turn N h| ≤ energy raw (N+2*h) h / h := by
  have p := log_lower N hn
  have z : 0 ≤ Real.log N := by linarith
  have a : Real.log N * |∑ i ∈ range (N+2*h+1), (det (N+2*h) h i - keep N h i)| ≤
      4*energy raw (N+2*h) h := by
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) z).trans
    rw [mul_sum]
    apply le_trans _ (size_total _ _)
    refine sum_le_sum fun i _ => ?_
    unfold keep
    split
    · simpa using ‹Real.log N * |det (N+2*h) h i| ≤ size (N+2*h) h i›
    · simp only [sub_self,abs_zero,mul_zero]
      unfold size; positivity
  rw [sum_sub_distrib,full_det] at a
  unfold band turn
  rw [←sub_div,abs_div,abs_of_pos (by positivity : 0 < (4:ℝ)*h),←mul_div_assoc]
  field_simp
  linarith
end
end TriangleSharp.BlueTurn
#print axioms TriangleSharp.BlueTurn.turn_cost
