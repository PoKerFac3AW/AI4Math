import TriangleHaarOffsets
open Finset
namespace TriangleSharp
noncomputable section

lemma away_cost (N X M h B : ℕ) (S : ℕ → Finset ℕ) (hh : 2*h ≤ X) (hm : M ≤ N)
    (size : ∀ m, (S m).card ≤ B) :
    |kp X M h - away X M h S| ≤ 4*(h:ℝ)^2*B*(Real.log N)^2 := by
  rw [expand_kp X M h hh,away,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ range (2*h), ∑ _e ∈ range (2*h), (B:ℝ)*(Real.log N)^2 := by
      refine sum_le_sum fun d hd => ?_
      have hd' : d < X := lt_of_lt_of_le (mem_range.mp hd) hh
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun e he => ?_
      have he' : e < X := lt_of_lt_of_le (mem_range.mp he) hh
      have sub : strip X M d e S ⊆ active X M := filter_subset _ _
      rw [← sum_sdiff sub,add_sub_cancel_left]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _i ∈ strip X M d e S, (Real.log N)^2 := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨a,b,c⟩ := mem_filter.mp (mem_filter.mp hi).1
          have r := tap_bound X h i d N b hd' (by have := mem_range.mp a; omega)
          rw [abs_mul,sq]
          exact mul_le_mul r (tap_bound X h (M-i) e N c he' (by omega))
            (abs_nonneg _) ((abs_nonneg _).trans r)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((strip_card _ _ _ _ S hd').trans (size _))) (sq_nonneg _)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

def farHB (N X h : ℕ) (S : ℕ → Finset ℕ) :=
  (11*away X N h S + 8*away X (N-h) h S + 2*away X (N-2*h) h S)/(12*h)

lemma farHB_cost (N X h B : ℕ) (S : ℕ → Finset ℕ) (hh : 2*h ≤ X) (hp : 0 < h)
    (size : ∀ m, (S m).card ≤ B) :
    |primeHBand N X h - farHB N X h S| ≤ 7*h*B*(Real.log N)^2 := by
  have a := abs_le.mp (away_cost N X N h B S hh le_rfl size)
  have b := abs_le.mp (away_cost N X (N-h) h B S hh (by omega) size)
  have c := abs_le.mp (away_cost N X (N-2*h) h B S hh (by omega) size)
  unfold primeHBand farHB
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<12*h),div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith

def farSum (N L : ℕ) (S : ℕ → Finset ℕ) :=
  ∑ k ∈ range L, farHB N (cutoffH L) (2^k) S

theorem sparse_cost (N L B : ℕ) (S : ℕ → Finset ℕ) (a : admissible N L)
    (size : ∀ m, (S m).card ≤ B) (hb : (B:ℝ) ≤ 2*(1+Real.log N)^2) :
    |remainderH N L - farSum N L S| ≤ 7*N*(Real.log N)^2 := by
  by_cases hl : L = 0
  · simp only [hl,remainderH,farSum,range_zero,sum_empty,sub_zero,abs_zero]; positivity
  have sc := a.1
  rw [cutoffH,ite_eq_right hl] at sc
  push_cast at sc
  have d : (2:ℝ)^L * B ≤ N := by
    linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ (2:ℝ)^L by positivity)]
  unfold remainderH farSum
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ range L, 7*(2:ℝ)^k*B*(Real.log N)^2 := by
      refine sum_le_sum fun k hk => ?_
      have e : 2*2^k ≤ cutoffH L := by
        rw [cutoffH,ite_eq_right hl]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (mem_range.mp hk).le)
      simpa using farHB_cost N _ _ B S e (by positivity) size
    _ ≤ _ := by
      rw [← sum_mul,← sum_mul,← mul_sum,geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
      norm_num
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith [Nat.cast_nonneg (α:=ℝ) B]
end
end TriangleSharp
#print axioms TriangleSharp.sparse_cost
