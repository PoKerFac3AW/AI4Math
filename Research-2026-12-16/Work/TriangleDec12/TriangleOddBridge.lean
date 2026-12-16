import TriangleOddScale
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

lemma mean_sum (N H : ℕ) (hn : H ≤ N) :
    accum (N+H)-accum (N-H) =
      (∑ i ∈ range H, (tri (N-i) raw raw + tri (N+i) raw raw)) +
        (tri (N+H) raw raw - tri N raw raw) := by
  induction H with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,← Nat.add_assoc,accum_step]
    have e := accum_step (N-(h+1))
    rw [show N-(h+1)+1=N-h by omega] at e
    linarith [ih (by omega)]

lemma diag_line (M T : ℕ) (ht : 2 ≤ T) (hm : M ≤ T) :
    |line raw M| ≤ 10*T*Real.log T := by
  let s := Ioc 0 (M-1)
  have rev : (∑ a ∈ s, raw (M-a)^2) = ∑ a ∈ s, raw a^2 := by
    apply sum_bij (fun a _ => M-a)
    · intro a ha; simp only [s,mem_Ioc] at *; omega
    · intro a ha b hb h; simp only [s,mem_Ioc] at *; omega
    · intro a ha; refine ⟨M-a,?_,?_⟩ <;> simp only [s,mem_Ioc] at * <;> omega
    · intros; rfl
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a ∈ s, (raw a ^ 2 + raw (M-a)^2)/2 := by
      refine sum_le_sum fun a _ => abs_le.mpr ⟨?_,?_⟩
      · nlinarith [sq_nonneg (raw a + raw (M-a))]
      · nlinarith [sq_nonneg (raw a - raw (M-a))]
    _ = ∑ a ∈ s, raw a^2 := by rw [← sum_div,sum_add_distrib,rev]; ring
    _ ≤ ∑ a ∈ Icc 1 T, raw a^2 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha; simp only [s,mem_Ioc,mem_Icc] at *; omega
      · intros; positivity
    _ ≤ _ := cheb T ht

def primePart (N H R G : ℕ) (F : Finset (ℕ × ℕ)) :=
  (∑ i ∈ range H, oddPrime N i R G F)/(2*H)

lemma correction (N H T R G : ℕ) (F : Finset (ℕ × ℕ))
    (ht : 2 ≤ T) (hh : 0 < H) (hn : H ≤ N) (hu : N+H ≤ T) :
    |pairedMean N H R G F - (primePart N H R G F + mean N H)| ≤ 5*T*Real.log T := by
  have e : pairedMean N H R G F - (primePart N H R G F + mean N H) =
      -(tri (N+H) raw raw - tri N raw raw)/(2*H) := by
    unfold pairedMean primePart mean
    rw [mean_sum N H hn,sum_add_distrib,← add_div,← sub_div]
    ring
  have d := edge_eq (N+H) H (by omega)
  rw [Nat.add_sub_cancel] at d
  rw [e,abs_div,abs_neg,d,abs_of_pos (by positivity : (0:ℝ)<2*H),div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _m ∈ Ioc N (N+H), 10*T*Real.log T :=
      sum_le_sum fun m hm => diag_line m T ht ((mem_Ioc.mp hm).2.trans hu)
    _ = _ := by rw [sum_const,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul]; ring

theorem coarse (N h : ℕ) (hn : N ≤ h) :
    |mean N h| ≤ energy raw (N+h) (N+h) / (2*h) := by
  have e := tail_eq raw (le_refl (N+h))
  rw [smooth_eq,Nat.sub_self,accum_zero,sub_zero] at e
  unfold mean
  rw [Nat.sub_eq_zero_of_le hn,accum_zero,sub_zero,← e,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*h)]
  exact div_le_div_of_nonneg_right (energy_le _ _ _) (by positivity)

end
end TriangleSharp
#print axioms TriangleSharp.correction
#print axioms TriangleSharp.coarse
