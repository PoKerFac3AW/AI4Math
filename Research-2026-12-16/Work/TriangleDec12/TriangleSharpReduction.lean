import TriangleSharpZone
open Finset ArithmeticFunction
namespace TriangleSharp
noncomputable section

theorem step (n : ℕ) : tri (n+1) raw raw = tri n raw raw + line raw (n+1) := by
  unfold tri line
  rw [Nat.add_sub_cancel, show Ioc 0 n = Icc 1 n by ext; simp; omega, sum_Icc_succ_top (show 1 ≤ n+1 by omega)]
  simp only [Nat.sub_self,Icc_eq_empty_of_lt (show 0 < (1:ℕ) by decide),sum_empty,add_zero]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have := mem_Icc.mp ha
  rw [show n+1-a=n-a+1 by omega,sum_Icc_succ_top (show 1 ≤ n-a+1 by omega)]

theorem edge_eq (N i : ℕ) (hi : i ≤ N) :
    tri N raw raw - tri (N-i) raw raw = ∑ m ∈ Ioc (N-i) N, line raw m := by
  have h : ∀ n, tri n raw raw = ∑ m ∈ Ioc 0 n, line raw m := by
    intro n
    induction n with
    | zero => simp [tri]
    | succ n ih => rw [step,ih,sum_Ioc_succ_top (Nat.zero_le n)]
  rw [h,h,sub_eq_iff_eq_add',sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.sub_le N i)]

def base (N H : ℕ) := (∑ i ∈ range H, tri (N-i) raw raw)/(H:ℝ)
def rest (N H R G : ℕ) (F : Finset (ℕ × ℕ)) :=
  (∑ i ∈ range H, ∑ m ∈ Ioc (N-i) N, farLine R m G F)/(H:ℝ)

theorem sharp_reduction : ∃ K : ℝ, 0 ≤ K ∧ ∀ (N H R G : ℕ) (F : Finset (ℕ × ℕ)),
    1 ≤ N → 0 < H → H ≤ N → (R:ℝ) ≤ Real.sqrt N → (H:ℝ) ≤ Real.sqrt N*(1+Real.log N) →
    (∀ s ∈ F, 0 < s.1+s.2) → H*(F.card*(2*G+1)) ≤ N →
    |tri N raw raw - base N H - rest N H R G F| ≤ K*N*(1+Real.log N)^2 := by
  obtain ⟨C,hc,hedge⟩ := edge_transfer
  refine ⟨C+1,by positivity,?_⟩
  intro N H R G F hn hh hN hr hw hf size
  let L := (1+Real.log N)^2
  have hL : 0 ≤ L := sq_nonneg _
  have hp : (0:ℝ) < H := by exact_mod_cast hh
  have per (i : ℕ) (hi : i ∈ range H) :
      |tri N raw raw - tri (N-i) raw raw - ∑ m ∈ Ioc (N-i) N, farLine R m G F| ≤ (C+1)*N*L := by
    have hi' := mem_range.mp hi
    have hcard : (Ioc (N-i) N).card ≤ H := by rw [Nat.card_Ioc]; omega
    have h1 := hedge N R (Ioc (N-i) N) (fun _ => 1) hn hr
      ((Nat.cast_le.mpr hcard).trans hw) (fun m h => ⟨(mem_Ioc.mp h).2,by simp⟩)
    simp only [one_mul,sum_sub_distrib] at h1
    rw [edge_eq N i (by omega),add_mul,one_mul,add_mul]
    apply (abs_sub_le _ (∑ m ∈ Ioc (N-i) N, line (core R) m) _).trans
    apply add_le_add h1
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _m ∈ Ioc (N-i) N, ((F.card*(2*G+1):ℕ):ℝ)*L :=
        sum_le_sum fun m hm => near_loss N R m G F hf hn (mem_Ioc.mp hm).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mul_le_mul_right _ hcard).trans size) hL
  have e : tri N raw raw - base N H - rest N H R G F =
      (∑ i ∈ range H, (tri N raw raw - tri (N-i) raw raw - ∑ m ∈ Ioc (N-i) N, farLine R m G F))/(H:ℝ) := by
    unfold base rest
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
  rw [e,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum per).trans
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm (H:ℝ)]
end
end TriangleSharp
#print axioms TriangleSharp.sharp_reduction
