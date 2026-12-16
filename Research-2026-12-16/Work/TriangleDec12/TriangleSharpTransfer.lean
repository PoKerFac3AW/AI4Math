import TriangleSharpCore
open Finset ArithmeticFunction
namespace TriangleSharp
noncomputable section

def tri (N : ℕ) (f g : ℕ → ℝ) := ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), f a * g b

theorem tri_comm (N : ℕ) (f g : ℕ → ℝ) : tri N f g = tri N g f := by
  have e (a : ℕ) : Icc 1 (N-a) = (Icc 1 N).filter (fun b => a+b ≤ N) := by
    ext b; simp only [mem_Icc,mem_filter]; omega
  unfold tri
  simp_rw [e,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [add_comm a b,mul_comm]

theorem tri_loss (N R : ℕ) :
    tri N raw raw - tri N (core R) (core R) = 2 * tri N (loss R) raw - tri N (loss R) (loss R) := by
  have sub (f : ℕ → ℝ) : tri N (loss R) f = tri N raw f - tri N (core R) f := by
    simp only [tri, loss, sub_mul,sum_sub_distrib]
  rw [sub,sub,tri_comm N raw (loss R),tri_comm N (core R) (loss R),sub,sub,tri_comm N raw (core R)]
  ring

theorem full_transfer : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N R : ℕ) (L : ℝ),
    (R:ℝ) ≤ Real.sqrt N → 0 ≤ L →
    (∀ m ≤ N, |Chebyshev.psi m - (m:ℝ)| ≤ Real.sqrt N * L) →
    |tri N raw raw - tri N (core R) (core R)| ≤ (2*C*L+C^2)*N := by
  obtain ⟨C,hC,h⟩ := loss_mass
  refine ⟨C+7,by positivity,?_⟩
  intro N R L hr hl hp
  have eq (m : ℕ) : Icc 1 m = Ioc 0 m := by ext; simp; omega
  have hloss (m : ℕ) (hm : m ≤ N) : ∑ a ∈ Icc 1 m, loss R a ≤ (C+7)*Real.sqrt N := by
    rw [eq]
    apply (h m R).trans
    rw [add_mul]
    gcongr
  have mixed (f : ℕ → ℝ) (D : ℝ) (hd : 0 ≤ D)
      (hf : ∀ m ≤ N, |∑ b ∈ Icc 1 m, f b| ≤ Real.sqrt N * D) :
      |tri N (loss R) f| ≤ (C+7)*D*N := by
    unfold tri
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ a ∈ Icc 1 N, loss R a * (Real.sqrt N*D) := by
        refine sum_le_sum fun a _ => ?_
        rw [← mul_sum,abs_mul,abs_of_nonneg (loss_pos R a)]
        exact mul_le_mul_of_nonneg_left (hf _ (Nat.sub_le _ _)) (loss_pos _ _)
      _ ≤ (C+7)*Real.sqrt N * (Real.sqrt N*D) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hloss N le_rfl) (by positivity)
      _ = _ := by rw [← mul_assoc,mul_assoc (C+7),Real.mul_self_sqrt (by positivity)]; ring
  have rawB := mixed raw L hl (by
    intro m hm
    rw [eq]
    simpa [raw,sum_sub_distrib,Chebyshev.psi,Nat.card_Ioc] using hp m hm)
  have lossB := mixed (loss R) (C+7) (by positivity) (by
    intro m hm
    rw [abs_of_nonneg (sum_nonneg fun _ _ => loss_pos _ _),mul_comm]; exact hloss m hm)
  rw [tri_loss]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith

theorem edge_transfer : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N R : ℕ) (S : Finset ℕ) (w : ℕ → ℝ),
    1 ≤ N → (R:ℝ) ≤ Real.sqrt N → (S.card:ℝ) ≤ Real.sqrt N*(1+Real.log N) →
    (∀ m ∈ S, m ≤ N ∧ |w m| ≤ 1) →
    |∑ m ∈ S, w m * (line raw m - line (core R) m)| ≤ C*N*(1+Real.log N)^2 := by
  obtain ⟨C,hC,h⟩ := loss_mass
  refine ⟨2*(C+7),by positivity,?_⟩
  intro N R S w hn hr hs hw
  have ln := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  have hL : ∑ a ∈ Ioc 0 N, loss R a ≤ (C+7)*Real.sqrt N := by
    apply (h N R).trans; rw [add_mul]; gcongr
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _m ∈ S, 2*(1+Real.log N)*((C+7)*Real.sqrt N) := by
      refine sum_le_sum fun m hm => ?_
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_right (hw m hm).2 (abs_nonneg _)).trans
      rw [one_mul]
      exact (line_error m N R (hw m hm).1 hn).trans (mul_le_mul_of_nonneg_left hL (by positivity))
    _ ≤ Real.sqrt N*(1+Real.log N)*(2*(1+Real.log N)*((C+7)*Real.sqrt N)) := by
      rw [sum_const,nsmul_eq_mul]; gcongr
    _ = _ := by
      have e := Real.sq_sqrt (Nat.cast_nonneg N)
      linear_combination 2*(C+7)*(1+Real.log N)^2*e
end
end TriangleSharp
#print axioms TriangleSharp.full_transfer
#print axioms TriangleSharp.edge_transfer
