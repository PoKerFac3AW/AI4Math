import TriangleRatioFamily
open Finset ArithmeticFunction
namespace TriangleSharp
noncomputable section

def core (R a : ℕ) : ℝ := (if a.Prime ∧ R < a then vonMangoldt a else 0) - 1
def raw (a : ℕ) : ℝ := vonMangoldt a - 1
def loss (R a : ℕ) : ℝ := raw a - core R a
def line (f : ℕ → ℝ) (M : ℕ) := ∑ a ∈ Ioc 0 (M-1), f a * f (M-a)

theorem loss_pos (R a : ℕ) : 0 ≤ loss R a := by
  unfold loss raw core
  split <;> linarith [show 0 ≤ vonMangoldt a from vonMangoldt_nonneg]

theorem loss_mass : ∃ C : ℝ, 0 ≤ C ∧ ∀ N R : ℕ,
    (∑ a ∈ Ioc 0 N, loss R a) ≤ C * Real.sqrt N + 7*R := by
  obtain ⟨C,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC : 0 ≤ C := by simpa using (sub_nonneg.mpr (Chebyshev.theta_le_psi 1)).trans (hc 1)
  refine ⟨C,hC,?_⟩
  intro N R
  have hr := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg R)
  rw [Chebyshev.psi,Nat.floor_natCast] at hr
  have h7 : ∑ a ∈ Ioc 0 R, vonMangoldt a ≤ 7*(R:ℝ) :=
    hr.trans (mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]) (Nat.cast_nonneg _))
  apply le_trans _ (add_le_add (TrianglePrimitive.pp_mass C hc N) h7)
  have sub : (Ioc 0 N).filter (· ≤ R) ⊆ Ioc 0 R := fun a h =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  apply le_trans _ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)))
  rw [TrianglePrimitive.ppSet,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  unfold loss raw core
  have := (show 0 ≤ vonMangoldt a from vonMangoldt_nonneg)
  split_ifs <;> first | linarith | omega | grind

theorem line_error (M N R : ℕ) (hm : M ≤ N) (hn : 1 ≤ N) :
    |line raw M - line (core R) M| ≤ 2 * (1+Real.log N) * ∑ a ∈ Ioc 0 N, loss R a := by
  have l := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  have bound (a : ℕ) (ha : 0 < a) (hb : a ≤ N) : |raw a| ≤ 1+Real.log N ∧ |core R a| ≤ 1+Real.log N := by
    have v : vonMangoldt a ≤ Real.log N := vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hb))
    have u : 0 ≤ vonMangoldt a := vonMangoldt_nonneg
    unfold raw core
    split <;> constructor <;> rw [abs_le] <;> constructor <;> linarith
  have reflectLoss : ∑ a ∈ Ioc 0 (M-1), loss R (M-a) = ∑ a ∈ Ioc 0 (M-1), loss R a := by
    apply sum_bij (fun a _ => M-a)
    · intro a ha; simp only [mem_Ioc] at *; omega
    · intro a ha b hb h; simp only [mem_Ioc] at *; omega
    · intro a ha; refine ⟨M-a,?_,?_⟩ <;> simp only [mem_Ioc] at * <;> omega
    · intros; rfl
  unfold line
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a ∈ Ioc 0 (M-1), (1+Real.log N)*(loss R a + loss R (M-a)) := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨h1,h2⟩ := mem_Ioc.mp ha
      rw [show raw a*raw (M-a)-core R a*core R (M-a) = raw (M-a)*loss R a + core R a*loss R (M-a) by unfold loss; ring,mul_add]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (loss_pos R a),abs_of_nonneg (loss_pos R (M-a))]
      exact add_le_add (mul_le_mul_of_nonneg_right (bound (M-a) (by omega) (by omega)).1 (loss_pos _ _))
        (mul_le_mul_of_nonneg_right (bound a h1 (by omega)).2 (loss_pos _ _))
    _ = 2*(1+Real.log N)*∑ a ∈ Ioc 0 (M-1), loss R a := by rw [← mul_sum,sum_add_distrib,reflectLoss]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl (by omega)) (fun _ _ _ => loss_pos _ _)) (by positivity)
end
end TriangleSharp
#print axioms TriangleSharp.loss_mass
#print axioms TriangleSharp.line_error

