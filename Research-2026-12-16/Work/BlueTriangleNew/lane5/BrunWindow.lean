import TurnCost
import BlueBrun
open Finset ArithmeticFunction BlueCenteredPhysical
namespace TriangleSharp.BlueTurn
noncomputable section
set_option maxHeartbeats 850000

lemma pp_cost (M h : ℕ) :
    (∑ i ∈ range (M+1), boxW (loss 0) h i) ≤ (h:ℝ) * ∑ a ∈ Ioc 0 M, loss 0 a := by
  have e : Ioc 0 M = Icc 1 M := by ext; simp;omega
  rw [e]
  calc
    _ = ∑ i ∈ range (M+1), win (loss 0) M h i :=
      sum_congr rfl fun i hi => (box_eq _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))).symm
    _ ≤ _ := by
      unfold win
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (loss_pos _ _)
      have sub : (range (M+1)).filter (fun i => a ≤ i ∧ i < a+h) ⊆ Ico a (a+h) := by
        intro i hi; exact mem_Ico.mpr (mem_filter.mp hi).2
      exact_mod_cast (card_le_card sub).trans (by simp : (Ico a (a+h)).card ≤ h)

lemma local_power (N h i : ℕ) (hn : 2 ≤ N) (hh : 4 ≤ h) (hi : i ≤ 3*N)
    (hs : h ≤ N)
    (br : ∀ a : ℕ, (((Ico a (a+h)).filter Nat.Prime).card : ℝ) ≤ 100*h / Real.log h) :
    (boxW raw h i)^2 ≤ (401*h*Real.log N/Real.log h)^2 +
      10*h*Real.log N * boxW (loss 0) h i := by
  let A := (Icc 1 i).filter (fun a => a ≤ i ∧ i < a+h)
  have sub : A ⊆ Ico (i+1-h) (i+1-h+h) := by
    intro a ha; simp only [A,mem_filter,mem_Icc,mem_Ico] at *; omega
  have card : (A.card:ℝ) ≤ h := by
    exact_mod_cast (card_le_card sub).trans (by simp : (Ico (i+1-h) (i+1-h+h)).card ≤ h)
  have pcard : ((A.filter Nat.Prime).card:ℝ) ≤ 100*h / Real.log h :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (br _)
  have l := log_lower N hn
  have lp : 0 < Real.log N := by linarith
  have lh := Real.log_pos (by exact_mod_cast (show 1<h by omega) : (1:ℝ) < h)
  have cmp : Real.log h ≤ Real.log N := Real.log_le_log (by positivity) (by exact_mod_cast hs)
  have v (a : ℕ) (ha : a ∈ A) : vonMangoldt a ≤ 4*Real.log N := by
    obtain ⟨aa,bb⟩ := mem_Icc.mp (mem_filter.mp ha).1
    apply vonMangoldt_le_log.trans
    apply (Real.log_le_log (by exact_mod_cast aa : (0:ℝ)<a)
      (by exact_mod_cast (bb.trans hi) : (a:ℝ) ≤ 3*N)).trans
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤2*2),
      Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (2:ℝ)≠0),
      Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hn : (2:ℝ)≤N)]
  have s (f : ℕ → ℝ) : boxW f h i = ∑ a ∈ A, f a := by simp [boxW,win,A,sum_filter]
  have u (f : ℕ → ℝ) (g : ∀ a ∈ A, |f a| ≤ 5*Real.log N) :
      |boxW f h i| ≤ 5*h*Real.log N := by
    rw [s]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum g).trans
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right card (by positivity : (0:ℝ) ≤ 5*Real.log N)).trans (le_of_eq (by ring))
  have r := u raw (by
    intro a ha; unfold raw; rw [abs_le]; constructor <;>
      linarith [v a ha,show 0 ≤ vonMangoldt a from vonMangoldt_nonneg])
  have c := u (core 0) (by
    intro a ha; unfold core; split <;> rw [abs_le] <;> constructor <;>
      linarith [v a ha,show 0 ≤ vonMangoldt a from vonMangoldt_nonneg])
  have b : |boxW (core 0) h i| ≤ 401*h*Real.log N / Real.log h := by
    rw [s]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ a ∈ A, ((if a.Prime then 4*Real.log N else 0) + 1) := by
        refine sum_le_sum fun a ha => ?_
        unfold core; rw [abs_le]; split_ifs <;> constructor <;>
          first | linarith [v a ha,show 0 ≤ vonMangoldt a from vonMangoldt_nonneg] | grind
      _ ≤ _ := by
        rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
        apply (add_le_add (mul_le_mul_of_nonneg_right pcard (by positivity : (0:ℝ)≤4*Real.log N)) card).trans
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg (α:=ℝ) h)]
  have dif : boxW (loss 0) h i = boxW raw h i - boxW (core 0) h i := by
    simp only [s,loss,sum_sub_distrib]
  have pos : 0 ≤ boxW (loss 0) h i := by rw [s];exact sum_nonneg fun a _ => loss_pos _ _
  have z := mul_le_mul_of_nonneg_right (show boxW raw h i + boxW (core 0) h i ≤ 10*h*Real.log N by
    linarith [(abs_le.mp r).2,(abs_le.mp c).2]) pos
  have j := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at j
  rw [dif] at z ⊢
  nlinarith
end
end TriangleSharp.BlueTurn

