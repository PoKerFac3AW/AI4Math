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

lemma pp_box (N h i : ℕ) (hi : i ≤ 3*N) :
    0 ≤ boxW (loss 0) h i ∧ boxW (loss 0) h i ≤ ∑ a ∈ Ioc 0 (3*N), loss 0 a := by
  unfold boxW win
  constructor
  · apply sum_nonneg; intro a _
    split
    · apply loss_pos
    · exact le_rfl
  rw [←sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha; obtain ⟨g,v⟩ := mem_Icc.mp (mem_filter.mp ha).1
    exact mem_Ioc.mpr ⟨g,v.trans hi⟩
  · intros; apply loss_pos

lemma local_power (N h i : ℕ) (hn : 2 ≤ N) (hh : 4 ≤ h) (hi : i ≤ 3*N)
    (hs : h ≤ N)
    (br : ∀ a : ℕ, (((Ico a (a+h)).filter Nat.Prime).card : ℝ) ≤ 100*h / Real.log h) :
    (boxW raw h i)^2 ≤ 2*(401*h*Real.log N/Real.log h)^2 +
      2*(∑ a ∈ Ioc 0 (3*N), loss 0 a) * boxW (loss 0) h i := by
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
  obtain ⟨l₁,l₂⟩ := pp_box N h i hi
  have z := mul_le_mul_of_nonneg_right l₂ l₁
  have j := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at j
  rw [dif] at z ⊢
  nlinarith [sq_nonneg (boxW raw h i - 2*boxW (core 0) h i)]
end
end TriangleSharp.BlueTurn
open Finset ArithmeticFunction BlueCenteredPhysical
namespace TriangleSharp.BlueTurn
noncomputable section
set_option maxHeartbeats 950000

lemma sparse_power (N h : ℕ) (hn : 2 ≤ N) (hh : 4 ≤ h)
    (hs : h ≤ N)
    (br : ∀ a : ℕ, (((Ico a (a+h)).filter Nat.Prime).card : ℝ) ≤ 100*h / Real.log h)
    (I : Finset ℕ) (f : ℕ → ℕ) (hi : ∀ i ∈ I, f i ≤ 3*N)
    (hf : ∀ i ∈ I, ∀ j ∈ I, 0 < f i → f i = f j → i = j) :
    (∑ i ∈ I, (boxW raw h (f i))^2) ≤
      I.card*(2*(401*h*Real.log N/Real.log h)^2) +
      2*(∑ a ∈ Ioc 0 (3*N), loss 0 a) * (h * ∑ a ∈ Ioc 0 (3*N), loss 0 a) := by
  have lp := log_lower N hn
  have ll : 0 < Real.log N := by linarith
  have z : boxW (loss 0) h 0 = 0 := by simp [boxW,win]
  have p : (∑ i ∈ I, boxW (loss 0) h (f i)) ≤ (h:ℝ) * ∑ a ∈ Ioc 0 (3*N), loss 0 a := by
    apply le_trans _ (pp_cost _ _)
    rw [←sum_filter_of_ne (p:=fun i => 0 < f i) (by
      intro i _ hne
      by_contra! g
      simp [Nat.eq_zero_of_le_zero g,z] at hne)]
    rw [←sum_image (f:=fun i => boxW (loss 0) h i) (g:=f) (by
      intro i hi j hj eq
      exact hf i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2 eq)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.lt_succ_of_le (hi j (mem_filter.mp hj).1))
    · intro i _ _
      unfold boxW win
      apply sum_nonneg
      intro a _
      split
      · apply loss_pos
      · exact le_rfl
  apply (sum_le_sum fun i hI => local_power N h (f i) hn hh (hi i hI) hs br).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left p (mul_nonneg (by norm_num) (sum_nonneg fun a _ => loss_pos _ _)))

lemma sparse_det (N h : ℕ) (hn : 2 ≤ N) (hh : 4 ≤ h)
    (hs : h ≤ N)
    (br : ∀ a : ℕ, (((Ico a (a+h)).filter Nat.Prime).card : ℝ) ≤ 100*h / Real.log h)
    (I : Finset ℕ) (hi : I ⊆ range (N+2*h+1)) :
    (∑ i ∈ I, |det (N+2*h) h i|) ≤ 2*(I.card*(2*(401*h*Real.log N/Real.log h)^2) +
      2*(∑ a ∈ Ioc 0 (3*N), loss 0 a) * (h * ∑ a ∈ Ioc 0 (3*N), loss 0 a)) := by
  have e (i : ℕ) (hI : i ∈ I) := mem_range.mp (hi hI)
  have p := sparse_power N h hn hh hs br I
  have a := p (fun i => i-h) (by intros i hI; have := e i hI;omega) (by intros;omega)
  have b := p (fun i => i) (by intros i hI; have := e i hI;omega) (by intros;assumption)
  have c := p (fun i => N+2*h-i) (by intros;omega) (by
    intro i hi j hj hm eq; have := e i hi;have := e j hj;omega)
  have d := p (fun i => N+2*h-i-h) (by intros;omega) (by
    intro i hi j hj hm eq; have := e i hi;have := e j hj;omega)
  have r : (∑ i ∈ I, 2*|det (N+2*h) h i|) ≤ ∑ i ∈ I, size (N+2*h) h i := by
    refine sum_le_sum fun i _ => ?_
    unfold det size
    generalize left h i = x
    generalize left h (N+2*h-i) = y
    generalize right h i = u
    generalize right h (N+2*h-i) = v
    rw [←abs_of_pos (by norm_num : (0:ℝ)<2), ←abs_mul,abs_le]
    constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y),sq_nonneg (u-v),sq_nonneg (u+v)]
  unfold size left right at r
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib] at r
  linarith
end
end TriangleSharp.BlueTurn
#print axioms TriangleSharp.BlueTurn.sparse_det
