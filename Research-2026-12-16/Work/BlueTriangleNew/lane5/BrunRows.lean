import BrunWindow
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
      I.card*(401*h*Real.log N/Real.log h)^2 +
      10*h*Real.log N * (h * ∑ a ∈ Ioc 0 (3*N), loss 0 a) := by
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
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left p (by positivity))

lemma sparse_det (N h : ℕ) (hn : 2 ≤ N) (hh : 4 ≤ h)
    (hs : h ≤ N)
    (br : ∀ a : ℕ, (((Ico a (a+h)).filter Nat.Prime).card : ℝ) ≤ 100*h / Real.log h)
    (I : Finset ℕ) (hi : I ⊆ range (N+2*h+1)) :
    (∑ i ∈ I, |det (N+2*h) h i|) ≤ 2*(I.card*(401*h*Real.log N/Real.log h)^2 +
      10*h*Real.log N * (h * ∑ a ∈ Ioc 0 (3*N), loss 0 a)) := by
  have e (i : ℕ) (hI : i ∈ I) := mem_range.mp (hi hI)
  have p := sparse_power N h hn hh hs br I
  have a := p (fun i => i-h) (by intros i hI; have := e i hI;omega) (by intros;dsimp at *;omega)
  have b := p (fun i => i) (by intros i hI; have := e i hI;omega) (by intros;assumption)
  have c := p (fun i => N+2*h-i) (by intros;omega) (by
    intro i hi j hj hm eq; have := e i hi;have := e j hj;dsimp at *;omega)
  have d := p (fun i => N+2*h-i-h) (by intros;omega) (by
    intro i hi j hj hm eq; have := e i hi;have := e j hj;dsimp at *;omega)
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
