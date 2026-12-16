import TriangleSelbergBridge
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def insideCorr (f : ℕ → ℝ) (M h X : ℕ) :=
  ∑ i ∈ range (M+1), if X < i ∧ X < M-i then win f M h i * win f M h (M-i) else 0

lemma edge_energy (f : ℕ → ℝ) (M h X : ℕ) :
    (∑ i ∈ range (M+1), if i ≤ X then win f M h i ^ 2 else 0) ≤ energy f X h := by
  rw [← sum_filter]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show (range (M+1)).filter (fun i => i ≤ X) ⊆ range (X+1) from
      fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨a,b⟩ := mem_filter.mp hi
  have c := mem_range.mp a
  have e : win f M h i = win f X h i := by
    unfold win
    rw [← sum_filter,← sum_filter]
    congr 1; ext; simp; omega
  rw [e]

lemma remove_edges (f : ℕ → ℝ) (M h X : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u*|corr f M h - insideCorr f M h X| ≤ energy f M h + u^2*energy f X h := by
  let w := win f M h
  let d := fun i => w i^2 + u^2*(if i ≤ X then w i^2 else 0)
  have rev : (∑ i ∈ range (M+1), d (M-i)) = ∑ i ∈ range (M+1), d i := by
    apply sum_bij (fun i _ => M-i)
    · intro i hi; simp
    · intro i hi j hj hij; simp only [mem_range] at *; omega
    · intro i hi; refine ⟨M-i,?_,?_⟩ <;> simp only [mem_range] at * <;> omega
    · intros; rfl
  have q (a b : ℝ) : u*|a*b| ≤ (u^2*a^2 + b^2)/2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (u*|a|-|b|),sq_abs a,sq_abs b,
      congrArg (fun x => u^2*x) (sq_abs a)]
  unfold corr insideCorr
  rw [← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hu).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range (M+1), (d i + d (M-i))/2 := by
      refine sum_le_sum fun i hi => ?_
      change u*|w i*w (M-i) - (if X < i ∧ X < M-i then w i*w (M-i) else 0)| ≤ _
      unfold d
      have a := q (w i) (w (M-i))
      have b := q (w (M-i)) (w i)
      rw [mul_comm (w (M-i)) (w i)] at b
      split_ifs <;> first | omega | simp only [sub_self,abs_zero,mul_zero,sub_zero]; nlinarith [sq_nonneg (w i),sq_nonneg (w (M-i)),sq_nonneg (u*w i),sq_nonneg (u*w (M-i))]
    _ = ∑ i ∈ range (M+1), d i := by rw [← sum_div,sum_add_distrib,rev]; ring
    _ ≤ _ := by
      unfold d w
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (edge_energy f M h X) (sq_nonneg _))

def insideBand (f : ℕ → ℝ) (N h X : ℕ) :=
  (insideCorr f N h X - insideCorr f (N+2*h) h X)/(4*h)

theorem whole_cost (f : ℕ → ℝ) (N T L X : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (hn : ∀ k < L, N+2*2^k ≤ T) :
    2*u*(∑ k ∈ range L, |bandsFor f N (2^k) - insideBand f N (2^k) X|) ≤
      budget T L f + u^2*budget X L f := by
  unfold budget
  rw [mul_sum,mul_sum,← sum_add_distrib,sum_range_succ]
  apply le_add_of_le_of_nonneg _ (by unfold energy; positivity)
  refine sum_le_sum fun k hk => ?_
  have ht := hn k (mem_range.mp hk)
  let h := 2^k
  have b (M : ℕ) (hm : M ≤ T) := (remove_edges f M h X u hu).trans
    (add_le_add (energy_mono f h M T hm) le_rfl)
  have a := b N (by omega)
  have c := b (N+2*h) ht
  have d := mul_le_mul_of_nonneg_left (abs_sub (corr f N h - insideCorr f N h X)
    (corr f (N+2*h) h - insideCorr f (N+2*h) h X)) hu
  rw [show corr f N h - insideCorr f N h X - (corr f (N+2*h) h - insideCorr f (N+2*h) h X) =
    corr f N h - corr f (N+2*h) h - (insideCorr f N h X - insideCorr f (N+2*h) h X) by ring] at d
  unfold bandsFor insideBand
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<4*↑(2^k:ℕ))]
  push_cast
  field_simp
  unfold h at *
  linarith
end
end TriangleSharp
#print axioms TriangleSharp.whole_cost
