import BlueExactWindow
open Finset BlueCenteredPhysical BlueExactWindow
namespace BlueCellAccounting
noncomputable section
set_option maxHeartbeats 700000

def block (j : ℕ) := Ico (2^j : ℕ) (2^(j+1))

def B (h j : ℕ) :=
  ∑ i ∈ block j, (err (i:ℝ) - err ((i-h:ℕ):ℝ))^2

lemma dyadic (k : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (k+1), ∑ i ∈ block j, f i) =
      ∑ i ∈ Ico 1 (2^(k+1)), f i := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [sum_range_succ,ih,block]
    exact sum_Ico_consecutive f (one_le_pow₀ (by decide))
      (Nat.pow_le_pow_right (by decide) (by omega))

lemma block_bound (k N h : ℕ) (hk : N ≤ 2^k) :
    energy z0 N h ≤ ∑ j ∈ range (k+1), B h j := by
  unfold energy B
  rw [dyadic]
  apply le_trans (b := ∑ i ∈ Ico 1 (N+1), (err (i:ℝ)-err ((i-h:ℕ):ℝ))^2)
  · have hd : range (N+1) = insert 0 (Ico 1 (N+1)) := by ext i; simp; omega
    rw [hd,sum_insert (by simp),window_psi N 0 h (by omega)]
    simp only [Nat.zero_sub,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add]
    apply sum_le_sum
    intro i hi
    rw [window_psi N i h (Nat.le_of_lt_succ (mem_Ico.mp hi).2)]
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro i hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have hp : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ]
    exact mem_Ico.mpr ⟨h1,by omega⟩

lemma shifted (j h : ℕ) :
    (∑ i ∈ block j, (err ((i-h:ℕ):ℝ))^2) ≤
      ∑ i ∈ range (2^(j+1)), (err (i:ℝ))^2 := by
  let s := (block j).filter (fun i => h ≤ i)
  have he : (∑ i ∈ block j, (err ((i-h:ℕ):ℝ))^2) =
      ∑ i ∈ s, (err ((i-h:ℕ):ℝ))^2 := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro i hi hn
    have hh : i ≤ h := by
      by_contra! hh
      exact hn (mem_filter.mpr ⟨hi,hh.le⟩)
    rw [Nat.sub_eq_zero_of_le hh]
    simp [err,Chebyshev.psi]
  have hin : Set.InjOn (fun i : ℕ => i-h) s := by
    intro i hi u hu heq
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hu).2
    dsimp at heq
    omega
  have hs : s.image (fun i => i-h) ⊆ range (2^(j+1)) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (mem_Ico.mp (mem_filter.mp hu).1).2)
  rw [he]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  rw [sum_image hin]

theorem block_cramer (j h : ℕ) :
    B h j ≤ 4 * ∑ i ∈ range (2^(j+1)), (err (i:ℝ))^2 := by
  have hl : (∑ i ∈ block j, (err (i:ℝ))^2) ≤ ∑ i ∈ range (2^(j+1)), (err (i:ℝ))^2 :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun _ _ _ => sq_nonneg _)
  unfold B
  refine (sum_le_sum (s := block j) (f := fun i : ℕ => (err (i:ℝ)-err ((i-h:ℕ):ℝ))^2)
    (g := fun i : ℕ => 2*(err (i:ℝ))^2 + 2*(err ((i-h:ℕ):ℝ))^2)
    (fun (i : ℕ) _ => by nlinarith [sq_nonneg (err (i:ℝ)+err ((i-h:ℕ):ℝ))])).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith [shifted j h]
end
end BlueCellAccounting
#print axioms BlueCellAccounting.block_bound
#print axioms BlueCellAccounting.block_cramer
