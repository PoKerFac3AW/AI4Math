import BlueExplicitMatrix
open Finset BlueMaximalBridge BlueDyadicCubic BlueExplicitMatrix
namespace BlueSeparatedRows
noncomputable section
set_option maxHeartbeats 1400000

def top (j : ℕ) := (range (j+1)).filter fun n => (2:ℝ)^n ≤ ((j:ℝ)+1)^2
def low (j : ℕ) := (range (j+1)).filter fun (t : ℕ) => ((t:ℝ)+1)^3 ≤ ((j:ℝ)+1)^2
def mid (j : ℕ) := (range (j+1)).filter fun (t : ℕ) => t ∉ low j ∧ j-t ∉ top j

lemma upper (j : ℕ) (a : ℕ → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (h : ∀ n ∈ top j, a n ≤ K*((j:ℝ)+1+(2:ℝ)^n)) :
    ∑ n ∈ top j, a n ≤ 3*K*((j:ℝ)+1)^2 := by
  have hc : ((top j).card:ℝ) ≤ (j:ℝ)+1 := by
    have h0 := card_le_card (filter_subset (fun n => (2:ℝ)^n ≤ ((j:ℝ)+1)^2) (range (j+1)))
    rw [card_range] at h0
    unfold top
    exact_mod_cast h0
  have hg : ∑ n ∈ top j, (2:ℝ)^n ≤ 2*((j:ℝ)+1)^2 := by
    by_cases he : (top j).Nonempty
    · let q := (top j).max' he
      have hq : (2:ℝ)^q ≤ ((j:ℝ)+1)^2 := (mem_filter.mp (max'_mem _ he)).2
      have hs : top j ⊆ range (q+1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hn))
      refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
      rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),pow_succ]
      norm_num
      linarith
    · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
      positivity
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hl := mul_le_mul_of_nonneg_right hc (show 0 ≤ (j:ℝ)+1 by positivity)
  convert mul_le_mul_of_nonneg_left (add_le_add hl hg) hk using 1; ring

lemma lower (j : ℕ) (a : ℕ → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (h : ∀ t ∈ low j, a t ≤ K*((t:ℝ)+1)^2) :
    ∑ t ∈ low j, a t ≤ K*((j:ℝ)+1)^2 := by
  by_cases he : (low j).Nonempty
  · let q := (low j).max' he
    have hq : ((q:ℝ)+1)^3 ≤ ((j:ℝ)+1)^2 := (mem_filter.mp (max'_mem _ he)).2
    have hs : low j ⊆ range (q+1) := fun t ht => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ ht))
    have hc : ((low j).card:ℝ) ≤ (q:ℝ)+1 := by
      have h0 := card_le_card hs
      rw [card_range] at h0
      exact_mod_cast h0
    have hm (t : ℕ) (ht : t ∈ low j) : a t ≤ K*((q:ℝ)+1)^2 := by
      refine (h t ht).trans ?_
      have htq : t ≤ q := le_max' _ _ ht
      gcongr
    refine (sum_le_sum hm).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ K*((q:ℝ)+1)^2)).trans ?_
    convert mul_le_mul_of_nonneg_left hq hk using 1 <;> ring
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    positivity

theorem stitch (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (j : ℕ)
    (hi : ∀ n ∈ top j, component s x j (j-n) ≤ K*((j:ℝ)+1+(2:ℝ)^n))
    (lo : ∀ t ∈ low j, component s x j t ≤ K*((t:ℝ)+1)^2) :
    E s x j ≤ ∑ t ∈ mid j, component s x j t + 4*K*((j:ℝ)+1)^2 := by
  let f := component s x j
  have he : E s x j ≤ (∑ t ∈ mid j, f t) + (∑ t ∈ low j, f t) + ∑ n ∈ top j, f (j-n) := by
    let g := fun n => if n ∈ top j then f (j-n) else 0
    have h1 : ∑ n ∈ top j, f (j-n) = ∑ t ∈ range (j+1), g (j-t) := by
      rw [show (∑ t ∈ range (j+1), g (j-t)) = ∑ t ∈ range (j+1), g t by simpa using sum_range_reflect g (j+1)]
      unfold g top
      rw [sum_filter]
      refine sum_congr rfl ?_
      intro i hi
      simp [mem_range.mp hi]
    rw [h1]
    unfold mid
    rw [sum_filter]
    have h2 : ∑ t ∈ low j, f t = ∑ t ∈ range (j+1), if t ∈ low j then f t else 0 := by
      rw [← sum_filter]
      congr 1
      ext t
      simp [low]
    rw [h2, ← sum_add_distrib, ← sum_add_distrib]
    change ∑ t ∈ range (j+1), f t ≤ _
    apply sum_le_sum
    intro t ht
    have hte : j-(j-t) = t := by have := mem_range.mp ht; omega
    have hnn : 0 ≤ f t := component_nn _ _ _ _
    unfold g
    rw [hte]
    split_ifs <;> simp_all only [and_self, true_and, false_and, not_true_eq_false,
      not_false_eq_true, add_zero, zero_add, le_refl, le_add_iff_nonneg_right] <;> grind
  change _ ≤ ∑ t ∈ mid j, f t + _
  linarith [upper j (fun n => f (j-n)) K hk hi, lower j f K hk lo]

#print axioms stitch
end
end BlueSeparatedRows

