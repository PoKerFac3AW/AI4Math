import BlueUniformShort
open Finset BlueExplicitMatrix BlueDyadicCubic BlueMaximalBridge
namespace BlueLayerCut
noncomputable section
set_option maxHeartbeats 1200000

def low (j : ℕ) := (range (j+1)).filter fun t : ℕ => ((t:ℝ)+1)^3 ≤ ((j:ℝ)+1)^2
def remaining (j : ℕ) := (range (j+1)).filter fun t : ℕ => ¬ ((t:ℝ)+1)^3 ≤ ((j:ℝ)+1)^2
def top (j : ℕ) := (remaining j).filter fun t : ℕ => (2:ℝ)^(j-t) ≤ (Real.log 2 * ((j:ℝ)+1))^2
def middle (j : ℕ) := (remaining j).filter fun t : ℕ => ¬ (2:ℝ)^(j-t) ≤ (Real.log 2 * ((j:ℝ)+1))^2

theorem low_bound (j : ℕ) :
    (∑ t ∈ low j, ((t:ℝ)+1)^2) ≤ ((j:ℝ)+1)^2 := by
  by_cases h : (low j).Nonempty
  · let m := (low j).max' h
    have hm : m ∈ low j := max'_mem _ _
    have hs : low j ⊆ range (m+1) :=
      fun t ht => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ t ht))
    calc
      _ ≤ ∑ _t ∈ low j, ((m:ℝ)+1)^2 := by
        apply sum_le_sum
        intro t ht
        have htm : (t:ℝ) ≤ m := Nat.cast_le.mpr (le_max' _ _ ht)
        gcongr
      _ ≤ ∑ _t ∈ range (m+1), ((m:ℝ)+1)^2 :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
      _ = ((m:ℝ)+1)^3 := by simp; ring
      _ ≤ _ := (mem_filter.mp hm).2
  · rw [not_nonempty_iff_eq_empty.mp h]; simp; positivity

lemma geom (m : ℕ) : (∑ n ∈ range (m+1), (2:ℝ)^n) ≤ 2*(2:ℝ)^m := by
  have h := geom_sum_mul (2:ℝ) (m+1)
  rw [pow_succ] at h
  linarith

lemma top_subset (j : ℕ) : top j ⊆ range (j+1) :=
  (filter_subset _ _).trans (filter_subset _ _)

lemma top_geom (j : ℕ) :
    (∑ t ∈ top j, (2:ℝ)^(j-t)) ≤ 2*((j:ℝ)+1)^2 := by
  let s := (top j).image (fun t => j-t)
  have hin : Set.InjOn (fun t : ℕ => j-t) (top j) := by
    intro t ht u hu he
    have a := mem_range.mp (top_subset j ht)
    have b := mem_range.mp (top_subset j hu)
    dsimp at he
    omega
  have he : (∑ t ∈ top j, (2:ℝ)^(j-t)) = ∑ n ∈ s, (2:ℝ)^n :=
    (sum_image hin).symm
  rw [he]
  by_cases h : s.Nonempty
  · let m := s.max' h
    have hm : m ∈ s := max'_mem _ _
    have hs : s ⊆ range (m+1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hn))
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ((geom m).trans ?_)
    obtain ⟨t,ht,htm⟩ := mem_image.mp hm
    rw [← htm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (mem_filter.mp ht).2.trans ?_
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by positivity)
      (by linarith [Real.log_two_lt_d9])) _
  · rw [not_nonempty_iff_eq_empty.mp h]; simp; positivity

theorem top_bound (j : ℕ) :
    (∑ t ∈ top j, ((j:ℝ)+1+(2:ℝ)^(j-t))) ≤ 3*((j:ℝ)+1)^2 := by
  have h := sum_le_sum_of_subset_of_nonneg (top_subset j)
      (f := fun _ => (j:ℝ)+1) (fun _ _ _ => by positivity)
  rw [sum_const (s := range (j+1)),card_range,nsmul_eq_mul,Nat.cast_succ] at h
  rw [sum_add_distrib]
  linarith [top_geom j]

theorem cut (j : ℕ) (d : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hl : ∀ t ∈ low j, d t ≤ C*((t:ℝ)+1)^2)
    (ht : ∀ t ∈ top j, d t ≤ C*((j:ℝ)+1+(2:ℝ)^(j-t))) :
    (∑ t ∈ range (j+1), d t) ≤ 4*C*((j:ℝ)+1)^2 + ∑ t ∈ middle j, d t := by
  have he : (∑ t ∈ range (j+1), d t) = (∑ t ∈ low j, d t) + ∑ t ∈ remaining j, d t :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have he' : (∑ t ∈ remaining j, d t) = (∑ t ∈ top j, d t) + ∑ t ∈ middle j, d t :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have a := sum_le_sum hl
  have b := sum_le_sum ht
  rw [← mul_sum] at a b
  rw [he,he']
  linarith [mul_le_mul_of_nonneg_left (low_bound j) hc, mul_le_mul_of_nonneg_left (top_bound j) hc]
end
end BlueLayerCut
#print axioms BlueLayerCut.cut
