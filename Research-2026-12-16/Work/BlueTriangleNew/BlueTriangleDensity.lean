import BlueTriangleAssembly
open Finset Filter
open scoped Topology
namespace BlueTriangleAssembly
noncomputable section
set_option maxHeartbeats 1100000

def exceptions (u : ℕ → ℝ) (J : ℕ) := (range J).filter fun k => u k ≤ peak k

lemma thin (C : ℝ) (hc : 0 < C) (h : ∀ J : ℕ, ∑ k ∈ range J, peak k ≤ C*J)
    (u : ℕ → ℝ) (hu : Tendsto u atTop atTop) :
    Tendsto (fun J => ((exceptions u J).card:ℝ)/J) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let A := 4*C/ε
  have hA : 0 < A := by unfold A;positivity
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hu.eventually (eventually_ge_atTop A))
  have hJ : Tendsto (fun J : ℕ => (J:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hJ.eventually (eventually_gt_atTop (2*(K:ℝ)/ε))] with J hJ'
  have hj : 0 < (J:ℝ) := lt_of_le_of_lt (by positivity) hJ'
  have hsub : exceptions u J ⊆ range K ∪ bad J A := by
    intro k hk
    obtain ⟨hk',he⟩ := mem_filter.mp hk
    rw [mem_union,mem_range]
    exact (lt_or_ge k K).imp_right fun hh => mem_filter.mpr ⟨hk',(hK k hh).trans he⟩
  have hnum : ((exceptions u J).card:ℝ) ≤ K+((bad J A).card:ℝ) := by
    have hx := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at hx
    exact_mod_cast hx
  have hb := (count J A).trans (h J)
  unfold A at hb
  rw [← mul_div_assoc,div_le_iff₀ hε] at hb
  replace hb : ((bad J A).card:ℝ)*4 ≤ (J:ℝ)*ε := by
    apply le_of_mul_le_mul_left _ hc
    linarith
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ((exceptions u J).card:ℝ)/J),
    div_lt_iff₀ hj]
  linarith [(div_lt_iff₀ hε).mp hJ',mul_pos hj hε]

#print axioms thin
end
end BlueTriangleAssembly
