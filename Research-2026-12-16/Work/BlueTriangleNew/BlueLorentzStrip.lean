import BlueLorentzLow
import BlueLayerCut
open MeasureTheory Real Finset BlueDyadicAverage BlueDyadicCubic BlueExplicitMatrix
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueLorentz
noncomputable section
set_option maxHeartbeats 1200000

theorem low_all (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t) :
    ∃ A : ℝ, 0 < A ∧ ∀ t j : ℕ,
      component s (fun i => (Z.zero i).im) j t ≤ A*((t:ℝ)+1)^2 := by
  obtain ⟨K,hK,hp⟩ := low_large hRH
  let B := ∑ t ∈ range 17, 4*((s t).card:ℝ)^2
  have hb : 0 ≤ B := sum_nonneg fun _ _ => by positivity
  refine ⟨K+B, by positivity, ?_⟩
  intro t j
  by_cases ht : Real.exp 8 ≤ (2:ℝ)^t
  · exact (hp Z s t j ht (hs t)).trans (mul_le_mul_of_nonneg_right
      (by linarith) (sq_nonneg _))
  have hm : t ∈ range 17 := by
    have hu := (Real.log_lt_iff_lt_exp (by positivity : 0 < (2:ℝ)^t)).2 (not_le.mp ht)
    rw [Real.log_pow] at hu
    have hr : (t:ℝ) < 17 := by nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α := ℝ) t]
    exact mem_range.mpr (by exact_mod_cast hr)
  have hsmall : 4*((s t).card:ℝ)^2 ≤ B :=
    single_le_sum (f := fun u => 4*((s u).card:ℝ)^2) (fun _ _ => by positivity) hm
  have hu : 1 ≤ ((t:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hv : 1 ≤ (2:ℝ)^t := one_le_pow₀ (by norm_num)
  unfold component
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^t)]
  exact (crude _ _ _).trans (hsmall.trans ((show B ≤ K+B by linarith).trans
    ((le_mul_of_one_le_right (by positivity) hu).trans (le_mul_of_one_le_right (by positivity) hv))))

def Prefix (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ j : ℕ, ∀ t ∈ BlueLayerCut.top j, ∃ b : Finset ℕ, Disjoint b (s t) ∧
    F b x ((j:ℝ)*Real.log 2) ≤ K*((2:ℝ)^t*((j:ℝ)+1)+(2:ℝ)^j) ∧
    F (b ∪ s t) x ((j:ℝ)*Real.log 2) ≤ K*(2*(2:ℝ)^t*((j:ℝ)+1)+(2:ℝ)^j)

theorem strip (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t)
    (K : ℝ) (hk : 0 ≤ K) (hp : Prefix s (fun i => (Z.zero i).im) K) :
    ∃ A : ℝ, 0 < A ∧ ∀ j : ℕ,
      E s (fun i => (Z.zero i).im) j ≤ A*((j:ℝ)+1)^2 +
        ∑ t ∈ BlueLayerCut.middle j, component s (fun i => (Z.zero i).im) j t := by
  obtain ⟨B,hB,hb⟩ := low_all hRH Z s hs
  let A := B+6*Real.exp 4*K
  refine ⟨4*A, by unfold A; positivity, ?_⟩
  intro j
  apply BlueLayerCut.cut j (component s (fun i => (Z.zero i).im) j) A (by unfold A; positivity)
  · intro t ht
    exact (hb t j).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  intro t ht
  obtain ⟨b,hb',hl,hr⟩ := hp j t ht
  have ht' := Nat.le_of_lt_succ (mem_range.mp (BlueLayerCut.top_subset j ht))
  exact (component_of_prefix s _ j t ht' b hb' K hk hl hr).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (by positivity))

#print axioms low_all
#print axioms strip
end
end BlueLorentz

