import BlueRHMicro
open MeasureTheory MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueRHMicro
noncomputable section
set_option maxHeartbeats 800000

theorem pairs (hRH : RHyp) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, Real.exp 8 ≤ T →
      ∀ (Z : ZetaZeroEnumeration) (s : Finset ℕ),
        (∀ i ∈ s, T ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*T) →
        (∑ i ∈ s, ((s.filter (fun k => |(Z.zero i).im - (Z.zero k).im| ≤ 2/Real.log T)).card : ℝ))
          ≤ K*T*Real.log T := by
  classical
  obtain ⟨K, hK, hen⟩ := envelope hRH
  refine ⟨K/2, by positivity, ?_⟩
  intro T hT Z s hs
  obtain ⟨F,hF,hI,hb⟩ := hen T hT
  have hT0 := lt_of_lt_of_le (Real.exp_pos _) hT
  have hTT : T ≤ 2*T := by linarith
  have hL := (Real.le_log_iff_exp_le hT0).2 hT
  have hL0 : 0 < Real.log T := by linarith
  let r := 2 / Real.log T
  have hr : 0 < r := by unfold r; positivity
  have hrT : r ≤ T := by
    have h1 : r ≤ 1 := by unfold r; rw [div_le_iff₀ hL0]; linarith
    linarith [Real.add_one_le_exp 8]
  let x := fun i => (Z.zero i).im
  let a := fun i => max T (x i - r)
  let J := fun i => Set.Ioc (a i) (a i+r)
  let P := fun i => s.filter fun k => |x i - x k| ≤ r
  let g := fun i => (J i).indicator (fun _ => ((P i).card : ℝ))
  have hj (i : ℕ) (hi : i ∈ s) : J i ⊆ Set.Ioc T (2*T) := by
    apply Set.Ioc_subset_Ioc (le_max_left _ _)
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (by have : x i ≤ 2*T := (hs i hi).2; linarith)
  have hg (i : ℕ) (_ : i ∈ s) : IntervalIntegrable (g i) volume T (2*T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hTT).mpr
      ((integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Ioc)
  have hgi (i : ℕ) (hi : i ∈ s) :
      (∫ t in T..2*T, g i t) = r*((P i).card:ℝ) := by
    unfold g
    rw [intervalIntegral.integral_of_le hTT, setIntegral_indicator (show MeasurableSet (J i) from measurableSet_Ioc),
      Set.inter_eq_self_of_subset_right (hj i hi), setIntegral_const]
    unfold J
    rw [Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left hr.le, smul_eq_mul]
  have hle : (∫ t in T..2*T, ∑ i ∈ s, g i t) ≤ K*T := by
    refine le_trans (intervalIntegral.integral_mono_on hTT
      (by simpa only [← Finset.sum_apply] using (IntervalIntegrable.sum s hg)) (hF.intervalIntegrable _ _) ?_) hI
    intro t ht
    let W := Z.ordinateWindow t (8/Real.log T)
    have dist (i : ℕ) (hi : i ∈ s) (hit : t ∈ J i) : |x i - t| ≤ r := by
      have h1 := (hs i hi).1
      have h2 : a i ≤ x i := max_le h1 (by linarith)
      have h3 : x i - r ≤ a i := le_max_right _ _
      obtain ⟨hu,hv⟩ := hit
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h4 : 8 / Real.log T = 4*r := by unfold r; ring
    let U := s.filter (fun i => t ∈ J i)
    have hsub : U ⊆ W := by
      intro i hi
      obtain ⟨hi',ht'⟩ := Finset.mem_filter.mp hi
      apply Z.mem_ordinateWindow.mpr
      change |x i - t| < _
      linarith [dist i hi' ht']
    have hsub' (i : ℕ) (hi : i ∈ U) : P i ⊆ W := by
      obtain ⟨hi',ht'⟩ := Finset.mem_filter.mp hi
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      apply Z.mem_ordinateWindow.mpr
      change |x k - t| < _
      have hki := abs_sub_le (x k) (x i) t
      rw [abs_sub_comm (x k) (x i)] at hki
      linarith [dist i hi' ht']
    calc (∑ i ∈ s, g i t) = ∑ i ∈ U, ((P i).card : ℝ) := by
            unfold U g
            rw [Finset.sum_filter]
            simp [Set.indicator]
      _ ≤ ∑ _i ∈ U, (W.card : ℝ) := Finset.sum_le_sum fun i hi => by
            exact_mod_cast Finset.card_le_card (hsub' i hi)
      _ ≤ (W.card : ℝ)^2 := by
            rw [Finset.sum_const, nsmul_eq_mul, sq]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
      _ ≤ F t := hb Z t ht.1 ht.2
  rw [intervalIntegral.integral_finsetSum hg, Finset.sum_congr rfl hgi, ← Finset.mul_sum] at hle
  apply (mul_le_mul_iff_right₀ hr).mp
  refine hle.trans (le_of_eq ?_)
  unfold r
  field_simp

#print axioms pairs
end
end BlueRHMicro

