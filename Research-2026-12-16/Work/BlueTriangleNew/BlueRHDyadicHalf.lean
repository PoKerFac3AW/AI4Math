import BlueRHHalfPeriod
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools Real Finset
namespace BlueRHMicro
noncomputable section
set_option maxHeartbeats 800000

theorem rh_half (hRH : RHyp) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, Real.exp 8 ≤ T →
      ∀ (Z : ZetaZeroEnumeration) (s : Finset ℕ),
        (∀ i ∈ s, T ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*T) →
        ∀ ω c : ℝ, Real.log T ≤ ω →
        |form s (fun i => (Z.zero i).im) (tent ω)| / T ≤
          (ω/2) * (err s (fun i => (Z.zero i).im) (π/ω) c / T + A) := by
  obtain ⟨K,hK,hp⟩ := wide_pairs hRH
  refine ⟨48*K, by positivity, ?_⟩
  intro T hT Z s hs ω c hω
  have hT0 := lt_of_lt_of_le (Real.exp_pos _) hT
  have hl := (Real.le_log_iff_exp_le hT0).2 hT
  have hl0 : 0 < Real.log T := by linarith
  have hw : 0 < ω := by linarith
  let h := π/ω
  have h0 : 0 ≤ h := by unfold h; positivity
  have h1 : h ≤ 1 := by unfold h; rw [div_le_iff₀ hw]; linarith [Real.pi_lt_four]
  have he : h*ω = π := div_mul_cancel₀ _ hw.ne'
  have hL : h * Real.log T ≤ 4 :=
    (mul_le_mul_of_nonneg_left hω h0).trans (by linarith [Real.pi_lt_four])
  let x := fun i => (Z.zero i).im
  have hN : h^2 * num s x 0 2 ≤ 48*K*T := by
    refine (mul_le_mul_of_nonneg_left (hp T hT Z s hs 0 2 (by norm_num)) (sq_nonneg h)).trans ?_
    have h2 := pow_le_pow_left₀ (mul_nonneg h0 hl0.le) hL 2
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ h*Real.log T by positivity)
    have h4 : h^2 * ((1+2*Real.log T)*Real.log T) ≤ 48 := by nlinarith
    convert mul_le_mul_of_nonneg_right h4 (show 0 ≤ K*T by positivity) using 1 <;> ring
  have H := (half_period s x h ω c h0 h1 hw he).trans (add_le_add_right hN _)
  convert mul_le_mul_of_nonneg_left H (show 0 ≤ ω/(2*T) by positivity) using 1 <;>
    dsimp only [h,x] <;> field_simp <;> ring

theorem dyadic_half (hRH : RHyp) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Z : ZetaZeroEnumeration) (J : ℕ)
      (I : Finset ℕ) (s : ℕ → Finset ℕ) (c : ℕ → ℝ) (ω : ℝ), 0 ≤ ω →
      I ⊆ range (J+1) →
      (∀ t ∈ I, Real.exp 8 ≤ (2:ℝ)^t ∧ Real.log ((2:ℝ)^t) ≤ ω) →
      (∀ t ∈ I, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t) →
      |∑ t ∈ I, form (s t) (fun i => (Z.zero i).im) (tent ω) / (2:ℝ)^t| ≤
       (ω/2)*((∑ t ∈ I, err (s t) (fun i => (Z.zero i).im) (π/ω) (c t) / (2:ℝ)^t) +
         ((J:ℝ)+1)*A) := by
  obtain ⟨A,hA,hp⟩ := rh_half hRH
  refine ⟨A,hA,?_⟩
  intro Z J I s c ω hw hi hlow hs
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_div, abs_pow,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  refine (sum_le_sum (fun t ht => hp _ (hlow t ht).1 Z _ (hs t ht) ω (c t) (hlow t ht).2)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hcard : (I.card:ℝ) ≤ (J:ℝ)+1 := by
    have hu := card_le_card hi
    rw [card_range] at hu
    exact_mod_cast hu
  gcongr

#print axioms rh_half
#print axioms dyadic_half
end
end BlueRHMicro

