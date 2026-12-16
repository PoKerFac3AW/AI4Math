import BlueRHTrim
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools Finset
namespace BlueRHMicro
noncomputable section
set_option maxHeartbeats 800000

def innerCut (T ω : ℝ) := cut (1/Real.log (2*T)) (1/Real.sqrt (Real.log T)) ω

theorem dyadic_trim (hRH : RHyp) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Z : ZetaZeroEnumeration) (J : ℕ)
      (I : Finset ℕ) (s : ℕ → Finset ℕ) (ω : ℕ → ℝ),
      I ⊆ range (J+1) →
      (∀ t ∈ I, Real.exp 8 ≤ (2:ℝ)^t) →
      (∀ t ∈ I, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t) →
      |(∑ t ∈ I, form (s t) (fun i => (Z.zero i).im) (tent (ω t)) / (2:ℝ)^t) -
       (∑ t ∈ I, form (s t) (fun i => (Z.zero i).im) (innerCut ((2:ℝ)^t) (ω t)) / (2:ℝ)^t)|
        ≤ A*((J:ℝ)+1)^2 := by
  obtain ⟨A,hA,hp⟩ := trim hRH
  refine ⟨A,hA,?_⟩
  intro Z J I s ω hi hlow hs
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hbound (t : ℕ) (ht : t ∈ I) : |form (s t) (fun i => (Z.zero i).im) (tent (ω t)) / (2:ℝ)^t -
       form (s t) (fun i => (Z.zero i).im) (innerCut ((2:ℝ)^t) (ω t)) / (2:ℝ)^t| ≤ A*((J:ℝ)+1) := by
    let T := (2:ℝ)^t
    have hT : 0 < T := by unfold T; positivity
    have hl := (Real.le_log_iff_exp_le hT).2 (hlow t ht)
    have hl0 : 0 < Real.log T := by linarith
    have hl1 : Real.log T ≤ Real.log (2*T) := Real.log_le_log hT (by linarith)
    have hl2 : 0 < Real.log (2*T) := hl0.trans_le hl1
    have hr : 1/Real.log (2*T) * Real.log T ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hl2, one_mul]
      exact hl1
    have hw : (1/Real.sqrt (Real.log T))^2 * Real.log T ≤ 1 := by
      rw [div_pow, Real.sq_sqrt hl0.le, one_pow, div_mul_cancel₀ _ hl0.ne']
    have H := hp T (hlow t ht) Z (s t) (hs t ht) _ _ (ω t)
      (by positivity) hr (by positivity) hw
    have hu : Real.log T ≤ (J:ℝ)+1 := by
      unfold T
      rw [Real.log_pow]
      have htJ : t < J+1 := mem_range.mp (hi ht)
      have hcast : (t:ℝ) < (J:ℝ)+1 := by exact_mod_cast htJ
      have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    rw [← sub_div, abs_div,abs_of_pos hT, div_le_iff₀ hT]
    refine H.trans ?_
    convert mul_le_mul_of_nonneg_left hu (show 0 ≤ A*T by positivity) using 1 <;> ring
  refine (sum_le_sum hbound).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hcard : (I.card:ℝ) ≤ (J:ℝ)+1 := by
    have hu := card_le_card hi
    rw [card_range] at hu
    exact_mod_cast hu
  convert mul_le_mul_of_nonneg_right hcard (show 0 ≤ A*((J:ℝ)+1) by positivity) using 1 <;> ring

#print axioms dyadic_trim
end
end BlueRHMicro

