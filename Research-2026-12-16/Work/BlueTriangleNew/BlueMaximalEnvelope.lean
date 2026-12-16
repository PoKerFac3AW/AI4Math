import BlueMaximalBridge
open Finset MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
open BlueMaximalBridge BlueDyadicCubic
namespace BlueMaximalEnvelope
noncomputable section
set_option maxHeartbeats 1200000

lemma division (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) (D : ℝ) (hD : 0 < D)
    (k N : ℕ) (hk : 1 ≤ k) (hN : 2^k < 2*N) (hN' : N ≤ 2^k)
    (hm : Matrix e D k N) :
    |triangle N| / ((N:ℝ)*k^2) ≤ 512*D*fee e k := by
  have hn : (2:ℝ)^k < 2*N := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by linarith [show 0 < (2:ℝ)^k by positivity]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hd : (2:ℝ)^k*((k:ℝ)+1)^2 ≤ 8*((N:ℝ)*k^2) := by
    calc
      _ ≤ (2*(N:ℝ))*(4*(k:ℝ)^2) := mul_le_mul hn.le (by nlinarith) (by positivity) (by positivity)
      _ = _ := by ring
  refine (div_le_div_of_nonneg_right (bound_matrix e D k N hN' hm) (by positivity)).trans ?_
  unfold fee
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 64*D*total e k from mul_nonneg (by positivity) (total_nn e he k))
  linarith

theorem envelope (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t)
    (D : ℝ) (hD : 0 < D)
    (hm : ∀ k N : ℕ, 1 ≤ k → 2^k < 2*N → N ≤ 2^k →
      Matrix (E s (fun i => (Z.zero i).im)) D k N) :
    ∃ (C : ℝ) (R : ℕ → ℝ), 0 < C ∧ (∀ k : ℕ, 0 ≤ R k) ∧
      (∀ J : ℕ, 1 ≤ J → ∑ k ∈ range (J+1), R k ≤ C*J) ∧
      ∀ k N : ℕ, 1 ≤ k → 2^k < 2*N → N ≤ 2^k →
        |triangle N| / ((N:ℝ)*k^2) ≤ R k := by
  obtain ⟨A,hA,h⟩ := BlueNormalizedWindows.normalized hRH Z s hs
  let e := E s (fun i => (Z.zero i).im)
  have he (j : ℕ) : 0 ≤ e j := by
    apply sum_nonneg
    intro t ht
    exact div_nonneg (MeasureTheory.integral_nonneg (BlueDyadicAverage.G_nonneg _ _)) (by positivity)
  refine ⟨512*D*(2*(A+2)), fun k => 512*D*fee e k, by positivity,
    fun k => mul_nonneg (by positivity) (div_nonneg (total_nn e he k) (by positivity)), ?_, ?_⟩
  · intro J hJ
    have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
    rw [← mul_sum, mul_assoc (512*D)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (fee_sum e he J).trans
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
    have h' : (∑ j ∈ range (J+1), e j / ((j:ℝ)+1)^2) ≤ A*J := h J hJ
    linarith
  · intro k N hk hn hn'
    exact division e he D hD k N hk hn hn' (hm k N hk hn hn')
end
end BlueMaximalEnvelope
#print axioms BlueMaximalEnvelope.envelope
