import BlueMicroAverage
import BlueRHMicroPairs
open Finset MeasureTheory MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueRHGaussian
noncomputable section

theorem gaussian (hRH : RHyp) :
    ∃ A : ℝ, 0 < A ∧ ∀ (T : ℝ), Real.exp 8 ≤ T →
      ∀ (Z : ZetaZeroEnumeration) (s : Finset ℕ),
       (∀ i ∈ s, T ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*T) →
       ∀ (a H : ℝ), Real.log T / 2 ≤ H →
        ∀ w : ℕ → ℕ → ℝ, (∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j ∧ w i j ≤ 1) →
        (∫ u : ℝ, Real.exp (-(u^2)) * BlueMicroPairs.form s (fun i => (Z.zero i).im) w (a+H*u)) ≤
          A * T * Real.log T := by
  obtain ⟨K,hK,hk⟩ := BlueRHMicro.pairs hRH
  have hm := BlueGaussianAverage.mass_nonneg
  have hc := BlueMicroAverage.C_nonneg
  refine ⟨BlueGaussianAverage.mass * BlueMicroAverage.C * K + 1,
    by positivity, ?_⟩
  intro T hT Z s hs a H hH w hw
  have ht : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hl : 8 ≤ Real.log T := by
    simpa using Real.log_le_log (Real.exp_pos _) hT
  have hl0 : 0 < Real.log T := by linarith
  have hav := BlueMicroAverage.average s (fun i => (Z.zero i).im) w a H (2 / Real.log T)
    (by linarith) (by rw [← mul_div_assoc, le_div_iff₀ hl0]; linarith) hw
  refine (hav.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hk T hT Z s hs) hc) hm)).trans ?_
  nlinarith [mul_nonneg ht.le hl0.le]
end
end BlueRHGaussian
#print axioms BlueRHGaussian.gaussian
