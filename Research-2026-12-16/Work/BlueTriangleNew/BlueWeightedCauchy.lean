import BlueStopKernel
open MeasureTheory
namespace BlueWeightedCauchy
noncomputable section
set_option maxHeartbeats 900000

lemma cauchy (μ : Measure ℝ) (k f : ℝ → ℂ) (hk : Integrable k μ)
    (h1 : Integrable (fun t => ‖k t‖*‖f t‖) μ)
    (h2 : Integrable (fun t => ‖k t‖*‖f t‖^2) μ) :
    ‖∫ t, f t*k t ∂μ‖^2 ≤ (∫ t, ‖k t‖ ∂μ) * ∫ t, ‖k t‖*‖f t‖^2 ∂μ := by
  let A := ∫ t, ‖k t‖ ∂μ
  let B := ∫ t, ‖k t‖*‖f t‖ ∂μ
  let C := ∫ t, ‖k t‖*‖f t‖^2 ∂μ
  have ha : 0 ≤ A := integral_nonneg (fun _ => norm_nonneg _)
  have hc : 0 ≤ C := integral_nonneg (fun _ => by positivity)
  have hmain : ‖∫ t, f t*k t ∂μ‖ ≤ B := by
    apply (norm_integral_le_integral_norm _).trans
    exact le_of_eq (by simp only [B,norm_mul,mul_comm])
  refine (pow_le_pow_left₀ (norm_nonneg _) hmain 2).trans ?_
  change B^2 ≤ A*C
  have hp (x y : ℝ) : 0 ≤ x^2*C - (2*x*y)*B + y^2*A := by
    have hz : 0 ≤ ∫ t, x^2*(‖k t‖*‖f t‖^2) - (2*x*y)*(‖k t‖*‖f t‖) + y^2*‖k t‖ ∂μ := by
      apply integral_nonneg
      intro t
      change 0 ≤ x^2*(‖k t‖*‖f t‖^2) - (2*x*y)*(‖k t‖*‖f t‖) + y^2*‖k t‖
      nlinarith [mul_nonneg (norm_nonneg (k t)) (sq_nonneg (x*‖f t‖-y))]
    have hsub : Integrable (fun t => x^2*(‖k t‖*‖f t‖^2) - (2*x*y)*(‖k t‖*‖f t‖)) μ :=
      (h2.const_mul (x^2)).sub (h1.const_mul (2*x*y))
    rw [integral_add hsub (hk.norm.const_mul _),
        integral_sub (h2.const_mul _) (h1.const_mul _),
        integral_const_mul,integral_const_mul,integral_const_mul] at hz
    exact hz
  rcases ha.eq_or_lt with h|h
  · have hh := hp B (C+1)
    rw [← h] at hh ⊢
    nlinarith [mul_nonneg (sq_nonneg B) hc]
  · apply le_of_mul_le_mul_left _ h
    nlinarith [hp A B]

lemma unit (f : ℝ → ℂ) (hf : Continuous f) :
    ‖∫ t in Set.Icc (0:ℝ) 1, f t‖^2 ≤ ∫ t in Set.Icc (0:ℝ) 1, ‖f t‖^2 := by
  have h := cauchy (volume.restrict (Set.Icc (0:ℝ) 1)) (fun _ => 1) f
    (integrableOn_const measure_Icc_lt_top.ne)
    (continuous_const.mul hf.norm).integrableOn_Icc
    (continuous_const.mul (hf.norm.pow 2)).integrableOn_Icc
  simpa [setIntegral_const,Real.volume_real_Icc_of_le] using h

end
end BlueWeightedCauchy
#print axioms BlueWeightedCauchy.cauchy
#print axioms BlueWeightedCauchy.unit
