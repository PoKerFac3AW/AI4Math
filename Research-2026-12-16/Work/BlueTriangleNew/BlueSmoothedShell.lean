import BlueSmoothLocal
open MeasureTheory BlueSmoothLocal BlueTranslateL2 BluePrimitive BlueTruePrimitive
open Finset
namespace BlueSmoothedShell
noncomputable section
set_option maxHeartbeats 1100000

lemma local_bound (s : Finset ℕ) (a : ℕ → ℂ) (γ : ℕ → ℝ)
    (d : ℝ) (hd : 0 < d) (hu : d ≤ 1/4) (x : ℝ) :
    energy (poly s (damp a γ d) γ) (x-3/4) (x+3/4) ≤
      Real.exp 1 * (Real.exp 1 * energy (poly s a γ) (x-1) (x+1)) := by
  let F := poly s a γ
  let H := poly s (damp a γ d) γ
  let μ := volume.restrict (Set.Icc (x-3/4) (x+3/4))
  let ν := volume.restrict (Set.Icc (-d) d)
  let D (y t : ℝ) := ‖weight d t‖ * ‖F (y+t)‖^2
  have hf : Continuous F := poly_cont _ _ _
  have hw := cont d
  have hi : Integrable (Function.uncurry D) (μ.prod ν) := by
    unfold μ ν
    rw [Measure.prod_restrict]
    have hc : Continuous (Function.uncurry D) := by unfold Function.uncurry D; fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hp (y : ℝ) : ‖H y‖^2 ≤ Real.exp 1 * ∫ t, D y t ∂ν := by
    have h₁ : Integrable (fun t => ‖weight d t‖*‖F (y+t)‖) ν :=
      (by fun_prop : Continuous (fun t => ‖weight d t‖*‖F (y+t)‖)).integrableOn_Icc
    have h₂ : Integrable (fun t => ‖weight d t‖*‖F (y+t)‖^2) ν :=
      (by fun_prop : Continuous (fun t => ‖weight d t‖*‖F (y+t)‖^2)).integrableOn_Icc
    unfold H
    rw [smooth_poly s a γ d hd]
    exact (BlueWeightedCauchy.cauchy ν (weight d) (fun t => F (y+t))
      hw.integrableOn_Icc h₁ h₂).trans (mul_le_mul_of_nonneg_right (total _ hd hu)
        (integral_nonneg fun _ => by positivity))
  have hq (t : ℝ) (ht : t ∈ Set.Icc (-d) d) :
      (∫ y, D y t ∂μ) ≤ ‖weight d t‖ * energy F (x-1) (x+1) := by
    unfold D μ energy
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : x-3/4 ≤ x+3/4),
      ← intervalIntegral.integral_of_le (by linarith : x-1 ≤ x+1),
      intervalIntegral.integral_comp_add_right (fun y => ‖F y‖^2) t]
    exact intervalIntegral.integral_mono_interval (by linarith [ht.1]) (by linarith)
      (by linarith [ht.2]) (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      ((hf.norm.pow 2).intervalIntegrable _ _)
  have hi' : Integrable (fun y => ‖H y‖^2) μ :=
    ((poly_cont _ _ _).norm.pow 2).integrableOn_Icc
  refine (integral_mono hi' (hi.integral_prod_left.const_mul (Real.exp 1)) hp).trans ?_
  rw [integral_const_mul]
  change Real.exp 1 * (∫ y, ∫ t, D y t ∂ν ∂μ) ≤ _
  rw [integral_integral_swap hi]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hh : Integrable (fun t => ‖weight d t‖ * energy F (x-1) (x+1)) ν :=
    hw.norm.integrableOn_Icc.mul_const _
  refine (integral_mono_ae hi.integral_prod_right hh ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := -d) (b := d))] with t ht
    exact hq t ht
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (total d hd hu) (integral_nonneg fun _ => sq_nonneg _)
end
end BlueSmoothedShell
#print axioms BlueSmoothedShell.local_bound
