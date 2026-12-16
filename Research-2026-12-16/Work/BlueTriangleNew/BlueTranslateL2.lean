import BlueWeightedCauchy
open MeasureTheory
namespace BlueTranslateL2
noncomputable section
set_option maxHeartbeats 900000

def energy (F : ℝ → ℂ) (a b : ℝ) := ∫ y in Set.Icc a b, ‖F y‖^2

lemma segment (F G : ℝ → ℂ) (h : ∀ y, HasDerivAt F (G y) y)
    (hg : Continuous G) (s y : ℝ) :
    ‖F y-F (y-s)‖^2 ≤ s^2 * ∫ t in Set.Icc (0:ℝ) 1, ‖G (y-t*s)‖^2 := by
  let g := fun t => G (y-t*s)
  have hc : Continuous g := by unfold g; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun t => F (y-t*s)) ((-s:ℝ) • g t) t := by
    have hu : HasDerivAt (fun t : ℝ => y-t*s) (-s) t := by
      simpa using ((hasDerivAt_id' t).mul_const s).const_sub y
    exact (h (y-t*s)).scomp t hu
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hd t) ((by fun_prop : Continuous (fun t => (-s:ℝ) • g t)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc,integral_smul] at he
  simp only [one_mul,zero_mul,sub_zero] at he
  rw [norm_sub_rev, ← he,norm_smul,mul_pow,Real.norm_eq_abs,abs_neg,sq_abs]
  exact mul_le_mul_of_nonneg_left (BlueWeightedCauchy.unit g hc) (sq_nonneg s)

lemma translate (F G : ℝ → ℂ) (h : ∀ y, HasDerivAt F (G y) y)
    (hg : Continuous G) (s a b : ℝ) (hab : a ≤ b) (hs : |s| ≤ 1) :
    energy (fun y => F y-F (y-s)) a b ≤ s^2 * energy G (a-1) (b+1) := by
  have hf : Continuous F := continuous_iff_continuousAt.mpr (fun y => (h y).continuousAt)
  let f : ℝ → ℝ → ℝ := fun y t => ‖G (y-t*s)‖^2
  let μ := volume.restrict (Set.Icc a b)
  let ν := volume.restrict (Set.Icc (0:ℝ) 1)
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    unfold μ ν
    rw [Measure.prod_restrict]
    have hc : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hq : Integrable (fun y => ‖F y - F (y-s)‖^2) μ :=
    (by fun_prop : Continuous (fun y => ‖F y - F (y-s)‖^2)).integrableOn_Icc
  have hr : Integrable (fun y => s^2 * ∫ t, f y t ∂ν) μ :=
    hi.integral_prod_left.const_mul (s^2)
  have hz (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (∫ y, f y t ∂μ) ≤ energy G (a-1) (b+1) := by
    have hts : |t*s| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hs
    unfold μ f energy
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le (show a-1 ≤ b+1 by linarith),
      intervalIntegral.integral_comp_sub_right (fun y => ‖G y‖^2) (t*s)]
    exact intervalIntegral.integral_mono_interval (by linarith [(abs_le.mp hts).2]) (by linarith)
      (by linarith [(abs_le.mp hts).1]) (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      ((hg.norm.pow 2).intervalIntegrable _ _)
  apply (integral_mono hq hr (fun y => segment F G h hg s y)).trans
  rw [integral_const_mul, integral_integral_swap hi]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hc : Integrable (fun _ => energy G (a-1) (b+1)) ν := integrableOn_const measure_Icc_lt_top.ne
  refine (integral_mono_ae hi.integral_prod_right hc ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with t ht
    exact hz t ht
  · simp [ν]
end
end BlueTranslateL2
#print axioms BlueTranslateL2.translate
