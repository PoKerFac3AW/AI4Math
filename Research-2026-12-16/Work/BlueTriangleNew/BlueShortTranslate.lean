import BlueTranslateL2
open MeasureTheory BlueTranslateL2
namespace BlueShortTranslate
noncomputable section
set_option maxHeartbeats 900000

lemma segment (F G : ℝ → ℂ) (X : ℝ) (hx : 0 < X) (h : ∀ y, X/4 < y → HasDerivAt F (G y) y)
    (hg : Continuous G) (s y : ℝ) (hs : 0 ≤ s) (hsx : s ≤ X/2) (hy : X ≤ y) :
    ‖F y-F (y-s)‖^2 ≤ s^2 * ∫ t in Set.Icc (0:ℝ) 1, ‖G (y-t*s)‖^2 := by
  let g := fun t => G (y-t*s)
  have hc : Continuous g := by unfold g; fun_prop
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt (fun t => F (y-t*s)) ((-s:ℝ) • g t) t := by
    have hu : HasDerivAt (fun t : ℝ => y-t*s) (-s) t := by
      simpa using ((hasDerivAt_id' t).mul_const s).const_sub y
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    exact (h (y-t*s) (by linarith [mul_le_of_le_one_left hs ht.2])).scomp t hu
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    hd ((by fun_prop : Continuous (fun t => (-s:ℝ) • g t)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc,integral_smul] at he
  simp only [one_mul,zero_mul,sub_zero] at he
  rw [norm_sub_rev, ← he,norm_smul,mul_pow,Real.norm_eq_abs,abs_neg,sq_abs]
  exact mul_le_mul_of_nonneg_left (BlueWeightedCauchy.unit g hc) (sq_nonneg s)

lemma translate (F G : ℝ → ℂ) (X : ℝ) (hx : 0 < X) (h : ∀ y, X/4 < y → HasDerivAt F (G y) y)
    (hg : Continuous G) (hf : Continuous F) (s : ℝ) (hs : 0 ≤ s) (hsx : s ≤ X/2) :
    energy (fun y => F y-F (y-s)) X (2*X) ≤ s^2 * energy G (X/2) (2*X) := by
  have hab : X ≤ 2*X := by linarith
  let f : ℝ → ℝ → ℝ := fun y t => ‖G (y-t*s)‖^2
  let μ := volume.restrict (Set.Icc X (2*X))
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
  have hz (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (∫ y, f y t ∂μ) ≤ energy G (X/2) (2*X) := by
    have hts := (mul_le_of_le_one_left hs ht.2).trans hsx
    have hts0 := mul_nonneg ht.1 hs
    unfold μ f energy
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le (show X/2 ≤ 2*X by linarith),
      intervalIntegral.integral_comp_sub_right (fun y => ‖G y‖^2) (t*s)]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by linarith) (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      ((hg.norm.pow 2).intervalIntegrable _ _)
  refine (integral_mono_ae hq hr ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := X) (b := 2*X))] with y hy
    exact segment F G X hx h hg s y hs hsx hy.1
  rw [integral_const_mul, integral_integral_swap hi]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hc : Integrable (fun _ => energy G (X/2) (2*X)) ν := integrableOn_const measure_Icc_lt_top.ne
  refine (integral_mono_ae hi.integral_prod_right hc ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with t ht
    exact hz t ht
  · simp [ν]
lemma crude (F : ℝ → ℂ) (X : ℝ) (hx : 0 < X) (hf : Continuous F) (s : ℝ) (hs : 0 ≤ s) (hsx : s ≤ X/2) :
    energy (fun y => F y-F (y-s)) X (2*X) ≤ 4 * energy F (X/2) (2*X) := by
  have h1 (t : ℝ) (ht : 0 ≤ t) (htx : t ≤ X/2) :
      energy (fun y => F (y-t)) X (2*X) ≤ energy F (X/2) (2*X) := by
    unfold energy
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show X ≤ 2*X by linarith),
      ← intervalIntegral.integral_of_le (show X/2 ≤ 2*X by linarith),
      intervalIntegral.integral_comp_sub_right (fun y => ‖F y‖^2) t]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by linarith) (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      ((hf.norm.pow 2).intervalIntegrable _ _)
  have h0 : energy F X (2*X) ≤ energy F (X/2) (2*X) := by simpa using h1 0 le_rfl (by linarith)
  have h2 := h1 s hs hsx
  have hh : energy (fun y => F y-F (y-s)) X (2*X) ≤
      2 * energy F X (2*X) + 2 * energy (fun y => F (y-s)) X (2*X) := by
    unfold energy
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((by fun_prop : Continuous (fun y => 2*‖F y‖^2)).integrableOn_Icc)
      ((by fun_prop : Continuous (fun y => 2*‖F (y-s)‖^2)).integrableOn_Icc)]
    apply integral_mono ((by fun_prop : Continuous (fun y => ‖F y-F (y-s)‖^2)).integrableOn_Icc)
      ((by fun_prop : Continuous (fun y => 2*‖F y‖^2+2*‖F (y-s)‖^2)).integrableOn_Icc)
    intro y
    change ‖F y-F (y-s)‖^2 ≤ 2*‖F y‖^2+2*‖F (y-s)‖^2
    nlinarith [sq_nonneg (‖F y‖-‖F (y-s)‖),pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (F y) (F (y-s))) 2]
  linarith

end
end BlueShortTranslate
#print axioms BlueShortTranslate.translate
