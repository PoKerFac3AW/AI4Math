import BlueSmoothedShell
open Finset MeasureTheory BluePrimitive BlueTranslateL2 BlueTruePrimitive
namespace BlueLogLift
noncomputable section
set_option maxHeartbeats 900000

def lift (s : Finset ℕ) (a : ℕ → ℂ) (γ : ℕ → ℝ) (x : ℝ) :=
  ∑ n ∈ s, a n * Complex.exp ((Real.log x : ℂ) * rho γ n)
def slope (s : Finset ℕ) (c : ℕ → ℂ) (γ : ℕ → ℝ) (x : ℝ) :=
  lift s c γ x / (x:ℂ)

lemma rep (s : Finset ℕ) (a : ℕ → ℂ) (γ : ℕ → ℝ) (x : ℝ) :
    lift s a γ x = Complex.exp (((Real.log x / 2:ℝ):ℂ)) * poly s a γ (Real.log x) := by
  unfold lift poly
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have he : (Real.log x:ℂ)*rho γ n =
      ((Real.log x / 2:ℝ):ℂ) + ((Real.log x * γ n:ℝ):ℂ)*Complex.I := by
    unfold rho
    push_cast; ring
  rw [he,Complex.exp_add]
  ring

lemma norm_lift (s : Finset ℕ) (a : ℕ → ℂ) (γ : ℕ → ℝ) (x : ℝ) (hx : 0 < x) :
    ‖lift s a γ x‖^2 = x * ‖poly s a γ (Real.log x)‖^2 := by
  rw [rep,norm_mul,mul_pow,Complex.norm_exp,Complex.ofReal_re,
    sq (Real.exp _), ← Real.exp_add,show Real.log x/2+Real.log x/2=Real.log x by ring,
    Real.exp_log hx]

lemma norm_slope (s : Finset ℕ) (a : ℕ → ℂ) (γ : ℕ → ℝ) (x : ℝ) (hx : 0 < x) :
    ‖slope s a γ x‖^2 = ‖poly s a γ (Real.log x)‖^2 * x⁻¹ := by
  rw [slope,norm_div,div_pow,norm_lift s a γ x hx,Complex.norm_real,Real.norm_of_nonneg hx.le]
  field_simp

lemma derivative (s : Finset ℕ) (a c : ℕ → ℂ) (γ : ℕ → ℝ)
    (hc : ∀ n ∈ s, c n = a n * rho γ n) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (lift s a γ) (slope s c γ x) x := by
  unfold lift slope
  unfold lift
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro n hn
  have h := ((Complex.ofRealCLM.hasDerivAt (x:=Real.log x)).scomp x
    (Real.hasDerivAt_log hx.ne'))
  have hh := ((h.mul_const (rho γ n)).cexp).const_mul (a n)
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,Complex.real_smul,Complex.ofReal_inv] at hh
  convert hh using 1
  · rfl
  rw [hc n hn]
  simp only [Function.comp_apply,Complex.ofRealCLM_apply]
  ring

lemma energy_slope (s : Finset ℕ) (a : ℕ → ℂ) (γ : ℕ → ℝ) (X : ℝ) (hx : 0 < X) :
    energy (slope s a γ) (X/2) (2*X) ≤
      energy (poly s a γ) (Real.log X-3/4) (Real.log X+3/4) := by
  let g := fun t => ‖poly s a γ t‖^2
  have hg : Continuous g := (poly_cont _ _ _).norm.pow 2
  have hu : X/2 ≤ 2*X := by linarith
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc (X/2) (2*X)) : 0 < t := by
    rw [Set.uIcc_of_le hu] at ht
    linarith [ht.1]
  have hh := intervalIntegral.integral_comp_mul_deriv
    (fun t ht => Real.hasDerivAt_log (hpos t ht).ne')
    (show ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc (X/2) (2*X)) from
      continuousOn_id.inv₀ (fun t ht => (hpos t ht).ne')) hg
  unfold energy
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu,← intervalIntegral.integral_of_le (by linarith :
      Real.log X-3/4 ≤ Real.log X+3/4)]
  refine le_trans (le_of_eq (intervalIntegral.integral_congr
    (fun t ht => norm_slope s a γ t (hpos t ht)))) ?_
  change (∫ t in X/2..2*X, (g ∘ Real.log) t * t⁻¹) ≤ _
  rw [hh,Real.log_mul (by norm_num) hx.ne', Real.log_div hx.ne' (by norm_num)]
  exact intervalIntegral.integral_mono_interval (by linarith [Real.log_two_lt_d9])
    (by linarith [Real.log_two_gt_d9]) (by linarith [Real.log_two_lt_d9])
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hg.intervalIntegrable _ _)

lemma energy_lift (s : Finset ℕ) (a : ℕ → ℂ) (γ : ℕ → ℝ) (X : ℝ) (hx : 0 < X) :
    energy (lift s a γ) (X/2) (2*X) ≤
      (2*X)^2 * energy (poly s a γ) (Real.log X-3/4) (Real.log X+3/4) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (energy_slope s a γ X hx) (sq_nonneg _))
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (X/2) (2*X)) : t ≠ 0 := by linarith [ht.1]
  have hf : ContinuousOn (lift s a γ) (Set.Icc (X/2) (2*X)) := by
    intro t ht
    exact (derivative s a (fun n => a n * rho γ n) γ (fun n _ => rfl) t (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hg : ContinuousOn (slope s a γ) (Set.Icc (X/2) (2*X)) :=
    hf.div Complex.continuous_ofReal.continuousOn (fun t ht => Complex.ofReal_ne_zero.mpr (hpos t ht))
  unfold energy
  rw [← integral_const_mul]
  apply setIntegral_mono_on ((hf.norm.pow 2).integrableOn_compact isCompact_Icc)
    (((hg.norm.pow 2).integrableOn_compact isCompact_Icc).const_mul _) measurableSet_Icc
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  change ‖lift s a γ t‖^2 ≤ (2*X)^2 * ‖slope s a γ t‖^2
  rw [norm_lift s a γ t ht0,norm_slope s a γ t ht0]
  have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0.le ht.2 2)
    (sq_nonneg ‖poly s a γ (Real.log t)‖)
  field_simp
  linarith
end
end BlueLogLift
#print axioms BlueLogLift.derivative
#print axioms BlueLogLift.energy_slope
#print axioms BlueLogLift.energy_lift
