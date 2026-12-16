import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open Set MeasureTheory intervalIntegral
open scoped Interval
namespace RoughFifthSwitch

/-- Under the reciprocal-prime continuous measure dx/x on log_D p, the
ordered pairs x< s-x ≤ 1 have this density relative to a single prime
of exponent s. This is a model integral, with no prime equidistribution premise. -/
theorem blue_model_cofactor_density {s : ℝ} (hs : 1<s) (hs₂ : s≤2) :
    (∫ x in (s-1)..(s/2), s/(x*(s-x))) = -Real.log (s-1) := by
  let a := s-1
  let b := s/2
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := ha.trans_le hab
  have hsb : s-b=b := by dsimp [b]; ring
  have hsa : s-a=1 := by dsimp [a]; ring
  have h₁ : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc a b) := continuousOn_id.inv₀
    (fun x hx => (ha.trans_le ((uIcc_of_le hab) ▸ hx).1).ne')
  have h₂ : ContinuousOn (fun x : ℝ => (s-x)⁻¹) (uIcc a b) := (continuousOn_const.sub continuousOn_id).inv₀
    (fun x hx => by have h := ((uIcc_of_le hab) ▸ hx).2; dsimp; linarith only [h,hsb,hb])
  change (∫ x in a..b, s/(x*(s-x))) = _
  calc
    _ = ∫ x in a..b, (x⁻¹+(s-x)⁻¹) := by
      apply integral_congr
      intro x hx
      have hx' : x ∈ Icc a b := (uIcc_of_le hab) ▸ hx
      have hx₀ := ha.trans_le hx'.1
      have hx₁ : 0 < s-x := by linarith only [hx'.2,hsb,hb]
      field_simp [hx₀.ne',hx₁.ne']
      ring
    _ = Real.log (b/a)+Real.log ((s-a)/(s-b)) := by
      rw [integral_add h₁.intervalIntegrable h₂.intervalIntegrable,integral_inv_of_pos ha hb,
        integral_comp_sub_left (fun x : ℝ => x⁻¹) s, integral_inv_of_pos
          (show 0 < s-b by rwa [hsb]) (show 0 < s-a by rw [hsa]; exact zero_lt_one)]
    _ = _ := by
      rw [hsb,hsa,Real.log_div hb.ne' ha.ne',Real.log_div one_ne_zero hb.ne',Real.log_one]
      dsimp [a]
      ring

/-- The difference between the two-prime and one-prime reciprocal model masses
over 1<s≤1+y. The logarithm is integrable at the lower endpoint. -/
noncomputable def outerReciprocalModel (y : ℝ) : ℝ :=
  ∫ x in 0..y, (-Real.log x-1)/(1+x)

theorem blue_model_outer_lower {y : ℝ} (hy : 0 < y) :
    -(y*Real.log y)/(1+Real.exp (-1)) ≤ outerReciprocalModel y := by
  let c := Real.exp (-1)
  let f := fun x : ℝ => -Real.log x-1
  have hc : 0<c := Real.exp_pos _
  have hf : IntervalIntegrable f volume 0 y := intervalIntegrable_log'.neg.sub intervalIntegrable_const
  have hlo : IntervalIntegrable (fun x => f x/(1+c)) volume 0 y := hf.div_const _
  have hi : IntervalIntegrable (fun x => f x/(1+x)) volume 0 y := by
    simp_rw [div_eq_mul_inv]
    apply hf.mul_continuousOn
    apply (continuousOn_const.add continuousOn_id).inv₀
    intro x hx
    have h := ((uIcc_of_le hy.le) ▸ hx).1
    change 1 + x ≠ 0
    linarith
  have hlog : Real.log c = -1 := Real.log_exp _
  have hmono := integral_mono_on_of_le_Ioo hy.le hlo hi (fun x hx => by
    apply (div_le_div_iff₀ (by linarith only [hc] : 0<1+c) (by linarith only [hx.1] : 0<1+x)).mpr
    rcases le_total x c with h | h
    · have hp : 0 ≤ f x := by dsimp [f]; linarith only [Real.log_le_log hx.1 h,hlog]
      exact mul_le_mul_of_nonneg_left (by linarith) hp
    · have hn : f x ≤ 0 := by dsimp [f]; linarith only [Real.log_le_log hc h,hlog]
      exact mul_le_mul_of_nonpos_left (by linarith) hn)
  have hsum : ∫ x in 0..y, f x = -(y*Real.log y) := by
    unfold f
    rw [integral_sub (f := fun x : ℝ => -Real.log x) (g := fun _ : ℝ => (1:ℝ))
      intervalIntegrable_log'.neg intervalIntegrable_const,intervalIntegral.integral_neg,integral_log_from_zero,
      intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul,mul_one]
    ring
  rw [intervalIntegral.integral_div,hsum] at hmono
  exact hmono

theorem blue_model_outer_positive {y : ℝ} (hy : 0 < y) (hy₁ : y < 1) :
    0 < outerReciprocalModel y :=
  (div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hy (Real.log_neg hy hy₁)))
    (by linarith only [Real.exp_pos (-1)])).trans_le (blue_model_outer_lower hy)

#print axioms blue_model_cofactor_density
#print axioms blue_model_outer_lower
#print axioms blue_model_outer_positive
end RoughFifthSwitch
