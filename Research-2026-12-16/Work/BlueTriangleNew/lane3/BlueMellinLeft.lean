import BlueMellinRight
open Complex Filter Set MeasureTheory
open scoped Topology FourierTransform ContDiff SchwartzMap
namespace GoldbachShortInterval

theorem compact_mellin_vertical_abs (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (ha : 0 < a) (hl : ∀ x < a, f x = 0) (hr : ∀ x > b, f x = 0)
    (σ : ℝ) : Integrable (fun y : ℝ => |y| * ‖mellin f (σ+y*I)‖) := by
  let g := fun (u : ℝ) => Real.exp (-σ * u) • f (Real.exp (-u))
  have hg : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -Real.log (max b 1)) (b := -Real.log a)) ?_
    intro x hx
    have hh : Real.exp (-x) < a ∨ b < Real.exp (-x) := by
      by_contra! hn
      apply hx
      have h₁ := Real.log_le_log ha hn.1
      have h₂ := Real.log_le_log (Real.exp_pos (-x)) (hn.2.trans (le_max_left b 1))
      rw [Real.log_exp] at h₁ h₂
      exact ⟨by linarith,by linarith⟩
    rcases hh with h|h
    · simp [g, hl _ h]
    · simp [g, hr _ h]
  have hd : ContDiff ℝ ∞ g := by
    unfold g
    fun_prop
  let G := hg.toSchwartzMap hd
  have hF := (𝓕 G).integrable_pow_mul volume 1
  have H := hF.comp_div (R:=2*Real.pi) (by positivity)
  have he (y : ℝ) : mellin f (σ + y * I) = (𝓕 G) (y/(2*Real.pi)) := by
    rw [mellin_eq_fourier]
    simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, add_im, mul_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    rfl
  apply (H.const_mul (2*Real.pi)).congr
  refine Eventually.of_forall fun y => ?_
  simp only [he, pow_one, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  field_simp

theorem compact_mellin_left (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (ha : 0 < a) (hl : ∀ x < a, f x = 0) (hr : ∀ x > b, f x = 0) :
    Integrable (fun t : ℝ => (-logDeriv riemannZeta (-1/2+t*I)) * mellin f (-1/2+t*I)) := by
  let s (t : ℝ) : ℂ := -1/2+t*I
  have hst : Continuous s := by unfold s; fun_prop
  have hz (t : ℝ) : AnalyticAt ℂ riemannZeta (s t) := by
    apply analyticOn_riemannZeta
    intro h
    have he := congrArg Complex.re (show s t = 1 from h)
    norm_num [s] at he
  have hd : Continuous (fun t => deriv riemannZeta (s t)) := continuous_iff_continuousAt.mpr
    (fun t => (hz t).deriv.continuousAt.comp (x := t) hst.continuousAt)
  have hc : Continuous (fun t => riemannZeta (s t)) := continuous_iff_continuousAt.mpr
    (fun t => (hz t).continuousAt.comp (x := t) hst.continuousAt)
  have hmc : Continuous (mellin f) :=
    continuous_iff_continuousAt.mpr fun z => ((compact_mellin_data f hf.continuous ha hl hr).1 z).continuousAt
  have hm : Measurable (fun t => (-logDeriv riemannZeta (s t)) * mellin f (s t)) := by
    simp only [logDeriv_apply]
    exact (hd.measurable.div hc.measurable).neg.mul (hmc.comp hst).measurable
  have hv : Integrable (fun t : ℝ => mellin f (s t)) := by
    simpa only [VerticalIntegrable, ofReal_neg, ofReal_div, ofReal_ofNat, ofReal_one, s] using
      compact_mellin_vertical f hf ha hl hr (-1/2)
  have hw : Integrable (fun t : ℝ => |t| * ‖mellin f (s t)‖) := by
    simpa only [ofReal_neg, ofReal_div, ofReal_ofNat, ofReal_one, s] using
      compact_mellin_vertical_abs f hf ha hl hr (-1/2)
  apply (((hv.norm.const_mul 2).add hw).const_mul 1000).mono' hm.aestronglyMeasurable
  refine Eventually.of_forall fun t => ?_
  have hid : s t = (⟨-1/2,t⟩ : ℂ) := by apply Complex.ext <;> norm_num [s]
  have hlog := zeta_logDeriv_left_bound t
  rw [← hid] at hlog
  have hlog' : ‖logDeriv riemannZeta (s t)‖ ≤ 1000*(2+|t|) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 2+|t| by positivity)]
  change ‖(-logDeriv riemannZeta (s t)) * mellin f (s t)‖ ≤
    1000 * (2 * ‖mellin f (s t)‖ + |t| * ‖mellin f (s t)‖)
  rw [norm_mul, norm_neg]
  exact (mul_le_mul_of_nonneg_right hlog' (norm_nonneg _)).trans_eq (by ring)

#print axioms compact_mellin_left
end GoldbachShortInterval