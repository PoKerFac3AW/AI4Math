-- Adapted from goldbach-proofs/lean/Conjectures/Goldbach/RhShortIntervalLarge.lean
-- via BlueRHBase.smoothed_lseries_perron. See accompanying Apache 2.0 LICENSE.
-- Change: any smooth complex compact test supported away from zero.
import BlueMellinVertical
open Complex Filter Set MeasureTheory ArithmeticFunction
open scoped Topology ContDiff
namespace GoldbachShortInterval

theorem compact_mellin_right (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (ha : 0 < a) (hl : ∀ x < a, f x = 0) (hr : ∀ x > b, f x = 0) :
    Integrable (fun t : ℝ => (-logDeriv riemannZeta (2+t*I)) * mellin f (2+t*I)) ∧
    (1/(2*Real.pi) : ℝ) • (∫ t : ℝ, (-logDeriv riemannZeta (2+t*I)) * mellin f (2+t*I)) =
    ∑' n : ℕ, (vonMangoldt n : ℂ) * f n := by
  let c (n : ℕ) := (vonMangoldt n : ℂ)
  have hc : LSeriesSummable c 2 := LSeriesSummable_vonMangoldt (by norm_num)
  have hc₀ : c 0 = 0 := by simp [c]
  let s (t : ℝ) : ℂ := 2+t*I
  have hsr (t : ℝ) : (s t).re = 2 := by simp [s]
  have ht (t : ℝ) : 1 < (s t).re := by rw [hsr]; norm_num
  have he (t : ℝ) : LSeries c (s t) = -logDeriv riemannZeta (s t) := by
    rw [logDeriv_apply, ← neg_div]
    exact LSeries_vonMangoldt_eq_deriv_riemannZeta_div (ht t)
  have hv : Integrable (fun t : ℝ => mellin f (s t)) := by
    simpa only [VerticalIntegrable, ofReal_ofNat, s] using compact_mellin_vertical f hf ha hl hr 2
  have hmc : Continuous (mellin f) :=
    continuous_iff_continuousAt.mpr fun z => ((compact_mellin_data f hf.continuous ha hl hr).1 z).continuousAt
  let F (n : ℕ) (t : ℝ) := mellin f (s t) * LSeries.term c (s t) n
  have hnorm (n : ℕ) (t : ℝ) : ‖F n t‖ = ‖LSeries.term c 2 n‖ * ‖mellin f (s t)‖ := by
    simp only [F, norm_mul, LSeries.norm_term_eq, hsr, re_ofNat]
    ring
  have hi (n : ℕ) : Integrable (F n) := by
    have hm : Measurable (F n) := by
      simp only [F,s,LSeries.term_def₀ hc₀]
      fun_prop
    apply (hv.norm.const_mul ‖LSeries.term c 2 n‖).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun t => (hnorm n t).le
  have hs : Summable (fun n => ∫ t : ℝ, ‖F n t‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact hc.norm.mul_right _
  have hsum (t : ℝ) : (∑' n, F n t) = (-logDeriv riemannZeta (s t)) * mellin f (s t) := by
    rw [show (∑' n, F n t) = _ from tsum_mul_left]
    change mellin f (s t) * LSeries c (s t) = _
    rw [he, mul_comm]
  constructor
  · have hcont : Continuous (fun t => (-logDeriv riemannZeta (s t)) * mellin f (s t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hn : s t ≠ 1 := by intro e; have h := ht t; simp [e] at h
      have hz := analyticOn_riemannZeta (s t) hn
      have hd := (hz.deriv.div hz (riemannZeta_ne_zero_of_one_le_re (ht t).le)).neg
      have hst : Continuous s := by unfold s; fun_prop
      exact (hd.continuousAt.comp hst.continuousAt).mul (hmc.comp hst).continuousAt
    apply (hv.norm.const_mul (∑' n, ‖LSeries.term c 2 n‖)).mono' hcont.aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    change ‖(-logDeriv riemannZeta (s t)) * mellin f (s t)‖ ≤ _ * ‖mellin f (s t)‖
    rw [← hsum, ← tsum_mul_right]
    apply le_trans (norm_tsum_le_tsum_norm _)
    · simp_rw [hnorm]; exact le_rfl
    · simp_rw [hnorm]; exact hc.norm.mul_right _
  · have hsingle (n : ℕ) : (1/(2*Real.pi) : ℝ) • (∫ t : ℝ, F n t) = c n * f n := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [F, hc₀, LSeries.term_def₀ hc₀]
      have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hfun (t : ℝ) : F n t =
          c n * (((n : ℝ) : ℂ) ^ (-s t) * mellin f (s t)) := by
        simp only [F, LSeries.term_def₀ hc₀, ofReal_natCast]
        ring
      rw [← compact_mellin_smooth_inv f hf ha hl hr 2 hpos]
      unfold mellinInv
      simp_rw [hfun]
      rw [integral_const_mul, mul_smul_comm]
      norm_num [s, smul_eq_mul]
    have hsm := (hasSum_integral_of_summable_integral_norm hi hs).const_smul (1/(2*Real.pi) : ℝ)
    simp_rw [hsingle, hsum] at hsm
    exact hsm.tsum_eq.symm

#print axioms compact_mellin_right
end GoldbachShortInterval