import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PMCentralZeros

noncomputable def axis (t : ℝ) : ℂ := (t : ℂ) * Complex.I
noncomputable def critical (t : ℝ) : ℂ := (1 / 2 : ℂ) + axis t

noncomputable def slope (z : ℂ) (h : ℝ) : ℂ :=
  (Complex.exp (z * (h : ℂ)) - 1) / z

private theorem norm_axis (t : ℝ) : ‖axis t‖ = |t| := by
  simp [axis, Complex.norm_real]

private theorem abs_le_norm_critical (t : ℝ) : |t| ≤ ‖critical t‖ := by
  simpa [critical, axis, Complex.add_im, Complex.mul_im] using
    Complex.abs_im_le_norm (critical t)

private theorem axis_exp_sub_one_le (t h : ℝ) (hh : 0 ≤ h) :
    ‖Complex.exp (axis t * (h : ℂ)) - 1‖ ≤ |t| * h := by
  have harg : axis t * (h : ℂ) = Complex.I * ((t * h : ℝ) : ℂ) := by
    unfold axis
    push_cast
    ring
  rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ 2 * |t * h / 2| := by
      have hb := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := t * h / 2)) (by norm_num : (0 : ℝ) ≤ 2)
      simpa using hb
    _ = _ := by rw [abs_div, abs_mul, abs_of_nonneg hh]; norm_num; ring

private theorem exp_diff_le (t h : ℝ) (hh : 0 ≤ h) (hle : h ≤ 1) :
    ‖Complex.exp (critical t * (h : ℂ)) - Complex.exp (axis t * (h : ℂ))‖ ≤ h := by
  have harg : critical t * (h : ℂ) = ((h / 2 : ℝ) : ℂ) + axis t * (h : ℂ) := by
    unfold critical
    push_cast
    ring
  have haxis : ‖Complex.exp (axis t * (h : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [axis, Complex.mul_re, Complex.mul_im]
  have hhalf : 0 ≤ h / 2 := by positivity
  have hbound : ‖((h / 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hhalf]
    linarith
  calc
    _ = ‖(Complex.exp ((h / 2 : ℝ) : ℂ) - 1) *
        Complex.exp (axis t * (h : ℂ))‖ := by
      rw [harg, Complex.exp_add, sub_mul, one_mul]
    _ ≤ h := by
      rw [norm_mul, haxis, mul_one]
      have hs := Complex.norm_exp_sub_one_le hbound
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hhalf] at hs
      linarith only [hs]

private theorem norm_slope_axis_le (t h : ℝ) (hh : 0 ≤ h) (ht : 0 < |t|) :
    ‖slope (axis t) h‖ ≤ h := by
  rw [slope, norm_div, norm_axis, div_le_iff₀ ht]
  exact (axis_exp_sub_one_le t h hh).trans_eq (mul_comm _ _)

private theorem norm_slope_diff_le (t h : ℝ) (hh : 0 ≤ h) (hle : h ≤ 1)
    (ht : 0 < |t|) : ‖slope (critical t) h - slope (axis t) h‖ ≤ 2 * h / |t| := by
  have hρ : 0 < ‖critical t‖ := ht.trans_le (abs_le_norm_critical t)
  have hz : critical t ≠ 0 := norm_pos_iff.mp hρ
  have hv : axis t ≠ 0 := norm_pos_iff.mp (by rwa [norm_axis])
  have hsmall : ‖axis t - critical t‖ = (1 / 2 : ℝ) := by
    rw [show axis t - critical t = -((1 / 2 : ℝ) : ℂ) by
      unfold critical
      push_cast
      ring]
    simp
  have hsplit : slope (critical t) h - slope (axis t) h =
      (Complex.exp (critical t * (h : ℂ)) - Complex.exp (axis t * (h : ℂ))) / critical t +
      (Complex.exp (axis t * (h : ℂ)) - 1) * (axis t - critical t) / (critical t * axis t) := by
    unfold slope
    field_simp [hz, hv]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div, norm_mul, hsmall, norm_axis]
  calc
    _ ≤ h / ‖critical t‖ + (|t| * h * (1 / 2)) / (‖critical t‖ * |t|) := by
      gcongr
      · exact exp_diff_le t h hh hle
      · exact axis_exp_sub_one_le t h hh
    _ = (3 * h / 2) / ‖critical t‖ := by
      field_simp [ht.ne', hρ.ne']
      ring
    _ ≤ (2 * h) / ‖critical t‖ :=
      div_le_div_of_nonneg_right (by linarith) hρ.le
    _ ≤ (2 * h) / |t| := div_le_div_of_nonneg_left (by positivity) ht (abs_le_norm_critical t)

noncomputable def zeroTerm (u h t : ℝ) : ℂ :=
  Complex.exp (critical t * (u : ℂ)) * slope (critical t) h ^ 2

noncomputable def axisApprox (u h t : ℝ) : ℂ :=
  Complex.exp (critical t * (u : ℂ)) * slope (axis t) h ^ 2

/-- Removing the real part of the zero only inside the smoothing quotient
has an explicit error which decays as the inverse zero height. -/
theorem zeroTerm_sub_axisApprox (u h t : ℝ) (hh : 0 ≤ h) (hle : h ≤ 1)
    (ht : 1 ≤ |t|) :
    ‖zeroTerm u h t - axisApprox u h t‖ ≤ Real.exp (u / 2) * (8 * h ^ 2 / |t|) := by
  have htp : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  let a := slope (critical t) h
  let b := slope (axis t) h
  have hab : ‖a - b‖ ≤ 2 * h / |t| := norm_slope_diff_le t h hh hle htp
  have hb : ‖b‖ ≤ h := norm_slope_axis_le t h hh htp
  have hd : ‖a - b‖ ≤ 2 * h := hab.trans
    (div_le_self (by positivity) ht)
  have ha : ‖a‖ ≤ 3 * h := calc
    _ = ‖(a - b) + b‖ := by rw [sub_add_cancel]
    _ ≤ ‖a - b‖ + ‖b‖ := norm_add_le _ _
    _ ≤ _ := by linarith
  have hs : ‖a + b‖ ≤ 4 * h := (norm_add_le _ _).trans (by linarith)
  have hΦ : ‖Complex.exp (critical t * (u : ℂ))‖ = Real.exp (u / 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp [critical, axis, Complex.mul_re, Complex.mul_im, Complex.add_re]
    ring
  change ‖Complex.exp (critical t * (u : ℂ)) * a ^ 2 -
    Complex.exp (critical t * (u : ℂ)) * b ^ 2‖ ≤ _
  rw [← mul_sub, sq_sub_sq, norm_mul, norm_mul, hΦ]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  calc
    _ ≤ (4 * h) * (2 * h / |t|) :=
      mul_le_mul hs hab (norm_nonneg _) (by positivity)
    _ = _ := by ring

end PMCentralZeros

#print axioms PMCentralZeros.zeroTerm_sub_axisApprox

namespace PMCentralZeros

private theorem axis_slope_phase (t h : ℝ) (ht : t ≠ 0) :
    slope (axis t) h = Complex.exp (axis (t * h / 2)) *
      ((2 * Real.sin (t * h / 2) / t : ℝ) : ℂ) := by
  let x := t * h / 2
  have haxis : axis t * (h : ℂ) = axis x + axis x := by
    dsimp [axis, x]
    push_cast
    ring
  have hneg : axis x + axis (-x) = 0 := by
    unfold axis
    push_cast
    ring
  have hsin : Complex.exp (axis x) - Complex.exp (axis (-x)) =
      ((2 * Real.sin x : ℝ) : ℂ) * Complex.I := by
    simp only [axis, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hExp : Complex.exp (axis t * (h : ℂ)) - 1 =
      Complex.exp (axis x) * (((2 * Real.sin x : ℝ) : ℂ) * Complex.I) := by
    rw [← hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add, hneg, Complex.exp_zero, haxis]
  rw [slope, hExp]
  change _ = Complex.exp (axis x) * ((2 * Real.sin x / t : ℝ) : ℂ)
  unfold axis at *
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  push_cast
  field_simp [htC, Complex.I_ne_zero]

/-- The main term is a nonnegative squared sine weight times a cosine with
the centered phase. -/
theorem axisApprox_re (u h t : ℝ) (ht : t ≠ 0) :
    (axisApprox u h t).re =
      (Real.exp (u / 2) * Real.cos (t * (u + h))) *
        (2 * Real.sin (t * h / 2) / t) ^ 2 := by
  have hExp : Complex.exp (axis (t * h / 2)) ^ 2 = Complex.exp (axis (t * h)) := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    unfold axis
    push_cast
    ring
  have hRe : (critical t * (u : ℂ) + axis (t * h)).re = u / 2 := by
    simp [critical, axis, Complex.add_re, Complex.mul_re, Complex.mul_im]
    ring
  have hIm : (critical t * (u : ℂ) + axis (t * h)).im = t * (u + h) := by
    simp [critical, axis, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [axisApprox, axis_slope_phase t h ht, mul_pow, hExp, ← mul_assoc, ← Complex.exp_add,
    Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.exp_re, hRe, hIm]

/-- For a finite collection of zeros above height L, the error in replacing
the exact real sum by the centered cosine sum is controlled by their total
multiplicity. -/
theorem finite_weighted_phase_error {ι : Type*} (S : Finset ι) (t w : ι → ℝ)
    (u h L : ℝ) (hh : 0 ≤ h) (hle : h ≤ 1) (hL : 1 ≤ L)
    (hheight : ∀ i ∈ S, L ≤ |t i|) (hweight : ∀ i ∈ S, 0 ≤ w i) :
    |(∑ i ∈ S, w i * (zeroTerm u h (t i)).re) -
      (∑ i ∈ S, w i * ((Real.exp (u / 2) * Real.cos (t i * (u + h))) *
        (2 * Real.sin (t i * h / 2) / t i) ^ 2))| ≤
      (Real.exp (u / 2) * (8 * h ^ 2 / L)) * (∑ i ∈ S, w i) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have ht0 (i : ι) (hi : i ∈ S) : t i ≠ 0 :=
    abs_pos.mp (hLp.trans_le (hheight i hi))
  have hterm (i : ι) (hi : i ∈ S) :
      |(zeroTerm u h (t i)).re - (axisApprox u h (t i)).re| ≤
      Real.exp (u / 2) * (8 * h ^ 2 / L) := calc
    _ ≤ ‖zeroTerm u h (t i) - axisApprox u h (t i)‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    _ ≤ _ := (zeroTerm_sub_axisApprox u h (t i) hh hle (hL.trans (hheight i hi))).trans
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) hLp (hheight i hi)) (Real.exp_nonneg _))
  have heq : (∑ i ∈ S, w i * ((Real.exp (u / 2) * Real.cos (t i * (u + h))) *
      (2 * Real.sin (t i * h / 2) / t i) ^ 2)) =
      ∑ i ∈ S, w i * (axisApprox u h (t i)).re :=
    Finset.sum_congr rfl (fun i hi => congrArg (fun x : ℝ => w i * x) (axisApprox_re u h (t i) (ht0 i hi)).symm)
  rw [heq, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, |w i * (zeroTerm u h (t i)).re - w i * (axisApprox u h (t i)).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, (Real.exp (u / 2) * (8 * h ^ 2 / L)) * w i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_sub, abs_mul, abs_of_nonneg (hweight i hi), mul_comm (_ * _) (w i)]
      exact mul_le_mul_of_nonneg_left (hterm i hi) (hweight i hi)
    _ = _ := (Finset.mul_sum _ _ _).symm

end PMCentralZeros

#print axioms PMCentralZeros.axisApprox_re
#print axioms PMCentralZeros.finite_weighted_phase_error

namespace PMCentralZeros

def InBand (lo hi : ℝ) (ρ : ℂ) : Prop :=
  riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 ∧ lo < |ρ.im| ∧ |ρ.im| ≤ hi

noncomputable def multiplicity (ρ : ℂ) : ℝ :=
  ((analyticOrderAt riemannZeta ρ).toNat : ℝ)

noncomputable def actualBand (u h lo hi : ℝ) : ℝ := by
  classical
  exact (∑ᶠ ρ : ℂ, if InBand lo hi ρ then
    ((analyticOrderAt riemannZeta ρ).toNat : ℂ) * Complex.exp (ρ * (u : ℂ)) *
      ((Complex.exp (ρ * (h : ℂ)) - 1) / ρ) ^ 2 else 0).re

noncomputable def cosineBand (S : Finset ℂ) (u h : ℝ) : ℝ :=
  ∑ ρ ∈ S, multiplicity ρ *
    ((Real.exp (u / 2) * Real.cos (ρ.im * (u + h))) *
      (2 * Real.sin (ρ.im * h / 2) / ρ.im) ^ 2)

theorem band_phase_error (u h lo hi : ℝ) (S : Finset ℂ)
    (hS : ∀ ρ : ℂ, ρ ∈ S ↔ InBand lo hi ρ)
    (hh : 0 ≤ h) (hle : h ≤ 1) (hlo : 1 ≤ lo) :
    |actualBand u h lo hi - cosineBand S u h| ≤
      (Real.exp (u / 2) * (8 * h ^ 2 / lo)) * (∑ ρ ∈ S, multiplicity ρ) := by
  classical
  let exactTerm : ℂ → ℂ := fun ρ => if InBand lo hi ρ then
    ((analyticOrderAt riemannZeta ρ).toNat : ℂ) * Complex.exp (ρ * (u : ℂ)) *
      ((Complex.exp (ρ * (h : ℂ)) - 1) / ρ) ^ 2 else 0
  have hSupp : Function.support exactTerm ⊆ (S : Set ℂ) := by
    intro ρ hρ
    change ρ ∈ S
    by_contra hs
    exact hρ (ite_eq_right (fun h => hs ((hS ρ).mpr h)))
  have hExact : actualBand u h lo hi = ∑ ρ ∈ S, multiplicity ρ * (zeroTerm u h ρ.im).re := by
    change (∑ᶠ ρ, exactTerm ρ).re = _
    rw [finsum_eq_sum_of_support_subset _ hSupp, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hBand := (hS ρ).mp hρ
    have hρC : ρ = critical ρ.im := by
      apply Complex.ext
      · simpa [critical, axis, Complex.add_re, Complex.mul_re, Complex.mul_im] using hBand.2.1
      · simp [critical, axis, Complex.add_im, Complex.mul_im]
    rw [show exactTerm ρ = ((analyticOrderAt riemannZeta ρ).toNat : ℂ) * zeroTerm u h ρ.im by
      dsimp only [exactTerm]
      rw [ite_eq_left hBand, zeroTerm, slope, ← hρC]
      ac_rfl]
    simp [Complex.mul_re, multiplicity]
  rw [hExact]
  exact finite_weighted_phase_error S Complex.im multiplicity u h lo hh hle hlo
    (fun ρ hρ => ((hS ρ).mp hρ).2.2.1.le) (fun ρ _ => by unfold multiplicity; positivity)

end PMCentralZeros

#print axioms PMCentralZeros.band_phase_error

namespace PMCentralZeros

theorem inBand_finite (lo hi : ℝ) : {ρ : ℂ | InBand lo hi ρ}.Finite := by
  have hContinuous : Continuous critical := by
    unfold critical axis
    fun_prop
  have hCompact : IsCompact (critical '' Set.Icc (-hi) hi) :=
    isCompact_Icc.image hContinuous
  apply hCompact.inter_riemannZetaZeros_finite.subset
  intro ρ hρ
  change InBand lo hi ρ at hρ
  refine ⟨⟨ρ.im, abs_le.mp hρ.2.2.2, ?_⟩, mem_riemannZetaZeros.mpr hρ.1⟩
  apply Complex.ext
  · simpa [critical, axis, Complex.add_re, Complex.mul_re, Complex.mul_im] using hρ.2.1.symm
  · simp [critical, axis, Complex.add_im, Complex.mul_im]

noncomputable def bandFinset (lo hi : ℝ) : Finset ℂ := (inBand_finite lo hi).toFinset

theorem mem_bandFinset (lo hi : ℝ) (ρ : ℂ) :
    ρ ∈ bandFinset lo hi ↔ InBand lo hi ρ :=
  (inBand_finite lo hi).mem_toFinset

/-- At the frozen n-dependent smoothing scale, all zeros in the band are
included in the finite comparison and the error is at most 8/(n lo) times
their total multiplicity. -/
theorem central_scale_phase_error (n : ℕ) (lo hi : ℝ) (hn : 1 ≤ n) (hlo : 1 ≤ lo)
    (hSmall : let h := Real.log (1 + 1 / (n : ℝ)); 0 ≤ h ∧ h ≤ 1 / (n : ℝ)) :
    let u := Real.log ((n : ℝ) ^ 2)
    let h := Real.log (1 + 1 / (n : ℝ))
    |actualBand u h lo hi - cosineBand (bandFinset lo hi) u h| ≤
      (8 / ((n : ℝ) * lo)) * (∑ ρ ∈ bandFinset lo hi, multiplicity ρ) := by
  let u := Real.log ((n : ℝ) ^ 2)
  let h := Real.log (1 + 1 / (n : ℝ))
  have hh : 0 ≤ h := hSmall.1
  have hhle : h ≤ 1 / (n : ℝ) := hSmall.2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hlop : 0 < lo := lt_of_lt_of_le zero_lt_one hlo
  have hle : h ≤ 1 := hhle.trans (by simpa using one_div_le_one_div_of_le zero_lt_one hn1)
  have hLog : u / 2 = Real.log (n : ℝ) := by
    unfold u
    rw [Real.log_pow]
    push_cast
    ring
  have hCoeff : Real.exp (u / 2) * (8 * h ^ 2 / lo) ≤ 8 / ((n : ℝ) * lo) := by
    rw [hLog, Real.exp_log hnp]
    calc
      _ ≤ (n : ℝ) * (8 * (1 / (n : ℝ)) ^ 2 / lo) := by gcongr
      _ = _ := by
        field_simp [hnp.ne', hlop.ne']
  exact (band_phase_error u h lo hi (bandFinset lo hi) (mem_bandFinset lo hi) hh hle hlo).trans
    (mul_le_mul_of_nonneg_right hCoeff (Finset.sum_nonneg (fun ρ _ => by
      unfold multiplicity
      positivity)))

end PMCentralZeros

#print axioms PMCentralZeros.inBand_finite
#print axioms PMCentralZeros.central_scale_phase_error

namespace PMCentralZeros

open Filter

/-- A zero-count upper bound of order n log n makes the phase replacement
error arbitrarily small. This leaves a bound on the signed cosine sum. -/
theorem multiplicity_error_eventually_small (C ε : ℝ) (_hC : 0 ≤ C) (hε : 0 < ε)
    (hCount : ∀ᶠ n : ℕ in atTop,
      let lo := (n : ℝ) / (Real.log n) ^ 2
      (∑ ρ ∈ bandFinset lo n, multiplicity ρ) ≤ C * n * Real.log n) :
    ∀ᶠ n : ℕ in atTop,
      let lo := (n : ℝ) / (Real.log n) ^ 2
      1 ≤ lo ∧ (8 / ((n : ℝ) * lo)) * (∑ ρ ∈ bandFinset lo n, multiplicity ρ) ≤ ε := by
  have hPow (k : ℕ) : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ k / (n : ℝ)) atTop (nhds 0) := by
    have hr : Tendsto (fun x : ℝ => Real.log x ^ k / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
    exact hr.comp tendsto_natCast_atTop_atTop
  have hTwo : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ^ 2 / (n : ℝ) < 1 :=
    (hPow 2).eventually (gt_mem_nhds zero_lt_one)
  have hcs : Tendsto (fun n : ℕ => (8 * C) * (Real.log (n : ℝ) ^ 3 / (n : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := 8 * C)).mul (hPow 3))
  have hThree : ∀ᶠ n : ℕ in atTop, (8 * C) * (Real.log (n : ℝ) ^ 3 / (n : ℝ)) < ε :=
    hcs.eventually (gt_mem_nhds hε)
  filter_upwards [hCount, hTwo, hThree, eventually_ge_atTop (3 : ℕ)] with n hc htwo hthree hn
  let lo := (n : ℝ) / (Real.log n) ^ 2
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnp : 0 < (n : ℝ) := zero_lt_one.trans hnR
  have hLog : 0 < Real.log n := Real.log_pos hnR
  have hlo : 1 ≤ lo :=
    (le_div_iff₀ (pow_pos hLog 2)).mpr
      (by simpa using ((div_lt_iff₀ hnp).mp htwo).le)
  have hlop : 0 < lo := zero_lt_one.trans_le hlo
  refine ⟨hlo, ?_⟩
  calc
    _ ≤ (8 / ((n : ℝ) * lo)) * (C * n * Real.log n) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (8 * C) * (Real.log (n : ℝ) ^ 3 / (n : ℝ)) := by
      dsimp [lo]
      field_simp [hnp.ne', hLog.ne']
    _ ≤ ε := hthree.le

end PMCentralZeros

#print axioms PMCentralZeros.multiplicity_error_eventually_small

namespace PMCentralZeros

open scoped Classical in
/-- A signed upper bound on all weight-level sums controls the weighted sum. -/
theorem weightedSum_le_of_weightLevels {ι : Type*} (S : Finset ι) (value : ι → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (weight : ι → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hweight : ∀ i ∈ S, 0 ≤ weight i ∧ weight i ≤ W)
    (hLevels : ∀ r : ℝ, (∑ i ∈ S.filter (fun i => r ≤ weight i), value i) ≤ B) :
    ∑ i ∈ S, weight i * value i ≤ W * B := by
  revert weight W hW hweight hLevels
  refine Finset.strongInductionOn S ?_
  intro P ih weight W hW hweight hLevels
  rcases P.eq_empty_or_nonempty with hEmpty | hNonempty
  · simp [hEmpty, mul_nonneg hW hB]
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image P weight hNonempty
  let m := weight a
  let R := P.filter (fun i => m < weight i)
  have hsub : R ⊂ P := Finset.filter_ssubset.mpr ⟨a, ha, lt_irrefl _⟩
  have hm : 0 ≤ m := (hweight a ha).1
  have hmW : m ≤ W := (hweight a ha).2
  have hRestWeight (i : ι) (hi : i ∈ R) : 0 ≤ weight i - m ∧ weight i - m ≤ W - m := by
    obtain ⟨hiP, him⟩ := Finset.mem_filter.mp hi
    exact ⟨sub_nonneg.mpr him.le, sub_le_sub_right (hweight i hiP).2 _⟩
  have hAll : (∑ i ∈ P, value i) ≤ B := by
    have hEq : P.filter (fun i => m ≤ weight i) = P :=
      Finset.filter_true_of_mem (fun i hi => hmin i hi)
    simpa only [hEq] using hLevels m
  have hRestLevels (r : ℝ) : (∑ i ∈ R.filter (fun i => r ≤ weight i - m), value i) ≤ B := by
    rcases le_or_gt r 0 with hr | hr
    · rcases R.eq_empty_or_nonempty with hEmpty | hR
      · simp [hEmpty, hB]
      obtain ⟨b, hb, hbMin⟩ := Finset.exists_min_image R weight hR
      have hbm : m < weight b := (Finset.mem_filter.mp hb).2
      have hEq : R.filter (fun i => r ≤ weight i - m) =
          P.filter (fun i => weight b ≤ weight i) := by
        ext i
        constructor
        · intro hi
          have hiR := (Finset.mem_filter.mp hi).1
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiR).1, hbMin i hiR⟩
        · intro hi
          obtain ⟨hiP, hiB⟩ := Finset.mem_filter.mp hi
          have hiR : i ∈ R := Finset.mem_filter.mpr ⟨hiP, hbm.trans_le hiB⟩
          exact Finset.mem_filter.mpr ⟨hiR, hr.trans (hRestWeight i hiR).1⟩
      rw [hEq]
      exact hLevels (weight b)
    · have hEq : R.filter (fun i => r ≤ weight i - m) =
          P.filter (fun i => r + m ≤ weight i) := by
        ext i
        simp only [R, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hi, _⟩, h⟩
          exact ⟨hi, by linarith⟩
        · rintro ⟨hi, h⟩
          exact ⟨⟨hi, by linarith⟩, by linarith⟩
      rw [hEq]
      exact hLevels (r + m)
  have hWeightedRest := ih R hsub (fun i => weight i - m) (W - m)
    (sub_nonneg.mpr hmW) hRestWeight hRestLevels
  have hCut : (∑ i ∈ R, (weight i - m) * value i) =
      ∑ i ∈ P, (weight i - m) * value i := by
    rw [show R = P.filter (fun i => m < weight i) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : m < weight i
    · rw [ite_eq_left h]
    · have he : weight i = m := (le_of_not_gt h).antisymm (hmin i hi)
      rw [ite_eq_right h, he, sub_self, zero_mul]
  calc
    _ = (∑ i ∈ R, (weight i - m) * value i) + m * (∑ i ∈ P, value i) := by
      rw [hCut, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ (W - m) * B + m * B :=
      by linarith only [hWeightedRest, mul_le_mul_of_nonneg_left hAll hm]
    _ = _ := by ring

open scoped Classical in
/-- An upper bound for height prefixes also bounds every upper weight level
when the weight is nonincreasing with height. -/
theorem weightedSum_le_of_heightPrefixes {ι : Type*} (S : Finset ι) (value height weight : ι → ℝ)
    (B W : ℝ) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hweight : ∀ i ∈ S, 0 ≤ weight i ∧ weight i ≤ W)
    (hanti : ∀ i ∈ S, ∀ j ∈ S, height i ≤ height j → weight j ≤ weight i)
    (hPrefix : ∀ r : ℝ, (∑ i ∈ S.filter (fun i => height i ≤ r), value i) ≤ B) :
    ∑ i ∈ S, weight i * value i ≤ W * B := by
  apply weightedSum_le_of_weightLevels S value B hB weight W hW hweight
  intro r
  let T := S.filter (fun i => r ≤ weight i)
  rcases T.eq_empty_or_nonempty with hEmpty | hNonempty
  · simpa only [show S.filter (fun i => r ≤ weight i) = T from rfl,
      hEmpty, Finset.sum_empty] using hB
  obtain ⟨b, hb, hbMax⟩ := Finset.exists_max_image T height hNonempty
  obtain ⟨hbS, hbr⟩ := Finset.mem_filter.mp hb
  have hEq : T = S.filter (fun i => height i ≤ height b) := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hbMax i hi⟩
    · intro hi
      obtain ⟨hiS, hiH⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hiS, hbr.trans (hanti i hiS b hbS hiH)⟩
  change (∑ i ∈ T, value i) ≤ B
  rw [hEq]
  exact hPrefix (height b)

private theorem sin_div_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.pi) :
    Real.sin y / y ≤ Real.sin x / x := by
  have hyp : 0 < y := hx.trans_le hxy
  have ht : 0 ≤ x / y := div_nonneg hx.le hyp.le
  have ht1 : x / y ≤ 1 := (div_le_one hyp).mpr hxy
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show y ∈ Set.Icc 0 Real.pi from ⟨hyp.le, hy⟩)
    (show 0 ≤ 1 - x / y from sub_nonneg.mpr ht1) ht
    (show 1 - x / y + x / y = 1 from sub_add_cancel _ _)
  have hMul : (x / y) * Real.sin y ≤ Real.sin x := by
    simpa [smul_eq_mul, div_mul_cancel₀ _ hyp.ne'] using hc
  apply (div_le_div_iff₀ hyp hx).mpr
  have hs : ((x / y) * Real.sin y) * y ≤ Real.sin x * y :=
    mul_le_mul_of_nonneg_right hMul hyp.le
  rw [show (x / y) * Real.sin y * y = Real.sin y * x by field_simp [hyp.ne']] at hs
  exact hs

noncomputable def phaseWeight (h t : ℝ) : ℝ := (2 * Real.sin (t * h / 2) / t) ^ 2

private theorem phaseWeight_abs (h t : ℝ) : phaseWeight h |t| = phaseWeight h t := by
  rcases le_or_gt 0 t with hp | hn
  · rw [abs_of_nonneg hp]
  · unfold phaseWeight
    rw [abs_of_neg hn, show -t * h / 2 = -(t * h / 2) by ring, Real.sin_neg, mul_neg,
      neg_div_neg_eq]

private theorem phaseWeight_le (h t : ℝ) (hh : 0 ≤ h) (ht : t ≠ 0) :
    phaseWeight h t ≤ h ^ 2 := by
  have hAbs : |2 * Real.sin (t * h / 2) / t| ≤ h := by
    rw [abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num, div_le_iff₀ (abs_pos.mpr ht)]
    have hSin := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := t * h / 2))
      (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ ≤ 2 * |t * h / 2| := hSin
      _ = _ := by rw [abs_div, abs_mul, abs_of_nonneg hh]; norm_num; ring
  simpa only [phaseWeight, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2

private theorem phaseWeight_antitone_pos (h x y : ℝ) (hh : 0 < h) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y * h / 2 ≤ Real.pi) :
    phaseWeight h y ≤ phaseWeight h x := by
  have hyp : 0 < y := hx.trans_le hxy
  have hxh : 0 < x * h / 2 := by positivity
  have hxyh : x * h / 2 ≤ y * h / 2 := by gcongr
  have hs := sin_div_antitone hxh hxyh hy
  have hRewrite (t : ℝ) (ht : 0 < t) :
      2 * Real.sin (t * h / 2) / t = h * (Real.sin (t * h / 2) / (t * h / 2)) := by
    field_simp [ht.ne', hh.ne']
  unfold phaseWeight
  rw [hRewrite x hx, hRewrite y hyp]
  apply pow_le_pow_left₀ ?_ (mul_le_mul_of_nonneg_left hs hh.le) 2
  have hyh : 0 < y * h / 2 := by positivity
  exact mul_nonneg hh.le (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hyh.le hy) hyh.le)

noncomputable def signedPrefix (S : Finset ℂ) (u h H : ℝ) : ℝ := by
  classical
  exact ∑ ρ ∈ S.filter (fun ρ => |ρ.im| ≤ H), multiplicity ρ * Real.cos (ρ.im * (u + h))

/-- The smoothed cosine sum needs only an upper bound on signed, unweighted
height-cutoff sums. Each weight is at most h². -/
theorem cosineBand_le_of_prefix (S : Finset ℂ) (u h B : ℝ) (hh : 0 < h) (hB : 0 ≤ B)
    (hIm : ∀ ρ ∈ S, 0 < |ρ.im| ∧ |ρ.im| * h / 2 ≤ Real.pi)
    (hPrefix : ∀ H : ℝ, signedPrefix S u h H ≤ B) :
    cosineBand S u h ≤ Real.exp (u / 2) * (h ^ 2 * B) := by
  classical
  let v (ρ : ℂ) := multiplicity ρ * Real.cos (ρ.im * (u + h))
  have hWeighted : (∑ ρ ∈ S, phaseWeight h ρ.im * v ρ) ≤ h ^ 2 * B := by
    apply weightedSum_le_of_heightPrefixes S v (fun ρ => |ρ.im|) (fun ρ => phaseWeight h ρ.im)
      B (h ^ 2) hB (sq_nonneg h)
    · intro ρ hρ
      exact ⟨sq_nonneg _, phaseWeight_le h ρ.im hh.le (abs_pos.mp (hIm ρ hρ).1)⟩
    · intro a ha b hb hab
      rw [← phaseWeight_abs h a.im, ← phaseWeight_abs h b.im]
      exact phaseWeight_antitone_pos h |a.im| |b.im| hh (hIm a ha).1 hab (hIm b hb).2
    · exact hPrefix
  have hEq : cosineBand S u h = Real.exp (u / 2) * (∑ ρ ∈ S, phaseWeight h ρ.im * v ρ) := by
    unfold cosineBand
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun ρ _ => by dsimp [phaseWeight, v]; ring)
  rw [hEq]
  exact mul_le_mul_of_nonneg_left hWeighted (Real.exp_nonneg _)

end PMCentralZeros

#print axioms PMCentralZeros.weightedSum_le_of_heightPrefixes
#print axioms PMCentralZeros.cosineBand_le_of_prefix

namespace PMCentralZeros

/-- A linear upper bound for all signed prefixes at the central scale gives
the same constant as an upper bound for the smoothed band. -/
theorem central_cosine_le_of_prefix (n : ℕ) (lo D : ℝ) (hn : 1 ≤ n)
    (hlo : 1 ≤ lo) (hD : 0 ≤ D)
    (hGap : let h := Real.log (1 + 1 / (n : ℝ)); 0 < h ∧ h ≤ 1 / (n : ℝ))
    (hPrefixes : let u := Real.log ((n : ℝ) ^ 2)
      let h := Real.log (1 + 1 / (n : ℝ))
      ∀ H : ℝ, signedPrefix (bandFinset lo n) u h H ≤ D * (n : ℝ)) :
    let u := Real.log ((n : ℝ) ^ 2)
    let h := Real.log (1 + 1 / (n : ℝ))
    cosineBand (bandFinset lo n) u h ≤ D := by
  let u := Real.log ((n : ℝ) ^ 2)
  let h := Real.log (1 + 1 / (n : ℝ))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < h := hGap.1
  have hhMax : h ≤ 1 / (n : ℝ) := hGap.2
  have hHeights (ρ : ℂ) (hρ : ρ ∈ bandFinset lo n) :
      0 < |ρ.im| ∧ |ρ.im| * h / 2 ≤ Real.pi := by
    have hBand := (mem_bandFinset lo n ρ).mp hρ
    constructor
    · exact (zero_lt_one.trans_le hlo).trans hBand.2.2.1
    · calc
        _ ≤ (n : ℝ) * (1 / (n : ℝ)) / 2 := by
          gcongr
          exact hBand.2.2.2
        _ = 1 / 2 := by field_simp [hnR.ne']
        _ ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hWeighted := cosineBand_le_of_prefix (bandFinset lo n) u h (D * (n : ℝ)) hh
    (mul_nonneg hD hnR.le) hHeights hPrefixes
  have hE : Real.exp (u / 2) = (n : ℝ) := by
    have hu : u / 2 = Real.log (n : ℝ) := by
      unfold u
      rw [Real.log_pow]
      push_cast
      ring
    rw [hu, Real.exp_log hnR]
  change cosineBand (bandFinset lo n) u h ≤ D
  calc
    _ ≤ Real.exp (u / 2) * (h ^ 2 * (D * (n : ℝ))) := hWeighted
    _ ≤ (n : ℝ) * ((1 / (n : ℝ)) ^ 2 * (D * (n : ℝ))) := by
      rw [hE]
      gcongr
    _ = _ := by field_simp [hnR.ne']

end PMCentralZeros

#print axioms PMCentralZeros.central_cosine_le_of_prefix

namespace PMCentralZeros

noncomputable def rawCosineSum (x H : ℝ) : ℝ :=
  ∑ ρ ∈ bandFinset 0 H, multiplicity ρ * Real.cos (ρ.im * Real.log x)

theorem centered_phase_at_integer (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n : ℝ) ^ 2) + Real.log (1 + 1 / (n : ℝ)) =
      Real.log ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < 1 + 1 / (n : ℝ) := by positivity
  rw [← Real.log_mul (pow_pos hn0 2).ne' hs.ne']
  congr 1
  field_simp [hn0.ne']

theorem central_cutoff_eq_zero_of_le (lo hi H u h : ℝ) (hH : min H hi ≤ lo) :
    signedPrefix (bandFinset lo hi) u h H = 0 := by
  classical
  have he : (bandFinset lo hi).filter (fun ρ => |ρ.im| ≤ H) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro ρ hρ
    obtain ⟨hBand, hUp⟩ := Finset.mem_filter.mp hρ
    have hb := (mem_bandFinset lo hi ρ).mp hBand
    exact (not_lt_of_ge ((le_min hUp hb.2.2.2).trans hH)) hb.2.2.1
  simp only [signedPrefix, he, Finset.sum_empty]

/-- The signed cutoff is the difference of ordinary sharp zero sums, at the
exact phase x = n(n+1). -/
theorem central_cutoff_eq_raw_difference (n : ℕ) (hn : 1 ≤ n)
    (lo hi H : ℝ) (hlo : 0 ≤ lo) (hUpper : lo ≤ min H hi) :
    signedPrefix (bandFinset lo hi) (Real.log ((n : ℝ) ^ 2))
        (Real.log (1 + 1 / (n : ℝ))) H =
      rawCosineSum ((n : ℝ) * ((n : ℝ) + 1)) (min H hi) -
        rawCosineSum ((n : ℝ) * ((n : ℝ) + 1)) lo := by
  classical
  have hSets : (bandFinset lo hi).filter (fun ρ => |ρ.im| ≤ H) =
      bandFinset 0 (min H hi) \ bandFinset 0 lo := by
    ext ρ
    rw [Finset.mem_filter, Finset.mem_sdiff, mem_bandFinset, mem_bandFinset, mem_bandFinset]
    simp only [InBand, le_min_iff]
    constructor
    · rintro ⟨⟨hz, hr, hLow, hHi⟩, hH⟩
      exact ⟨⟨hz, hr, hlo.trans_lt hLow, hH, hHi⟩,
        fun hOld => (not_lt_of_ge hOld.2.2.2) hLow⟩
    · rintro ⟨⟨hz, hr, hpos, hH, hHi⟩, hOld⟩
      have hLow : lo < |ρ.im| := lt_of_not_ge (fun hle => hOld ⟨hz, hr, hpos, hle⟩)
      exact ⟨⟨hz, hr, hLow, hHi⟩, hH⟩
  have hSub : bandFinset 0 lo ⊆ bandFinset 0 (min H hi) := by
    intro ρ hρ
    obtain ⟨hz, hr, hpos, hHi⟩ := (mem_bandFinset 0 lo ρ).mp hρ
    exact (mem_bandFinset 0 (min H hi) ρ).mpr ⟨hz, hr, hpos, hHi.trans hUpper⟩
  unfold signedPrefix rawCosineSum
  rw [centered_phase_at_integer n hn, hSets]
  exact eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hSub)

end PMCentralZeros

#print axioms PMCentralZeros.central_cutoff_eq_raw_difference

namespace PMCentralZeros

/-- The centered integer contributes no von Mangoldt term. -/
theorem centered_integer_vonMangoldt_eq_zero (n : ℕ) (hn : 2 ≤ n) :
    ArithmeticFunction.vonMangoldt (n * (n + 1)) = 0 := by
  apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
  intro hp
  have hc : n.Coprime (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hdiv := (hc.isPrimePow_dvd_mul hp).mp (dvd_refl (n * (n + 1)))
  rcases hdiv with h | h
  · have hle := Nat.le_of_dvd (show 0 < n by omega) h
    have hlt := Nat.mul_lt_mul_of_pos_left (show 1 < n + 1 by omega) (show 0 < n by omega)
    rw [Nat.mul_one] at hlt
    exact (not_lt_of_ge hle) hlt
  · have hle := Nat.le_of_dvd (show 0 < n + 1 by omega) h
    have hlt := Nat.mul_lt_mul_of_pos_right (show 1 < n by omega) (show 0 < n + 1 by omega)
    rw [Nat.one_mul] at hlt
    exact (not_lt_of_ge hle) hlt

end PMCentralZeros

#print axioms PMCentralZeros.centered_integer_vonMangoldt_eq_zero
