import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PMCentralSmoothing

open scoped Classical in
noncomputable def step (a t : ℝ) : ℝ := if a < t then 1 else 0

noncomputable def ramp (a δ t : ℝ) : ℝ :=
  max 0 (min 1 ((t - a) / δ))

noncomputable def smoothWindow (lo hi δ t : ℝ) : ℝ :=
  ramp lo δ t - ramp hi δ t

noncomputable def sharpWindow (lo hi t : ℝ) : ℝ :=
  step lo t - step hi t

open scoped Classical in
theorem sharpWindow_eq_indicator {lo hi t : ℝ} (hOrder : lo ≤ hi) :
    sharpWindow lo hi t = if lo < t ∧ t ≤ hi then 1 else 0 := by
  by_cases hUpper : hi < t
  · have hLower := hOrder.trans_lt hUpper
    simp [sharpWindow, step, hUpper, hLower, not_le_of_gt hUpper]
  · by_cases hLower : lo < t
    · simp [sharpWindow, step, hUpper, hLower, le_of_not_gt hUpper]
    · simp [sharpWindow, step, hUpper, hLower]

private theorem ramp_nonneg (a δ t : ℝ) : 0 ≤ ramp a δ t :=
  le_max_left _ _

private theorem ramp_le_one (a δ t : ℝ) : ramp a δ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem ramp_eq_zero_of_le (a δ t : ℝ) (hδ : 0 < δ) (ht : t ≤ a) :
    ramp a δ t = 0 := by
  have h : (t - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le
  exact max_eq_left ((min_le_right _ _).trans h)

private theorem ramp_eq_one_of_le (a δ t : ℝ) (hδ : 0 < δ) (ht : a + δ ≤ t) :
    ramp a δ t = 1 := by
  have h : 1 ≤ (t - a) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  simp [ramp, min_eq_left h]

open scoped Classical in
private theorem abs_step_sub_ramp_le (a δ t : ℝ) (hδ : 0 < δ) :
    |step a t - ramp a δ t| ≤ if a < t ∧ t ≤ a + δ then 1 else 0 := by
  by_cases ht : a < t
  · have h0 : 0 ≤ 1 - ramp a δ t := sub_nonneg.mpr (ramp_le_one a δ t)
    by_cases hup : t ≤ a + δ
    · simp only [step, ht, hup, and_self, ite_true, abs_of_nonneg h0]
      exact sub_le_self _ (ramp_nonneg a δ t)
    · simp only [step, ht, hup, and_false, ite_true, ite_false]
      rw [ramp_eq_one_of_le a δ t hδ (le_of_not_ge hup), sub_self, abs_zero]
  · simp [step, ht, ramp_eq_zero_of_le a δ t hδ (le_of_not_gt ht)]

open scoped Classical in
/-- Replacing the sharp window by its one-sided moving average shifts the
sum by at most the mass in its two endpoint windows. -/
theorem abs_sharp_sub_smooth_le {ι : Type*} (S : Finset ι) (height mass value : ι → ℝ)
    (lo hi δ : ℝ) (hδ : 0 < δ) (hmass : ∀ i ∈ S, 0 ≤ mass i)
    (hvalue : ∀ i ∈ S, |value i| ≤ 1) :
    |(∑ i ∈ S, mass i * value i * sharpWindow lo hi (height i)) -
        (∑ i ∈ S, mass i * value i * smoothWindow lo hi δ (height i))| ≤
      (∑ i ∈ S.filter (fun i => lo < height i ∧ height i ≤ lo + δ), mass i) +
      (∑ i ∈ S.filter (fun i => hi < height i ∧ height i ≤ hi + δ), mass i) := by
  rw [← Finset.sum_sub_distrib]
  let W (a : ℝ) (i : ι) : ℝ := if a < height i ∧ height i ≤ a + δ then 1 else 0
  have hPoint (i : ι) (hi' : i ∈ S) :
      |mass i * value i * sharpWindow lo hi (height i) -
        mass i * value i * smoothWindow lo hi δ (height i)| ≤ mass i * (W lo i + W hi i) := by
    have hmassV : |mass i * value i| ≤ mass i := by
      rw [abs_mul, abs_of_nonneg (hmass i hi')]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hvalue i hi') (hmass i hi')
    have hErr : |sharpWindow lo hi (height i) - smoothWindow lo hi δ (height i)| ≤
        W lo i + W hi i := calc
      _ = |(step lo (height i) - ramp lo δ (height i)) -
          (step hi (height i) - ramp hi δ (height i))| := by
        congr 1
        unfold sharpWindow smoothWindow
        ring
      _ ≤ |step lo (height i) - ramp lo δ (height i)| +
          |step hi (height i) - ramp hi δ (height i)| := abs_sub _ _
      _ ≤ _ := by
        have h₁ := abs_step_sub_ramp_le lo δ (height i) hδ
        have h₂ := abs_step_sub_ramp_le hi δ (height i) hδ
        exact add_le_add h₁ h₂
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hmassV hErr (abs_nonneg _) (hmass i hi')
  have hsum (a : ℝ) : (∑ i ∈ S, mass i * W a i) =
      ∑ i ∈ S.filter (fun i => a < height i ∧ height i ≤ a + δ), mass i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : a < height i ∧ height i ≤ a + δ
    · simp [W, h]
    · simp [W, h]
  calc
    _ ≤ ∑ i ∈ S, |mass i * value i * sharpWindow lo hi (height i) -
          mass i * value i * smoothWindow lo hi δ (height i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, mass i * (W lo i + W hi i) := Finset.sum_le_sum hPoint
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, hsum]

end PMCentralSmoothing

#print axioms PMCentralSmoothing.abs_sharp_sub_smooth_le

namespace PMCentralSmoothing

noncomputable def logistic (a t : ℝ) : ℝ := (1 + Real.exp (a - t))⁻¹

noncomputable def evenAnalyticWindow (lo hi t : ℝ) : ℝ :=
  (logistic lo t - logistic hi t) + (logistic lo (-t) - logistic hi (-t))

private theorem logistic_nonneg (a t : ℝ) : 0 ≤ logistic a t := by
  unfold logistic
  positivity

private theorem logistic_le_one (a t : ℝ) : logistic a t ≤ 1 := by
  rw [logistic, inv_le_one₀ (by positivity)]
  linarith only [Real.exp_pos (a - t)]

private theorem logistic_le_exp (a t : ℝ) : logistic a t ≤ Real.exp (t - a) := by
  rw [logistic, show t - a = -(a - t) by ring, Real.exp_neg]
  exact (inv_le_inv₀ (by positivity) (Real.exp_pos _)).mpr (by linarith)

private theorem logistic_sub_le_exp (a t : ℝ) : 1 - logistic a t ≤ Real.exp (a - t) := by
  let z := Real.exp (a - t)
  have hz : 0 ≤ z := Real.exp_nonneg _
  change 1 - (1 + z)⁻¹ ≤ z
  have hd : 0 < 1 + z := by positivity
  calc
    _ = z / (1 + z) := by field_simp [hd.ne']; ring
    _ ≤ z := div_le_self hz (by linarith)

private theorem logistic_antitone (lo hi t : ℝ) (hOrder : lo ≤ hi) :
    logistic hi t ≤ logistic lo t := by
  unfold logistic
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (by
      have h := Real.exp_le_exp.mpr (sub_le_sub_right hOrder t)
      linarith only [h])

open scoped Classical in
theorem abs_step_sub_logistic_le (a t : ℝ) :
    |step a t - logistic a t| ≤ Real.exp (-|t - a|) := by
  rcases le_or_gt t a with ht | ht
  · have hs : t - a ≤ 0 := sub_nonpos.mpr ht
    rw [step, ite_eq_right (not_lt_of_ge ht), zero_sub, abs_neg,
      abs_of_nonneg (logistic_nonneg a t), abs_of_nonpos hs, neg_neg]
    exact logistic_le_exp a t
  · have hs : 0 ≤ 1 - logistic a t := sub_nonneg.mpr (logistic_le_one a t)
    rw [step, ite_eq_left ht, abs_of_nonneg hs, abs_of_nonneg (sub_nonneg.mpr ht.le),
      neg_sub]
    exact logistic_sub_le_exp a t

open scoped Classical in
private theorem abs_step_sub_logistic_le_window (a w t : ℝ) :
    |step a t - logistic a t| ≤
      (if a - w < t ∧ t ≤ a + w then (1 : ℝ) else 0) + Real.exp (-w) := by
  by_cases h : a - w < t ∧ t ≤ a + w
  · have hTail := abs_step_sub_logistic_le a t
    have he : Real.exp (-|t - a|) ≤ 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr (abs_nonneg (t - a)))
    rw [ite_eq_left h]
    linarith only [hTail, he, Real.exp_nonneg (-w)]
  · have hw : w ≤ |t - a| := by
      by_contra hNot
      have ha := abs_lt.mp (lt_of_not_ge hNot)
      exact h ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
    rw [ite_eq_right h, zero_add]
    exact (abs_step_sub_logistic_le a t).trans (Real.exp_le_exp.mpr (neg_le_neg hw))

private theorem evenAnalyticWindow_abs (lo hi t : ℝ) :
    evenAnalyticWindow lo hi t = evenAnalyticWindow lo hi (|t|) := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    unfold evenAnalyticWindow
    rw [neg_neg]
    exact add_comm _ _

open scoped Classical in
private theorem even_window_pointwise (lo hi w t : ℝ) (hOrder : lo ≤ hi) :
    |sharpWindow lo hi (|t|) - evenAnalyticWindow lo hi t| ≤
      ((if lo - w < |t| ∧ |t| ≤ lo + w then (1 : ℝ) else 0) +
        (if hi - w < |t| ∧ |t| ≤ hi + w then (1 : ℝ) else 0)) +
      (2 * Real.exp (-w) + Real.exp (-lo)) := by
  rw [evenAnalyticWindow_abs]
  let vl := |step lo (|t|) - logistic lo (|t|)|
  let vh := |step hi (|t|) - logistic hi (|t|)|
  let W (a : ℝ) := if a - w < |t| ∧ |t| ≤ a + w then (1 : ℝ) else 0
  have hlo := abs_step_sub_logistic_le_window lo w |t|
  have hhi := abs_step_sub_logistic_le_window hi w |t|
  have hMinus : |logistic lo (-|t|) - logistic hi (-|t|)| ≤ Real.exp (-lo) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (logistic_antitone lo hi (-|t|) hOrder))]
    calc
      _ ≤ logistic lo (-|t|) := sub_le_self _ (logistic_nonneg _ _)
      _ ≤ Real.exp (-|t| - lo) := logistic_le_exp _ _
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [abs_nonneg t])
  have hErr : |sharpWindow lo hi (|t|) - evenAnalyticWindow lo hi (|t|)| ≤
      vl + vh + Real.exp (-lo) := calc
    _ = |((step lo (|t|) - logistic lo (|t|)) - (step hi (|t|) - logistic hi (|t|))) -
        (logistic lo (-|t|) - logistic hi (-|t|))| := by
      congr 1
      unfold sharpWindow evenAnalyticWindow
      ring
    _ ≤ |(step lo (|t|) - logistic lo (|t|)) - (step hi (|t|) - logistic hi (|t|))| +
        |logistic lo (-|t|) - logistic hi (-|t|)| := abs_sub _ _
    _ ≤ _ := by
      have h := abs_sub (step lo (|t|) - logistic lo (|t|)) (step hi (|t|) - logistic hi (|t|))
      change _ ≤ vl + vh at h
      linarith only [h, hMinus]
  change _ ≤ (W lo + W hi) + _
  have hl' : vl ≤ W lo + Real.exp (-w) := hlo
  have hh' : vh ≤ W hi + Real.exp (-w) := hhi
  linarith only [hErr, hl', hh']

open scoped Classical in
/-- The analytic smoothing costs only the mass at the two endpoints and an
exponentially small fraction of the total mass. -/
theorem abs_sharp_sub_analytic_le {ι : Type*} (S : Finset ι) (height mass value : ι → ℝ)
    (lo hi w : ℝ) (hOrder : lo ≤ hi) (hmass : ∀ i ∈ S, 0 ≤ mass i)
    (hvalue : ∀ i ∈ S, |value i| ≤ 1) :
    |(∑ i ∈ S, mass i * value i * sharpWindow lo hi |height i|) -
        (∑ i ∈ S, mass i * value i * evenAnalyticWindow lo hi (height i))| ≤
      ((∑ i ∈ S.filter (fun i => lo - w < |height i| ∧ |height i| ≤ lo + w), mass i) +
        (∑ i ∈ S.filter (fun i => hi - w < |height i| ∧ |height i| ≤ hi + w), mass i)) +
        (2 * Real.exp (-w) + Real.exp (-lo)) * (∑ i ∈ S, mass i) := by
  rw [← Finset.sum_sub_distrib]
  let W (a : ℝ) (i : ι) : ℝ := if a - w < |height i| ∧ |height i| ≤ a + w then 1 else 0
  let ε := 2 * Real.exp (-w) + Real.exp (-lo)
  have hPoint (i : ι) (hi' : i ∈ S) :
      |mass i * value i * sharpWindow lo hi |height i| -
        mass i * value i * evenAnalyticWindow lo hi (height i)| ≤
      mass i * ((W lo i + W hi i) + ε) := by
    have hmassV : |mass i * value i| ≤ mass i := by
      rw [abs_mul, abs_of_nonneg (hmass i hi')]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hvalue i hi') (hmass i hi')
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hmassV (even_window_pointwise lo hi w (height i) hOrder)
      (abs_nonneg _) (hmass i hi')
  have hsum (a : ℝ) : (∑ i ∈ S, mass i * W a i) =
      ∑ i ∈ S.filter (fun i => a - w < |height i| ∧ |height i| ≤ a + w), mass i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : a - w < |height i| ∧ |height i| ≤ a + w
    · simp [W, h]
    · simp [W, h]
  calc
    _ ≤ ∑ i ∈ S, |mass i * value i * sharpWindow lo hi |height i| -
          mass i * value i * evenAnalyticWindow lo hi (height i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, mass i * ((W lo i + W hi i) + ε) := Finset.sum_le_sum hPoint
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, hsum, mul_comm _ ε, ← Finset.mul_sum, ε]

end PMCentralSmoothing

#print axioms PMCentralSmoothing.abs_sharp_sub_analytic_le

namespace PMCentralSmoothing

/-- The sine-difference factor in the prime-side kernel for the analytic
window has the favorable sign in the central lobe. -/
noncomputable def primeKernel (lo hi ξ : ℝ) : ℝ :=
  (Real.sin (hi * ξ) - Real.sin (lo * ξ)) / Real.sinh (Real.pi * ξ)

theorem primeKernel_center_nonneg (lo hi ξ : ℝ)
    (hLo : 0 ≤ lo) (hOrder : lo ≤ hi) (hCenter : hi * |ξ| ≤ Real.pi / 2) :
    0 ≤ primeKernel lo hi ξ := by
  have hEven (x : ℝ) : primeKernel lo hi (-x) = primeKernel lo hi x := by
    unfold primeKernel
    simp only [mul_neg, Real.sin_neg, Real.sinh_neg]
    rw [show -Real.sin (hi * x) - -Real.sin (lo * x) =
      -(Real.sin (hi * x) - Real.sin (lo * x)) by ring, neg_div_neg_eq]
  suffices h : ∀ x : ℝ, 0 ≤ x → hi * x ≤ Real.pi / 2 →
      0 ≤ primeKernel lo hi x by
    have h₁ := h |ξ| (abs_nonneg _) hCenter
    rcases le_or_gt 0 ξ with hξ | hξ
    · simpa only [abs_of_nonneg hξ] using h₁
    · simpa only [abs_of_neg hξ, hEven] using h₁
  intro x hx hxB
  have hle := mul_le_mul_of_nonneg_right hOrder hx
  have hlow : -(Real.pi / 2) ≤ lo * x := by
    have hp : 0 ≤ lo * x := mul_nonneg hLo hx
    linarith [Real.pi_pos]
  have h₁ : lo * x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hlow, hle.trans hxB⟩
  have h₂ : hi * x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hlow.trans hle, hxB⟩
  exact div_nonneg (sub_nonneg.mpr (Real.strictMonoOn_sin.monotoneOn h₁ h₂ hle))
    (Real.sinh_nonneg_iff.mpr (by positivity))

end PMCentralSmoothing

#print axioms PMCentralSmoothing.primeKernel_center_nonneg

namespace PMCentralSmoothing

/-- Outside the central window, the analytic weight has an explicit
exponential bound in the absolute ordinate. -/
theorem analytic_window_le_exp_tail (lo hi t : ℝ) (hLo : 0 ≤ lo) (hOrder : lo ≤ hi) :
    |evenAnalyticWindow lo hi t| ≤ 2 * Real.exp (hi - |t|) := by
  rw [evenAnalyticWindow_abs]
  have h₁ := sub_nonneg.mpr (logistic_antitone lo hi (|t|) hOrder)
  have h₂ := sub_nonneg.mpr (logistic_antitone lo hi (-|t|) hOrder)
  unfold evenAnalyticWindow
  have hNonneg : 0 ≤ (logistic lo (|t|) - logistic hi (|t|)) +
      (logistic lo (-|t|) - logistic hi (-|t|)) := by positivity
  rw [abs_of_nonneg hNonneg]
  have hA : logistic lo (|t|) - logistic hi (|t|) ≤ Real.exp (hi - |t|) := by
    exact (sub_le_sub_right (logistic_le_one lo (|t|)) _).trans (logistic_sub_le_exp hi (|t|))
  have hB : logistic lo (-|t|) - logistic hi (-|t|) ≤ Real.exp (hi - |t|) := by
    calc
      _ ≤ logistic lo (-|t|) := sub_le_self _ (logistic_nonneg _ _)
      _ ≤ Real.exp (-|t| - lo) := logistic_le_exp _ _
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        linarith only [hLo, hOrder]
  linarith only [hA, hB]

end PMCentralSmoothing

#print axioms PMCentralSmoothing.analytic_window_le_exp_tail
