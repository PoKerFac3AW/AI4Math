import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Complex.HadamardThreeLines

-- Split the Gaussian so the same envelope can also be used on the tails.
private lemma gaussian_polynomial (rate : ℝ) (hr : 0 < rate) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (1+t)^m * Real.exp (-rate*t^2/2) ≤
      (2 : ℝ)^m * (1+((m : ℝ)/(Real.exp 1*rate))^((m : ℝ)/2)) := by
  have hE : Real.exp (-rate*t^2/2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith only [mul_nonneg hr.le (sq_nonneg t)]
  by_cases hm : m = 0
  · subst m
    simp only [pow_zero, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]
    exact hE.trans (by norm_num)
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  let y : ℝ := rate*t^2/(m : ℝ)
  have hbase : t^2 * Real.exp (-y) ≤ (m : ℝ)/(Real.exp 1*rate) := by
    have h := mul_le_mul_of_nonneg_left (Real.mul_exp_neg_le_exp_neg_one y)
      (div_nonneg hmR.le hr.le)
    have hy : (m : ℝ)/rate*y = t^2 := by dsimp [y]; field_simp
    rw [← mul_assoc, hy] at h
    have he : (m : ℝ)/rate * Real.exp (-1) = (m : ℝ)/(Real.exp 1*rate) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, ← div_mul_eq_div_div, mul_comm rate]
    simpa only [he] using h
  have hpow : t^m * Real.exp (-rate*t^2/2) ≤ ((m : ℝ)/(Real.exp 1*rate))^((m : ℝ)/2) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ t^2 * Real.exp (-y)) hbase
      (by positivity : 0 ≤ (m : ℝ)/2)
    have hfirst : (t^2) ^ ((m : ℝ)/2) = t^m := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht, show (2:ℝ)*((m : ℝ)/2) = m by ring,
        Real.rpow_natCast]
    have hsecond : (Real.exp (-y)) ^ ((m : ℝ)/2) = Real.exp (-rate*t^2/2) := by
      rw [← Real.exp_mul]
      congr 1
      dsimp [y]
      field_simp
    rw [Real.mul_rpow (sq_nonneg _) (Real.exp_nonneg _), hfirst, hsecond] at h
    exact h
  have hpoly : (1+t)^m ≤ (2 : ℝ)^m * (1+t^m) := by
    by_cases h : t ≤ 1
    · calc
        _ ≤ (2 : ℝ)^m := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by have := pow_nonneg ht m; linarith)
    · calc
        _ ≤ (2*t)^m := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = (2 : ℝ)^m * t^m := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ ≤ ((2 : ℝ)^m * (1+t^m))*Real.exp (-rate*t^2/2) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ = (2 : ℝ)^m * (Real.exp (-rate*t^2/2) + t^m * Real.exp (-rate*t^2/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hE hpow) (by positivity)


theorem Conjectures.Goldbach.AlpogeRouteRatiosExplicitStripInterpolation : (∀ (f : ℂ → ℂ) (h rate T A B R : ℝ) (m : ℕ),
  0 < h → 0 < rate → 0 ≤ T → 0 < A → 0 < B → 0 < R →
  ContinuousOn f {z : ℂ | 0 ≤ z.re ∧ z.re ≤ h} →
  DifferentiableOn ℂ f {z : ℂ | 0 < z.re ∧ z.re < h} →
  (∀ z : ℂ, 0 ≤ z.re → z.re ≤ h →
    ‖f z‖ ≤ B*(1+|z.im|)^m) →
  (∀ y : ℝ, |y| ≤ T → ‖f ((y : ℂ)*Complex.I)‖ ≤ A) →
  (∀ y : ℝ, ‖f ((h : ℂ)+(y : ℂ)*Complex.I)‖ ≤ R*(1+|y|)^m) →
  let P : ℝ := (2 : ℝ)^m * (1+((m : ℝ)/(Real.exp 1*rate))^((m : ℝ)/2))
  ∀ x : ℝ, 0 ≤ x → x ≤ h →
    ‖f (x : ℂ)‖ ≤ Real.exp (-rate*x^2) *
      (max A (B*P*Real.exp (-rate*T^2/2)))^(1-x/h) *
      (R*P*Real.exp (rate*h^2))^(x/h)) := by
  intro f h rate T A B R m hh hr hT hA hB hR hfC hfD hgrow hnear hright P x hx0 hxh
  let g : ℂ → ℂ := fun z => f z * Complex.exp ((rate : ℂ)*z^2)
  let e : ℂ → ℂ := fun z => Complex.exp ((rate : ℂ)*z^2)
  have heDiff : Differentiable ℂ e := by
    unfold e
    fun_prop
  have hclosed : closure (verticalStrip 0 h) ⊆ verticalClosedStrip 0 h := by
    apply closure_minimal
    · intro z hz
      exact ⟨hz.1.le, hz.2.le⟩
    · exact isClosed_Icc.preimage Complex.continuous_re
  have hdiff : DiffContOnCl ℂ g (verticalStrip 0 h) :=
    ⟨hfD.mul heDiff.differentiableOn, (hfC.mul heDiff.continuous.continuousOn).mono hclosed⟩
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hnorm (z : ℂ) : ‖g z‖ =
      ‖f z‖ * Real.exp (-rate*|z.im|^2/2) * Real.exp (-rate*|z.im|^2/2) *
        Real.exp (rate*z.re^2) := by
    change ‖f z * Complex.exp ((rate : ℂ)*z^2)‖ = _
    rw [norm_mul, Complex.norm_exp]
    have heq : ((rate : ℂ) * z^2).re =
        -rate*|z.im|^2/2 + (-rate*|z.im|^2/2) + rate*z.re^2 := by
      rw [sq_abs]
      simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    rw [heq, Real.exp_add, Real.exp_add]
    ring
  have hbound (z : ℂ) (K : ℝ) (hK : 0 ≤ K)
      (hz : ‖f z‖ ≤ K*(1+|z.im|)^m) :
      ‖g z‖ ≤ K*P*Real.exp (-rate*|z.im|^2/2)*Real.exp (rate*z.re^2) := by
    rw [hnorm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      (Real.exp_nonneg _)
    calc
      _ ≤ (K*(1+|z.im|)^m)*Real.exp (-rate*|z.im|^2/2) :=
        mul_le_mul_of_nonneg_right hz (Real.exp_nonneg _)
      _ = K*((1+|z.im|)^m*Real.exp (-rate*|z.im|^2/2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_polynomial rate hr m |z.im| (abs_nonneg _)) hK
  have hsmall (z : ℂ) : Real.exp (-rate * |z.im|^2/2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith [mul_nonneg hr.le (sq_nonneg |z.im|)]
  have hunif : BddAbove ((norm ∘ g) '' verticalClosedStrip 0 h) := by
    refine ⟨B*P*Real.exp (rate*h^2), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : 0 ≤ z.re ∧ z.re ≤ h := hz
    have hre : z.re^2 ≤ h^2 := pow_le_pow_left₀ hz'.1 hz'.2 2
    calc
      _ ≤ B*P*Real.exp (-rate*|z.im|^2/2)*Real.exp (rate*z.re^2) :=
        hbound z B hB.le (hgrow z hz'.1 hz'.2)
      _ ≤ B*P*1*Real.exp (rate*h^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hsmall z) (mul_nonneg hB.le hP))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre hr.le)) (Real.exp_nonneg _)
          (by positivity)
      _ = _ := by ring
  let L := max A (B*P*Real.exp (-rate*T^2/2))
  let U := R*P*Real.exp (rate*h^2)
  have hleft : ∀ z ∈ Complex.re ⁻¹' {0}, ‖g z‖ ≤ L := by
    intro z hz
    have hz0 : z.re = 0 := hz
    by_cases ht : |z.im| ≤ T
    · have hzEq : ((z.im : ℝ) : ℂ) * Complex.I = z := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz0]
      have hn := hnear z.im ht
      rw [hzEq] at hn
      rw [hnorm, hz0]
      calc
        _ ≤ A*1*1*Real.exp (rate*(0 : ℝ)^2) := by
          gcongr <;> exact hsmall z
        _ = A := by simp
        _ ≤ L := le_max_left _ _
    · have hbnd := hbound z B hB.le (hgrow z (by rw [hz0]) (by rw [hz0]; exact hh.le))
      have hsq : T^2 ≤ |z.im|^2 := pow_le_pow_left₀ hT (le_of_not_ge ht) 2
      have he : Real.exp (-rate*|z.im|^2/2) ≤ Real.exp (-rate*T^2/2) := by
        rw [Real.exp_le_exp]
        nlinarith only [mul_le_mul_of_nonneg_left hsq hr.le]
      rw [hz0] at hbnd
      exact hbnd.trans <| by
        rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero, mul_one]
        exact (mul_le_mul_of_nonneg_left he (mul_nonneg hB.le hP)).trans (le_max_right _ _)
  have hright' : ∀ z ∈ Complex.re ⁻¹' {h}, ‖g z‖ ≤ U := by
    intro z hz
    have hzh : z.re = h := hz
    have hzEq : (h : ℂ) + ((z.im : ℝ) : ℂ)*Complex.I = z := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hzh]
    have hb := hright z.im
    rw [hzEq] at hb
    have hg := hbound z R hR.le hb
    rw [hzh] at hg
    refine hg.trans ?_
    calc
      _ ≤ R*P*1*Real.exp (rate*h^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsmall z) (mul_nonneg hR.le hP))
          (Real.exp_nonneg _)
      _ = U := by simp [U]
  have hx : (x : ℂ) ∈ verticalClosedStrip 0 h := by exact ⟨by simpa using hx0, by simpa using hxh⟩
  have hout := norm_le_interp_of_mem_verticalClosedStrip' hh hx hdiff hunif hleft hright'
  have hout' : ‖f (x : ℂ)‖ * Real.exp (rate*x^2) ≤ L^(1-x/h) * U^(x/h) := by
    rw [hnorm] at hout
    simpa using hout
  have heq : Real.exp (-(rate*x^2)) * Real.exp (rate*x^2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    ‖f (x : ℂ)‖ = Real.exp (-(rate*x^2)) * (‖f (x : ℂ)‖ * Real.exp (rate*x^2)) := by
      rw [mul_left_comm, heq, mul_one]
    _ ≤ Real.exp (-(rate*x^2)) * (L^(1-x/h) * U^(x/h)) :=
      mul_le_mul_of_nonneg_left hout' (Real.exp_nonneg _)
    _ = _ := by rw [← mul_assoc, neg_mul]

#print axioms Conjectures.Goldbach.AlpogeRouteRatiosExplicitStripInterpolation
