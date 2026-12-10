import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PetrowYoungBlueLValue

open Finset Function Complex Metric Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace Parallel3.Weyl

def point (t : ℝ) : ℂ := (1:ℂ)/2 + I * (t:ℂ)
def K (q : ℕ) (t : ℝ) : ℝ := q*(2+|t|)
def V {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) := ‖χ.LFunction (point t)‖^6
def weighted {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t u : ℝ) :=
  Real.exp (-|u-t|) * V χ u
def M {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :=
  ∫ u : ℝ, weighted χ t u

/-- Exact critical-line sixth power, analytically extended in the ordinate. -/
def F {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ) :=
  χ.LFunction (point t + I*z)^6

theorem F_real {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t u : ℝ) :
    ‖F χ t (u:ℂ)‖ = V χ (t+u) := by
  simp only [F, V, norm_pow, point, Complex.ofReal_add]
  congr 3 <;> ring

theorem F_entire {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (F χ t) := by
  unfold F
  apply Differentiable.pow
  apply (DirichletCharacter.differentiable_LFunction hn).comp
  fun_prop

theorem F_ball {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1/4) :
    ‖F χ t z‖ ≤ (12*K q t)^6 := by
  let s := point t + I*z
  have hre : (1:ℝ)/4 ≤ s.re := by
    dsimp [s, point]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_im,
      sub_zero, add_zero, neg_zero]
    linarith [Complex.im_le_norm z]
  have h0 : 0 < s.re := by linarith
  have hs : ‖s‖ ≤ 2+|t| := by
    calc
      ‖s‖ ≤ ‖point t‖ + ‖I*z‖ := norm_add_le _ _
      _ ≤ (‖(1:ℂ)/2‖+‖I*(t:ℂ)‖) + ‖I*z‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 2+|t| := by
        simp only [norm_div, norm_one, Complex.norm_ofNat, norm_mul, Complex.norm_I,
          one_mul, Complex.norm_real, Real.norm_eq_abs]
        linarith
  have hrem := PetrowYoungLValue.norm_remainderMellin_le χ h0
  have hrem' : ‖PetrowYoungLValue.remainderMellin χ s‖ ≤ 12*(q:ℝ) := by
    apply hrem.trans
    apply (div_le_iff₀ h0).2
    nlinarith [mul_nonneg (show 0 ≤ (q:ℝ) by positivity) (sub_nonneg.mpr hre)]
  change ‖(χ.LFunction s)^6‖ ≤ _
  rw [norm_pow, PetrowYoungLValue.LFunction_eq_remainderMellin χ hn h0, norm_mul]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (2+|t|)*(12*(q:ℝ)) := mul_le_mul hs hrem' (norm_nonneg _) (by positivity)
    _ = _ := by unfold K; ring

/-- Cauchy estimate inside a disc followed by the mean-value inequality. -/
theorem diff_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c h : ℂ} {r B : ℝ} (hr : 0 < r) (hsmall : ‖h‖ ≤ r)
    (H : ∀ z ∈ closedBall c (2*r), ‖f z‖ ≤ B) :
    ‖fwdDiff h f c‖ ≤ (‖h‖/r)*B := by
  have hb (x : ℂ) (hx : x ∈ closedBall c r) : ‖deriv f x‖ ≤ B/r := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hf.diffContOnCl
    intro z hz
    apply H
    apply mem_closedBall.mpr
    have := dist_triangle z x c
    have hh := mem_closedBall.mp hx
    have hzz := mem_sphere.mp hz
    linarith
  have hy : c+h ∈ closedBall c r := by simpa [mem_closedBall, dist_eq_norm] using hsmall
  have hh := (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf x) hb (mem_closedBall_self hr.le) hy
  change ‖f (c+h)-f c‖ ≤ _
  simpa [add_sub_cancel_left, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hh

/-- k-fold cancellation gives k powers of the step size, for all orders k. -/
theorem iter_bound (k : ℕ) (c h : ℂ) {r : ℝ} (hr : 0 < r) (hs : ‖h‖ ≤ r)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (B : ℝ)
    (H : ∀ z ∈ closedBall c (2*(k:ℝ)*r), ‖f z‖ ≤ B) :
    ‖((fwdDiff h)^[k] f) c‖ ≤ (‖h‖/r)^k * B := by
  induction k generalizing f B with
  | zero => simpa using H c (by simp)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hg : Differentiable ℂ (fwdDiff h f) := (hf.comp (differentiable_id.add_const h)).sub hf
    have hBd (z : ℂ) (hz : z ∈ closedBall c (2*(k:ℝ)*r)) :
        ‖fwdDiff h f z‖ ≤ (‖h‖/r)*B := by
      apply diff_bound hf hr hs
      intro u hu
      apply H
      have hh := mem_closedBall.mp hu
      have hz' := mem_closedBall.mp hz
      apply mem_closedBall.mpr
      have := dist_triangle u z c
      push_cast
      nlinarith
    calc
      _ ≤ _ := ih (fwdDiff h f) hg ((‖h‖/r)*B) hBd
      _ = _ := by rw [pow_succ]; ring


theorem sampled_bound (k : ℕ) (f : ℂ → ℂ) (h : ℂ) :
    ‖f 0‖ ≤ ‖((fwdDiff h)^[k] f) 0‖ +
      ∑ j ∈ range k, (k.choose (j+1):ℝ) * ‖f ((j+1) • h)‖ := by
  classical
  let g (i : ℕ) := ((-1 : ℤ)^(k-i)*k.choose i) • f (i • h)
  have hh : ((fwdDiff h)^[k] f) 0 = (∑ j ∈ range k, g (j+1)) + g 0 := by
    rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ']
    simp [g, add_comm]
  have h0 : ‖g 0‖ = ‖f 0‖ := by simp [g, zsmul_eq_mul, norm_mul, norm_pow]
  have hj (j : ℕ) : ‖g (j+1)‖ = (k.choose (j+1):ℝ)*‖f ((j+1) • h)‖ := by
    simp [g, zsmul_eq_mul, norm_mul, norm_pow]
  rw [← h0]
  calc
    ‖g 0‖ = ‖((fwdDiff h)^[k] f) 0 - ∑ j ∈ range k, g (j+1)‖ := by rw [hh, add_comm _ (g 0), add_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl (fun j _ => hj j))

theorem continuous_V {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) :
    Continuous (V χ) := by
  apply Continuous.pow
  apply Continuous.norm
  apply (DirichletCharacter.differentiable_LFunction hn).continuous.comp
  unfold point
  fun_prop

theorem segment_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : χ ≠ 1) (t : ℝ) (hInt : Integrable (weighted χ t))
    {b : ℝ} (hb : t ≤ b) (hb1 : b ≤ t+1) :
    (∫ u in t..b, V χ u) ≤ Real.exp 1 * M χ t := by
  have hc := continuous_V χ hn
  have hw : Continuous (weighted χ t) := by unfold weighted; fun_prop (disch := assumption)
  calc
    _ ≤ ∫ u in t..b, Real.exp 1 * weighted χ t u := by
      apply intervalIntegral.integral_mono_on hb (hc.intervalIntegrable _ _)
        ((hw.const_mul _).intervalIntegrable _ _)
      intro u hu
      have htu : |u-t| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
      have he : 1 ≤ Real.exp 1 * Real.exp (-|u-t|) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
      have hV : 0 ≤ V χ u := by unfold V; positivity
      dsimp only [weighted]
      nlinarith [mul_nonneg (sub_nonneg.mpr he) hV]
    _ = Real.exp 1 * ∫ u in t..b, weighted χ t u := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [intervalIntegral.integral_of_le hb]
      apply setIntegral_le_integral hInt
      exact Filter.Eventually.of_forall (fun u => by unfold weighted V; positivity)

theorem sample_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    (t : ℝ) (hInt : Integrable (weighted χ t))
    {j d : ℝ} (hj : 1 ≤ j) (hd : 0 ≤ d) (hjd : j*d ≤ 1) :
    (∫ u in (0:ℝ)..d, V χ (t+j*u)) ≤ Real.exp 1 * M χ t := by
  have hj0 : 0 < j := by linarith
  rw [intervalIntegral.integral_comp_add_mul _ hj0.ne']
  simp only [mul_zero, add_zero, smul_eq_mul]
  have ha : 0 ≤ ∫ u in t..t+j*d, V χ u := intervalIntegral.integral_nonneg
    (by nlinarith) (fun u _ => by unfold V; positivity)
  calc
    _ ≤ 1 * ∫ u in t..t+j*d, V χ u := by
      apply mul_le_mul_of_nonneg_right _ ha
      exact (inv_le_one₀ hj0).2 hj
    _ ≤ _ := by simpa using segment_bound χ hn t hInt (by nlinarith) (by linarith : t+j*d ≤ t+1)

end Parallel3.Weyl
