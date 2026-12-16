import BlueAHProbe
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option maxHeartbeats 800000
open Finset MeasureTheory
open scoped BigOperators
namespace BlueGaussianAverage
noncomputable section

def mass : ℝ := ∫ u : ℝ, Real.exp (-(u^2))

theorem mass_nonneg : 0 ≤ mass :=
  integral_nonneg fun _ => (Real.exp_pos _).le

private theorem gaussian_wave (b : ℝ) :
    (∫ u : ℝ, Complex.exp (Complex.I * (b : ℂ) * u) *
      Complex.exp (-((u : ℂ)^2))) =
      (mass : ℂ) * (Real.exp (-(b^2)/4) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num) (b : ℂ)
  have h0 := fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num) (0 : ℂ)
  have hm : ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) = (mass : ℂ) := by
    simpa [mass, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, integral_complex_ofReal] using h0.symm
  rw [div_one, hm] at h
  have he : Complex.exp (-(b : ℂ)^2 / (4 * (1 : ℂ))) =
      (Real.exp (-(b^2)/4) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  simpa only [one_mul, neg_one_mul, he] using h

private theorem wave_integrable (b : ℝ) :
    Integrable (fun u : ℝ => Complex.exp (Complex.I * (b : ℂ) * u) *
      Complex.exp (-((u : ℂ)^2))) := by
  have h := integrable_cexp_quadratic (b := (1 : ℂ)) (by norm_num)
    (Complex.I * (b : ℂ)) 0
  convert h using 1
  ext u
  rw [← Complex.exp_add]
  congr 1
  ring

theorem gaussian_cos (a b : ℝ) :
    (∫ u : ℝ, Real.exp (-(u^2)) * Real.cos (a + b*u)) =
      mass * Real.exp (-(b^2)/4) * Real.cos a := by
  have hi := (wave_integrable b).const_mul (Complex.exp (Complex.I * a))
  have h := congrArg Complex.re (congrArg
    (fun z : ℂ => Complex.exp (Complex.I * a) * z) (gaussian_wave b))
  rw [← integral_const_mul] at h
  have hir := integral_re hi
  simp only [RCLike.re_eq_complex_re] at hir
  rw [← hir] at h
  convert h using 1
  · congr 1
    ext u
    rw [← Complex.exp_add, ← Complex.exp_add]
    have he : Complex.I * (a : ℂ) +
        (Complex.I * (b : ℂ) * (u : ℂ) + -(u : ℂ)^2) =
        (-(u^2) : ℝ) + (a + b*u : ℝ) * Complex.I := by
      push_cast
      ring
    rw [he]
    simp [Complex.exp_re, -Complex.ofReal_pow]
  · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, sub_zero]
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    ring

theorem gaussian_cos_integrable (a b : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-(u^2)) * Real.cos (a+b*u)) := by
  have hi := ((wave_integrable b).const_mul (Complex.exp (Complex.I * a))).re
  convert hi using 1
  ext u
  rw [← Complex.exp_add, ← Complex.exp_add]
  have he : Complex.I * (a : ℂ) +
      (Complex.I * (b : ℂ) * (u : ℂ) + -(u : ℂ)^2) =
      (-(u^2) : ℝ) + (a + b*u : ℝ) * Complex.I := by
    push_cast
    ring
  rw [he]
  simp [Complex.exp_re, -Complex.ofReal_pow]


private theorem pair_integrable (c a H d : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-(u^2)) *
      (c * Real.cos ((a+H*u)*d))) := by
  convert (gaussian_cos_integrable (a*d) (H*d)).const_mul c using 1
  ext u
  have he : (a+H*u)*d = a*d + (H*d)*u := by ring
  rw [he]
  ring

/-- Gaussian averaging preserves the signed phase at the central frequency. -/
theorem form_average {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (a H : ℝ) :
    (∫ u : ℝ, Real.exp (-(u^2)) * BlueMicroPairs.form s x w (a+H*u)) =
      mass * ∑ i ∈ s, ∑ j ∈ s, w i j *
        Real.exp (-((H*(x i-x j))^2)/4) * Real.cos (a*(x i-x j)) := by
  simp only [BlueMicroPairs.form, mul_sum]
  rw [integral_finsetSum s (fun i hi =>
    integrable_finsetSum s (fun j hj => pair_integrable (w i j) a H (x i-x j)))]
  apply sum_congr rfl
  intro i hi
  rw [integral_finsetSum s (fun j hj => pair_integrable (w i j) a H (x i-x j))]
  apply sum_congr rfl
  intro j hj
  have he : (fun u : ℝ => Real.exp (-(u^2)) *
      (w i j * Real.cos ((a+H*u)*(x i-x j)))) =
      (fun u : ℝ => w i j * (Real.exp (-(u^2)) *
        Real.cos (a*(x i-x j)+(H*(x i-x j))*u))) := by
    ext u
    have harg : (a+H*u)*(x i-x j) = a*(x i-x j)+(H*(x i-x j))*u := by ring
    rw [harg]
    ring
  rw [he, integral_const_mul, gaussian_cos]
  ring

/-- The averaged form is controlled by a short-range positive Gaussian pair sum. -/
theorem form_average_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (a H : ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j) :
    (∫ u : ℝ, Real.exp (-(u^2)) * BlueMicroPairs.form s x w (a+H*u)) ≤
      mass * ∑ i ∈ s, ∑ j ∈ s, w i j *
        Real.exp (-((H*(x i-x j))^2)/4) := by
  rw [form_average]
  apply mul_le_mul_of_nonneg_left _ mass_nonneg
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  exact mul_le_of_le_one_right
    (mul_nonneg (hw i hi j hj) (Real.exp_pos _).le) (Real.cos_le_one _)

end
end BlueGaussianAverage
#print axioms BlueGaussianAverage.gaussian_cos
#print axioms BlueGaussianAverage.form_average
#print axioms BlueGaussianAverage.form_average_le


