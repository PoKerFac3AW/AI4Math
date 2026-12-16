import BluePrimitive
import BlueDyadicCubic
open Finset MeasureTheory BlueStopKernel BlueTranslateL2 BlueSpectralLocal BluePrimitive
open BlueDyadicCubic BlueDyadicAverage
namespace BlueTruePrimitive
noncomputable section
set_option maxHeartbeats 900000

def rho (γ : ℕ → ℝ) (n : ℕ) : ℂ := 1/2+(γ n:ℂ)*Complex.I
lemma rho_ne (γ : ℕ → ℝ) (n : ℕ) : rho γ n ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [rho,Complex.mul_re] at hr

lemma poly_sq (s : Finset ℕ) (γ : ℕ → ℝ) (y : ℝ) :
    ‖poly s (fun _ => 1) γ y‖^2 = G s γ y := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [poly,one_mul,Complex.re_sum,Complex.im_sum,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,G,BlueMicroPairs.form,mul_sub,Real.cos_sub,
    sum_add_distrib,sum_mul_sum]

lemma rho_mass (s : Finset ℕ) (γ : ℕ → ℝ) (T : ℝ) (ht : 0 < T)
    (hg : ∀ n ∈ s, T ≤ |γ n|) :
    (∑ n ∈ s, ‖(rho γ n)⁻¹‖) ≤ (s.card:ℝ)/T := by
  calc
    _ ≤ ∑ _n ∈ s, 1/T := by
      apply sum_le_sum
      intro n hn
      have h : T ≤ ‖rho γ n‖ := by
        refine (hg n hn).trans ?_
        simpa [rho,Complex.mul_im] using Complex.abs_im_le_norm (rho γ n)
      rw [norm_inv,← one_div]
      exact one_div_le_one_div_of_le ht h
    _ = _ := by simp [div_eq_mul_inv]

theorem shell (s : Finset ℕ) (γ : ℕ → ℝ) (T : ℝ) (ht : 0 < T)
    (hg : ∀ n ∈ s, T ≤ |γ n|) (j : ℕ) :
    energy (poly s (fun n => (rho γ n)⁻¹) γ)
      ((j:ℝ)*Real.log 2-1) ((j:ℝ)*Real.log 2+1) ≤
    L * (R * ((2*W s γ j + 12*((s.card:ℝ)/T)^2)/T^2)) := by
  have h := primitive s (fun n => (rho γ n)⁻¹) (fun _ => 1) γ T ((s.card:ℝ)/T)
    ((j:ℝ)*Real.log 2) ht hg (fun n _ => (inv_mul_cancel₀ (rho_ne γ n)).symm)
    (rho_mass s γ T ht hg)
  have he : energy (poly s (fun _ => 1) γ) ((j:ℝ)*Real.log 2-2) ((j:ℝ)*Real.log 2+2) = W s γ j := by
    unfold energy W window
    simp_rw [poly_sq]
  rw [he] at h
  exact h
end
end BlueTruePrimitive
#print axioms BlueTruePrimitive.shell
