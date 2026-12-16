import Mathlib
open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff
namespace BlueStopKernel
noncomputable section
set_option maxHeartbeats 700000

def bump : ContDiffBump (0:ℝ) := ⟨1/16,1/8,by norm_num,by norm_num⟩

def profile : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (fun x : ℝ => (bump x : ℂ)) by
    apply bump.hasCompactSupport.mono
    intro x hx
    simpa [Function.mem_support] using hx).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp bump.contDiff)

def K : 𝓢(ℝ, ℂ) := 𝓕⁻ profile

theorem moment (m : ℕ) : Integrable (fun v : ℝ => |v|^m*‖K v‖) := by
  simpa only [Real.norm_eq_abs] using SchwartzMap.integrable_pow_mul volume K m

theorem frequency (b : ℝ) :
    (∫ v : ℝ, Complex.exp ((-((v*b:ℝ):ℂ)) * Complex.I) * K v) =
      (bump (b/(2*Real.pi)) : ℂ) := by
  have he : 𝓕 K = profile := FourierTransform.fourier_fourierInv_eq profile
  have hv := congrArg (fun g : 𝓢(ℝ, ℂ) => g (b/(2*Real.pi))) he
  change (𝓕 (K : ℝ → ℂ)) (b/(2*Real.pi)) = (bump (b/(2*Real.pi)) : ℂ) at hv
  rw [Real.fourier_eq'] at hv
  refine Eq.trans ?_ hv
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  dsimp only
  rw [smul_eq_mul,Real.inner_apply,
    show -2*Real.pi*(v*(b/(2*Real.pi))) = -(v*b) by field_simp <;> ring,
    Complex.ofReal_neg]

lemma unit_mass : (∫ v : ℝ, K v) = 1 := by
  have hb : bump 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  simpa [hb] using frequency 0

lemma stops (b : ℝ) (hb : 1 ≤ |b|) :
    (∫ v : ℝ, Complex.exp ((-((v*b:ℝ):ℂ)) * Complex.I) * K v) = 0 := by
  rw [frequency,bump.zero_of_le_dist]
  · simp
  · change (1:ℝ)/8 ≤ dist (b/(2*Real.pi)) 0
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),
        le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]

theorem kill (s : Finset ℕ) (a : ℕ → ℂ) (γ : ℕ → ℝ)
    (T y : ℝ) (ht : 0 < T) (hg : ∀ n ∈ s, T ≤ |γ n|) :
    (∫ v : ℝ, (∑ n ∈ s, a n * Complex.exp ((((y-v/T)*γ n:ℝ):ℂ) * Complex.I)) * K v) = 0 := by
  let f (n : ℕ) (v : ℝ) := Complex.exp ((-((v*(γ n/T):ℝ):ℂ)) * Complex.I) * K v
  let c (n : ℕ) := a n * Complex.exp (((y*γ n:ℝ):ℂ) * Complex.I)
  have hi (n : ℕ) : Integrable (f n) := by
    apply (K.integrable (μ := volume)).norm.mono'
    · unfold f
      apply Continuous.aestronglyMeasurable; fun_prop
    · apply Filter.Eventually.of_forall
      intro v
      simp [f,Complex.norm_exp,Complex.mul_re]
  have hev (v : ℝ) : (∑ n ∈ s, a n * Complex.exp ((((y-v/T)*γ n:ℝ):ℂ) * Complex.I)) * K v =
      ∑ n ∈ s, c n * f n v := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    have he : (((y-v/T)*γ n:ℝ):ℂ) * Complex.I =
        ((y*γ n:ℝ):ℂ)*Complex.I + (-((v*(γ n/T):ℝ):ℂ))*Complex.I := by
      push_cast
      ring
    rw [he,Complex.exp_add]
    unfold c f
    ring
  simp_rw [hev]
  rw [integral_finsetSum s (fun n _ => (hi n).const_mul (c n))]
  apply Finset.sum_eq_zero
  intro n hn
  rw [integral_const_mul]
  have hh : 1 ≤ |γ n / T| := by rw [abs_div,abs_of_pos ht,le_div_iff₀ ht,one_mul]; exact hg n hn
  rw [show (∫ v, f n v) = 0 from stops (γ n/T) hh,mul_zero]

end
end BlueStopKernel
#print axioms BlueStopKernel.unit_mass
#print axioms BlueStopKernel.kill
