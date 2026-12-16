import Mathlib
open MeasureTheory FourierTransform
open scoped SchwartzMap RealInnerProductSpace
namespace BlueMirrorOperator
noncomputable section
lemma flip {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x : ℝ, 𝓕 f x * g x) = ∫ y : ℝ, f y * 𝓕 g y := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf hg
  have he : (innerₗ ℝ).flip = innerₗ ℝ := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    exact real_inner_comm a b
  rw [he] at h
  exact h

theorem diagonal (K : ℝ → ℂ) (hK : Integrable K) (f g : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, (∫ y : ℝ, 𝓕 K (x+y) * g y) * f x) =
      ∫ t : ℝ, K t * 𝓕 g t * 𝓕 f t := by
  have hi : Integrable (fun t => K t * 𝓕 g t) := by
    apply hK.mul_bdd (𝓕 g).continuous.aestronglyMeasurable
    exact Filter.Eventually.of_forall (Real.norm_fourier_le_integral_norm (g : ℝ → ℂ))
  refine Eq.trans ?_ (flip hi f.integrable)
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  let M : ℝ → ℂ := fun t => Real.fourierChar (-(t*x)) • K t
  have hm : Integrable M := by
    simpa [M, real_inner_comm, Real.inner_apply, mul_comm] using
      (Real.fourierIntegral_convergent_iff x).2 hK
  have he : ∀ y : ℝ, 𝓕 K (x+y) = 𝓕 M y := by
    intro y
    rw [Real.fourier_eq, Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards with t
    simp only [M, Real.inner_apply, mul_add, neg_add, AddChar.map_add_eq_mul,
      Circle.smul_def, Circle.coe_mul, smul_eq_mul]
    ring
  simp_rw [he]
  rw [flip hm g.integrable, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with t
  simp [M, Circle.smul_def, mul_comm, mul_assoc, mul_left_comm, SchwartzMap.fourier_coe]

lemma energy (f : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, ‖𝓕 f x‖ ^ (2 : ℝ)) = ∫ x : ℝ, ‖f x‖ ^ (2 : ℝ) := by
  have h := SchwartzMap.integral_inner_fourier_fourier f f
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

/-- Non-conjugated Hankel kernel pairing; no L1 norm of the transform is lost. -/
theorem bound (K : ℝ → ℂ) (hK : Integrable K) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ t, ‖K t‖ ≤ M) (f g : 𝓢(ℝ, ℂ)) :
    ‖∫ x : ℝ, (∫ y : ℝ, 𝓕 K (x+y) * g y) * f x‖ ≤
      M * ((∫ x : ℝ, ‖g x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
           (∫ x : ℝ, ‖f x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by
  rw [diagonal K hK f g, ← energy g, ← energy f]
  have hfg : Integrable (fun t => ‖𝓕 g t‖ * ‖𝓕 f t‖) :=
    ((𝓕 g).memLp 2).norm.integrable_mul ((𝓕 f).memLp 2).norm
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t : ℝ, M * (‖𝓕 g t‖ * ‖𝓕 f t‖) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => norm_nonneg _))
        (hfg.const_mul M)
      filter_upwards with t
      simp only [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb t) (by positivity)
    _ ≤ _ := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hM
      exact integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa using (𝓕 g).memLp 2) (by simpa using (𝓕 f).memLp 2)

#print axioms bound
end
end BlueMirrorOperator

