-- Finite-to-infinite rectangle argument adapted from RhShortIntervalLarge
-- in goldbach-proofs (Apache 2.0). Test and limits are generic compact Mellin.
import BlueMellinHorizontal
open Complex Filter Set MeasureTheory ArithmeticFunction
open scoped Topology ContDiff
namespace GoldbachShortInterval

/-- Common safe heights, valid simultaneously for all smooth tests
supported on a compact interval strictly to the right of zero.
The left vertical term is retained exactly. -/
theorem compact_mellin_explicit (hRH : RiemannHypothesis) :
    ∃ u v : ℕ → ℝ, Tendsto u atTop atBot ∧ Tendsto v atTop atTop ∧
    (∀ n (z : ℂ), z.re=1/2 → riemannZeta z=0 → z.im ≠ u n ∧ z.im ≠ v n) ∧
    ∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f → ∀ {a b : ℝ}, 0<a → (∀ x < a, f x = 0) → (∀ x > b, f x = 0) →
    Tendsto (fun n => ∑ i ∈ zetaZeroCopies (smoothedZeroCut (u n) (v n)), mellin f i.1)
      atTop (𝓝 (mellin f 1 - (∑' n : ℕ, (vonMangoldt n : ℂ) * f n) +
        (1/(2*Real.pi) : ℝ) • ∫ t : ℝ, mellinContourF f (-1/2 + t*I))) := by
  obtain ⟨u,v,hul,hvl,hu,hv,hsafe,hhor⟩ := exists_mellin_contour_heights hRH
  refine ⟨u,v,hul,hvl,hsafe,?_⟩
  intro f hf a b ha hl hr
  obtain ⟨hH₁,hH₂⟩ := hhor f hf ha hl hr
  obtain ⟨hi,he⟩ := compact_mellin_right f hf ha hl hr
  have hright := (intervalIntegral_tendsto_integral hi hul hvl).const_smul (1/(2*Real.pi):ℝ)
  have hleft := (intervalIntegral_tendsto_integral (compact_mellin_left f hf ha hl hr) hul hvl).const_smul (1/(2*Real.pi):ℝ)
  have hlim := (((hright.const_sub (mellin f 1)).add hleft).sub ((hH₁.sub hH₂).div_const (2*Real.pi*I)))
  simp only [sub_self,zero_div,sub_zero,he] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  have e := compact_mellin_rectangle hRH (hu n) (hv n) (hsafe n) f hf.continuous ha hl hr
  rw [rectangleBoundary] at e
  simp only [ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat] at e
  change mellinHorizontal f (u n) - mellinHorizontal f (v n) +
    I*(∫ t : ℝ in u n..v n, mellinContourF f (2+t*I)) -
    I*(∫ t : ℝ in u n..v n, mellinContourF f (-1/2+t*I)) = _ at e
  symm
  change _ = mellin f 1 -
    (1/(2*Real.pi):ℝ) • (∫ t : ℝ in u n..v n, mellinContourF f (2+t*I)) +
    (1/(2*Real.pi):ℝ) • (∫ t : ℝ in u n..v n, mellinContourF f (-1/2+t*I)) -
    (mellinHorizontal f (u n)-mellinHorizontal f (v n))/(2*Real.pi*I)
  have hC : ((1/(2*Real.pi):ℝ):ℂ) = 1/(2*(Real.pi:ℂ)) := by push_cast; rfl
  rw [Complex.real_smul,Complex.real_smul,hC]
  have hpi : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  set leftTerm : ℂ := (∫ t : ℝ in u n..v n, mellinContourF f (-1/2+t*I))
  field_simp [hpi,I_ne_zero]
  linear_combination e

#print axioms compact_mellin_explicit
end GoldbachShortInterval