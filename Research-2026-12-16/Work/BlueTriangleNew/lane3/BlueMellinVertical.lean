import BlueMellinEntire
open Complex Filter Set MeasureTheory
open scoped Topology FourierTransform ContDiff SchwartzMap
namespace GoldbachShortInterval

theorem compact_mellin_vertical (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (ha : 0 < a) (hl : ∀ x < a, f x = 0) (hr : ∀ x > b, f x = 0)
    (σ : ℝ) : VerticalIntegrable (mellin f) σ := by
  let g := fun (u : ℝ) => Real.exp (-σ * u) • f (Real.exp (-u))
  have hg : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -Real.log (max b 1)) (b := -Real.log a)) ?_
    intro x hx
    have hh : Real.exp (-x) < a ∨ b < Real.exp (-x) := by
      by_contra! hn
      apply hx
      have h₁ := Real.log_le_log ha hn.1
      have h₂ := Real.log_le_log (Real.exp_pos (-x)) (hn.2.trans (le_max_left b 1))
      rw [Real.log_exp] at h₁ h₂
      exact ⟨by linarith,by linarith⟩
    rcases hh with h|h
    · simp [g, hl _ h]
    · simp [g, hr _ h]
  have hd : ContDiff ℝ ∞ g := by
    unfold g
    fun_prop
  let G := hg.toSchwartzMap hd
  have hF : Integrable (fun y : ℝ => (𝓕 G) y) := (𝓕 G).integrable
  have H := hF.comp_div (R:=2*Real.pi) (by positivity)
  have he (y : ℝ) : mellin f (σ + y * I) = (𝓕 G) (y/(2*Real.pi)) := by
    rw [mellin_eq_fourier]
    simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, add_im, mul_im,
      mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
    rfl
  unfold VerticalIntegrable
  simp_rw [he]
  exact H

theorem compact_mellin_smooth_inv (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (ha : 0 < a) (hl : ∀ x < a, f x = 0) (hr : ∀ x > b, f x = 0)
    (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    mellinInv σ (mellin f) x = f x :=
  compact_mellin_inv f hf.continuous ha hl hr σ (compact_mellin_vertical f hf ha hl hr σ) hx

#print axioms compact_mellin_vertical
#print axioms compact_mellin_smooth_inv
end GoldbachShortInterval