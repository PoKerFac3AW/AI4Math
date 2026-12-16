import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

theorem Conjectures.Tfc.SharedTwoMomentCrossing : (by
    classical
    exact
      ∀ {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X) (h m : X → ℝ) (c : ℝ),
        MeasureTheory.Integrable h μ → MeasureTheory.Integrable (fun x => m x * h x) μ →
        (∀ᵐ x ∂μ, (m x < c → h x ≤ 0) ∧ (c < m x → 0 ≤ h x) ∧ (m x = c → h x = 0)) →
        (∫ x, h x ∂μ) = 0 → (∫ x, m x * h x ∂μ) = 0 → h =ᵐ[μ] (fun _ => 0)) := by
  intro X _ μ h m c hh hmh hsign hinth hintmh
  let g : X → ℝ := fun x => m x * h x - c * h x
  have hg_int : MeasureTheory.Integrable g μ := hmh.sub (hh.const_mul c)
  have hg_nonneg : (0 : X → ℝ) ≤ᵐ[μ] g := by
    filter_upwards [hsign] with x ⟨hlt, hgt, heq⟩
    show 0 ≤ m x * h x - c * h x
    have hfac : m x * h x - c * h x = (m x - c) * h x := by ring
    rw [hfac]
    rcases lt_trichotomy (m x) c with h1 | h2 | h3
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1.le) (hlt h1)
    · rw [heq h2, mul_zero]
    · exact mul_nonneg (sub_nonneg.mpr h3.le) (hgt h3)
  have hg_zero_int : (∫ x, g x ∂μ) = 0 := by
    change (∫ x, (m x * h x - c * h x) ∂μ) = 0
    rw [MeasureTheory.integral_sub hmh (hh.const_mul c), MeasureTheory.integral_const_mul, hintmh, hinth]
    ring
  have hg_ae_zero : g =ᵐ[μ] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hg_zero_int
  filter_upwards [hg_ae_zero, hsign] with x hgx ⟨_, _, heq⟩
  show h x = 0
  have hfac : (m x - c) * h x = 0 := by
    have : m x * h x - c * h x = 0 := hgx
    linarith
  rcases mul_eq_zero.mp hfac with hmc | hhx
  · exact heq (sub_eq_zero.mp hmc)
  · exact hhx
