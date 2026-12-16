-- Adapted from goldbach-proofs/lean/Conjectures/Goldbach/RhShortIntervalLarge.lean
-- (Apache 2.0; see LICENSE), replacing the special kernel by arbitrary compact tests.
import BlueMellinStrip
namespace GoldbachShortInterval
open Complex Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable def mellinContourF (f : ℝ → ℂ) (s : ℂ) :=
  (-logDeriv riemannZeta s) * mellin f s

noncomputable def mellinHorizontal (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ σ : ℝ in (-1/2:ℝ)..2, mellinContourF f ((σ:ℂ) + (t:ℂ)*I)

theorem mellinHorizontal_limit_of_bounds {C : ℝ} (hC : 0 < C) {v : ℕ → ℝ}
    (hv : Tendsto (fun n => |v n|) atTop atTop) (hv₁ : ∀ n, 1 ≤ |v n|)
    (hZ : ∀ n, ∀ s : ℂ, -1/2 ≤ s.re → s.re ≤ 2 → s.im = v n →
      ‖logDeriv riemannZeta s‖ ≤ C*(1+3*(4*Real.sqrt |v n|+1))*(1+|v n|))
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (ha : 0 < a) (hl : ∀ x < a, f x = 0) (hr' : ∀ x > b, f x = 0) :
    Tendsto (fun n => mellinHorizontal f (v n)) atTop (𝓝 0) := by
  obtain ⟨D,hD,hdec⟩ := compact_mellin_strip f hf ha hl hr'
  have hbound (n : ℕ) : ‖mellinHorizontal f (v n)‖ ≤ 80*C*D/Real.sqrt |v n| := by
    let t := |v n|
    let r := Real.sqrt t
    have ht : 1 ≤ t := hv₁ n
    have ht' : 0 < t := zero_lt_one.trans_le ht
    have hr : 1 ≤ r := by simpa [r] using Real.sqrt_le_sqrt ht
    have hrp : 0 < r := zero_lt_one.trans_le hr
    have hsqr : r^2 = t := Real.sq_sqrt ht'.le
    have hI (σ : ℝ) (hσ : σ ∈ uIoc (-1/2:ℝ) 2) :
        ‖mellinContourF f ((σ:ℂ)+(v n:ℂ)*I)‖ ≤ 32*C*D/r := by
      rw [uIoc_of_le (by norm_num)] at hσ
      let s : ℂ := (σ:ℂ)+(v n:ℂ)*I
      have hre : s.re = σ := by simp [s]
      have him : s.im = v n := by simp [s]
      have hk := hdec s (hre ▸ hσ.1.le) (hre.le.trans hσ.2) (by rw [him]; exact ht')
      rw [him] at hk
      have hz := hZ n s (hre ▸ hσ.1.le) (hre ▸ hσ.2) him
      change ‖logDeriv riemannZeta s‖ ≤ C*(1+3*(4*r+1))*(1+t) at hz
      have h₁ : 1+3*(4*r+1) ≤ 16*r := by linarith
      have h₂ : 1+t ≤ 2*t := by linarith
      have hz' : ‖logDeriv riemannZeta s‖ ≤ C*(16*r)*(2*t) :=
        hz.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC.le) h₂ (by positivity) (by positivity))
      change ‖(-logDeriv riemannZeta s) * mellin f s‖ ≤ _
      rw [norm_mul,norm_neg]
      calc
        _ ≤ (C*(16*r)*(2*t))*(D/t^2) := mul_le_mul hz' hk (norm_nonneg _) (by positivity)
        _ = _ := by field_simp; rw [hsqr]; ring
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const hI
    change ‖mellinHorizontal f (v n)‖ ≤ _ at hh
    apply hh.trans_eq
    norm_num
    ring
  have hlim : Tendsto (fun n => 80*C*D/Real.sqrt |v n|) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hv)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) hbound hlim)

end GoldbachShortInterval

namespace GoldbachShortInterval

open Complex Set Filter
open scoped Topology ContDiff

/-- A single sequence of rectangles avoids all nontrivial zeta zeros and has
vanishing horizontal integrals for every choice of the smooth compact test. -/
theorem exists_mellin_contour_heights (hRH : RiemannHypothesis) :
    ∃ u v : ℕ → ℝ, Tendsto u atTop atBot ∧ Tendsto v atTop atTop ∧
      (∀ n, u n<0) ∧ (∀ n, 0<v n) ∧
      (∀ n (z : ℂ), z.re=1/2 → riemannZeta z=0 → z.im ≠ u n ∧ z.im ≠ v n) ∧
      ∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f → ∀ {a b : ℝ}, 0<a → (∀ x < a, f x = 0) → (∀ x > b, f x = 0) →
        Tendsto (fun n => mellinHorizontal f (u n)) atTop (𝓝 0) ∧
          Tendsto (fun n => mellinHorizontal f (v n)) atTop (𝓝 0) := by
  let H (n : ℕ) : ℝ := 10^13+12+n
  have hH (n : ℕ) : 10^13+10 ≤ H n := by dsimp [H]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hpos (n : ℕ) : 0 < H n := by linarith [hH n]
  choose v hv hV using fun n => exists_good_zeta_height hRH (H n) (by rw [abs_of_pos (hpos n)]; exact hH n)
  choose u hu hU using fun n => exists_good_zeta_height hRH (-H n)
    (by rw [abs_neg,abs_of_pos (hpos n)]; exact hH n)
  have hu' (n : ℕ) : u n ≤ -(n:ℝ)-10 := by have h := (hu n).2; dsimp [H] at h; linarith
  have hv' (n : ℕ) : (n:ℝ)+10 ≤ v n := by have h := (hv n).1; dsimp [H] at h; linarith
  have hu₀ (n) : u n<0 := by linarith [hu' n,Nat.cast_nonneg (α:=ℝ) n]
  have hv₀ (n) : 0<v n := by linarith [hv' n,Nat.cast_nonneg (α:=ℝ) n]
  have hut : Tendsto u atTop atBot := tendsto_atBot.2 fun b => by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (-b)] with n hn
    linarith [hu' n]
  have hvt : Tendsto v atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop b] with n hn
    linarith [hv' n]
  have htu (n) : 10 ≤ |u n| := by rw [abs_of_neg (hu₀ n)]; linarith [hu' n,Nat.cast_nonneg (α:=ℝ) n]
  have htv (n) : 10 ≤ |v n| := by rw [abs_of_pos (hv₀ n)]; linarith [hv' n,Nat.cast_nonneg (α:=ℝ) n]
  have hnon (t : ℝ) (ρ : ℂ) (hsep : 1/(3*(4*Real.sqrt |t|+1)) ≤ |t-ρ.im|) : ρ.im ≠ t := by
    intro h
    rw [h,sub_self,abs_zero] at hsep
    exact (not_le_of_gt (by positivity)) hsep
  refine ⟨u,v,hut,hvt,hu₀,hv₀,fun n z _ hz => ⟨hnon _ _ (hU n z hz),hnon _ _ (hV n z hz)⟩,?_⟩
  obtain ⟨C,hC,hZ⟩ := horizontal_zeta_logDeriv_bound
  have hz {t : ℝ} (ht : 10 ≤ |t|)
      (hsep : ∀ ρ : ℂ, riemannZeta ρ=0 → 1/(3*(4*Real.sqrt |t|+1)) ≤ |t-ρ.im|)
      (s : ℂ) (h₁ : -1/2 ≤ s.re) (h₂ : s.re ≤ 2) (him : s.im=t) :
      ‖logDeriv riemannZeta s‖ ≤ C*(1+3*(4*Real.sqrt |t|+1))*(1+|t|) := by
    let d := 3*(4*Real.sqrt |t|+1)
    have hd : 0<d := by dsimp [d]; positivity
    have hsep' (ρ : ℂ) (hρ : riemannZeta ρ=0) : 1/d ≤ ‖s-ρ‖ := by
      apply (hsep ρ hρ).trans
      simpa only [Complex.sub_im,him] using Complex.abs_im_le_norm (s-ρ)
    have h := hZ s (1/d) h₁ h₂ (him ▸ ht) (one_div_pos.mpr hd) hsep'
    simpa only [him,one_div_one_div] using h
  have huta : Tendsto (fun n => |u n|) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop b] with n hn
    rw [abs_of_neg (hu₀ n)]
    linarith [hu' n]
  have hvta : Tendsto (fun n => |v n|) atTop atTop := by
    simpa only [fun n => abs_of_pos (hv₀ n)] using hvt
  intro f hf a b ha hl hr
  exact ⟨mellinHorizontal_limit_of_bounds hC huta (fun n => by linarith [htu n])
      (fun n => hz (htu n) (hU n)) f hf ha hl hr,
    mellinHorizontal_limit_of_bounds hC hvta (fun n => by linarith [htv n])
      (fun n => hz (htv n) (hV n)) f hf ha hl hr⟩

#print axioms exists_mellin_contour_heights
end GoldbachShortInterval