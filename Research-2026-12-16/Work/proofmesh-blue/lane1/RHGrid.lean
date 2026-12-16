import Mathlib

theorem blue_rhc_mesh_interpolation : ∀ (s : Finset ℂ) (w : ℂ → ℝ) (R a H : ℝ), 0 ≤ R →
  (∀ z ∈ s, 0 ≤ w z ∧ |z.im| ≤ R) →
  let D := 100 * ((∑ z ∈ s, w z) + 1)
  (∀ k : ℕ, (k:ℝ) ≤ H*D →
    (∑ z ∈ s, w z * Real.cos (z.im * (a + k/D))) ≤ 39*R/100) →
  ∀ t : ℝ, a ≤ t → t ≤ a + H →
    (∑ z ∈ s, w z * Real.cos (z.im * t)) ≤ 2*R/5 := by
  intro s w R a H hR h D hgrid t hta ht
  have hM : 0 ≤ ∑ z ∈ s, w z := Finset.sum_nonneg (fun z hz => (h z hz).1)
  have hD : 0 < D := by unfold D; positivity
  let k := ⌊(t-a)*D⌋₊
  let u := a + (k:ℝ)/D
  have hlo : (k:ℝ) ≤ (t-a)*D := Nat.floor_le (mul_nonneg (sub_nonneg.mpr hta) hD.le)
  have hup : (t-a)*D < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk := hgrid k (hlo.trans (mul_le_mul_of_nonneg_right (by linarith : t-a ≤ H) hD.le))
  have hr : 0 ≤ t-u := by
    have := (div_le_iff₀ hD).mpr hlo
    unfold u
    linarith
  have hd : t-u ≤ 1/D := by
    apply (le_div_iff₀ hD).mpr
    unfold u
    rw [sub_mul,add_mul,div_mul_cancel₀ _ hD.ne']
    linarith
  have hc : ∑ z ∈ s, w z * Real.cos (z.im*t) ≤
      ∑ z ∈ s, (w z * Real.cos (z.im*u) + w z * (R * (1/D))) := by
    apply Finset.sum_le_sum
    intro z hz
    have hb : Real.cos (z.im*t) - Real.cos (z.im*u) ≤ R * (1/D) := by
      refine (le_abs_self _).trans ((Real.abs_cos_sub_cos_le _ _).trans ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg hr]
      exact mul_le_mul (h z hz).2 hd hr hR
    have hm := mul_le_mul_of_nonneg_left hb (h z hz).1
    linarith
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hc
  have he : (∑ z ∈ s, w z) * (R * (1/D)) ≤ R/100 := by
    rw [← mul_assoc, ← mul_div_assoc,mul_one]
    apply (div_le_iff₀ hD).mpr
    unfold D
    linarith
  change ∑ z ∈ s, w z * Real.cos (z.im*u) ≤ _ at hk
  linarith only [hc,hk,he]
