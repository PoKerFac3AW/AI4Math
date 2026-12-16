import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter Topology

theorem Conjectures.Tfc.V2L3 : (by
    classical
    exact
      ∀ (u d : ℕ → ℝ) (K : ℝ), 0 < K →
        (∀ n, 0 < u n ∧ 0 < d n) → Filter.Tendsto u Filter.atTop (nhds 0) → Filter.Tendsto d Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => u n * Real.log (1/u n) / d n) Filter.atTop (nhds K) →
        Filter.Tendsto (fun n => Real.log (1/u n) / |Real.log (d n)|) Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun n => u n * |Real.log (d n)| / d n) Filter.atTop (nhds K) ∧
        Filter.Tendsto (fun n => (u n) ^ (-2 / (2 + d n)) * u n) Filter.atTop (nhds 1)) := by
  intro u d K hK hpos hu hd hratio
  have hu_pos : ∀ n, 0 < u n := fun n => (hpos n).1
  have hd_pos : ∀ n, 0 < d n := fun n => (hpos n).2
  have hinv_u : Tendsto (fun n => 1 / u n) atTop atTop := by
    have hnhds : Tendsto u atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu (Eventually.of_forall hu_pos)
    simpa [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hnhds
  have hL : Tendsto (fun n => Real.log (1 / u n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hinv_u
  have hL_pos : ∀ᶠ n in atTop, 0 < Real.log (1 / u n) :=
    hL.eventually (eventually_gt_atTop 0)
  have hd_lt1 : ∀ᶠ n in atTop, d n < 1 :=
    hd.eventually (Iio_mem_nhds one_pos)
  have hR_pos : ∀ᶠ n in atTop, 0 < u n * Real.log (1 / u n) / d n :=
    hratio.eventually (Ioi_mem_nhds hK)
  have hlogL_div_L : Tendsto (fun n => Real.log (Real.log (1 / u n)) / Real.log (1 / u n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h0.comp hL
  have hlogR_div_L : Tendsto (fun n => Real.log (u n * Real.log (1 / u n) / d n) / Real.log (1 / u n)) atTop (𝓝 0) := by
    have hlogR : Tendsto (fun n => Real.log (u n * Real.log (1 / u n) / d n)) atTop (𝓝 (Real.log K)) :=
      (Real.continuousAt_log hK.ne').tendsto.comp hratio
    exact hlogR.div_atTop hL
  have h_abs_div_L : Tendsto (fun n => |Real.log (d n)| / Real.log (1 / u n)) atTop (𝓝 1) := by
    have hcomb : Tendsto (fun n => 1 - Real.log (Real.log (1 / u n)) / Real.log (1 / u n) +
        Real.log (u n * Real.log (1 / u n) / d n) / Real.log (1 / u n)) atTop (𝓝 (1 - 0 + 0)) :=
      (tendsto_const_nhds.sub hlogL_div_L).add hlogR_div_L
    rw [sub_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hL_pos, hd_lt1, hR_pos] with n hLn hdn hRn
    have habs : |Real.log (d n)| = -Real.log (d n) :=
      abs_of_neg (Real.log_neg (hd_pos n) hdn)
    have hlog_eq : Real.log (u n * Real.log (1 / u n) / d n) =
        -Real.log (1 / u n) + Real.log (Real.log (1 / u n)) - Real.log (d n) := by
      rw [Real.log_div (mul_pos (hu_pos n) hLn).ne' (hd_pos n).ne',
          Real.log_mul (hu_pos n).ne' hLn.ne', Real.log_div one_ne_zero (hu_pos n).ne', Real.log_one]
      ring
    rw [habs]
    field_simp [hLn.ne']
    linarith
  have hpart1 : Tendsto (fun n => Real.log (1 / u n) / |Real.log (d n)|) atTop (𝓝 1) := by
    have hinv := h_abs_div_L.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [hL_pos] with n _
    rw [inv_div]
  have hpart2 : Tendsto (fun n => u n * |Real.log (d n)| / d n) atTop (𝓝 K) := by
    have hmul := hratio.mul h_abs_div_L
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hL_pos] with n hLn
    field_simp [hLn.ne', (hd_pos n).ne']
  have hpart3 : Tendsto (fun n => (u n) ^ (-2 / (2 + d n)) * u n) atTop (𝓝 1) := by
    have hlog2_div : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have huL2 : Tendsto (fun n => u n * (Real.log (1 / u n)) ^ 2) atTop (𝓝 0) := by
      have hc := hlog2_div.comp hinv_u
      refine hc.congr (fun n => ?_)
      simp only [Function.comp_def]
      field_simp [(hu_pos n).ne']
    have hdenom : Tendsto (fun n => (2 + d n) * (u n * Real.log (1 / u n) / d n)) atTop (𝓝 ((2 + 0) * K)) :=
      (tendsto_const_nhds.add hd).mul hratio
    have hexp_arg : Tendsto (fun n => -(u n * (Real.log (1 / u n)) ^ 2) /
        ((2 + d n) * (u n * Real.log (1 / u n) / d n))) atTop (𝓝 (-(0 : ℝ) / ((2 + 0) * K))) :=
      huL2.neg.div hdenom (by positivity)
    have hzero : -(0 : ℝ) / ((2 + 0) * K) = 0 := by simp
    rw [hzero] at hexp_arg
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [hL_pos, hR_pos] with n hLn hRn
    have h2d : (2 + d n) ≠ 0 := by linarith [hd_pos n]
    have hpow : (u n) ^ (-2 / (2 + d n)) * u n = (u n) ^ (d n / (2 + d n)) := by
      calc (u n) ^ (-2 / (2 + d n)) * u n = (u n) ^ (-2 / (2 + d n)) * (u n) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (u n) ^ (-2 / (2 + d n) + 1) := by rw [← Real.rpow_add (hu_pos n)]
        _ = (u n) ^ (d n / (2 + d n)) := by congr 1; field_simp [h2d]; ring
    dsimp only [Function.comp_def]
    rw [hpow, Real.rpow_def_of_pos (hu_pos n)]
    congr 1
    have hlog_u : Real.log (u n) = -Real.log (1 / u n) := by
      rw [Real.log_div one_ne_zero (hu_pos n).ne', Real.log_one]
      ring
    rw [hlog_u]
    field_simp [h2d, hLn.ne', (hd_pos n).ne', (hu_pos n).ne']
  exact ⟨hpart1, hpart2, hpart3⟩
