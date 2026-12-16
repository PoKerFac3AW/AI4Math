import Mathlib

namespace V2H1Proof

private lemma min_mul_max_rpow_le {u v γ p q : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hγ : 0 ≤ γ)
    (hp : γ ≤ p) (hp1 : p ≤ 1) (hq : γ ≤ q) (hq1 : q ≤ 1) (hpq : p + q = 1 + γ) :
    min u v * max u v ^ γ ≤ u ^ p * v ^ q := by
  by_cases huv : u ≤ v
  · rw [min_eq_left huv, max_eq_right huv]
    by_cases hu0 : u = 0
    · subst hu0
      simp only [zero_mul]
      exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hv _)
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
      have h1 : u ^ (1 - p) ≤ v ^ (1 - p) :=
        Real.rpow_le_rpow hu huv (sub_nonneg.mpr hp1)
      have h2 : u ^ p * u ^ (1 - p) = u := by
        rw [← Real.rpow_add hu_pos, add_sub_cancel, Real.rpow_one]
      have h3 : v ^ (1 - p) * v ^ γ = v ^ q := by
        rw [← Real.rpow_add hv_pos]
        congr 1; linarith
      calc u * v ^ γ = (u ^ p * u ^ (1 - p)) * v ^ γ := by rw [h2]
        _ ≤ (u ^ p * v ^ (1 - p)) * v ^ γ := by gcongr
        _ = u ^ p * (v ^ (1 - p) * v ^ γ) := by ring
        _ = u ^ p * v ^ q := by rw [h3]
  · have hvu : v ≤ u := le_of_not_ge huv
    rw [min_eq_right hvu, max_eq_left hvu]
    by_cases hv0 : v = 0
    · subst hv0
      simp only [zero_mul]
      exact mul_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg le_rfl _)
    · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      have hu_pos : 0 < u := lt_of_lt_of_le hv_pos hvu
      have h1 : v ^ (1 - q) ≤ u ^ (1 - q) :=
        Real.rpow_le_rpow hv hvu (sub_nonneg.mpr hq1)
      have h2 : v ^ q * v ^ (1 - q) = v := by
        rw [← Real.rpow_add hv_pos, add_sub_cancel, Real.rpow_one]
      have h3 : u ^ (1 - q) * u ^ γ = u ^ p := by
        rw [← Real.rpow_add hu_pos]
        congr 1; linarith
      calc v * u ^ γ = (v ^ q * v ^ (1 - q)) * u ^ γ := by rw [h2]
        _ ≤ (v ^ q * u ^ (1 - q)) * u ^ γ := by gcongr
        _ = (u ^ (1 - q) * u ^ γ) * v ^ q := by ring
        _ = u ^ p * v ^ q := by rw [h3]

private lemma lintegral_Ioi_rpow_neg {s a : ℝ} (hs : 1 < s) (ha : 0 < a) :
    ∫⁻ r in Set.Ioi a, ENNReal.ofReal (r ^ (-s)) = ENNReal.ofReal (a ^ (1 - s) / (s - 1)) := by
  have hint := integrableOn_Ioi_rpow_of_lt (a := -s) (c := a) (by linarith) ha
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_Ioi_rpow_of_lt (by linarith) ha]
    congr 1
    have h1 : a ^ (-s + 1) = a ^ (1 - s) := by congr 1; ring
    rw [h1]; ring
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg (le_trans ha.le (le_of_lt hr)) _

private lemma lintegral_Ioo_rpow {s a : ℝ} (hs : -1 < s) (ha : 0 < a) :
    ∫⁻ r in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (r ^ s) = ENNReal.ofReal (a ^ (s + 1) / (s + 1)) := by
  have hint : MeasureTheory.IntegrableOn (fun r : ℝ => r ^ s) (Set.Ioo 0 a) := by
    rw [← MeasureTheory.integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.intervalIntegrable_rpow' hs).1
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint]
  · rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl hs)]
    have h0 : (0 : ℝ) ^ (s + 1) = 0 := Real.zero_rpow (by linarith)
    rw [h0, sub_zero]
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
    exact Real.rpow_nonneg (le_of_lt hr.1) _

private lemma rpow_eq_lintegral_Ioi {N : ℕ} {α : ℝ} (hαN : α < (N : ℝ)) (d : ℝ) (hd : 0 ≤ d) :
    ENNReal.ofReal (if d = 0 then 0 else d ^ (α - (N : ℝ))) =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        (if 0 < d ∧ d < r then ENNReal.ofReal (((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1)) else 0) := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    rw [if_neg hd0]
    have hcongr : ∫⁻ r in Set.Ioi (0 : ℝ),
        (if 0 < d ∧ d < r then ENNReal.ofReal (((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1)) else 0) =
        ∫⁻ r in Set.Ioi d, ENNReal.ofReal (((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1)) := by
      rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi,
        ← MeasureTheory.lintegral_indicator measurableSet_Ioi]
      congr 1; ext r
      by_cases hr : d < r
      · have hr0 : 0 < r := lt_trans hd_pos hr
        simp [Set.mem_Ioi, hr, hr0, hd_pos]
      · by_cases hr0 : 0 < r <;> simp [Set.mem_Ioi, hr, hr0, hd_pos]
    rw [hcongr]
    have hmul : ∀ r : ℝ, ENNReal.ofReal (((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1)) =
        ENNReal.ofReal ((N : ℝ) - α) * ENNReal.ofReal (r ^ (-((N : ℝ) - α + 1))) := by
      intro r
      rw [ENNReal.ofReal_mul (sub_nonneg.mpr hαN.le)]
      congr 2; ring
    simp_rw [hmul]
    rw [MeasureTheory.lintegral_const_mul _ (by fun_prop)]
    rw [lintegral_Ioi_rpow_neg (s := (N : ℝ) - α + 1) (by linarith) hd_pos]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hαN.le)]
    congr 1
    have hne : (N : ℝ) - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hαN)
    have h1 : (N : ℝ) - α + 1 - 1 = (N : ℝ) - α := by ring
    have h2 : 1 - ((N : ℝ) - α + 1) = α - (N : ℝ) := by ring
    rw [h1, h2]
    field_simp [hne]

private lemma set_pair_bound {N : ℕ} {α : ℝ} (hN : 0 < N) (hα0 : 0 < α) (hαN : α < (N : ℝ))
    (E F : Set (EuclideanSpace ℝ (Fin N))) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEu : MeasureTheory.volume E < ⊤) (hFv : MeasureTheory.volume F < ⊤) :
    let X := EuclideanSpace ℝ (Fin N)
    let μ : MeasureTheory.Measure X := MeasureTheory.volume
    let ω : ℝ := (μ (Metric.ball (0 : X) 1)).toReal
    let u : ℝ := (μ E).toReal
    let v : ℝ := (μ F).toReal
    ∫⁻ z : X × X,
      E.indicator (fun _ => (1 : ENNReal)) z.1 * F.indicator (fun _ => 1) z.2 *
        ENNReal.ofReal (if z.1 - z.2 = 0 then 0 else ‖z.1 - z.2‖ ^ (α - (N : ℝ))) ∂(μ.prod μ)
      ≤ ENNReal.ofReal (((N : ℝ) / α) * ω ^ (1 - α / (N : ℝ)) *
          min u v * (max u v) ^ (α / (N : ℝ))) := by
  intro X μ ω u v
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hω_pos : 0 < ω := by
    have hpos : 0 < μ (Metric.ball (0 : X) 1) :=
      Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self one_pos⟩
    exact ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt MeasureTheory.measure_ball_lt_top)
  have hball_vol : ∀ (x : X) (r : ℝ), 0 < r →
      μ (Metric.ball x r) = ENNReal.ofReal (ω * r ^ N) := by
    intro x r hr
    rw [MeasureTheory.Measure.addHaar_ball μ x hr]
    have hfin : Module.finrank ℝ X = N := finrank_euclideanSpace_fin
    rw [hfin, ENNReal.ofReal_mul hω_pos.le, mul_comm]
    congr 1
    exact (ENNReal.ofReal_toReal (ne_of_lt MeasureTheory.measure_ball_lt_top)).symm
  have hinner_bound : ∀ r : ℝ, 0 < r →
      ∫⁻ z : X × X,
        E.indicator (fun _ => (1 : ENNReal)) z.1 * F.indicator (fun _ => 1) z.2 *
          (if 0 < ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ < r then 1 else 0) ∂(μ.prod μ)
        ≤ ENNReal.ofReal (min u v * min (max u v) (ω * r ^ N)) := by
    intro r hr
    have hmeas : Measurable (fun z : X × X =>
        E.indicator (fun _ => (1 : ENNReal)) z.1 * F.indicator (fun _ => 1) z.2 *
          (if 0 < ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ < r then 1 else 0)) := by
      refine Measurable.mul (Measurable.mul ?_ ?_) ?_
      · exact (measurable_const.indicator hE).comp measurable_fst
      · exact (measurable_const.indicator hF).comp measurable_snd
      · exact Measurable.ite (MeasurableSet.inter
          (measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).norm)
          (measurableSet_lt (measurable_fst.sub measurable_snd).norm measurable_const))
          measurable_const measurable_const
    have hle1 : ∫⁻ z : X × X,
        E.indicator (fun _ => (1 : ENNReal)) z.1 * F.indicator (fun _ => 1) z.2 *
          (if 0 < ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ < r then 1 else 0) ∂(μ.prod μ)
        ≤ μ E * μ F := by
      calc _ ≤ ∫⁻ z : X × X,
            E.indicator (fun _ => (1 : ENNReal)) z.1 * F.indicator (fun _ => 1) z.2 ∂(μ.prod μ) := by
            refine MeasureTheory.lintegral_mono (fun z => ?_)
            by_cases h : 0 < ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ < r <;> simp [h]
        _ = μ E * μ F := by
            rw [MeasureTheory.lintegral_prod_mul (by fun_prop) (by fun_prop)]
            simp [hE, hF]
    have hle2 : ∫⁻ z : X × X,
        E.indicator (fun _ => (1 : ENNReal)) z.1 * F.indicator (fun _ => 1) z.2 *
          (if 0 < ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ < r then 1 else 0) ∂(μ.prod μ)
        ≤ μ E * ENNReal.ofReal (ω * r ^ N) := by
      rw [MeasureTheory.lintegral_prod _ hmeas.aemeasurable]
      calc ∫⁻ x, ∫⁻ y, E.indicator (fun _ => 1) x * F.indicator (fun _ => 1) y *
              (if 0 < ‖x - y‖ ∧ ‖x - y‖ < r then 1 else 0) ∂μ ∂μ
          ≤ ∫⁻ x, E.indicator (fun _ => 1) x * ∫⁻ y, (Metric.ball x r).indicator (fun _ => 1) y ∂μ ∂μ := by
            refine MeasureTheory.lintegral_mono (fun x => ?_)
            rw [← MeasureTheory.lintegral_const_mul _ (measurable_const.indicator Metric.isOpen_ball.measurableSet)]
            refine MeasureTheory.lintegral_mono (fun y => ?_)
            by_cases hy : y ∈ Metric.ball x r
            · rw [Set.indicator_of_mem hy, mul_one]
              by_cases h : 0 < ‖x - y‖ ∧ ‖x - y‖ < r
              · rw [if_pos h, mul_one]
                by_cases hyF : y ∈ F <;> simp [hyF]
              · simp [h]
            · have hnot : ¬ (0 < ‖x - y‖ ∧ ‖x - y‖ < r) := by
                rintro ⟨_, hlt⟩
                apply hy
                rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
                exact hlt
              simp [hnot]
        _ = ∫⁻ x, E.indicator (fun _ => 1) x * ENNReal.ofReal (ω * r ^ N) ∂μ := by
            congr 1; ext x
            rw [MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet,
              MeasureTheory.setLIntegral_one, hball_vol x r hr]
        _ = μ E * ENNReal.ofReal (ω * r ^ N) := by
            rw [MeasureTheory.lintegral_mul_const _ (measurable_const.indicator hE)]
            simp [hE]
    have hle3 : ∫⁻ z : X × X,
        E.indicator (fun _ => (1 : ENNReal)) z.1 * F.indicator (fun _ => 1) z.2 *
          (if 0 < ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ < r then 1 else 0) ∂(μ.prod μ)
        ≤ μ F * ENNReal.ofReal (ω * r ^ N) := by
      rw [MeasureTheory.lintegral_prod_symm _ hmeas.aemeasurable]
      calc ∫⁻ y, ∫⁻ x, E.indicator (fun _ => 1) x * F.indicator (fun _ => 1) y *
              (if 0 < ‖x - y‖ ∧ ‖x - y‖ < r then 1 else 0) ∂μ ∂μ
          ≤ ∫⁻ y, F.indicator (fun _ => 1) y * ∫⁻ x, (Metric.ball y r).indicator (fun _ => 1) x ∂μ ∂μ := by
            refine MeasureTheory.lintegral_mono (fun y => ?_)
            rw [← MeasureTheory.lintegral_const_mul _ (measurable_const.indicator Metric.isOpen_ball.measurableSet)]
            refine MeasureTheory.lintegral_mono (fun x => ?_)
            by_cases hx : x ∈ Metric.ball y r
            · rw [Set.indicator_of_mem hx, mul_one]
              by_cases h : 0 < ‖x - y‖ ∧ ‖x - y‖ < r
              · rw [if_pos h, mul_one]
                by_cases hxE : x ∈ E <;> simp [hxE]
              · simp [h]
            · have hnot : ¬ (0 < ‖x - y‖ ∧ ‖x - y‖ < r) := by
                rintro ⟨_, hlt⟩
                apply hx
                rw [Metric.mem_ball, dist_eq_norm]
                exact hlt
              simp [hnot]
        _ = ∫⁻ y, F.indicator (fun _ => 1) y * ENNReal.ofReal (ω * r ^ N) ∂μ := by
            congr 1; ext y
            rw [MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet,
              MeasureTheory.setLIntegral_one, hball_vol y r hr]
        _ = μ F * ENNReal.ofReal (ω * r ^ N) := by
            rw [MeasureTheory.lintegral_mul_const _ (measurable_const.indicator hF)]
            simp [hF]
    have hu_eq : μ E = ENNReal.ofReal u := (ENNReal.ofReal_toReal (ne_of_lt hEu)).symm
    have hv_eq : μ F = ENNReal.ofReal v := (ENNReal.ofReal_toReal (ne_of_lt hFv)).symm
    have hmin_eq : min u v * min (max u v) (ω * r ^ N) =
        min (u * v) (min (u * (ω * r ^ N)) (v * (ω * r ^ N))) := by
      rcases le_total u v with huv | hvu
      · rw [min_eq_left huv, max_eq_right huv]
        have h1 : u * (ω * r ^ N) ≤ v * (ω * r ^ N) := by gcongr
        rw [min_eq_left h1, mul_min_of_nonneg _ _ ENNReal.toReal_nonneg]
      · rw [min_eq_right hvu, max_eq_left hvu]
        have h1 : v * (ω * r ^ N) ≤ u * (ω * r ^ N) := by gcongr
        rw [min_eq_right h1, mul_min_of_nonneg _ _ ENNReal.toReal_nonneg, mul_comm v u]
    rw [hmin_eq, ENNReal.ofReal_min (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_min (mul_nonneg ENNReal.toReal_nonneg (by positivity))]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← hu_eq, ← hv_eq]
    exact le_min hle1 (le_min hle2 hle3)
  have hrewrite : ∫⁻ z : X × X,
      E.indicator (fun _ => (1 : ENNReal)) z.1 * F.indicator (fun _ => 1) z.2 *
        ENNReal.ofReal (if z.1 - z.2 = 0 then 0 else ‖z.1 - z.2‖ ^ (α - (N : ℝ))) ∂(μ.prod μ) =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1)) *
        ∫⁻ z : X × X, E.indicator (fun _ => (1 : ENNReal)) z.1 * F.indicator (fun _ => 1) z.2 *
          (if 0 < ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ < r then 1 else 0) ∂(μ.prod μ) := by
    have hpt : ∀ z : X × X,
        E.indicator (fun _ => (1 : ENNReal)) z.1 * F.indicator (fun _ => 1) z.2 *
          ENNReal.ofReal (if z.1 - z.2 = 0 then 0 else ‖z.1 - z.2‖ ^ (α - (N : ℝ))) =
        ∫⁻ r in Set.Ioi (0 : ℝ),
          E.indicator (fun _ => (1 : ENNReal)) z.1 * F.indicator (fun _ => 1) z.2 *
            (if 0 < ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ < r then
              ENNReal.ofReal (((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1)) else 0) := by
      intro z
      have h0 : (if z.1 - z.2 = 0 then (0 : ℝ) else ‖z.1 - z.2‖ ^ (α - (N : ℝ))) =
          (if ‖z.1 - z.2‖ = 0 then 0 else ‖z.1 - z.2‖ ^ (α - (N : ℝ))) := by
        simp [norm_eq_zero]
      rw [h0, rpow_eq_lintegral_Ioi hαN ‖z.1 - z.2‖ (norm_nonneg _)]
      rw [← MeasureTheory.lintegral_const_mul]
      exact Measurable.ite (MeasurableSet.inter (measurableSet_const)
        (measurableSet_lt measurable_const measurable_id)) (by fun_prop) measurable_const
    simp_rw [hpt]
    have hmeas : Measurable (fun p : (X × X) × ℝ =>
        E.indicator (fun _ => (1 : ENNReal)) p.1.1 * F.indicator (fun _ => 1) p.1.2 *
          (if 0 < ‖p.1.1 - p.1.2‖ ∧ ‖p.1.1 - p.1.2‖ < p.2 then
            ENNReal.ofReal (((N : ℝ) - α) * p.2 ^ (α - (N : ℝ) - 1)) else 0)) := by
      refine Measurable.mul (Measurable.mul ?_ ?_) ?_
      · exact (measurable_const.indicator hE).comp (measurable_fst.comp measurable_fst)
      · exact (measurable_const.indicator hF).comp (measurable_snd.comp measurable_fst)
      · refine Measurable.ite (MeasurableSet.inter
          (measurableSet_lt measurable_const ((measurable_fst.comp measurable_fst).sub
            (measurable_snd.comp measurable_fst)).norm)
          (measurableSet_lt ((measurable_fst.comp measurable_fst).sub
            (measurable_snd.comp measurable_fst)).norm measurable_snd)) ?_ measurable_const
        fun_prop
    rw [MeasureTheory.lintegral_lintegral_swap hmeas.aemeasurable]
    congr 1; ext r
    rw [← MeasureTheory.lintegral_const_mul]
    · congr 1; ext z
      by_cases h : 0 < ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ < r <;> simp [h, mul_comm]
    · refine Measurable.mul (Measurable.mul ?_ ?_) ?_
      · exact (measurable_const.indicator hE).comp measurable_fst
      · exact (measurable_const.indicator hF).comp measurable_snd
      · exact Measurable.ite (MeasurableSet.inter
          (measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).norm)
          (measurableSet_lt (measurable_fst.sub measurable_snd).norm measurable_const))
          measurable_const measurable_const
  rw [hrewrite]
  by_cases hM0 : max u v = 0
  · have hu0 : u = 0 := le_antisymm (le_trans (le_max_left u v) hM0.le) ENNReal.toReal_nonneg
    have hv0 : v = 0 := le_antisymm (le_trans (le_max_right u v) hM0.le) ENNReal.toReal_nonneg
    calc _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1)) *
            ENNReal.ofReal (min u v * min (max u v) (ω * r ^ N)) := by
          refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioi ?_
          filter_upwards with r hr
          exact mul_le_mul_left' (hinner_bound r hr) _
      _ = 0 := by simp [hu0, hv0]
      _ ≤ _ := zero_le _
  · have hM_pos : 0 < max u v := lt_of_le_of_ne (le_max_of_le_left ENNReal.toReal_nonneg) (Ne.symm hM0)
    let R0 : ℝ := (max u v / ω) ^ ((1 : ℝ) / (N : ℝ))
    have hR0_pos : 0 < R0 := Real.rpow_pos_of_pos (div_pos hM_pos hω_pos) _
    have hR0N : ω * R0 ^ N = max u v := by
      have h1 : R0 ^ N = max u v / ω := by
        rw [← Real.rpow_natCast R0 N, ← Real.rpow_mul (div_pos hM_pos hω_pos).le,
          one_div_mul_cancel (ne_of_gt hN_pos), Real.rpow_one]
      rw [h1, mul_div_cancel₀ _ (ne_of_gt hω_pos)]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) R0 ∪ Set.Ici R0 := by
      ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro hr; rcases lt_or_ge r R0 with h | h; exact Or.inl ⟨hr, h⟩; exact Or.inr h
      · rintro (⟨hr, _⟩ | hr); exact hr; exact lt_of_lt_of_le hR0_pos hr
    have hbound1 : ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1)) *
        ∫⁻ z : X × X, E.indicator (fun _ => (1 : ENNReal)) z.1 * F.indicator (fun _ => 1) z.2 *
          (if 0 < ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ < r then 1 else 0) ∂(μ.prod μ)
        ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1)) *
          ENNReal.ofReal (min u v * min (max u v) (ω * r ^ N)) := by
      refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioi ?_
      filter_upwards with r hr
      exact mul_le_mul_left' (hinner_bound r hr) _
    refine le_trans hbound1 ?_
    rw [hsplit, MeasureTheory.lintegral_union measurableSet_Ici (Set.Ioo_disjoint_Ici_same)]
    have hpart1 : ∫⁻ r in Set.Ioo (0 : ℝ) R0,
        ENNReal.ofReal (((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1)) *
        ENNReal.ofReal (min u v * min (max u v) (ω * r ^ N))
        ≤ ENNReal.ofReal (((N : ℝ) - α) / α * ω * min u v * R0 ^ α) := by
      calc _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) R0,
            ENNReal.ofReal (((N : ℝ) - α) * ω * min u v) * ENNReal.ofReal (r ^ (α - 1)) := by
            refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo ?_
            filter_upwards with r hr
            have hr0 : 0 < r := hr.1
            have hnn1 : 0 ≤ ((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1) :=
              mul_nonneg (sub_nonneg.mpr hαN.le) (Real.rpow_nonneg hr0.le _)
            rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (mul_nonneg
              (mul_nonneg (sub_nonneg.mpr hαN.le) hω_pos.le)
              (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg))]
            apply ENNReal.ofReal_le_ofReal
            have hle_min : min (max u v) (ω * r ^ N) ≤ ω * r ^ N := min_le_right _ _
            have hrN : r ^ (α - (N : ℝ) - 1) * r ^ N = r ^ (α - 1) := by
              rw [← Real.rpow_natCast r N, ← Real.rpow_add hr0]; congr 1; ring
            calc ((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1) * (min u v * min (max u v) (ω * r ^ N))
                ≤ ((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1) * (min u v * (ω * r ^ N)) := by
                  gcongr; exact le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
              _ = ((N : ℝ) - α) * ω * min u v * (r ^ (α - (N : ℝ) - 1) * r ^ N) := by ring
              _ = ((N : ℝ) - α) * ω * min u v * r ^ (α - 1) := by rw [hrN]
        _ = ENNReal.ofReal (((N : ℝ) - α) * ω * min u v) *
            ∫⁻ r in Set.Ioo (0 : ℝ) R0, ENNReal.ofReal (r ^ (α - 1)) := by
            rw [MeasureTheory.lintegral_const_mul _ (by fun_prop)]
        _ = ENNReal.ofReal (((N : ℝ) - α) / α * ω * min u v * R0 ^ α) := by
            rw [lintegral_Ioo_rpow (s := α - 1) (by linarith) hR0_pos]
            rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sub_nonneg.mpr hαN.le) hω_pos.le)
              (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg))]
            congr 1; have : α - 1 + 1 = α := by ring
            rw [this]; ring
    have hpart2 : ∫⁻ r in Set.Ici R0,
        ENNReal.ofReal (((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1)) *
        ENNReal.ofReal (min u v * min (max u v) (ω * r ^ N))
        ≤ ENNReal.ofReal (min u v * max u v * R0 ^ (α - (N : ℝ))) := by
      rw [MeasureTheory.lintegral_Ici_eq_lintegral_Ioi]
      calc _ ≤ ∫⁻ r in Set.Ioi R0,
            ENNReal.ofReal (((N : ℝ) - α) * min u v * max u v) *
              ENNReal.ofReal (r ^ (-((N : ℝ) - α + 1))) := by
            refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioi ?_
            filter_upwards with r hr
            have hr0 : 0 < r := lt_trans hR0_pos hr
            have hnn1 : 0 ≤ ((N : ℝ) - α) * r ^ (α - (N : ℝ) - 1) :=
              mul_nonneg (sub_nonneg.mpr hαN.le) (Real.rpow_nonneg hr0.le _)
            rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (mul_nonneg
              (mul_nonneg (sub_nonneg.mpr hαN.le) (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
              hM_pos.le)]
            apply ENNReal.ofReal_le_ofReal
            have hle_min : min (max u v) (ω * r ^ N) ≤ max u v := min_le_left _ _
            have hexp : α - (N : ℝ) - 1 = -((N : ℝ) - α + 1) := by ring
            rw [hexp]
            calc ((N : ℝ) - α) * r ^ (-((N : ℝ) - α + 1)) * (min u v * min (max u v) (ω * r ^ N))
                ≤ ((N : ℝ) - α) * r ^ (-((N : ℝ) - α + 1)) * (min u v * max u v) := by
                  gcongr; exact le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
              _ = ((N : ℝ) - α) * min u v * max u v * r ^ (-((N : ℝ) - α + 1)) := by ring
        _ = ENNReal.ofReal (((N : ℝ) - α) * min u v * max u v) *
            ∫⁻ r in Set.Ioi R0, ENNReal.ofReal (r ^ (-((N : ℝ) - α + 1))) := by
            rw [MeasureTheory.lintegral_const_mul _ (by fun_prop)]
        _ = ENNReal.ofReal (min u v * max u v * R0 ^ (α - (N : ℝ))) := by
            rw [lintegral_Ioi_rpow_neg (s := (N : ℝ) - α + 1) (by linarith) hR0_pos]
            rw [← ENNReal.ofReal_mul (mul_nonneg
              (mul_nonneg (sub_nonneg.mpr hαN.le) (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
              hM_pos.le)]
            congr 1
            have hne : (N : ℝ) - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hαN)
            have h1 : (N : ℝ) - α + 1 - 1 = (N : ℝ) - α := by ring
            have h2 : 1 - ((N : ℝ) - α + 1) = α - (N : ℝ) := by ring
            rw [h1, h2]; field_simp [hne]
    refine le_trans (add_le_add hpart1 hpart2) ?_
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg
      (mul_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hM_pos.le)
      (Real.rpow_nonneg hR0_pos.le _))]
    apply ENNReal.ofReal_le_ofReal
    have hR0α : ω * R0 ^ α = ω ^ (1 - α / (N : ℝ)) * (max u v) ^ (α / (N : ℝ)) := by
      have h1 : R0 ^ α = (max u v) ^ (α / (N : ℝ)) / ω ^ (α / (N : ℝ)) := by
        simp only [R0]
        rw [← Real.rpow_mul (div_pos hM_pos hω_pos).le, Real.div_rpow hM_pos.le hω_pos.le]
        congr 1 <;> ring
      rw [h1]
      have h2 : ω * ((max u v) ^ (α / (N : ℝ)) / ω ^ (α / (N : ℝ))) =
          (ω ^ (1 : ℝ) / ω ^ (α / (N : ℝ))) * (max u v) ^ (α / (N : ℝ)) := by
        rw [Real.rpow_one]; ring
      rw [h2, ← Real.rpow_sub hω_pos]
    have hR0_neg : max u v * R0 ^ (α - (N : ℝ)) = ω * R0 ^ α := by
      rw [← hR0N, mul_assoc, ← Real.rpow_natCast R0 N, ← Real.rpow_add hR0_pos]
      congr 2; ring
    have hsum : ((N : ℝ) - α) / α * ω * min u v * R0 ^ α +
        min u v * max u v * R0 ^ (α - (N : ℝ)) =
        ((N : ℝ) / α) * (ω * R0 ^ α) * min u v := by
      have hne : α ≠ 0 := ne_of_gt hα0
      have hrew : min u v * max u v * R0 ^ (α - (N : ℝ)) =
          min u v * (max u v * R0 ^ (α - (N : ℝ))) := by ring
      rw [hrew, hR0_neg]; field_simp [hne]; ring
    rw [hsum, hR0α]; ring

private lemma one_dim_kernel_bound {t ε : ℝ} (ht1 : 1 < t) (ht2 : t < 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ (1 - t / 2) / 2)
    {u v : ℝ → ℝ} (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_nn : ∀ a, 0 ≤ u a) (hv_nn : ∀ b, 0 ≤ v b)
    (hFa : ∀ a > 0, a * (u a) ^ (1 / t) ≤ 1) (hGb : ∀ b > 0, b * (v b) ^ (1 / t) ≤ 1)
    (hIu : ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (a ^ (t - 1) * u a) = ENNReal.ofReal (1 / t))
    (hIv : ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (b ^ (t - 1) * v b) = ENNReal.ofReal (1 / t)) :
    ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (if b ≤ a then (u a) ^ ((1 + ε) / t) * (v b) ^ ((1 - ε) / t)
        else (u a) ^ ((1 - ε) / t) * (v b) ^ ((1 + ε) / t))
      ≤ ENNReal.ofReal (2 / (ε * t)) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  have h1mε : t / 2 ≤ 1 - ε := by linarith
  have h1pε : t / 2 ≤ 1 + ε := by linarith
  have hpt_le : ∀ {a b : ℝ}, 0 < a → 0 < b → b ≤ a →
      (u a) ^ ((1 + ε) / t) * (v b) ^ ((1 - ε) / t) ≤
        ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (b ^ (ε - 1) / a ^ ε) +
         (1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1))) := by
    intro a b ha hb hba
    let Fa := a * (u a) ^ (1 / t)
    let Gb := b * (v b) ^ (1 / t)
    have hFa0 : 0 ≤ Fa := mul_nonneg ha.le (Real.rpow_nonneg (hu_nn a) _)
    have hGb0 : 0 ≤ Gb := mul_nonneg hb.le (Real.rpow_nonneg (hv_nn b) _)
    have hFa1 : Fa ≤ 1 := hFa a ha
    have hGb1 : Gb ≤ 1 := hGb b hb
    have hrew : (u a) ^ ((1 + ε) / t) * (v b) ^ ((1 - ε) / t) =
        Fa ^ (1 + ε) * Gb ^ (1 - ε) * (b ^ ε / a ^ ε) / (a * b) := by
      have hF : Fa ^ (1 + ε) = a ^ (1 + ε) * (u a) ^ ((1 + ε) / t) := by
        simp only [Fa]
        rw [Real.mul_rpow ha.le (Real.rpow_nonneg (hu_nn a) _), ← Real.rpow_mul (hu_nn a)]
        congr 2; ring
      have hG : Gb ^ (1 - ε) = b ^ (1 - ε) * (v b) ^ ((1 - ε) / t) := by
        simp only [Gb]
        rw [Real.mul_rpow hb.le (Real.rpow_nonneg (hv_nn b) _), ← Real.rpow_mul (hv_nn b)]
        congr 2; ring
      rw [hF, hG]
      have ha1 : a ^ (1 + ε) / a ^ ε / a = 1 := by
        rw [← Real.rpow_sub ha, add_sub_cancel_right, Real.rpow_one, div_self (ne_of_gt ha)]
      have hb1 : b ^ (1 - ε) * b ^ ε / b = 1 := by
        rw [← Real.rpow_add hb, sub_add_cancel, Real.rpow_one, div_self (ne_of_gt hb)]
      have hcomb : a ^ (1 + ε) * (u a) ^ ((1 + ε) / t) * (b ^ (1 - ε) * (v b) ^ ((1 - ε) / t)) *
          (b ^ ε / a ^ ε) / (a * b) =
          (a ^ (1 + ε) / a ^ ε / a) * (b ^ (1 - ε) * b ^ ε / b) *
            ((u a) ^ ((1 + ε) / t) * (v b) ^ ((1 - ε) / t)) := by ring
      rw [hcomb, ha1, hb1, one_mul, one_mul]
    rw [hrew]
    have hF_le : Fa ^ (1 + ε) ≤ Fa ^ (t / 2) :=
      Real.rpow_le_rpow_of_exponent_ge' hFa0 hFa1 (by positivity) h1pε
    have hG_le : Gb ^ (1 - ε) ≤ Gb ^ (t / 2) :=
      Real.rpow_le_rpow_of_exponent_ge' hGb0 hGb1 (by positivity) h1mε
    have hamgm : Fa ^ (t / 2) * Gb ^ (t / 2) ≤ (1 / 2 : ℝ) * (Fa ^ t + Gb ^ t) := by
      have hsq : 0 ≤ (Fa ^ (t / 2) - Gb ^ (t / 2)) ^ 2 := sq_nonneg _
      have hFt : (Fa ^ (t / 2)) ^ 2 = Fa ^ t := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hFa0]; congr 1; ring
      have hGt : (Gb ^ (t / 2)) ^ 2 = Gb ^ t := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hGb0]; congr 1; ring
      nlinarith
    have hFat : Fa ^ t = a ^ t * u a := by
      simp only [Fa]
      rw [Real.mul_rpow ha.le (Real.rpow_nonneg (hu_nn a) _), ← Real.rpow_mul (hu_nn a),
        one_div_mul_cancel (ne_of_gt ht0), Real.rpow_one]
    have hGbt : Gb ^ t = b ^ t * v b := by
      simp only [Gb]
      rw [Real.mul_rpow hb.le (Real.rpow_nonneg (hv_nn b) _), ← Real.rpow_mul (hv_nn b),
        one_div_mul_cancel (ne_of_gt ht0), Real.rpow_one]
    have hstep : Fa ^ (1 + ε) * Gb ^ (1 - ε) * (b ^ ε / a ^ ε) / (a * b) ≤
        (1 / 2 : ℝ) * (a ^ t * u a + b ^ t * v b) * (b ^ ε / a ^ ε) / (a * b) := by
      have hmul : Fa ^ (1 + ε) * Gb ^ (1 - ε) ≤ (1 / 2 : ℝ) * (a ^ t * u a + b ^ t * v b) := by
        rw [← hFat, ← hGbt]
        exact le_trans (mul_le_mul hF_le hG_le (Real.rpow_nonneg hGb0 _) (Real.rpow_nonneg hFa0 _)) hamgm
      gcongr
    refine le_trans hstep (le_of_eq ?_)
    have ha_pow : a ^ t / a = a ^ (t - 1) := by
      rw [← Real.rpow_one a, ← Real.rpow_sub ha, Real.rpow_one]
    have hb_pow : b ^ t / b = b ^ (t - 1) := by
      rw [← Real.rpow_one b, ← Real.rpow_sub hb, Real.rpow_one]
    have hb_eps : b ^ ε / b = b ^ (ε - 1) := by
      rw [← Real.rpow_one b, ← Real.rpow_sub hb, Real.rpow_one]
    have ha_eps : a ^ ε * a = a ^ (ε + 1) := by
      rw [← Real.rpow_one a, ← Real.rpow_add ha, Real.rpow_one]
    have hsplit_alg : (1 / 2 : ℝ) * (a ^ t * u a + b ^ t * v b) * (b ^ ε / a ^ ε) / (a * b) =
        (1 / 2 : ℝ) * ((a ^ t / a) * u a) * ((b ^ ε / b) / a ^ ε) +
        (1 / 2 : ℝ) * ((b ^ t / b) * v b) * (b ^ ε / (a ^ ε * a)) := by ring
    rw [hsplit_alg, ha_pow, hb_pow, hb_eps, ha_eps]
  have hterm1 : ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioo (0 : ℝ) a,
      ENNReal.ofReal ((u a) ^ ((1 + ε) / t) * (v b) ^ ((1 - ε) / t))
      ≤ ENNReal.ofReal (1 / (ε * t)) := by
    calc _ ≤ ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioo (0 : ℝ) a,
          (ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (b ^ (ε - 1) / a ^ ε)) +
           ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1)))) := by
          refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioi ?_
          filter_upwards with a ha
          refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo ?_
          filter_upwards with b hb
          rw [← ENNReal.ofReal_add (by have := hu_nn a; positivity) (by have := hv_nn b; positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt_le ha hb.1 hb.2.le)
      _ = (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioo (0 : ℝ) a,
            ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (b ^ (ε - 1) / a ^ ε))) +
          (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioo (0 : ℝ) a,
            ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1)))) := by
          have h1 : ∀ a, ∫⁻ b in Set.Ioo (0 : ℝ) a,
              (ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (b ^ (ε - 1) / a ^ ε)) +
               ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1)))) =
              (∫⁻ b in Set.Ioo (0 : ℝ) a,
                ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (b ^ (ε - 1) / a ^ ε))) +
              (∫⁻ b in Set.Ioo (0 : ℝ) a,
                ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1)))) := by
            intro a
            exact MeasureTheory.lintegral_add_left (by fun_prop) _
          simp_rw [h1]
          refine MeasureTheory.lintegral_add_left ?_ _
          exact Measurable.lintegral_prod_right' (by
            have hmeas : Measurable (fun p : ℝ × ℝ =>
                (if 0 < p.2 ∧ p.2 < p.1 then
                  ENNReal.ofReal ((1 / 2 : ℝ) * (p.1 ^ (t - 1) * u p.1) * (p.2 ^ (ε - 1) / p.1 ^ ε))
                else 0)) := by
              refine Measurable.ite (MeasurableSet.inter
                (measurableSet_lt measurable_const measurable_snd)
                (measurableSet_lt measurable_snd measurable_fst)) ?_ measurable_const
              fun_prop
            have hfun : (fun a => ∫⁻ b in Set.Ioo (0 : ℝ) a,
                ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (b ^ (ε - 1) / a ^ ε))) =
                (fun a => ∫⁻ b, (if 0 < b ∧ b < a then
                  ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (b ^ (ε - 1) / a ^ ε))
                else 0)) := by
              ext a; rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo]
              congr 1; ext b; by_cases h : 0 < b ∧ b < a <;> simp [Set.mem_Ioo, h]
            rw [hfun]
            exact hmeas.lintegral_prod_right')
      _ = ENNReal.ofReal (1 / (2 * ε * t)) + ENNReal.ofReal (1 / (2 * ε * t)) := by
          congr 1
          · have hinner : ∀ a : ℝ, 0 < a →
                ∫⁻ b in Set.Ioo (0 : ℝ) a,
                  ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (b ^ (ε - 1) / a ^ ε)) =
                ENNReal.ofReal (1 / (2 * ε)) * ENNReal.ofReal (a ^ (t - 1) * u a) := by
              intro a ha
              have hfactor : ∀ b : ℝ,
                  ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (b ^ (ε - 1) / a ^ ε)) =
                  ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) / a ^ ε) *
                    ENNReal.ofReal (b ^ (ε - 1)) := by
                intro b
                rw [← ENNReal.ofReal_mul (by have := hu_nn a; positivity)]
                congr 1; ring
              simp_rw [hfactor]
              rw [MeasureTheory.lintegral_const_mul _ (by fun_prop),
                lintegral_Ioo_rpow (s := ε - 1) (by linarith) ha,
                ← ENNReal.ofReal_mul (by have := hu_nn a; positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have h1 : ε - 1 + 1 = ε := by ring
              rw [h1]
              have haε : a ^ ε ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha _)
              field_simp [haε, ne_of_gt hε0]
            rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner,
              MeasureTheory.lintegral_const_mul _ (by fun_prop), hIu,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          · have hswap : ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioo (0 : ℝ) a,
                ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1))) =
                ∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioi b,
                ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1))) := by
              have hL : ∀ a, ∫⁻ b in Set.Ioo (0 : ℝ) a,
                  ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1))) =
                  ∫⁻ b in Set.Ioi (0 : ℝ), (if b < a then
                    ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1))) else 0) := by
                intro a
                rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
                  ← MeasureTheory.lintegral_indicator measurableSet_Ioi]
                congr 1; ext b; by_cases h1 : 0 < b <;> by_cases h2 : b < a <;> simp [Set.mem_Ioo, Set.mem_Ioi, h1, h2]
              have hR : ∀ b, 0 < b → ∫⁻ a in Set.Ioi b,
                  ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1))) =
                  ∫⁻ a in Set.Ioi (0 : ℝ), (if b < a then
                    ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1))) else 0) := by
                intro b hb
                rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi,
                  ← MeasureTheory.lintegral_indicator measurableSet_Ioi]
                congr 1; ext a
                by_cases h2 : b < a
                · have h1 : 0 < a := lt_trans hb h2; simp [Set.mem_Ioi, h1, h2]
                · by_cases h1 : 0 < a <;> simp [Set.mem_Ioi, h1, h2]
              simp_rw [hL]
              rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hR]
              refine MeasureTheory.lintegral_lintegral_swap ?_
              have hmeas : Measurable (fun p : ℝ × ℝ =>
                  if p.2 < p.1 then
                    ENNReal.ofReal ((1 / 2 : ℝ) * (p.2 ^ (t - 1) * v p.2) * (p.2 ^ ε / p.1 ^ (ε + 1)))
                  else 0) :=
                Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop) measurable_const
              exact hmeas.aemeasurable
            rw [hswap]
            have hinner : ∀ b : ℝ, 0 < b →
                ∫⁻ a in Set.Ioi b,
                  ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1))) =
                ENNReal.ofReal (1 / (2 * ε)) * ENNReal.ofReal (b ^ (t - 1) * v b) := by
              intro b hb
              have hfactor : ∀ a : ℝ,
                  ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1))) =
                  ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * b ^ ε) *
                    ENNReal.ofReal (a ^ (-(ε + 1))) := by
                intro a
                rw [← ENNReal.ofReal_mul (by have := hv_nn b; positivity)]
                congr 1; rw [Real.rpow_neg (by
                  by_cases ha0 : 0 ≤ a; exact ha0; exfalso; sorry)]
                ring
              -- Avoid negative `a` by using setLIntegral_congr_fun!
              have hcongr_a : ∫⁻ a in Set.Ioi b,
                  ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (b ^ ε / a ^ (ε + 1))) =
                  ∫⁻ a in Set.Ioi b,
                    ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * b ^ ε) *
                      ENNReal.ofReal (a ^ (-(ε + 1))) := by
                refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun a ha => ?_)
                rw [← ENNReal.ofReal_mul (by have := hv_nn b; positivity)]
                congr 1
                rw [Real.rpow_neg (le_trans hb.le (le_of_lt ha))]
                ring
              rw [hcongr_a, MeasureTheory.lintegral_const_mul _ (by fun_prop),
                lintegral_Ioi_rpow_neg (s := ε + 1) (by linarith) hb,
                ← ENNReal.ofReal_mul (by have := hv_nn b; positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have h1 : ε + 1 - 1 = ε := by ring
              have h2 : 1 - (ε + 1) = -ε := by ring
              rw [h1, h2, Real.rpow_neg hb.le]
              have hbε : b ^ ε ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hb _)
              field_simp [hbε, ne_of_gt hε0]
            rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner,
              MeasureTheory.lintegral_const_mul _ (by fun_prop), hIv,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
      _ = ENNReal.ofReal (1 / (ε * t)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- Now split the integral into b < a and a ≤ b (symmetric!)
  have hsplit_all : ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (if b ≤ a then (u a) ^ ((1 + ε) / t) * (v b) ^ ((1 - ε) / t)
        else (u a) ^ ((1 - ε) / t) * (v b) ^ ((1 + ε) / t)) =
      (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioo (0 : ℝ) a,
        ENNReal.ofReal ((u a) ^ ((1 + ε) / t) * (v b) ^ ((1 - ε) / t))) +
      (∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioo (0 : ℝ) b,
        ENNReal.ofReal ((v b) ^ ((1 + ε) / t) * (u a) ^ ((1 - ε) / t))) := by
    have hinner : ∀ a : ℝ, 0 < a →
        ∫⁻ b in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (if b ≤ a then (u a) ^ ((1 + ε) / t) * (v b) ^ ((1 - ε) / t)
            else (u a) ^ ((1 - ε) / t) * (v b) ^ ((1 + ε) / t)) =
        (∫⁻ b in Set.Ioo (0 : ℝ) a,
          ENNReal.ofReal ((u a) ^ ((1 + ε) / t) * (v b) ^ ((1 - ε) / t))) +
        (∫⁻ b in Set.Ioi a,
          ENNReal.ofReal ((u a) ^ ((1 - ε) / t) * (v b) ^ ((1 + ε) / t))) := by
      intro a ha
      have hU : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) a ∪ Set.Ici a := by
        ext b; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        constructor
        · intro hb; rcases lt_or_ge b a with h | h; exact Or.inl ⟨hb, h⟩; exact Or.inr h
        · rintro (⟨hb, _⟩ | hb); exact hb; exact lt_of_lt_of_le ha hb
      rw [hU, MeasureTheory.lintegral_union measurableSet_Ici Set.Ioo_disjoint_Ici_same,
        MeasureTheory.lintegral_Ici_eq_lintegral_Ioi]
      congr 1
      · refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun b hb => ?_)
        rw [if_pos hb.2.le]
      · refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun b hb => ?_)
        rw [if_neg (not_le.mpr hb)]
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner]
    rw [MeasureTheory.lintegral_add_left]
    · congr 1
      have hL : ∀ a, 0 < a → ∫⁻ b in Set.Ioi a,
          ENNReal.ofReal ((u a) ^ ((1 - ε) / t) * (v b) ^ ((1 + ε) / t)) =
          ∫⁻ b in Set.Ioi (0 : ℝ), (if a < b then
            ENNReal.ofReal ((v b) ^ ((1 + ε) / t) * (u a) ^ ((1 - ε) / t)) else 0) := by
        intro a ha
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi,
          ← MeasureTheory.lintegral_indicator measurableSet_Ioi]
        congr 1; ext b
        by_cases hab : a < b
        · have hb0 : 0 < b := lt_trans ha hab
          simp [Set.mem_Ioi, hab, hb0, mul_comm]
        · by_cases hb0 : 0 < b <;> simp [Set.mem_Ioi, hab, hb0]
      have hR : ∀ b, ∫⁻ a in Set.Ioo (0 : ℝ) b,
          ENNReal.ofReal ((v b) ^ ((1 + ε) / t) * (u a) ^ ((1 - ε) / t)) =
          ∫⁻ a in Set.Ioi (0 : ℝ), (if a < b then
            ENNReal.ofReal ((v b) ^ ((1 + ε) / t) * (u a) ^ ((1 - ε) / t)) else 0) := by
        intro b
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
          ← MeasureTheory.lintegral_indicator measurableSet_Ioi]
        congr 1; ext a
        by_cases ha0 : 0 < a <;> by_cases hab : a < b <;> simp [Set.mem_Ioo, Set.mem_Ioi, ha0, hab]
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hL]
      simp_rw [hR]
      refine MeasureTheory.lintegral_lintegral_swap ?_
      have hmeas : Measurable (fun p : ℝ × ℝ =>
          if p.1 < p.2 then ENNReal.ofReal ((v p.2) ^ ((1 + ε) / t) * (u p.1) ^ ((1 - ε) / t))
          else 0) :=
        Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
      exact hmeas.aemeasurable
    · have hmeas : Measurable (fun p : ℝ × ℝ =>
          if 0 < p.2 ∧ p.2 < p.1 then
            ENNReal.ofReal ((u p.1) ^ ((1 + ε) / t) * (v p.2) ^ ((1 - ε) / t))
          else 0) :=
        Measurable.ite (MeasurableSet.inter (measurableSet_lt measurable_const measurable_snd)
          (measurableSet_lt measurable_snd measurable_fst)) (by fun_prop) measurable_const
      have hfun : (fun a => ∫⁻ b in Set.Ioo (0 : ℝ) a,
          ENNReal.ofReal ((u a) ^ ((1 + ε) / t) * (v b) ^ ((1 - ε) / t))) =
          (fun a => ∫⁻ b, (if 0 < b ∧ b < a then
            ENNReal.ofReal ((u a) ^ ((1 + ε) / t) * (v b) ^ ((1 - ε) / t)) else 0)) := by
        ext a; rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo]
        congr 1; ext b; by_cases h : 0 < b ∧ b < a <;> simp [Set.mem_Ioo, h]
      rw [hfun]
      exact hmeas.lintegral_prod_right'
  rw [hsplit_all]
  have hterm2 : ∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioo (0 : ℝ) b,
      ENNReal.ofReal ((v b) ^ ((1 + ε) / t) * (u a) ^ ((1 - ε) / t))
      ≤ ENNReal.ofReal (1 / (ε * t)) := by
    -- By exact symmetry of hterm1 with u ↔ v
    have hpt_le' : ∀ {b a : ℝ}, 0 < b → 0 < a → a ≤ b →
        (v b) ^ ((1 + ε) / t) * (u a) ^ ((1 - ε) / t) ≤
          ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (a ^ (ε - 1) / b ^ ε) +
           (1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (a ^ ε / b ^ (ε + 1))) := by
      intro b a hb ha hab
      let Fb := b * (v b) ^ (1 / t)
      let Ga := a * (u a) ^ (1 / t)
      have hFb0 : 0 ≤ Fb := mul_nonneg hb.le (Real.rpow_nonneg (hv_nn b) _)
      have hGa0 : 0 ≤ Ga := mul_nonneg ha.le (Real.rpow_nonneg (hu_nn a) _)
      have hFb1 : Fb ≤ 1 := hGb b hb
      have hGa1 : Ga ≤ 1 := hFa a ha
      have hrew : (v b) ^ ((1 + ε) / t) * (u a) ^ ((1 - ε) / t) =
          Fb ^ (1 + ε) * Ga ^ (1 - ε) * (a ^ ε / b ^ ε) / (b * a) := by
        have hF : Fb ^ (1 + ε) = b ^ (1 + ε) * (v b) ^ ((1 + ε) / t) := by
          simp only [Fb]
          rw [Real.mul_rpow hb.le (Real.rpow_nonneg (hv_nn b) _), ← Real.rpow_mul (hv_nn b)]
          congr 2; ring
        have hG : Ga ^ (1 - ε) = a ^ (1 - ε) * (u a) ^ ((1 - ε) / t) := by
          simp only [Ga]
          rw [Real.mul_rpow ha.le (Real.rpow_nonneg (hu_nn a) _), ← Real.rpow_mul (hu_nn a)]
          congr 2; ring
        rw [hF, hG]
        have hb1 : b ^ (1 + ε) / b ^ ε / b = 1 := by
          rw [← Real.rpow_sub hb, add_sub_cancel_right, Real.rpow_one, div_self (ne_of_gt hb)]
        have ha1 : a ^ (1 - ε) * a ^ ε / a = 1 := by
          rw [← Real.rpow_add ha, sub_add_cancel, Real.rpow_one, div_self (ne_of_gt ha)]
        have hcomb : b ^ (1 + ε) * (v b) ^ ((1 + ε) / t) * (a ^ (1 - ε) * (u a) ^ ((1 - ε) / t)) *
            (a ^ ε / b ^ ε) / (b * a) =
            (b ^ (1 + ε) / b ^ ε / b) * (a ^ (1 - ε) * a ^ ε / a) *
              ((v b) ^ ((1 + ε) / t) * (u a) ^ ((1 - ε) / t)) := by ring
        rw [hcomb, hb1, ha1, one_mul, one_mul]
      rw [hrew]
      have hF_le : Fb ^ (1 + ε) ≤ Fb ^ (t / 2) :=
        Real.rpow_le_rpow_of_exponent_ge' hFb0 hFb1 (by positivity) h1pε
      have hG_le : Ga ^ (1 - ε) ≤ Ga ^ (t / 2) :=
        Real.rpow_le_rpow_of_exponent_ge' hGa0 hGa1 (by positivity) h1mε
      have hamgm : Fb ^ (t / 2) * Ga ^ (t / 2) ≤ (1 / 2 : ℝ) * (Fb ^ t + Ga ^ t) := by
        have hsq : 0 ≤ (Fb ^ (t / 2) - Ga ^ (t / 2)) ^ 2 := sq_nonneg _
        have hFt : (Fb ^ (t / 2)) ^ 2 = Fb ^ t := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hFb0]; congr 1; ring
        have hGt : (Ga ^ (t / 2)) ^ 2 = Ga ^ t := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hGa0]; congr 1; ring
        nlinarith
      have hFbt : Fb ^ t = b ^ t * v b := by
        simp only [Fb]
        rw [Real.mul_rpow hb.le (Real.rpow_nonneg (hv_nn b) _), ← Real.rpow_mul (hv_nn b),
          one_div_mul_cancel (ne_of_gt ht0), Real.rpow_one]
      have hGat : Ga ^ t = a ^ t * u a := by
        simp only [Ga]
        rw [Real.mul_rpow ha.le (Real.rpow_nonneg (hu_nn a) _), ← Real.rpow_mul (hu_nn a),
          one_div_mul_cancel (ne_of_gt ht0), Real.rpow_one]
      have hstep : Fb ^ (1 + ε) * Ga ^ (1 - ε) * (a ^ ε / b ^ ε) / (b * a) ≤
          (1 / 2 : ℝ) * (b ^ t * v b + a ^ t * u a) * (a ^ ε / b ^ ε) / (b * a) := by
        have hmul : Fb ^ (1 + ε) * Ga ^ (1 - ε) ≤ (1 / 2 : ℝ) * (b ^ t * v b + a ^ t * u a) := by
          rw [← hFbt, ← hGat]
          exact le_trans (mul_le_mul hF_le hG_le (Real.rpow_nonneg hGa0 _) (Real.rpow_nonneg hFb0 _)) hamgm
        gcongr
      refine le_trans hstep (le_of_eq ?_)
      have hb_pow : b ^ t / b = b ^ (t - 1) := by
        rw [← Real.rpow_one b, ← Real.rpow_sub hb, Real.rpow_one]
      have ha_pow : a ^ t / a = a ^ (t - 1) := by
        rw [← Real.rpow_one a, ← Real.rpow_sub ha, Real.rpow_one]
      have ha_eps : a ^ ε / a = a ^ (ε - 1) := by
        rw [← Real.rpow_one a, ← Real.rpow_sub ha, Real.rpow_one]
      have hb_eps : b ^ ε * b = b ^ (ε + 1) := by
        rw [← Real.rpow_one b, ← Real.rpow_add hb, Real.rpow_one]
      have hsplit_alg : (1 / 2 : ℝ) * (b ^ t * v b + a ^ t * u a) * (a ^ ε / b ^ ε) / (b * a) =
          (1 / 2 : ℝ) * ((b ^ t / b) * v b) * ((a ^ ε / a) / b ^ ε) +
          (1 / 2 : ℝ) * ((a ^ t / a) * u a) * (a ^ ε / (b ^ ε * b)) := by ring
      rw [hsplit_alg, hb_pow, ha_pow, ha_eps, hb_eps]
    calc _ ≤ ∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioo (0 : ℝ) b,
          (ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (a ^ (ε - 1) / b ^ ε)) +
           ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (a ^ ε / b ^ (ε + 1)))) := by
          refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioi ?_
          filter_upwards with b hb
          refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo ?_
          filter_upwards with a ha
          rw [← ENNReal.ofReal_add (by have := hv_nn b; positivity) (by have := hu_nn a; positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt_le' hb ha.1 ha.2.le)
      _ = (∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioo (0 : ℝ) b,
            ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (a ^ (ε - 1) / b ^ ε))) +
          (∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioo (0 : ℝ) b,
            ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (a ^ ε / b ^ (ε + 1)))) := by
          have h1 : ∀ b, ∫⁻ a in Set.Ioo (0 : ℝ) b,
              (ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (a ^ (ε - 1) / b ^ ε)) +
               ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (a ^ ε / b ^ (ε + 1)))) =
              (∫⁻ a in Set.Ioo (0 : ℝ) b,
                ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (a ^ (ε - 1) / b ^ ε))) +
              (∫⁻ a in Set.Ioo (0 : ℝ) b,
                ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (a ^ ε / b ^ (ε + 1)))) := fun b =>
            MeasureTheory.lintegral_add_left (by fun_prop) _
          simp_rw [h1]
          refine MeasureTheory.lintegral_add_left ?_ _
          have hmeas : Measurable (fun p : ℝ × ℝ =>
              if 0 < p.2 ∧ p.2 < p.1 then
                ENNReal.ofReal ((1 / 2 : ℝ) * (p.1 ^ (t - 1) * v p.1) * (p.2 ^ (ε - 1) / p.1 ^ ε))
              else 0) :=
            Measurable.ite (MeasurableSet.inter (measurableSet_lt measurable_const measurable_snd)
              (measurableSet_lt measurable_snd measurable_fst)) (by fun_prop) measurable_const
          have hfun : (fun b => ∫⁻ a in Set.Ioo (0 : ℝ) b,
              ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (a ^ (ε - 1) / b ^ ε))) =
              (fun b => ∫⁻ a, (if 0 < a ∧ a < b then
                ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (a ^ (ε - 1) / b ^ ε)) else 0)) := by
            ext b; rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo]
            congr 1; ext a; by_cases h : 0 < a ∧ a < b <;> simp [Set.mem_Ioo, h]
          rw [hfun]
          exact hmeas.lintegral_prod_right'
      _ = ENNReal.ofReal (1 / (2 * ε * t)) + ENNReal.ofReal (1 / (2 * ε * t)) := by
          congr 1
          · have hinner : ∀ b : ℝ, 0 < b →
                ∫⁻ a in Set.Ioo (0 : ℝ) b,
                  ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (a ^ (ε - 1) / b ^ ε)) =
                ENNReal.ofReal (1 / (2 * ε)) * ENNReal.ofReal (b ^ (t - 1) * v b) := by
              intro b hb
              have hfactor : ∀ a : ℝ,
                  ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) * (a ^ (ε - 1) / b ^ ε)) =
                  ENNReal.ofReal ((1 / 2 : ℝ) * (b ^ (t - 1) * v b) / b ^ ε) *
                    ENNReal.ofReal (a ^ (ε - 1)) := by
                intro a; rw [← ENNReal.ofReal_mul (by have := hv_nn b; positivity)]; congr 1; ring
              simp_rw [hfactor]
              rw [MeasureTheory.lintegral_const_mul _ (by fun_prop),
                lintegral_Ioo_rpow (s := ε - 1) (by linarith) hb,
                ← ENNReal.ofReal_mul (by have := hv_nn b; positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have h1 : ε - 1 + 1 = ε := by ring
              rw [h1]
              have hbε : b ^ ε ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hb _)
              field_simp [hbε, ne_of_gt hε0]
            rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner,
              MeasureTheory.lintegral_const_mul _ (by fun_prop), hIv,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          · have hswap : ∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioo (0 : ℝ) b,
                ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (a ^ ε / b ^ (ε + 1))) =
                ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioi a,
                ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (a ^ ε / b ^ (ε + 1))) := by
              have hL : ∀ b, ∫⁻ a in Set.Ioo (0 : ℝ) b,
                  ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (a ^ ε / b ^ (ε + 1))) =
                  ∫⁻ a in Set.Ioi (0 : ℝ), (if a < b then
                    ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (a ^ ε / b ^ (ε + 1))) else 0) := by
                intro b
                rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
                  ← MeasureTheory.lintegral_indicator measurableSet_Ioi]
                congr 1; ext a; by_cases h1 : 0 < a <;> by_cases h2 : a < b <;> simp [Set.mem_Ioo, Set.mem_Ioi, h1, h2]
              have hR : ∀ a, 0 < a → ∫⁻ b in Set.Ioi a,
                  ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (a ^ ε / b ^ (ε + 1))) =
                  ∫⁻ b in Set.Ioi (0 : ℝ), (if a < b then
                    ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (a ^ ε / b ^ (ε + 1))) else 0) := by
                intro a ha
                rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi,
                  ← MeasureTheory.lintegral_indicator measurableSet_Ioi]
                congr 1; ext b
                by_cases h2 : a < b
                · have h1 : 0 < b := lt_trans ha h2; simp [Set.mem_Ioi, h1, h2]
                · by_cases h1 : 0 < b <;> simp [Set.mem_Ioi, h1, h2]
              simp_rw [hL]
              rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hR]
              refine MeasureTheory.lintegral_lintegral_swap ?_
              have hmeas : Measurable (fun p : ℝ × ℝ =>
                  if p.2 < p.1 then
                    ENNReal.ofReal ((1 / 2 : ℝ) * (p.2 ^ (t - 1) * u p.2) * (p.2 ^ ε / p.1 ^ (ε + 1)))
                  else 0) :=
                Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop) measurable_const
              exact hmeas.aemeasurable
            rw [hswap]
            have hinner : ∀ a : ℝ, 0 < a →
                ∫⁻ b in Set.Ioi a,
                  ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (a ^ ε / b ^ (ε + 1))) =
                ENNReal.ofReal (1 / (2 * ε)) * ENNReal.ofReal (a ^ (t - 1) * u a) := by
              intro a ha
              have hcongr_b : ∫⁻ b in Set.Ioi a,
                  ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * (a ^ ε / b ^ (ε + 1))) =
                  ∫⁻ b in Set.Ioi a,
                    ENNReal.ofReal ((1 / 2 : ℝ) * (a ^ (t - 1) * u a) * a ^ ε) *
                      ENNReal.ofReal (b ^ (-(ε + 1))) := by
                refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun b hb => ?_)
                rw [← ENNReal.ofReal_mul (by have := hu_nn a; positivity)]
                congr 1
                rw [Real.rpow_neg (le_trans ha.le (le_of_lt hb))]
                ring
              rw [hcongr_b, MeasureTheory.lintegral_const_mul _ (by fun_prop),
                lintegral_Ioi_rpow_neg (s := ε + 1) (by linarith) ha,
                ← ENNReal.ofReal_mul (by have := hu_nn a; positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have h1 : ε + 1 - 1 = ε := by ring
              have h2 : 1 - (ε + 1) = -ε := by ring
              rw [h1, h2, Real.rpow_neg ha.le]
              have haε : a ^ ε ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha _)
              field_simp [haε, ne_of_gt hε0]
            rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner,
              MeasureTheory.lintegral_const_mul _ (by fun_prop), hIu,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
      _ = ENNReal.ofReal (1 / (ε * t)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine le_trans (add_le_add hterm1 hterm2) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith

private lemma hls_unit_bound {N : ℕ} {α : ℝ} (hN : 0 < N) (hα0 : 0 < α) (hαN : α < (N : ℝ)) :
    let X := EuclideanSpace ℝ (Fin N)
    let μ : MeasureTheory.Measure X := MeasureTheory.volume
    let t_real : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
    let t := ENNReal.ofReal t_real
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ f g : X → ℝ,
      Measurable f → Measurable g → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      MeasureTheory.eLpNorm f t μ = 1 → MeasureTheory.eLpNorm g t μ = 1 →
      ∫⁻ z : X × X,
        ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2) *
          ENNReal.ofReal (if z.1 - z.2 = 0 then 0 else ‖z.1 - z.2‖ ^ (α - (N : ℝ))) ∂(μ.prod μ)
        ≤ ENNReal.ofReal C₀ := by
  intro X μ t_real t
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNα_pos : (0 : ℝ) < (N : ℝ) + α := by linarith
  have ht_gt1 : 1 < t_real := by
    show 1 < 2 * (N : ℝ) / ((N : ℝ) + α)
    rw [one_lt_div hNα_pos]; linarith
  have ht_lt2 : t_real < 2 := by
    show 2 * (N : ℝ) / ((N : ℝ) + α) < 2
    rw [div_lt_iff₀ hNα_pos]; linarith
  have ht_pos : 0 < t_real := lt_trans zero_lt_one ht_gt1
  let ω : ℝ := (μ (Metric.ball (0 : X) 1)).toReal
  have hω_pos : 0 < ω := by
    have hpos : 0 < μ (Metric.ball (0 : X) 1) :=
      Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self one_pos⟩
    exact ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt MeasureTheory.measure_ball_lt_top)
  let C_set : ℝ := ((N : ℝ) / α) * ω ^ (1 - α / (N : ℝ))
  have hCset_pos : 0 < C_set := mul_pos (div_pos hN_pos hα0) (Real.rpow_pos_of_pos hω_pos _)
  let ε : ℝ := min ((1 - t_real / 2) / 2) ((1 - t_real * α / (N : ℝ)) / 2)
  have hε_pos : 0 < ε := by
    refine lt_min ?_ ?_
    · linarith
    · have h1 : t_real * α / (N : ℝ) = 2 * α / ((N : ℝ) + α) := by
        simp only [t_real]; field_simp [ne_of_gt hN_pos, ne_of_gt hNα_pos]
      have h2 : 2 * α / ((N : ℝ) + α) < 1 := by rw [div_lt_one hNα_pos]; linarith
      linarith
  have hε_le1 : ε ≤ (1 - t_real / 2) / 2 := min_le_left _ _
  have hε_le2 : ε ≤ (1 - t_real * α / (N : ℝ)) / 2 := min_le_right _ _
  refine ⟨C_set * (2 / (ε * t_real)), mul_pos hCset_pos (div_pos two_pos (mul_pos hε_pos ht_pos)), ?_⟩
  intro f g hf_meas hg_meas hf_nn hg_nn hf_norm hg_norm
  let u : ℝ → ℝ := fun a => (μ {x : X | a < f x}).toReal
  let v : ℝ → ℝ := fun b => (μ {y : X | b < g y}).toReal
  have hu_meas : Measurable u :=
    ENNReal.measurable_toReal.comp (Antitone.measurable (fun a b hab =>
      MeasureTheory.measure_mono (fun x hx => lt_of_le_of_lt hab hx)))
  have hv_meas : Measurable v :=
    ENNReal.measurable_toReal.comp (Antitone.measurable (fun a b hab =>
      MeasureTheory.measure_mono (fun y hy => lt_of_le_of_lt hab hy)))
  have ht_ne0 : t ≠ 0 := by simp [t, ht_pos]
  have ht_ne_top : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have htf_int : ∫⁻ x, ENNReal.ofReal (f x) ^ t_real ∂μ = 1 := by
    have h1 := MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm ht_ne0 ht_ne_top (f := f) (μ := μ)
    rw [hf_norm, ENNReal.toReal_ofReal ht_pos.le] at h1
    have h3 : ((∫⁻ x, ‖f x‖ₑ ^ t_real ∂μ) ^ (1 / t_real)) ^ t_real = 1 ^ t_real :=
      congrArg (fun z : ENNReal => z ^ t_real) h1.symm
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt ht_pos), ENNReal.rpow_one,
      ENNReal.one_rpow] at h3
    convert h3 using 2 with x
    rw [Real.enorm_eq_ofReal (hf_nn x)]
  have htg_int : ∫⁻ y, ENNReal.ofReal (g y) ^ t_real ∂μ = 1 := by
    have h1 := MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm ht_ne0 ht_ne_top (f := g) (μ := μ)
    rw [hg_norm, ENNReal.toReal_ofReal ht_pos.le] at h1
    have h3 : ((∫⁻ y, ‖g y‖ₑ ^ t_real ∂μ) ^ (1 / t_real)) ^ t_real = 1 ^ t_real :=
      congrArg (fun z : ENNReal => z ^ t_real) h1.symm
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt ht_pos), ENNReal.rpow_one,
      ENNReal.one_rpow] at h3
    convert h3 using 2 with y
    rw [Real.enorm_eq_ofReal (hg_nn y)]
  have hmarkov_f : ∀ a > 0, ENNReal.ofReal (a ^ t_real) * μ {x : X | a < f x} ≤ 1 := by
    intro a ha
    rw [← htf_int]
    have hsub : {x : X | a < f x} ⊆ {x : X | ENNReal.ofReal (a ^ t_real) ≤ ENNReal.ofReal (f x) ^ t_real} := by
      intro x hx
      rw [Set.mem_setOf_eq, ← ENNReal.ofReal_rpow_of_nonneg (hf_nn x) ht_pos.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ha.le (le_of_lt hx) ht_pos.le)
    calc ENNReal.ofReal (a ^ t_real) * μ {x : X | a < f x}
        ≤ ENNReal.ofReal (a ^ t_real) * μ {x : X | ENNReal.ofReal (a ^ t_real) ≤ ENNReal.ofReal (f x) ^ t_real} :=
          mul_le_mul_left' (MeasureTheory.measure_mono hsub) _
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ^ t_real ∂μ :=
          MeasureTheory.mul_meas_ge_le_lintegral₀ (by fun_prop) _
  have hmarkov_g : ∀ b > 0, ENNReal.ofReal (b ^ t_real) * μ {y : X | b < g y} ≤ 1 := by
    intro b hb
    rw [← htg_int]
    have hsub : {y : X | b < g y} ⊆ {y : X | ENNReal.ofReal (b ^ t_real) ≤ ENNReal.ofReal (g y) ^ t_real} := by
      intro y hy
      rw [Set.mem_setOf_eq, ← ENNReal.ofReal_rpow_of_nonneg (hg_nn y) ht_pos.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hb.le (le_of_lt hy) ht_pos.le)
    calc ENNReal.ofReal (b ^ t_real) * μ {y : X | b < g y}
        ≤ ENNReal.ofReal (b ^ t_real) * μ {y : X | ENNReal.ofReal (b ^ t_real) ≤ ENNReal.ofReal (g y) ^ t_real} :=
          mul_le_mul_left' (MeasureTheory.measure_mono hsub) _
      _ ≤ ∫⁻ y, ENNReal.ofReal (g y) ^ t_real ∂μ :=
          MeasureTheory.mul_meas_ge_le_lintegral₀ (by fun_prop) _
  have hu_fin : ∀ a > 0, μ {x : X | a < f x} < ⊤ := fun a ha => by
    have ha_pos : 0 < ENNReal.ofReal (a ^ t_real) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha _)
    exact lt_of_le_of_lt (ENNReal.le_div_iff_mul_le (Or.inl ha_pos.ne') (Or.inl ENNReal.ofReal_ne_top) |>.mpr
      (by rw [mul_comm]; exact hmarkov_f a ha)) (ENNReal.div_lt_top ENNReal.one_ne_top ha_pos.ne')
  have hv_fin : ∀ b > 0, μ {y : X | b < g y} < ⊤ := fun b hb => by
    have hb_pos : 0 < ENNReal.ofReal (b ^ t_real) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb _)
    exact lt_of_le_of_lt (ENNReal.le_div_iff_mul_le (Or.inl hb_pos.ne') (Or.inl ENNReal.ofReal_ne_top) |>.mpr
      (by rw [mul_comm]; exact hmarkov_g b hb)) (ENNReal.div_lt_top ENNReal.one_ne_top hb_pos.ne')
  have hFa_le : ∀ a > 0, a * (u a) ^ (1 / t_real) ≤ 1 := by
    intro a ha
    have hreal : a ^ t_real * u a ≤ 1 := by
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (hmarkov_f a ha)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ha.le _), ENNReal.toReal_one] at h1
      exact h1
    have h2 : (a * (u a) ^ (1 / t_real)) ^ t_real ≤ 1 := by
      rw [Real.mul_rpow ha.le (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel (ne_of_gt ht_pos), Real.rpow_one]
      exact hreal
    by_contra hgt; push Not at hgt
    have := Real.one_lt_rpow hgt ht_pos; linarith
  have hGb_le : ∀ b > 0, b * (v b) ^ (1 / t_real) ≤ 1 := by
    intro b hb
    have hreal : b ^ t_real * v b ≤ 1 := by
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (hmarkov_g b hb)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hb.le _), ENNReal.toReal_one] at h1
      exact h1
    have h2 : (b * (v b) ^ (1 / t_real)) ^ t_real ≤ 1 := by
      rw [Real.mul_rpow hb.le (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel (ne_of_gt ht_pos), Real.rpow_one]
      exact hreal
    by_contra hgt; push Not at hgt
    have := Real.one_lt_rpow hgt ht_pos; linarith
  have hlayer_u : ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (a ^ (t_real - 1) * u a) =
      ENNReal.ofReal (1 / t_real) := by
    have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (Filter.Eventually.of_forall hf_nn) hf_meas.aemeasurable ht_pos
    have h1 : ∫⁻ x, ENNReal.ofReal (f x ^ t_real) ∂μ = 1 := by
      convert htf_int using 2 with x
      exact ENNReal.ofReal_rpow_of_nonneg (hf_nn x) ht_pos.le
    rw [h1] at hlc
    have h3 : ENNReal.ofReal t_real * ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (a ^ (t_real - 1) * u a) = 1 := by
      rw [← MeasureTheory.lintegral_const_mul _ (by fun_prop)]
      rw [← hlc]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun a ha => ?_)
      rw [ENNReal.ofReal_mul ht_pos.le, mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
      congr 2
      exact (ENNReal.ofReal_toReal (ne_of_lt (hu_fin a ha))).symm
    have ht_enn : ENNReal.ofReal t_real ≠ 0 := (ENNReal.ofReal_pos.mpr ht_pos).ne'
    have h4 := congrArg (fun z => ENNReal.ofReal (1 / t_real) * z) h3
    simp only [mul_one, ← mul_assoc] at h4
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (ne_of_gt ht_pos),
      ENNReal.ofReal_one, one_mul] at h4
    exact h4
  have hlayer_v : ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (b ^ (t_real - 1) * v b) =
      ENNReal.ofReal (1 / t_real) := by
    have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (Filter.Eventually.of_forall hg_nn) hg_meas.aemeasurable ht_pos
    have h1 : ∫⁻ y, ENNReal.ofReal (g y ^ t_real) ∂μ = 1 := by
      convert htg_int using 2 with y
      exact ENNReal.ofReal_rpow_of_nonneg (hg_nn y) ht_pos.le
    rw [h1] at hlc
    have h3 : ENNReal.ofReal t_real * ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (b ^ (t_real - 1) * v b) = 1 := by
      rw [← MeasureTheory.lintegral_const_mul _ (by fun_prop)]
      rw [← hlc]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun b hb => ?_)
      rw [ENNReal.ofReal_mul ht_pos.le, mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
      congr 2
      exact (ENNReal.ofReal_toReal (ne_of_lt (hv_fin b hb))).symm
    have h4 := congrArg (fun z => ENNReal.ofReal (1 / t_real) * z) h3
    simp only [mul_one, ← mul_assoc] at h4
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (ne_of_gt ht_pos),
      ENNReal.ofReal_one, one_mul] at h4
    exact h4
  -- Layer-cake expansion of f(z.1) * g(z.2)
  have hlc_pt : ∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal r = ∫⁻ a in Set.Ioi (0 : ℝ), (if a < r then (1 : ENNReal) else 0) := by
    intro r hr
    have h1 : ∫⁻ a in Set.Ioi (0 : ℝ), (if a < r then (1 : ENNReal) else 0) =
        ∫⁻ a in Set.Ioo (0 : ℝ) r, (1 : ENNReal) := by
      rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi,
        ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
      congr 1; ext a; by_cases h1 : 0 < a <;> by_cases h2 : a < r <;> simp [Set.mem_Ioi, Set.mem_Ioo, h1, h2]
    rw [h1, MeasureTheory.setLIntegral_one, Real.volume_Ioo, sub_zero]
  have htonelli : ∫⁻ z : X × X,
      ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2) *
        ENNReal.ofReal (if z.1 - z.2 = 0 then 0 else ‖z.1 - z.2‖ ^ (α - (N : ℝ))) ∂(μ.prod μ) =
      ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioi (0 : ℝ),
        ∫⁻ z : X × X,
          {x : X | a < f x}.indicator (fun _ => (1 : ENNReal)) z.1 *
          {y : X | b < g y}.indicator (fun _ => 1) z.2 *
          ENNReal.ofReal (if z.1 - z.2 = 0 then 0 else ‖z.1 - z.2‖ ^ (α - (N : ℝ))) ∂(μ.prod μ) := by
    let K : X × X → ENNReal := fun z =>
      ENNReal.ofReal (if z.1 - z.2 = 0 then 0 else ‖z.1 - z.2‖ ^ (α - (N : ℝ)))
    have hK_meas : Measurable K := by
      refine ENNReal.measurable_ofReal.comp ?_
      exact Measurable.ite (measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const)
        measurable_const ((measurable_fst.sub measurable_snd).norm.pow_const _)
    have hstep1 : ∀ z : X × X, ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2) * K z =
        ∫⁻ a in Set.Ioi (0 : ℝ),
          ({x : X | a < f x}.indicator (fun _ => (1 : ENNReal)) z.1 * (ENNReal.ofReal (g z.2) * K z)) := by
      intro z
      rw [hlc_pt (f z.1) (hf_nn z.1), mul_assoc, ← MeasureTheory.lintegral_mul_const]
      · congr 1; ext a; by_cases h : a < f z.1 <;> simp [h]
      · exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
    simp_rw [hstep1]
    have hmeas1 : Measurable (fun p : (X × X) × ℝ =>
        {x : X | p.2 < f x}.indicator (fun _ => (1 : ENNReal)) p.1.1 * (ENNReal.ofReal (g p.1.2) * K p.1)) := by
      have hind : Measurable (fun p : (X × X) × ℝ =>
          if p.2 < f p.1.1 then (1 : ENNReal) else 0) :=
        Measurable.ite (measurableSet_lt measurable_snd (hf_meas.comp (measurable_fst.comp measurable_fst)))
          measurable_const measurable_const
      have heq : (fun p : (X × X) × ℝ =>
          {x : X | p.2 < f x}.indicator (fun _ => (1 : ENNReal)) p.1.1) =
          (fun p : (X × X) × ℝ => if p.2 < f p.1.1 then (1 : ENNReal) else 0) := by
        ext p; by_cases h : p.2 < f p.1.1 <;> simp [h]
      rw [heq]
      exact hind.mul ((ENNReal.measurable_ofReal.comp (hg_meas.comp (measurable_snd.comp measurable_fst))).mul
        (hK_meas.comp measurable_fst))
    rw [MeasureTheory.lintegral_lintegral_swap hmeas1.aemeasurable]
    congr 1; ext a
    have hstep2 : ∀ z : X × X,
        {x : X | a < f x}.indicator (fun _ => (1 : ENNReal)) z.1 * (ENNReal.ofReal (g z.2) * K z) =
        ∫⁻ b in Set.Ioi (0 : ℝ),
          ({x : X | a < f x}.indicator (fun _ => (1 : ENNReal)) z.1 *
           {y : X | b < g y}.indicator (fun _ => 1) z.2 * K z) := by
      intro z
      rw [hlc_pt (g z.2) (hg_nn z.2)]
      have hpull : {x : X | a < f x}.indicator (fun _ => (1 : ENNReal)) z.1 *
          ((∫⁻ b in Set.Ioi (0 : ℝ), if b < g z.2 then 1 else 0) * K z) =
          ∫⁻ b in Set.Ioi (0 : ℝ),
            {x : X | a < f x}.indicator (fun _ => (1 : ENNReal)) z.1 *
            ((if b < g z.2 then (1 : ENNReal) else 0) * K z) := by
        rw [← MeasureTheory.lintegral_mul_const _
          (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const),
          ← MeasureTheory.lintegral_const_mul _
          ((Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const).mul measurable_const)]
      rw [hpull]
      congr 1; ext b; by_cases h : b < g z.2 <;> simp [h, mul_assoc]
    simp_rw [hstep2]
    have hmeas2 : Measurable (fun p : (X × X) × ℝ =>
        {x : X | a < f x}.indicator (fun _ => (1 : ENNReal)) p.1.1 *
        {y : X | p.2 < g y}.indicator (fun _ => 1) p.1.2 * K p.1) := by
      have hind1 : Measurable (fun p : (X × X) × ℝ =>
          {x : X | a < f x}.indicator (fun _ => (1 : ENNReal)) p.1.1) :=
        (measurable_const.indicator (measurableSet_lt measurable_const hf_meas)).comp
          (measurable_fst.comp measurable_fst)
      have hind2 : Measurable (fun p : (X × X) × ℝ =>
          {y : X | p.2 < g y}.indicator (fun _ => (1 : ENNReal)) p.1.2) := by
        have heq : (fun p : (X × X) × ℝ =>
            {y : X | p.2 < g y}.indicator (fun _ => (1 : ENNReal)) p.1.2) =
            (fun p : (X × X) × ℝ => if p.2 < g p.1.2 then (1 : ENNReal) else 0) := by
          ext p; by_cases h : p.2 < g p.1.2 <;> simp [h]
        rw [heq]
        exact Measurable.ite (measurableSet_lt measurable_snd (hg_meas.comp (measurable_snd.comp measurable_fst)))
          measurable_const measurable_const
      exact (hind1.mul hind2).mul (hK_meas.comp measurable_fst)
    exact MeasureTheory.lintegral_lintegral_swap hmeas2.aemeasurable
  rw [htonelli]
  have hp_bounds : α / (N : ℝ) ≤ (1 - ε) / t_real ∧ (1 - ε) / t_real ≤ 1 ∧
      α / (N : ℝ) ≤ (1 + ε) / t_real ∧ (1 + ε) / t_real ≤ 1 ∧
      (1 + ε) / t_real + (1 - ε) / t_real = 1 + α / (N : ℝ) := by
    have hsum : (1 + ε) / t_real + (1 - ε) / t_real = 1 + α / (N : ℝ) := by
      simp only [t_real]; field_simp [ne_of_gt hN_pos, ne_of_gt hNα_pos]; ring
    have h1 : α / (N : ℝ) ≤ (1 - ε) / t_real := by
      rw [le_div_iff₀ ht_pos]; linarith
    have h2 : (1 + ε) / t_real ≤ 1 := by
      rw [div_le_one ht_pos]; linarith
    refine ⟨h1, by linarith [div_le_div_of_nonneg_right (by linarith : 1 - ε ≤ 1 + ε) ht_pos.le],
      le_trans h1 (div_le_div_of_nonneg_right (by linarith : 1 - ε ≤ 1 + ε) ht_pos.le), h2, hsum⟩
  calc _ ≤ ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioi (0 : ℝ),
        ENNReal.ofReal C_set *
          ENNReal.ofReal (if b ≤ a then (u a) ^ ((1 + ε) / t_real) * (v b) ^ ((1 - ε) / t_real)
            else (u a) ^ ((1 - ε) / t_real) * (v b) ^ ((1 + ε) / t_real)) := by
        refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioi ?_
        filter_upwards with a ha
        refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioi ?_
        filter_upwards with b hb
        refine le_trans (set_pair_bound hN hα0 hαN {x | a < f x} {y | b < g y}
          (measurableSet_lt measurable_const hf_meas) (measurableSet_lt measurable_const hg_meas)
          (hu_fin a ha) (hv_fin b hb)) ?_
        rw [← ENNReal.ofReal_mul hCset_pos.le]
        apply ENNReal.ofReal_le_ofReal
        have hrew : ((N : ℝ) / α) * ω ^ (1 - α / (N : ℝ)) * min (u a) (v b) *
            (max (u a) (v b)) ^ (α / (N : ℝ)) =
            C_set * (min (u a) (v b) * (max (u a) (v b)) ^ (α / (N : ℝ))) := by ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ hCset_pos.le
        by_cases hba : b ≤ a
        · rw [if_pos hba]
          exact min_mul_max_rpow_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by positivity)
            hp_bounds.2.2.1 hp_bounds.2.2.2.1 hp_bounds.1 hp_bounds.2.1 hp_bounds.2.2.2.2
        · rw [if_neg hba]
          exact min_mul_max_rpow_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by positivity)
            hp_bounds.1 hp_bounds.2.1 hp_bounds.2.2.1 hp_bounds.2.2.2.1
            (by linarith [hp_bounds.2.2.2.2])
    _ = ENNReal.ofReal C_set * ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (if b ≤ a then (u a) ^ ((1 + ε) / t_real) * (v b) ^ ((1 - ε) / t_real)
            else (u a) ^ ((1 - ε) / t_real) * (v b) ^ ((1 + ε) / t_real)) := by
        have hpull : ∀ a, ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal C_set *
            ENNReal.ofReal (if b ≤ a then (u a) ^ ((1 + ε) / t_real) * (v b) ^ ((1 - ε) / t_real)
              else (u a) ^ ((1 - ε) / t_real) * (v b) ^ ((1 + ε) / t_real)) =
            ENNReal.ofReal C_set * ∫⁻ b in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (if b ≤ a then (u a) ^ ((1 + ε) / t_real) * (v b) ^ ((1 - ε) / t_real)
              else (u a) ^ ((1 - ε) / t_real) * (v b) ^ ((1 + ε) / t_real)) := by
          intro a
          refine MeasureTheory.lintegral_const_mul _ ?_
          exact ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_le measurable_id measurable_const)
            (by fun_prop) (by fun_prop))
        simp_rw [hpull]
        refine MeasureTheory.lintegral_const_mul _ ?_
        have hmeas : Measurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal (if p.2 ≤ p.1 then (u p.1) ^ ((1 + ε) / t_real) * (v p.2) ^ ((1 - ε) / t_real)
              else (u p.1) ^ ((1 - ε) / t_real) * (v p.2) ^ ((1 + ε) / t_real))) :=
          ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
            (by fun_prop) (by fun_prop))
        exact hmeas.lintegral_prod_right'
    _ ≤ ENNReal.ofReal C_set * ENNReal.ofReal (2 / (ε * t_real)) :=
        mul_le_mul_left' (one_dim_kernel_bound ht_gt1 ht_lt2 hε_pos hε_le1
          hu_meas hv_meas (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
          hFa_le hGb_le hlayer_u hlayer_v) _
    _ = ENNReal.ofReal (C_set * (2 / (ε * t_real))) := (ENNReal.ofReal_mul hCset_pos.le).symm

end V2H1Proof

theorem Conjectures.Tfc.V2H1 : (by
    classical
    exact ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N : ℝ) →
      let X := EuclideanSpace ℝ (Fin N)
      let μ : MeasureTheory.Measure X := MeasureTheory.volume
      let A : ℝ := Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2))
      let k := fun z : X => if z = 0 then (0 : ℝ) else A * ‖z‖ ^ (α - (N : ℝ))
      let pair := fun (f g : X → ℝ) => MeasureTheory.integral μ (fun x =>
        f x * MeasureTheory.integral μ (fun y => k (x-y) * g y))
      let t := ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) + α))
      let normT := fun f : X → ℝ => (MeasureTheory.eLpNorm f t μ).toReal
      ∃ C : ℝ, 0 < C ∧ ∀ f g : X → ℝ,
        MeasureTheory.MemLp f t μ → MeasureTheory.MemLp g t μ →
        MeasureTheory.Integrable (fun z : X × X => k (z.1-z.2) * (f z.1 * g z.2)) (μ.prod μ) ∧
        |pair f g| ≤ C * normT f * normT g ∧
        |pair f f - pair g g| ≤ C * normT (fun x => f x-g x) * (normT f + normT g)) := by
  classical
  dsimp only
  intro N α hN hα0 hαN
  set X := EuclideanSpace ℝ (Fin N)
  set μ : MeasureTheory.Measure X := MeasureTheory.volume
  set A : ℝ := Real.Gamma (((N : ℝ) - α) / 2) /
    (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2))
  set k : X → ℝ := fun z => if z = 0 then (0 : ℝ) else A * ‖z‖ ^ (α - (N : ℝ))
  set pair : (X → ℝ) → (X → ℝ) → ℝ := fun f g =>
    MeasureTheory.integral μ (fun x => f x * MeasureTheory.integral μ (fun y => k (x - y) * g y))
  set t_real : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
  set t : ENNReal := ENNReal.ofReal t_real
  set normT : (X → ℝ) → ℝ := fun f => (MeasureTheory.eLpNorm f t μ).toReal
  have hA_pos : 0 < A := by
    apply div_pos
    · exact Real.Gamma_pos_of_pos (by linarith)
    · apply mul_pos
      · exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos two_pos _)
      · exact Real.Gamma_pos_of_pos (by linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNα_pos : (0 : ℝ) < (N : ℝ) + α := by linarith
  have ht_ge1 : (1 : ENNReal) ≤ t := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    show 1 ≤ 2 * (N : ℝ) / ((N : ℝ) + α)
    rw [one_le_div hNα_pos]; linarith
  have ht_ne0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht_ge1)
  have ht_ne_top : t ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := V2H1Proof.hls_unit_bound hN hα0 hαN
  refine ⟨A * C₀, mul_pos hA_pos hC₀_pos, ?_⟩
  have hK_meas : Measurable k := by
    refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const (measurable_const.mul (measurable_norm.pow_const _))
  have hmain : ∀ f g : X → ℝ, MeasureTheory.MemLp f t μ → MeasureTheory.MemLp g t μ →
      MeasureTheory.Integrable (fun z : X × X => k (z.1 - z.2) * (f z.1 * g z.2)) (μ.prod μ) ∧
      |pair f g| ≤ (A * C₀) * normT f * normT g := by
    intro f g hf hg
    have hae_f := hf.aestronglyMeasurable
    have hae_g := hg.aestronglyMeasurable
    have hprod_meas : MeasureTheory.AEStronglyMeasurable
        (fun z : X × X => k (z.1 - z.2) * (f z.1 * g z.2)) (μ.prod μ) := by
      have hk : MeasureTheory.AEStronglyMeasurable (fun z : X × X => k (z.1 - z.2)) (μ.prod μ) :=
        (hK_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      have hf' : MeasureTheory.AEStronglyMeasurable (fun z : X × X => f z.1) (μ.prod μ) :=
        hae_f.comp_fst
      have hg' : MeasureTheory.AEStronglyMeasurable (fun z : X × X => g z.2) (μ.prod μ) :=
        hae_g.comp_snd
      exact hk.mul (hf'.mul hg')
    have hlint : ∫⁻ z : X × X, ‖k (z.1 - z.2) * (f z.1 * g z.2)‖ₑ ∂(μ.prod μ) ≤
        ENNReal.ofReal ((A * C₀) * normT f * normT g) := by
      by_cases hnf : MeasureTheory.eLpNorm f t μ = 0
      · have hf0 : f =ᵐ[μ] 0 := (MeasureTheory.eLpNorm_eq_zero_iff hae_f ht_ne0).mp hnf
        have hzero : (fun z : X × X => ‖k (z.1 - z.2) * (f z.1 * g z.2)‖ₑ) =ᵐ[μ.prod μ] 0 := by
          filter_upwards [MeasureTheory.Measure.ae_prod_of_ae_fst hf0] with z hz
          simp [hz]
        rw [MeasureTheory.lintegral_congr_ae hzero]
        simp
      · by_cases hng : MeasureTheory.eLpNorm g t μ = 0
        · have hg0 : g =ᵐ[μ] 0 := (MeasureTheory.eLpNorm_eq_zero_iff hae_g ht_ne0).mp hng
          have hzero : (fun z : X × X => ‖k (z.1 - z.2) * (f z.1 * g z.2)‖ₑ) =ᵐ[μ.prod μ] 0 := by
            filter_upwards [MeasureTheory.Measure.ae_prod_of_ae_snd hg0] with z hz
            simp [hz]
          rw [MeasureTheory.lintegral_congr_ae hzero]
          simp
        · have hnf_pos : 0 < normT f := ENNReal.toReal_pos hnf (ne_of_lt hf.2)
          have hng_pos : 0 < normT g := ENNReal.toReal_pos hng (ne_of_lt hg.2)
          let f' : X → ℝ := fun x => (normT f)⁻¹ * |hae_f.mk f x|
          let g' : X → ℝ := fun y => (normT g)⁻¹ * |hae_g.mk g y|
          have hf'_meas : Measurable f' :=
            measurable_const.mul hae_f.stronglyMeasurable_mk.measurable.abs
          have hg'_meas : Measurable g' :=
            measurable_const.mul hae_g.stronglyMeasurable_mk.measurable.abs
          have hf'_nn : ∀ x, 0 ≤ f' x := fun x => mul_nonneg (inv_nonneg.mpr hnf_pos.le) (abs_nonneg _)
          have hg'_nn : ∀ y, 0 ≤ g' y := fun y => mul_nonneg (inv_nonneg.mpr hng_pos.le) (abs_nonneg _)
          have hf'_norm : MeasureTheory.eLpNorm f' t μ = 1 := by
            have h1 : MeasureTheory.eLpNorm (fun x => |hae_f.mk f x|) t μ = MeasureTheory.eLpNorm f t μ := by
              rw [MeasureTheory.eLpNorm_congr_ae hae_f.ae_eq_mk.symm]
              exact MeasureTheory.eLpNorm_congr_norm_ae (Filter.Eventually.of_forall (fun x => by simp))
            have h2 : MeasureTheory.eLpNorm f' t μ =
                ENNReal.ofReal (normT f)⁻¹ * MeasureTheory.eLpNorm (fun x => |hae_f.mk f x|) t μ := by
              have := MeasureTheory.eLpNorm_const_smul (normT f)⁻¹ (fun x => |hae_f.mk f x|) t μ
              simpa [f', Real.enorm_eq_ofReal (inv_nonneg.mpr hnf_pos.le)] using this
            rw [h2, h1, ← ENNReal.ofReal_toReal (ne_of_lt hf.2), ← ENNReal.ofReal_mul (inv_nonneg.mpr hnf_pos.le),
              inv_mul_cancel₀ (ne_of_gt hnf_pos), ENNReal.ofReal_one]
          have hg'_norm : MeasureTheory.eLpNorm g' t μ = 1 := by
            have h1 : MeasureTheory.eLpNorm (fun y => |hae_g.mk g y|) t μ = MeasureTheory.eLpNorm g t μ := by
              rw [MeasureTheory.eLpNorm_congr_ae hae_g.ae_eq_mk.symm]
              exact MeasureTheory.eLpNorm_congr_norm_ae (Filter.Eventually.of_forall (fun y => by simp))
            have h2 : MeasureTheory.eLpNorm g' t μ =
                ENNReal.ofReal (normT g)⁻¹ * MeasureTheory.eLpNorm (fun y => |hae_g.mk g y|) t μ := by
              have := MeasureTheory.eLpNorm_const_smul (normT g)⁻¹ (fun y => |hae_g.mk g y|) t μ
              simpa [g', Real.enorm_eq_ofReal (inv_nonneg.mpr hng_pos.le)] using this
            rw [h2, h1, ← ENNReal.ofReal_toReal (ne_of_lt hg.2), ← ENNReal.ofReal_mul (inv_nonneg.mpr hng_pos.le),
              inv_mul_cancel₀ (ne_of_gt hng_pos), ENNReal.ofReal_one]
          have hae_eq : (fun z : X × X => ‖k (z.1 - z.2) * (f z.1 * g z.2)‖ₑ) =ᵐ[μ.prod μ]
              (fun z : X × X => ENNReal.ofReal (A * normT f * normT g) *
                (ENNReal.ofReal (f' z.1) * ENNReal.ofReal (g' z.2) *
                  ENNReal.ofReal (if z.1 - z.2 = 0 then 0 else ‖z.1 - z.2‖ ^ (α - (N : ℝ))))) := by
            filter_upwards [MeasureTheory.Measure.ae_prod_of_ae_fst hae_f.ae_eq_mk,
              MeasureTheory.Measure.ae_prod_of_ae_snd hae_g.ae_eq_mk] with z hzf hzg
            rw [hzf, hzg]
            have h1 : ‖k (z.1 - z.2) * (hae_f.mk f z.1 * hae_g.mk g z.2)‖ₑ =
                ENNReal.ofReal (|k (z.1 - z.2)| * (|hae_f.mk f z.1| * |hae_g.mk g z.2|)) := by
              rw [← Real.enorm_eq_ofReal (by positivity)]
              simp [Real.enorm_eq_ofReal_abs, abs_mul]
            rw [h1, ← ENNReal.ofReal_mul (hf'_nn z.1),
              ← ENNReal.ofReal_mul (mul_nonneg (hf'_nn z.1) (hg'_nn z.2)),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            by_cases hz0 : z.1 - z.2 = 0
            · simp [k, hz0]
            · simp only [k, if_neg hz0, abs_mul, abs_of_pos hA_pos,
                abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), f', g']
              field_simp [ne_of_gt hnf_pos, ne_of_gt hng_pos]
              ring
          rw [MeasureTheory.lintegral_congr_ae hae_eq,
            MeasureTheory.lintegral_const_mul _ (by
              have hk0 : Measurable (fun z : X × X =>
                  ENNReal.ofReal (if z.1 - z.2 = 0 then 0 else ‖z.1 - z.2‖ ^ (α - (N : ℝ)))) :=
                ENNReal.measurable_ofReal.comp (Measurable.ite
                  (measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const)
                  measurable_const ((measurable_fst.sub measurable_snd).norm.pow_const _))
              exact ((ENNReal.measurable_ofReal.comp (hf'_meas.comp measurable_fst)).mul
                (ENNReal.measurable_ofReal.comp (hg'_meas.comp measurable_snd))).mul hk0)]
          refine le_trans (mul_le_mul_left' (hC₀ f' g' hf'_meas hg'_meas hf'_nn hg'_nn hf'_norm hg'_norm) _) ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          ring_nf; rfl
    have hint : MeasureTheory.Integrable (fun z : X × X => k (z.1 - z.2) * (f z.1 * g z.2)) (μ.prod μ) :=
      ⟨hprod_meas, lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩
    refine ⟨hint, ?_⟩
    have hpair_eq : pair f g = ∫ z : X × X, k (z.1 - z.2) * (f z.1 * g z.2) ∂(μ.prod μ) := by
      rw [MeasureTheory.integral_prod _ hint]
      simp only [pair]
      congr 1; ext x
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext y; ring
    rw [hpair_eq]
    calc |∫ z : X × X, k (z.1 - z.2) * (f z.1 * g z.2) ∂(μ.prod μ)|
        ≤ ∫ z : X × X, |k (z.1 - z.2) * (f z.1 * g z.2)| ∂(μ.prod μ) :=
          MeasureTheory.abs_integral_le_integral_abs
      _ = (∫⁻ z : X × X, ‖k (z.1 - z.2) * (f z.1 * g z.2)‖ₑ ∂(μ.prod μ)).toReal := by
          rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
            hint.abs.aestronglyMeasurable]
          congr 1; apply MeasureTheory.lintegral_congr
          intro z; simp [Real.enorm_eq_ofReal_abs]
      _ ≤ (ENNReal.ofReal ((A * C₀) * normT f * normT g)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
      _ = (A * C₀) * normT f * normT g :=
          ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (mul_pos hA_pos hC₀_pos).le ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg)
  intro f g hf hg
  obtain ⟨hint_fg, hbound_fg⟩ := hmain f g hf hg
  refine ⟨hint_fg, hbound_fg, ?_⟩
  have hsub : MeasureTheory.MemLp (fun x => f x - g x) t μ := hf.sub hg
  have hadd : MeasureTheory.MemLp (fun x => f x + g x) t μ := hf.add hg
  obtain ⟨hint_ff, _⟩ := hmain f f hf hf
  obtain ⟨hint_gg, _⟩ := hmain g g hg hg
  obtain ⟨hint_gf, _⟩ := hmain g f hg hf
  obtain ⟨hint_sa, hbound_sa⟩ := hmain (fun x => f x - g x) (fun x => f x + g x) hsub hadd
  have hpair_prod : ∀ u v : X → ℝ,
      MeasureTheory.Integrable (fun z : X × X => k (z.1 - z.2) * (u z.1 * v z.2)) (μ.prod μ) →
      pair u v = ∫ z : X × X, k (z.1 - z.2) * (u z.1 * v z.2) ∂(μ.prod μ) := by
    intro u v huv
    rw [MeasureTheory.integral_prod _ huv]
    simp only [pair]
    congr 1; ext x
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext y; ring
  have hsymm : pair f g = pair g f := by
    rw [hpair_prod f g hint_fg, hpair_prod g f hint_gf,
      MeasureTheory.integral_prod _ hint_fg, MeasureTheory.integral_prod_symm _ hint_gf]
    congr 1; ext x; congr 1; ext y
    have hk_even : k (x - y) = k (y - x) := by
      simp only [k, sub_eq_zero, eq_comm, norm_sub_rev]
    rw [hk_even]; ring
  have hdiff_eq : pair f f - pair g g = pair (fun x => f x - g x) (fun x => f x + g x) := by
    rw [hpair_prod f f hint_ff, hpair_prod g g hint_gg, hpair_prod _ _ hint_sa]
    have hfg_eq : ∫ z : X × X, k (z.1 - z.2) * (f z.1 * g z.2) ∂(μ.prod μ) =
        ∫ z : X × X, k (z.1 - z.2) * (g z.1 * f z.2) ∂(μ.prod μ) := by
      rw [← hpair_prod f g hint_fg, ← hpair_prod g f hint_gf, hsymm]
    have hcomb : (fun z : X × X => k (z.1 - z.2) * ((f z.1 - g z.1) * (f z.2 + g z.2))) =
        (fun z : X × X => (k (z.1 - z.2) * (f z.1 * f z.2) - k (z.1 - z.2) * (g z.1 * g z.2)) +
          (k (z.1 - z.2) * (f z.1 * g z.2) - k (z.1 - z.2) * (g z.1 * f z.2))) := by
      ext z; ring
    rw [hcomb, MeasureTheory.integral_add (hint_ff.sub hint_gg) (hint_fg.sub hint_gf),
      MeasureTheory.integral_sub hint_ff hint_gg, MeasureTheory.integral_sub hint_fg hint_gf,
      hfg_eq, sub_self, add_zero]
  rw [hdiff_eq]
  refine le_trans hbound_sa ?_
  have htri : normT (fun x => f x + g x) ≤ normT f + normT g := by
    have hle := MeasureTheory.eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable ht_ge1
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ne_of_lt hf.2, ne_of_lt hg.2⟩) hle
    rw [ENNReal.toReal_add (ne_of_lt hf.2) (ne_of_lt hg.2)] at hto
    exact hto
  exact mul_le_mul_of_nonneg_left htri (mul_nonneg (mul_pos hA_pos hC₀_pos).le ENNReal.toReal_nonneg)
