import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

private lemma integrable_abs_sq_of_memLp_two {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf2 : MeasureTheory.MemLp f 2 MeasureTheory.volume) :
    MeasureTheory.Integrable (fun x => |f x| ^ (2 : ℕ)) MeasureTheory.volume := by
  have hiff := MeasureTheory.integrable_norm_rpow_iff (μ := MeasureTheory.volume)
    (p := (2 : ENNReal)) hf2.aestronglyMeasurable (by norm_num) (by norm_num)
  simpa [Real.norm_eq_abs, Real.rpow_two] using hiff.mpr hf2

private lemma memLp_ofReal_of_memLp_two_of_le_one {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (hf2 : MeasureTheory.MemLp f 2 MeasureTheory.volume)
    (hf1 : ∀ᵐ x, |f x| ≤ 1) (hr : 2 ≤ r) :
    MeasureTheory.MemLp f (ENNReal.ofReal r) MeasureTheory.volume := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume := hf2.aestronglyMeasurable
  have hf_int2 : MeasureTheory.Integrable (fun x => |f x| ^ (2 : ℕ)) MeasureTheory.volume :=
    integrable_abs_sq_of_memLp_two hf2
  have hf_intr : MeasureTheory.Integrable (fun x => ‖f x‖ ^ r) MeasureTheory.volume := by
    refine hf_int2.mono' ?_ ?_
    · exact (hf_meas.norm.aemeasurable.pow_const r).aestronglyMeasurable
    · filter_upwards [hf1] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      calc |f x| ^ r ≤ |f x| ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hx (by norm_num) hr
        _ = |f x| ^ (2 : ℕ) := Real.rpow_two |f x|
  have hiff := MeasureTheory.integrable_norm_rpow_iff (μ := MeasureTheory.volume)
    (p := ENNReal.ofReal r) hf_meas (by simp [hr_pos]) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr_pos.le] at hiff
  exact hiff.mp hf_intr

private lemma memLp_abs_rpow_of_memLp_two_of_le_one {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p t_real : ℝ}
    (hf2 : MeasureTheory.MemLp f 2 MeasureTheory.volume)
    (hf1 : ∀ᵐ x, |f x| ≤ 1) (_hp : 0 < p) (ht : 0 < t_real) (hpt : 2 ≤ p * t_real) :
    MeasureTheory.MemLp (fun x => |f x| ^ p) (ENNReal.ofReal t_real) MeasureTheory.volume := by
  have hf_meas : MeasureTheory.AEStronglyMeasurable (fun x => |f x| ^ p) MeasureTheory.volume :=
    (hf2.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
  have hf_int2 : MeasureTheory.Integrable (fun x => |f x| ^ (2 : ℕ)) MeasureTheory.volume :=
    integrable_abs_sq_of_memLp_two hf2
  have hf_int : MeasureTheory.Integrable (fun x => ‖|f x| ^ p‖ ^ t_real) MeasureTheory.volume := by
    refine hf_int2.mono' ?_ ?_
    · exact (hf_meas.norm.aemeasurable.pow_const t_real).aestronglyMeasurable
    · filter_upwards [hf1] with x hx
      have hnonneg : 0 ≤ |f x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg hnonneg, ← Real.rpow_mul (abs_nonneg _)]
      calc |f x| ^ (p * t_real) ≤ |f x| ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hx (by norm_num) hpt
        _ = |f x| ^ (2 : ℕ) := Real.rpow_two |f x|
  have hiff := MeasureTheory.integrable_norm_rpow_iff (μ := MeasureTheory.volume)
    (p := ENNReal.ofReal t_real) hf_meas (by simp [ht]) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal ht.le] at hiff
  exact hiff.mp hf_int

private lemma ae_abs_le_one_comp_smul {n : ℕ} {z : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (hz1 : ∀ᵐ x, |z x| ≤ 1) (hr : r ≠ 0) :
    ∀ᵐ x, |z (r • x)| ≤ 1 :=
  (MeasureTheory.Measure.quasiMeasurePreserving_smul MeasureTheory.volume hr).ae hz1

private lemma memLp_two_comp_smul {n : ℕ} {z : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (hz2 : MeasureTheory.MemLp z 2 MeasureTheory.volume) (hr : r ≠ 0) :
    MeasureTheory.MemLp (fun x => z (r • x)) 2 MeasureTheory.volume := by
  have hqmp : MeasureTheory.QuasiMeasurePreserving
      (fun x : EuclideanSpace ℝ (Fin n) => r • x) MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.Measure.quasiMeasurePreserving_smul MeasureTheory.volume hr
  have hw_meas : MeasureTheory.AEStronglyMeasurable (fun x => z (r • x)) MeasureTheory.volume :=
    hz2.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hInt_z2 : MeasureTheory.Integrable (fun x => ‖z x‖ ^ (2 : ℝ)) MeasureTheory.volume := by
    simpa [Real.norm_eq_abs, Real.rpow_two] using integrable_abs_sq_of_memLp_two hz2
  have hInt_w2 : MeasureTheory.Integrable (fun x => ‖z (r • x)‖ ^ (2 : ℝ)) MeasureTheory.volume :=
    hInt_z2.comp_smul hr
  have hiff := MeasureTheory.integrable_norm_rpow_iff (μ := MeasureTheory.volume)
    (p := (2 : ENNReal)) hw_meas (by norm_num) (by norm_num)
  simpa using hiff.mp hInt_w2

private lemma v2v1_core
    (n : ℕ) (α p c az dz : ℝ)
    (hn : 2 ≤ n) (hα0 : 0 < α)
    (hp1 : 1 + α / (n : ℝ) < p)
    (hHLS : ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      MeasureTheory.MemLp f (ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) + α))) MeasureTheory.volume →
      MeasureTheory.MemLp g (ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) + α))) MeasureTheory.volume →
      MeasureTheory.Integrable
        (fun xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          c * ‖xy.1 - xy.2‖ ^ (α - (n : ℝ)) * (f xy.1 * g xy.2))
        ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).prod MeasureTheory.volume))
    (q : ℕ → ℝ) (z : EuclideanSpace ℝ (Fin n) → ℝ)
    (hq2 : ∀ j, 2 ≤ q j) (hq_top : Filter.Tendsto q Filter.atTop Filter.atTop)
    (hz2 : MeasureTheory.MemLp z 2 MeasureTheory.volume)
    (hz1 : ∀ᵐ x, |z x| ≤ 1)
    (haz_eq : ∫ x, |z x| ^ 2 = az)
    (_hdz_eq : ∫ x, ∫ y, c * ‖x - y‖ ^ (α - (n : ℝ)) * |z x| ^ p * |z y| ^ p = dz)
    (haz_pos : 0 < az)
    (hP0 : ((n : ℝ) / 2) * az = ((n : ℝ) + α) * dz / (2 * p))
    (hD_scale : ∀ s : ℝ, 0 < s →
      (∫ x, ∫ y, c * ‖x - y‖ ^ (α - (n : ℝ)) * |z (s⁻¹ • x)| ^ p * |z (s⁻¹ • y)| ^ p) =
        s ^ ((n : ℝ) + α) * dz) :
    let X := EuclideanSpace ℝ (Fin n)
    let A := fun f : X → ℝ => ∫ x, |f x| ^ 2
    let B := fun (q' : ℝ) (f : X → ℝ) => ∫ x, |f x| ^ q'
    let D := fun f : X → ℝ => ∫ x, ∫ y, c * ‖x - y‖ ^ (α - (n : ℝ)) * |f x| ^ p * |f y| ^ p
    let finiteEnergy := fun f : X → ℝ => MeasureTheory.Integrable
      (fun xy : X × X => c * ‖xy.1 - xy.2‖ ^ (α - (n : ℝ)) * |f xy.1| ^ p * |f xy.2| ^ p)
      ((MeasureTheory.volume : MeasureTheory.Measure X).prod MeasureTheory.volume)
    let C := fun q' f => A f / 2 + B q' f / q'
    let P := fun q' f => (n : ℝ) * C q' f - ((n : ℝ) + α) * D f / (2 * p)
    let E := fun q' f => C q' f - D f / (2 * p)
    let s := fun j => (1 + 2 * B (q j) z / (q j * az)) ^ (1 / α)
    let w := fun j (x : X) => z ((s j)⁻¹ • x)
    finiteEnergy z ∧ (∀ j, 0 < s j ∧ 0 < A (w j) ∧ (∀ᵐ x, |w j x| ≤ 1) ∧
      MeasureTheory.MemLp (w j) 2 MeasureTheory.volume ∧
      MeasureTheory.MemLp (w j) (ENNReal.ofReal (q j)) MeasureTheory.volume ∧
      finiteEnergy (w j) ∧ P (q j) (w j) = 0) ∧
    Filter.Tendsto s Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun j => E (q j) (w j)) Filter.atTop (nhds (az / 2 - dz / (2 * p))) ∧
    (∀ (e : ℕ → ℝ) (e₀ : ℝ), (∀ j, e j ≤ E (q j) (w j)) →
      Filter.Tendsto e Filter.atTop (nhds e₀) → e₀ ≤ az / 2 - dz / (2 * p)) := by
  intro X A B D finiteEnergy C P E s w
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnα_pos : (0 : ℝ) < (n : ℝ) + α := by linarith
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < α / (n : ℝ) := div_pos hα0 hn_pos
    linarith
  have ht_pos : 0 < 2 * (n : ℝ) / ((n : ℝ) + α) := div_pos (by linarith) hnα_pos
  have hpt : 2 ≤ p * (2 * (n : ℝ) / ((n : ℝ) + α)) := by
    have h1 : ((n : ℝ) + α) / (n : ℝ) < p := by
      have : 1 + α / (n : ℝ) = ((n : ℝ) + α) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
      linarith
    have h2 : (n : ℝ) + α < p * (n : ℝ) := (div_lt_iff₀ hn_pos).mp h1
    have h3 : 2 * ((n : ℝ) + α) < p * (2 * (n : ℝ)) := by linarith
    have h4 : 2 < p * (2 * (n : ℝ)) / ((n : ℝ) + α) := (lt_div_iff₀ hnα_pos).mpr h3
    have h5 : p * (2 * (n : ℝ)) / ((n : ℝ) + α) = p * (2 * (n : ℝ) / ((n : ℝ) + α)) := by ring
    linarith
  have hFE_of : ∀ f : X → ℝ, MeasureTheory.MemLp f 2 MeasureTheory.volume → (∀ᵐ x, |f x| ≤ 1) →
      finiteEnergy f := by
    intro f hf2 hf1
    have hfp : MeasureTheory.MemLp (fun x => |f x| ^ p)
        (ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) + α))) MeasureTheory.volume :=
      memLp_abs_rpow_of_memLp_two_of_le_one hf2 hf1 hp_pos ht_pos hpt
    have h := hHLS (fun x => |f x| ^ p) (fun x => |f x| ^ p) hfp hfp
    simpa [finiteEnergy, mul_assoc] using h
  have hFEz : finiteEnergy z := hFE_of z hz2 hz1
  have hBz_bounds : ∀ j, 0 ≤ B (q j) z ∧ B (q j) z ≤ az := by
    intro j
    have hq_pos : 0 < q j := lt_of_lt_of_le (by norm_num) (hq2 j)
    have hnonneg : 0 ≤ B (q j) z :=
      MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
    have hz_qj : MeasureTheory.MemLp z (ENNReal.ofReal (q j)) MeasureTheory.volume :=
      memLp_ofReal_of_memLp_two_of_le_one hz2 hz1 (hq2 j)
    have hInt_qj : MeasureTheory.Integrable (fun x => |z x| ^ (q j)) MeasureTheory.volume := by
      have hiff := MeasureTheory.integrable_norm_rpow_iff (μ := MeasureTheory.volume)
        (p := ENNReal.ofReal (q j)) hz2.aestronglyMeasurable (by simp [hq_pos]) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hq_pos.le] at hiff
      simpa [Real.norm_eq_abs] using hiff.mpr hz_qj
    have hInt_2 : MeasureTheory.Integrable (fun x => |z x| ^ 2) MeasureTheory.volume :=
      integrable_abs_sq_of_memLp_two hz2
    have hle : B (q j) z ≤ ∫ x, |z x| ^ 2 := by
      refine MeasureTheory.integral_mono_ae hInt_qj hInt_2 ?_
      filter_upwards [hz1] with x hx
      calc |z x| ^ (q j) ≤ |z x| ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hx (by norm_num) (hq2 j)
        _ = |z x| ^ 2 := Real.rpow_two |z x|
    rw [haz_eq] at hle
    exact ⟨hnonneg, hle⟩
  have hinv_smul : ∀ (r : ℝ), 0 < r → ∀ (F : X → ℝ),
      ∫ x, F (r⁻¹ • x) = r ^ n * ∫ x, F x := by
    intro r hr F
    rw [MeasureTheory.Measure.integral_comp_inv_smul MeasureTheory.volume F r]
    have hfin : Module.finrank ℝ X = n := finrank_euclideanSpace_fin
    rw [hfin, smul_eq_mul, abs_of_pos (pow_pos hr n)]
  have hs_pos : ∀ j, 0 < s j := by
    intro j
    have hq_pos : 0 < q j := lt_of_lt_of_le (by norm_num) (hq2 j)
    have hB0 : 0 ≤ B (q j) z := (hBz_bounds j).1
    have hbase : 0 < 1 + 2 * B (q j) z / (q j * az) := by
      have : 0 ≤ 2 * B (q j) z / (q j * az) := div_nonneg (by linarith) (mul_pos hq_pos haz_pos).le
      linarith
    exact Real.rpow_pos_of_pos hbase _
  have hAw : ∀ j, A (w j) = (s j) ^ n * az := by
    intro j
    calc A (w j) = ∫ x, (fun y => |z y| ^ 2) ((s j)⁻¹ • x) := rfl
      _ = (s j) ^ n * ∫ x, |z x| ^ 2 := hinv_smul (s j) (hs_pos j) (fun y => |z y| ^ 2)
      _ = (s j) ^ n * az := by rw [haz_eq]
  have hBw : ∀ j, B (q j) (w j) = (s j) ^ n * B (q j) z := by
    intro j
    exact hinv_smul (s j) (hs_pos j) (fun y => |z y| ^ (q j))
  have hDw : ∀ j, D (w j) = (s j) ^ ((n : ℝ) + α) * dz := fun j => hD_scale (s j) (hs_pos j)
  have hall : ∀ j, 0 < s j ∧ 0 < A (w j) ∧ (∀ᵐ x, |w j x| ≤ 1) ∧
      MeasureTheory.MemLp (w j) 2 MeasureTheory.volume ∧
      MeasureTheory.MemLp (w j) (ENNReal.ofReal (q j)) MeasureTheory.volume ∧
      finiteEnergy (w j) ∧ P (q j) (w j) = 0 := by
    intro j
    have hsj : 0 < s j := hs_pos j
    have hsinv_ne : (s j)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hsj)
    have hw1 : ∀ᵐ x, |w j x| ≤ 1 := ae_abs_le_one_comp_smul hz1 hsinv_ne
    have hw2 : MeasureTheory.MemLp (w j) 2 MeasureTheory.volume :=
      memLp_two_comp_smul hz2 hsinv_ne
    have hwq : MeasureTheory.MemLp (w j) (ENNReal.ofReal (q j)) MeasureTheory.volume :=
      memLp_ofReal_of_memLp_two_of_le_one hw2 hw1 (hq2 j)
    have hFEw : finiteEnergy (w j) := hFE_of (w j) hw2 hw1
    have hAw_pos : 0 < A (w j) := by
      rw [hAw j]
      exact mul_pos (pow_pos hsj n) haz_pos
    have hPw : P (q j) (w j) = 0 := by
      have hq_pos : 0 < q j := lt_of_lt_of_le (by norm_num) (hq2 j)
      have hB0 : 0 ≤ B (q j) z := (hBz_bounds j).1
      have hbase_nn : 0 ≤ 1 + 2 * B (q j) z / (q j * az) := by
        have : 0 ≤ 2 * B (q j) z / (q j * az) := div_nonneg (by linarith) (mul_pos hq_pos haz_pos).le
        linarith
      have hs_alpha : (s j) ^ α = 1 + 2 * B (q j) z / (q j * az) := by
        show ((1 + 2 * B (q j) z / (q j * az)) ^ (1 / α)) ^ α = 1 + 2 * B (q j) z / (q j * az)
        rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel (ne_of_gt hα0), Real.rpow_one]
      have hs_nα : (s j) ^ ((n : ℝ) + α) = (s j) ^ n * (s j) ^ α := by
        rw [Real.rpow_add hsj, Real.rpow_natCast]
      show (n : ℝ) * (A (w j) / 2 + B (q j) (w j) / q j) - ((n : ℝ) + α) * D (w j) / (2 * p) = 0
      rw [hAw j, hBw j, hDw j, hs_nα]
      have hre : ((n : ℝ) + α) * ((s j) ^ n * (s j) ^ α * dz) / (2 * p) =
          (s j) ^ n * (s j) ^ α * (((n : ℝ) + α) * dz / (2 * p)) := by ring
      rw [hre, ← hP0, hs_alpha]
      field_simp [ne_of_gt hq_pos, ne_of_gt haz_pos]
      ring
    exact ⟨hsj, hAw_pos, hw1, hw2, hwq, hFEw, hPw⟩
  have hBq_lim : Filter.Tendsto (fun j => B (q j) z / q j) Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun j => az / q j) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hq_top
    refine squeeze_zero (fun j => ?_) (fun j => ?_) hupper
    · exact div_nonneg (hBz_bounds j).1 (lt_of_lt_of_le (by norm_num) (hq2 j)).le
    · exact div_le_div_of_nonneg_right (hBz_bounds j).2 (lt_of_lt_of_le (by norm_num) (hq2 j)).le
  have hs_lim : Filter.Tendsto s Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun j => 2 * B (q j) z / (q j * az)) Filter.atTop (nhds 0) := by
      have hmul : Filter.Tendsto (fun j => (2 / az) * (B (q j) z / q j)) Filter.atTop (nhds ((2 / az) * 0)) :=
        hBq_lim.const_mul (2 / az)
      rw [mul_zero] at hmul
      refine hmul.congr (fun j => ?_)
      ring
    have h2 : Filter.Tendsto (fun j => 1 + 2 * B (q j) z / (q j * az)) Filter.atTop (nhds 1) := by
      simpa using h1.const_add 1
    have h3 : Filter.Tendsto (fun j => (1 + 2 * B (q j) z / (q j * az)) ^ (1 / α))
        Filter.atTop (nhds ((1 : ℝ) ^ (1 / α))) :=
      (Real.continuousAt_rpow_const 1 (1 / α) (Or.inl one_ne_zero)).tendsto.comp h2
    rw [Real.one_rpow] at h3
    exact h3
  have hE_lim : Filter.Tendsto (fun j => E (q j) (w j)) Filter.atTop (nhds (az / 2 - dz / (2 * p))) := by
    have hsn : Filter.Tendsto (fun j => (s j) ^ n) Filter.atTop (nhds ((1 : ℝ) ^ n)) :=
      hs_lim.pow n
    have hsnα : Filter.Tendsto (fun j => (s j) ^ ((n : ℝ) + α)) Filter.atTop
        (nhds ((1 : ℝ) ^ ((n : ℝ) + α))) :=
      (Real.continuousAt_rpow_const 1 ((n : ℝ) + α) (Or.inl one_ne_zero)).tendsto.comp hs_lim
    have hC : Filter.Tendsto (fun j => (s j) ^ n * (az / 2 + B (q j) z / q j))
        Filter.atTop (nhds ((1 : ℝ) ^ n * (az / 2 + 0))) :=
      hsn.mul (hBq_lim.const_add (az / 2))
    have hDlim : Filter.Tendsto (fun j => (s j) ^ ((n : ℝ) + α) * (dz / (2 * p)))
        Filter.atTop (nhds ((1 : ℝ) ^ ((n : ℝ) + α) * (dz / (2 * p)))) :=
      hsnα.mul_const (dz / (2 * p))
    have hsub := hC.sub hDlim
    have hcongr : (fun j => (s j) ^ n * (az / 2 + B (q j) z / q j) -
        (s j) ^ ((n : ℝ) + α) * (dz / (2 * p))) = (fun j => E (q j) (w j)) := by
      ext j
      show (s j) ^ n * (az / 2 + B (q j) z / q j) - (s j) ^ ((n : ℝ) + α) * (dz / (2 * p)) =
        (A (w j) / 2 + B (q j) (w j) / q j) - D (w j) / (2 * p)
      rw [hAw j, hBw j, hDw j]
      ring
    rw [hcongr] at hsub
    simpa using hsub
  refine ⟨hFEz, hall, hs_lim, hE_lim, ?_⟩
  intro e e₀ hle he
  exact le_of_tendsto_of_tendsto he hE_lim (Filter.Eventually.of_forall hle)

theorem Conjectures.Tfc.V2V1HlsProduct : (by
    classical
    exact
      ∀ (n : ℕ) (α p : ℝ), 2 ≤ n → 0 < α → α < min 2 (n:ℝ) →
        1 + α/n < p → p < 2 →
        let X := EuclideanSpace ℝ (Fin n)
        let c := Real.Gamma (((n:ℝ)-α)/2) /
          (2^α * Real.pi^((n:ℝ)/2) * Real.Gamma (α/2))
        let A := fun f : X → ℝ => ∫ x, |f x| ^ 2
        let B := fun (q : ℝ) (f : X → ℝ) => ∫ x, |f x| ^ q
        let D := fun f : X → ℝ => ∫ x, ∫ y, c * ‖x-y‖ ^ (α-(n:ℝ)) * |f x| ^ p * |f y| ^ p
        let finiteEnergy := fun f : X → ℝ => MeasureTheory.Integrable
          (fun xy : X × X => c * ‖xy.1-xy.2‖ ^ (α-(n:ℝ)) * |f xy.1| ^ p * |f xy.2| ^ p)
          ((MeasureTheory.volume : MeasureTheory.Measure X).prod MeasureTheory.volume)
        let C := fun q f => A f / 2 + B q f / q
        let P := fun q f => n * C q f - (n + α) * D f / (2*p)
        let E := fun q f => C q f - D f / (2*p)
        let t := ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) + α))
        ∀ (hHLS : ∀ f g : X → ℝ, MeasureTheory.MemLp f t MeasureTheory.volume → MeasureTheory.MemLp g t MeasureTheory.volume →
          MeasureTheory.Integrable (fun xy : X × X => c * ‖xy.1-xy.2‖ ^ (α-(n:ℝ)) * (f xy.1 * g xy.2))
            ((MeasureTheory.volume : MeasureTheory.Measure X).prod MeasureTheory.volume)),
        ∀ (q : ℕ → ℝ) (z : X → ℝ), (∀ j, 2 ≤ q j) → Filter.Tendsto q Filter.atTop Filter.atTop →
          MeasureTheory.MemLp z 2 MeasureTheory.volume → (∀ᵐ x, |z x| ≤ 1) → 0 < A z →
          ((n:ℝ)/2) * A z = (n + α) * D z / (2*p) →
          (∀ s : ℝ, 0 < s → D (fun x => z (s⁻¹ • x)) = s ^ ((n:ℝ)+α) * D z) →
          let s := fun j => (1 + 2 * B (q j) z / (q j * A z)) ^ (1/α)
          let w := fun j (x : X) => z ((s j)⁻¹ • x)
          finiteEnergy z ∧ (∀ j, 0 < s j ∧ 0 < A (w j) ∧ (∀ᵐ x, |w j x| ≤ 1) ∧
            MeasureTheory.MemLp (w j) 2 MeasureTheory.volume ∧ MeasureTheory.MemLp (w j) (ENNReal.ofReal (q j)) MeasureTheory.volume ∧
            finiteEnergy (w j) ∧ P (q j) (w j) = 0) ∧
          Filter.Tendsto s Filter.atTop (nhds 1) ∧
          Filter.Tendsto (fun j => E (q j) (w j)) Filter.atTop (nhds (A z / 2 - D z / (2*p))) ∧
          (∀ (e : ℕ → ℝ) (e₀ : ℝ), (∀ j, e j ≤ E (q j) (w j)) →
            Filter.Tendsto e Filter.atTop (nhds e₀) → e₀ ≤ A z / 2 - D z / (2*p))) := by
  classical
  dsimp only
  intro n α p hn hα0 _hα_lt hp1 _hp2 hHLS q z hq2 hq_top hz2 hz1 hAz hP0 hD_scale
  exact v2v1_core n α p
    (Real.Gamma (((n : ℝ) - α) / 2) / (2 ^ α * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2)))
    (∫ x, |z x| ^ 2)
    (∫ x, ∫ y,
      Real.Gamma (((n : ℝ) - α) / 2) / (2 ^ α * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2)) *
        ‖x - y‖ ^ (α - (n : ℝ)) * |z x| ^ p * |z y| ^ p)
    hn hα0 hp1 hHLS q z hq2 hq_top hz2 hz1 rfl rfl hAz hP0 hD_scale
