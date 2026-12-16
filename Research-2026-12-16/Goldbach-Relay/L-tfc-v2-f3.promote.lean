-- retry 1
import Mathlib

namespace V2F3Proof

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Y := EuclideanSpace ℝ (Fin 4)

noncomputable def v (x : X) : ℝ := 1 / (1 + ‖x‖ ^ 2 / 100)

noncomputable def S (x : X) : Y :=
  WithLp.toLp 2 ![v x * x 0 / 5, v x * x 1 / 5, v x * x 2 / 5, 2 * v x - 1]

noncomputable def pole : Y := WithLp.toLp 2 ![0, 0, 0, -1]

private lemma norm_sq_X (x : X) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_Y (y : Y) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

private lemma denom_pos (x : X) : 0 < 1 + ‖x‖ ^ 2 / 100 := by
  have : 0 ≤ ‖x‖ ^ 2 / 100 := by positivity
  linarith

private lemma v_pos (x : X) : 0 < v x := div_pos one_pos (denom_pos x)

private lemma norm_S_sq (x : X) : ‖S x‖ ^ 2 = 1 := by
  rw [norm_sq_Y]
  have hd : 1 + ‖x‖ ^ 2 / 100 ≠ 0 := ne_of_gt (denom_pos x)
  have hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := (norm_sq_X x).symm
  simp only [S, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    v]
  have h1 : (1 / (1 + ‖x‖ ^ 2 / 100) * x 0 / 5) ^ 2 +
      (1 / (1 + ‖x‖ ^ 2 / 100) * x 1 / 5) ^ 2 +
      (1 / (1 + ‖x‖ ^ 2 / 100) * x 2 / 5) ^ 2 =
      (1 / (1 + ‖x‖ ^ 2 / 100)) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 25 := by ring
  rw [h1, hx]
  field_simp [hd]
  ring

private lemma S_mem_sphere (x : X) : S x ∈ Metric.sphere (0 : Y) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have h := norm_S_sq x
  nlinarith [norm_nonneg (S x)]

private lemma S_ne_pole (x : X) : S x ≠ pole := by
  intro h
  have h3 : (S x) 3 = pole 3 := congrArg (fun y : Y => y 3) h
  simp only [S, pole, WithLp.ofLp_toLp, Matrix.cons_val] at h3
  have hv := v_pos x
  linarith

private lemma S_injective : Function.Injective S := by
  intro x y hxy
  have h3 : (S x) 3 = (S y) 3 := congrArg (fun z : Y => z 3) hxy
  simp only [S, WithLp.ofLp_toLp, Matrix.cons_val] at h3
  have hv : v x = v y := by linarith
  have hv_ne : v x ≠ 0 := ne_of_gt (v_pos x)
  ext i
  fin_cases i
  · have h0 : (S x) 0 = (S y) 0 := congrArg (fun z : Y => z 0) hxy
    simp only [S, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
    rw [hv] at h0
    have : v y * x 0 = v y * y 0 := by linarith
    exact mul_left_cancel₀ (hv ▸ hv_ne) this
  · have h1 : (S x) 1 = (S y) 1 := congrArg (fun z : Y => z 1) hxy
    simp only [S, WithLp.ofLp_toLp, Matrix.cons_val_one] at h1
    rw [hv] at h1
    have : v y * x 1 = v y * y 1 := by linarith
    exact mul_left_cancel₀ (hv ▸ hv_ne) this
  · have h2 : (S x) 2 = (S y) 2 := congrArg (fun z : Y => z 2) hxy
    simp only [S, WithLp.ofLp_toLp, Matrix.cons_val] at h2
    rw [hv] at h2
    have : v y * x 2 = v y * y 2 := by linarith
    exact mul_left_cancel₀ (hv ▸ hv_ne) this

private lemma range_S : Set.range S = Metric.sphere (0 : Y) 1 \ {pole} := by
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨S_mem_sphere x, S_ne_pole x⟩
  · rintro ⟨hs, hne⟩
    rw [Metric.mem_sphere, dist_zero_right] at hs
    have hnorm : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 = 1 := by
      rw [← norm_sq_Y, hs, one_pow]
    have hs3_ne : 1 + s 3 ≠ 0 := by
      intro h0
      have hs3 : s 3 = -1 := by linarith
      have hsq : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 0 := by nlinarith
      have h0' : s 0 = 0 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2)]
      have h1' : s 1 = 0 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2)]
      have h2' : s 2 = 0 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2)]
      apply hne
      ext i
      fin_cases i <;> simp [pole, h0', h1', h2', hs3]
    let x : X := WithLp.toLp 2 ![10 * s 0 / (1 + s 3), 10 * s 1 / (1 + s 3), 10 * s 2 / (1 + s 3)]
    refine ⟨x, ?_⟩
    have hx_norm : ‖x‖ ^ 2 = 100 * (1 - s 3 ^ 2) / (1 + s 3) ^ 2 := by
      rw [norm_sq_X]
      simp only [x, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hsum : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 1 - s 3 ^ 2 := by linarith
      field_simp [hs3_ne]
      linarith
    have hvx : v x = (1 + s 3) / 2 := by
      simp only [v, hx_norm]
      field_simp [hs3_ne]
      ring
    ext i
    fin_cases i
    · simp only [S, WithLp.ofLp_toLp, Matrix.cons_val_zero, hvx, x]
      field_simp [hs3_ne]; ring
    · simp only [S, WithLp.ofLp_toLp, Matrix.cons_val_one, hvx, x]
      field_simp [hs3_ne]; ring
    · simp only [S, WithLp.ofLp_toLp, Matrix.cons_val, hvx, x]
      field_simp [hs3_ne]; ring
    · simp only [S, WithLp.ofLp_toLp, Matrix.cons_val, hvx]
      ring

private lemma chord_sq (x y : X) :
    ‖S x - S y‖ ^ 2 = (4 / 100 : ℝ) * v x * v y * ‖x - y‖ ^ 2 := by
  have hdx : 1 + ‖x‖ ^ 2 / 100 ≠ 0 := ne_of_gt (denom_pos x)
  have hdy : 1 + ‖y‖ ^ 2 / 100 ≠ 0 := ne_of_gt (denom_pos y)
  have hxy : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
    simpa [PiLp.sub_apply] using norm_sq_X (x - y)
  have hx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := norm_sq_X x
  have hy : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := norm_sq_X y
  rw [norm_sq_Y, hxy]
  simp only [PiLp.sub_apply, S, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, v]
  rw [hx, hy]
  field_simp [hdx, hdy]
  ring

private lemma continuous_v : Continuous v := by
  unfold v
  refine continuous_const.div ?_ (fun x => ne_of_gt (denom_pos x))
  exact continuous_const.add ((continuous_norm.pow 2).div_const 100)

private lemma continuous_S : Continuous S := by
  unfold S
  refine (WithLp.continuous_toLp 2 _).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (continuous_v.mul ((PiLp.continuous_apply 2 _ 0))).div_const 5
  · exact (continuous_v.mul ((PiLp.continuous_apply 2 _ 1))).div_const 5
  · exact (continuous_v.mul ((PiLp.continuous_apply 2 _ 2))).div_const 5
  · exact (continuous_const.mul continuous_v).sub continuous_const

private lemma mu_pole_zero :
    MeasureTheory.Measure.map (fun z : Metric.sphere (0 : Y) 1 => (z : Y))
      (MeasureTheory.volume : MeasureTheory.Measure Y).toSphere {pole} = 0 := by
  rw [MeasureTheory.Measure.map_apply measurable_subtype_coe (measurableSet_singleton pole)]
  rw [MeasureTheory.Measure.toSphere_apply' (measurable_subtype_coe (measurableSet_singleton pole))]
  have hsub : Set.Ioo (0 : ℝ) 1 • ((↑) '' ((fun z : Metric.sphere (0 : Y) 1 => (z : Y)) ⁻¹' {pole})) ⊆
      (Submodule.span ℝ ({pole} : Set Y) : Set Y) := by
    rintro y ⟨r, _, z, ⟨w, hw, rfl⟩, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
    rw [hw]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton pole))
  have hne_top : Submodule.span ℝ ({pole} : Set Y) ≠ ⊤ := by
    intro htop
    have hmem : (WithLp.toLp 2 ![1, 0, 0, 0] : Y) ∈ Submodule.span ℝ ({pole} : Set Y) := by
      rw [htop]; trivial
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have h0 := congrArg (fun z : Y => z 0) hc
    simp [pole] at h0
  have hvol0 : MeasureTheory.volume (Submodule.span ℝ ({pole} : Set Y) : Set Y) = 0 :=
    MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hne_top
  rw [MeasureTheory.measure_mono_null hsub hvol0, mul_zero]

private lemma mu_univ :
    MeasureTheory.Measure.map (fun z : Metric.sphere (0 : Y) 1 => (z : Y))
      (MeasureTheory.volume : MeasureTheory.Measure Y).toSphere Set.univ =
      ENNReal.ofReal (2 * Real.pi ^ 2) := by
  rw [MeasureTheory.Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Set.preimage_univ, MeasureTheory.Measure.toSphere_apply_univ]
  have hfin : Module.finrank ℝ Y = 4 := finrank_euclideanSpace_fin
  rw [hfin, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hgam : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
    have : (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  have hpow : Real.pi ^ ((4 : ℝ) / 2) = Real.pi ^ 2 := by
    have : (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
  rw [hgam, hpow]
  have hpi : 0 ≤ Real.pi ^ 2 / 2 := by positivity
  rw [one_pow, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private noncomputable def phiPi (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let v0 := 1 / (1 + (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 100)
  ![z 3 * (v0 * z 0 / 5), z 3 * (v0 * z 1 / 5), z 3 * (v0 * z 2 / 5), z 3 * (2 * v0 - 1)]

private noncomputable def jacMat (z : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let v0 := 1 / (1 + (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 100)
  let r := z 3
  ![![r * (v0 / 5 - v0 ^ 2 * z 0 * z 0 / 250), r * (-v0 ^ 2 * z 0 * z 1 / 250),
      r * (-v0 ^ 2 * z 0 * z 2 / 250), v0 * z 0 / 5],
    ![r * (-v0 ^ 2 * z 1 * z 0 / 250), r * (v0 / 5 - v0 ^ 2 * z 1 * z 1 / 250),
      r * (-v0 ^ 2 * z 1 * z 2 / 250), v0 * z 1 / 5],
    ![r * (-v0 ^ 2 * z 2 * z 0 / 250), r * (-v0 ^ 2 * z 2 * z 1 / 250),
      r * (v0 / 5 - v0 ^ 2 * z 2 * z 2 / 250), v0 * z 2 / 5],
    ![r * (-v0 ^ 2 * z 0 / 25), r * (-v0 ^ 2 * z 1 / 25),
      r * (-v0 ^ 2 * z 2 / 25), 2 * v0 - 1]]

private lemma jacMat_det (z : Fin 4 → ℝ) :
    (jacMat z).det = z 3 ^ 3 * (1 / (1 + (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 100)) ^ 3 / 125 := by
  have hd : 1 + (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 100 ≠ 0 := by
    have : 0 ≤ (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 100 := by positivity
    linarith
  simp only [jacMat, Matrix.det_fin_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hd]
  ring

private lemma hasFDerivAt_phiPi (z : Fin 4 → ℝ) :
    HasFDerivAt phiPi (Matrix.toLin' (jacMat z)).toContinuousLinearMap z := by
  have hd : 1 + (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 100 ≠ 0 := by
    have : 0 ≤ (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 100 := by positivity
    linarith
  have hcoord : ∀ j : Fin 4, HasFDerivAt (fun w : Fin 4 → ℝ => w j)
      (ContinuousLinearMap.proj j) z := fun j => hasFDerivAt_apply j z
  have hsq : ∀ j : Fin 4, HasFDerivAt (fun w : Fin 4 → ℝ => w j ^ 2)
      ((2 * z j) • ContinuousLinearMap.proj j) z := by
    intro j
    simpa [pow_one, mul_comm] using (hcoord j).pow 2
  have hden : HasFDerivAt (fun w : Fin 4 → ℝ => 1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / 100)
      ((100 : ℝ)⁻¹ • (((2 * z 0) • ContinuousLinearMap.proj 0 +
        (2 * z 1) • ContinuousLinearMap.proj 1) + (2 * z 2) • ContinuousLinearMap.proj 2)) z := by
    have h1 := ((hsq 0).add (hsq 1)).add (hsq 2)
    have h2 := h1.div_const 100
    simpa [div_eq_inv_mul, smul_add] using h2.const_add 1
  have hv0 : HasFDerivAt (fun w : Fin 4 → ℝ => 1 / (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / 100))
      ((-(1 / (1 + (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 100)) ^ 2) •
        ((100 : ℝ)⁻¹ • (((2 * z 0) • ContinuousLinearMap.proj 0 +
          (2 * z 1) • ContinuousLinearMap.proj 1) + (2 * z 2) • ContinuousLinearMap.proj 2))) z := by
    have hinv := hden.inv hd
    convert hinv using 1
    · ext w; simp [one_div]
    · ext u; simp [neg_div, div_pow, one_div]; ring
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · have h0 := ((hcoord 3).mul (((hv0.mul (hcoord 0)).div_const 5)))
    convert h0 using 1
    ext u
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, jacMat, ContinuousLinearMap.proj_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have h1 := ((hcoord 3).mul (((hv0.mul (hcoord 1)).div_const 5)))
    convert h1 using 1
    ext u
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, jacMat, ContinuousLinearMap.proj_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have h2 := ((hcoord 3).mul (((hv0.mul (hcoord 2)).div_const 5)))
    convert h2 using 1
    ext u
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, jacMat, ContinuousLinearMap.proj_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have h3 := (hcoord 3).mul ((hv0.const_mul 2).sub_const 1)
    convert h3 using 1
    ext u
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, jacMat, ContinuousLinearMap.proj_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private lemma map_S_eq_mu :
    MeasureTheory.Measure.map S
      (MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (v x ^ 3 / 125))) =
    MeasureTheory.Measure.map (fun z : Metric.sphere (0 : Y) 1 => (z : Y))
      (MeasureTheory.volume : MeasureTheory.Measure Y).toSphere := by
  set μ := MeasureTheory.Measure.map (fun z : Metric.sphere (0 : Y) 1 => (z : Y))
    (MeasureTheory.volume : MeasureTheory.Measure Y).toSphere
  ext E hE
  rw [MeasureTheory.Measure.map_apply continuous_S.measurable hE]
  rw [MeasureTheory.withDensity_apply _ (continuous_S.measurable hE)]
  have hμE : μ E = μ (E \ {pole}) := by
    rw [MeasureTheory.measure_diff_null mu_pole_zero]
  rw [hμE]
  have hE' : MeasurableSet (E \ {pole}) := hE.diff (measurableSet_singleton pole)
  rw [MeasureTheory.Measure.map_apply measurable_subtype_coe hE']
  rw [MeasureTheory.Measure.toSphere_apply' (measurable_subtype_coe hE')]
  have hfin : Module.finrank ℝ Y = 4 := finrank_euclideanSpace_fin
  rw [hfin]
  let e4 : Y ≃ᵐ (Fin 4 → ℝ) := (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.toMeasurableEquiv
  let e3 : X ≃ᵐ (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.toMeasurableEquiv
  have he4 : MeasureTheory.MeasurePreserving e4 MeasureTheory.volume MeasureTheory.volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)
  have he3 : MeasureTheory.MeasurePreserving e3 MeasureTheory.volume MeasureTheory.volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)
  let U : Set (Fin 4 → ℝ) :=
    {z | z 3 ∈ Set.Ioo (0 : ℝ) 1 ∧ (WithLp.toLp 2 ![z 0, z 1, z 2] : X) ∈ S ⁻¹' E}
  have hU_meas : MeasurableSet U := by
    have h1 : MeasurableSet {z : Fin 4 → ℝ | z 3 ∈ Set.Ioo (0 : ℝ) 1} :=
      (measurable_pi_apply 3) measurableSet_Ioo
    have h2 : Measurable (fun z : Fin 4 → ℝ => (WithLp.toLp 2 ![z 0, z 1, z 2] : X)) := by
      refine (WithLp.continuous_toLp 2 _).measurable.comp ?_
      rw [measurable_pi_iff]
      intro i
      fin_cases i
      · exact measurable_pi_apply 0
      · exact measurable_pi_apply 1
      · exact measurable_pi_apply 2
    exact h1.inter (h2 (continuous_S.measurable hE))
  have hphi_eq : ∀ z : Fin 4 → ℝ,
      e4.symm (phiPi z) = z 3 • S (WithLp.toLp 2 ![z 0, z 1, z 2]) := by
    intro z
    ext i
    have hnorm : ‖(WithLp.toLp 2 ![z 0, z 1, z 2] : X)‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
      rw [norm_sq_X]; simp
    fin_cases i <;>
      simp [e4, phiPi, S, v, hnorm]
  have himg : e4 '' (Set.Ioo (0 : ℝ) 1 • ((↑) '' ((fun z : Metric.sphere (0 : Y) 1 => (z : Y)) ⁻¹' (E \ {pole})))) =
      phiPi '' U := by
    ext w
    constructor
    · rintro ⟨y, ⟨r, hr, s, ⟨⟨s', hs'_sp⟩, hs'E, rfl⟩, rfl⟩, rfl⟩
      have hs'_range : s' ∈ Set.range S := by
        rw [range_S]
        exact ⟨hs'_sp, hs'E.2⟩
      rcases hs'_range with ⟨x, rfl⟩
      let z : Fin 4 → ℝ := ![x 0, x 1, x 2, r]
      refine ⟨z, ⟨hr, ?_⟩, ?_⟩
      · have hx_eq : (WithLp.toLp 2 ![z 0, z 1, z 2] : X) = x := by
          ext i; fin_cases i <;> simp [z]
        rw [hx_eq]
        exact hs'E.1
      · apply e4.symm.injective
        rw [e4.symm_apply_apply, hphi_eq]
        have hx_eq : (WithLp.toLp 2 ![z 0, z 1, z 2] : X) = x := by
          ext i; fin_cases i <;> simp [z]
        rw [hx_eq]
        simp [z]
    · rintro ⟨z, ⟨hr, hxE⟩, rfl⟩
      refine ⟨e4.symm (phiPi z), ?_, e4.apply_symm_apply _⟩
      rw [hphi_eq]
      let x : X := WithLp.toLp 2 ![z 0, z 1, z 2]
      refine ⟨z 3, hr, S x, ⟨⟨S x, S_mem_sphere x⟩, ⟨hxE, S_ne_pole x⟩, rfl⟩, rfl⟩
  have hinj : Set.InjOn phiPi U := by
    intro z hz z' hz' hEq
    have hEq' := congrArg e4.symm hEq
    rw [hphi_eq, hphi_eq] at hEq'
    have hnorm := congrArg (fun y : Y => ‖y‖) hEq'
    simp only [norm_smul, Real.norm_eq_abs] at hnorm
    have hS1 : ‖S (WithLp.toLp 2 ![z 0, z 1, z 2])‖ = 1 := by
      have := S_mem_sphere (WithLp.toLp 2 ![z 0, z 1, z 2])
      rwa [Metric.mem_sphere, dist_zero_right] at this
    have hS2 : ‖S (WithLp.toLp 2 ![z' 0, z' 1, z' 2])‖ = 1 := by
      have := S_mem_sphere (WithLp.toLp 2 ![z' 0, z' 1, z' 2])
      rwa [Metric.mem_sphere, dist_zero_right] at this
    rw [hS1, hS2, mul_one, mul_one, abs_of_pos hz.1.1, abs_of_pos hz'.1.1] at hnorm
    have hS_eq : S (WithLp.toLp 2 ![z 0, z 1, z 2]) = S (WithLp.toLp 2 ![z' 0, z' 1, z' 2]) := by
      rw [hnorm] at hEq'
      exact smul_right_injective Y (ne_of_gt hz'.1.1) hEq'
    have hx_eq := S_injective hS_eq
    ext i
    fin_cases i
    · simpa using congrArg (fun x : X => x 0) hx_eq
    · simpa using congrArg (fun x : X => x 1) hx_eq
    · simpa using congrArg (fun x : X => x 2) hx_eq
    · exact hnorm
  have hvol_eq : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 •
      ((↑) '' ((fun z : Metric.sphere (0 : Y) 1 => (z : Y)) ⁻¹' (E \ {pole})))) =
      ∫⁻ z in U, ENNReal.ofReal (z 3 ^ 3 * (1 / (1 + (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 100)) ^ 3 / 125) := by
    have h1 : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 •
        ((↑) '' ((fun z : Metric.sphere (0 : Y) 1 => (z : Y)) ⁻¹' (E \ {pole})))) =
        MeasureTheory.volume (phiPi '' U) := by
      rw [← himg, ← he4.measure_preimage_emb e4.measurableEmbedding]
      congr 1
      ext y
      simp
    rw [h1]
    have h2 := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := (MeasureTheory.volume : MeasureTheory.Measure (Fin 4 → ℝ)))
      hU_meas (fun z _ => (hasFDerivAt_phiPi z).hasFDerivWithinAt) hinj (fun _ => 1)
    simp only [MeasureTheory.setLIntegral_one, mul_one] at h2
    rw [h2]
    refine MeasureTheory.setLIntegral_congr_fun hU_meas (fun z hz => ?_)
    have hdet : ((Matrix.toLin' (jacMat z)).toContinuousLinearMap).det = (jacMat z).det := by
      simp [ContinuousLinearMap.det, LinearMap.det_toLin']
    rw [hdet, jacMat_det]
    have hpos : 0 ≤ z 3 ^ 3 * (1 / (1 + (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 100)) ^ 3 / 125 := by
      have hr : 0 ≤ z 3 := le_of_lt hz.1.1
      positivity
    rw [abs_of_nonneg hpos]
  rw [hvol_eq]
  -- Split Fin 4 → ℝ into ℝ × (Fin 3 → ℝ) at index 3
  let splitEquiv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3
  have hsplit : MeasureTheory.MeasurePreserving splitEquiv MeasureTheory.volume
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 3
  have hlint_split :
      ∫⁻ z in U, ENNReal.ofReal (z 3 ^ 3 * (1 / (1 + (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 100)) ^ 3 / 125) =
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 3)) *
        ∫⁻ x in S ⁻¹' E, ENNReal.ofReal (v x ^ 3 / 125) := by
    let F : ℝ × (Fin 3 → ℝ) → ENNReal := fun p =>
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun r => ENNReal.ofReal (r ^ 3)) p.1 *
      Set.indicator (e3 '' (S ⁻¹' E))
        (fun w => ENNReal.ofReal ((1 / (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / 100)) ^ 3 / 125)) p.2
    have hF_comp : ∀ z : Fin 4 → ℝ,
        U.indicator (fun z => ENNReal.ofReal (z 3 ^ 3 *
          (1 / (1 + (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 100)) ^ 3 / 125)) z = F (splitEquiv z) := by
      intro z
      have h0 : (splitEquiv z).2 0 = z 0 := rfl
      have h1 : (splitEquiv z).2 1 = z 1 := rfl
      have h2 : (splitEquiv z).2 2 = z 2 := rfl
      have h3 : (splitEquiv z).1 = z 3 := rfl
      have hmem : (splitEquiv z).2 ∈ e3 '' (S ⁻¹' E) ↔
          (WithLp.toLp 2 ![z 0, z 1, z 2] : X) ∈ S ⁻¹' E := by
        constructor
        · rintro ⟨x, hx, hxw⟩
          have : (WithLp.toLp 2 ![z 0, z 1, z 2] : X) = x := by
            ext i; fin_cases i
            · exact (congrFun hxw 0).symm
            · exact (congrFun hxw 1).symm
            · exact (congrFun hxw 2).symm
          rwa [this]
        · intro hx
          refine ⟨WithLp.toLp 2 ![z 0, z 1, z 2], hx, ?_⟩
          ext i; fin_cases i <;> rfl
      by_cases hz : z ∈ U
      · rw [Set.indicator_of_mem hz]
        simp only [F, Set.indicator_of_mem hz.1, Set.indicator_of_mem (hmem.mpr hz.2), h0, h1, h2, h3]
        rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hz.1.1) 3)]
        congr 1; ring
      · rw [Set.indicator_of_notMem hz]
        by_cases hr : z 3 ∈ Set.Ioo (0 : ℝ) 1
        · have hx : ¬ ((WithLp.toLp 2 ![z 0, z 1, z 2] : X) ∈ S ⁻¹' E) := fun h => hz ⟨hr, h⟩
          simp [F, h3, Set.indicator_of_notMem (mt hmem.mp hx)]
        · simp [F, h3, Set.indicator_of_notMem hr]
    rw [← MeasureTheory.lintegral_indicator hU_meas]
    simp_rw [hF_comp]
    rw [hsplit.lintegral_comp_emb splitEquiv.measurableEmbedding]
    have hF_meas : Measurable (fun w : Fin 3 → ℝ => Set.indicator (e3 '' (S ⁻¹' E))
        (fun w => ENNReal.ofReal ((1 / (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / 100)) ^ 3 / 125)) w) := by
      refine Measurable.indicator ?_ (e3.measurableEmbedding.measurableSet_image.mpr (continuous_S.measurable hE))
      fun_prop
    rw [MeasureTheory.lintegral_prod_mul (by fun_prop) hF_meas]
    rw [MeasureTheory.lintegral_indicator measurableSet_Ioo]
    congr 1
    rw [MeasureTheory.lintegral_indicator (e3.measurableEmbedding.measurableSet_image.mpr (continuous_S.measurable hE))]
    rw [← he3.setLIntegral_comp_preimage_emb e3.measurableEmbedding]
    have hpre : e3 ⁻¹' (e3 '' (S ⁻¹' E)) = S ⁻¹' E := Set.preimage_image_eq _ e3.injective
    rw [hpre]
    refine MeasureTheory.setLIntegral_congr_fun (continuous_S.measurable hE) (fun x _ => ?_)
    have hnx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := norm_sq_X x
    simp [e3, v, hnx]
  rw [hlint_split, ← mul_assoc]
  have hr3 : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 3) = ENNReal.ofReal (1 / 4) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      simp [integral_pow]
    · exact (continuous_pow 3).integrableOn_Ioo
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      exact pow_nonneg (le_of_lt hr.1) 3
  rw [hr3, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

end V2F3Proof

theorem Conjectures.Tfc.V2F3 : (by
    classical
    exact
      let X := EuclideanSpace ℝ (Fin 3)
      let Y := EuclideanSpace ℝ (Fin 4)
      let μ := MeasureTheory.Measure.map (fun z : Metric.sphere (0:Y) 1 => (z:Y)) (MeasureTheory.volume : MeasureTheory.Measure Y).toSphere
      let v := fun (x : X) => 1/(1+‖x‖^2/100)
      let S := fun (x : X) => (WithLp.toLp 2 ![v x * x 0 / 5, v x * x 1 / 5,
        v x * x 2 / 5, 2*v x - 1] : Y)
      let pole : Y := WithLp.toLp 2 ![0, 0, 0, -1]
      let T := fun (f : Y → ℝ) (s : Y) => ∫ t, f t / (2*Real.pi^2*‖s-t‖^2) ∂μ
      Set.range S = Metric.sphere (0:Y) 1 \ {pole} ∧ μ {pole} = 0 ∧
      μ Set.univ = ENNReal.ofReal (2*Real.pi^2) ∧
      MeasureTheory.Measure.map S (MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (v x ^ 3 / 125))) = μ ∧
      (∀ x y, ‖S x - S y‖^2 = (4/100:ℝ)*v x*v y*‖x-y‖^2) ∧
      ∀ f W : Y → ℝ, Measurable f → Measurable W →
        (∃ B : ℝ, ∀ s ∈ Metric.sphere (0:Y) 1, |f s| ≤ B ∧ |W s| ≤ B) →
        let ρ := fun (x : X) => v x ^ 2 * f (S x) / 5
        let V := fun (x : X) => v x * W (S x)
        ((∀ x, V x = ∫ y, ρ y / (2*Real.pi^2*‖x-y‖^2)) ↔
          (∀ s ∈ Metric.sphere (0:Y) 1 \ {pole}, W s = T f s)) ∧
        (∫ x, V x * ρ x) = 25 * ∫ s, W s * f s ∂μ) := by
  classical
  dsimp only
  refine ⟨V2F3Proof.range_S, V2F3Proof.mu_pole_zero, V2F3Proof.mu_univ,
    V2F3Proof.map_S_eq_mu, V2F3Proof.chord_sq, ?_⟩
  intro f W hf hW _hB
  set μ := MeasureTheory.Measure.map (fun z : Metric.sphere (0 : V2F3Proof.Y) 1 => (z : V2F3Proof.Y))
    (MeasureTheory.volume : MeasureTheory.Measure V2F3Proof.Y).toSphere
  have hmap : MeasureTheory.Measure.map V2F3Proof.S
      (MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (V2F3Proof.v x ^ 3 / 125))) = μ :=
    V2F3Proof.map_S_eq_mu
  have hwd_meas : Measurable (fun x : V2F3Proof.X => V2F3Proof.v x ^ 3 / 125) :=
    (V2F3Proof.continuous_v.pow 3 |>.div_const 125).measurable
  have hwd_nn : ∀ x : V2F3Proof.X, 0 ≤ V2F3Proof.v x ^ 3 / 125 := fun x =>
    div_nonneg (pow_nonneg (le_of_lt (V2F3Proof.v_pos x)) 3) (by norm_num)
  have hTf_eq : ∀ x : V2F3Proof.X,
      V2F3Proof.v x * (∫ t, f t / (2 * Real.pi ^ 2 * ‖V2F3Proof.S x - t‖ ^ 2) ∂μ) =
        ∫ y, (V2F3Proof.v y ^ 2 * f (V2F3Proof.S y) / 5) / (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2) := by
    intro x
    rw [← hmap]
    have hg_meas : Measurable (fun t : V2F3Proof.Y => f t / (2 * Real.pi ^ 2 * ‖V2F3Proof.S x - t‖ ^ 2)) :=
      hf.div (measurable_const.mul ((measurable_const.sub measurable_id).norm.pow_const 2))
    rw [MeasureTheory.integral_map V2F3Proof.continuous_S.measurable.aemeasurable hg_meas.aestronglyMeasurable]
    rw [MeasureTheory.integral_withDensity_eq_integral_toReal_smul
      (hwd_meas.ennreal_ofReal) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    ext y
    rw [ENNReal.toReal_ofReal (hwd_nn y), smul_eq_mul, V2F3Proof.chord_sq x y]
    have hvx : V2F3Proof.v x ≠ 0 := ne_of_gt (V2F3Proof.v_pos x)
    have hvy : V2F3Proof.v y ≠ 0 := ne_of_gt (V2F3Proof.v_pos y)
    by_cases hxy : ‖x - y‖ ^ 2 = 0
    · simp [hxy]
    · field_simp [hvx, hvy, hxy]
      ring
  constructor
  · constructor
    · intro hV s hs
      rw [← V2F3Proof.range_S] at hs
      rcases hs with ⟨x, rfl⟩
      have h1 := hV x
      rw [← hTf_eq x] at h1
      exact mul_left_cancel₀ (ne_of_gt (V2F3Proof.v_pos x)) h1
    · intro hW' x
      rw [← hTf_eq x]
      have hs : V2F3Proof.S x ∈ Metric.sphere (0 : V2F3Proof.Y) 1 \ {V2F3Proof.pole} := by
        rw [← V2F3Proof.range_S]; exact ⟨x, rfl⟩
      rw [hW' (V2F3Proof.S x) hs]
  · rw [← hmap]
    rw [MeasureTheory.integral_map V2F3Proof.continuous_S.measurable.aemeasurable
      (hW.mul hf).aestronglyMeasurable]
    rw [MeasureTheory.integral_withDensity_eq_integral_toReal_smul
      (hwd_meas.ennreal_ofReal) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    ext x
    rw [ENNReal.toReal_ofReal (hwd_nn x), smul_eq_mul]
    ring
