import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.FinalCore

open MeasureTheory MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueRHMicro
noncomputable section
set_option maxHeartbeats 800000

theorem envelope (hRH : RHyp) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : ℝ), Real.exp 8 ≤ T →
      ∃ F : ℝ → ℝ, Continuous F ∧ (∫ t in T..2*T, F t) ≤ K*T ∧
      ∀ (Z : ZetaZeroEnumeration) (t : ℝ), T ≤ t → t ≤ 2*T →
        ((Z.ordinateWindow t (8 / Real.log T)).card : ℝ)^2 ≤ F t := by
  obtain ⟨A, hA, hF⟩ := G2_F_bound hRH
  obtain ⟨B, hB, hP⟩ := Pol_decomp
  obtain ⟨C, hC, hS⟩ := sum_log_sq_div_prime_le
  let D := 2 * B + 5 + A
  refine ⟨512 * (3 * (4 + 2*C)) + 128 * D^2, by positivity, ?_⟩
  intro T hT
  have hT0 := lt_of_lt_of_le (Real.exp_pos _) hT
  have hT10 : 10 ≤ T := by
    have e := Real.add_one_le_exp 4
    have e2 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  let u := Real.log T / 4
  have hu4 : 4*u = Real.log T := by unfold u; ring
  have hu : 2 ≤ u := by
    have hh := (Real.le_log_iff_exp_le hT0).2 hT
    linarith
  have hu0 : 0 < u := by linarith
  have hE : Real.exp (2*u) ≤ T := (Real.le_log_iff_exp_le hT0).mp (by linarith)
  let X := ⌊Real.exp (2*u)⌋₊
  have hX : 1 ≤ X := by
    apply Nat.le_floor
    push_cast
    linarith [Real.add_one_le_exp (2*u)]
  have hX0 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hXle : (X:ℝ) ≤ Real.exp (2*u) := Nat.floor_le (Real.exp_pos _).le
  have hXT : (X:ℝ)^2 ≤ T := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hXle 2).trans ?_
    rw [sq, ← Real.exp_add, show 2*u+2*u = Real.log T by linarith, Real.exp_log hT0]
  obtain ⟨a, ha, hp⟩ := hP u hu
  let P := primePoly a 1 X
  have hcont : Continuous (fun t => ‖P t‖^2) := (continuous_primePoly a 1 X).norm.pow 2
  have hlogX : Real.log X ≤ 2*u :=
    (Real.log_le_iff_le_exp (by linarith : 0 < (X:ℝ))).mpr hXle
  have hsum : ∑ p ∈ primesUpTo X, ‖a p‖^2 ≤ (4 + 2*C)*u^2 := by
    refine (Finset.sum_le_sum fun p h => ha p (Finset.mem_filter.mp h).2).trans ?_
    refine (hS X hX).trans ?_
    have h1 := Real.log_nonneg hX0
    have h2 := mul_le_mul hlogX (add_le_add_left hlogX C) (by linarith) (by linarith)
    nlinarith [mul_nonneg hC (show 0 ≤ u^2-u by nlinarith)]
  have hI : (∫ t in T..2*T, ‖P t‖^2) ≤ (3*T)*((4 + 2*C)*u^2) := by
    have hm := primePoly_moment a 1 1 X le_rfl (show T ≤ 2*T by linarith)
    norm_num at hm
    refine hm.trans ?_
    exact mul_le_mul (by linarith) hsum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  refine ⟨fun t => (512/u^2)*‖P t‖^2 + 128*D^2, (continuous_const.mul hcont).add continuous_const, ?_, ?_⟩
  · rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _ |>.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left hI (show 0 ≤ 512/u^2 by positivity)) _).trans ?_
    apply le_of_eq
    field_simp
    ring
  intro Z t ht ht'
  have hlogt : Real.log t ≤ 5*u := by
    have h := Real.log_le_log (by linarith : 0 < t) ht'
    rw [Real.log_mul (by norm_num) hT0.ne'] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let w := (sig1 u : ℂ) + (t : ℂ) * Complex.I
  have hw : w.re - 1/2 = 2/u := by rw [show w.re = sig1 u by exact G2_re _ _, sig1]; ring
  have he : 8 / Real.log T = 2/u := by rw [← hu4]; field_simp <;> ring
  have hcard := Z.card_ordinateWindow_le_poissonMass (G2_rh hRH)
    (w := w) (by linarith [show 0 < 2/u by positivity]) (d := 8 / Real.log T) (by linarith)
  rw [hw, show w.im = t by exact G2_im _ _] at hcard
  have hZ : Z.poissonMass w ≤ 2 * ‖P t‖ + D*u := by
    refine (hF Z u t hu (by linarith) (hE.trans ht)).trans ?_
    have hh : ‖Pol u w‖ ≤ ‖P t‖ + B*u := hp t
    change 2 * ‖Pol u w‖ + Real.log t + A ≤ _
    unfold D; nlinarith
  have hh := hcard.trans (mul_le_mul_of_nonneg_left hZ (by positivity))
  rw [show 4*(2/u)*(2*‖P t‖ + D*u) = 16/u*‖P t‖ + 8*D by field_simp; ring] at hh
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2).trans ?_
  have hm := sq_nonneg (16/u*‖P t‖ - 8*D)
  field_simp at hm ⊢
  nlinarith

#print axioms envelope
end
end BlueRHMicro

