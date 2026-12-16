import RoughFifthShortDivisor

namespace RoughFifthSwitch

/-- The weight after the reflected prime indicator has been written as
`log p / log p`. It is evaluated only in the central window. -/
noncomputable def shortPrimeWeight (N a d : ℕ) (x : ℝ) : ℝ :=
  (1 - Real.log (d : ℝ) / Real.log (((N : ℝ)-x)/(a : ℝ))) / Real.log x

private theorem log_diff_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log y - Real.log x ≤ (y-x)/x := by
  have hy := hx.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  convert h using 1
  rw [sub_div, div_self hx.ne']

theorem central_log_bounds {N a d : ℕ} (hN : 81 ≤ N) (ha : 0 < a) (hd : 0 < d)
    (hm : (a*d)^2 ≤ N) {x : ℝ} (hx : (N : ℝ)/3 ≤ x) (hx' : x ≤ 2*(N : ℝ)/3) :
    Real.log (N : ℝ)/2 ≤ Real.log x ∧
      Real.log (N : ℝ)/4 ≤ Real.log (((N : ℝ)-x)/(a : ℝ)) ∧
      Real.log (d : ℝ) ≤ Real.log (((N : ℝ)-x)/(a : ℝ)) := by
  have hNr : (81 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hx0 : 0 < x := by linarith
  have hb0 : 0 < (N : ℝ)-x := by linarith
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hD : ((a : ℝ)*(d : ℝ))^2 ≤ (N : ℝ) := by exact_mod_cast hm
  have hL : (3 : ℝ)^4 ≤ (N : ℝ) :=
    (by norm_num : (3 : ℝ)^4 = (81 : ℝ)).le.trans hNr
  have hlog3 := Real.log_le_log (by norm_num : (0 : ℝ) < 3^4) hL
  rw [Real.log_pow] at hlog3
  norm_num at hlog3
  have hNthird : (N : ℝ) ≤ ((N : ℝ)/3)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (N : ℝ) from hN0.le)
      (show 0 ≤ (N : ℝ)-9 by linarith)]
  have hx2 : (N : ℝ) ≤ x^2 := hNthird.trans (by gcongr)
  have hlogx := Real.log_le_log hN0 hx2
  rw [Real.log_pow] at hlogx
  norm_num at hlogx
  have ha2 : (a : ℝ)^2 ≤ (N : ℝ) := by
    apply le_trans _ hD
    have hda : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have haad : (a : ℝ) ≤ (a : ℝ)*(d : ℝ) := by nlinarith only [mul_nonneg ha0.le (sub_nonneg.mpr hda)]
    gcongr
  have hloga := Real.log_le_log (by positivity : 0 < (a : ℝ)^2) ha2
  rw [Real.log_pow] at hloga
  norm_num at hloga
  have hlogb := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ)/3)
    (show (N : ℝ)/3 ≤ (N : ℝ)-x by linarith)
  rw [Real.log_div hN0.ne' (by norm_num : (3 : ℝ) ≠ 0)] at hlogb
  have hmul : (a : ℝ)*(d : ℝ) ≤ (N : ℝ)/3 :=
    (sq_le_sq₀ (by positivity : 0 ≤ (a : ℝ)*(d : ℝ)) (by positivity)).mp (hD.trans hNthird)
  have hdB : (d : ℝ) ≤ ((N : ℝ)-x)/(a : ℝ) :=
    (le_div_iff₀ ha0).mpr (by linarith only [hmul, hx'])
  refine ⟨by linarith only [hlogx], ?_, Real.log_le_log hd0 hdB⟩
  rw [Real.log_div hb0.ne' ha0.ne']
  linarith only [hlogb, hloga, hlog3]

theorem shortPrimeWeight_nonneg_le {N a d : ℕ} (hN : 81 ≤ N)
    (ha : 0 < a) (hd : 0 < d) (hm : (a*d)^2 ≤ N)
    {x : ℝ} (hx : (N : ℝ)/3 ≤ x) (hx' : x ≤ 2*(N : ℝ)/3) :
    0 ≤ shortPrimeWeight N a d x ∧
      shortPrimeWeight N a d x ≤ 2/Real.log (N : ℝ) := by
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨hX, hB, hdB⟩ := central_log_bounds hN ha hd hm hx hx'
  have hX0 : 0 < Real.log x := lt_of_lt_of_le (by positivity : 0 < Real.log (N : ℝ)/2) hX
  have hB0 : 0 < Real.log (((N : ℝ)-x)/(a : ℝ)) :=
    lt_of_lt_of_le (by positivity : 0 < Real.log (N : ℝ)/4) hB
  have hd0 : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg _
  have hnum : 0 ≤ 1 - Real.log (d : ℝ) / Real.log (((N : ℝ)-x)/(a : ℝ)) :=
    sub_nonneg.mpr ((div_le_one hB0).mpr hdB)
  refine ⟨div_nonneg hnum hX0.le, ?_⟩
  unfold shortPrimeWeight
  calc
    _ ≤ 1 / Real.log x := by
      apply div_le_div_of_nonneg_right _ hX0.le
      exact sub_le_self _ (div_nonneg hd0 hB0.le)
    _ ≤ 1 / (Real.log (N : ℝ)/2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hX
    _ = _ := by ring

/-- A discrete variation bound sufficient to apply the same endpoint
Bombieri–Vinogradov estimate at each sampling point. -/
theorem shortPrimeWeight_difference {N a d : ℕ} (hN : 81 ≤ N)
    (ha : 0 < a) (hd : 0 < d) (hm : (a*d)^2 ≤ N) {x y : ℝ}
    (hx : (N : ℝ)/3 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2*(N : ℝ)/3) :
    0 ≤ shortPrimeWeight N a d x - shortPrimeWeight N a d y ∧
      shortPrimeWeight N a d x - shortPrimeWeight N a d y ≤
        36*(y-x)/((N : ℝ)*(Real.log (N : ℝ))^2) := by
  let L := Real.log (N : ℝ)
  let X := Real.log x
  let Y := Real.log y
  let B := Real.log (((N : ℝ)-x)/(a : ℝ))
  let B' := Real.log (((N : ℝ)-y)/(a : ℝ))
  let c := Real.log (d : ℝ)
  let A := 1-c/B
  let A' := 1-c/B'
  let T := 3*(y-x)/(N : ℝ)
  have hNr : (81 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hx0 : 0 < x := by linarith
  have hy0 := hx0.trans_le hxy
  have hbx : 0 < (N : ℝ)-x := by linarith
  have hby : 0 < (N : ℝ)-y := by linarith
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  have hc : 0 ≤ c := Real.log_natCast_nonneg _
  obtain ⟨hLX, hLB, hcb⟩ := central_log_bounds hN ha hd hm hx (hxy.trans hy)
  obtain ⟨hLY, hLB', hcb'⟩ := central_log_bounds hN ha hd hm (hx.trans hxy) hy
  have hX : 0 < X := (by positivity : 0 < L/2).trans_le hLX
  have hY : 0 < Y := (by positivity : 0 < L/2).trans_le hLY
  have hB : 0 < B := (by positivity : 0 < L/4).trans_le hLB
  have hB' : 0 < B' := (by positivity : 0 < L/4).trans_le hLB'
  have hXY : X ≤ Y := Real.log_le_log hx0 hxy
  have hB'B : B' ≤ B := by
    exact Real.log_le_log (div_pos hby ha0) (by gcongr)
  have hT {t : ℝ} (ht : (N : ℝ)/3 ≤ t) : (y-x)/t ≤ T := by
    have h := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (by positivity : 0 < (N : ℝ)/3) ht
    convert h using 1
    dsimp [T]
    ring
  have hYX : Y-X ≤ T := (log_diff_le hx0 hxy).trans (hT hx)
  have hBB' : B-B' ≤ T := by
    dsimp [B, B']
    rw [Real.log_div hbx.ne' ha0.ne', Real.log_div hby.ne' ha0.ne']
    rw [sub_sub_sub_cancel_right]
    have h := log_diff_le hby (sub_le_sub_left hxy (N : ℝ))
    have he : ((N : ℝ)-x)-((N : ℝ)-y) = y-x := by ring
    rw [he] at h
    exact h.trans (hT (by linarith))
  have hA0 : 0 ≤ A := sub_nonneg.mpr ((div_le_one hB).mpr hcb)
  have hA1 : A ≤ 1 := sub_le_self _ (div_nonneg hc hB.le)
  have hD : A-A' = (c/B')*((B-B')/B) := by dsimp [A, A']; field_simp [hB.ne', hB'.ne']; ring
  have hD0 : 0 ≤ A-A' := by
    rw [hD]
    exact mul_nonneg (div_nonneg hc hB'.le) (div_nonneg (sub_nonneg.mpr hB'B) hB.le)
  have hDle : A-A' ≤ T/(L/4) := calc
    _ = (c/B')*((B-B')/B) := hD
    _ ≤ 1*((B-B')/B) :=
      mul_le_mul_of_nonneg_right ((div_le_one hB').mpr hcb') (by positivity)
    _ = (B-B')/B := one_mul _
    _ ≤ T/B := div_le_div_of_nonneg_right hBB' hB.le
    _ ≤ _ := div_le_div_of_nonneg_left (by dsimp [T]; positivity) (by positivity) hLB
  have hId : shortPrimeWeight N a d x - shortPrimeWeight N a d y =
      A*((Y-X)/(X*Y)) + (A-A')/Y := by
    change A/X - A'/Y = _
    field_simp [hX.ne', hY.ne']
    ring
  rw [hId]
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hYX0 : 0 ≤ Y-X := sub_nonneg.mpr hXY
  refine ⟨by positivity, ?_⟩
  have hFirst : A*((Y-X)/(X*Y)) ≤ T/((L/2)*(L/2)) := calc
    _ ≤ 1*((Y-X)/(X*Y)) := mul_le_mul_of_nonneg_right hA1 (by positivity)
    _ = _ := one_mul _
    _ ≤ T/(X*Y) := div_le_div_of_nonneg_right hYX (by positivity)
    _ ≤ T/((L/2)*(L/2)) :=
      div_le_div_of_nonneg_left hT0 (by positivity) (mul_le_mul hLX hLY (by positivity) hX.le)
  have hSecond : (A-A')/Y ≤ (T/(L/4))/(L/2) := calc
    _ ≤ (T/(L/4))/Y := div_le_div_of_nonneg_right hDle hY.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hLY
  calc
    _ ≤ T/((L/2)*(L/2)) + (T/(L/4))/(L/2) := add_le_add hFirst hSecond
    _ = _ := by dsimp [T, L]; ring

#print axioms shortPrimeWeight_nonneg_le
#print axioms shortPrimeWeight_difference

end RoughFifthSwitch
