import RoughFifthShortAsymptotics

open Finset Filter
open GoldbachRoughFifth OAI.LargePrimeGaps

namespace RoughFifthSwitch

private noncomputable def residuePrefixError (a r p : ℕ) : ℝ :=
  (((p+(a-r))/a : ℕ) : ℝ) - ((p+(a-r) : ℕ) : ℝ)/(a : ℝ)

private theorem residuePrefixError_abs (a r p : ℕ) :
    |residuePrefixError a r p| ≤ 1 := by
  unfold residuePrefixError
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  have h : 0 ≤ ((p+(a-r) : ℕ) : ℝ)/(a : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith only [Nat.lt_floor_add_one (((p+(a-r) : ℕ) : ℝ)/(a : ℝ))],
    by linarith only [Nat.floor_le h]⟩

private theorem residuePrefixError_diff (a r : ℕ) (hr : r < a)
    (p : ℕ) (hp : 0 < p) :
    residuePrefixError a r p - residuePrefixError a r (p-1) =
      (if p % a = r then (1 : ℝ) else 0) - 1/(a : ℝ) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let t := a-r
  have hat : t+r = a := Nat.sub_add_cancel hr.le
  have he : a ∣ q+1+t ↔ (q+1)%a = r := by
    rw [← Nat.modEq_zero_iff_dvd]
    have haz : r+t ≡ 0 [MOD a] := by
      rw [Nat.add_comm, hat]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    constructor
    · intro h
      have h' := Nat.ModEq.add_right_cancel' t (h.trans haz.symm)
      exact (show (q+1)%a = r%a from h').trans (Nat.mod_eq_of_lt hr)
    · intro h
      have h' : q+1 ≡ r [MOD a] := by
        unfold Nat.ModEq
        rw [h, Nat.mod_eq_of_lt hr]
      exact (h'.add_right t).trans haz
  have hNat : (q+1+t)/a = (q+t)/a + if (q+1)%a = r then 1 else 0 := by
    rw [show q+1+t = (q+t)+1 by omega, Nat.succ_div]
    simp only [Nat.add_right_comm q t 1, he]
  unfold residuePrefixError
  change
    (((q+1+t)/a : ℕ) : ℝ) - ((q+1+t : ℕ) : ℝ)/(a : ℝ) -
      ((((q+1-1+t)/a : ℕ) : ℝ) - ((q+1-1+t : ℕ) : ℝ)/(a : ℝ)) = _
  rw [Nat.add_sub_cancel, hNat]
  push_cast
  split_ifs <;> ring

private theorem weighted_prefix_abs_le {L U : ℕ} (hLU : L < U) (g E : ℕ → ℝ) (B : ℝ)
    (hE : ∀ p ∈ Icc L U, |E p| ≤ B) :
    |∑ p ∈ Ioc L U, g p*(E p-E (p-1))| ≤
      (|g U|+|g (L+1)|+∑ p ∈ Ico (L+1) U, |g p-g (p+1)|)*B := by
  rw [central_prefix_parts L U hLU g E]
  have hb (c : ℝ) (p : ℕ) (hp : p ∈ Icc L U) : |c*E p| ≤ |c| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hE p hp) (abs_nonneg _)
  have hU : U ∈ Icc L U := mem_Icc.mpr ⟨hLU.le, le_rfl⟩
  have hL : L ∈ Icc L U := mem_Icc.mpr ⟨le_rfl, hLU.le⟩
  calc
    _ ≤ |g U*E U-g (L+1)*E L| +
        |∑ p ∈ Ico (L+1) U, (g p-g (p+1))*E p| := abs_add_le _ _
    _ ≤ |g U| * B + |g (L+1)| * B + ∑ p ∈ Ico (L+1) U, |g p-g (p+1)| * B := by
      apply add_le_add ((abs_sub _ _).trans (add_le_add (hb _ U hU) (hb _ L hL)))
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum (fun p hp => hb _ p (mem_Icc.mpr
        ⟨(Nat.le_succ L).trans (mem_Ico.mp hp).1, (mem_Ico.mp hp).2.le⟩))
    _ = _ := by rw [← sum_mul]; ring

private theorem weighted_residue_error {a r L U : ℕ} (hr : r < a)
    (hLU : L < U) (g : ℕ → ℝ) :
    |(∑ p ∈ (Ioc L U).filter (fun p => p%a=r), g p) -
      (1/(a : ℝ))*(∑ p ∈ Ioc L U, g p)| ≤
      |g U| + |g (L+1)| + ∑ p ∈ Ico (L+1) U, |g p-g (p+1)| := by
  classical
  let E := residuePrefixError a r
  have he :
    (∑ p ∈ (Ioc L U).filter (fun p => p%a=r), g p) -
      (1/(a : ℝ))*(∑ p ∈ Ioc L U, g p) =
      ∑ p ∈ Ioc L U, g p*(E p-E (p-1)) := by
    rw [sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun p hp => ?_)
    rw [residuePrefixError_diff a r hr p (Nat.zero_lt_of_lt (mem_Ioc.mp hp).1)]
    split_ifs <;> ring
  rw [he]
  simpa only [mul_one] using weighted_prefix_abs_le hLU g E 1
    (fun p _ => residuePrefixError_abs a r p)

/-- Replace sampling the central interval at every a-th point by density
1/a, with a loss bounded by the endpoints and the full discrete variation. -/
theorem reflectedProgression_weighted_error (N a : ℕ) (ha : 0 < a)
    (hLU : centralLeft N < centralRight N) (g : ℕ → ℝ) :
    |(∑ w ∈ rowIntegers N a, g (N-a*w)) -
      (1/(a : ℝ))*(∑ p ∈ Ioc (centralLeft N) (centralRight N), g p)| ≤
      |g (centralRight N)| + |g (centralLeft N+1)| +
        ∑ p ∈ Ico (centralLeft N+1) (centralRight N), |g p-g (p+1)| := by
  rw [sum_reflected_progression N a ha]
  exact weighted_residue_error (Nat.mod_lt N ha) hLU g

#print axioms reflectedProgression_weighted_error

noncomputable def centralDensityWeight (N a : ℕ) (p : ℝ) : ℝ :=
  (Real.log (((N : ℝ)-p)/(a : ℝ)))⁻¹*(Real.log p)⁻¹

private theorem log_increment_upper {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log y-Real.log x ≤ (y-x)/x := by
  have hy := hx.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  rwa [sub_div, div_self hx.ne']

private theorem reciprocal_increment {x y c B : ℝ} (hc : 0 < c)
    (hx : c ≤ x) (hxy : x ≤ y) (hB : y-x ≤ B) :
    |x⁻¹-y⁻¹| ≤ B/c^2 := by
  have hx0 := hc.trans_le hx
  have hy0 := hx0.trans_le hxy
  have he : x⁻¹-y⁻¹ = (y-x)/(x*y) := by field_simp [hx0.ne', hy0.ne']
  rw [he, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) (by positivity))]
  have hden : c^2 ≤ x*y := by rw [pow_two]; exact mul_le_mul hx (hx.trans hxy) hc.le hx0.le
  exact (div_le_div_of_nonneg_right hB (by positivity)).trans
    (div_le_div_of_nonneg_left ((sub_nonneg.mpr hxy).trans hB) (sq_pos_of_pos hc) hden)

theorem centralDensityWeight_le {N a : ℕ} (hN : 81 ≤ N) (ha : 0 < a) (haN : a^2 ≤ N)
    {p : ℝ} (hlo : (N : ℝ)/3 ≤ p) (hhi : p ≤ 2*(N : ℝ)/3) :
    0 ≤ centralDensityWeight N a p ∧
      centralDensityWeight N a p ≤ 8/(Real.log (N : ℝ))^2 := by
  obtain ⟨hX,hW,_⟩ := central_log_bounds (d := 1) hN ha one_pos
    (by simpa only [mul_one] using haN) hlo hhi
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hX0 := (by positivity : 0 < Real.log (N : ℝ)/2).trans_le hX
  have hW0 := (by positivity : 0 < Real.log (N : ℝ)/4).trans_le hW
  refine ⟨mul_nonneg (inv_nonneg.mpr hW0.le) (inv_nonneg.mpr hX0.le), ?_⟩
  unfold centralDensityWeight
  calc
    _ ≤ (Real.log (N : ℝ)/4)⁻¹*(Real.log (N : ℝ)/2)⁻¹ :=
      mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hW)
        (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hX)
        (inv_nonneg.mpr hX0.le) (by positivity)
    _ = _ := by ring

theorem centralDensityWeight_variation {N a : ℕ} (hN : 81 ≤ N) (ha : 0 < a)
    (haN : a^2 ≤ N) {x y : ℝ} (hx : (N : ℝ)/3 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 2*(N : ℝ)/3) :
    |centralDensityWeight N a x-centralDensityWeight N a y| ≤
      144*(y-x)/((N : ℝ)*(Real.log (N : ℝ))^3) := by
  let L := Real.log (N : ℝ)
  let X := Real.log x
  let Y := Real.log y
  let A := Real.log (((N : ℝ)-x)/(a : ℝ))
  let B := Real.log (((N : ℝ)-y)/(a : ℝ))
  let D := 3*(y-x)/(N : ℝ)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hx0 : 0 < x := by linarith only [hx, hN0]
  have hy0 := hx0.trans_le hxy
  have hb0 : 0 < (N : ℝ)-y := by linarith only [hy, hN0]
  have ha' : 0 < (N : ℝ)-x := by linarith only [hb0, hxy]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨hxL,hxA,_⟩ := central_log_bounds (d := 1) hN ha one_pos
    (by simpa only [mul_one] using haN) hx (hxy.trans hy)
  obtain ⟨hyL,hyB,_⟩ := central_log_bounds (d := 1) hN ha one_pos
    (by simpa only [mul_one] using haN) (hx.trans hxy) hy
  have hX : L/2 ≤ X := hxL
  have hY : L/2 ≤ Y := hyL
  have hA : L/4 ≤ A := hxA
  have hB : L/4 ≤ B := hyB
  have hY0 := (by positivity : 0 < L/2).trans_le hY
  have hA0 := (by positivity : 0 < L/4).trans_le hA
  have hxyLog : X ≤ Y := Real.log_le_log hx0 hxy
  have hbaLog : B ≤ A :=
    Real.log_le_log (div_pos hb0 ha0) (div_le_div_of_nonneg_right (by linarith only [hxy]) ha0.le)
  have hsmall (s : ℝ) (hs : (N : ℝ)/3 ≤ s) : (y-x)/s ≤ D := by
    calc
      _ ≤ (y-x)/((N : ℝ)/3) := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (by positivity) hs
      _ = _ := by dsimp [D]; ring
  have hXY : Y-X ≤ D := (log_increment_upper hx0 hxy).trans (hsmall x hx)
  have hAB : A-B ≤ D := by
    dsimp only [A,B]
    rw [Real.log_div ha'.ne' ha0.ne', Real.log_div hb0.ne' ha0.ne']
    calc
      _ = Real.log ((N : ℝ)-x)-Real.log ((N : ℝ)-y) := by ring
      _ ≤ ((N : ℝ)-x-((N : ℝ)-y))/((N : ℝ)-y) :=
        log_increment_upper hb0 (by linarith only [hxy])
      _ = (y-x)/((N : ℝ)-y) := by congr 1; ring
      _ ≤ _ := hsmall _ (by linarith only [hy])
  have hxy' := reciprocal_increment (show 0 < L/2 by positivity) hX hxyLog hXY
  have hab' := reciprocal_increment (show 0 < L/4 by positivity) hB hbaLog hAB
  have he : centralDensityWeight N a x-centralDensityWeight N a y =
      A⁻¹*(X⁻¹-Y⁻¹)+Y⁻¹*(A⁻¹-B⁻¹) := by
    change A⁻¹*X⁻¹-B⁻¹*Y⁻¹ = _
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hA0.le), abs_of_nonneg (inv_nonneg.mpr hY0.le),
    abs_sub_comm A⁻¹ B⁻¹]
  calc
    _ ≤ (L/4)⁻¹*(D/(L/2)^2)+(L/2)⁻¹*(D/(L/4)^2) := add_le_add
      (mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hA)
        hxy' (abs_nonneg _) (by positivity))
      (mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hY)
        hab' (abs_nonneg _) (by positivity))
    _ = _ := by dsimp only [D]; ring

#print axioms centralDensityWeight_le
#print axioms centralDensityWeight_variation

theorem centralDensityWeight_row_error {N a : ℕ} (hN : 81 ≤ N) (ha : 0 < a)
    (haN : a^2 ≤ N) (hL : 1 ≤ Real.log (N : ℝ)) :
    |(∑ w ∈ rowIntegers N a, centralDensityWeight N a (N-a*w : ℕ)) -
      (1/(a : ℝ))*(∑ p ∈ Ioc (centralLeft N) (centralRight N), centralDensityWeight N a p)| ≤
      160/(Real.log (N : ℝ))^2 := by
  let L := centralLeft N
  let U := centralRight N
  let l := Real.log (N : ℝ)
  let g := fun p : ℕ => centralDensityWeight N a p
  have hl0 : 0 < l := zero_lt_one.trans_le hL
  by_cases hLU : L < U
  · have hr (p : ℕ) (hp : p ∈ Ioc L U) :
        (N : ℝ)/3 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*(N : ℝ)/3 := by
      have hh := central_mem_iff.mp hp
      have h₁ : (N : ℝ) < 3*(p : ℝ) := by exact_mod_cast hh.1
      have h₂ : 3*(p : ℝ) < 2*(N : ℝ) := by exact_mod_cast hh.2
      constructor <;> linarith only [h₁,h₂]
    have hh (p : ℕ) (hp : p ∈ Ioc L U) : |g p| ≤ 8/l^2 := by
      obtain ⟨hlo,hhi⟩ := hr p hp
      obtain ⟨hn,hu⟩ := centralDensityWeight_le hN ha haN hlo hhi
      exact (abs_of_nonneg hn).trans_le hu
    have hv (p : ℕ) (hp : p ∈ Ico (L+1) U) :
        |g p-g (p+1)| ≤ 144/((N : ℝ)*l^3) := by
      obtain ⟨hl,hu⟩ := mem_Ico.mp hp
      have h₁ := hr p (mem_Ioc.mpr ⟨hl,hu.le⟩)
      have h₂ := hr (p+1) (mem_Ioc.mpr ⟨by omega,hu⟩)
      have hb := centralDensityWeight_variation hN ha haN h₁.1
        (by exact_mod_cast Nat.le_succ p : (p : ℝ) ≤ ((p+1 : ℕ) : ℝ)) h₂.2
      simpa only [g, l, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one] using hb
    have hCard : (Ico (L+1) U).card ≤ N := by
      have hU : U ≤ N := by unfold U centralRight; omega
      rw [Nat.card_Ico]
      exact (Nat.sub_le ..).trans hU
    have hVar : (∑ p ∈ Ico (L+1) U, |g p-g (p+1)|) ≤ 144/l^2 := by
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have he : l^2 ≤ l^3 := pow_le_pow_right₀ hL (by decide)
      calc
        _ ≤ ∑ _p ∈ Ico (L+1) U, 144/((N : ℝ)*l^3) := sum_le_sum hv
        _ ≤ (N : ℝ)*(144/((N : ℝ)*l^3)) := by
          simp only [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
        _ = 144/l^3 := by field_simp [hN0.ne',hl0.ne']
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) he
    have h := reflectedProgression_weighted_error N a ha hLU g
    change |(∑ w ∈ rowIntegers N a, g (N-a*w)) -
      (1/(a : ℝ))*(∑ p ∈ Ioc L U, g p)| ≤ 160/l^2
    calc
      _ ≤ |g U|+|g (L+1)|+∑ p ∈ Ico (L+1) U, |g p-g (p+1)| := h
      _ ≤ 8/l^2+8/l^2+144/l^2 :=
        add_le_add (add_le_add (hh U (mem_Ioc.mpr ⟨hLU,le_rfl⟩))
          (hh (L+1) (mem_Ioc.mpr ⟨by omega,hLU⟩))) hVar
      _ = _ := by ring
  · change |(∑ w ∈ rowIntegers N a, g (N-a*w)) -
      (1/(a : ℝ))*(∑ p ∈ Ioc L U, g p)| ≤ 160/l^2
    rw [sum_reflected_progression N a ha g]
    have he : Ioc L U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hLU ((mem_Ioc.mp hp).1.trans_le (mem_Ioc.mp hp).2)
    change |(∑ p ∈ (Ioc L U).filter (fun p => p%a=N%a), g p) -
      (1/(a : ℝ))*(∑ p ∈ Ioc L U, g p)| ≤ 160/l^2
    simp [he, show 0 ≤ (160 : ℝ)/l^2 by positivity]

#print axioms centralDensityWeight_row_error

/-- The modulus-one case of the verified distribution theorem gives the
ordinary prime prefix with any fixed logarithmic saving. -/
theorem theta_prefix_log_error (k : ℕ) (hk : 0 < k) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℕ in atTop,
      |Chebyshev.theta (t : ℝ) - (t : ℝ)| ≤ K*((t : ℝ)/(Real.log (t : ℝ))^k) := by
  obtain ⟨M,hM,hBV⟩ := roughFifthBVSubHalf 0 k (by norm_num) (by exact_mod_cast hk)
  have hNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hBV
  refine ⟨M+1, by positivity, ?_⟩
  filter_upwards [hNat, eventually_bvPrimePower_cost k 1 one_pos, eventually_ge_atTop (2 : ℕ)]
    with t hBV hP ht
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hL : 0 < Real.log (t : ℝ) := Real.log_pos (by linarith)
  have hBV' : (endpointError t 1 : ℝ) ≤ M*((t : ℝ)/(Real.log (t : ℝ))^k) := by
    simp only [Real.rpow_zero, Nat.floor_one, Icc_self, sum_singleton,
      Real.rpow_neg hL.le, Real.rpow_natCast] at hBV
    simpa only [div_eq_mul_inv, mul_assoc] using hBV
  have hψ : |Chebyshev.psi (t : ℝ)-(t : ℝ)| ≤ (endpointError t 1 : ℝ) := by
    have h := endpointClassError_le t (q := 1) (c := 0) (by decide) (by decide)
    simpa [Chebyshev.psi, residuePrefix, residueSlice, Nat.mod_one] using h
  have hθ : Chebyshev.psi (t : ℝ)-Chebyshev.theta (t : ℝ) ≤ (t : ℝ)/(Real.log (t : ℝ))^k := by
    have h' := hP 1 (Real.one_le_rpow ht1 (by norm_num : (0 : ℝ) ≤ 9/20))
    simpa only [Nat.cast_one, one_mul, Real.rpow_natCast] using h'
  have he : Chebyshev.theta (t : ℝ)-(t : ℝ) =
      (Chebyshev.psi (t : ℝ)-(t : ℝ)) -
        (Chebyshev.psi (t : ℝ)-Chebyshev.theta (t : ℝ)) := by ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (hψ.trans hBV')
    ((abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _))).trans_le hθ)).trans_eq (by ring))

#print axioms theta_prefix_log_error

private theorem theta_diff {w : ℕ} (hw : 0 < w) :
    Chebyshev.theta (w : ℝ)-Chebyshev.theta ((w-1 : ℕ) : ℝ) = primeLogWeight w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  unfold Chebyshev.theta primeLogWeight
  simp only [Nat.succ_sub_one, Nat.floor_natCast, sum_filter]
  rw [sum_Ioc_succ_top (Nat.zero_le k), add_sub_cancel_left]

/-- Quantitative weighted prime number theorem in one reflected row.
The input B is a bound on the ordinary Chebyshev prefix over that row. -/
theorem rowPrimes_density_error {N a : ℕ} (hN : 81 ≤ N) (ha : 0 < a)
    (haN : a^2 ≤ N) (hL : 1 ≤ Real.log (N : ℝ)) (B : ℝ) (hB : 0 ≤ B)
    (hPrefix : ∀ w ∈ Icc (N/(3*a)) ((2*N-1)/(3*a)),
      |Chebyshev.theta (w : ℝ)-(w : ℝ)| ≤ B) :
    |(∑ w ∈ rowPrimes N a, 1/Real.log ((N-a*w : ℕ) : ℝ)) -
      (∑ w ∈ rowIntegers N a, centralDensityWeight N a (N-a*w : ℕ))| ≤
      160*B/(Real.log (N : ℝ))^2 := by
  let L := N/(3*a)
  let U := (2*N-1)/(3*a)
  let l := Real.log (N : ℝ)
  let g := fun w : ℕ => centralDensityWeight N a (N-a*w : ℕ)
  let E := fun w : ℕ => Chebyshev.theta (w : ℝ)-(w : ℝ)
  have hI : rowIntegers N a = Ioc L U := by
    ext w
    simp only [rowIntegers, mem_Icc, mem_Ioc, L, U]
    omega
  have hr (w : ℕ) (hw : w ∈ Ioc L U) :
      a*w ≤ N ∧ (N : ℝ)/3 ≤ ((N-a*w : ℕ) : ℝ) ∧
        ((N-a*w : ℕ) : ℝ) ≤ 2*(N : ℝ)/3 := by
    obtain ⟨hwl,hwu⟩ := mem_Ioc.mp hw
    have ha₃ : 0 < 3*a := Nat.mul_pos (by decide) ha
    have hhi := (Nat.le_div_iff_mul_le ha₃).mp hwu
    have hlo := (Nat.div_lt_iff_lt_mul ha₃).mp hwl
    rw [Nat.mul_comm w, Nat.mul_assoc] at hhi hlo
    have h₀ : a*w ≤ N := by omega
    have h₁ : N ≤ 3*(N-a*w) := by omega
    have h₂ : 3*(N-a*w) ≤ 2*N := by omega
    have hlr : (N : ℝ) ≤ 3*((N-a*w : ℕ) : ℝ) := by exact_mod_cast h₁
    have hur : 3*((N-a*w : ℕ) : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast h₂
    exact ⟨h₀, by linarith only [hlr], by linarith only [hur]⟩
  have hl0 : 0 < l := zero_lt_one.trans_le hL
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hexact :
      (∑ w ∈ rowPrimes N a, 1/Real.log ((N-a*w : ℕ) : ℝ)) -
        (∑ w ∈ rowIntegers N a, centralDensityWeight N a (N-a*w : ℕ)) =
        ∑ w ∈ Ioc L U, g w*(E w-E (w-1)) := by
    have hRow : rowPrimes N a = (rowIntegers N a).filter Nat.Prime := rfl
    rw [hRow,hI,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl (fun w hw => ?_)
    have hw0 : 0 < w := Nat.zero_lt_of_lt (mem_Ioc.mp hw).1
    have hStep : E w-E (w-1) = primeLogWeight w-1 := by
      have ht := theta_diff hw0
      rw [Nat.cast_sub (show 1 ≤ w from hw0), Nat.cast_one] at ht
      dsimp [E]
      rw [Nat.cast_sub (show 1 ≤ w from hw0), Nat.cast_one]
      linarith only [ht]
    rw [hStep]
    obtain ⟨haw,_,_⟩ := hr w hw
    have hwid : ((N : ℝ) - ((N-a*w : ℕ) : ℝ))/(a : ℝ) = (w : ℝ) := by
      rw [Nat.cast_sub haw, Nat.cast_mul]
      field_simp [ha0.ne']
      ring
    dsimp only [g, centralDensityWeight]
    rw [hwid]
    by_cases hp : w.Prime
    · have hwL : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
      simp only [hp, ite_true, primeLogWeight, one_div]
      field_simp [hwL.ne']
    · simp [hp, primeLogWeight]
  rw [hexact]
  by_cases hLU : L < U
  · have hg (w : ℕ) (hw : w ∈ Ioc L U) : |g w| ≤ 8/l^2 := by
      obtain ⟨_,hlo,hhi⟩ := hr w hw
      obtain ⟨h₀,h₁⟩ := centralDensityWeight_le hN ha haN hlo hhi
      exact (abs_of_nonneg h₀).trans_le h₁
    have hv (w : ℕ) (hw : w ∈ Ico (L+1) U) :
        |g w-g (w+1)| ≤ 144*(a : ℝ)/((N : ℝ)*l^3) := by
      obtain ⟨hw₁,hw₂⟩ := mem_Ico.mp hw
      obtain ⟨h₀,_,hhi⟩ := hr w (mem_Ioc.mpr ⟨hw₁,hw₂.le⟩)
      obtain ⟨h₁,hlo,_⟩ := hr (w+1) (mem_Ioc.mpr ⟨by omega,hw₂⟩)
      have hmul : a*w ≤ a*(w+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      have hle : ((N-a*(w+1) : ℕ) : ℝ) ≤ ((N-a*w : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_left hmul N
      have he : ((N-a*w : ℕ) : ℝ) - ((N-a*(w+1) : ℕ) : ℝ) = (a : ℝ) := by
        rw [Nat.cast_sub h₀,Nat.cast_sub h₁]
        push_cast
        ring
      rw [abs_sub_comm]
      have h := centralDensityWeight_variation hN ha haN hlo hle hhi
      rwa [he] at h
    have hU : a*U ≤ N := (hr U (mem_Ioc.mpr ⟨hLU,le_rfl⟩)).1
    have hCard : (Ico (L+1) U).card ≤ U := by rw [Nat.card_Ico]; exact Nat.sub_le ..
    have hVar : (∑ p ∈ Ico (L+1) U, |g p-g (p+1)|) ≤ 144/l^2 := by
      have hmulN : (a : ℝ)*(U : ℝ) ≤ N := by exact_mod_cast hU
      have hpow : l^2 ≤ l^3 := pow_le_pow_right₀ hL (by decide)
      calc
        _ ≤ ∑ _p ∈ Ico (L+1) U, 144*(a : ℝ)/((N : ℝ)*l^3) := sum_le_sum hv
        _ ≤ (U : ℝ)*(144*(a : ℝ)/((N : ℝ)*l^3)) := by
          simp only [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
        _ = (144/((N : ℝ)*l^3))*((a : ℝ)*(U : ℝ)) := by ring
        _ ≤ (144/((N : ℝ)*l^3))*(N : ℝ) := mul_le_mul_of_nonneg_left hmulN (by positivity)
        _ = 144/l^3 := by field_simp [hN0.ne',hl0.ne']
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    have hBd : |g U|+|g (L+1)|+∑ w ∈ Ico (L+1) U, |g w-g (w+1)| ≤ 160/l^2 := by
      have h₁ := hg U (mem_Ioc.mpr ⟨hLU,le_rfl⟩)
      have h₂ := hg (L+1) (mem_Ioc.mpr ⟨by omega,hLU⟩)
      linarith only [h₁,h₂,hVar,show 160/l^2 = 8/l^2+8/l^2+144/l^2 by ring]
    exact (weighted_prefix_abs_le hLU g E B hPrefix).trans
      ((mul_le_mul_of_nonneg_right hBd hB).trans_eq (by ring))
  · have he : Ioc L U = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun w hw => hLU ((mem_Ioc.mp hw).1.trans_le (mem_Ioc.mp hw).2))
    simp [he]
    positivity

#print axioms rowPrimes_density_error

/-- The row PNT error saves arbitrary powers of log N uniformly up to
the square-root multiplier scale. -/
theorem rowPrimes_density_uniform (k : ℕ) (hk : 0 < k) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, 0 < a → a^2 ≤ N →
      |(∑ w ∈ rowPrimes N a, 1/Real.log ((N-a*w : ℕ) : ℝ)) -
        (∑ w ∈ rowIntegers N a, centralDensityWeight N a (N-a*w : ℕ))| ≤
        K*(((N : ℝ)/(a : ℝ))/(Real.log (N : ℝ))^(k+2)) := by
  obtain ⟨M,hM,hP⟩ := theta_prefix_log_error k hk
  obtain ⟨T,hT⟩ := eventually_atTop.mp hP
  let K := 160*M*(4:ℝ)^k
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (show 0 < (1/4 : ℝ) by norm_num)).comp hCast)
    |>.eventually_ge_atTop (max 4 (T : ℝ))
  have hLog := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [hGrow,hLog,eventually_ge_atTop (81 : ℕ)] with N hGrow hLog hN
  intro a ha haN
  let n := (N : ℝ)
  let l := Real.log n
  let z := n^(1/4 : ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < N by omega)
  have hl : 1 ≤ l := hLog
  have hl0 := zero_lt_one.trans_le hl
  have hz : 4 ≤ z := (le_max_left _ _).trans hGrow
  have hzT : (T : ℝ) ≤ z := (le_max_right _ _).trans hGrow
  have hzn : z^4 = n := by
    dsimp [z]
    rw [← Real.rpow_natCast (n^(1/4 : ℝ)) 4, ← Real.rpow_mul hn.le]
    norm_num
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have ha2 : (a : ℝ) ≤ z^2 := by
    apply (pow_le_pow_iff_left₀ ha0.le (sq_nonneg z) (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, show 2*2 = (4 : ℕ) by decide, hzn]
    exact (show (a : ℝ)^2 ≤ (N : ℝ) by exact_mod_cast haN)
  let B := M*((n/(a : ℝ))/(l/4)^k)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hPrefix (w : ℕ) (hw : w ∈ Icc (N/(3*a)) ((2*N-1)/(3*a))) :
      |Chebyshev.theta (w : ℝ)-(w : ℝ)| ≤ B := by
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hw
    have h3a : 0 < 3*a := Nat.mul_pos (by decide) ha
    have hLo := (Nat.div_lt_iff_lt_mul h3a).mp (Nat.lt_succ_of_le hlo)
    have hLof : n < ((w : ℝ)+1)*(3*(a : ℝ)) := by
      change (N : ℝ) < _
      exact_mod_cast hLo
    have hLower : z^2/3 ≤ n/(3*(a : ℝ)) := by
      apply (le_div_iff₀ (by positivity : 0 < 3*(a : ℝ))).mpr
      calc
        _ = z^2*(a : ℝ) := by ring
        _ ≤ z^2*z^2 := mul_le_mul_of_nonneg_left ha2 (sq_nonneg z)
        _ = _ := by rw [← pow_add, show 2+2 = (4 : ℕ) by decide, hzn]
    have hWz : z ≤ (w : ℝ) := by
      have h := hLower.trans_lt ((div_lt_iff₀ (by positivity : 0 < 3*(a : ℝ))).mpr hLof)
      nlinarith only [h, hz, sq_nonneg (z-4)]
    have hW0 : (0 : ℝ) < w := (by linarith only [hz] : 0 < z).trans_le hWz
    have hW_T : T ≤ w := by exact_mod_cast hzT.trans hWz
    have hlogw : l/4 ≤ Real.log (w : ℝ) := by
      have h := Real.log_le_log (by linarith only [hz] : 0 < z) hWz
      dsimp only [z] at h
      rw [Real.log_rpow hn] at h
      linarith only [h]
    have hu := (Nat.le_div_iff_mul_le h3a).mp hhi
    rw [Nat.mul_comm w, Nat.mul_assoc] at hu
    have hu' : a*w ≤ N := by omega
    have hUpper : (w : ℝ) ≤ n/(a : ℝ) :=
      (le_div_iff₀ ha0).mpr (by
        rw [mul_comm]
        change (a : ℝ)*(w : ℝ) ≤ (N : ℝ)
        exact_mod_cast hu')
    refine (hT w hW_T).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
    exact (div_le_div_of_nonneg_left hW0.le (pow_pos (by positivity) _)
      (pow_le_pow_left₀ (by positivity : 0 ≤ l/4) hlogw k)).trans
        (div_le_div_of_nonneg_right hUpper (by positivity))
  refine (rowPrimes_density_error hN ha haN hl B hB hPrefix).trans_eq ?_
  dsimp only [B, K]
  change 160*(M*((n/(a : ℝ))/(l/4)^k))/l^2 =
    (160*M*(4 : ℝ)^k)*((n/(a : ℝ))/l^(k+2))
  rw [pow_add, div_pow]
  field_simp [hl0.ne', ha0.ne']

#print axioms rowPrimes_density_uniform

private theorem centralDensityWeight_sum_le (N a : ℕ) (hN : 81 ≤ N)
    (ha : 0 < a) (haN : a^2 ≤ N) :
    0 ≤ (∑ p ∈ Ioc (centralLeft N) (centralRight N), centralDensityWeight N a p) ∧
      (∑ p ∈ Ioc (centralLeft N) (centralRight N), centralDensityWeight N a p) ≤
        (N : ℝ)*(8/(Real.log (N : ℝ))^2) := by
  let P := Ioc (centralLeft N) (centralRight N)
  have hCard : P.card ≤ N := by
    have hsub : P ⊆ Icc 1 N := by
      intro p hp
      obtain ⟨h₁,h₂⟩ := central_mem_iff.mp hp
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hRow (p : ℕ) (hp : p ∈ P) :
      0 ≤ centralDensityWeight N a p ∧
        centralDensityWeight N a p ≤ 8/(Real.log (N : ℝ))^2 := by
    have hh := central_mem_iff.mp hp
    have h₁ : (N : ℝ) < 3*(p : ℝ) := by exact_mod_cast hh.1
    have h₂ : 3*(p : ℝ) < 2*(N : ℝ) := by exact_mod_cast hh.2
    exact centralDensityWeight_le hN ha haN (by linarith only [h₁]) (by linarith only [h₂])
  refine ⟨sum_nonneg (fun p hp => (hRow p hp).1), ?_⟩
  calc
    _ ≤ ∑ _p ∈ P, 8/(Real.log (N : ℝ))^2 := sum_le_sum (fun p hp => (hRow p hp).2)
    _ ≤ _ := by simp only [sum_const, nsmul_eq_mul]; gcongr

private theorem row_main_compare (N u v : ℕ) (hN : 81 ≤ N)
    (hu : u.Prime) (hv : v.Prime) (huv : u < v) (hu4 : 4 ≤ u)
    (haN : (u*v)^2 ≤ N) (hL : 1 ≤ Real.log (N : ℝ)) (B : ℝ)
    (hP : |(∑ w ∈ rowPrimes N (u*v), 1/Real.log ((N-u*v*w : ℕ) : ℝ)) -
       (∑ w ∈ rowIntegers N (u*v), centralDensityWeight N (u*v) (N-u*v*w : ℕ))| ≤ B) :
    let a := u*v
    let l := Real.log (N : ℝ)
    let I := ∑ p ∈ Ioc (centralLeft N) (centralRight N), centralDensityWeight N a p
    |singularFactor a*(∑ w ∈ rowPrimes N a, 1/Real.log ((N-a*w : ℕ) : ℝ)) -
       (1/(a.totient : ℝ))*I| ≤ 4*B+640/l^2+
         (6/(u : ℝ)^2)/((a.totient : ℝ))*((N : ℝ)*(8/l^2)) := by
  let a := u*v
  let l := Real.log (N : ℝ)
  let I := ∑ p ∈ Ioc (centralLeft N) (centralRight N), centralDensityWeight N a p
  let F := ∑ w ∈ rowPrimes N a, 1/Real.log ((N-a*w : ℕ) : ℝ)
  let G := ∑ w ∈ rowIntegers N a, centralDensityWeight N a (N-a*w : ℕ)
  have ha : 0 < a := Nat.mul_pos hu.pos hv.pos
  have hd := singularFactor_sandwich hu hv huv (by omega)
  have hd0 : 0 ≤ singularFactor a := zero_le_one.trans hd.1
  have h4 : singularFactor a ≤ 4 := by
    have hur : (4 : ℝ) ≤ u := by exact_mod_cast hu4
    have h := (div_le_iff₀ (show (0 : ℝ) < (u : ℝ)-2 by linarith)).mpr
      (show (3 : ℝ) ≤ 3*((u : ℝ)-2) by linarith)
    linarith only [hd.2,h]
  have hV := centralDensityWeight_row_error hN ha haN hL
  have hC := singularFactor_div_vs_totient hu hv huv hu4
  have hD := centralDensityWeight_sum_le N a hN ha haN
  change |singularFactor a*F-(1/(a.totient : ℝ))*I| ≤ _
  have he : singularFactor a*F-(1/(a.totient : ℝ))*I =
      singularFactor a*(F-G)+singularFactor a*(G-(1/(a : ℝ))*I)+
        (singularFactor a/(a : ℝ)-1/(a.totient : ℝ))*I := by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · simp only [abs_mul, abs_of_nonneg hd0]
    have h₁ : singularFactor a*|F-G| ≤ 4*B :=
      mul_le_mul h4 hP (abs_nonneg _) (by norm_num)
    have h₂ : singularFactor a * |G-1/(a : ℝ)*I| ≤ 640/l^2 := by
      exact (mul_le_mul h4 hV (abs_nonneg _) (by norm_num)).trans_eq (by dsimp [l]; ring)
    exact add_le_add h₁ h₂
  · rw [abs_mul, abs_of_nonneg hC.1, abs_of_nonneg hD.1]
    exact mul_le_mul hC.2 hD.2 hD.1 (by positivity)

#print axioms row_main_compare

private theorem singularCoefficient_abs_le (N : ℕ) (hN : 0 < N) (hEven : Even N)
    (hs : Summable (correctionMomentWeight N 0)) :
    |2*(∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1) *
      singularFactor N| ≤ ∑' j, correctionMomentWeight N 0 j := by
  have hw : correctionMomentWeight N 0 = fun j => ‖moebiusTotientCorrection N j‖ := by
    funext j
    simp [correctionMomentWeight, Real.norm_eq_abs]
  rw [hw] at hs ⊢
  rw [← correction_sum_eq_singular N hN hEven]
  exact norm_tsum_le_tsum_norm hs

theorem switchSingularMain_density_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ cut : ℕ → ℕ → Prop,
      (∀ u a, cut u a → N < u^5 ∧ a^2 ≤ N) →
      let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
      |switchSingularMain N cut C₂ -
        (2*C₂*singularFactor N)*shortCentralDensity N cut| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  classical
  obtain ⟨K,hK,hRows⟩ := rowPrimes_density_uniform 4 (by decide)
  obtain ⟨H,hH,hHBound⟩ := correction_norm_log_bound
  let e := ε/3
  have he : 0 < e := by dsimp [e]; positivity
  let P₁ := 32*H*K
  let P₂ := 640*H
  let P₃ := 384*H
  have h₁ : 0 < P₁ := by dsimp [P₁]; positivity
  have h₂ : 0 < P₂ := by dsimp [P₂]; positivity
  have h₃ : 0 < P₃ := by dsimp [P₃]; positivity
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop (max 1 (P₁/e))
  have hs := ((tendsto_rpow_atTop (show 0 < (1/5 : ℝ) by norm_num)).comp hCast)
    |>.eventually_ge_atTop (4 : ℝ)
  have hsmall₂ := hCast.eventually
    ((isLittleO_log_rpow_rpow_atTop 2 (show 0 < (1/2 : ℝ) by norm_num)).bound (div_pos he h₂))
  have hsmall₃ := hCast.eventually
    ((isLittleO_log_rpow_rpow_atTop 3 (show 0 < (2/5 : ℝ) by norm_num)).bound (div_pos he h₃))
  filter_upwards [hRows,hl,hs,hsmall₂,hsmall₃,eventually_ge_atTop (81 : ℕ)]
    with N hRows hl hs hsmall₂ hsmall₃ hN
  intro hEven cut hcut
  let n := (N : ℝ)
  let l := Real.log n
  let s := n^(1/5 : ℝ)
  let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
  let M := 2*C₂*singularFactor N
  let P := Ioc (centralLeft N) (centralRight N)
  let S := switchPairs N cut
  let f := fun uv : ℕ × ℕ =>
    let a := uv.1*uv.2
    singularFactor a*(∑ w ∈ rowPrimes N a, 1/Real.log ((N-a*w : ℕ) : ℝ))
  let g := fun uv : ℕ × ℕ =>
    let a := uv.1*uv.2
    (1/(a.totient : ℝ))*(∑ p ∈ P, centralDensityWeight N a p)
  let w := fun uv : ℕ × ℕ => (1/((uv.1*uv.2).totient : ℝ))
  have hN0 : 0 < N := by omega
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hN0
  have hL : 1 ≤ l := (le_max_left _ _).trans hl
  have hl0 := zero_lt_one.trans_le hL
  have hs4 : 4 ≤ s := hs
  have hs0 : 0 < s := by linarith only [hs4]
  have hM : |M| ≤ H*l^2 := by
    obtain ⟨hS,hU⟩ := hHBound N hN0 hL
    exact (singularCoefficient_abs_le N hN0 hEven hS).trans hU
  have hf : switchSingularMain N cut C₂ = M * ∑ uv ∈ S, f uv := by
    unfold switchSingularMain
    rw [sum_switchBox_eq_rows N cut (by omega) hcut, mul_sum]
    apply sum_congr rfl
    intro uv huv
    have hcop : (uv.1*uv.2).Coprime N := (mem_filter.mp huv).2.2.2
    simp only [f, mul_sum]
    apply sum_congr rfl
    intro w _
    simp only [singularFactor_mul hcop, reflected, product, M]
    ring
  have hg : shortCentralDensity N cut = ∑ uv ∈ S, g uv := by
    unfold shortCentralDensity
    refine sum_congr rfl (fun uv _ => ?_)
    dsimp only [g]
    rw [mul_sum]
    exact sum_congr rfl (fun p _ => by simp only [centralDensityWeight, div_eq_mul_inv, mul_inv_rev]; ring)
  have hCard := switchPairs_card_le N cut (fun u a hc => (hcut u a hc).2)
  have hCard' : (S.card : ℝ) ≤ n^(1/2 : ℝ) := by
    have hsq : (N.sqrt : ℝ)^2 ≤ n := by dsimp [n]; exact_mod_cast Nat.sqrt_le' N
    have hr : (N.sqrt : ℝ) ≤ Real.sqrt n := by
      apply (sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).mp
      rwa [Real.sq_sqrt hn.le]
    have hC : (S.card : ℝ) ≤ N.sqrt := by exact_mod_cast hCard
    exact hC.trans (by simpa only [Real.sqrt_eq_rpow] using hr)
  have hTot : (∑ uv ∈ S, w uv) ≤ 8*l := by
    refine (switchPairs_totient_reciprocal_le N cut (fun u a hc => ?_)).trans ?_
    · exact (Nat.le_self_pow (by decide : 2 ≠ 0) a).trans ((hcut u a hc).2)
    · change 4*(1+l) ≤ 8*l; linarith only [hL]
  let A := 4*K*(n/l^6)
  let B := 640/l^2
  let C := (6/s^2)*(n*(8/l^2))
  have hrow (uv : ℕ × ℕ) (huv : uv ∈ S) : |f uv-g uv| ≤ A*w uv+B+C*w uv := by
    obtain ⟨hp,hlt,hc,_⟩ := mem_filter.mp huv
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    let u := uv.1
    let v := uv.2
    let a := u*v
    have huP : u.Prime := (mem_filter.mp hu).2
    have hvP : v.Prime := (mem_filter.mp hv).2
    obtain ⟨hrough,hSquare⟩ := hcut u a hc
    have ha0 : 0 < a := Nat.mul_pos huP.pos hvP.pos
    have hsU : s ≤ (u : ℝ) := by
      apply (pow_le_pow_iff_left₀ hs0.le (Nat.cast_nonneg u) (by decide : 5 ≠ 0)).mp
      dsimp [s]
      rw [← Real.rpow_natCast (n^(1/5 : ℝ)) 5, ← Real.rpow_mul hn.le]
      norm_num
      dsimp only [n]
      exact_mod_cast hrough.le
    have hu4 : 4 ≤ u := by exact_mod_cast hs4.trans hsU
    have ht : (0 : ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr ha0
    have hta : (a.totient : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.totient_le a
    have hBrow := hRows a ha0 hSquare
    change |f uv-g uv| ≤ _
    apply (row_main_compare N u v hN huP hvP hlt hu4 hSquare hL (K*((n/(a : ℝ))/l^6)) hBrow).trans
    have hh : 1/(a : ℝ) ≤ 1/(a.totient : ℝ) := one_div_le_one_div_of_le ht hta
    have hsrec : 6/(u : ℝ)^2 ≤ 6/s^2 := div_le_div_of_nonneg_left
      (by norm_num) (sq_pos_of_pos hs0) (pow_le_pow_left₀ hs0.le hsU 2)
    have hArow : 4*(K*((n/(a : ℝ))/l^6)) ≤ A*w uv := by
      have hb := mul_le_mul_of_nonneg_left hh (show 0 ≤ A by dsimp [A]; positivity)
      convert hb using 1
      dsimp only [A,a,u,v]
      ring
    have hCrow : ((6/(u : ℝ)^2)/(a.totient : ℝ))*(n*(8/l^2)) ≤ C*w uv := by
      have hz := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsrec ht.le)
        (show 0 ≤ n*(8/l^2) by positivity)
      convert hz using 1
      dsimp only [C,w,a,u,v]
      ring
    exact add_le_add (add_le_add hArow le_rfl) hCrow
  have hBound : |∑ uv ∈ S, (f uv-g uv)| ≤ A*(8*l)+B*n^(1/2 : ℝ)+C*(8*l) := by
    have hx := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hrow)
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hx
    apply hx.trans
    rw [mul_comm (S.card : ℝ) B]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hTot (by dsimp [A]; positivity))
      (mul_le_mul_of_nonneg_left hCard' (by dsimp [B]; positivity)))
      (mul_le_mul_of_nonneg_left hTot (by dsimp [C]; positivity))
  have hsq : s^2 = n^(2/5 : ℝ) := by
    dsimp only [s]
    rw [← Real.rpow_natCast (n^(1/5 : ℝ)) 2, ← Real.rpow_mul hn.le]
    norm_num
  have hlog₁ : P₁/e ≤ l := (le_max_right _ _).trans hl
  have hlog₂ : l^2 ≤ (e/P₂)*n^(1/2 : ℝ) := by
    change ‖l^(2 : ℝ)‖ ≤ (e/P₂)*‖n^(1/2 : ℝ)‖ at hsmall₂
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg l),
      Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)] using hsmall₂
  have hlog₃ : l^3 ≤ (e/P₃)*s^2 := by
    rw [hsq]
    change ‖l^(3 : ℝ)‖ ≤ (e/P₃)*‖n^(2/5 : ℝ)‖ at hsmall₃
    simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg hl0.le 3), Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)]
      using hsmall₃
  have hB₁ : H*l^2*(A*(8*l)) ≤ e*(n/l^2) := by
    have hh : P₁/l ≤ e := (div_le_iff₀ hl0).mpr
      (by simpa only [mul_comm] using (div_le_iff₀ he).mp hlog₁)
    calc
      _ = (P₁/l)*(n/l^2) := by dsimp only [P₁,A]; field_simp [hl0.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  have hB₂ : H*l^2*(B*n^(1/2 : ℝ)) ≤ e*(n/l^2) := by
    have hpow : n^(1/2 : ℝ)*n^(1/2 : ℝ) = n := by rw [← Real.rpow_add hn]; norm_num
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sq_pos_of_pos hl0)).mpr
    rw [show H*l^2*(B*n^(1/2 : ℝ))*l^2 = (P₂*n^(1/2 : ℝ))*l^2 by
      dsimp only [P₂,B]; field_simp [hl0.ne']]
    calc
      _ ≤ (P₂*n^(1/2 : ℝ))*((e/P₂)*n^(1/2 : ℝ)) := mul_le_mul_of_nonneg_left hlog₂ (by positivity)
      _ = (P₂*(e/P₂))*(n^(1/2 : ℝ)*n^(1/2 : ℝ)) := by ring
      _ = e*n := by rw [mul_div_cancel₀ _ h₂.ne', hpow]
  have hB₃ : H*l^2*(C*(8*l)) ≤ e*(n/l^2) := by
    have hh : P₃*l^3/s^2 ≤ e := (div_le_iff₀ (sq_pos_of_pos hs0)).mpr
      (calc
        _ ≤ P₃*((e/P₃)*s^2) := mul_le_mul_of_nonneg_left hlog₃ h₃.le
        _ = _ := by field_simp [h₃.ne'])
    calc
      _ = (P₃*l^3/s^2)*(n/l^2) := by dsimp only [P₃,C]; field_simp [hl0.ne',hs0.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  change |switchSingularMain N cut C₂ - M*shortCentralDensity N cut| ≤ ε*(n/l^2)
  rw [hf,hg,← mul_sub,← sum_sub_distrib,abs_mul]
  calc
    _ ≤ (H*l^2)*(A*(8*l)+B*n^(1/2 : ℝ)+C*(8*l)) :=
      mul_le_mul hM hBound (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_add,mul_add]
      exact (add_le_add (add_le_add hB₁ hB₂) hB₃).trans_eq (by dsimp only [e]; ring)

#print axioms switchSingularMain_density_eventually_le

/-- In the Blue box the entire short model accounts for the frozen
singular main term at the required scale. -/
theorem blue_short_model_main_error (ε : ℝ) (hε : 0 < ε)
    (hPrefix : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m →
      |moebiusPrefix m| ≤ C*(m : ℝ)/(Real.log (m : ℝ))^j) :
    ∀ᶠ N : ℕ in atTop, Even N →
      let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
      |shortPrimeModel N (shortSwitchLevel N) (blueCut N) -
        switchSingularMain N (blueCut N) C₂| ≤ ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  have hHalf : 0 < ε/2 := half_pos hε
  filter_upwards [blue_shortPrimeModel_density_eventually_le (ε/2) hHalf hPrefix,
    switchSingularMain_density_eventually_le (ε/2) hHalf, eventually_ge_atTop (32 : ℕ)]
    with N hShort hMain hN
  intro hEven
  let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
  let M := (2*C₂*singularFactor N)*shortCentralDensity N (blueCut N)
  let S := shortPrimeModel N (shortSwitchLevel N) (blueCut N)
  let F := switchSingularMain N (blueCut N) C₂
  let x := (N : ℝ)/(Real.log (N : ℝ))^2
  have hS : |S-M| ≤ (ε/2)*x := hShort hEven
  have hF : |F-M| ≤ (ε/2)*x := hMain hEven (blueCut N)
    (fun _ _ hc => ⟨hc.1, blueCut_square (by omega) hc⟩)
  change |S-F| ≤ ε*x
  calc
    _ = |(S-M)-(F-M)| := by congr 1; ring
    _ ≤ |S-M|+|F-M| := abs_sub _ _
    _ ≤ (ε/2)*x+(ε/2)*x := add_le_add hS hF
    _ = _ := by ring

/-- For Blue the residual in the official count is the raw signed
long divisor block, to a two-sided negligible error. -/
theorem blue_count_minus_main_minus_long (ε : ℝ) (hε : 0 < ε)
    (hPrefix : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m →
      |moebiusPrefix m| ≤ C*(m : ℝ)/(Real.log (m : ℝ))^j) :
    ∀ᶠ N : ℕ in atTop, Even N →
      let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
      |(∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N) C₂ -
        divisorPrimeBlock N (blueCut N) (fun a d => shortSwitchLevel N < a*d)| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  have hHalf : 0 < ε/2 := half_pos hε
  filter_upwards [blue_short_model_main_error (ε/2) hHalf hPrefix,
    switchCount_model_plus_long_eventually_le (ε/2) hHalf, eventually_ge_atTop (32 : ℕ)]
    with N hMain hSplit hN
  intro hEven
  let D := shortSwitchLevel N
  let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
  let C := ∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)
  let F := switchSingularMain N (blueCut N) C₂
  let S := shortPrimeModel N D (blueCut N)
  let L := divisorPrimeBlock N (blueCut N) (fun a d => D < a*d)
  let x := (N : ℝ)/(Real.log (N : ℝ))^2
  have hD : (D : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) := Nat.floor_le (by positivity)
  have hC : |C-(S+L)| ≤ (ε/2)*x := hSplit D (blueCut N) hD
    (fun _ _ hc => ⟨hc.1, blueCut_square (by omega) hc⟩)
  have hS : |S-F| ≤ (ε/2)*x := hMain hEven
  change |C-F-L| ≤ ε*x
  calc
    _ = |(C-(S+L))+(S-F)| := by congr 1; ring
    _ ≤ |C-(S+L)|+|S-F| := abs_add_le _ _
    _ ≤ (ε/2)*x+(ε/2)*x := add_le_add hC hS
    _ = _ := by ring

#print axioms blue_short_model_main_error
#print axioms blue_count_minus_main_minus_long

end RoughFifthSwitch
