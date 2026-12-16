import RoughFifthCorrectionUniform

open Finset Filter

namespace RoughFifthSwitch

private theorem moments_crude (T Y : ℕ) (hTY : T ≤ Y) :
    |moebiusMoment T (fun _ => 1)| ≤ 1+Real.log (Y : ℝ) ∧
      |moebiusMoment T (fun d => Real.log (d : ℝ))+1| ≤ (1+Real.log (Y : ℝ))^2 := by
  have hlogY := Real.log_natCast_nonneg Y
  obtain rfl | hT := eq_zero_or_pos T
  · constructor
    · simpa [moebiusMoment] using (show 0 ≤ 1+Real.log (Y : ℝ) by positivity)
    · have he : moebiusMoment 0 (fun d => Real.log (d : ℝ)) = 0 := by simp [moebiusMoment]
      rw [he, zero_add, abs_one]
      nlinarith only [hlogY, sq_nonneg (Real.log (Y : ℝ))]
  have hLog : Real.log (T : ℝ) ≤ Real.log (Y : ℝ) :=
    Real.log_le_log (by exact_mod_cast hT) (by exact_mod_cast hTY)
  have hH : (∑ n ∈ Icc 1 T, 1/(n : ℝ)) ≤ 1+Real.log (Y : ℝ) := by
    rw [← harmonic_eq_interval]
    exact (harmonic_le_one_add_log T).trans (add_le_add le_rfl hLog)
  have hμ (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hFirst : |moebiusMoment T (fun _ => 1)| ≤ 1+Real.log (Y : ℝ) := by
    unfold moebiusMoment
    simp only [mul_one]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans ?_ hH
    exact sum_le_sum (fun n _ => by
      rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
      exact div_le_div_of_nonneg_right (hμ n) (Nat.cast_nonneg n))
  have hSecond : |moebiusMoment T (fun d => Real.log (d : ℝ))| ≤
      Real.log (Y : ℝ)*(1+Real.log (Y : ℝ)) := by
    unfold moebiusMoment
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ n ∈ Icc 1 T, Real.log (Y : ℝ)*(1/(n : ℝ)) := by
        apply sum_le_sum
        intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
        have hle : Real.log (n : ℝ) ≤ Real.log (Y : ℝ) :=
          Real.log_le_log hn0 (by exact_mod_cast (mem_Icc.mp hn).2.trans hTY)
        rw [abs_mul, abs_div, abs_of_pos hn0, abs_of_nonneg (Real.log_natCast_nonneg n), mul_comm]
        exact mul_le_mul hle (div_le_div_of_nonneg_right (hμ n) hn0.le)
          (by positivity) hlogY
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hH hlogY
  refine ⟨hFirst, (abs_add_le _ _).trans ?_⟩
  rw [abs_one]
  nlinarith only [hSecond, hlogY]

/-- The divisor moments have uniform logarithmic error when the cutoff
ranges over a polynomial-sized interval. -/
theorem short_moments_uniform_of_prefix (k : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hPrefix : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m →
      |moebiusPrefix m| ≤ C*(m : ℝ)/(Real.log (m : ℝ))^j) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ Y : ℕ, Y ≤ N → (N : ℝ)^(2*δ) ≤ (Y : ℝ) →
        |truncatedMoebiusTotient N Y (fun _ => 1)| ≤ K/(Real.log (N : ℝ))^k ∧
        |truncatedMoebiusTotient N Y (fun d => Real.log (d : ℝ)) +
          2*(∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1) *
            singularFactor N| ≤ K/(Real.log (N : ℝ))^k := by
  let b := k+3
  obtain ⟨A, hA, hRate⟩ := moebius_moments_log_rate b hPrefix
  obtain ⟨M, hM, hM0⟩ := correction_norm_log_bound
  obtain ⟨Q, hQ, hQ0⟩ := correction_norm_quarter_bound (δ/8) (by positivity)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hRate
  let C := A/(δ/2)^b
  have hC : 0 < C := by dsimp [C]; positivity
  let K := 2*C*M+12*Q
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop hδ).comp hCast).eventually_ge_atTop
    (max (2*(max T₀ 2 : ℕ) : ℝ) (4 : ℝ))
  have hLog := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop
    (max (2*Real.log 2/δ) 1)
  have hShrink := hCast.eventually
    ((isLittleO_log_rpow_rpow_atTop (b : ℝ) (show 0 < δ/8 by positivity)).eventuallyLE)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [hGrow, hLog, hShrink, eventually_ge_atTop (2 : ℕ)]
    with N hGrow hLog hShrink hN hEven Y hYN hY
  let n := (N : ℝ)
  let l := Real.log n
  let z := n^δ
  let X := ⌊z⌋₊
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < N by omega)
  have hl : 1 ≤ l := (le_max_right _ _).trans hLog
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hz4 : 4 ≤ z := (le_max_right _ _).trans hGrow
  have hX1 : (X : ℝ) ≤ z := Nat.floor_le (by positivity)
  have hX2 : z/2 ≤ (X : ℝ) := by linarith only [Nat.lt_floor_add_one z, hz4]
  have hX0 : 0 < X := by
    exact_mod_cast (show (0 : ℝ) < X by linarith only [hX2, hz4])
  have hXT : T₀ ≤ X := by
    have h := (le_max_left _ _).trans hGrow
    change 2 * ((max T₀ 2 : ℕ) : ℝ) ≤ z at h
    have he : (T₀ : ℝ) ≤ (max T₀ 2 : ℕ) := by exact_mod_cast le_max_left T₀ 2
    exact_mod_cast (show (T₀ : ℝ) ≤ X by linarith only [h, he, hX2])
  have hXsq : X*X ≤ Y := by
    have hz : z^2 = n^(2*δ) := by
      dsimp [z]
      rw [← Real.rpow_natCast (n^δ) 2, ← Real.rpow_mul hn.le]
      push_cast
      ring_nf
    have he := (pow_le_pow_left₀ (Nat.cast_nonneg X) hX1 2).trans (hz.le.trans hY)
    rw [pow_two] at he
    exact_mod_cast he
  have hXYdiv : X ≤ Y/X := (Nat.le_div_iff_mul_le hX0).mpr hXsq
  have hXY : X ≤ Y := hXYdiv.trans (Nat.div_le_self ..)
  have hlX : (δ/2)*l ≤ Real.log (X : ℝ) := by
    have hhalf : 0 < z/2 := by linarith only [hz4]
    have h := Real.log_le_log hhalf hX2
    rw [Real.log_div (by dsimp [z]; positivity) (by norm_num), Real.log_rpow hn] at h
    have hwide : 2*Real.log 2/δ ≤ l := (le_max_left _ _).trans hLog
    have hw := (div_le_iff₀ hδ).mp hwide
    linarith only [h, hw]
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hX0.trans_le hXY
  have hLY : Real.log (Y : ℝ) ≤ l := Real.log_le_log hY0 (by dsimp [n]; exact_mod_cast hYN)
  have hpoint : ∀ T : ℕ, Y/X ≤ T →
      |moebiusMoment T (fun _ => 1)| ≤ C/l^b ∧
        |moebiusMoment T (fun d => Real.log (d : ℝ))+1| ≤ C/l^b := by
    intro T hT
    have hXT' := hXYdiv.trans hT
    have hlogT : (δ/2)*l ≤ Real.log (T : ℝ) :=
      hlX.trans (Real.log_le_log (by exact_mod_cast hX0) (by exact_mod_cast hXT'))
    have hCoef : A/(Real.log (T : ℝ))^b ≤ C/l^b := by
      calc
        _ ≤ A/((δ/2)*l)^b := div_le_div_of_nonneg_left hA.le (by positivity)
          (pow_le_pow_left₀ (by positivity) hlogT b)
        _ = _ := by simp only [C, mul_pow, div_eq_mul_inv, mul_inv_rev]; ring
    obtain ⟨h₁,h₂⟩ := hT₀ T (hXT.trans hXT')
    exact ⟨h₁.trans hCoef, h₂.trans hCoef⟩
  have hcrude (T : ℕ) (hTY : T ≤ Y) :
      |moebiusMoment T (fun _ => 1)| ≤ 2*l ∧
        |moebiusMoment T (fun d => Real.log (d : ℝ))+1| ≤ 4*l^2 := by
    obtain ⟨h₁,h₂⟩ := moments_crude T Y hTY
    have hlin : 1+Real.log (Y : ℝ) ≤ 2*l := by linarith only [hLY, hl]
    exact ⟨h₁.trans hlin, h₂.trans ((pow_le_pow_left₀ (by positivity) hlin 2).trans_eq (by ring))⟩
  have hN0 : 0 < N := by omega
  have hSch := short_moments_error N X Y (C/l^b) (C/l^b) (2*l) (4*l^2)
    hN0 hEven hX0 hXY (by positivity) (by positivity) (by positivity)
    (by nlinarith only [hl, sq_nonneg (l-1)]) hpoint hcrude
  dsimp only at hSch
  have hNT := hM0 N hN0 hl
  have hQY := (hQ0 N hN0).2
  let S := n^(δ/8)
  have hS : 0 < S := by dsimp [S]; positivity
  have hXq : S^2/2 ≤ (X : ℝ)^(1/4 : ℝ) := by
    calc
      _ ≤ S^2*((1/2 : ℝ)^(1/4 : ℝ)) := by
        have hhalf : (1/2 : ℝ) ≤ (1/2 : ℝ)^(1/4 : ℝ) := by
          have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1/2)
            (by norm_num : (1/2 : ℝ) ≤ 1) (by norm_num : (1/4 : ℝ) ≤ 1)
          simpa only [Real.rpow_one] using h
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hhalf) (sq_nonneg S)
      _ = (z/2)^(1/4 : ℝ) := by
        rw [show z/2 = z*(1/2) by ring, Real.mul_rpow (by positivity) (by norm_num)]
        congr 1
        dsimp only [z, S]
        rw [← Real.rpow_natCast (n^(δ/8 : ℝ)) 2, ← Real.rpow_mul hn.le, ← Real.rpow_mul hn.le]
        congr 1
        norm_num
        ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hX2 (by norm_num)
  have hSQ : (∑' m, correctionMomentWeight N (1/4 : ℝ) m)/(X : ℝ)^(1/4 : ℝ) ≤ 2*Q/S := by
    have hxq : 0 < (X : ℝ)^(1/4 : ℝ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hX0) _
    apply (div_le_iff₀ hxq).mpr
    calc
      _ ≤ Q*S := hQY
      _ = (2*Q/S)*(S^2/2) := by field_simp [hS.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hXq (by positivity)
  have hLogPow : l^b ≤ S := by
    change ‖l^(b : ℝ)‖ ≤ ‖S‖ at hShrink
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl0.le _),
      Real.norm_of_nonneg hS.le] using hShrink
  have hBound := hSQ.trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*Q)
    (by positivity : 0 < l^b) hLogPow)
  have hSum (coeff₀ coeff₁ : ℝ) (h₀ : 0 ≤ coeff₀) (h₁ : 0 ≤ coeff₁)
      (hc₀ : coeff₀ ≤ 2*l*C/l^b) (hc₁ : coeff₁ ≤ 6*l^2) :
      coeff₀*(∑' m, correctionMomentWeight N 0 m) +
        coeff₁*((∑' m, correctionMomentWeight N (1/4 : ℝ) m)/(X : ℝ)^(1/4 : ℝ)) ≤ K/l^k := by
    have hg := mul_le_mul hc₀ hNT.2
      (tsum_nonneg (fun m => correctionMomentWeight_nonneg _ _ _)) (by positivity)
    have hh := mul_le_mul hc₁ hBound
      (div_nonneg (tsum_nonneg (fun m => correctionMomentWeight_nonneg _ _ _)) (by positivity))
      (by positivity)
    calc
      _ ≤ (2*l*C/l^b)*(M*l^2)+(6*l^2)*(2*Q/l^b) := add_le_add hg hh
      _ ≤ (2*l*C/l^b)*(M*l^2)+(6*l^3)*(2*Q/l^b) := by
        have hp : l^2 ≤ l^3 := pow_le_pow_right₀ hl (by decide)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity))
      _ = _ := by
        dsimp [b, K]
        rw [pow_add]
        field_simp [hl0.ne']
        ring
  refine ⟨hSch.1.trans (hSum _ _ (by positivity) (by positivity) ?_ ?_),
    hSch.2.trans (hSum _ _ (by positivity) (by positivity) ?_ ?_)⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have he := mul_le_mul_of_nonneg_right (show 1 ≤ 2*l by linarith) hC.le
    simpa only [one_mul] using he
  · nlinarith only [hl, sq_nonneg (l-1)]
  · calc
      _ = (Real.log (Y : ℝ)+1)*(C/l^b) := by ring
      _ ≤ (2*l)*(C/l^b) :=
        mul_le_mul_of_nonneg_right (by linarith only [hLY, hl]) (by positivity)
      _ = _ := by ring
  · have he := mul_le_mul_of_nonneg_right hLY (show 0 ≤ 2*l by positivity)
    linarith only [he]

#print axioms short_moments_uniform_of_prefix

theorem blue_moments_uniform_above_short_level (k : ℕ)
    (hPrefix : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m →
      |moebiusPrefix m| ≤ C*(m : ℝ)/(Real.log (m : ℝ))^j) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D u a : ℕ, shortSwitchLevel N ≤ D → D ≤ N → 0 < a → blueCut N u a →
        let Y := D/a
        |truncatedMoebiusTotient N Y (fun _ => 1)| ≤ K/(Real.log (N : ℝ))^k ∧
        |truncatedMoebiusTotient N Y (fun d => Real.log (d : ℝ)) +
          2*(∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1) *
            singularFactor N| ≤ K/(Real.log (N : ℝ))^k := by
  obtain ⟨K, hK, hModel⟩ := short_moments_uniform_of_prefix k
    (show 0 < (1/80 : ℝ) by norm_num) hPrefix
  refine ⟨K, hK, ?_⟩
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPow := ((tendsto_rpow_atTop (show 0 < (1/120 : ℝ) by norm_num)).comp hCast)
  filter_upwards [hModel, blue_short_model_range, hPow.eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (1 : ℕ)] with N hModel hRange hPow hN
  intro hEven D u a hLo hHi ha hu
  let x := (N : ℝ)
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hx0 := zero_lt_one.trans_le hx
  let Y := D/a
  have hY : x^(2*(1/80 : ℝ)) ≤ (Y : ℝ) := by
    apply le_trans _ ((hRange u a ha hu).trans (by exact_mod_cast Nat.div_le_div_right hLo))
    trans x^(1/40 : ℝ)
    · norm_num
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      rw [show (1/30 : ℝ) = 1/40+1/120 by norm_num, Real.rpow_add hx0]
      exact mul_le_mul_of_nonneg_left hPow (by positivity)
  exact hModel hEven Y ((Nat.div_le_self ..).trans hHi) hY

theorem blue_short_moments_uniform (k : ℕ)
    (hPrefix : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m →
      |moebiusPrefix m| ≤ C*(m : ℝ)/(Real.log (m : ℝ))^j) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ u a : ℕ, 0 < a → blueCut N u a →
        let Y := shortSwitchLevel N/a
        |truncatedMoebiusTotient N Y (fun _ => 1)| ≤ K/(Real.log (N : ℝ))^k ∧
        |truncatedMoebiusTotient N Y (fun d => Real.log (d : ℝ)) +
          2*(∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1) *
            singularFactor N| ≤ K/(Real.log (N : ℝ))^k := by
  obtain ⟨K,hK,hM⟩ := blue_moments_uniform_above_short_level k hPrefix
  refine ⟨K,hK,?_⟩
  filter_upwards [hM,eventually_ge_atTop (1 : ℕ)] with N hM hN
  let x := (N : ℝ)
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hN' : shortSwitchLevel N ≤ N := by
    have h := (Nat.floor_le (show 0 ≤ x^(9/20 : ℝ) by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hx (show (9/20 : ℝ) ≤ 1 by norm_num))
    rw [Real.rpow_one] at h
    exact_mod_cast (show (shortSwitchLevel N : ℝ) ≤ (N : ℝ) from h)
  intro hEven u a ha hu
  exact hM hEven (shortSwitchLevel N) u a le_rfl hN' ha hu

#print axioms blue_short_moments_uniform

private theorem switchPairs_primes {N : ℕ} {cut : ℕ → ℕ → Prop} {uv : ℕ × ℕ}
    (h : uv ∈ switchPairs N cut) :
    uv.1.Prime ∧ uv.2.Prime ∧ uv.1 < uv.2 ∧ cut uv.1 (uv.1*uv.2) := by
  classical
  obtain ⟨hm, hlt, hc, _⟩ := mem_filter.mp h
  obtain ⟨hu, hv⟩ := mem_product.mp hm
  exact ⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2, hlt, hc⟩

theorem switchPairs_totient_reciprocal_le (N : ℕ) (cut : ℕ → ℕ → Prop)
    (hcut : ∀ u a : ℕ, cut u a → a ≤ N) :
    (∑ uv ∈ switchPairs N cut, 1/((uv.1*uv.2).totient : ℝ)) ≤
      4*(1+Real.log (N : ℝ)) := by
  classical
  let S := switchPairs N cut
  let f := fun uv : ℕ × ℕ => uv.1*uv.2
  have hInj : Set.InjOn f S := by
    intro uv huv vw hvw he
    obtain ⟨hu, hv, hlt, _⟩ := switchPairs_primes huv
    obtain ⟨hv', hw', hlt', _⟩ := switchPairs_primes hvw
    have hmin := congrArg Nat.minFac he
    dsimp only [f] at hmin
    rw [minFac_mul_of_primes hu hv hlt, minFac_mul_of_primes hv' hw' hlt'] at hmin
    dsimp only [f] at he
    rw [← hmin] at he
    exact Prod.ext hmin (Nat.eq_of_mul_eq_mul_left hu.pos he)
  have hImg : S.image f ⊆ Icc 1 N := by
    intro m hm
    obtain ⟨uv, huv, rfl⟩ := mem_image.mp hm
    obtain ⟨hu, hv, _, hc⟩ := switchPairs_primes huv
    exact mem_Icc.mpr ⟨Nat.mul_pos hu.pos hv.pos, hcut _ _ hc⟩
  have hInv (uv : ℕ × ℕ) (huv : uv ∈ S) : 1/((f uv).totient : ℝ) ≤ 4/(f uv : ℝ) := by
    obtain ⟨hu, hv, hlt, _⟩ := switchPairs_primes huv
    have hco : uv.1.Coprime uv.2 := hu.coprime_iff_not_dvd.mpr
      (fun hd => hlt.ne ((Nat.prime_dvd_prime_iff_eq hu hv).mp hd))
    dsimp only [f]
    have htot : (0 : ℝ) < (uv.1*uv.2).totient := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hu.pos hv.pos)
    have ha : (0 : ℝ) < ((uv.1*uv.2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hu.pos hv.pos
    apply (div_le_div_iff₀ htot ha).mpr
    rw [Nat.totient_mul hco, Nat.totient_prime hu, Nat.totient_prime hv]
    push_cast [Nat.cast_sub hu.one_le, Nat.cast_sub hv.one_le]
    have hu2 : (2 : ℝ) ≤ uv.1 := by exact_mod_cast hu.two_le
    have hv2 : (2 : ℝ) ≤ uv.2 := by exact_mod_cast hv.two_le
    have hh := mul_le_mul (show (uv.1 : ℝ) ≤ 2*((uv.1 : ℝ)-1) by linarith)
      (show (uv.2 : ℝ) ≤ 2*((uv.2 : ℝ)-1) by linarith)
      (Nat.cast_nonneg _) (by linarith)
    nlinarith only [hh]
  change (∑ uv ∈ S, 1/((f uv).totient : ℝ)) ≤ _
  calc
    _ ≤ ∑ uv ∈ S, 4/(f uv : ℝ) := sum_le_sum hInv
    _ = ∑ m ∈ S.image f, 4/(m : ℝ) := (sum_image (f := fun m : ℕ => (4 : ℝ)/(m : ℝ)) hInj).symm
    _ ≤ ∑ m ∈ Icc 1 N, 4/(m : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _ => by positivity)
    _ = 4*(harmonic N : ℝ) := by
      rw [harmonic_eq_interval, mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by norm_num)

#print axioms switchPairs_totient_reciprocal_le

noncomputable def shortCentralDensity (N : ℕ) (cut : ℕ → ℕ → Prop) : ℝ :=
  ∑ uv ∈ switchPairs N cut, ∑ p ∈ Ioc (centralLeft N) (centralRight N),
    let a := uv.1*uv.2
    1/Real.log (((N : ℝ)-(p : ℝ))/(a : ℝ))/((a.totient : ℝ)*Real.log (p : ℝ))

theorem blue_model_density_above_short_level (ε : ℝ) (hε : 0 < ε)
    (hPrefix : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m →
      |moebiusPrefix m| ≤ C*(m : ℝ)/(Real.log (m : ℝ))^j) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D : ℕ, shortSwitchLevel N ≤ D → D^2 ≤ N →
      let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1
      |shortPrimeModel N D (blueCut N) -
        (2*C₂*singularFactor N)*shortCentralDensity N (blueCut N)| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  obtain ⟨K, hK, hMom⟩ := blue_moments_uniform_above_short_level 3 hPrefix
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (max 1 (80*K/ε))
  filter_upwards [hMom, hLog, eventually_ge_atTop (81 : ℕ)] with N hMom hLog hN
  intro hEven D hLo hD
  let L := Real.log (N : ℝ)
  let E := K/L^3
  let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
  let M := 2*C₂*singularFactor N
  let P := Ioc (centralLeft N) (centralRight N)
  let S := switchPairs N (blueCut N)
  let f := fun (uv : ℕ × ℕ) (p : ℕ) =>
    let a := uv.1*uv.2
    let Y := D/a
    (truncatedMoebiusTotient N Y (fun _ => 1) -
      (truncatedMoebiusTotient N Y (fun d => Real.log (d : ℝ)) + M) /
      Real.log (((N : ℝ)-(p : ℝ))/(a : ℝ))) / ((a.totient : ℝ)*Real.log (p : ℝ))
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : 1 ≤ L := (le_max_left _ _).trans hLog
  have hL0 := zero_lt_one.trans_le hL
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hHi : D ≤ N := (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans hD
  have hRow (uv : ℕ × ℕ) (huv : uv ∈ S) (p : ℕ) (hp : p ∈ P) :
      |f uv p| ≤ (10*E/L)*(1/((uv.1*uv.2).totient : ℝ)) := by
    obtain ⟨hu,hv,_,hc⟩ := switchPairs_primes huv
    let a := uv.1*uv.2
    let Y := D/a
    have ha : 0 < a := Nat.mul_pos hu.pos hv.pos
    have hp' := central_mem_iff.mp hp
    have hpr : (N : ℝ) < 3*(p : ℝ) := by exact_mod_cast hp'.1
    have hpr' : 3*(p : ℝ) < 2*(N : ℝ) := by exact_mod_cast hp'.2
    obtain ⟨hX,hW,_⟩ := central_log_bounds (d := 1) (x := (p : ℝ)) hN ha one_pos
      (by simpa only [mul_one] using blueCut_square (by omega) hc)
      (by linarith only [hpr]) (by linarith only [hpr'])
    let w := Real.log (((N : ℝ)-(p : ℝ))/(a : ℝ))
    let b := Real.log (p : ℝ)
    let A := truncatedMoebiusTotient N Y (fun _ => 1)
    let B := truncatedMoebiusTotient N Y (fun d => Real.log (d : ℝ))+M
    have hW' : L/4 ≤ w := hW
    have hX' : L/2 ≤ b := hX
    have hw0 : 0 < w := (by positivity : 0 < L/4).trans_le hW'
    have hb0 : 0 < b := (by positivity : 0 < L/2).trans_le hX'
    have ht : (0 : ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr ha
    have hm : |A| ≤ E ∧ |B| ≤ E := hMom hEven D uv.1 a hLo hHi ha hc
    have hBr : |A-B/w| ≤ 5*E := by
      apply (abs_sub _ _).trans
      rw [abs_div, abs_of_pos hw0]
      have hwq : (1 : ℝ)/4 ≤ w := by linarith only [hW', hL]
      calc
        _ ≤ E+E/w := add_le_add hm.1 (div_le_div_of_nonneg_right hm.2 hw0.le)
        _ ≤ E+E/(1/4 : ℝ) :=
          add_le_add le_rfl (div_le_div_of_nonneg_left hE (by norm_num) hwq)
        _ = _ := by ring
    change |(A-B/w)/((a.totient : ℝ)*b)| ≤ _
    rw [abs_div, abs_of_pos (mul_pos ht hb0)]
    calc
      _ ≤ 5*E/((a.totient : ℝ)*b) := div_le_div_of_nonneg_right hBr (by positivity)
      _ ≤ 5*E/((a.totient : ℝ)*(L/2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hX' ht.le)
      _ = _ := by ring
  have hP : P.card ≤ N := by
    have hsub : P ⊆ Icc 1 N := by
      intro p hp
      obtain ⟨h₁,h₂⟩ := central_mem_iff.mp hp
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hTot := switchPairs_totient_reciprocal_le N (blueCut N) (fun u a hc => by
    have hs := blueCut_square (by omega) hc
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) a).trans hs)
  have hexact : shortPrimeModel N D (blueCut N) -
      M*shortCentralDensity N (blueCut N) = ∑ uv ∈ S, ∑ p ∈ P, f uv p := by
    rw [shortPrimeModel_eq_moments N _ _ hD (fun _ _ hc => hc.1)]
    unfold shortCentralDensity
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun uv _ => sum_congr rfl (fun p _ => by dsimp only [f]; ring))
  change |shortPrimeModel N D (blueCut N) -
    M*shortCentralDensity N (blueCut N)| ≤ _
  rw [hexact]
  calc
    _ ≤ ∑ uv ∈ S, ∑ p ∈ P, |f uv p| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ uv ∈ S, ∑ _p ∈ P, (10*E/L)*(1/((uv.1*uv.2).totient : ℝ)) :=
      sum_le_sum (fun uv huv => sum_le_sum (fun p hp => hRow uv huv p hp))
    _ = ((P.card : ℝ)*(10*E/L))*(∑ uv ∈ S, 1/((uv.1*uv.2).totient : ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by simp only [sum_const, nsmul_eq_mul, mul_assoc])
    _ ≤ ((N : ℝ)*(10*E/L))*(8*L) := by
      have hP' : (P.card : ℝ) ≤ N := by exact_mod_cast hP
      have ht : (∑ uv ∈ S, 1/((uv.1*uv.2).totient : ℝ)) ≤ 8*L := by
        apply hTot.trans
        change 4*(1+L) ≤ 8*L
        linarith only [hL]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hP' (by positivity)) ht
        (sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = (80*K/L)*((N : ℝ)/L^2) := by dsimp only [E]; field_simp [hL0.ne']; ring
    _ ≤ _ := by
      have hle : 80*K/ε ≤ L := (le_max_right _ _).trans hLog
      exact mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hL0).mpr (by simpa only [mul_comm] using (div_le_iff₀ hε).mp hle))
        (by positivity)

theorem blue_shortPrimeModel_density_eventually_le (ε : ℝ) (hε : 0 < ε)
    (hPrefix : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m →
      |moebiusPrefix m| ≤ C*(m : ℝ)/(Real.log (m : ℝ))^j) :
    ∀ᶠ N : ℕ in atTop, Even N →
      let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1
      |shortPrimeModel N (shortSwitchLevel N) (blueCut N) -
        (2*C₂*singularFactor N)*shortCentralDensity N (blueCut N)| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  filter_upwards [blue_model_density_above_short_level ε hε hPrefix,eventually_ge_atTop (1 : ℕ)]
    with N hM hN hEven
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : (shortSwitchLevel N)^2 ≤ N := by
    have hb := (Nat.floor_le (by positivity : 0 ≤ (N : ℝ)^(9/20 : ℝ))).trans
      (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num : (9/20 : ℝ) ≤ 1/2))
    rw [← Real.sqrt_eq_rpow] at hb
    have he := (pow_le_pow_left₀ (Nat.cast_nonneg (shortSwitchLevel N)) hb 2).trans_eq
      (Real.sq_sqrt (Nat.cast_nonneg N))
    exact_mod_cast he
  exact hM hEven (shortSwitchLevel N) le_rfl hD

#print axioms blue_model_density_above_short_level
#print axioms blue_shortPrimeModel_density_eventually_le

end RoughFifthSwitch
