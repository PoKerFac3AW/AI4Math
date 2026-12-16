import RoughFifthShortError
import Conjectures.Goldbach.RoughFifthMass

open Finset Filter
open GoldbachRoughFifth OAI.LargePrimeGaps

namespace RoughFifthSwitch

theorem prefix_error_le_endpoint {N m t : ℕ} (hm : 0 < m)
    (hcop : m.Coprime N) (ht : t ≤ N) :
    |primePrefixError N m t| ≤ (endpointError t m : ℝ) + (Chebyshev.psi N-Chebyshev.theta N) := by
  have hmod : (N % m).Coprime m := by
    have hc : N.Coprime m := hcop.symm
    unfold Nat.Coprime at hc ⊢
    rwa [← Nat.gcd_rec, Nat.gcd_comm]
  have hEndpoint := endpointClassError_le t (Nat.mod_lt N hm) hmod
  change |bvAPMass ArithmeticFunction.vonMangoldt 0 t m N - (t : ℝ)/(m.totient : ℝ)| ≤
    (endpointError t m : ℝ) at hEndpoint
  have hPrime : primePrefixError N m t =
      bvAPMass bvPrimeWeight 0 t m N - (t : ℝ)/(m.totient : ℝ) := rfl
  obtain ⟨hNonneg, hGap⟩ := bvAPMass_primePower_gap (x := 0) ht m N
  rw [hPrime, show
    bvAPMass bvPrimeWeight 0 t m N - (t : ℝ)/(m.totient : ℝ) =
      (bvAPMass ArithmeticFunction.vonMangoldt 0 t m N - (t : ℝ)/(m.totient : ℝ)) -
      (bvAPMass ArithmeticFunction.vonMangoldt 0 t m N - bvAPMass bvPrimeWeight 0 t m N) by ring]
  exact (abs_sub _ _).trans (add_le_add hEndpoint ((abs_of_nonneg hNonneg).trans_le hGap))

private theorem cutoff_compare_eventually {θ η : ℝ} (hθ : 0 ≤ θ) (hgap : θ < η) :
    ∀ᶠ t : ℕ in atTop, ∀ N : ℕ, N ≤ 4*t → (N : ℝ)^θ ≤ (t : ℝ)^η := by
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hgap)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((4 : ℝ)^θ)
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with t ht ht1
  intro N hN
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  calc
    _ ≤ (4*(t : ℝ))^θ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) hθ
    _ = (4 : ℝ)^θ*(t : ℝ)^θ := Real.mul_rpow (by norm_num) ht0.le
    _ ≤ (t : ℝ)^(η-θ)*(t : ℝ)^θ := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [← Real.rpow_add ht0,sub_add_cancel]

private theorem prime_power_cost_subHalf {θ : ℝ} (hθ : θ < 1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (N : ℝ)^θ →
      (D : ℝ)*(Chebyshev.psi N-Chebyshev.theta N) ≤ (N : ℝ)/(Real.log (N : ℝ))^2 := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop 3 (sub_pos.mpr hθ)).bound (by norm_num : 0 < (1/2 : ℝ)))
  filter_upwards [h,eventually_ge_atTop (2 : ℕ)] with N h hN
  intro D hD
  let n : ℝ := N
  have hn1 : 1 < n := by dsimp [n]; exact_mod_cast hN
  have hn := zero_lt_one.trans hn1
  have hl := Real.log_pos hn1
  have hlog : (Real.log n)^3 ≤ (1/2 : ℝ)*n^(1/2-θ) := by
    change ‖(Real.log n)^(3 : ℝ)‖ ≤ (1/2 : ℝ)*‖n^(1/2-θ)‖ at h
    simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg hl.le 3),Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)] using h
  apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
  calc
    _ ≤ n^θ*(2*Real.sqrt n*Real.log n)*(Real.log n)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hD (Chebyshev.psi_sub_theta_le hn1.le)
        (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (Real.rpow_nonneg hn.le _)) (sq_nonneg _)
    _ = (2*(n^θ*n^(1/2 : ℝ)))*(Real.log n)^3 := by rw [Real.sqrt_eq_rpow]; ring
    _ ≤ (2*(n^θ*n^(1/2 : ℝ)))*((1/2 : ℝ)*n^(1/2-θ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (n^θ*n^(1/2 : ℝ))*n^(1/2-θ) := by ring
    _ = n := by rw [← Real.rpow_add hn,← Real.rpow_add hn,show θ+1/2+(1/2-θ) = 1 by ring,Real.rpow_one]

/-- Uniform in the common endpoint t. The prime-power correction is
summed only across the square-root sublevel moduli used in the switch. -/
theorem central_primePrefixError_bv_subHalf {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ D t : ℕ,
      (D : ℝ) ≤ (N : ℝ)^θ → t ∈ Icc (centralLeft N) (centralRight N) →
      (∑ m ∈ (Icc 1 D).filter (fun m => m.Coprime N), |primePrefixError N m t|) ≤
        K*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  let η : ℝ := (θ+1/2)/2
  have hgap : θ < η := by dsimp [η]; linarith
  have hη : η < 1/2 := by dsimp [η]; linarith
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf η 2 hη (by norm_num)
  have hBV' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hBV
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hBV'.and (cutoff_compare_eventually hθ.le hgap))
  refine ⟨4*M+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4*T+32), prime_power_cost_subHalf hhalf]
    with N hN hPower
  intro D t hD ht
  obtain ⟨htLo, htHi⟩ := mem_Icc.mp ht
  dsimp [centralLeft] at htLo
  dsimp [centralRight] at htHi
  have htN : t ≤ N := by omega
  have hNt : N ≤ 4*t := by omega
  have htT : T ≤ t := by omega
  have ht4 : 4 ≤ t := by omega
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hlogs : Real.log (N : ℝ)/2 ≤ Real.log (t : ℝ) := by
    have ht4' : (4 : ℝ) ≤ t := by exact_mod_cast ht4
    have hNt' : (N : ℝ) ≤ 4*(t : ℝ) := by exact_mod_cast hNt
    have hsq : (N : ℝ) ≤ (t : ℝ)^2 := hNt'.trans (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht4') (show 0 ≤ (t : ℝ) by positivity)])
    have h := Real.log_le_log hN0 hsq
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h]
  obtain ⟨hBound, hScale⟩ := hT t htT
  have hCut : D ≤ ⌊(t : ℝ)^η⌋₊ :=
    (Nat.le_floor_iff (by positivity)).mpr (hD.trans (hScale N hNt))
  have hBound' :
      (∑ m ∈ Icc 1 ⌊(t : ℝ)^η⌋₊, (endpointError t m : ℝ)) ≤
        M * ((t : ℝ)/(Real.log (t : ℝ))^2) := by
    change _ ≤ M*(t : ℝ)*(Real.log (t : ℝ))^(-(2 : ℝ)) at hBound
    rw [Real.rpow_neg hlogt.le, Real.rpow_two] at hBound
    simpa only [div_eq_mul_inv, mul_assoc] using hBound
  let S := (Icc 1 D).filter (fun m => m.Coprime N)
  have hCard : (S.card : ℝ) ≤ D := by
    have h := card_le_card (filter_subset (fun m => m.Coprime N) (Icc 1 D))
    have hEq : (Icc 1 D).card = D := by simp [Nat.card_Icc]
    rw [hEq] at h
    exact_mod_cast h
  have hErrSum : (∑ m ∈ S, (endpointError t m : ℝ)) ≤
      M*((t : ℝ)/(Real.log (t : ℝ))^2) :=
    (sum_le_sum_of_subset_of_nonneg
      ((filter_subset _ _).trans (Icc_subset_Icc_right hCut))
      (fun m _ _ => (endpointError t m).coe_nonneg)).trans hBound'
  have hEndpoint : M*((t : ℝ)/(Real.log (t : ℝ))^2) ≤ 4*M*((N : ℝ)/(Real.log (N : ℝ))^2) := by
    calc
      _ ≤ M * ((N : ℝ)/(Real.log (N : ℝ)/2)^2) := by gcongr
      _ = _ := by ring
  have hPow : (D : ℝ)*(Chebyshev.psi N-Chebyshev.theta N) ≤
      (N : ℝ)/(Real.log (N : ℝ))^2 := by
    exact hPower D hD
  calc
    _ ≤ ∑ m ∈ S, ((endpointError t m : ℝ) + (Chebyshev.psi N-Chebyshev.theta N)) := by
      apply sum_le_sum
      intro m hm
      exact prefix_error_le_endpoint (mem_Icc.mp (mem_filter.mp hm).1).1 (mem_filter.mp hm).2 htN
    _ = (∑ m ∈ S, (endpointError t m : ℝ)) +
      (S.card : ℝ)*(Chebyshev.psi N-Chebyshev.theta N) := by simp [sum_add_distrib, nsmul_eq_mul]; ring
    _ ≤ 4*M*((N : ℝ)/(Real.log (N : ℝ))^2) + (N : ℝ)/(Real.log (N : ℝ))^2 :=
      add_le_add (hErrSum.trans hEndpoint)
        ((mul_le_mul_of_nonneg_right hCard (sub_nonneg.mpr (Chebyshev.theta_le_psi _))).trans hPow)
    _ = _ := by ring

/-- The short divisor part has the required little-o error relative to
its short progression model, uniformly in the box and short cutoff. -/
theorem shortPrimeActual_model_subHalf {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (D : ℕ) (cut : ℕ → ℕ → Prop),
      (D : ℝ) ≤ (N : ℝ)^θ → (∀ u a, cut u a → N < u^5) →
      |shortPrimeActual N D cut - shortPrimeModel N D cut| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  obtain ⟨K, hK, hBV⟩ := central_primePrefixError_bv_subHalf hθ hhalf
  have hLog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hBV, eventually_ge_atTop (81 : ℕ), hLog.eventually_ge_atTop 1,
    hLog.eventually_ge_atTop (40*K/ε)] with N hBV hN hL1 hLε
  intro D cut hD hrough
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hD' := hD.trans (Real.rpow_le_rpow_of_exponent_le hN1 hhalf.le)
  have hD2r : (D : ℝ)^2 ≤ (N : ℝ) := by
    rw [← Real.sqrt_eq_rpow] at hD'
    exact (pow_le_pow_left₀ (Nat.cast_nonneg D) hD' 2).trans_eq (Real.sq_sqrt (by positivity))
  have hD2 : D^2 ≤ N := by exact_mod_cast hD2r
  have hlog : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hL1
  have hE := shortPrimeActual_error N D cut (K*((N : ℝ)/(Real.log (N : ℝ))^2)) hN hD2
    hrough (by positivity) (fun t ht => hBV D t hD ht)
  have hSmall : (4/Real.log (N : ℝ) + 36/(Real.log (N : ℝ))^2)*K ≤ ε := by
    have hqt : Real.log (N : ℝ) ≤ (Real.log (N : ℝ))^2 := by
      nlinarith only [mul_nonneg hlog.le (sub_nonneg.mpr hL1)]
    calc
      _ ≤ (4/Real.log (N : ℝ) + 36/Real.log (N : ℝ))*K := by
        gcongr
      _ = (40*K)/Real.log (N : ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ hlog).mpr (by
        have h := (div_le_iff₀ hε).mp hLε
        linarith only [h])
  refine hE.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hSmall (by positivity)

theorem central_primePrefixError_bv :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ D t : ℕ,
      (D : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) → t ∈ Icc (centralLeft N) (centralRight N) →
      (∑ m ∈ (Icc 1 D).filter (fun m => m.Coprime N), |primePrefixError N m t|) ≤
        K*((N : ℝ)/(Real.log (N : ℝ))^2) :=
  central_primePrefixError_bv_subHalf (by norm_num) (by norm_num)

theorem shortPrimeActual_model_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (D : ℕ) (cut : ℕ → ℕ → Prop),
      (D : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) → (∀ u a, cut u a → N < u^5) →
      |shortPrimeActual N D cut - shortPrimeModel N D cut| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) :=
  shortPrimeActual_model_subHalf (by norm_num) (by norm_num) ε hε

#print axioms shortPrimeActual_model_subHalf
#print axioms central_primePrefixError_bv
#print axioms shortPrimeActual_model_eventually_le

end RoughFifthSwitch
