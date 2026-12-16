import RoughFifthBlueMertens
import RoughFifthBlueCofactors

open Finset Filter
open GoldbachRoughFifth OAI.LargePrimeGaps

namespace RoughFifthSwitch

/-- A common level for every endpoint of the central prime window. -/
noncomputable def blueLogLevel (N : ℕ) (B : ℝ) : ℝ :=
  Real.sqrt N / (Real.log (N : ℝ))^B

private theorem logLevel_square {N D : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hL : 1 ≤ Real.log (N : ℝ)) (hD : (D : ℝ) ≤ blueLogLevel N B) : D^2 ≤ N := by
  have hpow := Real.one_le_rpow hL hB
  have hd := hD.trans (div_le_self (Real.sqrt_nonneg _) hpow)
  exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg D) hd 2).trans_eq
    (Real.sq_sqrt (Nat.cast_nonneg N))

theorem central_primePrefixError_bv_logLevel :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ D t : ℕ,
      (D : ℝ) ≤ blueLogLevel N B → t ∈ Icc (centralLeft N) (centralRight N) →
      (∑ m ∈ (Icc 1 D).filter (fun m => m.Coprime N), |primePrefixError N m t|) ≤
        K*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  obtain ⟨b,hb,M,hM,t₀,ht₀,hBV⟩ := roughFifthBV 2 (by norm_num)
  refine ⟨b+4,4*M+1,by positivity,by positivity,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually_ge_atTop 2, eventually_ge_atTop (32 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4*t₀)] with N hL h32 hlarge
  intro D t hD ht
  obtain ⟨htLo,htHi⟩ := mem_Icc.mp ht
  dsimp [centralLeft] at htLo
  dsimp [centralRight] at htHi
  have htN : t ≤ N := by omega
  have hNt : (N : ℝ) ≤ 4*(t : ℝ) := by exact_mod_cast (show N ≤ 4*t by omega)
  have ht4 : (4 : ℝ) ≤ t := by exact_mod_cast (show 4 ≤ t by omega)
  have htpos : 0 < (t : ℝ) := by linarith
  let L := Real.log (N : ℝ)
  change 2 ≤ L at hL
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlt := Real.log_pos (show 1 < (t : ℝ) by linarith)
  have hlogt : Real.log (t : ℝ) ≤ L := Real.log_le_log htpos (by exact_mod_cast htN)
  have hsq : (N : ℝ) ≤ (t : ℝ)^2 := hNt.trans (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht4) htpos.le])
  have hhalf : L/2 ≤ Real.log (t : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hsq
    rw [Real.log_pow] at h
    norm_num at h
    dsimp only [L]
    linarith only [h]
  have hsqrt : Real.sqrt N ≤ 2 * Real.sqrt t := by
    have h := Real.sqrt_le_sqrt hNt
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at h
  have hb4 : L^(b+4) = L^b * L^4 := by rw [Real.rpow_add hLp]; norm_num
  have hprod : (D : ℝ)*L^(b+4) ≤ Real.sqrt N := (le_div_iff₀ (Real.rpow_pos_of_pos hLp _)).mp hD
  have hDscale : (D : ℝ)*(Real.log (t : ℝ))^b ≤ Real.sqrt t := by
    have htwo : 2*(Real.log (t : ℝ))^b ≤ L^(b+4) := by
      rw [hb4,mul_comm (L^b)]
      have h4 : 2 ≤ L^4 := hL.trans (le_self_pow₀ hL1 (by decide))
      exact mul_le_mul h4 (Real.rpow_le_rpow hlt.le hlogt hb.le) (by positivity) (by positivity)
    have h := ((mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg D)).trans hprod).trans hsqrt
    linarith only [h]
  let Q := (t : ℝ)^(1/2 : ℝ)*(Real.log (t : ℝ))^(-b)
  have hCut : D ≤ ⌊Q⌋₊ := by
    have heq : Q = Real.sqrt t / (Real.log (t : ℝ))^b := by
      dsimp [Q]; rw [← Real.sqrt_eq_rpow, Real.rpow_neg hlt.le,div_eq_mul_inv]
    rw [heq]
    exact (Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀ (Real.rpow_pos_of_pos hlt b)).mpr hDscale)
  have hEnd := hBV t (by change 4*t₀ ≤ (N : ℝ) at hlarge; linarith)
  change (∑ m ∈ Icc 1 ⌊Q⌋₊, (endpointError t m : ℝ)) ≤
    M*(t : ℝ)*(Real.log (t : ℝ))^(-(2 : ℝ)) at hEnd
  rw [Real.rpow_neg hlt.le (2 : ℝ), Real.rpow_two] at hEnd
  let S := (Icc 1 D).filter (fun m => m.Coprime N)
  have hSum : (∑ m ∈ S, (endpointError t m : ℝ)) ≤ 4*M*((N : ℝ)/L^2) := by
    calc
      _ ≤ ∑ m ∈ Icc 1 ⌊Q⌋₊, (endpointError t m : ℝ) :=
        sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (Icc_subset_Icc_right hCut))
          (fun m _ _ => (endpointError t m).coe_nonneg)
      _ ≤ M*((t : ℝ)/(Real.log (t : ℝ))^2) := by simpa only [div_eq_mul_inv,mul_assoc] using hEnd
      _ ≤ M*((N : ℝ)/(L/2)^2) := by gcongr
      _ = _ := by ring
  have hPower : (D : ℝ)*(Chebyshev.psi N - Chebyshev.theta N) ≤ (N : ℝ)/L^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hLp)).mpr
    have h3 : 2*L^3 ≤ L^(b+4) := by
      rw [hb4]
      have hone := Real.one_le_rpow hL1 hb.le
      calc
        _ ≤ L*L^3 := mul_le_mul_of_nonneg_right hL (by positivity)
        _ = L^4 := by ring
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hone
    calc
      _ ≤ (D : ℝ)*(2*Real.sqrt N*L)*L^2 := by
        gcongr; exact Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ N by omega))
      _ = ((D : ℝ)*(2*L^3))*Real.sqrt N := by ring
      _ ≤ Real.sqrt N * Real.sqrt N :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans hprod)
          (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hCard : (S.card : ℝ) ≤ D := by
    have h := card_le_card (filter_subset (fun m => m.Coprime N) (Icc 1 D))
    simpa [S,Nat.card_Icc] using (show ((S.card : ℕ) : ℝ) ≤ ((Icc 1 D).card : ℝ) by exact_mod_cast h)
  calc
    _ ≤ ∑ m ∈ S, ((endpointError t m : ℝ) + (Chebyshev.psi N-Chebyshev.theta N)) :=
      sum_le_sum (fun m hm => prefix_error_le_endpoint (mem_Icc.mp (mem_filter.mp hm).1).1
        (mem_filter.mp hm).2 htN)
    _ = (∑ m ∈ S, (endpointError t m : ℝ)) +
        (S.card : ℝ)*(Chebyshev.psi N-Chebyshev.theta N) := by
      simp [sum_add_distrib,nsmul_eq_mul,mul_sub]
    _ ≤ 4*M*((N : ℝ)/L^2)+(N : ℝ)/L^2 := add_le_add hSum
      ((mul_le_mul_of_nonneg_right hCard (sub_nonneg.mpr (Chebyshev.theta_le_psi _))).trans hPower)
    _ = _ := by dsimp [L]; ring

#print axioms central_primePrefixError_bv_logLevel


/-- Every fixed power strictly below the square root eventually fits inside this cutoff. -/
theorem rpow_eventually_le_blueLogLevel (B θ : ℝ) (hθ : θ < 1/2) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)^θ ≤ blueLogLevel N B := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_log_rpow_le_rpow B (sub_pos.mpr hθ))
  filter_upwards [h,eventually_ge_atTop (2 : ℕ)] with N h hN
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hl := Real.log_pos hn
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hl B)).mpr
  calc
    _ ≤ (N : ℝ)^θ * (N : ℝ)^(1/2-θ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = Real.sqrt N := by rw [← Real.rpow_add (zero_lt_one.trans hn),Real.sqrt_eq_rpow]; ring_nf

/-- Uniform cutoff for the actual Blue count and the complete singular main term. -/
theorem blue_count_main_logLevel_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, Even N → ∀ D : ℕ, shortSwitchLevel N ≤ D →
        (D : ℝ) ≤ blueLogLevel N B →
        let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
        |(∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
          switchSingularMain N (blueCut N) C₂ -
          ∑ m ∈ (Ioc D N).filter (fun m => 3*m < N ∧ m.Coprime N ∧ Squarefree m),
            (ArithmeticFunction.moebius m : ℝ)*longModulusMass N (blueCut N) m| ≤
          ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  obtain ⟨B,K,hB,hK,hBV⟩ := central_primePrefixError_bv_logLevel
  refine ⟨B,hB,fun ε hε => ?_⟩
  let e := ε/5
  have he : 0 < e := by dsimp [e]; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hBV, weightedBox_budget_eventually_le e he,
    blue_model_density_above_short_level e he moebiusPrefix_log_saving,
    switchSingularMain_density_eventually_le e he, long_block_modulus_error_eventually_le e he,
    eventually_ge_atTop (81 : ℕ),hLog.eventually_ge_atTop 1,hLog.eventually_ge_atTop (40*K/e)]
    with N hBV hBudget hModel hMain hMod hN hL1 hLbig
  intro hEven D hLo hD
  let L := Real.log (N : ℝ)
  let x := (N : ℝ)/L^2
  let cut := blueCut N
  let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
  let F := ∑ t ∈ switchBox N cut, primeIndicator (reflected N t)
  let R := reflectedPrimeWeightedBox N cut
  let S := shortPrimeActual N D cut
  let M := shortPrimeModel N D cut
  let H := (2*C₂*singularFactor N)*shortCentralDensity N cut
  let T := switchSingularMain N cut C₂
  let G := divisorPrimeBlock N cut (fun a d => D < a*d)
  let U := ∑ m ∈ Ioc D N, (ArithmeticFunction.moebius m : ℝ)*longModulusMass N cut m
  have hc (u a : ℕ) (h : cut u a) : N < u^5 ∧ a^2 ≤ N := ⟨h.1,blueCut_square (by omega) h⟩
  have hSq := logLevel_square hB.le hL1 hD
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  change 40*K/e ≤ L at hLbig
  have hd : (4/L+36/L^2)*K ≤ e := by
    have hLsq : L ≤ L^2 := le_self_pow₀ hL1 (by decide)
    calc
      _ ≤ (4/L+36/L)*K := by gcongr
      _ = (40*K)/L := by ring
      _ ≤ _ := (div_le_iff₀ hLp).mpr (by
        have h := (div_le_iff₀ he).mp hLbig
        linarith only [h])
  obtain ⟨hF,hR⟩ := reflectedPrimeWeightedBox_sandwich N cut (by omega) hc
  have hA : |F-R| ≤ e*x := by
    rw [abs_of_nonpos (sub_nonpos.mpr hF),neg_sub]
    exact (sub_le_sub_right hR _).trans (by
      simpa only [x,L,mul_div_assoc] using (weightedBox_error N cut (by omega) hc).2.trans hBudget)
  have hS : |S-M| ≤ e*x := by
    have h := shortPrimeActual_error N D cut (K*x) hN hSq (fun u a ha => (hc u a ha).1)
      (by dsimp [x]; positivity) (fun t ht => hBV D t hD ht)
    exact h.trans ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hd (by dsimp [x]; positivity)))
  have hEq : R = S+G := by
    have h := reflectedPrimeWeightedBox_eq_divisor_blocks N D cut
    rwa [divisorPrimeBlock_short_eq N D cut (by omega) hSq] at h
  have hM : |M-H| ≤ e*x := hModel hEven D hLo hSq
  have hT : |T-H| ≤ e*x := hMain hEven cut hc
  have hG : |G-U| ≤ e*x := hMod D cut (fun u a ha =>
    ⟨ha.1,(Nat.le_self_pow (by decide : 2 ≠ 0) a).trans (hc u a ha).2⟩)
  dsimp only
  rw [← long_modulus_sum_eq_reduced]
  change |F-T-U| ≤ ε*x
  rw [abs_le] at hA hS hM hT hG ⊢
  dsimp only [e] at hA hS hM hT hG
  constructor <;> linarith only [hA.1,hA.2,hS.1,hS.2,hM.1,hM.2,hT.1,hT.2,hG.1,hG.2,hEq]

#print axioms rpow_eventually_le_blueLogLevel
#print axioms blue_count_main_logLevel_tail


/-- The signed correlation on the reduced interval at the common logarithmic cutoff. -/
noncomputable def blueMiddleTail (N : ℕ) (B : ℝ) : ℝ :=
  ∑ m ∈ (Ioc ⌊blueLogLevel N B⌋₊ N).filter
    (fun m => 9*m < 2*N ∧ m.Coprime N ∧ Squarefree m),
    (ArithmeticFunction.moebius m : ℝ)*longModulusMass N (blueCut N) m

/-- In the official upper-error question the only unresolved term is the
one-sided middle sum, measured against the same rough-window cardinality. -/
theorem blue_official_upper_iff_middle_tail :
    ∃ B : ℝ, 0 < B ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N)
          (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1) ≤
          ε*((roughWindow N).card : ℝ)) ↔
     (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
        blueMiddleTail N B ≤ ε*((roughWindow N).card : ℝ))) := by
  obtain ⟨B,hB,hClose⟩ := blue_count_main_logLevel_tail
  refine ⟨B,hB,?_⟩
  let F := fun N => (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
    switchSingularMain N (blueCut N) (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1)
  let W := fun N => ((roughWindow N).card : ℝ)
  obtain ⟨c,hc,hMass⟩ := roughWindow_mass_eventually
  have hApprox (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ N : ℕ in atTop, Even N → |F N-blueMiddleTail N B| ≤ δ*W N := by
    filter_upwards [hClose (δ*c) (mul_pos hδ hc),hMass,eventually_ge_atTop (32 : ℕ),
      rpow_eventually_le_blueLogLevel B (9/20) (by norm_num)] with N hE hM h32 hLevel
    intro hEven
    let D := ⌊blueLogLevel N B⌋₊
    have hD : (D : ℝ) ≤ blueLogLevel N B :=
      Nat.floor_le ((Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hLevel)
    have h := hE hEven D (Nat.floor_mono hLevel) hD
    dsimp only at h
    have htrim :
        (∑ m ∈ (Ioc D N).filter (fun m => 3*m < N ∧ m.Coprime N ∧ Squarefree m),
          (ArithmeticFunction.moebius m : ℝ)*longModulusMass N (blueCut N) m) = blueMiddleTail N B := by
      unfold blueMiddleTail
      rw [sum_filter,sum_filter]
      apply sum_congr rfl
      intro m _
      by_cases htop : 9*m < 2*N
      · have h3 : 3*m < N := by omega
        simp [htop,h3]
      · have hz := longModulusMass_even_upper_zero (m := m) (by omega) hEven (by omega) (blueCut N)
        simp [htop,hz]
    rw [htrim] at h
    refine h.trans ?_
    have hLog := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1 : ℝ) < N)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hLog)).mpr
    have hScale := mul_le_mul_of_nonneg_left (hM hEven) hδ.le
    dsimp only [W]
    linarith only [hScale]
  change (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → F N ≤ ε*W N) ↔ _
  constructor <;> intro h ε hε
  · filter_upwards [h (ε/2) (half_pos hε), hApprox (ε/2) (half_pos hε)] with N hF hA hEven
    change blueMiddleTail N B ≤ ε*W N
    linarith only [hF hEven,(abs_le.mp (hA hEven)).1]
  · filter_upwards [h (ε/2) (half_pos hε), hApprox (ε/2) (half_pos hε)] with N hG hA hEven
    have hGN : blueMiddleTail N B ≤ (ε/2)*W N := hG hEven
    linarith only [hGN,(abs_le.mp (hA hEven)).2]

#print axioms blue_official_upper_iff_middle_tail

end RoughFifthSwitch
