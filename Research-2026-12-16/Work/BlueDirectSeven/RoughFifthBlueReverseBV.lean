import RoughFifthBlueLogLevel

open Finset Filter GoldbachRoughFifth OAI.LargePrimeGaps

namespace RoughFifthSwitch

/-- Keep w prime and expand the reflected integer instead. -/
noncomputable def reverseDivisorBlock (N : ℕ) (keep : ℕ → Prop) : ℝ := by
  classical
  exact ∑ uv ∈ switchPairs N (blueCut N), ∑ w ∈ rowPrimes N (uv.1*uv.2),
    let n := N-uv.1*uv.2*w
    ∑ d ∈ n.divisors.filter keep, mangoldtDivisorWeight n d

theorem blue_count_reverse_blocks (N D : ℕ) (hN : 32 ≤ N) :
    let F := ∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)
    let S := reverseDivisorBlock N (· ≤ D) + reverseDivisorBlock N (fun d => D < d)
    0 ≤ S-F ∧ S-F ≤ (N.sqrt*Nat.log 2 N : ℕ) := by
  classical
  have hS : (∑ t ∈ switchBox N (blueCut N), normalizedMangoldt (reflected N t)) =
      reverseDivisorBlock N (· ≤ D) + reverseDivisorBlock N (fun d => D < d) := by
    rw [blue_sum_eq_rows N hN]
    unfold reverseDivisorBlock
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro uv _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    let n := N-uv.1*uv.2*w
    change normalizedMangoldt n = _ + _
    rw [normalizedMangoldt_eq_divisor_sum]
    have he := (sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ D) (mangoldtDivisorWeight n)).symm
    rw [he]
    dsimp only [n]
    congr 1 <;> apply sum_congr
    all_goals try exact fun _ _ => rfl
    all_goals ext d; simp
  have h := reflected_mangoldt_error N (blueCut N)
  simpa only [sum_sub_distrib,hS] using h

/-- The residue of w when the reflected number N-aw has divisor d. -/
noncomputable def reverseResidue (N a d : ℕ) : ℕ := (((a : ZMod d)⁻¹)*(N : ZMod d)).val

private theorem reverseResidue_data {N a d : ℕ} (hd : 0 < d) (ha : a.Coprime d) (hn : N.Coprime d) :
    (reverseResidue N a d).Coprime d ∧ ∀ w : ℕ, a*w ≤ N →
      (d ∣ N-a*w ↔ w % d = reverseResidue N a d % d) := by
  let : NeZero d := ⟨hd.ne'⟩
  let A := ZMod.unitOfCoprime a ha
  let V := ZMod.unitOfCoprime N hn
  have hclass : ((reverseResidue N a d : ℕ) : ZMod d) = (a : ZMod d)⁻¹*(N : ZMod d) :=
    ZMod.natCast_zmod_val _
  constructor
  · have h := ZMod.val_coe_unit_coprime (A⁻¹*V)
    rw [Units.val_mul,← ZMod.inv_coe_unit] at h
    simpa [A,V,reverseResidue] using h
  intro w haw
  rw [← Nat.modEq_iff_dvd' haw, ← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff',hclass,Nat.cast_mul]
  have hi := ZMod.coe_mul_inv_eq_one a ha
  constructor
  · intro h
    calc
      _ = (1 : ZMod d)*(w : ZMod d) := (one_mul _).symm
      _ = (a : ZMod d)⁻¹*((a : ZMod d)*w) := by rw [← mul_assoc,mul_comm (a : ZMod d)⁻¹,hi]
      _ = _ := by rw [h]
  · intro h
    rw [h,← mul_assoc,hi,one_mul]

noncomputable def reversePrefixError (N a d t : ℕ) : ℝ :=
  (∑ w ∈ (Ioc 0 t).filter (fun w => d ∣ N-a*w), primeLogWeight w) - (t : ℝ)/d.totient

private theorem reverse_prefix_endpoint {N a d t : ℕ} (hd : 0 < d) (ha : a.Coprime d)
    (hn : N.Coprime d) (ht : a*t ≤ N) :
    |reversePrefixError N a d t| ≤ (endpointError t d : ℝ)+(Chebyshev.psi t-Chebyshev.theta t) := by
  obtain ⟨hcop,hiff⟩ := reverseResidue_data hd ha hn
  let r := reverseResidue N a d
  have hmod : (r % d).Coprime d := by
    unfold Nat.Coprime at hcop ⊢
    rwa [← Nat.gcd_rec,Nat.gcd_comm]
  have hE := endpointClassError_le t (Nat.mod_lt r hd) hmod
  change |bvAPMass ArithmeticFunction.vonMangoldt 0 t d r - (t : ℝ)/d.totient| ≤
    (endpointError t d : ℝ) at hE
  have hSet : (Ioc 0 t).filter (fun w => d ∣ N-a*w) = (Ioc 0 t).filter (fun w => w%d = r%d) :=
    filter_congr (fun w hw => hiff w ((Nat.mul_le_mul_left a (mem_Ioc.mp hw).2).trans ht))
  obtain ⟨hz,hG⟩ := bvAPMass_primePower_gap (x := 0) (le_refl t) d r
  have hP : reversePrefixError N a d t = bvAPMass bvPrimeWeight 0 t d r - (t : ℝ)/d.totient := by
    unfold reversePrefixError bvAPMass
    rw [hSet]
    rfl
  rw [hP,show bvAPMass bvPrimeWeight 0 t d r - (t : ℝ)/d.totient =
      (bvAPMass ArithmeticFunction.vonMangoldt 0 t d r - (t : ℝ)/d.totient) -
      (bvAPMass ArithmeticFunction.vonMangoldt 0 t d r - bvAPMass bvPrimeWeight 0 t d r) by ring]
  exact (abs_sub _ _).trans (add_le_add hE ((abs_of_nonneg hz).trans_le hG))

/-- Uniform in the coefficient and residue, for the divisibility test on N-aw. -/
private theorem reverse_prefix_bv_fifth :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℕ in atTop, ∀ N a D : ℕ, a*t ≤ N →
      (D : ℝ) ≤ (t : ℝ)^(9/20 : ℝ) →
      (∑ d ∈ (Icc 1 D).filter (fun d => (a*N).Coprime d), |reversePrefixError N a d t|) ≤
        K*((t : ℝ)/(Real.log (t : ℝ))^5) := by
  obtain ⟨K,hK,hBV⟩ := roughFifthBVSubHalf (9/20) 5 (by norm_num) (by norm_num)
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hBV,
    eventually_bvPrimePower_cost 5 1 (by norm_num),eventually_ge_atTop (2 : ℕ)]
    with t hBV hpow ht N a D hat hD
  let S := (Icc 1 D).filter (fun d => (a*N).Coprime d)
  have hlog := Real.log_pos (by exact_mod_cast ht : (1:ℝ) < t)
  have hcut := (Nat.le_floor_iff (by positivity : 0 ≤ (t : ℝ)^(9/20 : ℝ))).mpr hD
  have hEnd : (∑ d ∈ S, (endpointError t d : ℝ)) ≤ K*((t : ℝ)/(Real.log (t : ℝ))^5) := by
    refine (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (Icc_subset_Icc_right hcut))
      (fun d _ _ => (endpointError t d).coe_nonneg)).trans ?_
    change _ ≤ K*(t : ℝ)*(Real.log (t : ℝ))^(-(5:ℝ)) at hBV
    rw [Real.rpow_neg hlog.le,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hBV
    simpa only [div_eq_mul_inv,mul_assoc] using hBV
  have hc : (S.card : ℝ) ≤ D := by
    have h := card_le_card (filter_subset (fun d => (a*N).Coprime d) (Icc 1 D))
    simpa [S,Nat.card_Icc] using (show ((S.card : ℕ) : ℝ) ≤ ((Icc 1 D).card : ℝ) by exact_mod_cast h)
  calc
    _ ≤ ∑ d ∈ S, ((endpointError t d : ℝ)+(Chebyshev.psi t-Chebyshev.theta t)) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hm,hcop⟩ := mem_filter.mp hd
      obtain ⟨ha,hn⟩ := Nat.coprime_mul_iff_left.mp hcop
      exact reverse_prefix_endpoint (mem_Icc.mp hm).1 ha hn hat
    _ = (∑ d ∈ S, (endpointError t d : ℝ)) + (S.card:ℝ)*(Chebyshev.psi t-Chebyshev.theta t) := by
      simp [sum_add_distrib,nsmul_eq_mul,mul_sub]
    _ ≤ K*((t:ℝ)/(Real.log (t:ℝ))^5)+(t:ℝ)/(Real.log (t:ℝ))^5 := by
      apply add_le_add hEnd
      refine (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (Chebyshev.theta_le_psi _))).trans ?_
      simpa only [one_mul,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hpow D hD
    _ = _ := by ring

#print axioms blue_count_reverse_blocks
/-- Uniform in the coefficient and residue, for the divisibility test on N-aw. -/
theorem reverse_prefix_bv :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℕ in atTop, ∀ N a D : ℕ, a*t ≤ N →
      (D : ℝ) ≤ (t : ℝ)^(9/20 : ℝ) →
      (∑ d ∈ (Icc 1 D).filter (fun d => (a*N).Coprime d), |reversePrefixError N a d t|) ≤
        K*((t : ℝ)/(Real.log (t : ℝ))^4) := by
  obtain ⟨K,hK,hBV⟩ := reverse_prefix_bv_fifth
  refine ⟨K,hK,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hBV,ht.eventually_ge_atTop 1] with t h hlog N a D hN hD
  apply (h N a D hN hD).trans
  apply mul_le_mul_of_nonneg_left _ hK.le
  change 1 ≤ Real.log (t:ℝ) at hlog
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (zero_lt_one.trans_le hlog) 4)
  exact pow_le_pow_right₀ hlog (by decide : 4 ≤ 5)

#print axioms reverse_prefix_bv


private theorem reverse_row_scale :
    ∀ᶠ N : ℕ in atTop, ∀ u v t : ℕ, (u,v) ∈ switchPairs N (blueCut N) →
      N/(3*(u*v)) ≤ t →
      (N : ℝ)^(26/45 : ℝ) ≤ t ∧ (N : ℝ)^(13/50 : ℝ) ≤ (t : ℝ)^(9/20 : ℝ) ∧
      Real.log (N : ℝ)/2 ≤ Real.log (t : ℝ) := by
  classical
  have hgrow := (tendsto_rpow_atTop (by norm_num : 0 < (1/180 : ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hgrow.eventually_ge_atTop 6,eventually_ge_atTop (2 : ℕ)] with N h6 hN
  intro u v t huv ht
  have hc := (mem_filter.mp huv).2.2.1
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
  let a := u*v
  have ha : 0 < a := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans hn
  have haR : (a : ℝ) ≤ (N : ℝ)^(5/12 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg a) (by positivity) (by decide : 12 ≠ 0)).mp
    rw [← Real.rpow_natCast ((N : ℝ)^(5/12 : ℝ)) 12,← Real.rpow_mul hn0.le]
    norm_num
    exact_mod_cast hc.2.2
  let X := (N : ℝ)^(26/45 : ℝ)
  have hX1 : 1 ≤ X := Real.one_le_rpow hn.le (by norm_num)
  change 6 ≤ (N : ℝ)^(1/180 : ℝ) at h6
  have hcost : (6:ℝ)*(a : ℝ)*X ≤ N := by
    calc
      _ ≤ ((N : ℝ)^(1/180 : ℝ)*(N : ℝ)^(5/12 : ℝ))*X :=
        mul_le_mul_of_nonneg_right (mul_le_mul h6 haR (by positivity) (by positivity)) (by dsimp [X]; positivity)
      _ = _ := by dsimp only [X]; rw [← Real.rpow_add hn0,← Real.rpow_add hn0]; norm_num
  have hfloor : N < (t+1)*(3*a) := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3*a)).mp
    (Nat.lt_succ_of_le ht)
  have hfloorR : (N : ℝ) < ((t : ℝ)+1)*(3*(a : ℝ)) := by exact_mod_cast hfloor
  have hX : X ≤ t := by
    have h : (2*X)*(3*(a : ℝ)) < ((t : ℝ)+1)*(3*(a : ℝ)) := by
      linarith only [hcost,hfloorR]
    have h' := (mul_lt_mul_iff_left₀ (by positivity : 0 < 3*(a : ℝ))).mp h
    linarith only [h',hX1]
  refine ⟨hX,?_,?_⟩
  · have h := Real.rpow_le_rpow (show 0 ≤ X by dsimp [X]; positivity) hX (show 0 ≤ (9/20:ℝ) by norm_num)
    dsimp only [X] at h
    rw [← Real.rpow_mul hn0.le] at h
    norm_num at h ⊢
    exact h
  · have h := Real.log_le_log (show 0 < X by dsimp [X]; positivity) hX
    dsimp only [X] at h
    rw [Real.log_rpow hn0] at h
    linarith only [h,Real.log_pos hn]

/-- Summed across every Blue row, the actual log-prime prefix errors for reflected
divisors through N^(13/50) are o(N/log²N). Each row can choose its own endpoint. -/
theorem blue_reverse_bv_log_weighted (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (D : ℕ) (T : ℕ × ℕ → ℕ), (D : ℝ) ≤ (N : ℝ)^(13/50 : ℝ) →
      (∀ uv ∈ switchPairs N (blueCut N), N/(3*(uv.1*uv.2)) ≤ T uv ∧ uv.1*uv.2*T uv ≤ N) →
      (∑ uv ∈ switchPairs N (blueCut N), ∑ d ∈ (Icc 1 D).filter
        (fun d => (uv.1*uv.2*N).Coprime d), |reversePrefixError N (uv.1*uv.2) d (T uv)|) * Real.log (N:ℝ) ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  classical
  obtain ⟨K,hK,hBV⟩ := reverse_prefix_bv_fifth
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.mp hBV
  have hX := (tendsto_rpow_atTop (by norm_num : 0 < (26/45 : ℝ))).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [reverse_row_scale,hX.eventually_ge_atTop (t₀ : ℝ),hLog.eventually_ge_atTop 1,
    hLog.eventually_ge_atTop (256*K/ε),eventually_ge_atTop (2 : ℕ)]
    with N hScale hX0 hL1 hLBig hN D T hD hT
  let L := Real.log (N : ℝ)
  let S := switchPairs N (blueCut N)
  change 1 ≤ L at hL1
  change 256*K/ε ≤ L at hLBig
  change (t₀ : ℝ) ≤ (N : ℝ)^(26/45 : ℝ) at hX0
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  have hRow (uv : ℕ × ℕ) (huv : uv ∈ S) :
      (∑ d ∈ (Icc 1 D).filter (fun d => (uv.1*uv.2*N).Coprime d),
        |reversePrefixError N (uv.1*uv.2) d (T uv)|) ≤
      (32*K*((N : ℝ)/L^5))*(1/((uv.1*uv.2).totient : ℝ)) := by
    let a := uv.1*uv.2
    let t := T uv
    obtain ⟨hlo,hhi⟩ := hT uv huv
    obtain ⟨hx,hq,hlt⟩ := hScale uv.1 uv.2 t huv hlo
    have ht₀' : t₀ ≤ t := by exact_mod_cast hX0.trans hx
    have ht := ht₀ t ht₀' N a D hhi (hD.trans hq)
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
    have ha : 0 < a := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
    have hat : 0 < (a.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
    have htR : (t : ℝ) ≤ (N : ℝ)/(a.totient : ℝ) := by
      apply (le_div_iff₀ hat).mpr
      have h := (Nat.mul_le_mul_right t (Nat.totient_le a)).trans hhi
      exact_mod_cast (show t*a.totient ≤ N by simpa only [Nat.mul_comm t] using h)
    calc
      _ ≤ K*((t : ℝ)/(Real.log (t : ℝ))^5) := ht
      _ ≤ K*(((N : ℝ)/(a.totient : ℝ))/(L/2)^5) := by gcongr
      _ = _ := by dsimp only [a]; ring
  have hTot := switchPairs_totient_reciprocal_le N (blueCut N) (fun u a h =>
    (Nat.le_self_pow (by decide : 2 ≠ 0) a).trans (blueCut_square (by omega) h))
  have hraw : (∑ uv ∈ S, ∑ d ∈ (Icc 1 D).filter (fun d => (uv.1*uv.2*N).Coprime d),
    |reversePrefixError N (uv.1*uv.2) d (T uv)|) ≤ (32*K*((N:ℝ)/L^5))*(8*L) := calc
    _ ≤ ∑ uv ∈ S, (32*K*((N : ℝ)/L^5))*(1/((uv.1*uv.2).totient : ℝ)) := sum_le_sum hRow
    _ = (32*K*((N : ℝ)/L^5))*(∑ uv ∈ S, 1/((uv.1*uv.2).totient : ℝ)) := (mul_sum ..).symm
    _ ≤ (32*K*((N : ℝ)/L^5))*(4*(1+L)) := mul_le_mul_of_nonneg_left hTot (by positivity)
    _ ≤ (32*K*((N : ℝ)/L^5))*(8*L) := mul_le_mul_of_nonneg_left (by linarith only [hL1]) (by positivity)
  calc
    _ ≤ ((32*K*((N:ℝ)/L^5))*(8*L))*L := mul_le_mul_of_nonneg_right hraw hLp.le
    _ = (256*K/L)*((N : ℝ)/L^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hLp).mpr (by
      have h := (div_le_iff₀ hε).mp hLBig
      linarith only [h])) (by positivity)

#print axioms blue_reverse_bv_log_weighted

/-- Summed across every Blue row, the actual log-prime prefix errors for reflected
divisors through N^(13/50) are o(N/log²N). Each row can choose its own endpoint. -/
theorem blue_reverse_bv_thirteen_fiftieths (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (D : ℕ) (T : ℕ × ℕ → ℕ), (D : ℝ) ≤ (N : ℝ)^(13/50 : ℝ) →
      (∀ uv ∈ switchPairs N (blueCut N), N/(3*(uv.1*uv.2)) ≤ T uv ∧ uv.1*uv.2*T uv ≤ N) →
      (∑ uv ∈ switchPairs N (blueCut N), ∑ d ∈ (Icc 1 D).filter
        (fun d => (uv.1*uv.2*N).Coprime d), |reversePrefixError N (uv.1*uv.2) d (T uv)|) ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [blue_reverse_bv_log_weighted ε hε,ht.eventually_ge_atTop 1] with N h hlog D T hD hT
  exact (le_mul_of_one_le_right (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))) hlog).trans
    (h D T hD hT)

#print axioms blue_reverse_bv_thirteen_fiftieths

/-- Summed across every Blue row, the actual log-prime prefix errors for reflected
divisors through N^(1/4) are o(N/log²N). Each row can choose its own endpoint. -/
theorem blue_reverse_bv_quarter (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (D : ℕ) (T : ℕ × ℕ → ℕ), (D : ℝ) ≤ (N : ℝ)^(1/4 : ℝ) →
      (∀ uv ∈ switchPairs N (blueCut N), N/(3*(uv.1*uv.2)) ≤ T uv ∧ uv.1*uv.2*T uv ≤ N) →
      (∑ uv ∈ switchPairs N (blueCut N), ∑ d ∈ (Icc 1 D).filter
        (fun d => (uv.1*uv.2*N).Coprime d), |reversePrefixError N (uv.1*uv.2) d (T uv)|) ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  filter_upwards [blue_reverse_bv_thirteen_fiftieths ε hε,eventually_ge_atTop (1:ℕ)] with N h hN D T hD hT
  exact h D T (hD.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    (by norm_num : (1/4:ℝ) ≤ 13/50))) hT

#print axioms blue_reverse_bv_quarter


/-- The two endpoints give the log-prime mass of the actual reflected divisibility class
on the prime row of the frozen problem. -/
private theorem reverse_row_error_eq (N a d : ℕ) (hN : 1 ≤ N) :
    (∑ w ∈ (rowPrimes N a).filter (fun w => d ∣ N-a*w), Real.log (w : ℝ)) -
      ((((2*N-1)/(3*a) : ℕ) : ℝ)-((N/(3*a) : ℕ) : ℝ))/(d.totient : ℝ) =
      reversePrefixError N a d ((2*N-1)/(3*a)) - reversePrefixError N a d (N/(3*a)) := by
  let lo := N/(3*a)
  let hi := (2*N-1)/(3*a)
  have hLH : lo ≤ hi := Nat.div_le_div_right (by omega)
  let f := fun w : ℕ => if d ∣ N-a*w then primeLogWeight w else 0
  have hcut := Finset.sum_Ioc_consecutive f (Nat.zero_le lo) hLH
  have hset : Icc (lo+1) hi = Ioc lo hi := by ext w; simp
  have hRow : (∑ w ∈ (rowPrimes N a).filter (fun w => d ∣ N-a*w), Real.log (w : ℝ)) =
      ∑ w ∈ Ioc lo hi, f w := by
    unfold rowPrimes
    change (∑ w ∈ ((Icc (lo+1) hi).filter Nat.Prime).filter (fun w => d ∣ N-a*w), _) = _
    rw [hset,sum_filter,sum_filter]
    apply sum_congr rfl
    intro w _
    by_cases hp : w.Prime <;> by_cases hd : d ∣ N-a*w <;> simp [hp,hd,f,primeLogWeight]
  rw [hRow]
  unfold reversePrefixError
  simp only [sum_filter]
  change (∑ w ∈ Ioc lo hi, f w) - ((hi:ℝ)-lo)/d.totient =
      ((∑ w ∈ Ioc 0 hi, f w)-(hi:ℝ)/d.totient) -
      ((∑ w ∈ Ioc 0 lo, f w)-(lo:ℝ)/d.totient)
  rw [← hcut,sub_div]
  ring

/-- All genuine prime rows together, for coprime reflected divisors up to N^(13/50).
The model uses the exact integer interval length and Euler's totient. -/
theorem blue_reverse_prime_rows_thirteen_fiftieths (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (N : ℝ)^(13/50 : ℝ) →
      (∑ uv ∈ switchPairs N (blueCut N),
        let a := uv.1*uv.2
        ∑ d ∈ (Icc 1 D).filter (fun d => (a*N).Coprime d),
          |(∑ w ∈ (rowPrimes N a).filter (fun w => d ∣ N-a*w), Real.log (w : ℝ)) -
            ((((2*N-1)/(3*a) : ℕ) : ℝ)-((N/(3*a) : ℕ) : ℝ))/(d.totient : ℝ)|) ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  classical
  filter_upwards [blue_reverse_bv_thirteen_fiftieths (ε/2) (half_pos hε),eventually_ge_atTop (2 : ℕ)]
    with N hBV hN D hD
  let S := switchPairs N (blueCut N)
  let lo := fun uv : ℕ × ℕ => N/(3*(uv.1*uv.2))
  let hi := fun uv : ℕ × ℕ => (2*N-1)/(3*(uv.1*uv.2))
  let E := fun (T : ℕ × ℕ → ℕ) (uv : ℕ × ℕ) =>
    ∑ d ∈ (Icc 1 D).filter (fun d => (uv.1*uv.2*N).Coprime d), |reversePrefixError N (uv.1*uv.2) d (T uv)|
  have hRange (uv : ℕ × ℕ) : lo uv ≤ hi uv ∧ uv.1*uv.2*hi uv ≤ N := by
    constructor
    · exact Nat.div_le_div_right (by omega)
    · have h := Nat.div_mul_le_self (2*N-1) (3*(uv.1*uv.2))
      change uv.1*uv.2*((2*N-1)/(3*(uv.1*uv.2))) ≤ N
      rw [show (2*N-1)/(3*(uv.1*uv.2))*(3*(uv.1*uv.2)) =
        3*(uv.1*uv.2*((2*N-1)/(3*(uv.1*uv.2)))) by ring] at h
      omega
  have h₁ := hBV D lo hD (fun uv _ => ⟨le_rfl,(Nat.mul_le_mul_left _ (hRange uv).1).trans (hRange uv).2⟩)
  have h₂ := hBV D hi hD (fun uv _ => hRange uv)
  calc
    _ ≤ ∑ uv ∈ S, (E hi uv+E lo uv) := by
      apply sum_le_sum
      intro uv _
      dsimp only [E]
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro d _
      rw [reverse_row_error_eq N (uv.1*uv.2) d (by omega)]
      exact abs_sub _ _
    _ = (∑ uv ∈ S, E hi uv)+(∑ uv ∈ S, E lo uv) := sum_add_distrib
    _ ≤ _ := (add_le_add h₂ h₁).trans_eq (by ring)

#print axioms blue_reverse_prime_rows_thirteen_fiftieths

/-- All genuine prime rows together, for coprime reflected divisors up to N^(1/4).
The model uses the exact integer interval length and Euler's totient. -/
theorem blue_reverse_prime_rows_quarter (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (N : ℝ)^(1/4 : ℝ) →
      (∑ uv ∈ switchPairs N (blueCut N),
        let a := uv.1*uv.2
        ∑ d ∈ (Icc 1 D).filter (fun d => (a*N).Coprime d),
          |(∑ w ∈ (rowPrimes N a).filter (fun w => d ∣ N-a*w), Real.log (w : ℝ)) -
            ((((2*N-1)/(3*a) : ℕ) : ℝ)-((N/(3*a) : ℕ) : ℝ))/(d.totient : ℝ)|) ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  filter_upwards [blue_reverse_prime_rows_thirteen_fiftieths ε hε,eventually_ge_atTop (1:ℕ)] with N h hN D hD
  exact h D (hD.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    (by norm_num : (1/4:ℝ) ≤ 13/50)))

#print axioms blue_reverse_prime_rows_quarter

/-- In a prime row every reflected divisor smaller than w is automatically
in a reduced residue class, including at primes dividing N. -/
theorem reverse_short_divisor_coprime {N a w d : ℕ} (ha : a.Coprime N) (hw : w.Prime)
    (haw : a*w ≤ N) (hd : 0 < d) (hsmall : d < w) (hdiv : d ∣ N-a*w) : (a*N).Coprime d := by
  by_contra h
  obtain ⟨p,hp,hpAN,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hdiff := hpd.trans hdiv
  have haN (hpa : p ∣ a) (hpn : p ∣ N) : False :=
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpa hpn ha
  rcases hp.dvd_mul.mp hpAN with hpa | hpn
  · apply haN hpa
    have h := dvd_add hdiff (hpa.trans (dvd_mul_right a w))
    rwa [Nat.sub_add_cancel haw] at h
  · have h := Nat.dvd_sub hpn hdiff
    rw [Nat.sub_sub_self haw] at h
    rcases hp.dvd_mul.mp h with hpa | hpw
    · exact haN hpa hpn
    · exact hsmall.not_ge ((Nat.prime_dvd_prime_iff_eq hp hw).mp hpw ▸ Nat.le_of_dvd hd hpd)

/-- The coprimality restriction in the reverse BV estimate excludes no
actual divisor of a reflected number on any Blue prime row at the quarter level. -/
theorem blue_reverse_quarter_support :
    ∀ᶠ N : ℕ in atTop, ∀ uv ∈ switchPairs N (blueCut N), ∀ w ∈ rowPrimes N (uv.1*uv.2),
      ∀ d : ℕ, 0 < d → (d : ℝ) ≤ (N : ℝ)^(1/4 : ℝ) → d ∣ N-uv.1*uv.2*w →
        (uv.1*uv.2*N).Coprime d := by
  classical
  filter_upwards [reverse_row_scale,eventually_ge_atTop (2 : ℕ)] with N hscale hN
  intro uv huv w hw d hd hD hdiv
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
  have ha := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
  obtain ⟨hp,_,hh⟩ := (mem_rowPrimes ha).mp hw
  rw [Nat.mul_assoc] at hh
  have hlow := (mem_Icc.mp (mem_filter.mp hw).1).1
  have hx := (hscale uv.1 uv.2 w huv (by omega)).1
  have hlt := Real.rpow_lt_rpow_of_exponent_lt
    (by exact_mod_cast hN : (1:ℝ) < N) (by norm_num : (1/4:ℝ) < 26/45)
  exact reverse_short_divisor_coprime (mem_filter.mp huv).2.2.2 hp (by omega) hd
    (by exact_mod_cast (hD.trans_lt (hlt.trans_le hx))) hdiv

#print axioms blue_reverse_quarter_support

end RoughFifthSwitch
