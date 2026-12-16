import RoughFifthBluePairedAbel

open Finset Filter

namespace RoughFifthSwitch

private noncomputable abbrev ds (q T : ℕ) := (Icc 1 T).filter (fun d => d.Coprime q)
private noncomputable abbrev A (q T : ℕ) := truncatedMoebiusTotient q T (fun _ => 1)
private noncomputable abbrev B (q T : ℕ) := truncatedMoebiusTotient q T (fun d => Real.log (d:ℝ))

/-- The small prime is held fixed. This is the exact totient model for the
Möbius-weighted paired columns at one integer w. -/
noncomputable def pairedPrimeModel (N a p w : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 (reverseLevel N)).filter (fun d => ¬p ∣ d ∧ (a*N).Coprime (p*d)),
    (ArithmeticFunction.moebius d:ℝ)*pairedColumnKernel N a p d w/((p*d).totient:ℝ)

private theorem moment_pair (q T : ℕ) (l v z : ℝ) :
    (∑ d ∈ ds q T, ((ArithmeticFunction.moebius d:ℝ)/(d.totient:ℝ))*
      ((1-(z+Real.log (d:ℝ))/l)/v)) = A q T/v - (B q T + z*A q T)/(l*v) := by
  dsimp only [A,B,truncatedMoebiusTotient,ds]
  simp only [mul_one,mul_sum,← sum_add_distrib,sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Both logarithmic moments have the same modulus aNp. Therefore their
singular constants cancel exactly between D and floor(D/p). -/
theorem blue_paired_model_two_cutoffs {N a p : ℕ} (hp : p.Prime) (hc : (a*N).Coprime p) (w : ℕ) :
    let D := reverseLevel N
    let q := a*N*p
    let l := Real.log ((N-a*w:ℕ):ℝ)
    let v := Real.log (w:ℝ)
    (p.totient:ℝ)*pairedPrimeModel N a p w =
      (A q D-A q (D/p))/v -
      (B q D-B q (D/p)-Real.log (p:ℝ)*A q (D/p))/(l*v) := by
  classical
  let q := a*N*p
  let D := reverseLevel N
  let l := Real.log ((N-a*w:ℕ):ℝ)
  let v := Real.log (w:ℝ)
  let F := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)/(d.totient:ℝ)
  let G := fun z (d : ℕ) => F d*((1-(z+Real.log (d:ℝ))/l)/v)
  have hs : (Icc 1 D).filter (fun d => ¬p ∣ d ∧ (a*N).Coprime (p*d)) = ds q D := by
    ext d
    simp only [ds,q,mem_filter]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨hnd,hcop⟩
      exact Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_right.mp hcop).2.symm,
        (hp.coprime_iff_not_dvd.mpr hnd).symm⟩
    · intro hcop
      obtain ⟨had,hpd⟩ := Nat.coprime_mul_iff_right.mp hcop
      exact ⟨hp.coprime_iff_not_dvd.mp hpd.symm,Nat.coprime_mul_iff_right.mpr ⟨hc,had.symm⟩⟩
  have hcut : (ds q D).filter (fun d => p*d ≤ D) = ds q (D/p) := by
    ext d
    simp only [ds,mem_filter,mem_Icc]
    have he : p*d ≤ D ↔ d ≤ D/p := by rw [Nat.le_div_iff_mul_le hp.pos,Nat.mul_comm]
    exact ⟨fun h => ⟨⟨h.1.1.1,he.mp h.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.1.2.trans (Nat.div_le_self ..)⟩,h.2⟩,he.mpr h.1.2⟩⟩
  have hpoint (d : ℕ) (hd : d ∈ ds q D) :
      (p.totient:ℝ)*((ArithmeticFunction.moebius d:ℝ)*pairedColumnKernel N a p d w/((p*d).totient:ℝ)) =
      G 0 d - (if p*d ≤ D then G (Real.log (p:ℝ)) d else 0) := by
    have hcop := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hd).2).2.symm
    rw [Nat.totient_mul hcop,Nat.cast_mul]
    have hφ : (p.totient:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hp.pos).ne'
    dsimp only [G,F,pairedColumnKernel,reverseKernel,l,v,D]
    split <;> simp only [div_eq_mul_inv,mul_inv_rev,zero_add] <;> field_simp [hφ] <;> ring
  dsimp only
  unfold pairedPrimeModel
  change (p.totient:ℝ)*(∑ d ∈ (Icc 1 D).filter _, _) = _
  rw [hs,mul_sum,sum_congr rfl hpoint,sum_sub_distrib,← sum_filter,hcut]
  have h₀ := moment_pair q D l v 0
  have h₁ := moment_pair q (D/p) l v (Real.log (p:ℝ))
  change (∑ d ∈ ds q D,G 0 d)-(∑ d ∈ ds q (D/p),G (Real.log (p:ℝ)) d) = _
  rw [show (∑ d ∈ ds q D,G 0 d) = _ from h₀,
      show (∑ d ∈ ds q (D/p),G (Real.log (p:ℝ)) d) = _ from h₁]
  dsimp only [q,D,l,v]
  ring

private theorem cutoff_scale {N a p : ℕ} (hN : 1 ≤ N) (ha : a ≤ N) (hp : p.Prime)
    (hpN : (p:ℝ) ≤ (N:ℝ)^(1/100:ℝ)) (hX : 2 ≤ (N:ℝ)^(1/16:ℝ)) :
    ((a*N*p:ℕ):ℝ)^(2*(1/128:ℝ)) ≤ ((reverseLevel N / p:ℕ):ℝ) := by
  let X := (N:ℝ)^(1/16:ℝ)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans_le hn
  have hp_le : (p:ℝ) ≤ N := hpN.trans (Real.rpow_le_self_of_one_le hn (by norm_num))
  have hq : ((a*N*p:ℕ):ℝ) ≤ (N:ℝ)^3 := by
    push_cast
    rw [pow_succ,pow_two]
    gcongr
  have hfirst : ((a*N*p:ℕ):ℝ)^(2*(1/128:ℝ)) ≤ X := by
    refine (Real.rpow_le_rpow (by positivity) hq (by norm_num)).trans ?_
    rw [← Real.rpow_natCast (N:ℝ) 3,← Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (3:ℝ)*(2*(1/128)) ≤ 1/16)
  have hxp : (X^2)*(N:ℝ)^(1/8:ℝ) = (N:ℝ)^(1/4:ℝ) := by
    dsimp [X]
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hn0.le,← Real.rpow_add hn0]
    norm_num
  have hceil : (⌈X⌉₊:ℝ) ≤ X^2 := by
    have hx := Nat.ceil_lt_add_one (show 0 ≤ X from Real.rpow_nonneg hn0.le _)
    change 2 ≤ X at hX
    nlinarith
  have hcast : ((⌈X⌉₊*p:ℕ):ℝ) ≤ (N:ℝ)^(1/4:ℝ) := by
    rw [Nat.cast_mul,← hxp]
    exact mul_le_mul hceil (hpN.trans (Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (1/100:ℝ) ≤ 1/8))) (Nat.cast_nonneg _) (sq_nonneg _)
  have hnat := (Nat.le_div_iff_mul_le hp.pos).mpr (Nat.le_floor hcast)
  exact hfirst.trans ((Nat.le_ceil X).trans (by exact_mod_cast hnat))

/-- Uniform cancellation of the two logarithmic moments and logarithmic decay
of the two constant moments. All three estimates use the same actual cutoff D/p. -/
theorem blue_paired_moment_cancellation (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ a : ℕ, 0 < a → a ≤ N →
      ∀ p : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^(1/100:ℝ) →
      let q := a*N*p
      let D := reverseLevel N
      |A q D| ≤ K/(Real.log (N:ℝ))^k ∧ |A q (D/p)| ≤ K/(Real.log (N:ℝ))^k ∧
      |B q D-B q (D/p)| ≤ 2*(K/(Real.log (N:ℝ))^k) := by
  obtain ⟨K,hK,hM⟩ := short_moments_uniform_of_prefix k (δ := 1/128) (by norm_num) moebiusPrefix_log_saving
  obtain ⟨M,hM⟩ := eventually_atTop.mp hM
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (max M 2),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2] with N hN hX hEven a ha haN p hp hpN
  let q := a*N*p
  let D := reverseLevel N
  have hNq : N ≤ q := (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_right _ hp.pos)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 := zero_lt_one.trans_le hn
  have hDN : D ≤ N := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hn (by norm_num))
  have hscale := cutoff_scale (by omega : 1 ≤ N) haN hp hpN hX
  have hmono : ((D/p:ℕ):ℝ) ≤ D := by exact_mod_cast Nat.div_le_self D p
  have he : Even q := (hEven.mul_left a).mul_right p
  have hm := hM q (by omega) he
  obtain ⟨ha₀,hb₀⟩ := hm D (hDN.trans hNq) (hscale.trans hmono)
  obtain ⟨ha₁,hb₁⟩ := hm (D/p) ((Nat.div_le_self ..).trans (hDN.trans hNq)) hscale
  have hlog := Real.log_le_log hn0 (by exact_mod_cast hNq : (N:ℝ) ≤ q)
  have hpos := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  have hc : K/(Real.log (q:ℝ))^k ≤ K/(Real.log (N:ℝ))^k := by gcongr
  refine ⟨ha₀.trans hc,ha₁.trans hc,?_⟩
  rw [abs_le] at hb₀ hb₁ ⊢
  dsimp only [B,q,D] at *
  constructor <;> linarith

#print axioms blue_paired_model_two_cutoffs
#print axioms blue_paired_moment_cancellation

private theorem small_prime_reciprocal {N Y : ℕ} (hYN : Y ≤ N) (hL : 1 ≤ Real.log (N:ℝ)) :
    (∑ p ∈ Nat.primesLE Y,1/(p.totient:ℝ)) ≤ 4*Real.log (N:ℝ) := by
  have hsub : Nat.primesLE Y ⊆ Icc 1 N := by
    intro p hp
    obtain ⟨hb,hp⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨hp.one_le,hb.trans hYN⟩
  calc
    _ ≤ ∑ p ∈ Nat.primesLE Y,2/(p:ℝ) := by
      apply sum_le_sum
      intro p hp
      have h := Nat.prime_of_mem_primesLE hp
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
      rw [Nat.totient_prime h,Nat.cast_sub h.one_le,Nat.cast_one]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      linarith
    _ ≤ ∑ p ∈ Icc 1 N,2/(p:ℝ) := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 2*(harmonic N:ℝ) := by
      rw [harmonic_eq_interval,mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith)

/-- Summing the exact model after Möbius cancellation over all p and all
rows costs only two harmonic factors. The absolute value is taken before
summing over the prime, row and central integer. -/
theorem blue_joint_paired_models_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Y : ℕ, (Y:ℝ) ≤ (N:ℝ)^(1/100:ℝ) →
      (∑ uv ∈ switchPairs N (blueCut N), ∑ p ∈ Nat.primesLE Y,
        let a := uv.1*uv.2
        ∑ w ∈ Ioc (N/(3*a)) ((2*N-1)/(3*a)), |pairedPrimeModel N a p w|) ≤
      ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  classical
  obtain ⟨K,hK,hMom⟩ := blue_paired_moment_cancellation 5
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hMom,eventually_ge_atTop (81:ℕ),hLog.eventually_ge_atTop 4,
    hLog.eventually_ge_atTop (160*K/ε)] with N hM hN hL hBig hEven Y hY
  let L := Real.log (N:ℝ)
  let R := K/L^5
  change 4 ≤ Real.log (N:ℝ) at hL
  change 160*K/ε ≤ L at hBig
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 := zero_lt_one.trans_le hn
  have hLp : 0 < L := by change 4 ≤ L at hL; linarith
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hYN : Y ≤ N := by exact_mod_cast hY.trans (Real.rpow_le_self_of_one_le hn (by norm_num))
  let P := switchPairs N (blueCut N)
  have hrow (uv) (huv : uv ∈ P) :
      (∑ p ∈ Nat.primesLE Y, ∑ w ∈ Ioc (N/(3*(uv.1*uv.2))) ((2*N-1)/(3*(uv.1*uv.2))),
        |pairedPrimeModel N (uv.1*uv.2) p w|) ≤ (5*R*(N:ℝ)*(4*L))*(1/((uv.1*uv.2:ℕ):ℝ)) := by
    let a := uv.1*uv.2
    let I := Ioc (N/(3*a)) ((2*N-1)/(3*a))
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
    have ha : 0 < a := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
    have ha2 := blueCut_square (by omega : 1 ≤ N) (mem_filter.mp huv).2.2.1
    have haN := (Nat.le_self_pow (by decide : 2 ≠ 0) a).trans ha2
    have hpoint (p : ℕ) (hpY : p ∈ Nat.primesLE Y) (w : ℕ) (hw : w ∈ I) :
        |pairedPrimeModel N a p w| ≤ 5*R/(p.totient:ℝ) := by
      obtain ⟨hpy,hp⟩ := Nat.mem_primesLE.mp hpY
      have hφ : 0 < (p.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
      by_cases hc : (a*N).Coprime p
      · let q := a*N*p
        let D := reverseLevel N
        let v := Real.log (w:ℝ)
        let l := Real.log ((N-a*w:ℕ):ℝ)
        obtain ⟨hlogn,hlogw⟩ := blue_reflected_window_logs hN ha ha2 hw
        change L/2 ≤ l at hlogn
        change L/4 ≤ v at hlogw
        change 4 ≤ L at hL
        have hv1 : 1 ≤ v := by linarith
        have hl1 : 1 ≤ l := by linarith
        have hlv := one_le_mul_of_one_le_of_one_le hl1 hv1
        have hpN := (by exact_mod_cast hpy : (p:ℝ) ≤ Y).trans hY
        have hlp := Real.log_le_log (by exact_mod_cast hp.pos : 0 < (p:ℝ)) hpN
        rw [Real.log_rpow hn0] at hlp
        have hlogp : Real.log (p:ℝ) ≤ l*v := by
          apply le_trans (b:=l) ?_ (le_mul_of_one_le_right (by linarith) hv1)
          dsimp [L] at hlogn
          linarith only [hlp,hlogn,hLp]
        obtain ⟨hA,hA',hB⟩ := hM hEven a ha haN p hp hpN
        change |A q D| ≤ R at hA
        change |A q (D/p)| ≤ R at hA'
        change |B q D-B q (D/p)| ≤ 2*R at hB
        have hb₀ : |(A q D-A q (D/p))/v| ≤ 2*R := by
          rw [abs_div,abs_of_pos (zero_lt_one.trans_le hv1)]
          exact (div_le_self (abs_nonneg _) hv1).trans ((abs_sub ..).trans ((add_le_add hA hA').trans_eq (by ring)))
        have hb₁ : |(B q D-B q (D/p))/(l*v)| ≤ 2*R := by
          rw [abs_div,abs_of_pos (zero_lt_one.trans_le hlv)]
          exact (div_le_self (abs_nonneg _) hlv).trans hB
        have hb₂ : |Real.log (p:ℝ)*A q (D/p)/(l*v)| ≤ R := by
          rw [abs_div,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _),abs_of_pos (zero_lt_one.trans_le hlv)]
          exact (div_le_iff₀ (zero_lt_one.trans_le hlv)).mpr
            ((mul_le_mul hlogp hA' (abs_nonneg _) (zero_le_one.trans hlv)).trans_eq (mul_comm ..))
        have hm := blue_paired_model_two_cutoffs (N:=N) (a:=a) hp hc w
        change (p.totient:ℝ)*pairedPrimeModel N a p w =
          (A q D-A q (D/p))/v - (B q D-B q (D/p)-Real.log (p:ℝ)*A q (D/p))/(l*v) at hm
        apply (le_div_iff₀ hφ).mpr
        rw [mul_comm,← abs_of_pos hφ,← abs_mul,hm,sub_div (B q D-B q (D/p))]
        exact (abs_sub ..).trans ((add_le_add hb₀ ((abs_sub ..).trans (add_le_add hb₁ hb₂))).trans_eq (by ring))
      · have hempty : (Icc 1 (reverseLevel N)).filter (fun d => ¬p ∣ d ∧ (a*N).Coprime (p*d)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro d hd
          exact hc (Nat.coprime_mul_iff_right.mp (mem_filter.mp hd).2.2).1
        simp only [pairedPrimeModel,hempty,sum_empty,abs_zero]
        positivity
    have hI := blue_prime_row_interval_card (N:=N) ha (by omega)
    have hps := small_prime_reciprocal hYN (by linarith : 1 ≤ Real.log (N:ℝ))
    change (∑ p ∈ Nat.primesLE Y, ∑ w ∈ I, |pairedPrimeModel N a p w|) ≤ _
    calc
      _ ≤ ∑ p ∈ Nat.primesLE Y,(5*R*((N:ℝ)/(a:ℝ)))*(1/(p.totient:ℝ)) := by
        apply sum_le_sum
        intro p hp
        refine (sum_le_sum (hpoint p hp)).trans ?_
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hI (show 0 ≤ 5*R/(p.totient:ℝ) by positivity)).trans_eq (by ring)
      _ ≤ (5*R*((N:ℝ)/(a:ℝ)))*(4*L) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hps (by positivity)
      _ = _ := by dsimp [a]; ring
  have hpairs := blue_pair_reciprocals (by omega : 1 ≤ N) (by linarith : 1 ≤ Real.log (N:ℝ))
  refine (sum_le_sum hrow).trans ?_
  rw [← mul_sum]
  have hBig' := (div_le_iff₀ hε).mp hBig
  calc
    _ ≤ (5*R*(N:ℝ)*(4*L))*(8*L) := mul_le_mul_of_nonneg_left hpairs (by positivity)
    _ = (160*K/L)*((N:ℝ)/L^2) := by dsimp [R]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hLp).mpr (hBig'.trans_eq (mul_comm ..))) (by positivity)

#print axioms blue_joint_paired_models_negligible

end RoughFifthSwitch
