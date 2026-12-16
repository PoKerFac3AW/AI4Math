import RoughFifthLongResidual

open Finset Filter

namespace RoughFifthSwitch

/-- The exact change in the density coefficient when the shortened
progression model is compared with the frozen singular main term. -/
theorem singularFactor_div_mul_totient {u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (huv : u < v) (hu2 : 2 < u) :
    singularFactor (u*v)/((u*v : ℕ) : ℝ)*((u*v).totient : ℝ) =
      (1+1/((u : ℝ)*((u : ℝ)-2)))*(1+1/((v : ℝ)*((v : ℝ)-2))) := by
  have hv2 := hu2.trans huv
  have hu' : (2 : ℝ) < u := by exact_mod_cast hu2
  have hv' : (2 : ℝ) < v := by exact_mod_cast hv2
  have hcop : u.Coprime v := hu.coprime_iff_not_dvd.mpr (fun h =>
    huv.ne ((Nat.prime_dvd_prime_iff_eq hu hv).mp h))
  rw [singularFactor_two_primes hu hv huv hu2, Nat.totient_mul hcop,
    Nat.totient_prime hu, Nat.totient_prime hv]
  push_cast [Nat.cast_sub hu.one_le, Nat.cast_sub hv.one_le]
  have hu0 : (u : ℝ) ≠ 0 := by linarith
  have hv0 : (v : ℝ) ≠ 0 := by linarith
  have hu2' : (u : ℝ)-2 ≠ 0 := by linarith
  have hv2' : (v : ℝ)-2 ≠ 0 := by linarith
  field_simp [hu0, hv0, hu2', hv2']
  ring

theorem singularFactor_div_vs_totient {u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (huv : u < v) (hu4 : 4 ≤ u) :
    0 ≤ singularFactor (u*v)/((u*v : ℕ) : ℝ) - 1/((u*v).totient : ℝ) ∧
      singularFactor (u*v)/((u*v : ℕ) : ℝ) - 1/((u*v).totient : ℝ) ≤
        (6/(u : ℝ)^2)/((u*v).totient : ℝ) := by
  have hu2 : 2 < u := by omega
  have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu4
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv.le
  let x := (u : ℝ)*((u : ℝ)-2)
  let y := (v : ℝ)*((v : ℝ)-2)
  have hx : 0 < x := mul_pos (by linarith) (by linarith)
  have hxy : x ≤ y := mul_le_mul huv' (by linarith) (by linarith) (by linarith)
  have h1 : 1 ≤ x := by dsimp only [x]; nlinarith only [hu', sq_nonneg ((u : ℝ)-4)]
  have hsq : (u : ℝ)^2/2 ≤ x := by dsimp only [x]; nlinarith only [hu', sq_nonneg ((u : ℝ)-4)]
  have htot : (0 : ℝ) < (u*v).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hu.pos hv.pos)
  have hmodel := singularFactor_div_mul_totient hu hv huv hu2
  change _ = (1+1/x)*(1+1/y) at hmodel
  have hix : 0 ≤ 1/x := one_div_nonneg.mpr hx.le
  have hiy : 0 ≤ 1/y := one_div_nonneg.mpr (hx.le.trans hxy)
  have hiyx := one_div_le_one_div_of_le hx hxy
  have hix1 : 1/x ≤ 1 := (div_le_one hx).mpr h1
  have hprod : (1/x)*(1/y) ≤ 1/x := mul_le_of_le_one_right hix (hiyx.trans hix1)
  have hb : 3/x ≤ 6/(u : ℝ)^2 := by
    have hpow : 0 < (u : ℝ)^2 := pow_pos (by linarith) _
    exact (div_le_div_iff₀ hx hpow).mpr (by linarith only [hsq])
  have hOne : 1/((u*v).totient : ℝ)*((u*v).totient : ℝ) = 1 :=
    div_mul_cancel₀ _ htot.ne'
  constructor
  · apply (nonneg_of_mul_nonneg_left ?_ htot)
    rw [sub_mul, hmodel, hOne]
    nlinarith only [hix, hiy, mul_nonneg hix hiy]
  · apply (le_div_iff₀ htot).mpr
    rw [sub_mul, hmodel, hOne]
    have hsum : (1+1/x)*(1+1/y)-1 ≤ 3/x := by
      rw [show (3 : ℝ)/x = 3*(1/x) by ring]
      nlinarith only [hiyx, hprod]
    exact hsum.trans hb

#print axioms singularFactor_div_mul_totient
#print axioms singularFactor_div_vs_totient

/-- At the square-root cutoff the divisor is smaller than either of the
two original prime factors. -/
theorem short_divisor_lt_factor {N u v d : ℕ} (hu : 0 < u) (huv : u ≤ v)
    (hU : N < u^5) (hlevel : (u*v*d)^2 ≤ N) : d < u := by
  by_contra! h
  have h3 : u^3 ≤ u*v*d := by
    rw [show u^3 = u*u*u by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl huv) h
  have h5 : u^5 ≤ (u*v*d)^2 := calc
    _ ≤ u^6 := Nat.pow_le_pow_right hu (by decide)
    _ = (u^3)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left h3 2
  exact (not_lt_of_ge (h5.trans hlevel)) hU

theorem short_divisor_coprime_pair {N u v d : ℕ} (hu : u.Prime) (hv : v.Prime) (huv : u < v)
    (hU : N < u^5) (hd : 0 < d) (hlevel : (u*v*d)^2 ≤ N) : (u*v).Coprime d := by
  have hdu := short_divisor_lt_factor hu.pos huv.le hU hlevel
  refine Nat.coprime_mul_iff_left.mpr ⟨hu.coprime_iff_not_dvd.mpr ?_, hv.coprime_iff_not_dvd.mpr ?_⟩
  · exact fun h => not_lt_of_ge (Nat.le_of_dvd hd h) hdu
  · exact fun h => not_lt_of_ge (Nat.le_of_dvd hd h) (hdu.trans huv)

noncomputable def truncatedMoebiusTotient (N Y : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (Icc 1 Y).filter (fun d => d.Coprime N),
    ((ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ))*F d

/-- Factor the short model into two ordinary Möbius–totient moments at
the cutoff D/(uv), without progression weights inside the divisor sums. -/
theorem shortPrimeModel_eq_moments (N D : ℕ) (cut : ℕ → ℕ → Prop)
    (hD : D^2 ≤ N) (hrough : ∀ u a, cut u a → N < u^5) :
    shortPrimeModel N D cut =
      ∑ uv ∈ switchPairs N cut, ∑ p ∈ Ioc (centralLeft N) (centralRight N),
        let a := uv.1*uv.2
        (truncatedMoebiusTotient N (D/a) (fun _ => 1) -
          truncatedMoebiusTotient N (D/a) (fun d => Real.log (d : ℝ)) /
            Real.log (((N : ℝ)-(p : ℝ))/(a : ℝ))) /
            ((a.totient : ℝ)*Real.log (p : ℝ)) := by
  classical
  unfold shortPrimeModel shortDivisorRows
  rw [sum_filter]
  change (∑ row ∈ (switchPairs N cut) ×ˢ (Icc 1 D),
    if switchModulus row ≤ D ∧ (switchModulus row).Coprime N then
      (ArithmeticFunction.moebius row.2 : ℝ) *
        ∑ p ∈ Ioc (centralLeft N) (centralRight N),
          shortPrimeWeight N (row.1.1*row.1.2) row.2 p / ((switchModulus row).totient : ℝ)
    else 0) = _
  rw [sum_product]
  apply sum_congr rfl
  rintro ⟨u,v⟩ hp
  obtain ⟨hpr, huv, hc, hco⟩ := mem_filter.mp hp
  obtain ⟨hu, hv⟩ := mem_product.mp hpr
  have huP := (mem_filter.mp hu).2
  have hvP := (mem_filter.mp hv).2
  let a := u*v
  have ha : 0 < a := Nat.mul_pos huP.pos hvP.pos
  have hSet : (Icc 1 D).filter (fun d => a*d ≤ D ∧ (a*d).Coprime N) =
      (Icc 1 (D/a)).filter (fun d => d.Coprime N) := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.coprime_mul_iff_left]
    constructor
    · rintro ⟨⟨h1, _⟩, hm, hd⟩
      exact ⟨⟨h1, (Nat.le_div_iff_mul_le ha).mpr (by simpa only [Nat.mul_comm] using hm)⟩, hd.2⟩
    · rintro ⟨⟨h1, hdiv⟩, hd⟩
      have hm : a*d ≤ D := by
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha).mp hdiv
      exact ⟨⟨h1, (Nat.le_mul_of_pos_left _ ha).trans hm⟩, hm, hco, hd⟩
  let P := Ioc (centralLeft N) (centralRight N)
  let S := (Icc 1 (D/a)).filter (fun d => d.Coprime N)
  change (∑ d ∈ Icc 1 D, if a*d ≤ D ∧ (a*d).Coprime N then
      (ArithmeticFunction.moebius d : ℝ) *
        ∑ p ∈ P, shortPrimeWeight N a d p / ((a*d).totient : ℝ)
      else 0) = _
  rw [← sum_filter, hSet]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  let B := Real.log (((N : ℝ)-(p : ℝ))/(a : ℝ))
  let X := Real.log (p : ℝ)
  let μd := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ)
  change (∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) *
      (shortPrimeWeight N a d p / ((a*d).totient : ℝ))) =
    ((∑ d ∈ S, μd d*1) - (∑ d ∈ S, μd d*Real.log (d : ℝ))/B) /
      ((a.totient : ℝ)*X)
  rw [sum_div, ← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro d hd
  have hd' := (mem_Icc.mp (mem_filter.mp hd).1)
  have hmd : a*d ≤ D := by
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha).mp hd'.2
  have hLvl := (Nat.pow_le_pow_left hmd 2).trans hD
  have hAct : a.Coprime d := short_divisor_coprime_pair huP hvP huv
    (hrough _ _ hc) hd'.1 hLvl
  rw [Nat.totient_mul hAct, Nat.cast_mul]
  change (ArithmeticFunction.moebius d : ℝ) *
      (((1-Real.log (d : ℝ)/B)/X)/((a.totient : ℝ)*(d.totient : ℝ))) =
    (μd d*1 - (μd d*Real.log (d : ℝ))/B) / ((a.totient : ℝ)*X)
  dsimp [μd]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- For Blue every row sees a polynomially growing divisor cutoff,
uniformly all the way to the top of the small-product box. -/
theorem blue_short_model_range :
    ∀ᶠ N : ℕ in atTop, ∀ u a : ℕ, 0 < a → blueCut N u a →
      (N : ℝ)^(1/30 : ℝ)/2 ≤ ((shortSwitchLevel N/a : ℕ) : ℝ) := by
  have hGrow := ((tendsto_rpow_atTop (show 0 < (1/30 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (4 : ℝ)
  filter_upwards [hGrow, eventually_ge_atTop (1 : ℕ)] with N hGrow hN
  intro u a ha hblue
  let Y := shortSwitchLevel N/a
  let z := (N : ℝ)^(1/30 : ℝ)
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hGrow' : (4 : ℝ) ≤ z := hGrow
  have ha12 : (a : ℝ)^12 ≤ (N : ℝ)^5 := by exact_mod_cast hblue.2.2
  have haBound : (a : ℝ) ≤ (N : ℝ)^(5/12 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg a) (by positivity) (by decide : 12 ≠ 0)).mp
    calc
      _ ≤ (N : ℝ)^5 := ha12
      _ = ((N : ℝ)^(5/12 : ℝ))^12 := by
        rw [← Real.rpow_natCast ((N : ℝ)^(5/12 : ℝ)) 12, ← Real.rpow_mul hN0.le]
        norm_num
  have haZ : (a : ℝ)*z ≤ (N : ℝ)^(9/20 : ℝ) := calc
    _ ≤ (N : ℝ)^(5/12 : ℝ)*z := mul_le_mul_of_nonneg_right haBound (by dsimp [z]; positivity)
    _ = _ := by dsimp [z]; rw [← Real.rpow_add hN0]; norm_num
  have hFloor : (N : ℝ)^(9/20 : ℝ) < (shortSwitchLevel N : ℝ)+1 :=
    Nat.lt_floor_add_one _
  have hDiv : (shortSwitchLevel N : ℝ) < (a : ℝ)*((Y : ℝ)+1) := by
    have h : shortSwitchLevel N < (Y+1)*a :=
      (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self Y)
    have hr : (shortSwitchLevel N : ℝ) < ((Y : ℝ)+1)*(a : ℝ) := by exact_mod_cast h
    simpa only [mul_comm] using hr
  have hStrict : (a : ℝ)*z < (a : ℝ)*((Y : ℝ)+2) := by
    have h := (haZ.trans_lt hFloor).trans_le (add_le_add hDiv.le ha1)
    nlinarith only [h]
  have hZ : z < (Y : ℝ)+2 := (mul_lt_mul_iff_of_pos_left ha0).mp hStrict
  change z/2 ≤ (Y : ℝ)
  linarith only [hGrow', hZ]

#print axioms short_divisor_coprime_pair
#print axioms shortPrimeModel_eq_moments
#print axioms blue_short_model_range

end RoughFifthSwitch
