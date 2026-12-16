import RoughFifthBlueSmallCrossings

open Filter Finset
namespace RoughFifthSwitch

/-- Count the actual cofactor primes separately at each multiplier b=pq. -/
noncomputable def multiplierCrossingMass (N : ℕ) (T : Finset Triple) : ℝ :=
  ∑ b ∈ Ioc (reverseLevel N) ((reverseLevel N)^2),
    ((crossingCofactors T b).card:ℝ) * (1-Real.log (b:ℝ)/Real.log (N:ℝ))

private theorem matched_all_eq_selected (N : ℕ) (S : Finset Triple) :
    matchedRows N S (crossingRepresentations N S) = selectedCrossingRows N S (fun _ => True) := by
  classical
  ext t
  rw [matchedRows, mem_filter, selected_crossing_mem]
  constructor
  · rintro ⟨ht,hm⟩
    obtain ⟨x,hx,he⟩ := mem_image.mp hm
    obtain ⟨h,hpq,hr,hb,_⟩ := mem_filter.mp hx
    exact ⟨ht,x,mem_filter.mpr ⟨h,hpq,hr,hb,by simp [he]⟩,trivial⟩
  · rintro ⟨ht,x,hx,_⟩
    obtain ⟨h,hpq,hr,hb,hm⟩ := mem_filter.mp hx
    have he : product x = reflected N t := by simpa using hm
    exact ⟨ht,mem_image.mpr ⟨x,mem_filter.mpr ⟨h,hpq,hr,hb,mem_image.mpr ⟨t,ht,he.symm⟩⟩,he⟩⟩

private theorem cofactor_data {N b r : ℕ} {S T : Finset Triple}
    (hS : S ⊆ switchBox N (blueCut N)) (hT : T ⊆ crossingRepresentations N S)
    (hr : r ∈ crossingCofactors T b) :
    0 < b ∧ 1 < r ∧ b ≤ r^2 ∧ b*r ≤ N ∧ N < 3*(b*r) := by
  classical
  obtain ⟨x,hx,hxr⟩ := mem_image.mp hr
  obtain ⟨hx,hxb⟩ := mem_filter.mp hx
  obtain ⟨hm,hpq,hDr,_,him⟩ := mem_filter.mp (hT hx)
  obtain ⟨hp,hqr⟩ := mem_product.mp hm
  obtain ⟨hq,hr'⟩ := mem_product.mp hqr
  obtain ⟨t,ht,hn⟩ := mem_image.mp him
  obtain ⟨_,_,_,_,_,_,hi⟩ := mem_filter.mp (hS ht)
  have hbox : 3*product t < 2*N := by simpa only [product,mul_assoc] using hi
  have hqr' := (Nat.mem_primesLE.mp hq).1.trans_lt hDr
  change x.2.2 = r at hxr
  change x.1*x.2.1 = b at hxb
  subst b
  subst r
  have hnn : N < 3*reflected N t := by unfold reflected; omega
  have hsq : x.1*x.2.1 ≤ x.2.2^2 := by
    simpa only [pow_two] using Nat.mul_le_mul (hpq.trans hqr').le hqr'.le
  exact ⟨Nat.mul_pos (Nat.mem_primesLE.mp hp).2.pos (Nat.mem_primesLE.mp hq).2.pos,
    (Nat.mem_primesLE.mp hr').2.one_lt, hsq,
    show product x ≤ N from hn ▸ (Nat.sub_le N (product t)),
    show N < 3*product x from hn ▸ hnn⟩

/-- On the central window, replacing the logarithm of the actual reflection
by log N in 1-log(b)/log(br) incurs a one-sided relative error. -/
theorem crossing_weight_at_multiplier {N b r : ℕ} (hb : 0 < b) (hr : 1 < r)
    (hb2 : b ≤ r^2) (hlo : b*r ≤ N) (hhi : N ≤ 3*(b*r)) :
    let w := Real.log (r:ℝ)/Real.log ((b*r:ℕ):ℝ)
    let v := 1 - Real.log (b:ℝ)/Real.log (N:ℝ)
    w ≤ v ∧ v ≤ (1+2*Real.log 3/Real.log (N:ℝ))*w := by
  let L := Real.log (N:ℝ)
  let l := Real.log ((b*r:ℕ):ℝ)
  let u := Real.log (b:ℝ)
  let v := Real.log (r:ℝ)
  have hn := hr.trans_le (Nat.le_mul_of_pos_left r hb)
  have hl : 0 < l := Real.log_pos (by exact_mod_cast hn)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hn.trans_le hlo)
  have huv : l = u+v := by
    dsimp only [l,u,v]
    rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast (Nat.zero_lt_one.trans hr).ne')]
  have hgap : 0 ≤ L-l := sub_nonneg.mpr (Real.log_le_log
    (by exact_mod_cast (Nat.zero_lt_one.trans hn)) (by exact_mod_cast hlo))
  have hgap' : L-l ≤ Real.log 3 := by
    have hh := Real.log_le_log (by exact_mod_cast (Nat.zero_lt_one.trans (hn.trans_le hlo)) : (0:ℝ)<N)
      (show (N:ℝ) ≤ 3*((b*r:ℕ):ℝ) by exact_mod_cast hhi)
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (Nat.zero_lt_one.trans hn).ne')] at hh
    change L ≤ Real.log 3 + l at hh
    linarith
  have hu : 0 ≤ u := Real.log_natCast_nonneg _
  have hv : 0 ≤ v := Real.log_natCast_nonneg _
  have h2 : u ≤ 2*v := by
    have hh := Real.log_le_log (by exact_mod_cast hb : (0:ℝ)<b)
      (show (b:ℝ) ≤ (r:ℝ)^2 by exact_mod_cast hb2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have heq : ((1-u/L)-v/l)*(L*l) = u*(L-l) := by
    field_simp [hL.ne',hl.ne']
    rw [huv]
    ring
  have hnon : 0 ≤ ((1-u/L)-v/l) := nonneg_of_mul_nonneg_left
    (heq.ge.trans' (mul_nonneg hu hgap)) (mul_pos hL hl)
  have hbound : (1-u/L)-v/l ≤ (2*Real.log 3/L)*(v/l) := by
    apply le_of_mul_le_mul_right _ (mul_pos hL hl)
    rw [heq]
    calc
      _ ≤ (2*v)*Real.log 3 := mul_le_mul h2 hgap' hgap (by positivity)
      _ = _ := by field_simp [hL.ne',hl.ne']
  change v/l ≤ 1-u/L ∧ 1-u/L ≤ (1+2*Real.log 3/L)*(v/l)
  exact ⟨sub_nonneg.mp hnon, by linarith only [hbound]⟩

/-- The counted mass is an upper approximation with a uniform relative
error, for any subset of actual reflected triples. -/
theorem crossing_mass_by_multiplier {N : ℕ} {S T : Finset Triple}
    (hS : S ⊆ switchBox N (blueCut N)) (hT : T ⊆ crossingRepresentations N S) :
    let M := ∑ t ∈ matchedRows N S T, reverseTailRow (reflected N t) (reverseLevel N)
    M ≤ multiplierCrossingMass N T ∧
      multiplierCrossingMass N T ≤ (1+2*Real.log 3/Real.log (N:ℝ))*M := by
  classical
  dsimp only
  rw [crossing_sum_by_pq hS hT]
  let K := 1+2*Real.log 3/Real.log (N:ℝ)
  let I := Ioc (reverseLevel N) ((reverseLevel N)^2)
  let w := fun b r : ℕ => Real.log (r:ℝ)/Real.log ((b*r:ℕ):ℝ)
  let v := fun b : ℕ => 1-Real.log (b:ℝ)/Real.log (N:ℝ)
  have hpoint (b r : ℕ) (hr : r ∈ crossingCofactors T b) :
      w b r ≤ v b ∧ v b ≤ K*w b r := by
    obtain ⟨hb,hr',hb2,hl,hh⟩ := cofactor_data hS hT hr
    exact crossing_weight_at_multiplier hb hr' hb2 hl hh.le
  have hflat : multiplierCrossingMass N T = ∑ b ∈ I, ∑ _r ∈ crossingCofactors T b, v b := by
    simp only [multiplierCrossingMass,I,v,sum_const,nsmul_eq_mul]
  rw [hflat]
  constructor
  · exact sum_le_sum (fun b _ => sum_le_sum (fun r hr => (hpoint b r hr).1))
  · simp only [mul_sum]
    exact sum_le_sum (fun b _ => sum_le_sum (fun r hr => (hpoint b r hr).2))

#print axioms crossing_weight_at_multiplier
#print axioms crossing_mass_by_multiplier

/-- Absolute replacement error, uniformly on the official normalization. -/
theorem blue_counted_mass_error (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ S ⊆ switchBox N (blueCut N),
      let T := crossingRepresentations N S
      let M := ∑ t ∈ matchedRows N S T, reverseTailRow (reflected N t) (reverseLevel N)
      0 ≤ multiplierCrossingMass N T - M ∧
        multiplierCrossingMass N T - M ≤ ε*((roughWindow N).card:ℝ) := by
  obtain ⟨c,_,hc,_,hscale⟩ := blue_window_comparable_to_singular_scale
  let K : ℝ := 75829248*28800
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hec := mul_pos hε hc
  filter_upwards [blue_all_crossing_mass_bound,hscale,eventually_ge_atTop (2:ℕ),
    ht.eventually_ge_atTop (2*Real.log 3*K/(ε*c))] with N hb hs hN hbig he S hS
  let L := Real.log (N:ℝ)
  let T := crossingRepresentations N S
  let M := ∑ t ∈ matchedRows N S T, reverseTailRow (reflected N t) (reverseLevel N)
  let κ := 2*Real.log 3/L
  have hl : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hκ : 0 ≤ κ := div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) hl.le
  change 2*Real.log 3*K/(ε*c) ≤ L at hbig
  have hk : κ*K ≤ ε*c := by
    dsimp only [κ]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hl).mpr (by linarith only [(div_le_iff₀ hec).mp hbig])
  have hb' : M ≤ K*blueSingularScale N := by
    change (∑ t ∈ matchedRows N S (crossingRepresentations N S), _) ≤ _
    rw [matched_all_eq_selected]
    exact hb he S hS
  have hsg : 0 ≤ blueSingularScale N := by
    have hloc : 0 ≤ singularFactor N := by
      apply prod_nonneg
      intro p hp
      have hp' : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    unfold blueSingularScale
    positivity
  obtain ⟨ha,hu⟩ := crossing_mass_by_multiplier hS (Subset.rfl : T ⊆ crossingRepresentations N S)
  change multiplierCrossingMass N T ≤ (1+κ)*M at hu
  refine ⟨sub_nonneg.mpr ha,?_⟩
  calc
    multiplierCrossingMass N T-M ≤ κ*M := by linarith only [hu]
    _ ≤ κ*(K*blueSingularScale N) := mul_le_mul_of_nonneg_left hb' hκ
    _ = (κ*K)*blueSingularScale N := (mul_assoc ..).symm
    _ ≤ (ε*c)*blueSingularScale N := mul_le_mul_of_nonneg_right hk hsg
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hs he).1 hε.le

/-- Every rough integer with at least two distinct prime factors has
long-row weight exactly −1, including products of three large primes. -/
theorem rough_non_prime_power_weight {n D : ℕ} (hn : 1 < n) (hD : 1 ≤ D)
    (hrough : D < n.minFac) (hpow : ¬IsPrimePow n) : reverseTailRow n D = -1 := by
  have hi := long_divisor_row_identity (Y:=D) hn
  dsimp only at hi
  rw [(smallPrimeProduct_eq_one_iff hn).mpr hrough] at hi
  have hnil : (1:ℕ).divisors.filter (fun d => D < d) = ∅ := by
    ext d; simp [Nat.divisors_one]; omega
  rw [hnil] at hi
  have hl := Real.log_pos (by exact_mod_cast hn : (1:ℝ)<n)
  simpa [reverseTailRow,normalizedMangoldt,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow,
    hl.ne'] using hi

noncomputable def roughNegativeRows (N : ℕ) (U : Finset Triple) : Finset Triple := by
  classical
  exact U.filter fun t =>
    let n := reflected N t
    1 < n ∧ reverseLevel N < n.minFac ∧ ¬IsPrimePow n

/-- The positive triple population is grouped by multiplier, the rough
unit negative population is counted exactly, and the remaining signs are retained. -/
noncomputable def countedBlueBalance (N : ℕ) (S : Finset Triple) : ℝ :=
  let T := crossingRepresentations N S
  let U := S \ matchedRows N S T
  let V := roughNegativeRows N U
  multiplierCrossingMass N T - (V.card:ℝ) +
    ∑ t ∈ U \ V, reverseTailRow (reflected N t) (reverseLevel N)

private theorem counted_balance_difference {N : ℕ} (hD : 1 ≤ reverseLevel N) (S : Finset Triple) :
    let T := crossingRepresentations N S
    let F := fun t => reverseTailRow (reflected N t) (reverseLevel N)
    countedBlueBalance N S - ∑ t ∈ S,F t = multiplierCrossingMass N T - ∑ t ∈ matchedRows N S T,F t := by
  classical
  let T := crossingRepresentations N S
  let M := matchedRows N S T
  let U := S \ M
  let V := roughNegativeRows N U
  let F := fun t => reverseTailRow (reflected N t) (reverseLevel N)
  have hsu : (∑ t ∈ U,F t) + ∑ t ∈ M,F t = ∑ t ∈ S,F t := sum_sdiff (filter_subset _ _)
  have huv : (∑ t ∈ U \ V,F t) + ∑ t ∈ V,F t = ∑ t ∈ U,F t := sum_sdiff (filter_subset _ _)
  have hneg : (∑ t ∈ V,F t) = -(V.card:ℝ) := calc
    _ = ∑ _t ∈ V,(-1:ℝ) := sum_congr rfl (fun t ht => by
      obtain ⟨_,hn,hr,hp⟩ := mem_filter.mp ht
      exact rough_non_prime_power_weight hn hD hr hp)
    _ = _ := by simp
  change (multiplierCrossingMass N T-(V.card:ℝ) + ∑ t ∈ U \ V,F t) - ∑ t ∈ S,F t =
    multiplierCrossingMass N T - ∑ t ∈ M,F t
  linarith only [hsu,huv,hneg]

theorem blue_frozen_iff_counted_balance :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      countedBlueBalance N (afterProductEdges N) ≤ ε*((roughWindow N).card:ℝ) := by
  apply blue_frozen_iff_after_product_edges.trans
  let S := afterProductEdges
  have hS (N) : S N ⊆ switchBox N (blueCut N) :=
    sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))
  have hD {N : ℕ} (hn : 1 ≤ N) : 1 ≤ reverseLevel N := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using
      Real.one_le_rpow (show (1:ℝ) ≤ N by exact_mod_cast hn) (by norm_num : (0:ℝ) ≤ 1/4)
  constructor
  · intro h ε hε
    filter_upwards [h (ε/2) (half_pos hε),blue_counted_mass_error (ε/2) (half_pos hε),
      eventually_ge_atTop (1:ℕ)] with N hf hm hn he
    have hd := counted_balance_difference (hD hn) (S N)
    linarith only [hf he,(hm he (S N) (hS N)).2,hd]
  · intro h ε hε
    filter_upwards [h ε hε,blue_counted_mass_error 1 one_pos,eventually_ge_atTop (1:ℕ)]
      with N hf hm hn he
    have hd := counted_balance_difference (hD hn) (S N)
    linarith only [hf he,(hm he (S N) (hS N)).1,hd]

#print axioms blue_counted_mass_error
#print axioms rough_non_prime_power_weight
#print axioms blue_frozen_iff_counted_balance

/-- On the residual original rows, two distinct visible primes above the
square cutoff and a positive weight force exactly two further, distinct,
invisible primes. The remaining cofactor is recovered from the row itself. -/
theorem blue_two_visible_residual_four {N p q : ℕ} {t : Triple}
    (ht : t ∈ afterProductEdges N \ matchedRows N (afterProductEdges N)
      (crossingRepresentations N (afterProductEdges N)))
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqD : q ≤ reverseLevel N)
    (hcut : logSquareCut N < p) (hc : reverseLevel N < p*q)
    (hrad : smallPrimeProduct (reflected N t) (reverseLevel N) = p*q)
    (hpos : 0 < reverseTailRow (reflected N t) (reverseLevel N)) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ reverseLevel N < r ∧ r < s ∧
      reflected N t = p*q*(r*s) ∧ reverseTailRow (reflected N t) (reverseLevel N) =
        Real.log ((r*s:ℕ):ℝ)/Real.log (reflected N t:ℝ) := by
  classical
  let n := reflected N t
  let D := reverseLevel N
  let S := afterProductEdges N
  obtain ⟨htS,hnmatch⟩ := mem_sdiff.mp ht
  have hsub : S ⊆ switchBox N (blueCut N) \ largeSquareBox N (logSquareCut N) :=
    sdiff_subset.trans (sdiff_subset.trans sdiff_subset)
  obtain ⟨hbox,hclear⟩ := mem_sdiff.mp (hsub htS)
  have noSq (d : ℕ) (hd : logSquareCut N < d) : ¬ d^2 ∣ n := fun h =>
    hclear (mem_filter.mpr ⟨hbox,d,hd,h⟩)
  obtain ⟨_,_,_,_,_,_,hh⟩ := mem_filter.mp hbox
  have htop : 3*product t < 2*N := by simpa only [product,mul_assoc] using hh
  have hn0 : 0 < n := by dsimp [n,reflected]; omega
  have hnN : n ≤ N := Nat.sub_le ..
  have hdiv : p*q ∣ n := by
    rw [← hrad]
    exact (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  obtain ⟨k,hnk⟩ := hdiv
  have hk0 : 0 < k := by
    by_contra! h
    rw [hnk,show k=0 by omega,mul_zero] at hn0
    omega
  have hb := Nat.mul_pos hp.pos hq.pos
  have hn1 : 1 < n := hnk ▸ (hp.one_lt.trans_le
    ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ hk0)))
  have hkN : k ≤ N := (show k ≤ n from hnk ▸ Nat.le_mul_of_pos_left k hb).trans hnN
  have hweight : reverseTailRow n D = Real.log (k:ℝ)/Real.log (n:ℝ) := by
    have hw := long_divisor_row_two_primes hn1 hp hq hpq.ne (hpq.le.trans hqD) hqD hc hrad
    have he : n/(p*q) = k := by rw [hnk,Nat.mul_div_cancel_left _ hb]
    simpa only [reverseTailRow,he] using hw
  have hk1 : 1 < k := by
    by_contra! h
    change 0 < reverseTailRow n D at hpos
    rw [hweight,show k=1 by omega,Nat.cast_one,Real.log_one,zero_div] at hpos
    exact lt_irrefl _ hpos
  have above {l : ℕ} (hl : l.Prime) (hdk : l ∣ k) : D < l := by
    by_contra! hlD
    have hdn : l ∣ n := hnk ▸ hdk.trans (dvd_mul_left k (p*q))
    have hm : l ∈ n.primeFactors.filter (· ≤ D) := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hl,hdn,hn0.ne'⟩,hlD⟩
    have hdb : l ∣ p*q := hrad ▸ Finset.dvd_prod_of_mem (fun a : ℕ => a) hm
    have hcut' : logSquareCut N < l := by
      rcases hl.dvd_mul.mp hdb with hh|hh
      · exact (Nat.prime_dvd_prime_iff_eq hl hp).mp hh ▸ hcut
      · exact (Nat.prime_dvd_prime_iff_eq hl hq).mp hh ▸ hcut.trans hpq
    apply noSq l hcut'
    simpa only [pow_two,hnk] using Nat.mul_dvd_mul hdb hdk
  have hcomp : ¬k.Prime := by
    intro hk
    let x : Triple := (p,q,k)
    have hx : x ∈ crossingRepresentations N S := mem_filter.mpr
      ⟨mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hpq.le.trans hqD,hp⟩,
        mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hqD,hq⟩,Nat.mem_primesLE.mpr ⟨hkN,hk⟩⟩⟩,
        hpq,above hk dvd_rfl,hc,mem_image.mpr ⟨t,htS,hnk⟩⟩
    exact hnmatch (mem_filter.mpr ⟨htS,mem_image.mpr ⟨x,hx,hnk.symm⟩⟩)
  have hrmin := above (Nat.minFac_prime hk1.ne') (Nat.minFac_dvd k)
  have hlen := rough_composite_two_or_three hk1 hkN hrmin hcomp
  let z := (N:ℝ)^(1/4:ℝ)
  have hz : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hz4 : z^4 = (N:ℝ) := by
    dsimp [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hD4 : N < (D+1)^4 := by
    have h := pow_lt_pow_left₀ (Nat.lt_floor_add_one z) hz (by decide : 4 ≠ 0)
    rw [hz4] at h
    exact_mod_cast h
  have hkprod := Nat.prod_primeFactorsList hk0.ne'
  have htwo : k.primeFactorsList.length = 2 := by
    rcases hlen with h|h
    · exact h
    · have hpow := List.pow_length_le_prod k.primeFactorsList (D+1) (fun l hl =>
        above (Nat.prime_of_mem_primeFactorsList hl) (Nat.dvd_of_mem_primeFactorsList hl))
      rw [h,hkprod] at hpow
      have hge : (D+1)^4 ≤ n := by
        rw [hnk,pow_succ,Nat.mul_comm ((D+1)^3) (D+1)]
        exact Nat.mul_le_mul (show D+1 ≤ p*q from hc) hpow
      exact (hD4.not_ge (hge.trans hnN)).elim
  obtain ⟨r,s,hrs⟩ := List.length_eq_two.mp htwo
  have hmr : r ∈ k.primeFactorsList := by simp [hrs]
  have hms : s ∈ k.primeFactorsList := by simp [hrs]
  have hr := Nat.prime_of_mem_primeFactorsList hmr
  have hs := Nat.prime_of_mem_primeFactorsList hms
  have hrD := above hr (Nat.dvd_of_mem_primeFactorsList hmr)
  have hkrs : r*s = k := by simpa [hrs] using hkprod
  have hle : r ≤ s := by
    have hh := (Nat.primeFactorsList_sorted k).pairwise
    rw [hrs] at hh
    exact (List.pairwise_cons.mp hh).1 s (by simp)
  have hne : r ≠ s := by
    rintro rfl
    apply noSq r (hcut.trans (hpq.trans (hqD.trans_lt hrD)))
    rw [hnk,← hkrs,pow_two]
    exact dvd_mul_left .. 
  exact ⟨r,s,hr,hs,hrD,lt_of_le_of_ne hle hne,by simpa only [hkrs] using hnk,
    by simpa only [hkrs] using hweight⟩

#print axioms blue_two_visible_residual_four

/-- Offsets for which the first form is prime and the reflected cofactor
has two prime factors above y. The anchor cofactor k itself may be composite. -/
noncomputable def fourPrimeOffsets (a b w k s H y : ℕ) : Finset ℕ := by
  classical
  exact (Ico s (s+H)).filter fun j =>
    (w+b*j).Prime ∧ y < w+b*j ∧
      ∃ r l : ℕ, r.Prime ∧ l.Prime ∧ y < r ∧ y < l ∧ k-a*j=r*l

open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337

/-- A finite analytic upper bound on the four-factor population along a
line anchored at a genuine Blue row. No primality assumption on k is used. -/
theorem blue_four_prime_offsets_upper {N p q k : ℕ} {t : Triple}
    (ht : t ∈ switchBox N (blueCut N)) (hp : p.Prime) (hq : q.Prime)
    (hpD : p ≤ reverseLevel N) (hqD : q ≤ reverseLevel N)
    (hnk : reflected N t = p*q*k) (he : Even N) (s H y z : ℕ) (hz : 1 ≤ z)
    (hwin : ∀ j ∈ Ico s (s+H), (t.1*t.2.1)*j ≤ k) :
    let a := t.1*t.2.1
    let b := p*q
    ((fourPrimeOffsets a b t.2.2 k s H y).card:ℝ) ≤
      (H:ℝ)/GoldbachSelberg.denominator (a*b*N) (primorial y) z +
        (z:ℝ)^2*(1+Real.log (z:ℝ))^4 := by
  classical
  let a := t.1*t.2.1
  let b := p*q
  let P := primorial y
  obtain ⟨hline,hab,hcop⟩ := reflected_multiplier_line ht hp hq hpD hqD hnk
  refine le_trans ?_ (primitive_rough_line_upper hline hab hcop he s H y z hz hwin)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨hj,hw,hyw,r,l,hr,hl,hyr,hyl,hk⟩ := mem_filter.mp hj
  have cop {d : ℕ} (hd : d.Prime) (hyd : y < d) : P.Coprime d := by
    apply (hd.coprime_iff_not_dvd.mpr ?_).symm
    intro hdiv
    have hm : d ∈ (primorial y).primeFactors := Nat.mem_primeFactors.mpr ⟨hd,hdiv,primorial_ne_zero y⟩
    rw [primeFactors_primorial] at hm
    exact hyd.not_ge (Nat.mem_primesLE.mp hm).1
  apply mem_filter.mpr ⟨hj,?_⟩
  change P.Coprime ((t.2.2+b*j)*(k-a*j))
  rw [show k-a*j=r*l from hk]
  exact (cop hw hyw).mul_right ((cop hr hyr).mul_right (cop hl hyl))

#print axioms blue_four_prime_offsets_upper

/-- Parameters of the local sieve can be taken below the official quarter
level for every N ≥ H. -/
theorem blue_sieve_scales :
    ∀ᶠ H : ℕ in atTop, ∀ N ≥ H, ∃ y : ℕ, 2 ≤ y ∧ y ≤ reverseLevel N ∧
      Real.log (H:ℝ) ≤ 32*Real.log ((y:ℝ)+1) ∧
      (((y^8:ℕ):ℝ)^2*(1+Real.log ((y^8:ℕ):ℝ))^4+2*(y:ℝ))*(Real.log (H:ℝ))^2 ≤ 18*(H:ℝ) := by
  have hlogt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [CentralSelberg.scales,hlogt.eventually_ge_atTop 5,
    eventually_ge_atTop (1:ℕ)] with H hscale hL hH
  intro N hHN
  obtain ⟨y,hy,hlog,herr⟩ := hscale
  let L := Real.log (H:ℝ)
  let m : ℝ := ((y^8:ℕ):ℝ)^2
  let E := m*(1+Real.log ((y^8:ℕ):ℝ))^4
  change 5 ≤ L at hL
  change (E+2*(y:ℝ))*L^2 ≤ 18*(H:ℝ) at herr
  have h18 : (18:ℝ) ≤ L^2 := by nlinarith only [hL,sq_nonneg (L-5)]
  have hm : 0 ≤ m := sq_nonneg _
  have hfac : (1:ℝ) ≤ (1+Real.log ((y^8:ℕ):ℝ))^4 :=
    one_le_pow₀ (by linarith only [Real.log_natCast_nonneg (y^8)])
  have hme : m ≤ E := le_mul_of_one_le_right hm hfac
  have hme' : m ≤ E+2*(y:ℝ) := by linarith only [hme,Nat.cast_nonneg (α:=ℝ) y]
  have hmH : m ≤ H := by
    have hh := (mul_le_mul hme' h18 (by norm_num) (hm.trans hme')).trans herr
    linarith only [hh]
  have hy16 : y^16 ≤ H := by
    change ((y^8:ℕ):ℝ)^2 ≤ H at hmH
    rw [Nat.cast_pow,← pow_mul] at hmH
    exact_mod_cast hmH
  have hy4 := ((Nat.pow_le_pow_right (by omega : 0<y) (by decide : 4≤16)).trans hy16).trans hHN
  have hyD : y ≤ reverseLevel N := by
    let z := (N:ℝ)^(1/4:ℝ)
    have hz := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) N) (1/4:ℝ)
    have hz4 : z^4 = (N:ℝ) := by
      dsimp only [z]
      rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    apply Nat.le_floor
    by_contra! hh
    have hlt := pow_lt_pow_left₀ hh hz (by decide : 4 ≠ 0)
    exact hlt.not_ge (show (y:ℝ)^4 ≤ z^4 by rw [hz4]; exact_mod_cast hy4)
  exact ⟨y,hy,hyD,hlog,herr⟩

/-- Uniform in the multiplier pair and the starting offset. The roughness
cutoff for both large factors is the official quarter level. -/
theorem blue_four_prime_offsets_log_bound :
    ∀ᶠ H : ℕ in atTop, ∀ {N p q k : ℕ} {t : Triple},
      H ≤ N → t ∈ switchBox N (blueCut N) → p.Prime → q.Prime →
      p ≤ reverseLevel N → q ≤ reverseLevel N → reflected N t = p*q*k →
      Even N → ∀ s : ℕ, (∀ j ∈ Ico s (s+H), (t.1*t.2.1)*j ≤ k) →
      let a := t.1*t.2.1
      let b := p*q
      ((fourPrimeOffsets a b t.2.2 k s H (reverseLevel N)).card:ℝ)*(Real.log (H:ℝ))^2 ≤
        4114*(H:ℝ)*CentralSelberg.singular (a*b*N) := by
  classical
  filter_upwards [blue_sieve_scales,eventually_ge_atTop (1:ℕ)] with H hscale hH
  intro N p q k t hHN ht hp hq hpD hqD hnk he s hwin
  obtain ⟨y,hy,hyD,hlog,herr⟩ := hscale N hHN
  let L := Real.log (H:ℝ)
  let E := ((y^8:ℕ):ℝ)^2*(1+Real.log ((y^8:ℕ):ℝ))^4
  change (E+2*(y:ℝ))*L^2 ≤ 18*(H:ℝ) at herr
  let a := t.1*t.2.1
  let b := p*q
  let u := a*b*N
  let Z := GoldbachSelberg.denominator u (primorial y) (y^8)
  let A := fourPrimeOffsets a b t.2.2 k s H (reverseLevel N)
  have hsub : A ⊆ fourPrimeOffsets a b t.2.2 k s H y := by
    intro j hj
    obtain ⟨hj,hw,hDw,r,l,hr,hl,hDr,hDl,hk⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,hw,hyD.trans_lt hDw,r,l,hr,hl,hyD.trans_lt hDr,hyD.trans_lt hDl,hk⟩
  have hz : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  have hcard : (A.card:ℝ) ≤ (H:ℝ)/Z+E := (Nat.cast_le.mpr (card_le_card hsub)).trans
    (blue_four_prime_offsets_upper ht hp hq hpD hqD hnk he s H y (y^8) hz hwin)
  obtain ⟨hpr,_,_,_,_,_,_⟩ := mem_filter.mp ht
  obtain ⟨hu,hvw⟩ := mem_product.mp hpr
  obtain ⟨hv,_⟩ := mem_product.mp hvw
  have ha := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
  have hu' : 0 < u := Nat.mul_pos (Nat.mul_pos ha (Nat.mul_pos hp.pos hq.pos)) (hH.trans hHN)
  have he' : 2 ∣ u := (even_iff_two_dvd.mp he).trans (dvd_mul_left ..)
  have hmain := primitive_line_main_term_bound he' hu' hy hlog
  change ((H:ℝ)/Z)*L^2 ≤ 4096*(H:ℝ)*CentralSelberg.singular u at hmain
  change (A.card:ℝ)*L^2 ≤ 4114*(H:ℝ)*CentralSelberg.singular u
  have hE := (mul_le_mul_of_nonneg_right
    (show E ≤ E+2*(y:ℝ) by linarith only [Nat.cast_nonneg (α:=ℝ) y]) (sq_nonneg L)).trans herr
  linarith only [mul_le_mul_of_nonneg_right hcard (sq_nonneg L),hmain,hE,
    mul_le_mul_of_nonneg_left (CentralSelberg.singular_one_le u) (Nat.cast_nonneg (α:=ℝ) H)]

#print axioms blue_four_prime_offsets_log_bound

end RoughFifthSwitch
