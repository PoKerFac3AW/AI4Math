import RoughFifthBlueThreeVisible
import RoughFifthBlueVisibleCounts

open Finset Filter
namespace RoughFifthSwitch

/-- Three visible primes with all pairs below the sieve level and their
triple above the level. The residual factor may have any factorization. -/
noncomputable def threeVisibleNegativeRows (N : ℕ) (S : Finset Triple) : Finset Triple := by
  classical
  let D := reverseLevel N
  exact S.filter fun t => ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
    q*r ≤ D ∧ D < p*q*r ∧ smallPrimeProduct (reflected N t) D = p*q*r

/-- Quantify the negative mass from the central window and the two largest
visible primes. This keeps the explicit endpoint loss from log(N/n). -/
theorem blue_three_visible_negative_weight {N : ℕ} {S : Finset Triple}
    (hS : S ⊆ switchBox N (blueCut N)) {t : Triple} (ht : t ∈ threeVisibleNegativeRows N S) :
    let n := reflected N t
    (8*reverseTailRow n (reverseLevel N)+5)*Real.log (n:ℝ) ≤ 3*Real.log 3 := by
  classical
  obtain ⟨htS,p,q,r,hp,hq,hr,hpq,hqr,hpair,htriple,hrad⟩ := mem_filter.mp ht
  let D := reverseLevel N
  let n := reflected N t
  change q*r ≤ D at hpair
  have hcentral := (mem_filter.mp (hS htS)).2.2.2.2.2.2
  change 3*(t.1*t.2.1)*t.2.2 < 2*N at hcentral
  have hNn : N < 3*n := by
    have : 3*product t < 2*N := by simpa only [product,mul_assoc] using hcentral
    dsimp only [n,reflected]; omega
  have hn : 0 < n := by omega
  have hN : 0 < N := hn.trans_le (Nat.sub_le ..)
  have hd : p*q*r ∣ n := by
    rw [← hrad]
    exact visible_product_dvd n D
  obtain ⟨k,hk⟩ := hd
  have hk0 := Nat.pos_of_mul_pos_left (hk ▸ hn)
  have hrD := (Nat.le_mul_of_pos_left r hq.pos).trans hpair
  have hw := reverse_tail_three_visible_formula hp hq hr hpq hqr hrD hk0 hk hrad
  have hpr := (Nat.mul_le_mul_right r hpq.le).trans hpair
  have hpqr := (Nat.mul_le_mul_left p hqr.le).trans hpr
  rw [ite_eq_right (not_lt.mpr hpqr),ite_eq_right (not_lt.mpr hpr),ite_eq_right (not_lt.mpr hpair),
    ite_eq_left htriple] at hw
  simp only [zero_add,zero_sub] at hw
  let R := p*q*r
  have hR : 0 < R := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hlog : Real.log (n:ℝ) = Real.log (R:ℝ)+Real.log (k:ℝ) := by
    rw [hk,Nat.cast_mul,Real.log_mul (by exact_mod_cast hR.ne') (by exact_mod_cast hk0.ne')]
  have hfact : Real.log (R:ℝ) = Real.log (p:ℝ)+Real.log ((q*r:ℕ):ℝ) := by
    dsimp only [R]
    rw [Nat.mul_assoc,Nat.cast_mul,Real.log_mul (by exact_mod_cast hp.ne_zero)
      (by exact_mod_cast (Nat.mul_pos hq.pos hr.pos).ne')]
  have hpsq : p^2 ≤ D := (show p^2 ≤ q*r by
    simpa only [pow_two] using Nat.mul_le_mul hpq.le (hpq.trans hqr).le).trans hpair
  have hplog := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos : (0:ℝ)<p) 2)
    (show (p:ℝ)^2 ≤ D by exact_mod_cast hpsq)
  rw [Real.log_pow] at hplog
  norm_num only [Nat.cast_ofNat] at hplog
  have hqrlog := Real.log_le_log (by exact_mod_cast Nat.mul_pos hq.pos hr.pos : (0:ℝ)<(q*r:ℕ))
    (show ((q*r:ℕ):ℝ) ≤ D by exact_mod_cast hpair)
  have hDp := (Nat.mul_pos hq.pos hr.pos).trans_le hpair
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hDlog := Real.log_le_log (by exact_mod_cast hDp : (0:ℝ)<D)
    (Nat.floor_le (Real.rpow_nonneg hNpos.le (1/4:ℝ)) : (D:ℝ) ≤ (N:ℝ)^(1/4:ℝ))
  rw [Real.log_rpow hNpos] at hDlog
  have hcentralLog := Real.log_le_log hNpos (show (N:ℝ) ≤ 3*(n:ℝ) by exact_mod_cast hNn.le)
  rw [Real.log_mul (by norm_num) (by exact_mod_cast hn.ne')] at hcentralLog
  change reverseTailRow n D * Real.log (n:ℝ) = -Real.log (k:ℝ) at hw
  dsimp only
  change (8*reverseTailRow n D + 5)*Real.log (n:ℝ) ≤ 3*Real.log 3
  nlinarith only [hw,hlog,hfact,hplog,hqrlog,hDlog,hcentralLog]

theorem blue_three_visible_negative_credit {N : ℕ} (hN : 3^16 ≤ N)
    {S : Finset Triple} (hS : S ⊆ switchBox N (blueCut N)) :
    (∑ t ∈ threeVisibleNegativeRows N S, reverseTailRow (reflected N t) (reverseLevel N)) ≤
      -(3/5:ℝ)*((threeVisibleNegativeRows N S).card:ℝ) := by
  classical
  have hrow (t) (ht : t ∈ threeVisibleNegativeRows N S) :
      reverseTailRow (reflected N t) (reverseLevel N) ≤ -(3/5:ℝ) := by
    let n := reflected N t
    have hupper := blue_three_visible_negative_weight hS ht
    have hc := (mem_filter.mp (hS (mem_filter.mp ht).1)).2.2.2.2.2.2
    have hcentral : 3*product t < 2*N := by simpa only [product,mul_assoc] using hc
    have hn : 3^15 ≤ n := by dsimp [n,reflected]; omega
    have hl := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<3) 15)
      (show (3:ℝ)^15 ≤ n by exact_mod_cast hn)
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    have hlpos := Real.log_pos (show (1:ℝ)<n by exact_mod_cast (show 1<n by omega))
    apply le_of_mul_le_mul_right _ hlpos
    change (8*reverseTailRow n (reverseLevel N)+5)*Real.log (n:ℝ) ≤ _ at hupper
    change reverseTailRow n (reverseLevel N)*Real.log (n:ℝ) ≤ _ 
    nlinarith only [hl,hupper]
  have h := sum_le_sum hrow
  simpa only [sum_const,nsmul_eq_mul,mul_comm (-(3/5:ℝ))] using h

/-- Subtract the two disjoint negative populations from the counted positive
mass. Only the third population is replaced by a one-sided bound. -/
theorem visible_balance_le_with_three_credit {N : ℕ} (hN : 3^16 ≤ N) {S : Finset Triple}
    (hS : S ⊆ switchBox N (blueCut N)) :
    let U := S \ twoVisibleCrossings N S
    let V := roughNegativeRows N U
    let T := threeVisibleNegativeRows N (U \ V)
    visibleCountBalance N S ≤ twoVisibleCountMass N S-(V.card:ℝ)-(3/5:ℝ)*(T.card:ℝ) +
      ∑ t ∈ (U \ V) \ T, reverseTailRow (reflected N t) (reverseLevel N) := by
  classical
  let U := S \ twoVisibleCrossings N S
  let V := roughNegativeRows N U
  let T := threeVisibleNegativeRows N (U \ V)
  let F := fun t => reverseTailRow (reflected N t) (reverseLevel N)
  have he : (∑ t ∈ (U \ V) \ T,F t) + ∑ t ∈ T,F t = ∑ t ∈ U \ V,F t := sum_sdiff (filter_subset ..)
  have hc := blue_three_visible_negative_credit hN (show U \ V ⊆ switchBox N (blueCut N) from
    sdiff_subset.trans (sdiff_subset.trans hS))
  change (∑ t ∈ T,F t) ≤ -(3/5:ℝ)*(T.card:ℝ) at hc
  change twoVisibleCountMass N S-(V.card:ℝ)+(∑ t ∈ U \ V,F t) ≤
    twoVisibleCountMass N S-(V.card:ℝ)-(3/5:ℝ)*(T.card:ℝ)+∑ t ∈ (U \ V) \ T,F t
  linarith only [he,hc]

#print axioms blue_three_visible_negative_weight
#print axioms blue_three_visible_negative_credit
#print axioms visible_balance_le_with_three_credit

/-- A formula for every remaining reflected row using moduli d no larger
than D. On overflow, p is the actual least prime divisor of n. -/
noncomputable def pairedReflectionWeight (n D : ℕ) : ℝ :=
  let R := smallPrimeProduct n D
  let p := n.minFac
  if D < R then
    -(∑ d ∈ (Icc 1 D).filter (fun d => d ∣ n ∧ ¬ p ∣ d),
      (ArithmeticFunction.moebius d:ℝ) *
        (if p*d ≤ D then Real.log (p:ℝ) else Real.log ((n/d:ℕ):ℝ)) / Real.log (n:ℝ))
  else
    normalizedMangoldt n -
      ((if R=1 then Real.log (n:ℝ) else 0) + (if R.Prime then Real.log (R:ℝ) else 0)) /
        Real.log (n:ℝ)

theorem reverse_tail_eq_paired_reflection {n D : ℕ} (hn : 1 < n) (hD : 1 ≤ D) :
    reverseTailRow n D = pairedReflectionWeight n D := by
  classical
  let R := smallPrimeProduct n D
  unfold pairedReflectionWeight
  by_cases h : D < R
  · rw [ite_eq_left h]
    have hp := Nat.minFac_prime hn.ne'
    have hpD : n.minFac ≤ D := by
      by_contra! hbig
      have hR := (smallPrimeProduct_eq_one_iff hn).mpr hbig
      exact (hD.trans_lt h).ne' hR
    have hm : n.minFac ∈ n.primeFactors.filter (· ≤ D) := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd _,(Nat.zero_lt_one.trans hn).ne'⟩,hpD⟩
    exact visible_prime_paired_interval hn hD h hp (dvd_prod_of_mem id hm)
  · rw [ite_eq_right h]
    have hrow := long_divisor_row_identity (Y:=D) hn
    have hempty : R.divisors.filter (D < ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hd,hh⟩ := mem_filter.mp hd
      exact h (hh.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
        (Nat.dvd_of_mem_divisors hd)))
    dsimp only at hrow
    rw [visibleRadical_mangoldt,hempty,sum_empty,add_zero] at hrow
    exact hrow

/-- The official balance now has actual multiplier counts and an explicit
short-divisor sum on its complement. This equality makes no approximation
on any row of the complement, including rows with four or more visible primes. -/
theorem blue_frozen_iff_paired_count_balance :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      let S := afterSmallTwoVisible N
      let U := S \ twoVisibleCrossings N S
      let V := roughNegativeRows N U
      twoVisibleCountMass N S - (V.card:ℝ) +
        ∑ t ∈ U \ V, pairedReflectionWeight (reflected N t) (reverseLevel N)
          ≤ ε*((roughWindow N).card:ℝ) := by
  classical
  apply blue_frozen_iff_visible_count_balance.trans
  let S := afterSmallTwoVisible
  let U := fun N => S N \ twoVisibleCrossings N (S N)
  let V := fun N => roughNegativeRows N (U N)
  have hEq (N : ℕ) (hN : 4 ≤ N) :
      visibleCountBalance N (S N) = twoVisibleCountMass N (S N) - ((V N).card:ℝ) +
        ∑ t ∈ U N \ V N, pairedReflectionWeight (reflected N t) (reverseLevel N) := by
    have hS : S N ⊆ switchBox N (blueCut N) :=
      sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset)))
    have hD : 1 ≤ reverseLevel N := Nat.le_floor (by
      simpa only [Nat.cast_one] using Real.one_le_rpow
        (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num : (0:ℝ) ≤ 1/4))
    change twoVisibleCountMass N (S N) - ((V N).card:ℝ) +
      (∑ t ∈ U N \ V N, reverseTailRow (reflected N t) (reverseLevel N)) = _
    apply congrArg (fun x => twoVisibleCountMass N (S N)-((V N).card:ℝ)+x)
    apply sum_congr rfl
    intro t ht
    have hbox := hS ((sdiff_subset.trans sdiff_subset) ht)
    have hcent : 3*product t < 2*N := by
      simpa only [product,mul_assoc] using (mem_filter.mp hbox).2.2.2.2.2.2
    exact reverse_tail_eq_paired_reflection (by unfold reflected; omega) hD
  constructor
  · intro h ε hε
    filter_upwards [h ε hε,eventually_ge_atTop (4:ℕ)] with N hb hN he
    exact (hEq N hN).ge.trans (hb he)
  · intro h ε hε
    filter_upwards [h ε hε,eventually_ge_atTop (4:ℕ)] with N hb hN he
    rw [hEq N hN]
    exact hb he

#print axioms reverse_tail_eq_paired_reflection
#print axioms blue_frozen_iff_paired_count_balance

/-- Sum over a fixed prime progression before bounding. For every column
the original reflections satisfy the single congruence pq' ∣ n, where
q'=d is a short modulus coprime to p. The column retains its Möbius sign. -/
theorem blue_fixed_prime_progression_columns {N p : ℕ} (hN : 4 ≤ N) (hp : p.Prime)
    (hpD : p ≤ reverseLevel N) (S : Finset Triple) (hS : S ⊆ switchBox N (blueCut N)) :
    let D := reverseLevel N
    let U := S.filter (fun t => p ∣ reflected N t)
    let L := fun n d : ℕ => (if p*d ≤ D then Real.log (p:ℝ) else Real.log ((n/d:ℕ):ℝ)) /
      Real.log (n:ℝ)
    (∑ t ∈ U, reverseTailRow (reflected N t) D) =
      (∑ t ∈ U, normalizedMangoldt (reflected N t)) -
      ∑ d ∈ (Icc 1 D).filter (fun d => ¬ p ∣ d), (ArithmeticFunction.moebius d:ℝ) *
        ∑ t ∈ S.filter (fun t => p*d ∣ reflected N t), L (reflected N t) d := by
  classical
  let D := reverseLevel N
  let U := S.filter (fun t => p ∣ reflected N t)
  let I := (Icc 1 D).filter (fun d => ¬p ∣ d)
  let L := fun n d : ℕ => (if p*d ≤ D then Real.log (p:ℝ) else Real.log ((n/d:ℕ):ℝ)) /
    Real.log (n:ℝ)
  let M := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)
  have hrow (t) (ht : t ∈ U) :
      reverseTailRow (reflected N t) D = normalizedMangoldt (reflected N t) -
        ∑ d ∈ I, if d ∣ reflected N t then M d*L (reflected N t) d else 0 := by
    obtain ⟨ht,hpn⟩ := mem_filter.mp ht
    have hcent : 3*product t < 2*N := by
      simpa only [product,mul_assoc] using (mem_filter.mp (hS ht)).2.2.2.2.2.2
    have hn : 1 < reflected N t := by unfold reflected; omega
    have hsel : (Icc 1 D).filter (fun d => d ∣ reflected N t ∧ ¬p ∣ d) =
        I.filter (fun d => d ∣ reflected N t) := by ext d; simp [I,and_comm,and_left_comm,and_assoc]
    rw [reverseTailRow,fixed_prime_tail_interval hn hp hpD hpn,hsel,sum_filter]
    simp only [M,L,D,mul_div_assoc]
  have hcol (d) (hd : d ∈ I) :
      (∑ t ∈ U, if d ∣ reflected N t then M d*L (reflected N t) d else 0) =
        M d * ∑ t ∈ S.filter (fun t => p*d ∣ reflected N t), L (reflected N t) d := by
    have hcop := hp.coprime_iff_not_dvd.mpr (mem_filter.mp hd).2
    have he : U.filter (fun t => d ∣ reflected N t) = S.filter (fun t => p*d ∣ reflected N t) := by
      ext t
      simp only [U,mem_filter,and_assoc]
      exact and_congr_right fun _ => ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,
        fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩⟩
    rw [← sum_filter,he,mul_sum]
  change (∑ t ∈ U, reverseTailRow (reflected N t) D) =
    (∑ t ∈ U, normalizedMangoldt (reflected N t)) -
    ∑ d ∈ I,M d * ∑ t ∈ S.filter (fun t => p*d ∣ reflected N t), L (reflected N t) d
  rw [sum_congr rfl hrow,sum_sub_distrib,sum_comm (s:=U) (t:=I)]
  exact congrArg (fun x => (∑ t ∈ U, normalizedMangoldt (reflected N t)) - x) (sum_congr rfl hcol)

#print axioms blue_fixed_prime_progression_columns

/-- Absolute prefix errors for the actual column moduli p*d. The bound is
uniform for each p up to N^(1/100), at the full official divisor cutoff. -/
theorem blue_fixed_prime_column_bv (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^(1/100:ℝ) →
      ∀ T : ℕ × ℕ → ℕ,
      (∀ uv ∈ switchPairs N (blueCut N), N/(3*(uv.1*uv.2)) ≤ T uv ∧ uv.1*uv.2*T uv ≤ N) →
      (∑ uv ∈ switchPairs N (blueCut N),
        let a := uv.1*uv.2
        ∑ d ∈ (Icc 1 (reverseLevel N)).filter (fun d => ¬p ∣ d ∧ (a*N).Coprime (p*d)),
          |reversePrefixError N a (p*d) (T uv)|) ≤ ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  classical
  filter_upwards [blue_reverse_bv_thirteen_fiftieths ε hε,eventually_ge_atTop (1:ℕ)]
    with N hBV hN p hp hpN T hT
  let D := reverseLevel N
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hD : (D:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := Nat.floor_le (Real.rpow_nonneg hn.le _)
  have hlevel : ((p*D:ℕ):ℝ) ≤ (N:ℝ)^(13/50:ℝ) := calc
    _ = (p:ℝ)*(D:ℝ) := Nat.cast_mul ..
    _ ≤ (N:ℝ)^(1/100:ℝ)*(N:ℝ)^(1/4:ℝ) :=
      mul_le_mul hpN hD (Nat.cast_nonneg _) (Real.rpow_nonneg hn.le _)
    _ = _ := by rw [← Real.rpow_add hn]; norm_num
  refine le_trans ?_ (hBV (p*D) T hlevel hT)
  apply sum_le_sum
  intro uv _
  let a := uv.1*uv.2
  let I := (Icc 1 D).filter (fun d => ¬p ∣ d ∧ (a*N).Coprime (p*d))
  let J := (Icc 1 (p*D)).filter (fun m => (a*N).Coprime m)
  let e := fun m => |reversePrefixError N a m (T uv)|
  have hsub : I.image (fun d => p*d) ⊆ J := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨hd,_,hc⟩ := mem_filter.mp hd
    obtain ⟨hd1,hdD⟩ := mem_Icc.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hd1,Nat.mul_le_mul_left p hdD⟩,hc⟩
  change (∑ d ∈ I,e (p*d)) ≤ ∑ m ∈ J,e m
  calc
    _ = ∑ m ∈ I.image (fun d => p*d),e m := (sum_image (fun d _ f _ h =>
      Nat.eq_of_mul_eq_mul_left hp.pos h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => abs_nonneg _)

#print axioms blue_fixed_prime_column_bv

/-- Sum the absolute column errors over all small p at once. At a common
row endpoint, each repeated modulus m=p*d is counted at most omega(m) times. -/
theorem blue_joint_small_prime_column_bv (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ Y : ℕ, (Y:ℝ) ≤ (N:ℝ)^(1/100:ℝ) →
      ∀ T : ℕ × ℕ → ℕ,
      (∀ uv ∈ switchPairs N (blueCut N), N/(3*(uv.1*uv.2)) ≤ T uv ∧ uv.1*uv.2*T uv ≤ N) →
      (∑ uv ∈ switchPairs N (blueCut N), ∑ p ∈ Nat.primesLE Y,
        let a := uv.1*uv.2
        ∑ d ∈ (Icc 1 (reverseLevel N)).filter (fun d => ¬p ∣ d ∧ (a*N).Coprime (p*d)),
          |reversePrefixError N a (p*d) (T uv)|) ≤ ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  classical
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [blue_reverse_bv_log_weighted (ε*Real.log 2) (mul_pos hε h2),
    eventually_ge_atTop (1:ℕ)] with N hb hN Y hY T hT
  let D := reverseLevel N
  let M := Y*D
  let P := Nat.primesLE Y
  let L := Real.log (N:ℝ)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hM : (M:ℝ) ≤ (N:ℝ)^(13/50:ℝ) := calc
    _ = (Y:ℝ)*(D:ℝ) := Nat.cast_mul ..
    _ ≤ (N:ℝ)^(1/100:ℝ)*(N:ℝ)^(1/4:ℝ) := mul_le_mul hY
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hn)]; norm_num
  have hMN : M ≤ N := by
    exact_mod_cast (hM.trans (Real.rpow_le_self_of_one_le hn (by norm_num : (13/50:ℝ) ≤ 1)))
  have hmult (m : ℕ) (hm : m ∈ Icc 1 M) : ((P.filter (· ∣ m)).card:ℝ) ≤ L/Real.log 2 := by
    have hm0 := (mem_Icc.mp hm).1
    have hsub : P.filter (· ∣ m) ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp,hd,by omega⟩
    have hpow : 2^m.primeFactors.card ≤ m := calc
      _ = ∏ _ ∈ m.primeFactors,(2:ℕ) := (prod_const _).symm
      _ ≤ ∏ p ∈ m.primeFactors,p := prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ m := Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m)
    have hlog := Real.log_le_log (by positivity : (0:ℝ)<2^m.primeFactors.card)
      (show (2:ℝ)^m.primeFactors.card ≤ N by exact_mod_cast hpow.trans ((mem_Icc.mp hm).2.trans hMN))
    rw [Real.log_pow] at hlog
    exact (show ((P.filter (· ∣ m)).card:ℝ) ≤ m.primeFactors.card by exact_mod_cast card_le_card hsub).trans
      ((le_div_iff₀ h2).mpr hlog)
  let J := fun a => (Icc 1 M).filter (fun m => (a*N).Coprime m)
  let I := fun a p => (Icc 1 D).filter (fun d => ¬p ∣ d ∧ (a*N).Coprime (p*d))
  let E := fun (uv : ℕ × ℕ) m => |reversePrefixError N (uv.1*uv.2) m (T uv)|
  have hrow (uv : ℕ × ℕ) :
      (∑ p ∈ P,∑ d ∈ I (uv.1*uv.2) p,E uv (p*d)) ≤
        (∑ m ∈ J (uv.1*uv.2),E uv m)*(L/Real.log 2) := by
    let a := uv.1*uv.2
    have hcol (p : ℕ) (hp : p ∈ P) : (∑ d ∈ I a p,E uv (p*d)) ≤
        ∑ m ∈ (J a).filter (p ∣ ·), E uv m := by
      obtain ⟨hpY,hpp⟩ := Nat.mem_primesLE.mp hp
      have hsub : (I a p).image (fun d => p*d) ⊆ (J a).filter (p ∣ ·) := by
        intro m hm
        obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
        obtain ⟨hd,_,hc⟩ := mem_filter.mp hd
        obtain ⟨hd1,hdD⟩ := mem_Icc.mp hd
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hpp.pos hd1,
          Nat.mul_le_mul hpY hdD⟩,hc⟩,dvd_mul_right ..⟩
      calc
        _ = ∑ m ∈ (I a p).image (fun d => p*d), E uv m :=
          (sum_image (fun d _ f _ h => Nat.eq_of_mul_eq_mul_left hpp.pos h)).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => abs_nonneg _)
    refine (sum_le_sum hcol).trans ?_
    simp_rw [sum_filter]
    rw [sum_comm (s:=P) (t:=J a),sum_mul]
    apply sum_le_sum
    intro m hm
    have heq : (∑ p ∈ P, if p ∣ m then E uv m else 0) = ((P.filter (· ∣ m)).card:ℝ)*E uv m := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    rw [heq,mul_comm (E uv m)]
    exact mul_le_mul_of_nonneg_right (hmult m (mem_filter.mp hm).1) (abs_nonneg _)
  have hfull := hb M T hM hT
  let S := switchPairs N (blueCut N)
  change (∑ uv ∈ S, ∑ m ∈ J (uv.1*uv.2),E uv m)*L ≤ (ε*Real.log 2)*((N:ℝ)/L^2) at hfull
  change (∑ uv ∈ S,∑ p ∈ P,∑ d ∈ I (uv.1*uv.2) p,E uv (p*d)) ≤ ε*((N:ℝ)/L^2)
  refine (sum_le_sum (fun uv _ => hrow uv)).trans ?_
  rw [← sum_mul,← mul_div_assoc]
  exact (div_le_iff₀ h2).mpr (hfull.trans_eq (by ring))

#print axioms blue_joint_small_prime_column_bv

end RoughFifthSwitch
