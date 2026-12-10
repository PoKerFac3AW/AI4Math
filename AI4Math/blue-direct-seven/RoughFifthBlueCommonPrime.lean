import RoughFifthBlueVisibleCounts

open Finset Filter

namespace RoughFifthSwitch

noncomputable def afterCloseTwoVisible (N : ℕ) : Finset Triple :=
  let S := afterSmallTwoVisible N
  S \ closeTwoVisibleRows N S

private theorem remaining_box (N : ℕ) :
    afterCloseTwoVisible N ⊆ switchBox N (blueCut N) \ largeSquareBox N (logSquareCut N) :=
  sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset)))

private theorem central {N : ℕ} {t : Triple} (ht : t ∈ afterCloseTwoVisible N) :
    N < 3 * reflected N t ∧ 3 * reflected N t < 2*N := by
  classical
  obtain ⟨_,_,_,_,_,hlo,hhi⟩ := mem_filter.mp (mem_sdiff.mp (remaining_box N ht)).1
  have h₁ : N < 3*product t := by simpa only [product,Nat.mul_assoc] using hlo
  have h₂ : 3*product t < 2*N := by simpa only [product,Nat.mul_assoc] using hhi
  unfold reflected
  omega

private theorem level_grows : Tendsto reverseLevel atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))

/-- Beyond a single eventual threshold, a survivor of the small-p cut is
already beyond the range where repeated prime factors are allowed. -/
theorem blue_square_cut_le_small_prime_limit :
    ∀ᶠ N : ℕ in atTop, logSquareCut N ≤ smallPrimeLimit (reverseLevel N) ∧
      logSquareCut N ≤ reverseLevel N := by
  let K : ℝ := (Nat.factorial 20:ℝ)*(2*8^9)
  have hg := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp level_grows)
  filter_upwards [hg.eventually_ge_atTop K, hg.eventually_ge_atTop 4,
    level_grows.eventually_ge_atTop 2, eventually_ge_atTop (2:ℕ)] with N hK hL hD hN
  let D := reverseLevel N
  let L := Real.log (D:ℝ)
  let s := Real.sqrt L
  have hLp : 4 ≤ L := hL
  have hDp : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hroot := Nat.lt_floor_add_one ((N:ℝ)^(1/4:ℝ))
  change (N:ℝ)^(1/4:ℝ) < (D:ℝ)+1 at hroot
  have hpow := pow_lt_pow_left₀ hroot (Real.rpow_nonneg hNp.le _) (by decide : 4 ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le] at hpow
  norm_num at hpow
  have h2D : (D:ℝ)+1 ≤ 2*(D:ℝ) := by
    have : (2:ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hlogN := Real.log_le_log hNp (hpow.le.trans (pow_le_pow_left₀ (by positivity) h2D 4))
  rw [Real.log_pow,Real.log_mul (by norm_num) hDp.ne'] at hlogN
  norm_num only [Nat.cast_ofNat] at hlogN
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤D by exact_mod_cast hD)
  have hlN : Real.log (N:ℝ) ≤ 8*L := by dsimp [L]; linarith only [hlogN,h2]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsL : s^2 = L := Real.sq_sqrt (Real.log_natCast_nonneg _)
  have hs20 : s^20 = L^10 := by rw [← hsL]; ring
  have hxp := Real.pow_div_factorial_le_exp s hs0 20
  rw [hs20] at hxp
  have hfac : (0:ℝ)<Nat.factorial 20 := by exact_mod_cast Nat.factorial_pos 20
  have hbig : 2*(8*L)^9 ≤ Real.exp s := le_trans ((le_div_iff₀ hfac).mpr (calc
    _ = K * L^9 := by dsimp [K]; ring
    _ ≤ L * L^9 := mul_le_mul_of_nonneg_right hK (pow_nonneg (Real.log_natCast_nonneg _) _)
    _ = L^10 := by ring)) hxp
  have hone : 1 ≤ (8*L)^9 := one_le_pow₀ (by linarith only [hLp])
  have hexp : (⌈(Real.log (N:ℝ))^9⌉₊:ℝ) ≤ Real.exp s := by
    have hceil := Nat.ceil_le_floor_add_one ((Real.log (N:ℝ))^9)
    have hceil' : (⌈(Real.log (N:ℝ))^9⌉₊:ℝ) ≤ (⌊(Real.log (N:ℝ))^9⌋₊:ℝ)+1 := by exact_mod_cast hceil
    have hfl := Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg N) 9)
    have hpowN := pow_le_pow_left₀ (Real.log_natCast_nonneg N) hlN 9
    linarith only [hceil',hfl,hpowN,hone,hbig]
  have hB : logSquareCut N ≤ smallPrimeLimit D := Nat.le_floor hexp
  have hsL' : s ≤ L := by nlinarith only [hsL,hs0,hLp,sq_nonneg (s-1)]
  have hBD : smallPrimeLimit D ≤ D := by
    have h := (Nat.floor_le (Real.exp_pos s).le).trans (Real.exp_le_exp.mpr hsL')
    rw [show Real.exp L=(D:ℝ) from Real.exp_log hDp] at h
    exact_mod_cast h
  exact ⟨hB,hB.trans hBD⟩

private theorem survivor_squarefree {N : ℕ} {t : Triple} (ht : t ∈ afterCloseTwoVisible N)
    (hle : ∀ p : ℕ, p.Prime → p ∣ reflected N t → logSquareCut N < p) :
    Squarefree (reflected N t) := by
  classical
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  obtain ⟨hbox,hs⟩ := mem_sdiff.mp (remaining_box N ht)
  apply hs
  exact mem_filter.mpr ⟨hbox,p,hle p hp ((dvd_mul_right p p).trans hd),by simpa [pow_two] using hd⟩

private theorem crossing_survives {N : ℕ} {t : Triple}
    (ht : t ∈ twoVisibleCrossings N (afterCloseTwoVisible N)) :
    let D := reverseLevel N
    let n := reflected N t
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ D ∧ D < p*q ∧
      smallPrimeLimit D < p ∧ p*smallPrimeLimit D < q ∧ smallPrimeProduct n D=p*q := by
  classical
  obtain ⟨ht,p,q,hp,hq,hpq,hD,hcross,hrad⟩ := mem_filter.mp ht
  have ht' := mem_sdiff.mp ht
  have ht'' := mem_sdiff.mp ht'.1
  refine ⟨p,q,hp,hq,hpq,hD,hcross,?_,?_,hrad⟩
  · exact lt_of_not_ge (fun h => ht''.2 (mem_filter.mpr ⟨ht''.1,p,q,hp,hq,hpq,hD,hcross,h,hrad⟩))
  · exact lt_of_not_ge (fun h => ht'.2 (mem_filter.mpr ⟨ht'.1,p,q,hp,hq,hpq,hD,hcross,h,hrad⟩))

private theorem crossing_squarefree {N : ℕ} {t : Triple}
    (ht : t ∈ twoVisibleCrossings N (afterCloseTwoVisible N))
    (hcut : logSquareCut N ≤ smallPrimeLimit (reverseLevel N)) :
    Squarefree (reflected N t) := by
  classical
  let n := reflected N t
  let D := reverseLevel N
  obtain ⟨p,q,hp,hq,hpq,hqD,_,hBp,_,hrad⟩ := crossing_survives ht
  have htS := (mem_filter.mp ht).1
  have hn : 0 < n := by have h := (central htS).1; change N < 3*n at h; omega
  apply survivor_squarefree htS
  intro r hr hdn
  by_cases hrD : r ≤ D
  · have hm : r ∈ n.primeFactors.filter (· ≤ D) := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hdn,hn.ne'⟩,hrD⟩
    have hd : r ∣ p*q := hrad ▸ dvd_prod_of_mem (fun s : ℕ => s) hm
    rcases hr.dvd_mul.mp hd with hd | hd
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hd]; exact hcut.trans_lt hBp
    · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp hd]; exact hcut.trans_lt (hBp.trans hpq)
  · exact (hcut.trans ((hBp.trans hpq).le.trans hqD)).trans_lt (lt_of_not_ge hrD)

private theorem rough_squarefree {N : ℕ} {S : Finset Triple} (hS : S ⊆ afterCloseTwoVisible N)
    {t : Triple} (ht : t ∈ roughNegativeRows N S) (hcut : logSquareCut N ≤ reverseLevel N) :
    Squarefree (reflected N t) := by
  classical
  obtain ⟨htS,_,hrough,_⟩ := mem_filter.mp ht
  exact survivor_squarefree (hS htS) (fun p hp hd =>
    hcut.trans_lt (hrough.trans_le (Nat.minFac_le_of_dvd hp.two_le hd)))

private theorem large_prime_logs {n N D : ℕ} (hsq : Squarefree n) (hn : 0<n) (hnN : n≤N) :
    (∑ r ∈ ((Nat.primesLE N).filter (D < ·)).filter (· ∣ n), Real.log (r:ℝ)) =
      Real.log ((n / smallPrimeProduct n D : ℕ):ℝ) := by
  let A := n.primeFactors.filter (· ≤ D)
  have hset : ((Nat.primesLE N).filter (D < ·)).filter (· ∣ n) = n.primeFactors \ A := by
    apply Finset.ext
    intro r
    constructor
    · intro h
      obtain ⟨h,hd⟩ := mem_filter.mp h
      obtain ⟨h,hD⟩ := mem_filter.mp h
      exact Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp h).2,hd,hn.ne'⟩,
        fun hA => hD.not_ge (mem_filter.mp hA).2⟩
    · intro h
      obtain ⟨hm,ha⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn hd).trans hnN,hp⟩,
        lt_of_not_ge (fun hle => ha (mem_filter.mpr ⟨hm,hle⟩))⟩,hd⟩
  rw [hset,← Real.log_prod (fun r hr => Nat.cast_ne_zero.mpr
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1).ne_zero),← Nat.cast_prod]
  exact congrArg (fun x : ℕ => Real.log (x:ℝ)) (Nat.prod_primeFactors_sdiff_of_squarefree hsq (filter_subset ..))

#print axioms blue_square_cut_le_small_prime_limit

/-- Both signs use the same incidence condition and the same logarithmic weight. -/
noncomputable def largePrimeColumn (N r : ℕ) (S : Finset Triple) : ℝ :=
  ∑ t ∈ S.filter (fun t => r ∣ reflected N t), Real.log (r:ℝ)/Real.log (reflected N t:ℝ)

private theorem sum_large_prime_columns (N : ℕ) (S : Finset Triple) :
    (∑ r ∈ (Nat.primesLE N).filter (reverseLevel N < ·), largePrimeColumn N r S) =
      ∑ t ∈ S, (∑ r ∈ ((Nat.primesLE N).filter (reverseLevel N < ·)).filter (· ∣ reflected N t),
        Real.log (r:ℝ))/Real.log (reflected N t:ℝ) := by
  let R := (Nat.primesLE N).filter (reverseLevel N < ·)
  change (∑ r ∈ R,largePrimeColumn N r S) =
    ∑ t ∈ S,(∑ r ∈ R.filter (· ∣ reflected N t), Real.log (r:ℝ))/Real.log (reflected N t:ℝ)
  simp only [largePrimeColumn,sum_div,sum_filter]
  rw [sum_comm (t:=S)]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro r _
  split <;> simp_all

/-- The only unfactored part consists of the original rows outside the two
selected populations. The column contrast itself keeps the exact log(n). -/
noncomputable def commonPrimeBalance (N : ℕ) : ℝ :=
  let S := afterCloseTwoVisible N
  let T := twoVisibleCrossings N S
  let U := S \ T
  let V := roughNegativeRows N U
  (∑ r ∈ (Nat.primesLE N).filter (reverseLevel N < ·),
    (largePrimeColumn N r T - largePrimeColumn N r V)) +
    ∑ t ∈ U \ V, reverseTailRow (reflected N t) (reverseLevel N)

theorem blue_common_prime_balance_exact :
    ∀ᶠ N : ℕ in atTop, commonPrimeBalance N =
      ∑ t ∈ afterCloseTwoVisible N, reverseTailRow (reflected N t) (reverseLevel N) := by
  classical
  filter_upwards [blue_square_cut_le_small_prime_limit,level_grows.eventually_ge_atTop 1,
    eventually_ge_atTop (4:ℕ)] with N hcut hD hN
  let S := afterCloseTwoVisible N
  let T := twoVisibleCrossings N S
  let U := S \ T
  let V := roughNegativeRows N U
  let D := reverseLevel N
  let R := (Nat.primesLE N).filter (D < ·)
  let F := fun t => reverseTailRow (reflected N t) D
  have hT : (∑ r ∈ R,largePrimeColumn N r T) = ∑ t ∈ T,F t := by
    rw [sum_large_prime_columns]
    apply sum_congr rfl
    intro t ht
    let n := reflected N t
    obtain ⟨p,q,hp,hq,hpq,hqD,hcross,_,_,hrad⟩ := crossing_survives ht
    have hbox := (mem_filter.mp ht).1
    have hn : 1 < n := by have hc := (central hbox).1; change N < 3*n at hc; omega
    rw [large_prime_logs (crossing_squarefree ht hcut.1) (Nat.zero_lt_one.trans hn) (Nat.sub_le ..),hrad]
    exact (long_divisor_row_two_primes hn hp hq hpq.ne (hpq.le.trans hqD) hqD hcross hrad).symm
  have hV : (∑ r ∈ R,largePrimeColumn N r V) = -(∑ t ∈ V,F t) := by
    rw [sum_large_prime_columns,← sum_neg_distrib]
    apply sum_congr rfl
    intro t ht
    obtain ⟨_,hn,hr,hpow⟩ := mem_filter.mp ht
    have hsq := rough_squarefree (show U ⊆ afterCloseTwoVisible N from sdiff_subset) ht hcut.2
    rw [large_prime_logs hsq (Nat.zero_lt_one.trans hn) (Nat.sub_le ..),
      (smallPrimeProduct_eq_one_iff hn).mpr hr,Nat.div_one,div_self (Real.log_pos (by exact_mod_cast hn)).ne']
    change 1 = -reverseTailRow (reflected N t) D
    rw [rough_non_prime_power_weight hn hD hr hpow,neg_neg]
  have hU : (∑ t ∈ U,F t)+∑ t ∈ T,F t = ∑ t ∈ S,F t := sum_sdiff (filter_subset ..)
  have hrest : (∑ t ∈ U \ V,F t)+∑ t ∈ V,F t = ∑ t ∈ U,F t := sum_sdiff (filter_subset ..)
  change (∑ r ∈ R,(largePrimeColumn N r T-largePrimeColumn N r V)) + (∑ t ∈ U \ V,F t) = ∑ t ∈ S,F t
  rw [sum_sub_distrib,hT,hV]
  linarith only [hU,hrest]

theorem blue_frozen_iff_common_prime_balance :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      commonPrimeBalance N ≤ ε*((roughWindow N).card:ℝ) := by
  apply blue_frozen_iff_after_close_two_visible.trans
  constructor <;> intro h ε hε
  · filter_upwards [h ε hε,blue_common_prime_balance_exact] with N hf heq he
    rw [heq]; exact hf he
  · filter_upwards [h ε hε,blue_common_prime_balance_exact] with N hf heq he
    exact heq.ge.trans (hf he)

#print axioms blue_common_prime_balance_exact
#print axioms blue_frozen_iff_common_prime_balance

/-- For m=(N-uvw)/r up to D², the positive columns have m=pq exactly.
The cofactor cannot contain a further prime without passing D². -/
theorem blue_positive_rough_divisor_data {N r : ℕ} {t : Triple}
    (ht : t ∈ twoVisibleCrossings N (afterCloseTwoVisible N))
    (hr : ∀ p : ℕ, p.Prime → p ≤ reverseLevel N → p.Coprime r) (hdr : r ∣ reflected N t)
    (hcut : logSquareCut N ≤ smallPrimeLimit (reverseLevel N))
    (hsmall : reflected N t / r < (reverseLevel N+1)^2) :
    let D := reverseLevel N
    let m := reflected N t / r
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ D ∧ p*smallPrimeLimit D < q ∧
      D < m ∧ m=p*q ∧ product t+m*r=N ∧ smallPrimeProduct (reflected N t) D=m := by
  classical
  let n := reflected N t
  let m := n/r
  let D := reverseLevel N
  obtain ⟨p,q,hp,hq,hpq,hqD,hcross,_,hfar,hrad⟩ := crossing_survives ht
  have hn0 : 0 < n := by have h := (central (mem_filter.mp ht).1).1; change N < 3*n at h; omega
  have hnr : m*r = n := Nat.div_mul_cancel hdr
  have hm : 0 < m := Nat.pos_of_mul_pos_right (hnr ▸ hn0)
  have hbn : p*q ∣ n := hrad ▸ visible_product_dvd n D
  have hcop : (p*q).Coprime r := Nat.coprime_mul_iff_left.mpr
    ⟨hr p hp (hpq.le.trans hqD),hr q hq hqD⟩
  have hbm : p*q ∣ m := hcop.dvd_of_dvd_mul_right (hnr ▸ hbn)
  obtain ⟨k,hk⟩ := hbm
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hm)
  have hsq := crossing_squarefree ht hcut
  have hk1 : k = 1 := by
    by_contra hne
    let l := k.minFac
    have hl : l.Prime := Nat.minFac_prime hne
    have hlk : l ∣ k := Nat.minFac_dvd k
    have hmn : m ∣ n := hnr ▸ dvd_mul_right m r
    have hln : l ∣ n := hlk.trans ((hk ▸ dvd_mul_left k (p*q)).trans hmn)
    have hDl : D < l := by
      by_contra! hle
      have hmem : l ∈ n.primeFactors.filter (· ≤ D) :=
        mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hl,hln,hn0.ne'⟩,hle⟩
      have hlb : l ∣ p*q := hrad ▸ dvd_prod_of_mem (fun i : ℕ => i) hmem
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq l hl)
        ((show l*l ∣ m from hk ▸ Nat.mul_dvd_mul hlb hlk).trans hmn)
    have hDk := hDl.trans_le (Nat.le_of_dvd hk0 hlk)
    have hgt : (D+1)^2 ≤ m := by
      rw [hk,pow_two]
      exact Nat.mul_le_mul hcross hDk
    exact hsmall.not_ge hgt
  have hmeq : m=p*q := by simpa only [hk1,mul_one] using hk
  have hline : product t+m*r=N := by rw [hnr]; dsimp [n,reflected] at hn0 ⊢; omega
  exact ⟨p,q,hp,hq,hpq,hqD,hfar,hcross.trans_eq hmeq.symm,hmeq,hline,hrad.trans hmeq.symm⟩

private theorem positive_small_cofactor_data {N r : ℕ} {t : Triple}
    (ht : t ∈ twoVisibleCrossings N (afterCloseTwoVisible N)) (hr : r.Prime)
    (hDr : reverseLevel N < r) (hdr : r ∣ reflected N t)
    (hcut : logSquareCut N ≤ smallPrimeLimit (reverseLevel N))
    (hsmall : reflected N t / r ≤ (reverseLevel N)^2) :
    let D := reverseLevel N
    let m := reflected N t / r
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ D ∧ p*smallPrimeLimit D < q ∧
      D < m ∧ m=p*q ∧ product t+m*r=N ∧ smallPrimeProduct (reflected N t) D=m :=
  blue_positive_rough_divisor_data ht (fun p hp hle => (Nat.coprime_primes hp hr).mpr (hle.trans_lt hDr).ne)
    hdr hcut (hsmall.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)))

theorem blue_positive_column_small_cofactor {N r : ℕ} {t : Triple}
    (ht : t ∈ twoVisibleCrossings N (afterCloseTwoVisible N)) (hr : r.Prime)
    (hDr : reverseLevel N < r) (hdr : r ∣ reflected N t)
    (hcut : logSquareCut N ≤ smallPrimeLimit (reverseLevel N))
    (hsmall : reflected N t / r ≤ (reverseLevel N)^2) :
    let D := reverseLevel N
    let m := reflected N t / r
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ D ∧ p*smallPrimeLimit D < q ∧
      D < m ∧ m=p*q ∧ product t+m*r=N := by
  obtain ⟨p,q,hp,hq,hlt,hqD,hfar,hcross,hm,hline,_⟩ := positive_small_cofactor_data ht hr hDr hdr hcut hsmall
  exact ⟨p,q,hp,hq,hlt,hqD,hfar,hcross,hm,hline⟩

/-- On the negative side the same cofactor interval contains only primes. -/
theorem blue_negative_column_small_cofactor {N r : ℕ} {S : Finset Triple} {t : Triple}
    (ht : t ∈ roughNegativeRows N S) (hr : r.Prime) (hdr : r ∣ reflected N t)
    (hsmall : reflected N t/r ≤ (reverseLevel N)^2) :
    let m := reflected N t/r
    reverseLevel N < m ∧ m.Prime ∧ product t+m*r=N := by
  classical
  let n := reflected N t
  let m := n/r
  let D := reverseLevel N
  obtain ⟨_,hn,hrough,hpow⟩ := mem_filter.mp ht
  change 1 < n at hn
  have hnr : m*r=n := Nat.div_mul_cancel hdr
  have hm : 0 < m := Nat.pos_of_mul_pos_right (hnr ▸ Nat.zero_lt_one.trans hn)
  have hne : m ≠ 1 := by
    intro h
    have hnr' : r=n := by simpa only [h,one_mul] using hnr
    change ¬IsPrimePow n at hpow
    exact hpow (hnr' ▸ hr.isPrimePow)
  have hl : m.minFac.Prime := Nat.minFac_prime hne
  have hd : m.minFac ∣ n := (Nat.minFac_dvd m).trans (hnr ▸ dvd_mul_right m r)
  have hDl : D < m.minFac := hrough.trans_le (Nat.minFac_le_of_dvd hl.two_le hd)
  have hp : m.Prime := by
    by_contra h
    exact (Nat.pow_lt_pow_left hDl (by decide : 2 ≠ 0)).not_ge ((Nat.minFac_sq_le_self hm h).trans hsmall)
  have hline : product t+m*r=N := by rw [hnr]; dsimp [n,reflected] at hn ⊢; omega
  exact ⟨hDl.trans_le (Nat.minFac_le hm),hp,hline⟩

#print axioms blue_positive_column_small_cofactor
#print axioms blue_negative_column_small_cofactor

/-- For a common large prime incidence and small complementary factor, the
two populations can be read off from the complement alone. -/
theorem blue_small_cofactor_classes {N r : ℕ} {t : Triple}
    (ht : t ∈ afterCloseTwoVisible N) (hr : r.Prime)
    (hDr : reverseLevel N < r) (hdr : r ∣ reflected N t)
    (hs : logSquareCut N ≤ smallPrimeLimit (reverseLevel N)) (hD : logSquareCut N ≤ reverseLevel N)
    (hsmall : reflected N t/r ≤ (reverseLevel N)^2) :
    let S := afterCloseTwoVisible N
    let T := twoVisibleCrossings N S
    let D := reverseLevel N
    let m := reflected N t/r
    (t ∈ T ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ D ∧ D < m ∧ m=p*q) ∧
      (t ∈ roughNegativeRows N (S \ T) ↔ D < m ∧ m.Prime) := by
  classical
  let S := afterCloseTwoVisible N
  let T := twoVisibleCrossings N S
  let D := reverseLevel N
  let n := reflected N t
  let m := n/r
  have hnr : m*r=n := Nat.div_mul_cancel hdr
  have hn0 : 0 < n := by have h := (central ht).1; change N < 3*n at h; omega
  have hm0 : 0 < m := Nat.pos_of_mul_pos_right (hnr ▸ hn0)
  have hnr1 : 1 < n := hr.one_lt.trans_le ((Nat.le_mul_of_pos_left r hm0).trans_eq hnr)
  have hmem : t ∈ T ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ D ∧ D < m ∧ m=p*q := by
    constructor
    · intro hT
      obtain ⟨p,q,hp,hq,hpq,hqD,_,hDm,hb,_⟩ :=
        blue_positive_column_small_cofactor hT hr hDr hdr hs hsmall
      exact ⟨p,q,hp,hq,hpq,hqD,hDm,hb⟩
    · rintro ⟨p,q,hp,hq,hpq,hqD,hDm,hb⟩
      have he : n=p*q*r := by rw [← hnr,hb]
      have hset : (({p} ∪ {q} ∪ {r} : Finset ℕ).filter (· ≤ D))={p,q} := by
        ext l
        simp only [mem_filter,mem_union,mem_singleton,mem_insert]
        constructor
        · rintro ⟨(hh|hh)|hh,hle⟩
          · exact Or.inl hh
          · exact Or.inr hh
          · exact False.elim (hDr.not_ge (hh ▸ hle))
        · rintro (rfl|rfl) <;> simp [hpq.le.trans hqD,hqD]
      have hrad : smallPrimeProduct n D=p*q := by
        unfold smallPrimeProduct
        rw [he,Nat.primeFactors_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
          Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors,hr.primeFactors,hset,prod_pair hpq.ne]
      exact mem_filter.mpr ⟨ht,p,q,hp,hq,hpq,hqD,hDm.trans_eq hb,hrad⟩
  refine ⟨hmem,?_⟩
  constructor
  · intro hneg
    exact (blue_negative_column_small_cofactor hneg hr hdr hsmall).imp_right And.left
  · rintro ⟨hDm,hprime⟩
    have hmr : m ≠ r := by
      intro h
      obtain ⟨hbox,hclear⟩ := mem_sdiff.mp (remaining_box N ht)
      apply hclear
      apply mem_filter.mpr
      refine ⟨hbox,r,hD.trans_lt hDr,?_⟩
      have he : r^2=n := by simpa only [h,pow_two] using hnr
      exact he.dvd
    have hrough : D < n.minFac := by
      have hd : n.minFac ∣ m*r := hnr ▸ Nat.minFac_dvd n
      have hf := Nat.minFac_prime hnr1.ne'
      rcases hf.dvd_mul.mp hd with hd|hd
      · exact hDm.trans_eq ((Nat.prime_dvd_prime_iff_eq hf hprime).mp hd).symm
      · exact hDr.trans_eq ((Nat.prime_dvd_prime_iff_eq hf hr).mp hd).symm
    have hnot : t ∉ T := by
      intro hT
      obtain ⟨p,q,hp,hq,_,_,_,he⟩ := hmem.mp hT
      exact Nat.not_prime_mul hp.ne_one hq.ne_one (he ▸ hprime)
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨ht,hnot⟩,hnr1,hrough,?_⟩
    intro hpow
    obtain ⟨l,e,hl,_,he⟩ := (isPrimePow_nat_iff _).mp hpow
    have hmd : m ∣ n := hnr ▸ dvd_mul_right m r
    have hml := (Nat.prime_dvd_prime_iff_eq hprime hl).mp
      (hprime.dvd_of_dvd_pow (show m ∣ l^e by rw [he]; exact hmd))
    have hrl := (Nat.prime_dvd_prime_iff_eq hr hl).mp
      (hr.dvd_of_dvd_pow (show r ∣ l^e by rw [he]; exact hdr))
    exact hmr (hml.trans hrl.symm)

#print axioms blue_small_cofactor_classes

/-- Above the threshold 3*r*D² ≥ 2*N the entire common column is an
explicit signed sum over m=(N-uvw)/r. No classification of selected rows
is left inside the summand. -/
theorem blue_high_column_by_cofactor :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, r.Prime → reverseLevel N < r →
      2*N ≤ 3*r*(reverseLevel N)^2 →
      let D := reverseLevel N
      let S := afterCloseTwoVisible N
      let T := twoVisibleCrossings N S
      let V := roughNegativeRows N (S \ T)
      largePrimeColumn N r T-largePrimeColumn N r V =
        ∑ t ∈ S.filter (fun t => r ∣ reflected N t),
          let n := reflected N t
          let m := n/r
          let w := Real.log (r:ℝ)/Real.log (n:ℝ)
          (if D < m ∧ ∃ p ∈ Nat.primesLE D, ∃ q ∈ Nat.primesLE D, p < q ∧ m=p*q then w else 0)
            - (if D < m ∧ m.Prime then w else 0) := by
  classical
  filter_upwards [blue_square_cut_le_small_prime_limit] with N hc r hr hDr hthr
  let S := afterCloseTwoVisible N
  let T := twoVisibleCrossings N S
  let V := roughNegativeRows N (S \ T)
  let I := S.filter (fun t => r ∣ reflected N t)
  let D := reverseLevel N
  let W := fun t => Real.log (r:ℝ)/Real.log (reflected N t:ℝ)
  let crossing := fun m : ℕ => D < m ∧ ∃ p ∈ Nat.primesLE D, ∃ q ∈ Nat.primesLE D, p < q ∧ m=p*q
  let prime := fun m : ℕ => D < m ∧ m.Prime
  have hsmall (t) (ht : t ∈ I) : reflected N t / r ≤ D^2 := by
    obtain ⟨htS,hd⟩ := mem_filter.mp ht
    have h := (central htS).2.trans_le hthr
    have hnr := Nat.div_mul_cancel hd
    by_contra! hbig
    have hle := Nat.mul_le_mul_right r hbig.le
    rw [hnr,Nat.mul_comm (D^2) r] at hle
    have : 3*(r*D^2) ≤ 3*reflected N t := Nat.mul_le_mul_left 3 hle
    change 3*reflected N t < 3*r*D^2 at h
    rw [Nat.mul_assoc] at h
    exact h.not_ge this
  have hcls (t) (ht : t ∈ I) :
      (t ∈ T ↔ crossing (reflected N t/r)) ∧ (t ∈ V ↔ prime (reflected N t/r)) := by
    obtain ⟨htS,hd⟩ := mem_filter.mp ht
    obtain ⟨hT,hV⟩ := blue_small_cofactor_classes htS hr hDr hd hc.1 hc.2 (hsmall t ht)
    refine ⟨hT.trans ⟨?_,?_⟩,hV⟩
    · rintro ⟨p,q,hp,hq,hpq,hqD,hDm,he⟩
      exact ⟨hDm,p,Nat.mem_primesLE.mpr ⟨hpq.le.trans hqD,hp⟩,q,Nat.mem_primesLE.mpr ⟨hqD,hq⟩,hpq,he⟩
    · rintro ⟨hDm,p,hp,q,hq,hpq,he⟩
      exact ⟨p,q,(Nat.mem_primesLE.mp hp).2,(Nat.mem_primesLE.mp hq).2,hpq,(Nat.mem_primesLE.mp hq).1,hDm,he⟩
  have reindex (A : Finset Triple) (hA : A ⊆ S) (f : ℕ → Prop) [DecidablePred f]
      (ha : ∀ t ∈ I, t ∈ A ↔ f (reflected N t/r)) :
      largePrimeColumn N r A = ∑ t ∈ I, if f (reflected N t/r) then W t else 0 := by
    have hEq : A.filter (fun t => r ∣ reflected N t) = I.filter (fun t => f (reflected N t/r)) := by
      apply Finset.ext
      intro t
      constructor
      · intro h
        obtain ⟨ha',hd⟩ := mem_filter.mp h
        have hi : t ∈ I := mem_filter.mpr ⟨hA ha',hd⟩
        exact mem_filter.mpr ⟨hi,(ha t hi).mp ha'⟩
      · intro h
        obtain ⟨hi,hf⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨(ha t hi).mpr hf,(mem_filter.mp hi).2⟩
    unfold largePrimeColumn
    rw [hEq,sum_filter]
  change largePrimeColumn N r T-largePrimeColumn N r V = ∑ t ∈ I,
    ((if crossing (reflected N t/r) then W t else 0) - if prime (reflected N t/r) then W t else 0)
  rw [sum_sub_distrib,reindex T (filter_subset ..) crossing (fun t ht => (hcls t ht).1),
    reindex V ((filter_subset ..).trans sdiff_subset) prime (fun t ht => (hcls t ht).2)]

#print axioms blue_high_column_by_cofactor

/-- For every large prime r, including the range with m>D², both signs
are determined by the complementary factor m and the cutoff D. -/
theorem blue_common_column_classes {N r : ℕ} {t : Triple} (ht : t ∈ afterCloseTwoVisible N)
    (hr : r.Prime) (hDr : reverseLevel N < r) (hdr : r ∣ reflected N t)
    (hcut : logSquareCut N ≤ reverseLevel N) :
    let D := reverseLevel N
    let m := reflected N t/r
    let S := afterCloseTwoVisible N
    let T := twoVisibleCrossings N S
    (t ∈ T ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ q≤D ∧ D<p*q ∧ smallPrimeProduct m D=p*q) ∧
      (t ∈ roughNegativeRows N (S \ T) ↔ 1 < m ∧ D < m.minFac) := by
  classical
  let S := afterCloseTwoVisible N
  let T := twoVisibleCrossings N S
  let n := reflected N t
  let m := n/r
  let D := reverseLevel N
  have hnr : m*r=n := Nat.div_mul_cancel hdr
  have hn0 : 0<n := by have h := (central ht).1; change N < 3*n at h; omega
  have hm0 := Nat.pos_of_mul_pos_right (show 0 < m*r from hnr ▸ hn0)
  have hn1 := hr.one_lt.trans_le ((Nat.le_mul_of_pos_left r hm0).trans_eq hnr)
  have hmd : m ∣ n := hnr ▸ dvd_mul_right m r
  have hrad : smallPrimeProduct n D = smallPrimeProduct m D := by
    unfold smallPrimeProduct
    rw [←hnr,Nat.primeFactors_mul hm0.ne' hr.ne_zero,hr.primeFactors,filter_union]
    have hf : ({r} : Finset ℕ).filter (· ≤ D) = ∅ := by simpa using (show D < r from hDr)
    rw [hf,union_empty]
  have hpos : t ∈ T ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ q≤D ∧ D<p*q ∧ smallPrimeProduct m D=p*q := by
    constructor
    · intro h
      obtain ⟨_,p,q,hp,hq,hpq,hqD,hc,he⟩ := mem_filter.mp h
      exact ⟨p,q,hp,hq,hpq,hqD,hc,hrad.symm.trans he⟩
    · rintro ⟨p,q,hp,hq,hpq,hqD,hc,he⟩
      exact mem_filter.mpr ⟨ht,p,q,hp,hq,hpq,hqD,hc,hrad.trans he⟩
  refine ⟨hpos,?_⟩
  constructor
  · intro h
    obtain ⟨_,_,hrough,hpow⟩ := mem_filter.mp h
    have hm1 : 1 < m := by
      by_contra! hle
      have he : r=n := by simpa only [show m=1 by omega,one_mul] using hnr
      exact hpow (show IsPrimePow n from he ▸ hr.isPrimePow)
    have hl := Nat.minFac_prime hm1.ne'
    exact ⟨hm1,hrough.trans_le (Nat.minFac_le_of_dvd hl.two_le ((Nat.minFac_dvd m).trans hmd))⟩
  · rintro ⟨hm1,hmD⟩
    have hnrad := hrad.trans ((smallPrimeProduct_eq_one_iff hm1).mpr hmD)
    have hrough := (smallPrimeProduct_eq_one_iff hn1).mp hnrad
    have hnot : t ∉ T := by
      intro hT
      obtain ⟨_,p,q,hp,hq,_,_,_,hb⟩ := mem_filter.mp hT
      have hgt := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hq.pos)
      exact hgt.ne (hnrad.symm.trans hb)
    have hnd : ¬r ∣ m := by
      intro h
      obtain ⟨hbox,hclear⟩ := mem_sdiff.mp (remaining_box N ht)
      exact hclear (mem_filter.mpr ⟨hbox,r,hcut.trans_lt hDr,show r^2 ∣ n by
        rw [←hnr,pow_two]; exact Nat.mul_dvd_mul h dvd_rfl⟩)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,hnot⟩,hn1,hrough,?_⟩
    intro hpow
    obtain ⟨l,e,hl,_,he⟩ := (isPrimePow_nat_iff _).mp hpow
    let s := m.minFac
    have hsp : s.Prime := Nat.minFac_prime hm1.ne'
    have hs := Nat.minFac_dvd m
    have hsl := (Nat.prime_dvd_prime_iff_eq hsp hl).mp
      (hsp.dvd_of_dvd_pow (show s ∣ l^e by rw [he]; exact hs.trans hmd))
    have hrl := (Nat.prime_dvd_prime_iff_eq hr hl).mp
      (hr.dvd_of_dvd_pow (show r ∣ l^e by rw [he]; exact hdr))
    exact hnd (show r ∣ m by rw [hrl.trans hsl.symm]; exact hs)

#print axioms blue_common_column_classes

/-- Above this range every remaining positive incidence would be a triple
whose multiplier lies in the already removed lower product edge. -/
theorem blue_top_prime_columns_nonpositive :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, r.Prime → reverseLevel N < r →
      2*N ≤ 3*r*(reverseLevel N*lowerProductWidth (reverseLevel N)) →
      let S := afterCloseTwoVisible N
      let T := twoVisibleCrossings N S
      let V := roughNegativeRows N (S \ T)
      largePrimeColumn N r T = 0 ∧ largePrimeColumn N r T-largePrimeColumn N r V ≤ 0 := by
  classical
  have hg := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp level_grows)
  filter_upwards [blue_square_cut_le_small_prime_limit,hg.eventually_ge_atTop 4,level_grows.eventually_ge_atTop 2]
    with N hc hlog hD r hr hDr hthr
  let S := afterCloseTwoVisible N
  let T := twoVisibleCrossings N S
  let V := roughNegativeRows N (S \ T)
  let D := reverseLevel N
  let B := lowerProductWidth D
  let L := Real.log (D:ℝ)
  have hL : 4 ≤ L := hlog
  have hBD : B ≤ D := by
    have hDp : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
    have hs := Real.sq_sqrt (show 0 ≤ L by linarith)
    have hv := Real.sq_sqrt (Real.sqrt_nonneg L)
    have hsL : Real.sqrt L ≤ L := by nlinarith only [hs,sq_nonneg (Real.sqrt L-1),hL]
    have hs1 : 1 ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith only [hL])
    have hvs : Real.sqrt (Real.sqrt L) ≤ Real.sqrt L := by nlinarith only [hv,hs1,sq_nonneg (Real.sqrt (Real.sqrt L)-1)]
    have h := (Nat.floor_le (Real.exp_pos (Real.sqrt (Real.sqrt L))).le).trans
      (Real.exp_le_exp.mpr (hvs.trans hsL))
    rw [show Real.exp L = (D:ℝ) from Real.exp_log hDp] at h
    exact_mod_cast h
  have hempty : T.filter (fun t => r ∣ reflected N t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨hT,hd⟩ := mem_filter.mp ht
    have htS : t ∈ S := (mem_filter.mp hT).1
    let n := reflected N t
    let m := n/r
    have hnr : m*r = n := Nat.div_mul_cancel hd
    have hcent := (central htS).2
    have hlt : m < D*B := by
      by_contra! h
      have hn := Nat.mul_le_mul_right r h
      rw [hnr] at hn
      have hh := Nat.mul_le_mul_left 3 hn
      change 2*N ≤ 3*r*(D*B) at hthr
      rw [mul_assoc, mul_comm r (D*B)] at hthr
      exact hcent.not_ge (hthr.trans hh)
    have hms : m ≤ D^2 := hlt.le.trans ((Nat.mul_le_mul_left D hBD).trans_eq (pow_two D).symm)
    obtain ⟨p,q,hp,hq,hpq,hqD,_,hDm,hm,_⟩ := blue_positive_column_small_cofactor hT hr hDr hd hc.1 hms
    have hprod : p*q*r=n := hm ▸ hnr
    have hn0 : 0<n := by have h := (central htS).1; change N < 3*n at h; omega
    have hrN := (Nat.le_of_dvd hn0 hd).trans (show n ≤ N from Nat.sub_le ..)
    let x : Triple := (p,q,r)
    have hx : x ∈ crossingRepresentations N {t} := mem_filter.mpr
      ⟨mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hpq.le.trans hqD,hp⟩,mem_product.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hqD,hq⟩,Nat.mem_primesLE.mpr ⟨hrN,hr⟩⟩⟩,
        hpq,hDr,hDm.trans_eq hm,mem_image.mpr ⟨t,mem_singleton_self t,hprod.symm⟩⟩
    have hEdge : t ∈ afterProductEdges N := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp htS).1).1
    have hh := (surviving_crossing_range hEdge hx).2.1
    change D*B < p*q at hh
    exact hh.not_ge (hm ▸ hlt.le)
  have hz : largePrimeColumn N r T=0 := by simp only [largePrimeColumn,hempty,sum_empty]
  have hn : 0 ≤ largePrimeColumn N r V := sum_nonneg (fun t _ =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
  exact ⟨hz,by change largePrimeColumn N r T-largePrimeColumn N r V ≤ 0; linarith only [hz,hn]⟩

#print axioms blue_top_prime_columns_nonpositive

/-- The upper range retains its full negative credit when splitting the
official balance. Only the lower range needs a signed column comparison. -/
theorem blue_split_common_prime_balance :
    ∀ᶠ N : ℕ in atTop,
      let D := reverseLevel N
      let R := (Nat.primesLE N).filter (D < ·)
      let L := 3*(D*lowerProductWidth D)
      let S := afterCloseTwoVisible N
      let T := twoVisibleCrossings N S
      let U := S \ T
      let V := roughNegativeRows N U
      commonPrimeBalance N =
        (∑ r ∈ R.filter (fun r => r*L < 2*N), (largePrimeColumn N r T-largePrimeColumn N r V)) -
        (∑ r ∈ R.filter (fun r => 2*N ≤ r*L), largePrimeColumn N r V) +
        ∑ t ∈ U \ V, reverseTailRow (reflected N t) D := by
  classical
  filter_upwards [blue_top_prime_columns_nonpositive] with N htop
  let D := reverseLevel N
  let R := (Nat.primesLE N).filter (D < ·)
  let L := 3*(D*lowerProductWidth D)
  let S := afterCloseTwoVisible N
  let T := twoVisibleCrossings N S
  let U := S \ T
  let V := roughNegativeRows N U
  let f := fun r => largePrimeColumn N r T-largePrimeColumn N r V
  let rem := ∑ t ∈ U \ V,reverseTailRow (reflected N t) D
  have hsplit := sum_filter_add_sum_filter_not R (fun r => r*L < 2*N) f
  simp only [not_lt] at hsplit
  have hneg : (∑ r ∈ R.filter (fun r => 2*N ≤ r*L),f r) =
      -(∑ r ∈ R.filter (fun r => 2*N ≤ r*L),largePrimeColumn N r V) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro r hr
    obtain ⟨hr,hhi⟩ := mem_filter.mp hr
    obtain ⟨hr,hDr⟩ := mem_filter.mp hr
    have hthr : 2*N ≤ 3*r*(D*lowerProductWidth D) := by
      simpa only [L,mul_left_comm,mul_assoc] using hhi
    have hz := (htop r (Nat.prime_of_mem_primesLE hr) hDr hthr).1
    change largePrimeColumn N r T-largePrimeColumn N r V = -largePrimeColumn N r V
    rw [hz,zero_sub]
  change (∑ r ∈ R,f r)+rem = _+rem
  rw [← hsplit,hneg,sub_eq_add_neg]

#print axioms blue_split_common_prime_balance

/-- Actual surviving positive rows in a multiplicative interval for pq. -/
noncomputable def movingProductRowsAt (N H B : ℕ) : Finset Triple :=
  let D := reverseLevel N
  (twoVisibleCrossings N (afterCloseTwoVisible N)).filter fun t =>
    let b := smallPrimeProduct (reflected N t) D
    b ≤ H ∧ H < B*b

noncomputable def movingProductRows (N H : ℕ) : Finset Triple :=
  movingProductRowsAt N H (lowerProductWidth (reverseLevel N))

theorem blue_moving_product_rows_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ H : ℕ,
      ((movingProductRows N H).card:ℝ) ≤ ε*((roughWindow N).card:ℝ) := by
  classical
  let K : ℝ := 16*1152*16402
  filter_upwards [two_visible_sector_card,blue_moving_multiplier_cover K ε (by norm_num [K]) hε]
    with N hsec hcover he H
  obtain ⟨P,hm,hrec⟩ := hcover he H
  let A := movingProductRows N H
  have hs : A ⊆ switchBox N (blueCut N) := (filter_subset ..).trans
    ((filter_subset ..).trans ((remaining_box N).trans sdiff_subset))
  refine (hsec he A hs P ?_).trans hrec
  intro t ht
  obtain ⟨hT,hl,hu⟩ := mem_filter.mp ht
  obtain ⟨p,q,hp,hq,hlt,hqD,hcross,hsmall,_,hrad⟩ := crossing_survives hT
  exact ⟨p,q,hp,hq,hlt,hqD,hrad,hm t (hs ht) p q hp hq hlt hqD hcross hsmall (hrad ▸ hl) (hrad ▸ hu)⟩

private theorem high_batch_card {N A J B : ℕ} (hN : 4 ≤ N)
    (hcut : logSquareCut N ≤ smallPrimeLimit (reverseLevel N)) (hA : 0 < A)
    (hhigh : 2*N ≤ 3*A*(reverseLevel N)^2) (hJ : 2*J ≤ B)
    {P : Finset ℕ} (hP : P ⊆ (Nat.primesLE N).filter (reverseLevel N < ·))
    (hI : ∀ r ∈ P, A ≤ r ∧ r ≤ J*A) :
    (∑ r ∈ P,largePrimeColumn N r (twoVisibleCrossings N (afterCloseTwoVisible N))) ≤
      ((movingProductRowsAt N (2*N/(3*A)) B).card:ℝ) := by
  classical
  let D := reverseLevel N
  let R := (Nat.primesLE N).filter (D < ·)
  let T := twoVisibleCrossings N (afterCloseTwoVisible N)
  let H := 2*N/(3*A)
  let C := movingProductRowsAt N H B
  have inc {r : ℕ} (hr : r ∈ P) {t : Triple} (ht : t ∈ T) (hd : r ∣ reflected N t) : t ∈ C := by
    let n := reflected N t
    let m := n/r
    obtain ⟨hlo,hhi⟩ := central (mem_filter.mp ht).1
    obtain ⟨hAr,hrJ⟩ := hI r hr
    obtain ⟨hpr,hDr⟩ := mem_filter.mp (hP hr)
    have hnr : m*r=n := Nat.div_mul_cancel hd
    have h3A : 0 < 3*A := Nat.mul_pos (by decide) hA
    have hl : m*(3*A) ≤ 2*N := calc
      _ = 3*(m*A) := by ring
      _ ≤ 3*(m*r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left m hAr)
      _ ≤ _ := by rw [hnr]; exact hhi.le
    have hmH : m ≤ H := (Nat.le_div_iff_mul_le h3A).mpr hl
    have hHD : H ≤ D^2 := (Nat.div_le_div_right hhigh).trans_eq (by
      rw [Nat.mul_comm (3*A),Nat.mul_div_cancel _ h3A])
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hvis⟩ :=
      positive_small_cofactor_data ht (Nat.prime_of_mem_primesLE hpr) hDr hd hcut (hmH.trans hHD)
    have hup : H < B*m := (Nat.div_lt_iff_lt_mul h3A).mpr (calc
      2*N < 2*(3*n) := Nat.mul_lt_mul_of_pos_left hlo (by decide)
      _ = 6*(m*r) := by rw [← hnr]; ring
      _ ≤ 6*(m*(J*A)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left m hrJ)
      _ = (2*J)*(m*(3*A)) := by ring
      _ ≤ B*(m*(3*A)) := Nat.mul_le_mul_right _ hJ
      _ = _ := by ring)
    exact mem_filter.mpr ⟨ht,hvis.symm ▸ hmH,hvis.symm ▸ hup⟩
  have hsame (r : ℕ) (hr : r ∈ P) : largePrimeColumn N r T = largePrimeColumn N r C := by
    have eq : T.filter (fun t => r ∣ reflected N t) = C.filter (fun t => r ∣ reflected N t) := by
      ext t
      constructor
      · intro ht
        obtain ⟨ht,hd⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨inc hr ht hd,hd⟩
      · intro ht
        obtain ⟨ht,hd⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨(mem_filter.mp ht).1,hd⟩
    simp only [largePrimeColumn,eq]
  have hn (r) : 0 ≤ largePrimeColumn N r C := sum_nonneg (fun t _ =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
  calc
    _ = ∑ r ∈ P,largePrimeColumn N r C := sum_congr rfl hsame
    _ ≤ ∑ r ∈ R,largePrimeColumn N r C := sum_le_sum_of_subset_of_nonneg hP (fun r _ _ => hn r)
    _ ≤ (C.card:ℝ) := by
      rw [sum_large_prime_columns]
      have term (t : Triple) (ht : t ∈ C) :
          (∑ r ∈ R.filter (· ∣ reflected N t), Real.log (r:ℝ))/Real.log (reflected N t:ℝ) ≤ 1 := by
        have hT : t ∈ T := (mem_filter.mp ht).1
        let n := reflected N t
        have hcent := (central (mem_filter.mp hT).1).1
        have h2 : 1 < n := by change N < 3*n at hcent; omega
        have hpos := Nat.zero_lt_one.trans h2
        rw [large_prime_logs (crossing_squarefree hT hcut) hpos (Nat.sub_le ..)]
        apply (div_le_one (Real.log_pos (by exact_mod_cast h2))).mpr
        by_cases hz : n / smallPrimeProduct n D = 0
        · change Real.log ((n / smallPrimeProduct n D:ℕ):ℝ) ≤ Real.log (n:ℝ)
          rw [hz,Nat.cast_zero,Real.log_zero]
          exact Real.log_natCast_nonneg n
        · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz)
            (by exact_mod_cast Nat.div_le_self n (smallPrimeProduct n D))
      simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s:=C) term

/-- A moving high interval may have diverging multiplicative width. -/
theorem blue_moving_high_batch_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ A J : ℕ, 0 < A →
      2*N ≤ 3*A*(reverseLevel N)^2 → 2*J ≤ lowerProductWidth (reverseLevel N) →
      ∀ P ⊆ (Nat.primesLE N).filter (reverseLevel N < ·),
        (∀ r ∈ P, A ≤ r ∧ r ≤ J*A) →
        (∑ r ∈ P,largePrimeColumn N r (twoVisibleCrossings N (afterCloseTwoVisible N))) ≤
          ε*((roughWindow N).card:ℝ) := by
  filter_upwards [blue_moving_product_rows_negligible ε hε,blue_square_cut_le_small_prime_limit,
    eventually_ge_atTop (4:ℕ)] with N hrows hcut hN he A J hA hhigh hJ P hP hI
  exact (high_batch_card hN hcut.1 hA hhigh hJ hP hI).trans (hrows he _)

/-- Uniform on a polynomially wide band. The k-dependent saving is explicit
and its constant is independent of N, k and the location of the band. -/
theorem blue_high_power_band_bound :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ k A J : ℕ, 2 ≤ k → 0 < A → 0 < J →
      2*N ≤ 3*A*(reverseLevel N)^2 → (2*J)^(k*k) ≤ reverseLevel N →
      ∀ P ⊆ (Nat.primesLE N).filter (reverseLevel N < ·), (∀ r ∈ P, A ≤ r ∧ r ≤ J*A) →
        (∑ r ∈ P,largePrimeColumn N r (twoVisibleCrossings N (afterCloseTwoVisible N))) ≤
          ((16*1152*16402*6400)/(k:ℝ))*blueSingularScale N := by
  classical
  filter_upwards [two_visible_sector_card,blue_square_cut_le_small_prime_limit,eventually_ge_atTop (4:ℕ)]
    with N hsec hcut hN he k A J hk hA hJ hhigh hwidth P hP hI
  let H := 2*N/(3*A)
  let B := 2*J
  let C := movingProductRowsAt N H B
  obtain ⟨Q,hmem,hrec⟩ := blue_power_window_cover (H:=H) (show 1<N by omega) hk (show 2≤B by dsimp [B]; omega) hwidth
  have hs : C ⊆ switchBox N (blueCut N) := (filter_subset ..).trans
    ((filter_subset ..).trans ((remaining_box N).trans sdiff_subset))
  have hc := hsec he C hs Q (by
    intro t ht
    obtain ⟨hT,hlo,hhi⟩ := mem_filter.mp ht
    obtain ⟨p,q,hp,hq,hlt,hqD,hcross,_,_,hrad⟩ := crossing_survives hT
    exact ⟨p,q,hp,hq,hlt,hqD,hrad,hmem t (hs ht) p q hp hq hlt hqD hcross (hrad ▸ hlo) (hrad ▸ hhi)⟩)
  have hsg : 0 ≤ blueSingularScale N := by
    have hl : 0 ≤ singularFactor N := by
      apply prod_nonneg
      intro p hp
      have h : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    unfold blueSingularScale
    positivity
  refine (high_batch_card hN hcut.1 hA hhigh (le_refl B) hP hI).trans (hc.trans ?_)
  apply mul_le_mul_of_nonneg_right _ hsg
  exact (mul_le_mul_of_nonneg_left hrec (by norm_num : (0:ℝ) ≤ 16*1152*16402)).trans_eq (by ring)

theorem blue_high_power_band_official (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ A J : ℕ, 0 < A → 0 < J →
      2*N ≤ 3*A*(reverseLevel N)^2 → (2*J)^(k*k) ≤ reverseLevel N →
      ∀ P ⊆ (Nat.primesLE N).filter (reverseLevel N < ·), (∀ r ∈ P, A ≤ r ∧ r ≤ J*A) →
        (∑ r ∈ P,largePrimeColumn N r (twoVisibleCrossings N (afterCloseTwoVisible N))) ≤
          ε*((roughWindow N).card:ℝ) := by
  obtain ⟨c,_,hc,_,hwin⟩ := blue_window_comparable_to_singular_scale
  let K : ℝ := 16*1152*16402*6400
  obtain ⟨k,hk⟩ := exists_nat_ge (max 2 (K/(ε*c)))
  have hk₂ : 2 ≤ k := by exact_mod_cast (le_max_left ..).trans hk
  have hk₀ : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hcoef : K/(k:ℝ) ≤ ε*c := (div_le_iff₀ hk₀).mpr (by
    simpa only [mul_comm] using (div_le_iff₀ (mul_pos hε hc)).mp ((le_max_right ..).trans hk))
  refine ⟨k,hk₂,?_⟩
  filter_upwards [blue_high_power_band_bound,hwin] with N hb hw he A J hA hJ hh hh' P hP hI
  have h := hb he k A J hk₂ hA hJ hh hh' P hP hI
  have hn : 0 ≤ ∑ r ∈ P,largePrimeColumn N r (twoVisibleCrossings N (afterCloseTwoVisible N)) :=
    sum_nonneg (fun r _ => sum_nonneg (fun t _ => div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))
  have hs := nonneg_of_mul_nonneg_right (hn.trans h) (div_pos (by norm_num : 0<K) hk₀)
  exact h.trans ((mul_le_mul_of_nonneg_right hcoef hs).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hw he).1 hε.le))

#print axioms blue_moving_product_rows_negligible
#print axioms blue_moving_high_batch_negligible
#print axioms blue_high_power_band_bound
#print axioms blue_high_power_band_official

/-- Positive crossing rows whose original third prime w is within factor J
of some large prime divisor r of the reflected integer. -/
noncomputable def comparableOuterRows (N J : ℕ) : Finset Triple := by
  classical
  exact (twoVisibleCrossings N (afterCloseTwoVisible N)).filter fun t =>
    ∃ r : ℕ, r.Prime ∧ reverseLevel N < r ∧ r ∣ reflected N t ∧
      t.2.2 ≤ J*r ∧ r ≤ J*t.2.2

theorem blue_cofactor_window_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ J : ℕ, (2*J)^12 ≤ reverseLevel N → ∀ t ∈ switchBox N (blueCut N),
      (2*J)*(t.1*t.2.1) ≤ (reverseLevel N)^2 := by
  classical
  filter_upwards [level_grows.eventually_ge_atTop (2^20)] with N hD J hJ t ht
  let D := reverseLevel N
  let a := t.1*t.2.1
  change 2^20 ≤ D at hD
  have h₀ : 0 < D := by omega
  have hN : N ≤ (2*D)^4 := (quarter_pow_bounds N).2.le.trans
    (Nat.pow_le_pow_left (by omega) 4)
  have ha : a^12 ≤ N^5 := (mem_filter.mp ht).2.2.2.1.2.2
  have hcoef : (2*J)^12*2^20 ≤ D^4 := calc
    _ ≤ D*D^3 := Nat.mul_le_mul hJ (hD.trans (Nat.le_self_pow (by decide) D))
    _ = _ := by ring
  have h : ((2*J)*a)^12 ≤ (D^2)^12 := calc
    _ = (2*J)^12*a^12 := mul_pow ..
    _ ≤ (2*J)^12*((2*D)^4)^5 := Nat.mul_le_mul_left _ (ha.trans (Nat.pow_le_pow_left hN 5))
    _ = ((2*J)^12*2^20)*D^20 := by ring
    _ ≤ D^4*D^20 := Nat.mul_le_mul_right _ hcoef
    _ = _ := by ring
  exact le_of_not_gt (fun hh => (Nat.pow_lt_pow_left hh (by decide : 12≠0)).not_ge h)

/-- A single exponent and eventual threshold work for every allowed width,
including widths that vary with N. -/
theorem blue_comparable_outer_power_budget (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ J : ℕ, 0 < J →
      (2*J)^K ≤ reverseLevel N →
      let C := comparableOuterRows N J
      let W := ∑ t ∈ C,reverseTailRow (reflected N t) (reverseLevel N)
      0 ≤ W ∧ W ≤ (C.card:ℝ) ∧ (C.card:ℝ) ≤ ε*((roughWindow N).card:ℝ) := by
  classical
  obtain ⟨c,_,hc,_,hscale⟩ := blue_window_comparable_to_singular_scale
  let K : ℝ := 16*1152*16402*6400
  obtain ⟨k,hk⟩ := exists_nat_ge (max 2 (K/(ε*c)))
  have hk₂ : 2 ≤ k := by exact_mod_cast (le_max_left ..).trans hk
  have hk₀ : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hcoef : K/(k:ℝ) ≤ ε*c := (div_le_iff₀ hk₀).mpr (by
    simpa only [mul_comm] using (div_le_iff₀ (mul_pos hε hc)).mp ((le_max_right ..).trans hk))
  refine ⟨12+2*(k*k),by omega,?_⟩
  filter_upwards [hscale,two_visible_sector_card,blue_square_cut_le_small_prime_limit,
    blue_cofactor_window_uniform,eventually_ge_atTop (4:ℕ)]
    with N hwin hsec hcut hsquare hN he J hJ hpow
  let B := (2*J)^2
  have hj₀ : 0 < 2*J := by omega
  have hsq := hsquare J ((Nat.pow_le_pow_right hj₀ (by omega : 12 ≤ 12+2*(k*k))).trans hpow)
  have hwidth : B^(k*k) ≤ reverseLevel N := by
    dsimp only [B]
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hj₀ (by omega)).trans hpow
  let C := comparableOuterRows N J
  let D := reverseLevel N
  have hB : 2 ≤ B := (show 2 ≤ 2*J by omega).trans (Nat.le_self_pow (by decide) _)
  have hs : C ⊆ switchBox N (blueCut N) := (filter_subset ..).trans
    ((filter_subset ..).trans ((remaining_box N).trans sdiff_subset))
  obtain ⟨P,hmem,hrec⟩ := blue_row_power_window_cover (fun a => (2*J)*a) (show 1<N by omega) hk₂ hB hwidth
  have hdata (t : Triple) (ht : t ∈ C) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ q≤D ∧ D<p*q ∧
        smallPrimeProduct (reflected N t) D=p*q ∧ (t.1*t.2.1,p*q) ∈ P := by
    obtain ⟨hT,r,hr,hDr,hd,hwJ,hrJ⟩ := mem_filter.mp ht
    let n := reflected N t
    let w := t.2.2
    let a := t.1*t.2.1
    let m := n/r
    have hmr : m*r=n := Nat.div_mul_cancel hd
    have hNsum : n+a*w=N := Nat.sub_add_cancel (by
      have hh := (central (mem_filter.mp hT).1).1
      dsimp [reflected,product] at hh
      change t.1*t.2.1*t.2.2 ≤ N
      omega)
    obtain ⟨hl,hu⟩ := central (mem_filter.mp hT).1
    change N < 3*n at hl
    change 3*n < 2*N at hu
    have hnlt : n < 2*(a*w) := by omega
    have hawlt : a*w < 2*n := by omega
    have hlo : m ≤ (2*J)*a := by
      apply Nat.le_of_mul_le_mul_right (c:=r) _ hr.pos
      calc
        m*r = n := hmr
        _ ≤ 2*(a*(J*r)) := hnlt.le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hwJ))
        _ = _ := by ring
    have hhi : (2*J)*a < B*m := by
      have hh : a*w < (2*J*m)*w := calc
        _ < 2*n := hawlt
        _ = 2*(m*r) := by rw [hmr]
        _ ≤ 2*(m*(J*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrJ)
        _ = _ := by ring
      exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_right hh) (show 0<2*J by omega)).trans_eq
        (by dsimp [B]; ring)
    obtain ⟨p,q,hp,hq,hlt,hqD,_,hDm,hm,_,hvis⟩ :=
      positive_small_cofactor_data hT hr hDr hd hcut.1 (hlo.trans (hsq t (hs ht)))
    exact ⟨p,q,hp,hq,hlt,hqD,hm ▸ hDm,hvis.trans hm,
      hmem t (hs ht) p q hp hq hlt hqD (hm ▸ hDm) (hm ▸ hlo) (hm ▸ hhi)⟩
  have hw (t : Triple) (ht : t ∈ C) : 0 ≤ reverseTailRow (reflected N t) D ∧ reverseTailRow (reflected N t) D ≤ 1 := by
    obtain ⟨p,q,hp,hq,hlt,hqD,hcross,hrad,_⟩ := hdata t ht
    have hcent := (central (mem_filter.mp (mem_filter.mp ht).1).1).1
    have hn : 1 < reflected N t := by omega
    have heq := long_divisor_row_two_primes hn hp hq hlt.ne (hlt.le.trans hqD) hqD hcross hrad
    change reverseTailRow (reflected N t) D = _ at heq
    rw [heq]
    refine ⟨div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _),?_⟩
    apply (div_le_one (Real.log_pos (by exact_mod_cast hn))).mpr
    by_cases hz : reflected N t/(p*q)=0
    · rw [hz,Nat.cast_zero,Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast Nat.div_le_self _ _)
  refine ⟨sum_nonneg (fun t ht => (hw t ht).1),?_,?_⟩
  · simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s:=C) (fun t ht => (hw t ht).2)
  · have hh := hsec he C hs P (fun t ht => by
      obtain ⟨p,q,hp,hq,hlt,hqD,_,hrad,hP⟩ := hdata t ht
      exact ⟨p,q,hp,hq,hlt,hqD,hrad,hP⟩)
    have hs0 : 0 ≤ blueSingularScale N := by
      have hl : 0 ≤ singularFactor N := by
        apply prod_nonneg
        intro p hp
        have hh : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
        exact div_nonneg (by linarith) (by linarith)
      unfold blueSingularScale
      positivity
    have heq : (16*1152*16402:ℝ)*(6400/(k:ℝ))=K/(k:ℝ) := by dsimp [K]; ring
    have hc₁ := ((mul_le_mul_of_nonneg_left hrec (by norm_num : (0:ℝ)≤16*1152*16402)).trans_eq heq).trans hcoef
    exact hh.trans ((mul_le_mul_of_nonneg_right hc₁ hs0).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hwin he).1 hε.le))

theorem blue_comparable_outer_negligible (J : ℕ) (hJ : 0 < J) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      let C := comparableOuterRows N J
      let W := ∑ t ∈ C,reverseTailRow (reflected N t) (reverseLevel N)
      0 ≤ W ∧ W ≤ (C.card:ℝ) ∧ (C.card:ℝ) ≤ ε*((roughWindow N).card:ℝ) := by
  obtain ⟨K,_,h⟩ := blue_comparable_outer_power_budget ε hε
  filter_upwards [h,level_grows.eventually_ge_atTop ((2*J)^K)] with N h hK he
  exact h he J hJ hK

theorem blue_frozen_iff_without_moving_outer (J : ℕ → ℕ)
    (hJ : ∀ᶠ N : ℕ in atTop, 0 < J N)
    (hpow : ∀ K : ℕ, ∀ᶠ N : ℕ in atTop, (2*J N)^K ≤ reverseLevel N) :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ afterCloseTwoVisible N \ comparableOuterRows N (J N),
        reverseTailRow (reflected N t) (reverseLevel N)) ≤ ε*((roughWindow N).card:ℝ) := by
  classical
  apply blue_frozen_iff_after_close_two_visible.trans
  have split (N : ℕ) := sum_sdiff (f:=fun t => reverseTailRow (reflected N t) (reverseLevel N))
    (show comparableOuterRows N (J N) ⊆ afterCloseTwoVisible N from (filter_subset ..).trans (filter_subset ..))
  constructor <;> intro h ε hε
  · obtain ⟨K,_,hu⟩ := blue_comparable_outer_power_budget ε hε
    filter_upwards [h ε hε,hu,hJ,hpow K] with N hb hu hj hp he
    have hs := hu he (J N) hj hp
    have hfull : (∑ t ∈ afterCloseTwoVisible N,reverseTailRow (reflected N t) (reverseLevel N)) ≤ _ := hb he
    rw [← split N] at hfull
    exact (le_add_of_nonneg_right hs.1).trans hfull
  · obtain ⟨K,_,hu⟩ := blue_comparable_outer_power_budget (ε/2) (half_pos hε)
    filter_upwards [h (ε/2) (half_pos hε),hu,hJ,hpow K] with N hb hu hj hp he
    have hs := hu he (J N) hj hp
    change (∑ t ∈ afterCloseTwoVisible N,reverseTailRow (reflected N t) (reverseLevel N)) ≤ _
    rw [← split N]
    exact (add_le_add (hb he) (hs.2.1.trans hs.2.2)).trans_eq (by ring)

theorem blue_frozen_iff_without_comparable_outer (J : ℕ) (hJ : 0<J) :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ afterCloseTwoVisible N \ comparableOuterRows N J,
        reverseTailRow (reflected N t) (reverseLevel N)) ≤ ε*((roughWindow N).card:ℝ) :=
  blue_frozen_iff_without_moving_outer (fun _ => J) (Eventually.of_forall (fun _ => hJ))
    (fun K => level_grows.eventually_ge_atTop ((2*J)^K))

#print axioms blue_cofactor_window_uniform
#print axioms blue_comparable_outer_power_budget
#print axioms blue_frozen_iff_without_moving_outer
#print axioms blue_comparable_outer_negligible
#print axioms blue_frozen_iff_without_comparable_outer

/-- An explicit unbounded width floor(exp(sqrt(log D))). Outside this
diagonal every remaining positive crossing has genuinely separated scales. -/
theorem blue_frozen_iff_without_sqrt_log_outer :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ afterCloseTwoVisible N \ comparableOuterRows N (smallPrimeLimit (reverseLevel N)),
        reverseTailRow (reflected N t) (reverseLevel N)) ≤ ε*((roughWindow N).card:ℝ) := by
  apply blue_frozen_iff_without_moving_outer
  · exact Eventually.of_forall (fun N => Nat.le_floor (by
      simpa only [Nat.cast_one] using Real.one_le_exp (Real.sqrt_nonneg (Real.log (reverseLevel N:ℝ)))))
  · intro K
    have hv := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp level_grows))
    filter_upwards [hv.eventually_ge_atTop (2*(K:ℝ)+1),level_grows.eventually_ge_atTop 1] with N hv hD
    let D := reverseLevel N
    let s := Real.sqrt (Real.log (D:ℝ))
    let J := smallPrimeLimit D
    change 2*(K:ℝ)+1 ≤ s at hv
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hK : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
    have hsq : s*s=Real.log (D:ℝ) := Real.mul_self_sqrt (Real.log_natCast_nonneg _)
    have harg : (K:ℝ)*(1+s) ≤ s*s := calc
      _ ≤ (K:ℝ)*(2*s) := mul_le_mul_of_nonneg_left (by linarith only [hv,hK]) hK
      _ = (2*(K:ℝ))*s := by ring
      _ ≤ s*s := mul_le_mul_of_nonneg_right (by linarith only [hv]) hs
    have hJ : (J:ℝ) ≤ Real.exp s := Nat.floor_le (Real.exp_pos _).le
    have hbase : 2*(J:ℝ) ≤ Real.exp (1+s) := by
      rw [Real.exp_add]
      exact mul_le_mul (by linarith only [Real.add_one_le_exp 1]) hJ (Nat.cast_nonneg _) (Real.exp_pos _).le
    have hval : (2*(J:ℝ))^K ≤ (D:ℝ) := calc
      _ ≤ (Real.exp (1+s))^K := pow_le_pow_left₀ (by positivity) hbase K
      _ = Real.exp ((K:ℝ)*(1+s)) := (Real.exp_nat_mul ..).symm
      _ ≤ Real.exp (Real.log (D:ℝ)) := Real.exp_le_exp.mpr (harg.trans_eq hsq)
      _ = _ := Real.exp_log (by exact_mod_cast (show 0<D from hD))
    exact_mod_cast hval

#print axioms blue_frozen_iff_without_sqrt_log_outer

end RoughFifthSwitch
