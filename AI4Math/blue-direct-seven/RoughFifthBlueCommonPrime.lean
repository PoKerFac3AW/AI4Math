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
theorem blue_positive_column_small_cofactor {N r : ℕ} {t : Triple}
    (ht : t ∈ twoVisibleCrossings N (afterCloseTwoVisible N)) (hr : r.Prime)
    (hDr : reverseLevel N < r) (hdr : r ∣ reflected N t)
    (hcut : logSquareCut N ≤ smallPrimeLimit (reverseLevel N))
    (hsmall : reflected N t / r ≤ (reverseLevel N)^2) :
    let D := reverseLevel N
    let m := reflected N t / r
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ D ∧ p*smallPrimeLimit D < q ∧
      D < m ∧ m=p*q ∧ product t+m*r=N := by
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
    ⟨(Nat.coprime_primes hp hr).mpr ((hpq.trans_le hqD).trans hDr).ne,
      (Nat.coprime_primes hq hr).mpr (hqD.trans_lt hDr).ne⟩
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
    have hgt : D^2 < m := by
      rw [hk,pow_two]
      exact (Nat.mul_le_mul_right D hcross.le).trans_lt (Nat.mul_lt_mul_of_pos_left hDk (Nat.mul_pos hp.pos hq.pos))
    exact hgt.not_ge hsmall
  have hmeq : m=p*q := by simpa only [hk1,mul_one] using hk
  have hline : product t+m*r=N := by rw [hnr]; dsimp [n,reflected] at hn0 ⊢; omega
  exact ⟨p,q,hp,hq,hpq,hqD,hfar,hcross.trans_eq hmeq.symm,hmeq,hline⟩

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

end RoughFifthSwitch
