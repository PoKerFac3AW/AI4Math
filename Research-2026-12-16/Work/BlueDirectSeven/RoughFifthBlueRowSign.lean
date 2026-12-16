import RoughFifthBlueLogLevel

open Finset Filter ArithmeticFunction

namespace RoughFifthSwitch

/-- Product of the distinct prime factors of w visible below the divisor cutoff Y. -/
def smallPrimeProduct (w Y : ℕ) : ℕ := ∏ p ∈ w.primeFactors.filter (· ≤ Y), p

private theorem smallPrimeProduct_dvd (w Y : ℕ) : smallPrimeProduct w Y ∣ w :=
  (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd w)

private theorem smallPrimeProduct_pos (w Y : ℕ) : 0 < smallPrimeProduct w Y :=
  prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos)

private theorem small_squarefree_dvd {w Y d : ℕ} (hw : 0 < w) (hd : d ∣ w) (hdY : d ≤ Y)
    (hs : Squarefree d) : d ∣ smallPrimeProduct w Y := by
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  apply prod_dvd_prod_of_subset _ _ id
  intro p hp
  refine mem_filter.mpr ⟨Nat.primeFactors_mono hd hw.ne' hp,?_⟩
  exact (Nat.le_of_dvd hs.ne_zero.bot_lt (Nat.dvd_of_mem_primeFactors hp)).trans hdY

private theorem restricted_mangoldt_identity {w r : ℕ} (hw : 1 < w) (hr : r ∣ w) :
    (∑ d ∈ r.divisors, mangoldtDivisorWeight w d) =
      ((if r = 1 then Real.log (w : ℝ) else 0) + vonMangoldt r) / Real.log (w : ℝ) := by
  have hw0 : w ≠ 0 := by omega
  unfold mangoldtDivisorWeight
  rw [← sum_div]
  congr 1
  have hEq :
      (∑ d ∈ r.divisors, (moebius d : ℝ)*Real.log (w/d : ℕ)) =
      (∑ d ∈ r.divisors, (moebius d : ℝ))*Real.log (w : ℝ) -
        ∑ d ∈ r.divisors, (moebius d : ℝ)*Real.log (d : ℝ) := by
    rw [sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    have hdw := (Nat.mem_divisors.mp hd).1.trans hr
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdw (by omega)).ne'
    rw [Nat.cast_div hdw hd0,Real.log_div (Nat.cast_ne_zero.mpr hw0) hd0,mul_sub]
  have hlog := sum_moebius_mul_log_eq (n := r)
  simp only [ArithmeticFunction.log_apply] at hlog
  rw [hEq,hlog,← Int.cast_sum,← coe_mul_zeta_apply,moebius_mul_coe_zeta]
  by_cases h : r = 1 <;> simp [h]

private theorem mangoldt_le_divisor {r w : ℕ} (hr : r ∣ w) (hr1 : r ≠ 1) :
    vonMangoldt w ≤ vonMangoldt r := by
  by_cases hp : IsPrimePow w
  · obtain ⟨k,_,hk,p,_,rfl,hprime⟩ := (isPrimePow_nat_iff_bounded_log w).mp hp
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hprime).mp hr
    have hj : j ≠ 0 := by rintro rfl; simp at hr1
    rw [vonMangoldt_apply_pow (by omega : k ≠ 0),vonMangoldt_apply_pow hj]
  · rw [vonMangoldt_eq_zero_iff.mpr hp]
    exact vonMangoldt_nonneg

private theorem short_divisors_eq_small_product {w Y : ℕ} (hw : 0 < w) :
    (∑ d ∈ w.divisors.filter (· ≤ Y), mangoldtDivisorWeight w d) =
    ∑ d ∈ (smallPrimeProduct w Y).divisors.filter (· ≤ Y), mangoldtDivisorWeight w d := by
  classical
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨hdr,hdY⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.mem_divisors.mp hdr).1.trans (smallPrimeProduct_dvd w Y),hw.ne'⟩,hdY⟩
  · intro d hd hn
    obtain ⟨hdw,hdY⟩ := mem_filter.mp hd
    have hsq : ¬ Squarefree d := fun hs => hn (mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨small_squarefree_dvd hw (Nat.mem_divisors.mp hdw).1 hdY hs,(smallPrimeProduct_pos w Y).ne'⟩,hdY⟩)
    simp [mangoldtDivisorWeight,moebius_eq_zero_of_not_squarefree hsq]

/-- The discarded long part is exactly a nonpositive baseline plus
the part supported on squarefree products of primes at most Y. -/
theorem long_divisor_row_identity {w Y : ℕ} (hw : 1 < w) :
    let r := smallPrimeProduct w Y
    (∑ d ∈ w.divisors.filter (fun d => Y < d), mangoldtDivisorWeight w d) =
      normalizedMangoldt w -
        ((if r = 1 then Real.log (w : ℝ) else 0)+vonMangoldt r)/Real.log (w : ℝ) +
        ∑ d ∈ r.divisors.filter (fun d => Y < d), mangoldtDivisorWeight w d := by
  let r := smallPrimeProduct w Y
  have hr := smallPrimeProduct_dvd w Y
  have hfull := sum_filter_add_sum_filter_not w.divisors (fun d => d ≤ Y) (mangoldtDivisorWeight w)
  have hsmall := sum_filter_add_sum_filter_not r.divisors (fun d => d ≤ Y) (mangoldtDivisorWeight w)
  simp only [not_le,← normalizedMangoldt_eq_divisor_sum] at hfull
  simp only [not_le] at hsmall
  rw [short_divisors_eq_small_product (by omega)] at hfull
  dsimp only [r] at hsmall ⊢
  rw [restricted_mangoldt_identity hw hr] at hsmall
  linarith only [hsmall,hfull]

theorem long_divisor_row_le_smooth_divisors {w Y : ℕ} (hw : 1 < w) :
    (∑ d ∈ w.divisors.filter (fun d => Y < d), mangoldtDivisorWeight w d) ≤
      ∑ d ∈ (smallPrimeProduct w Y).divisors.filter (fun d => Y < d), mangoldtDivisorWeight w d := by
  let r := smallPrimeProduct w Y
  have hr := smallPrimeProduct_dvd w Y
  have hLg : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast hw)
  have hub : normalizedMangoldt w ≤
      ((if r = 1 then Real.log (w : ℝ) else 0)+vonMangoldt r)/Real.log (w : ℝ) := by
    apply div_le_div_of_nonneg_right _ hLg.le
    by_cases hr1 : r = 1
    · simpa [hr1] using (vonMangoldt_le_log (n := w))
    · simpa [hr1] using mangoldt_le_divisor hr hr1
  have hEq := long_divisor_row_identity (Y := Y) hw
  dsimp only [r] at hub
  dsimp only at hEq
  linarith only [hub,hEq]

/-- When all visible squarefree prime factors fit simultaneously below Y,
the entire long divisor contribution of w is nonpositive. -/
theorem long_divisor_row_nonpos {w Y : ℕ} (hw : 1 ≤ w) (hfits : smallPrimeProduct w Y ≤ Y) :
    (∑ d ∈ w.divisors.filter (fun d => Y < d), mangoldtDivisorWeight w d) ≤ 0 := by
  by_cases hw1 : w = 1
  · simp [hw1,mangoldtDivisorWeight]
  apply (long_divisor_row_le_smooth_divisors (by omega : 1 < w)).trans_eq
  apply sum_eq_zero
  intro d hd
  obtain ⟨hdr,hY⟩ := mem_filter.mp hd
  exact False.elim (hY.not_ge ((Nat.le_of_dvd (smallPrimeProduct_pos w Y)
    (Nat.mem_divisors.mp hdr).1).trans hfits))

noncomputable def overflowPrimeBlock (N D : ℕ) (cut : ℕ → ℕ → Prop) : ℝ :=
      ∑ uv ∈ switchPairs N cut,
        let a := uv.1*uv.2
        ∑ w ∈ (rowIntegers N a).filter (fun w => D/a < smallPrimeProduct w (D/a)),
          (∑ d ∈ w.divisors.filter (fun d => D < a*d), mangoldtDivisorWeight w d) *
            primeIndicator (N-a*w)

/-- Only rows whose short prime factors have product above D/a can
increase this upper bound. The reflected prime test is preserved. -/
theorem divisorPrimeBlock_le_overflow_rows (N D : ℕ) (cut : ℕ → ℕ → Prop) :
    divisorPrimeBlock N cut (fun a d => D < a*d) ≤ overflowPrimeBlock N D cut := by
  classical
  unfold divisorPrimeBlock overflowPrimeBlock
  apply sum_le_sum
  intro uv huv
  let a := uv.1*uv.2
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
  have ha : 0 < a := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
  dsimp only
  rw [sum_filter]
  apply sum_le_sum
  intro w hw
  by_cases h : D/a < smallPrimeProduct w (D/a)
  · rw [ite_eq_left h]
    apply le_of_eq
    congr 1
    simp only [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases hcut : D < uv.1*uv.2*d <;> simp [hcut]
  · rw [ite_eq_right h]
    have htest (d : ℕ) : D < uv.1*uv.2*d ↔ D/a < d := by
      rw [Nat.div_lt_iff_lt_mul ha,Nat.mul_comm d a]
    apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold primeIndicator; split <;> norm_num)
    have hrow := long_divisor_row_nonpos
      ((Nat.succ_le_succ (Nat.zero_le _)).trans (mem_Icc.mp hw).1) (le_of_not_gt h)
    simpa only [sum_filter,htest] using hrow

#print axioms long_divisor_row_identity
#print axioms long_divisor_row_le_smooth_divisors
#print axioms long_divisor_row_nonpos
#print axioms divisorPrimeBlock_le_overflow_rows

/-- An alternative upper-bound target on actual reflected primes. -/
theorem blue_count_main_le_overflow_rows :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N)
          (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1) ≤
        overflowPrimeBlock N ⌊blueLogLevel N B⌋₊ (blueCut N) + ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  obtain ⟨B,hB,hClose⟩ := blue_count_main_logLevel_tail
  refine ⟨B,hB,fun ε hε => ?_⟩
  filter_upwards [hClose (ε/2) (half_pos hε),long_block_modulus_error_eventually_le (ε/2) (half_pos hε),
    rpow_eventually_le_blueLogLevel B (9/20) (by norm_num),eventually_ge_atTop (32 : ℕ)]
    with N hE hBlock hLevel hN hEven
  let D := ⌊blueLogLevel N B⌋₊
  have hD : (D : ℝ) ≤ blueLogLevel N B :=
    Nat.floor_le ((Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hLevel)
  have hA := hE hEven D (Nat.floor_mono hLevel) hD
  dsimp only at hA
  rw [← long_modulus_sum_eq_reduced] at hA
  have hZ := hBlock D (blueCut N) (fun u a ha =>
    ⟨ha.1,(Nat.le_self_pow (by decide : 2 ≠ 0) a).trans (blueCut_square (by omega) ha)⟩)
  have hUpper := divisorPrimeBlock_le_overflow_rows N D (blueCut N)
  dsimp only [D] at hA hZ hUpper
  linarith only [(abs_le.mp hA).2,(abs_le.mp hZ).1,hUpper]

#print axioms blue_count_main_le_overflow_rows


/-- With two visible primes p,q whose product crosses the cutoff, the entire
row residual is exactly the logarithmic weight of the complementary factor. -/
theorem long_divisor_row_two_primes {w Y p q : ℕ} (hw : 1 < w) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpY : p ≤ Y) (hqY : q ≤ Y) (hY : Y < p*q)
    (hr : smallPrimeProduct w Y = p*q) :
    (∑ d ∈ w.divisors.filter (fun d => Y < d), mangoldtDivisorWeight w d) =
      Real.log (w/(p*q) : ℕ)/Real.log (w : ℝ) := by
  have h1 : 1 < p*q := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hq.pos)
  have hdw : p*q ∣ w := hr ▸ smallPrimeProduct_dvd w Y
  have hnp : ¬IsPrimePow (p*q) := by
    rintro h
    obtain ⟨s,k,hs,_,he⟩ := (isPrimePow_nat_iff _).mp h
    have hp' : p ∣ s^k := he ▸ dvd_mul_right p q
    have hq' : q ∣ s^k := he ▸ dvd_mul_left q p
    exact hpq (((Nat.prime_dvd_prime_iff_eq hp hs).mp (hp.dvd_of_dvd_pow hp')).trans
      ((Nat.prime_dvd_prime_iff_eq hq hs).mp (hq.dvd_of_dvd_pow hq')).symm)
  have hset : (p*q).divisors.filter (fun d => Y < d) = {p*q} := by
    ext d
    constructor
    · intro hd
      obtain ⟨hd,hbig⟩ := mem_filter.mp hd
      obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
      rcases (Nat.dvd_prime hp).mp hi with rfl | rfl <;>
        rcases (Nat.dvd_prime hq).mp hj with rfl | rfl <;> simp_all <;> omega
    · intro hd
      have he := mem_singleton.mp hd
      subst d
      exact mem_filter.mpr ⟨Nat.mem_divisors_self _ (by omega),hY⟩
  have hco := (Nat.coprime_primes hp hq).mpr hpq
  have hMu : moebius (p*q) = 1 := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hco,moebius_apply_prime hp,moebius_apply_prime hq]
    norm_num
  have hEq := long_divisor_row_identity (Y := Y) hw
  dsimp only at hEq
  rw [hr,hset] at hEq
  simpa only [normalizedMangoldt,vonMangoldt_eq_zero_iff.mpr hnp,
    vonMangoldt_eq_zero_iff.mpr (fun h => hnp (h.dvd hdw h1.ne')),ite_eq_right h1.ne',
    zero_add,zero_div,sub_zero,sum_singleton,mangoldtDivisorWeight,hMu,Int.cast_one,one_mul] using hEq

#print axioms long_divisor_row_two_primes

/-- A genuine Blue divisor row with a prime reflection and a positive long residual.
The short modulus cutoff D=4495 is below the square root and has D/(29*31)=5. -/
theorem blue_positive_divisor_row :
    Even (20205032 : ℕ) ∧ blueCut 20205032 29 (29*31) ∧
    (29*31 : ℕ).Coprime 20205032 ∧ (29 : ℕ).Prime ∧ (31 : ℕ).Prime ∧
    10515 ∈ rowIntegers 20205032 (29*31) ∧ (20205032-29*31*10515 : ℕ).Prime ∧
    (4495 : ℕ)^2 ≤ 20205032 ∧
    0 < ∑ d ∈ (10515 : ℕ).divisors.filter (fun d => 4495/(29*31) < d),
      mangoldtDivisorWeight 10515 d := by
  refine ⟨by decide,by unfold blueCut; decide +kernel,by decide,by norm_num,by norm_num,?_,?_,by decide,?_⟩
  · norm_num [rowIntegers]
  · norm_num
  · have h := long_divisor_row_two_primes (w := 10515) (Y := 5) (p := 3) (q := 5)
      (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel)
    change 0 < ∑ d ∈ (10515 : ℕ).divisors.filter (fun d => 5 < d), mangoldtDivisorWeight 10515 d
    rw [h,show (10515/(3*5) : ℕ) = 701 by decide]
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

#print axioms blue_positive_divisor_row


/-- A positive row from two visible primes crosses the BV cutoff at a modulus
below N^(3/5). Indeed a*(a*p*q) ≤ D², whereas a^5 > N² in the Blue box. -/
theorem blue_two_prime_crossing_modulus {N u v D p q : ℕ} (hc : blueCut N u (u*v))
    (huv : u < v) (hp : 0 < p) (hq : 0 < q) (hD : D^2 ≤ N)
    (hpY : p ≤ D/(u*v)) (hqY : q ≤ D/(u*v)) (hY : D/(u*v) < p*q) :
    D < (u*v)*(p*q) ∧ ((u*v)*(p*q))^5 < N^3 := by
  let a := u*v
  have hu0 : 0 < u := Nat.pos_of_ne_zero (fun hz => by have h := hc.1; simp [hz] at h)
  have ha : 0 < a := Nat.mul_pos hu0 (by omega)
  have hap : p*a ≤ D := (Nat.le_div_iff_mul_le ha).mp hpY
  have haq : q*a ≤ D := (Nat.le_div_iff_mul_le ha).mp hqY
  have hbudget : a*(a*(p*q)) ≤ N := calc
    _ = (p*a)*(q*a) := by ring
    _ ≤ D*D := Nat.mul_le_mul hap haq
    _ ≤ N := by simpa [pow_two] using hD
  have hu := hc.1
  have hv := hu.trans_le (Nat.pow_le_pow_left huv.le 5)
  have ha5 : N^2 < a^5 := by
    dsimp [a]
    rw [mul_pow,pow_two]
    exact Nat.mul_lt_mul_of_lt_of_le hu hv.le (by omega)
  have hN : 0 < N := (Nat.mul_pos ha (Nat.mul_pos ha (Nat.mul_pos hp hq))).trans_le hbudget
  have hpow := Nat.pow_le_pow_left hbudget 5
  rw [mul_pow] at hpow
  refine ⟨by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul ha).mp hY,?_⟩
  by_contra! h
  have hbad := Nat.mul_lt_mul_of_lt_of_le ha5 h (pow_pos (Nat.mul_pos ha (Nat.mul_pos hp hq)) 5)
  rw [show N^2*N^3 = N^5 by ring] at hbad
  exact (not_lt_of_ge hpow) hbad

#print axioms blue_two_prime_crossing_modulus

private theorem split_prime_divisor_sum {p s : ℕ} (hp : p.Prime) (hs : 0 < s)
    (hc : p.Coprime s) (F : ℕ → ℝ) :
    ∑ d ∈ (p*s).divisors,F d = ∑ d ∈ s.divisors,(F d + F (p*d)) := by
  classical
  let B := s.divisors.image (fun d => p*d)
  have he : (p*s).divisors = s.divisors ∪ B := by
    ext d
    constructor
    · intro hd
      obtain ⟨x,y,hx,hy,hxy⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
      rcases (Nat.dvd_prime hp).mp hx with rfl | rfl
      · exact mem_union_left _ (Nat.mem_divisors.mpr ⟨by simpa [hxy] using hy,hs.ne'⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨y,Nat.mem_divisors.mpr ⟨hy,hs.ne'⟩,hxy.symm⟩)
    · intro hd
      refine Nat.mem_divisors.mpr ⟨?_,(Nat.mul_pos hp.pos hs).ne'⟩
      rcases mem_union.mp hd with h | h
      · exact (Nat.dvd_of_mem_divisors h).trans (dvd_mul_left ..)
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        exact Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hy)
  have hdis : Disjoint s.divisors B := by
    apply disjoint_left.mpr
    intro d hd hm
    obtain ⟨y,_,rfl⟩ := mem_image.mp hm
    exact (hp.coprime_iff_not_dvd.mp hc) ((dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors hd))
  rw [he,sum_union hdis,sum_add_distrib]
  congr 1
  exact sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)

/-- Pair each squarefree divisor not containing p with the one containing p.
In the interior d ≤ D/p the two logarithms leave just log p. Only the
boundary D/p < d ≤ D retains the cofactor logarithm. Applies to any number
of distinct visible primes and to arbitrary powers in n. -/
private theorem short_sum_paired_at_prime {n D p : ℕ} (hn : 1 < n) 
    (hp : p.Prime) (hpr : p ∣ smallPrimeProduct n D) :
    let s := smallPrimeProduct n D / p
    (∑ d ∈ n.divisors.filter (· ≤ D), mangoldtDivisorWeight n d) =
      ∑ d ∈ s.divisors.filter (· ≤ D), (moebius d:ℝ) *
        (if p*d ≤ D then Real.log (p:ℝ) else Real.log ((n/d:ℕ):ℝ)) / Real.log (n:ℝ) := by
  classical
  let R := smallPrimeProduct n D
  let s := R/p
  have hsR : Squarefree R := (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd
    (prod_dvd_prod_of_subset _ _ id (filter_subset _ _))
  have hps : p*s=R := Nat.mul_div_cancel' hpr
  have hcop : p.Coprime s := Nat.coprime_of_squarefree_mul (hps ▸ hsR)
  have hs : 0<s := Nat.pos_of_mul_pos_left (show 0 < p*s by rw [hps]; exact smallPrimeProduct_pos n D)
  let F := fun d => if d ≤ D then mangoldtDivisorWeight n d else 0
  let G := fun d : ℕ => (moebius d:ℝ) *
    (if p*d ≤ D then Real.log (p:ℝ) else Real.log ((n/d:ℕ):ℝ)) / Real.log (n:ℝ)
  have hpair (d : ℕ) (hd : d ∈ s.divisors) : F d + F (p*d) = if d ≤ D then G d else 0 := by
    have hdiv := Nat.dvd_of_mem_divisors hd
    have hd0 := Nat.pos_of_dvd_of_pos hdiv hs
    have d_le := Nat.le_mul_of_pos_left d hp.pos
    have hμ := isMultiplicative_moebius.map_mul_of_coprime (hcop.coprime_dvd_right hdiv)
    rw [moebius_apply_prime hp,neg_one_mul] at hμ
    by_cases hsmall : p*d ≤ D
    · have hdn : p*d ∣ n := (Nat.mul_dvd_mul_left p hdiv).trans (hps ▸ smallPrimeProduct_dvd n D)
      obtain ⟨k,hk⟩ := hdn
      have hk0 := Nat.pos_of_mul_pos_left (hk ▸ (Nat.zero_lt_one.trans hn))
      have hquot : n/d = p*k := by
        rw [hk,show p*d*k=d*(p*k) by ring,Nat.mul_div_cancel_left _ hd0]
      have hquot' : n/(p*d)=k := by rw [hk,Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hd0)]
      simp only [F,G,hsmall,d_le.trans hsmall,ite_true,mangoldtDivisorWeight,hquot,hquot',
        hμ,Int.cast_neg,Nat.cast_mul,Real.log_mul
          (by exact_mod_cast hp.ne_zero : (p:ℝ) ≠ 0) (by exact_mod_cast hk0.ne' : (k:ℝ) ≠ 0)]
      ring
    · by_cases hshort : d ≤ D <;> simp [F,G,hsmall,hshort,mangoldtDivisorWeight]
  change (∑ d ∈ n.divisors.filter (· ≤ D),mangoldtDivisorWeight n d) =
    ∑ d ∈ s.divisors.filter (· ≤ D), G d
  rw [short_divisors_eq_small_product (Nat.zero_lt_one.trans hn),sum_filter,sum_filter]
  change ∑ d ∈ R.divisors,F d = _
  rw [← hps,split_prime_divisor_sum hp hs hcop]
  exact sum_congr rfl hpair

private theorem not_prime_power_of_visible_overflow {n D : ℕ} (hD : 1 ≤ D)
    (hcross : D < smallPrimeProduct n D) : ¬ IsPrimePow n := by
  let R := smallPrimeProduct n D
  let A := n.primeFactors.filter (· ≤ D)
  have hR : 1 < R := hD.trans_lt hcross
  have hfac : R.primeFactors = A := Nat.primeFactors_prod (fun _ h =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)
  have hRD : ¬ R.Prime := by
    intro h
    have hm : R ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨h,dvd_rfl,h.ne_zero⟩
    rw [hfac] at hm
    exact hcross.not_ge (mem_filter.mp hm).2
  have hsR : Squarefree R := (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd
    (prod_dvd_prod_of_subset _ _ id (filter_subset _ _))
  exact fun h => hRD (Nat.squarefree_and_prime_pow_iff_prime.mp
    ⟨hsR,h.dvd (smallPrimeProduct_dvd n D) hR.ne'⟩)

theorem visible_prime_paired_short_sum {n D p : ℕ} (hn : 1 < n) (hD : 1 ≤ D)
    (hcross : D < smallPrimeProduct n D) (hp : p.Prime) (hpr : p ∣ smallPrimeProduct n D) :
    let s := smallPrimeProduct n D / p
    (∑ d ∈ n.divisors.filter (D < ·), mangoldtDivisorWeight n d) =
      -(∑ d ∈ s.divisors.filter (· ≤ D), (moebius d:ℝ) *
        (if p*d ≤ D then Real.log (p:ℝ) else Real.log ((n/d:ℕ):ℝ)) / Real.log (n:ℝ)) := by
  have h := sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ D) (mangoldtDivisorWeight n)
  rw [← normalizedMangoldt_eq_divisor_sum, normalizedMangoldt,
    vonMangoldt_eq_zero_iff.mpr (not_prime_power_of_visible_overflow hD hcross),
    zero_div, short_sum_paired_at_prime hn hp hpr] at h
  simp only [not_le] at h
  dsimp only
  linarith only [h]

#print axioms visible_prime_paired_short_sum

/-- The short divisor domain can be taken to be the common interval [1,D].
The only arithmetic conditions on d are d ∣ n and p ∤ d. -/
private theorem short_interval_at_prime {n D p : ℕ} (hn : 1 < n) 
    (hp : p.Prime) (hpr : p ∣ smallPrimeProduct n D) :
    (∑ d ∈ n.divisors.filter (· ≤ D), mangoldtDivisorWeight n d) =
      ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ n ∧ ¬ p ∣ d), (moebius d:ℝ) *
        (if p*d ≤ D then Real.log (p:ℝ) else Real.log ((n/d:ℕ):ℝ)) / Real.log (n:ℝ) := by
  classical
  let R := smallPrimeProduct n D
  let s := R/p
  have hps : p*s = R := Nat.mul_div_cancel' hpr
  have hsR : Squarefree R := (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd
    (prod_dvd_prod_of_subset _ _ id (filter_subset _ _))
  have hcop := Nat.coprime_of_squarefree_mul (show Squarefree (p*s) by rwa [hps])
  have hs : 0 < s := Nat.pos_of_mul_pos_left (show 0 < p*s by rw [hps]; exact smallPrimeProduct_pos ..)
  have hsn : s ∣ n := (dvd_mul_left s p).trans (show p*s ∣ n by rw [hps]; exact smallPrimeProduct_dvd ..)
  rw [short_sum_paired_at_prime hn hp hpr]
  apply sum_subset
  · intro d hd
    obtain ⟨hm,hb⟩ := mem_filter.mp hd
    have hds : d ∣ s := Nat.dvd_of_mem_divisors hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hds hs,hb⟩,
      hds.trans hsn,fun h => (hp.coprime_iff_not_dvd.mp hcop) (h.trans hds)⟩
  · intro d hd hout
    obtain ⟨hb,hdn,hpd⟩ := mem_filter.mp hd
    have hdD := (mem_Icc.mp hb).2
    have hns : ¬Squarefree d := by
      intro hsq
      have hdr : d ∣ R := small_squarefree_dvd (Nat.zero_lt_one.trans hn) hdn hdD hsq
      rw [← hps] at hdr
      have hds := (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdr
      exact hout (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hds,hs.ne'⟩,hdD⟩)
    simp only [moebius_eq_zero_of_not_squarefree hns,Int.cast_zero,zero_mul,zero_div]

/-- A fixed small prime dividing n suffices on its entire progression, including prime powers. -/
theorem fixed_prime_tail_interval {n D p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hpD : p ≤ D) (hpn : p ∣ n) :
    (∑ d ∈ n.divisors.filter (D < ·), mangoldtDivisorWeight n d) =
      normalizedMangoldt n - (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ n ∧ ¬ p ∣ d), (moebius d:ℝ) *
        (if p*d ≤ D then Real.log (p:ℝ) else Real.log ((n/d:ℕ):ℝ)) / Real.log (n:ℝ)) := by
  have hm : p ∈ n.primeFactors.filter (· ≤ D) := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,(Nat.zero_lt_one.trans hn).ne'⟩,hpD⟩
  have hpr : p ∣ smallPrimeProduct n D := dvd_prod_of_mem id hm
  have h := sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ D) (mangoldtDivisorWeight n)
  rw [← normalizedMangoldt_eq_divisor_sum,short_interval_at_prime hn hp hpr] at h
  simp only [not_le] at h
  linarith only [h]

#print axioms fixed_prime_tail_interval

theorem visible_prime_paired_interval {n D p : ℕ} (hn : 1 < n) (hD : 1 ≤ D)
    (hcross : D < smallPrimeProduct n D) (hp : p.Prime) (hpr : p ∣ smallPrimeProduct n D) :
    (∑ d ∈ n.divisors.filter (D < ·), mangoldtDivisorWeight n d) =
      -(∑ d ∈ (Icc 1 D).filter (fun d => d ∣ n ∧ ¬ p ∣ d), (moebius d:ℝ) *
        (if p*d ≤ D then Real.log (p:ℝ) else Real.log ((n/d:ℕ):ℝ)) / Real.log (n:ℝ)) := by
  have hfac : (smallPrimeProduct n D).primeFactors = n.primeFactors.filter (· ≤ D) :=
    Nat.primeFactors_prod (fun q h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)
  have hm : p ∈ (smallPrimeProduct n D).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,hpr,(smallPrimeProduct_pos n D).ne'⟩
  rw [hfac] at hm
  rw [fixed_prime_tail_interval hn hp (mem_filter.mp hm).2 (hpr.trans (smallPrimeProduct_dvd n D)),
    normalizedMangoldt, vonMangoldt_eq_zero_iff.mpr (not_prime_power_of_visible_overflow hD hcross),
    zero_div, zero_sub]

#print axioms visible_prime_paired_interval

end RoughFifthSwitch
