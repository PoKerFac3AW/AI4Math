import RoughFifthBlueReverseBalance

open Finset ArithmeticFunction

namespace RoughFifthSwitch

private theorem not_prime_power_of_two_divisors {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) :
    ¬ IsPrimePow n := by
  rintro h
  obtain ⟨s,k,hs,_,he⟩ := (isPrimePow_nat_iff n).mp h
  rw [← he] at hpn hqn
  exact hne (((Nat.prime_dvd_prime_iff_eq hp hs).mp (hp.dvd_of_dvd_pow hpn)).trans
    ((Nat.prime_dvd_prime_iff_eq hq hs).mp (hq.dvd_of_dvd_pow hqn)).symm)

private theorem visible_triple_divisors {p q r D : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hrD : r ≤ D) :
    (p*q*r).divisors.filter (fun d => D < d) =
      ({p*q,p*r,q*r,p*q*r} : Finset ℕ).filter (fun d => D < d) := by
  have hpD := hpq.le.trans (hqr.le.trans hrD)
  have hqD := hqr.le.trans hrD
  have h1D := hp.one_lt.le.trans hpD
  have hprod := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  ext d
  simp only [mem_filter, Nat.mem_divisors,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨hd,_⟩,hbig⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ha
    rcases (Nat.dvd_prime hp).mp hi with rfl|rfl <;>
      rcases (Nat.dvd_prime hq).mp hj with rfl|rfl <;>
      rcases (Nat.dvd_prime hr).mp hb with rfl|rfl <;> simp_all <;> omega
  · rintro ⟨he,h⟩
    refine ⟨⟨?_,hprod.ne'⟩,h⟩
    rcases he with rfl|rfl|rfl|rfl
    · exact dvd_mul_right .. 
    · exact ⟨q,by ring⟩
    · exact ⟨p,by ring⟩
    · exact dvd_rfl

/-- With exactly three distinct visible primes, inclusion-exclusion leaves
three pair weights and one triple weight. The cofactor k may repeat any of
the visible primes and may have arbitrarily many prime factors. -/
theorem reverse_tail_three_visible_formula {n p q r k D : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hrD : r ≤ D) (hk : 0 < k) (hn : n = p*q*r*k)
    (hrad : smallPrimeProduct n D = p*q*r) :
    reverseTailRow n D * Real.log (n:ℝ) =
      (if D < p*q then Real.log ((r*k:ℕ):ℝ) else 0) +
      (if D < p*r then Real.log ((q*k:ℕ):ℝ) else 0) +
      (if D < q*r then Real.log ((p*k:ℕ):ℝ) else 0) -
      (if D < p*q*r then Real.log (k:ℝ) else 0) := by
  have hpqr := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hn1 : 1 < n := hn ▸ hp.one_lt.trans_le
    (((Nat.le_mul_of_pos_right p hq.pos).trans (Nat.le_mul_of_pos_right _ hr.pos)).trans
      (Nat.le_mul_of_pos_right _ hk))
  have hR1 : 1 < p*q*r := hp.one_lt.trans_le
    ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ hr.pos))
  have hR := not_prime_power_of_two_divisors hp hq hpq.ne
    (show p ∣ p*q*r from ⟨q*r,by ring⟩) (show q ∣ p*q*r from ⟨p*r,by ring⟩)
  have hnp := not_prime_power_of_two_divisors hp hq hpq.ne
    (show p ∣ n from ⟨q*r*k,by rw [hn]; ring⟩) (show q ∣ n from ⟨p*r*k,by rw [hn]; ring⟩)
  have hrow := long_divisor_row_identity (Y:=D) hn1
  dsimp only at hrow
  rw [hrad,normalizedMangoldt,vonMangoldt_eq_zero_iff.mpr hnp,vonMangoldt_eq_zero_iff.mpr hR,
    ite_eq_right hR1.ne',zero_add,zero_div,sub_zero,zero_add,
    visible_triple_divisors hp hq hr hpq hqr hrD] at hrow
  unfold reverseTailRow
  rw [hrow, sum_filter, sum_mul]
  have hpr := hpq.trans hqr
  have h₁ : p*q < p*r := Nat.mul_lt_mul_of_pos_left hqr hp.pos
  have h₂ : p*r < q*r := Nat.mul_lt_mul_of_pos_right hpq hr.pos
  have h₃ : q*r < p*q*r := calc
    q*r = 1*(q*r) := by simp
    _ < p*(q*r) := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.mul_pos hq.pos hr.pos)
    _ = _ := by ring
  have hμ {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) :
      moebius (a*b) = 1 := by
    rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_primes ha hb).mpr hab.ne),
      moebius_apply_prime ha,moebius_apply_prime hb]; norm_num
  have hμ3 : moebius (p*q*r) = -1 := by
    rw [isMultiplicative_moebius.map_mul_of_coprime
      (((Nat.coprime_primes hp hr).mpr hpr.ne).mul_left ((Nat.coprime_primes hq hr).mpr hqr.ne)),
      hμ hp hq hpq,moebius_apply_prime hr,one_mul]
  have hl := (Real.log_pos (by exact_mod_cast hn1 : (1:ℝ)<n)).ne'
  have hpqk : n/(p*q) = r*k := by rw [hn,mul_assoc (p*q),Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hq.pos)]
  have hprk : n/(p*r) = q*k := by
    rw [show n = (p*r)*(q*k) by rw [hn]; ring,Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hr.pos)]
  have hqrk : n/(q*r) = p*k := by
    rw [show n = (q*r)*(p*k) by rw [hn]; ring,Nat.mul_div_cancel_left _ (Nat.mul_pos hq.pos hr.pos)]
  have hk' : n/(p*q*r) = k := by rw [hn,Nat.mul_div_cancel_left _ hpqr]
  simp only [sum_insert,mem_insert,mem_singleton,h₁.ne,(h₁.trans h₂).ne,((h₁.trans h₂).trans h₃).ne,
    h₂.ne,(h₂.trans h₃).ne,h₃.ne,or_self,not_false_eq_true,sum_singleton,ite_mul,zero_mul,
    mangoldtDivisorWeight,div_mul_cancel₀ _ hl,hμ hp hq hpq,hμ hp hr hpr,hμ hq hr hqr,hμ3,
    Int.cast_one,Int.cast_neg,one_mul,neg_mul,hpqk,hprk,hqrk,hk']
  split_ifs <;> ring

/-- A positive long term with three distinct visible factors occurs exactly
when the largest visible pair exceeds the cutoff, for every admissible cofactor. -/
theorem reverse_tail_three_visible_pos_iff {n p q r k D : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hrD : r ≤ D) (hk : 0 < k) (hn : n = p*q*r*k)
    (hrad : smallPrimeProduct n D = p*q*r) :
    0 < reverseTailRow n D ↔ D < q*r := by
  have h := reverse_tail_three_visible_formula hp hq hr hpq hqr hrD hk hn hrad
  have h₁ := Nat.mul_le_mul_left p hqr.le
  have h₂ := Nat.mul_le_mul_right r hpq.le
  have h₃ : q*r ≤ p*q*r := by
    simpa only [mul_assoc] using Nat.le_mul_of_pos_left (q*r) hp.pos
  have h4 : 1 < n := hn ▸ hp.one_lt.trans_le
    (((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ hr.pos)).trans
      (Nat.le_mul_of_pos_right _ hk))
  have hl := Real.log_pos (by exact_mod_cast h4 : (1:ℝ)<n)
  rw [← mul_pos_iff_of_pos_right hl, h]
  by_cases hbig : D < q*r
  · have hpk : Real.log ((p*k:ℕ):ℝ) = Real.log (p:ℝ)+Real.log (k:ℝ) := by
      rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hk.ne')]
    rw [ite_eq_left hbig,ite_eq_left (hbig.trans_le h₃),hpk]
    have hpos := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ)<p)
    have hA := Real.log_natCast_nonneg (r*k)
    have hB := Real.log_natCast_nonneg (q*k)
    split_ifs <;> constructor <;> intro <;> first | exact hbig | linarith
  · have ha := not_lt_of_ge (h₁.trans (h₂.trans (le_of_not_gt hbig)))
    have hb := not_lt_of_ge (h₂.trans (le_of_not_gt hbig))
    rw [ite_eq_right ha,ite_eq_right hb,ite_eq_right hbig]
    have hklog := Real.log_natCast_nonneg k
    split_ifs <;> constructor <;> intro hh <;> first | exact (hbig hh).elim | linarith only [hh,hklog]

#print axioms reverse_tail_three_visible_formula
#print axioms reverse_tail_three_visible_pos_iff

section
attribute [local irreducible] reverseTailRow

/-- An actual even input in the official box with a four-prime reflection
and positive long weight. The two largest visible primes are 5 and 7. -/
theorem blue_four_factor_positive_reflection :
    Even (149342:ℕ) ∧ (11,13,349) ∈ switchBox 149342 (blueCut 149342) ∧
    reflected 149342 (11,13,349) = 3*5*7*947 ∧ reverseLevel 149342 = 19 ∧
    0 < reverseTailRow (reflected 149342 (11,13,349)) (reverseLevel 149342) := by
  have hD : reverseLevel 149342 = 19 := by
    change ⌊(149342:ℝ)^(1/4:ℝ)⌋₊ = 19
    apply (Nat.floor_eq_iff (Real.rpow_nonneg (by norm_num) _)).mpr
    have hpow : ((149342:ℝ)^(1/4:ℝ))^4 = 149342 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤149342)]
      norm_num
    constructor
    · exact le_of_not_gt (fun h => by
        have := pow_lt_pow_left₀ h (Real.rpow_nonneg (by norm_num) _) (by decide : 4 ≠ 0)
        norm_num [hpow] at this)
    · exact lt_of_not_ge (fun h => by
        have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤(19:ℕ)+1) h 4
        norm_num [hpow] at this)
  refine ⟨by decide,by norm_num [switchBox,blueCut],by decide,hD,?_⟩
  rw [hD]
  change 0 < reverseTailRow 99435 19
  have hvis : smallPrimeProduct 99435 19 = 3*5*7 := by
    change smallPrimeProduct (3*5*7*947) 19 = _
    unfold smallPrimeProduct
    rw [Nat.primeFactors_mul (by decide : 3*5*7 ≠ 0) (by decide : 947 ≠ 0),
      Nat.primeFactors_mul (by decide : 3*5 ≠ 0) (by decide : 7 ≠ 0),
      Nat.primeFactors_mul (by decide : 3 ≠ 0) (by decide : 5 ≠ 0),
      (show Nat.Prime 3 by norm_num).primeFactors,(show Nat.Prime 5 by norm_num).primeFactors,
      (show Nat.Prime 7 by norm_num).primeFactors,(show Nat.Prime 947 by norm_num).primeFactors]
    decide
  have hcrit := reverse_tail_three_visible_pos_iff (n:=99435) (D:=19) (p:=3) (q:=5) (r:=7) (k:=947)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hvis
  exact Iff.mpr hcrit (by decide : 19 < 5*7)

#print axioms blue_four_factor_positive_reflection

end

end RoughFifthSwitch
