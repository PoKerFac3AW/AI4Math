import RoughFifthBlueReverseTail

open Finset Filter ArithmeticFunction

namespace RoughFifthSwitch

/-- Only squarefree products of visible primes exceeding D occur in this sum. -/
noncomputable def visibleTail (n D : ℕ) : ℝ :=
  ∑ d ∈ (smallPrimeProduct n D).divisors.filter (fun d => D < d), mangoldtDivisorWeight n d

theorem smallPrimeProduct_eq_one_iff {n D : ℕ} (hn : 1 < n) :
    smallPrimeProduct n D = 1 ↔ D < n.minFac := by
  let S := n.primeFactors.filter (· ≤ D)
  have hpos (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  change (∏ p ∈ S, p) = 1 ↔ _
  constructor
  · intro h
    by_contra! hsmall
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hm : n.minFac ∈ S := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd _, by omega⟩, hsmall⟩
    have hd := Finset.dvd_prod_of_mem (fun p : ℕ => p) hm
    rw [h] at hd
    exact hp.not_dvd_one hd
  · intro h
    have hempty : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => by
      have hd := Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
      exact (not_le_of_gt h) ((Nat.minFac_le_of_dvd (hpos p hp).two_le hd).trans (mem_filter.mp hp).2))
    simp [hempty]

/-- The von Mangoldt term of the visible radical is supported on a single
visible prime. Repeated factors of the reflected number are permitted. -/
theorem visibleRadical_mangoldt (n D : ℕ) :
    vonMangoldt (smallPrimeProduct n D) =
      if (smallPrimeProduct n D).Prime then Real.log (smallPrimeProduct n D : ℝ) else 0 := by
  have hdiv : smallPrimeProduct n D ∣ ∏ p ∈ n.primeFactors, p :=
    prod_dvd_prod_of_subset _ _ id (filter_subset _ _)
  have hsq := (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd hdiv
  split_ifs with hp
  · exact vonMangoldt_apply_prime hp
  · exact vonMangoldt_eq_zero_iff.mpr (fun h => hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsq,h⟩))

/-- Exact local cost. A rough composite costs one; a single visible prime
costs log(p)/log(n); all other configurations cost zero. -/
noncomputable def reflectedSieveCost (n D : ℕ) : ℝ :=
  (if D < n.minFac ∧ ¬ n.Prime then (1 : ℝ) else 0) +
    (if (smallPrimeProduct n D).Prime then Real.log (smallPrimeProduct n D : ℝ) else 0) /
      Real.log (n : ℝ)

theorem prime_minus_short_eq_visible_minus_cost {n D : ℕ} (hn : 1 < n) (hD : D < n) :
    primeIndicator n - (∑ d ∈ n.divisors.filter (· ≤ D), mangoldtDivisorWeight n d) =
      visibleTail n D - reflectedSieveCost n D := by
  have hfull := sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ D) (mangoldtDivisorWeight n)
  simp only [not_le, ← normalizedMangoldt_eq_divisor_sum] at hfull
  have htail := long_divisor_row_identity (Y := D) hn
  dsimp only at htail
  rw [visibleRadical_mangoldt, add_div] at htail
  have hlog := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n)
  unfold visibleTail reflectedSieveCost primeIndicator
  by_cases hR : D < n.minFac
  · have hprod := (smallPrimeProduct_eq_one_iff hn).mpr hR
    rw [ite_eq_left hprod, div_self hlog.ne'] at htail
    by_cases hp : n.Prime <;> simp only [hR, hp, not_true_eq_false, not_false_eq_true,
      true_and, ite_true, ite_false] <;> linarith only [hfull,htail]
  · have hprod := mt (smallPrimeProduct_eq_one_iff hn).mp hR
    have hp : ¬ n.Prime := fun h => hR (h.minFac_eq.symm ▸ hD)
    rw [ite_eq_right hprod, zero_div] at htail
    simp only [hp, hR, false_and, ite_false, zero_add]
    linarith only [hfull,htail]

noncomputable def blueSieveBalance (N D : ℕ) : ℝ :=
  ∑ t ∈ switchBox N (blueCut N),
    (visibleTail (reflected N t) D - reflectedSieveCost (reflected N t) D)

/-- This identity uses the prime indicator itself, including on prime powers. -/
theorem blue_prime_count_sub_short_exact {N D : ℕ} (hN : 32 ≤ N) (hD : 3*D ≤ N) :
    (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
      reverseDivisorBlock N (· ≤ D) = blueSieveBalance N D := by
  classical
  let F := fun t : Triple =>
    ∑ d ∈ (reflected N t).divisors.filter (· ≤ D), mangoldtDivisorWeight (reflected N t) d
  have hS : (∑ t ∈ switchBox N (blueCut N), F t) = reverseDivisorBlock N (· ≤ D) := by
    rw [blue_sum_eq_rows N hN]
    unfold reverseDivisorBlock
    apply sum_congr rfl
    intro uv _
    apply sum_congr rfl
    intro w _
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp [reflected, product]
  rw [← hS, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  have hi := (mem_filter.mp ht).2.2.2.2.2.2
  change 3 * (t.1 * t.2.1) * t.2.2 < 2*N at hi
  rw [Nat.mul_assoc] at hi
  have hcent : N < 3 * reflected N t := by unfold reflected product; omega
  exact prime_minus_short_eq_visible_minus_cost (by omega) (by omega)

private theorem quarter_pow_bounds (N : ℕ) :
    (reverseLevel N)^4 ≤ N ∧ N < (reverseLevel N + 1)^4 := by
  let x := (N:ℝ)^(1/4:ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx4 : x^4 = (N:ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hlo := pow_le_pow_left₀ (Nat.cast_nonneg ⌊x⌋₊) (Nat.floor_le hx) 4
  have hhi := pow_lt_pow_left₀ (Nat.lt_floor_add_one x) hx (by decide : 4 ≠ 0)
  rw [hx4] at hlo hhi
  constructor
  · exact_mod_cast hlo
  · exact_mod_cast hhi

/-- At the official cutoff each unit cost corresponds to precisely two or
three prime factors, counted with multiplicity. -/
theorem rough_composite_two_or_three {N n : ℕ} (hn : 1 < n) (hnN : n ≤ N)
    (hrough : reverseLevel N < n.minFac) (hcomp : ¬ n.Prime) :
    n.primeFactorsList.length = 2 ∨ n.primeFactorsList.length = 3 := by
  let k := reverseLevel N + 1
  have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
  have hpow : k^n.primeFactorsList.length ≤ n := calc
    _ ≤ n.primeFactorsList.prod := List.pow_length_le_prod _ _ (fun p hp =>
      (show k ≤ n.minFac from hrough).trans (Nat.minFac_le_of_dvd
        (Nat.prime_of_mem_primeFactorsList hp).two_le (Nat.dvd_of_mem_primeFactorsList hp)))
    _ = _ := hprod
  have hlt : n.primeFactorsList.length < 4 := by
    by_contra! h
    exact (not_lt_of_ge (((Nat.pow_le_pow_right (Nat.succ_pos _) h).trans hpow).trans hnN))
      (quarter_pow_bounds N).2
  have hlow : 2 ≤ n.primeFactorsList.length := by
    cases he : n.primeFactorsList with
    | nil => simp [he] at hprod; omega
    | cons p ps =>
      cases ps with
      | nil =>
        have hp := Nat.prime_of_mem_primeFactorsList (show p ∈ n.primeFactorsList by simp [he])
        simp [he] at hprod
        exact False.elim (hcomp (hprod ▸ hp))
      | cons q qs => simp
  omega

theorem blue_count_main_minus_balance (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      |(∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N)
          (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1) -
        blueSieveBalance N (reverseLevel N)| ≤ ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  filter_upwards [blue_reverse_short_official_main ε hε, eventually_ge_atTop (32:ℕ)] with N hm hN he
  have hD : 3*reverseLevel N ≤ N := by
    let D := reverseLevel N
    by_cases h : D ≤ 2
    · change 3*D ≤ N; omega
    · have h3 : 3 ≤ D := by omega
      have hsq := Nat.mul_le_mul_right D h3
      have hpow : D^2 ≤ D^4 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)
      exact hsq.trans ((by simpa [pow_two] using hpow : D*D ≤ D^4).trans (quarter_pow_bounds N).1)
  rw [← blue_prime_count_sub_short_exact hN hD, sub_sub_sub_cancel_left]
  exact hm he

#print axioms prime_minus_short_eq_visible_minus_cost
#print axioms rough_composite_two_or_three
#print axioms blue_prime_count_sub_short_exact
#print axioms blue_count_main_minus_balance

/-- Two distinct visible primes and one larger prime give a positive
long term exactly when the pair product crosses the cutoff. -/
theorem reverse_tail_crossing_triple {p q r D : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpD : p ≤ D) (hqD : q ≤ D) (hDr : D < r) (hcross : D < p*q) :
    reverseTailRow (p*q*r) D = Real.log (r:ℝ) / Real.log ((p*q*r:ℕ):ℝ) := by
  have hv : smallPrimeProduct (p*q*r) D = p*q := by
    unfold smallPrimeProduct
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, hr.primeFactors]
    have hf : (({p} ∪ {q} ∪ {r} : Finset ℕ).filter (· ≤ D)) = {p,q} := by
      ext x
      simp only [mem_filter, mem_union, mem_singleton, mem_insert]
      constructor
      · rintro ⟨(h|h)|h,hx⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hDr.not_ge (h ▸ hx))
      · rintro (rfl|rfl) <;> simp [hpD,hqD]
    rw [hf,prod_pair hpq]
  have hpqpos := Nat.mul_pos hp.pos hq.pos
  have hn : 1 < p*q*r := hr.one_lt.trans_le (Nat.le_mul_of_pos_left _ hpqpos)
  have h := long_divisor_row_two_primes hn hp hq hpq hpD hqD hcross hv
  simpa only [reverseTailRow, Nat.mul_div_cancel_left _ hpqpos] using h

/-- A positive reflected long term in the genuine Blue box, at exactly
the quarter-power cutoff used in the comparison with the official main term. -/
theorem blue_quarter_positive_reflection :
    Even (13017330 : ℕ) ∧ (29,31,7001) ∈ switchBox 13017330 (blueCut 13017330) ∧
    reverseLevel 13017330 = 60 ∧
    0 < reverseTailRow (reflected 13017330 (29,31,7001)) (reverseLevel 13017330) := by
  have hD : reverseLevel 13017330 = 60 := by
    obtain ⟨hlo,hhi⟩ := quarter_pow_bounds 13017330
    by_contra! h
    rcases lt_or_gt_of_ne h with h | h
    · have h' := Nat.pow_le_pow_left (show reverseLevel 13017330 + 1 ≤ 60 by omega) 4
      omega
    · have h' := Nat.pow_le_pow_left (show 61 ≤ reverseLevel 13017330 by omega) 4
      omega
  refine ⟨by decide, ?_, hD, ?_⟩
  · norm_num [switchBox, blueCut]
  · rw [hD]
    change 0 < reverseTailRow (11*13*47017) 60
    rw [reverse_tail_crossing_triple (p := 11) (q := 13) (r := 47017)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

#print axioms reverse_tail_crossing_triple
#print axioms blue_quarter_positive_reflection

/-- The reflected long sum on *every* semiprime, including a prime square,
has nonpositive sign for any cutoff D ≥ 1. -/
theorem reverse_tail_semiprime_nonpos {p q D : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hD : 1 ≤ D) : reverseTailRow (p*q) D ≤ 0 := by
  apply sum_nonpos
  intro d hd
  obtain ⟨hm, hg⟩ := mem_filter.mp hd
  have hdiv := (Nat.mem_divisors.mp hm).1
  obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  have primeWeight (s : ℕ) (hs : s.Prime) : mangoldtDivisorWeight (p*q) s ≤ 0 := by
    unfold mangoldtDivisorWeight
    rw [moebius_apply_prime hs]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.log_natCast_nonneg _))
      (Real.log_natCast_nonneg _)
  rcases (Nat.dvd_prime hp).mp hi with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hj with rfl | rfl
  · simp at hg; omega
  · simpa using primeWeight _ hq
  · simpa using primeWeight _ hp
  · simp [mangoldtDivisorWeight, Nat.div_self (Nat.mul_pos hp.pos hq.pos)]

private theorem triple_visible_radical {p q r D : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≤ q) (hDr : D < r) :
    smallPrimeProduct (p*q*r) D =
      if q ≤ D then (if p = q then p else p*q) else if p ≤ D then p else 1 := by
  unfold smallPrimeProduct
  rw [Nat.primeFactors_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, hr.primeFactors]
  simp only [filter_union,filter_singleton]
  by_cases hqD : q ≤ D
  · have hpD := hpq.trans hqD
    by_cases heq : p = q
    · subst q
      simp [hpD,hDr.not_ge]
    · simp [hpD,hqD,hDr.not_ge,heq]
  · by_cases hpD : p ≤ D <;> simp [hpD,hqD,hDr.not_ge]

/-- For three ordered prime factors, all remaining sign decisions are
explicit if the largest exceeds D. This includes repeated prime factors. -/
theorem reverse_tail_triple_pos_iff {p q r D : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≤ q) (hDr : D < r) (hD : 1 ≤ D) :
    0 < reverseTailRow (p*q*r) D ↔ p ≠ q ∧ q ≤ D ∧ D < p*q := by
  have hrad := triple_visible_radical hp hq hr hpq hDr
  have hn : 1 ≤ p*q*r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  constructor
  · intro hpos
    have hov : D < smallPrimeProduct (p*q*r) D := lt_of_not_ge (fun h =>
      (long_divisor_row_nonpos hn h).not_gt hpos)
    rw [hrad] at hov
    by_cases hqD : q ≤ D
    · rw [ite_eq_left hqD] at hov
      by_cases heq : p = q
      · rw [ite_eq_left heq] at hov
        exact False.elim (hov.not_ge (hpq.trans hqD))
      · exact ⟨heq,hqD,by simpa [heq] using hov⟩
    · by_cases hpD : p ≤ D <;> simp [hqD,hpD] at hov <;> omega
  · rintro ⟨hne,hqD,hcross⟩
    rw [reverse_tail_crossing_triple hp hq hr hne (hpq.trans hqD) hqD hDr hcross]
    have hn' : 1 < p*q*r := hr.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos hp.pos hq.pos))
    exact div_pos (Real.log_pos (by exact_mod_cast hr.one_lt)) (Real.log_pos (by exact_mod_cast hn'))

/-- The largest of three prime factors always exceeds the quarter cutoff in
the central window, so the preceding sign test covers the entire sector. -/
theorem blue_central_triple_pos_iff {N p q r : ℕ} (hN : 256 ≤ N)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≤ q) (hqr : q ≤ r)
    (hcent : N < 3*(p*q*r)) :
    0 < reverseTailRow (p*q*r) (reverseLevel N) ↔
      p ≠ q ∧ q ≤ reverseLevel N ∧ reverseLevel N < p*q := by
  let D := reverseLevel N
  obtain ⟨hlo,hhi⟩ := quarter_pow_bounds N
  have hD : 3 ≤ D := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left (show D+1 ≤ 3 by omega) 4
    change N < (D+1)^4 at hhi
    omega
  apply reverse_tail_triple_pos_iff hp hq hr hpq _ (by omega : 1 ≤ D)
  by_contra! hrD
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (hpq.trans (hqr.trans hrD)) (hqr.trans hrD)) hrD
  have hbad : 3*(p*q*r) ≤ D^4 := calc
    _ ≤ D*(D*D*D) := Nat.mul_le_mul hD hprod
    _ = _ := by ring
  exact (not_lt_of_ge (hbad.trans hlo)) hcent

#print axioms reverse_tail_semiprime_nonpos
#print axioms reverse_tail_triple_pos_iff
#print axioms blue_central_triple_pos_iff

end RoughFifthSwitch
