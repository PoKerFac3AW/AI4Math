import RoughFifthBlueCommonPrime

open Finset
namespace RoughFifthSwitch

/-- If two other multiplicative blocks both exceed the quarter cutoff, the
column r is separated from the original prime w by a full power of N.
This applies to n=(pq)*s*r and n=P*s*r with pq>D or P>D. -/
theorem blue_three_blocks_separated {N m r s J : ℕ} {t : Triple}
    (ht : t ∈ switchBox N (blueCut N)) (hfac : m*s*r=reflected N t)
    (hm : reverseLevel N < m) (hs : reverseLevel N < s) (hJ : (3*J)^12 ≤ N) :
    J*r < t.2.2 := by
  classical
  let D := reverseLevel N
  let a := t.1*t.2.1
  let w := t.2.2
  have hsr : (D+1)^2*r ≤ N := calc
    _ ≤ m*s*r := Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.mul_le_mul hm hs)
    _ = reflected N t := hfac
    _ ≤ N := Nat.sub_le ..
  have hr : r < (D+1)^2 := by
    by_contra! h
    have hbad : (D+1)^4 ≤ N := calc
      _ = (D+1)^2*(D+1)^2 := by ring
      _ ≤ (D+1)^2*r := Nat.mul_le_mul_left _ h
      _ ≤ _ := hsr
    exact (quarter_pow_bounds N).2.not_ge hbad
  have hr₂ : r^2 ≤ N := by
    rw [pow_two]
    exact (Nat.mul_le_mul_right _ hr.le).trans hsr
  obtain ⟨_,_,_,hcut,_,hlo,_⟩ := mem_filter.mp ht
  have ha : a^12 ≤ N^5 := hcut.2.2
  have hlow : N < a*(3*w) := by simpa only [a,w,mul_comm,mul_left_comm,mul_assoc] using hlo
  have hw : N^7 < (3*w)^12 := by
    have h := Nat.pow_lt_pow_left hlow (by decide : 12 ≠ 0)
    rw [mul_pow] at h
    apply Nat.lt_of_mul_lt_mul_left (a := N^5)
    calc
      N^5*N^7 = N^12 := by ring
      _ < a^12*(3*w)^12 := h
      _ ≤ N^5*(3*w)^12 := Nat.mul_le_mul_right _ ha
  have htwelve : ((3*J)*r)^12 < (3*w)^12 := calc
    _ = (3*J)^12*(r^2)^6 := by ring
    _ ≤ N*N^6 := Nat.mul_le_mul hJ (Nat.pow_le_pow_left hr₂ 6)
    _ = N^7 := by ring
    _ < _ := hw
  have hlt : (3*J)*r < 3*w := lt_of_not_ge (fun h => htwelve.not_ge (Nat.pow_le_pow_left h 12))
  rw [Nat.mul_assoc] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Two distinct column primes above the quarter cutoff leave a small
cofactor in every row, on either side of the r/w split. -/
theorem blue_pair_cofactor_classes {N r s : ℕ} {t : Triple}
    (ht : t ∈ afterCloseTwoVisible N) (hr : r.Prime) (hs : s.Prime) (hrs : r < s)
    (hDr : reverseLevel N < r) (hrn : r ∣ reflected N t) (hsn : s ∣ reflected N t)
    (hc : logSquareCut N ≤ smallPrimeLimit (reverseLevel N)) (hc' : logSquareCut N ≤ reverseLevel N) :
    let D := reverseLevel N
    let m := reflected N t/(r*s)
    let S := afterCloseTwoVisible N
    let T := twoVisibleCrossings N S
    m < (D+1)^2 ∧
      (t ∈ T ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ D ∧ D < m ∧ m=p*q) ∧
      (t ∈ roughNegativeRows N (S \ T) ↔ m=1 ∨ (D < m ∧ m.Prime)) := by
  classical
  let D := reverseLevel N
  let n := reflected N t
  let m := n/(r*s)
  have hds : D < s := hDr.trans hrs
  have hd : r*s ∣ n := ((Nat.coprime_primes hr hs).mpr hrs.ne).mul_dvd_of_dvd_of_dvd hrn hsn
  have hfac : m*(r*s)=n := Nat.div_mul_cancel hd
  have hb : m < (D+1)^2 := by
    by_contra! h
    have hbad : (D+1)^4 ≤ n := calc
      _ = (D+1)^2*((D+1)*(D+1)) := by ring
      _ ≤ m*(r*s) := Nat.mul_le_mul h (Nat.mul_le_mul hDr hds)
      _ = _ := hfac
    exact (quarter_pow_bounds N).2.not_ge (hbad.trans (Nat.sub_le ..))
  have hsingle : n/r=m*s := by
    rw [← hfac,show m*(r*s)=(m*s)*r by ring,Nat.mul_div_cancel _ hr.pos]
  obtain ⟨hpos,hneg⟩ := blue_common_column_classes ht hr hDr hrn hc'
  refine ⟨hb,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hT
    have hcop (p : ℕ) (hp : p.Prime) (hle : p ≤ D) : p.Coprime (r*s) :=
      Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_primes hp hr).mpr (hle.trans_lt hDr).ne,
        (Nat.coprime_primes hp hs).mpr (hle.trans_lt hds).ne⟩
    obtain ⟨p,q,hp,hq,hpq,hqD,_,hDm,he,_,_⟩ := blue_positive_rough_divisor_data hT hcop hd hc hb
    exact ⟨p,q,hp,hq,hpq,hqD,hDm,he⟩
  · rintro ⟨p,q,hp,hq,hpq,hqD,hDm,hme⟩
    apply hpos.mpr
    refine ⟨p,q,hp,hq,hpq,hqD,hme ▸ hDm,?_⟩
    change smallPrimeProduct (n/r) D=p*q
    change m=p*q at hme
    rw [hsingle,hme]
    have hf : (({p} ∪ {q} ∪ {s} : Finset ℕ).filter (· ≤ D)) = {p,q} := by
      ext x
      simp only [mem_filter,mem_union,mem_singleton,mem_insert]
      constructor
      · rintro ⟨(h|h)|h,hle⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hds.not_ge (h ▸ hle))
      · rintro (rfl|rfl)
        · exact ⟨Or.inl (Or.inl rfl),hpq.le.trans hqD⟩
        · exact ⟨Or.inl (Or.inr rfl),hqD⟩
    unfold smallPrimeProduct
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hs.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors,hs.primeFactors,
      hf,prod_pair hpq.ne]
  · intro hv
    by_cases hone : m=1
    · exact Or.inl hone
    right
    obtain ⟨_,hn,hrough,_⟩ := mem_filter.mp hv
    have hmin := Nat.minFac_prime hone
    have hmn : m ∣ n := hfac ▸ dvd_mul_right m (r*s)
    have hDmin : D < m.minFac := hrough.trans_le
      (Nat.minFac_le_of_dvd hmin.two_le ((Nat.minFac_dvd m).trans hmn))
    have hm0 : 0 < m := Nat.pos_of_mul_pos_right (show 0 < m*(r*s) by rw [hfac]; exact Nat.zero_lt_one.trans hn)
    refine ⟨hDmin.trans_le (Nat.minFac_le hm0),?_⟩
    by_contra hcomp
    exact hb.not_ge ((Nat.pow_le_pow_left hDmin 2).trans (Nat.minFac_sq_le_self hm0 hcomp))
  · intro hm
    apply hneg.mpr
    change 1 < n/r ∧ D < (n/r).minFac
    rw [hsingle]
    rcases hm with hone | ⟨hDm,hmp⟩
    · change m=1 at hone
      simpa only [hone,one_mul,hs.minFac_eq] using And.intro hs.one_lt hds
    · have hgt := hmp.one_lt.trans_le (Nat.le_mul_of_pos_right m hs.pos)
      refine ⟨hgt,?_⟩
      have hp := Nat.minFac_prime hgt.ne'
      rcases hp.dvd_mul.mp (Nat.minFac_dvd (m*s)) with h | h
      · rwa [(Nat.prime_dvd_prime_iff_eq hp hmp).mp h]
      · rwa [(Nat.prime_dvd_prime_iff_eq hp hs).mp h]

/-- Each r contributes to exactly card(A)-1 unordered pairs. -/
private theorem sum_unordered_pair_logs (A : Finset ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ A, ∑ s ∈ A, if r<s then f r+f s else 0) =
      ((A.card-1:ℕ):ℝ)*(∑ r ∈ A, f r) := by
  classical
  calc
    _ = (∑ r ∈ A, ∑ s ∈ A, if r<s then f r else 0) +
        (∑ r ∈ A, ∑ s ∈ A, if r<s then f s else 0) := by
      simp only [ite_add_zero,sum_add_distrib]
    _ = ∑ r ∈ A, ∑ s ∈ A, if r ≠ s then f r else 0 := by
      conv_lhs => rhs; rw [sum_comm]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro r _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro s _
      rcases lt_trichotomy r s with h | rfl | h
      · simp [h,h.ne,h.not_gt]
      · simp
      · simp [h,h.ne',h.not_gt]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [← sum_filter]
      have he : A.filter (fun s => r ≠ s) = A.erase r := by ext s; simp [ne_comm,and_comm]
      rw [he,sum_const,card_erase_of_mem hr,nsmul_eq_mul]

/-- The actual mass of a row equals its sum over unordered pairs, divided
by k-1 for k large primes. This keeps the whole negative mass when k=3. -/
theorem blue_paired_row_mass (n : ℕ) (A : Finset ℕ) (hp : ∀ r ∈ A, Nat.Prime r)
    (hA : 2 ≤ A.card) :
    (∑ r ∈ A, Real.log (r:ℝ)/Real.log (n:ℝ)) =
      (∑ r ∈ A, ∑ s ∈ A, if r<s then Real.log ((r*s:ℕ):ℝ)/Real.log (n:ℝ) else 0) /
        ((A.card-1:ℕ):ℝ) := by
  classical
  have hn : ((A.card-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show A.card-1 ≠ 0 by omega)
  apply (eq_div_iff hn).mpr
  rw [mul_comm,← sum_unordered_pair_logs]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  simp only [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (hp r hr).ne_zero)
    (Nat.cast_ne_zero.mpr (hp s hs).ne_zero),add_div]

/-- Reindex a batch of actual prime columns row by row. Rows with at most
one column keep their full original weight. Other rows use unordered pairs. -/
noncomputable def pairedColumnMass (N : ℕ) (P : Finset ℕ) (S : Finset Triple) : ℝ :=
  ∑ t ∈ S, let n := reflected N t
    let A := P.filter (· ∣ n)
    if 2 ≤ A.card then
      (∑ r ∈ A, ∑ s ∈ A, if r<s then Real.log ((r*s:ℕ):ℝ)/Real.log (n:ℝ) else 0) / ((A.card-1:ℕ):ℝ)
    else ∑ r ∈ A, Real.log (r:ℝ)/Real.log (n:ℝ)

theorem blue_paired_column_mass (N : ℕ) (P : Finset ℕ) (hP : ∀ r ∈ P, Nat.Prime r) (S : Finset Triple) :
    (∑ r ∈ P, largePrimeColumn N r S) = pairedColumnMass N P S := by
  classical
  unfold largePrimeColumn pairedColumnMass
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  split_ifs with hA
  · rw [← sum_filter]
    have h := blue_paired_row_mass (reflected N t) (P.filter (· ∣ reflected N t))
      (fun r hr => hP r (mem_filter.mp hr).1) hA
    simpa only [sum_filter] using h
  · rfl

/-- Paired-column variant of the official statement with the remaining
signed rows preserved. -/
theorem blue_frozen_iff_paired_columns :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, Even N →
      let S := afterCloseTwoVisible N
      let T := twoVisibleCrossings N S
      let V := roughNegativeRows N (S \ T)
      let P := (Nat.primesLE N).filter (reverseLevel N < ·)
      pairedColumnMass N P T - pairedColumnMass N P V +
        ∑ t ∈ (S \ T) \ V, reverseTailRow (reflected N t) (reverseLevel N) ≤ ε*((roughWindow N).card:ℝ) := by
  rw [blue_frozen_iff_common_prime_balance]
  unfold commonPrimeBalance
  simp_rw [sum_sub_distrib,blue_paired_column_mass _ _ (fun r hr => (Nat.mem_primesLE.mp (mem_filter.mp hr).1).2)]

#print axioms blue_pair_cofactor_classes
#print axioms blue_three_blocks_separated
#print axioms blue_paired_row_mass
#print axioms blue_paired_column_mass
#print axioms blue_frozen_iff_paired_columns
end RoughFifthSwitch
