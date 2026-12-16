import RoughFifthBluePairDispersion

open Finset
namespace RoughFifthSwitch

/-- Above the bulk cutoff an actual column entry has weight exactly -1
when the reflection is the modulus itself, and zero everywhere else. -/
theorem blue_above_bulk_weight {N r s : ℕ} {t : Triple}
    (ht : t ∈ afterCloseTwoVisible N) (hr : r.Prime) (hs : s.Prime)
    (hrs : r < s) (hDr : reverseLevel N < r)
    (hrn : r ∣ reflected N t) (hsn : s ∣ reflected N t)
    (hc : logSquareCut N ≤ smallPrimeLimit (reverseLevel N))
    (hc' : logSquareCut N ≤ reverseLevel N) (hb : N/(reverseLevel N+1) < r*s) :
    bulkPairWeight N (r*s) t = if reflected N t=r*s then -1 else 0 := by
  classical
  obtain ⟨hT,hV⟩ := blue_pair_above_bulk_classes ht hr hs hrs hDr hrn hsn hc hc' hb
  by_cases he : reflected N t=r*s
  · have hrN : r ≤ N := (Nat.le_mul_of_pos_right r hs.pos).trans (he ▸ Nat.sub_le ..)
    have hsN : s ≤ N := (Nat.le_mul_of_pos_left s hr.pos).trans (he ▸ Nat.sub_le ..)
    have hset : (((Nat.primesLE N).filter (reverseLevel N < ·)).filter
        (· ∣ reflected N t)) = {r,s} := by
      ext p
      simp only [mem_filter,Nat.mem_primesLE,he,mem_insert,mem_singleton]
      constructor
      · rintro ⟨⟨⟨_,hp⟩,_⟩,hd⟩
        exact (hp.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hp hr).mp
          (Nat.prime_dvd_prime_iff_eq hp hs).mp
      · rintro (rfl | rfl)
        · exact ⟨⟨⟨hrN,hr⟩,hDr⟩,dvd_mul_right _ _⟩
        · exact ⟨⟨⟨hsN,hs⟩,hDr.trans hrs⟩,dvd_mul_left _ _⟩
    have hcard : ((((Nat.primesLE N).filter (reverseLevel N < ·)).filter
        (· ∣ reflected N t)).card) = 2 := by simp [hset,hrs.ne]
    have hgt : 1 < (↑(r*s) : ℝ) := by exact_mod_cast hr.one_lt.trans_le (Nat.le_mul_of_pos_right r hs.pos)
    unfold bulkPairWeight
    dsimp only
    erw [hcard]
    simp only [hT,hV.mpr he,he,ite_false,ite_true,le_refl,zero_sub,div_self (Real.log_pos hgt).ne']
    norm_num
  · have hnot := mt hV.mp he
    simp [bulkPairWeight,hT,hnot,he]

/-- The entire out-of-bulk batch gives an exact integer credit even when
members of the batch have different original multipliers. -/
theorem blue_above_bulk_credit (N : ℕ) (P : Finset (ℕ × ℕ))
    (hP : ∀ z ∈ P, z.1.Prime ∧ z.2.Prime ∧ z.1 < z.2 ∧
      reverseLevel N < z.1 ∧ N/(reverseLevel N+1) < z.1*z.2)
    (hc : logSquareCut N ≤ smallPrimeLimit (reverseLevel N))
    (hc' : logSquareCut N ≤ reverseLevel N) :
    (∑ z ∈ P, ∑ t ∈ divisorColumnRows N (z.1*z.2) (afterCloseTwoVisible N),
      bulkPairWeight N (z.1*z.2) t) =
      -(∑ z ∈ P, (((afterCloseTwoVisible N).filter
        (fun t => reflected N t=z.1*z.2)).card : ℝ)) := by
  classical
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  rintro ⟨r,s⟩ hz
  obtain ⟨hr,hs,hrs,hDr,hb⟩ := hP _ hz
  let U := divisorColumnRows N (r*s) (afterCloseTwoVisible N)
  change (∑ t ∈ U, _) = _
  calc
    _ = ∑ t ∈ U, if reflected N t=r*s then (-1:ℝ) else 0 := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hS,hd⟩ := mem_filter.mp ht
      exact blue_above_bulk_weight hS hr hs hrs hDr ((dvd_mul_right _ _).trans hd)
        ((dvd_mul_left _ _).trans hd) hc hc' hb
    _ = _ := by
      rw [← sum_filter]
      have h : U.filter (fun t => reflected N t=r*s) =
          (afterCloseTwoVisible N).filter (fun t => reflected N t=r*s) := by
        ext t
        simp only [U,divisorColumnRows,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨ht,he⟩ => ⟨⟨ht,he ▸ dvd_refl _⟩,he⟩⟩
      simp [h]

#print axioms blue_above_bulk_weight
#print axioms blue_above_bulk_credit

/-- There is a gap in the signed pair support. Between the mixed-cofactor
range and the central semiprimes neither sign can occur, including endpoints. -/
theorem blue_pair_gap_weight_zero {N r s : ℕ} {t : Triple}
    (ht : t ∈ afterCloseTwoVisible N) (hr : r.Prime) (hs : s.Prime)
    (hrs : r < s) (hDr : reverseLevel N < r)
    (hrn : r ∣ reflected N t) (hsn : s ∣ reflected N t)
    (hc : logSquareCut N ≤ smallPrimeLimit (reverseLevel N))
    (hc' : logSquareCut N ≤ reverseLevel N)
    (hl : 2*N ≤ 3*(reverseLevel N+1)*(r*s)) (hu : 3*(r*s) ≤ N) :
    bulkPairWeight N (r*s) t = 0 := by
  classical
  have hbox : afterCloseTwoVisible N ⊆ switchBox N (blueCut N) :=
    sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans
      (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))))
  obtain ⟨_,_,_,_,_,hlo,hhi⟩ := mem_filter.mp (hbox ht)
  have h₁ : N < 3*product t := by simpa only [product,Nat.mul_assoc] using hlo
  have h₂ : 3*product t < 2*N := by simpa only [product,Nat.mul_assoc] using hhi
  have hcentral : N < 3*reflected N t ∧ 3*reflected N t < 2*N := by unfold reflected; omega
  let m := reflected N t/(r*s)
  have hm : m*(r*s) = reflected N t := Nat.div_mul_cancel
    (((Nat.coprime_primes hr hs).mpr hrs.ne).mul_dvd_of_dvd_of_dvd hrn hsn)
  have hsmall : m ≤ reverseLevel N := by
    by_contra! h
    have hbound := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (r*s) h)
    rw [hm,← Nat.mul_assoc] at hbound
    exact hcentral.2.not_ge (hl.trans hbound)
  have hone : m ≠ 1 := by
    intro he
    rw [he,one_mul] at hm
    exact hcentral.1.not_ge (hm ▸ hu)
  obtain ⟨_,hp,hn⟩ := blue_pair_cofactor_classes ht hr hs hrs hDr hrn hsn hc hc'
  have hT : t ∉ twoVisibleCrossings N (afterCloseTwoVisible N) := by
    intro h
    obtain ⟨_,_,_,_,_,_,hgt,_⟩ := hp.mp h
    exact hsmall.not_gt hgt
  have hV : t ∉ roughNegativeRows N (afterCloseTwoVisible N \ twoVisibleCrossings N (afterCloseTwoVisible N)) := by
    intro h
    rcases hn.mp h with he | ⟨hgt,_⟩
    · exact hone he
    · exact hsmall.not_gt hgt
  simp [bulkPairWeight,hT,hV]

#print axioms blue_pair_gap_weight_zero
end RoughFifthSwitch
