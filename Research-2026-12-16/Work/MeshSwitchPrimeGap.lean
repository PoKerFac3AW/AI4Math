import Mathlib

open Finset

namespace MeshSwitchPrimeGap

def primeWindow (X p : ℕ) : Finset ℕ :=
  (Ioc (X/(2*p)) (X/p)).filter (fun q => q.Prime ∧ p < q)

def primeFiber (X p d : ℕ) : Finset ℕ :=
  (primeWindow X p).filter (fun q => p*q ≡ 2 [MOD d])

def pairCount (X p d k : ℕ) : ℕ :=
  ((primeFiber X p d).filter (fun q => q+k*d ∈ primeWindow X p)).card

theorem gap_even {X p d k q : ℕ} (hp : 2 ≤ p) (hd : Odd d)
    (hq : q ∈ primeFiber X p d) (hqd : q+k*d ∈ primeWindow X p) :
    Even k := by
  have hqD := (mem_filter.mp (mem_filter.mp hq).1).2
  have hqdD := (mem_filter.mp hqd).2
  have ho := hqD.1.odd_of_ne_two (by omega)
  have ho' := hqdD.1.odd_of_ne_two (by omega)
  by_contra hk
  have hk' : Odd k := Nat.not_even_iff_odd.mp hk
  exact (Nat.not_even_iff_odd.mpr ho') (ho.add_odd (hk'.mul hd))

theorem pairCount_eq_zero_of_odd {X p d k : ℕ} (hp : 2 ≤ p) (hd : Odd d)
    (hk : Odd k) : pairCount X p d k = 0 := by
  rw [pairCount,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
  exact (Nat.not_even_iff_odd.mpr hk) (gap_even hp hd h₁ h₂)

theorem pairCount_eq_zero_at_cutoff {X p d j : ℕ} (hp : 0 < p)
    (hcut : X ≤ 4*p*j*d) : pairCount X p d (2*j) = 0 := by
  rw [pairCount,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
  have hlo := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h₁).1).1).1
  have hhi := (mem_Ioc.mp (mem_filter.mp h₂).1).2
  have ha := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0 < 2) hp)).mp hlo
  have hb := (Nat.le_div_iff_mul_le hp).mp hhi
  have hc : 2*(q*p) + 4*p*j*d = 2*((q+2*j*d)*p) := by ring
  rw [show q*(2*p) = 2*(q*p) by ring] at ha
  have hd := Nat.mul_le_mul_left 2 hb
  omega

/-- Reindex by the even multiplier. The cutoffs include the last possible
even multiplier for both parities of B. -/
theorem sum_pairCount_even {X p d : ℕ} (B : ℕ) (hp : 2 ≤ p) (hd : Odd d) :
    (∑ k ∈ Icc 1 B, pairCount X p d k) =
      ∑ j ∈ Icc 1 (B/2), pairCount X p d (2*j) := by
  calc
    _ = ∑ k ∈ (Icc 1 B).filter Even, pairCount X p d k := by
      symm
      apply sum_subset (filter_subset _ _)
      intro k _ hk
      exact pairCount_eq_zero_of_odd hp hd (Nat.not_even_iff_odd.mp
        (fun he => hk (mem_filter.mpr ⟨‹k ∈ Icc 1 B›,he⟩)))
    _ = _ := by
      have hImage : (Icc 1 (B/2)).image (fun j => 2*j) = (Icc 1 B).filter Even := by
        ext k
        simp only [mem_image,mem_Icc,mem_filter]
        constructor
        · rintro ⟨j,⟨hj₁,hj₂⟩,rfl⟩
          exact ⟨⟨by omega,by omega⟩,⟨j,by omega⟩⟩
        · rintro ⟨⟨hk₁,hk₂⟩,j,hj⟩
          exact ⟨j,⟨by omega,by omega⟩,by omega⟩
      rw [← hImage,sum_image]
      intro i _ j _ he
      change 2*i = 2*j at he
      omega

theorem sum_block_even {X p : ℕ} (B : ℕ) (D : Finset ℕ)
    (hp : 2 ≤ p) (hD : ∀ d ∈ D, Odd d) :
    (∑ k ∈ Icc 1 B, ∑ d ∈ D, pairCount X p d k) =
      ∑ j ∈ Icc 1 (B/2), ∑ d ∈ D, pairCount X p d (2*j) := by
  calc
    _ = ∑ d ∈ D, ∑ k ∈ Icc 1 B, pairCount X p d k := sum_comm
    _ = ∑ d ∈ D, ∑ j ∈ Icc 1 (B/2), pairCount X p d (2*j) :=
      sum_congr rfl (fun d hd => sum_pairCount_even B hp (hD d hd))
    _ = _ := sum_comm

#print axioms sum_pairCount_even
#print axioms pairCount_eq_zero_at_cutoff
#print axioms sum_block_even

private theorem shift_fiber_card {X p d q : ℕ} (hp : 0 < p) (hpd : p < d)
    (hcop : p.Coprime d) (hq : q ∈ primeFiber X p d) :
    ((Icc 1 (X/p/p)).filter (fun k => q+k*d ∈ primeWindow X p)).card =
      ((primeFiber X p d).filter (fun r => q < r)).card := by
  have hd := hp.trans hpd
  have hqmod := (mem_filter.mp hq).2
  have hdiv (r : ℕ) (hr : r ∈ (primeFiber X p d).filter (fun r => q < r)) : d ∣ r-q := by
    obtain ⟨hr,hqr⟩ := mem_filter.mp hr
    have h := Nat.ModEq.cancel_left_of_coprime hcop.symm
      (hqmod.trans (mem_filter.mp hr).2.symm)
    exact (Nat.modEq_iff_dvd' hqr.le).mp h
  refine card_bij' (fun k _ => q+k*d) (fun r _ => (r-q)/d) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hki,hkw⟩ := mem_filter.mp hk
    have hqk : q < q+k*d := Nat.lt_add_of_pos_right (Nat.mul_pos (mem_Icc.mp hki).1 hd)
    have hmod := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d k)).add_left q
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hkw,(hmod.mul_left p).trans hqmod⟩,hqk⟩
  · intro r hr
    have hrd := hdiv r hr
    have he := Nat.div_mul_cancel hrd
    obtain ⟨hrf,hqr⟩ := mem_filter.mp hr
    have hrw := (mem_filter.mp hrf).1
    have hrhi := (mem_Ioc.mp (mem_filter.mp hrw).1).2
    have hkpos : 1 ≤ (r-q)/d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hqr) hrd) hd
    have hkbound : (r-q)/d ≤ X/p/p := (Nat.le_div_iff_mul_le hp).mpr
      ((Nat.mul_le_mul_left _ hpd.le).trans (he.le.trans ((Nat.sub_le ..).trans hrhi)))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hkpos,hkbound⟩,by simpa [he,Nat.add_sub_of_le hqr.le] using hrw⟩
  · intro k _
    simp [Nat.mul_div_cancel _ hd]
  · intro r hr
    rw [Nat.div_mul_cancel (hdiv r hr),Nat.add_sub_of_le (mem_filter.mp hr).2.le]

/-- Recover the full ordered-pair count from positive shifts and the diagonal. -/
theorem double_shift_count_add_diag {X p d : ℕ} (hp : 0 < p) (hpd : p < d)
    (hcop : p.Coprime d) :
    2*(∑ k ∈ Icc 1 (X/p/p), pairCount X p d k) + (primeFiber X p d).card =
      (primeFiber X p d).card^2 := by
  classical
  let S := primeFiber X p d
  have cardAsSum (U : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
      (U.filter f).card = ∑ u ∈ U, if f u then (1:ℕ) else 0 :=
    natCast_card_filter (R := ℕ) f U
  have hreindex : (∑ k ∈ Icc 1 (X/p/p), pairCount X p d k) =
      ∑ q ∈ S, (S.filter (fun r => q < r)).card := by
    conv_lhs => simp only [pairCount,cardAsSum]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    simp only [sum_boole]
    exact shift_fiber_card hp hpd hcop hq
  have hflip : (∑ q ∈ S, (S.filter (fun r => r < q)).card) =
      ∑ q ∈ S, (S.filter (fun r => q < r)).card := by
    simp only [cardAsSum]
    exact sum_comm
  have hrow (q : ℕ) (hq : q ∈ S) :
      (S.filter (fun r => q < r)).card + (S.filter (fun r => r < q)).card + 1 = S.card := by
    have hd' : Disjoint (S.filter (fun r => q < r)) (S.filter (fun r => r < q)) := by
      apply disjoint_left.mpr
      intro r hr hr'
      exact (mem_filter.mp hr).2.not_gt (mem_filter.mp hr').2
    have hu : (S.filter (fun r => q < r)) ∪ (S.filter (fun r => r < q)) = S.erase q := by
      ext r
      simp only [mem_union,mem_filter,mem_erase]
      constructor
      · rintro (⟨hr,hlt⟩ | ⟨hr,hlt⟩)
        · exact ⟨hlt.ne',hr⟩
        · exact ⟨hlt.ne,hr⟩
      · rintro ⟨hne,hr⟩
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Or.inr ⟨hr,hlt⟩
        · exact Or.inl ⟨hr,hlt⟩
    rw [← card_union_of_disjoint hd',hu,card_erase_of_mem hq]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨q,hq⟩)
  change _ + S.card = S.card^2
  rw [hreindex]
  calc
    _ = ∑ q ∈ S, ((S.filter (fun r => q < r)).card + (S.filter (fun r => r < q)).card + 1) := by
      rw [sum_add_distrib,sum_add_distrib,hflip]
      simp [two_mul]
    _ = ∑ _q ∈ S, S.card := sum_congr rfl hrow
    _ = _ := by simp [pow_two]

/-- The signed expression for one column equals the square of its error
minus the exact terms contributed by the diagonal. -/
theorem signed_column_eq_centered {X p d : ℕ} (hp : 0 < p) (hpd : p < d)
    (hcop : p.Coprime d) :
    let Q := ((primeWindow X p).card : ℝ)
    let H := ((primeFiber X p d).card : ℝ)
    let φ := (d.totient : ℝ)
    2*(∑ k ∈ Icc 1 (X/p/p), (pairCount X p d k : ℝ)) -
        (2*(Q-1)*H/φ - Q*(Q-1)/φ^2) =
      (H-Q/φ)^2 - (1-2/φ)*H - Q/φ^2 := by
  have h : 2*(∑ k ∈ Icc 1 (X/p/p), (pairCount X p d k : ℝ)) +
      ((primeFiber X p d).card : ℝ) = ((primeFiber X p d).card : ℝ)^2 := by
    exact_mod_cast double_shift_count_add_diag hp hpd hcop
  have hf : (d.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (hp.trans hpd)).ne'
  dsimp only
  rw [show 2*(∑ k ∈ Icc 1 (X/p/p), (pairCount X p d k : ℝ)) =
      ((primeFiber X p d).card : ℝ)^2 - ((primeFiber X p d).card : ℝ) by linarith only [h]]
  field_simp
  ring

#print axioms double_shift_count_add_diag
#print axioms signed_column_eq_centered
end MeshSwitchPrimeGap
