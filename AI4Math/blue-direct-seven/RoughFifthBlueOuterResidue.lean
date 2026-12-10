import RoughFifthBlueCommonPrime

open Finset
namespace RoughFifthSwitch

/-- Least nonnegative residue of N/r modulo a=uv on a primitive original line. -/
def outerCofactorResidue (N a r : ℕ) : ℕ := ((N : ZMod a)*(r : ZMod a)⁻¹).val

theorem blue_large_outer_residue {N r : ℕ} {t : Triple}
    (ht : t ∈ switchBox N (blueCut N)) (hr : r.Prime) (hd : r ∣ reflected N t)
    (hlarge : 2*t.2.2 ≤ r) :
    let a := t.1*t.2.1
    let m := reflected N t/r
    r.Coprime a ∧ m < a ∧ m = outerCofactorResidue N a r ∧
      t.2.2 = (N-r*outerCofactorResidue N a r)/a := by
  classical
  let a := t.1*t.2.1
  let w := t.2.2
  let n := reflected N t
  let m := n/r
  obtain ⟨hpr,_,_,_,hac,hlo,hhi⟩ := mem_filter.mp ht
  have ha : 0 < a := Nat.mul_pos (mem_filter.mp (mem_product.mp hpr).1).2.pos
    (mem_filter.mp (mem_product.mp (mem_product.mp hpr).2).1).2.pos
  have hl : N < 3*(a*w) := by simpa only [a,w,mul_assoc] using hlo
  have hu : 3*(a*w) < 2*N := by simpa only [a,w,mul_assoc] using hhi
  have he : a*w+n=N := Nat.add_sub_of_le (by omega)
  have hm : r*m=n := (Nat.mul_comm ..).trans (Nat.div_mul_cancel hd)
  have hline : a*w+r*m=N := hm ▸ he
  have hcop : r.Coprime a := hr.coprime_iff_not_dvd.mpr (fun h => by
    have hN : r ∣ N := hline ▸ dvd_add (h.trans (dvd_mul_right a w)) (dvd_mul_right r m)
    exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt h hN hac)
  have hma : m < a := by
    have hnr : n < a*r := (show n < 2*(a*w) by omega).trans_le
      (by simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left a hlarge)
    exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_comm m r).trans hm ▸ hnr)
  have hmod : (r:ZMod a)*(m:ZMod a) = (N:ZMod a) := by
    have h := congrArg (fun j : ℕ => (j:ZMod a)) hline
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add] using h
  have hc : (N:ZMod a)*(r:ZMod a)⁻¹=(m:ZMod a) := by
    rw [← hmod,mul_right_comm,ZMod.coe_mul_inv_eq_one r hcop,one_mul]
  have hres : m=outerCofactorResidue N a r := by
    rw [outerCofactorResidue,hc,ZMod.val_natCast_of_lt hma]
  refine ⟨hcop,hma,hres,?_⟩
  change w = (N-r*outerCofactorResidue N a r)/a
  rw [← hres,← hline,Nat.add_sub_cancel, Nat.mul_comm a w,Nat.mul_div_cancel _ ha]

/-- For fixed a and r on the r≥2w side, the entire original box contains at
most one row. Both the cofactor and the prime w can be reconstructed. -/
theorem blue_large_outer_fiber_card (N a r : ℕ) (hr : r.Prime) :
    ((switchBox N (blueCut N)).filter (fun t => t.1*t.2.1=a ∧ 2*t.2.2 ≤ r ∧ r ∣ reflected N t)).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro t ht s hs
  have row {x : Triple} (hx : x ∈ (switchBox N (blueCut N)).filter
      (fun t => t.1*t.2.1=a ∧ 2*t.2.2 ≤ r ∧ r ∣ reflected N t)) :
      OrderedPrimes x ∧ product x = a*((N-r*outerCofactorResidue N a r)/a) := by
    obtain ⟨hb,ha,hl,hd⟩ := mem_filter.mp hx
    have hw := (blue_large_outer_residue hb hr hd hl).2.2.2
    rw [ha] at hw
    obtain ⟨hp,huv,hvw,_⟩ := mem_filter.mp hb
    obtain ⟨hu,hvw'⟩ := mem_product.mp hp
    obtain ⟨hv,hwp⟩ := mem_product.mp hvw'
    exact ⟨⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,(mem_filter.mp hwp).2,huv,hvw⟩,
      congrArg₂ Nat.mul ha hw⟩
  exact product_injOn (row ht).1 (row hs).1 ((row ht).2.trans (row hs).2.symm)

/-- Read both signs in the high range off the explicitly reconstructed residue. -/
theorem blue_large_outer_residue_classes {N r : ℕ} {t : Triple} (ht : t ∈ afterCloseTwoVisible N)
    (hr : r.Prime) (hDr : reverseLevel N < r) (hd : r ∣ reflected N t) (hl : 2*t.2.2 ≤ r)
    (hc : logSquareCut N ≤ smallPrimeLimit (reverseLevel N)) (hc' : logSquareCut N ≤ reverseLevel N)
    (hm : outerCofactorResidue N (t.1*t.2.1) r ≤ (reverseLevel N)^2) :
    let D := reverseLevel N
    let m := outerCofactorResidue N (t.1*t.2.1) r
    let S := afterCloseTwoVisible N
    let T := twoVisibleCrossings N S
    (t ∈ T ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ D ∧ D < m ∧ m=p*q) ∧
      (t ∈ roughNegativeRows N (S \ T) ↔ D < m ∧ m.Prime) := by
  have hS : afterCloseTwoVisible N ⊆ switchBox N (blueCut N) := sdiff_subset.trans (sdiff_subset.trans
    (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))))
  have eq := (blue_large_outer_residue (hS ht) hr hd hl).2.2.1
  simpa only [eq] using blue_small_cofactor_classes ht hr hDr hd hc hc' (eq.le.trans hm)

#print axioms blue_large_outer_residue
#print axioms blue_large_outer_fiber_card
#print axioms blue_large_outer_residue_classes
end RoughFifthSwitch
