import PetrowYoungBlueFiniteFieldTraceLog
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
lemma weighted_factors {Q:K[X]} (hm:Q.Monic):
    (∑ P∈(normalizedFactors Q).toFinset, (normalizedFactors Q).count P * P.natDegree)=Q.natDegree:=by
  have hh:∀P∈normalizedFactors Q,P.Monic:=by
    intro P h
    have hi:=irreducible_of_normalized_factor P h
    have he:=normalize_normalized_factor P h
    exact he ▸ monic_normalize hi.ne_zero
  calc
    _ = ((normalizedFactors Q).map natDegree).sum:=by
      symm;simpa [nsmul_eq_mul] using (Finset.sum_multiset_map_count (normalizedFactors Q) (fun P=>P.natDegree))
    _ = _:=by rw [←natDegree_multiset_prod_of_monic _ hh,prod_normalizedFactors_eq hm.ne_zero,hm.normalize_eq_self]

lemma count_power {P Q:K[X]} (hP:P.Monic) (hi:Irreducible P) (hQ:Q.Monic) (e:ℕ):
    P^e∣Q ↔ e≤(normalizedFactors Q).count P:=by
  rw [pow_dvd_iff_le_emultiplicity,emultiplicity_eq_count_normalizedFactors hi hQ.ne_zero,hP.normalize_eq_self]
  exact ENat.natCast_le_natCast
lemma degree_occurrences {P Q:K[X]} (hP:P.Monic) (hi:Irreducible P) (hQ:Q.Monic):
    (((Icc 1 Q.natDegree).filter (fun j=>P.natDegree∣j ∧ P^(j/P.natDegree)∣Q)).card)=(normalizedFactors Q).count P:=by
  let c:=(normalizedFactors Q).count P
  let d:=P.natDegree
  have dp:0<d:=hi.natDegree_pos
  have hcd:c*d≤Q.natDegree:=by
    have hh: P^c∣Q:=(count_power hP hi hQ c).mpr le_rfl
    simpa [natDegree_pow,d,mul_comm] using natDegree_le_of_dvd hh hQ.ne_zero
  let A:=Icc 1 c
  let B:=(Icc 1 Q.natDegree).filter (fun j=>d∣j ∧ P^(j/d)∣Q)
  have hcard:A.card=B.card:=by
    apply card_bij' (fun e _=>e*d) (fun j _=>j/d)
    · intro e he
      obtain ⟨h1,h2⟩:=mem_Icc.mp he
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨Nat.mul_pos h1 dp,(Nat.mul_le_mul_right d h2).trans hcd⟩,dvd_mul_left _ _,?_⟩
      rw [Nat.mul_div_left _ dp];exact (count_power hP hi hQ e).mpr h2
    · intro j hj
      obtain ⟨h,hd,hpow⟩:=mem_filter.mp hj
      obtain ⟨h1,_⟩:=mem_Icc.mp h
      have jp:j/d≠0:=by
        intro hz
        have hh:=Nat.div_mul_cancel hd
        rw [hz,zero_mul] at hh;omega
      exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr jp,(count_power hP hi hQ _).mp hpow⟩
    · intro e _;exact Nat.mul_div_left _ dp
    · intro j hj;exact Nat.div_mul_cancel (mem_filter.mp hj).2.1
  change B.card=c
  rw [←hcard];simp [A]
end
end PetrowYoungField
#print axioms PetrowYoungField.degree_occurrences