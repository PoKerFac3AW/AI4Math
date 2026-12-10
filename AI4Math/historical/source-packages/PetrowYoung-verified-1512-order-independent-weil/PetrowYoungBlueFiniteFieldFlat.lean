import PetrowYoungBlueFiniteFieldIncidence
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
def monicsAt (K:Type*) [Field K] [Fintype K] [DecidableEq K] (d:ℕ):Finset K[X]:=
  univ.image (fun Q:Monics K d=>Q.val)
def flat (K:Type*) [Field K] [Fintype K] [DecidableEq K] (n:ℕ):Finset K[X]:=
  (range (n+1)).biUnion (monicsAt K)
lemma mem_monics {d:ℕ} {P:K[X]}:P∈monicsAt K d↔P.Monic ∧ P.natDegree=d:=by
  constructor
  · intro h;obtain ⟨Q,_,rfl⟩:=mem_image.mp h;exact Q.prop
  · intro h;exact mem_image.mpr ⟨⟨P,h⟩,mem_univ _,rfl⟩
lemma mem_flat {n:ℕ} {P:K[X]}:P∈flat K n↔P.Monic ∧ P.natDegree≤n:=by
  constructor
  · intro h;obtain ⟨d,hd,hp⟩:=mem_biUnion.mp h
    obtain ⟨hh,he⟩:=mem_monics.mp hp;exact ⟨hh,he ▸ Nat.le_of_lt_succ (mem_range.mp hd)⟩
  · rintro ⟨hh,he⟩;exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le he),mem_monics.mpr ⟨hh,rfl⟩⟩
lemma sum_flat {A:Type*} [AddCommMonoid A] (n:ℕ) (f:K[X]→A):
    (∑ P∈flat K n,f P)=∑ d∈range (n+1),∑ Q:Monics K d,f Q.val:=by
  unfold flat;rw [sum_biUnion]
  · apply sum_congr rfl;intro d _;unfold monicsAt;rw [sum_image]
    exact fun _ _ _ _ h=>Subtype.ext h
  · intro i _ j _ hij;apply disjoint_left.mpr;intro P hi hj
    exact hij ((mem_monics.mp hi).2.symm.trans (mem_monics.mp hj).2)

theorem log_flat {k j n:ℕ} (z:Fin k→K) (ξ:Fin k→MulChar K ℂ) (hj:1≤j) (hjn:j≤n):
    logCoeff z ξ j=∑ P∈flat K n,if Irreducible P ∧ P.natDegree∣j
      then (P.natDegree:ℂ)*value z ξ P^(j/P.natDegree) else 0:=by
  classical
  rw [sum_flat];unfold logCoeff
  have sub:j.divisors⊆range (n+1):=by
    intro d hd;exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hj (Nat.mem_divisors.mp hd).1).trans hjn))
  calc
    _ = ∑ d∈j.divisors,∑ Q:Monics K d,if Irreducible Q.val ∧ Q.val.natDegree∣j then (Q.val.natDegree:ℂ)*value z ξ Q.val^(j/Q.val.natDegree) else 0:=by
      apply sum_congr rfl;intro d hd;apply sum_congr rfl;intro Q _
      simp only [Q.prop.2,(Nat.mem_divisors.mp hd).1,and_true]
    _ = _:=by
      apply sum_subset sub
      intro d _ hd;apply sum_eq_zero;intro Q _
      have hh:¬d∣j:=fun h=>hd (Nat.mem_divisors.mpr ⟨h,by omega⟩)
      simp [Q.prop.2,hh]
end
end PetrowYoungField
#print axioms PetrowYoungField.log_flat