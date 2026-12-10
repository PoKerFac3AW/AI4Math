import PetrowYoungBlueFiniteFieldFlat
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
lemma value_pow {k:ℕ} (z:Fin k→K) (ξ:Fin k→MulChar K ℂ) (P:K[X]) (e:ℕ):
    value z ξ (P^e)=(value z ξ P)^e:=by simp [value,prod_pow]
theorem power_multiples {k j n:ℕ} (z:Fin k→K) (ξ:Fin k→MulChar K ℂ) (P:K[X]) (hP:P.Monic)
    (hd:P.natDegree∣j) (hjn:j≤n):
    (∑ Q:Monics K n, if P^(j/P.natDegree)∣Q.val then value z ξ Q.val else 0)=
    (value z ξ P)^(j/P.natDegree)*lcoeff z ξ (n-j):=by
  classical
  let e:=j/P.natDegree
  let M:Monics K j:=⟨P^e,hP.pow _,by rw [natDegree_pow];exact Nat.div_mul_cancel hd⟩
  obtain ⟨a,ha⟩:∃a,n=a+j:=⟨n-j,by omega⟩
  subst n
  simp only [Nat.add_sub_cancel_right]
  rw [←sum_filter]
  have hs:=sum_subtype (F:=inferInstance) (p:=fun Q:Monics K (a+j)=>M.val∣Q.val)
       (univ.filter (fun Q:Monics K (a+j)=>M.val∣Q.val)) (by simp) (fun Q=>value z ξ Q.val)
  change (∑ Q∈(univ.filter (fun Q:Monics K (a+j)=>M.val∣Q.val)),value z ξ Q.val)=_
  rw [hs,multiples_sum]
  exact congrArg (·*lcoeff z ξ a) (value_pow z ξ P e)

theorem census {n:ℕ} (Q:Monics K n):
    (∑ P∈flat K n, ∑ j∈Icc 1 n,
      if Irreducible P ∧ P.natDegree∣j ∧ P^(j/P.natDegree)∣Q.val then P.natDegree else 0)=n:=by
  classical
  let S:=(normalizedFactors Q.val).toFinset
  have sub:S⊆flat K n:=by
    intro P h;have hh:=Multiset.mem_toFinset.mp h
    have hi:=irreducible_of_normalized_factor P hh
    have hm:P.Monic:=normalize_normalized_factor P hh ▸ monic_normalize hi.ne_zero
    exact mem_flat.mpr ⟨hm,Q.prop.2 ▸ natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hh) Q.prop.1.ne_zero⟩
  calc
    _ = ∑ P∈flat K n, (normalizedFactors Q.val).count P * P.natDegree:=by
      apply sum_congr rfl;intro P hP
      by_cases hi:Irreducible P
      · simp only [hi,true_and,←sum_filter,sum_const,smul_eq_mul]
        have h:=degree_occurrences (mem_flat.mp hP).1 hi Q.prop.1
        rw [Q.prop.2] at h;rw [h]
      · have hn:P∉normalizedFactors Q.val:=fun h=>hi (irreducible_of_normalized_factor P h)
        simp [hi,Multiset.count_eq_zero.mpr hn]
    _ = ∑ P∈S, (normalizedFactors Q.val).count P * P.natDegree:=by
      symm;apply sum_subset sub;intro P _ hP
      have hn:P∉normalizedFactors Q.val:=fun h=>hP (Multiset.mem_toFinset.mpr h)
      simp [Multiset.count_eq_zero.mpr hn]
    _ = n:=(weighted_factors Q.prop.1).trans Q.prop.2
end
end PetrowYoungField
#print axioms PetrowYoungField.census