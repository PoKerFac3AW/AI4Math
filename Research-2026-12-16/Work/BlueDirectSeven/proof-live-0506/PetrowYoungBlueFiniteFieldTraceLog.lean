import PetrowYoungBlueFiniteFieldFiber
open Finset Polynomial Module Algebra
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {K L:Type*} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [Algebra K L] [FiniteDimensional K L]
def logCoeff {k:ℕ} (z:Fin k→K) (ξ:Fin k→MulChar K ℂ) (n:ℕ):ℂ:=
  ∑ d∈n.divisors,∑ P:Monics K d,if Irreducible P.val then (d:ℂ)*value z ξ P.val^(n/d) else 0

theorem trace_logCoeff {k:ℕ} (z:Fin k→K) (ξ:Fin k→MulChar K ℂ):
    (∑ x:L,∏ i:Fin k,ξ i (Algebra.norm K (algebraMap K L (z i)-x)))=logCoeff z ξ (finrank K L):=by
  classical
  let n:=finrank K L
  let w (x:L):=∏ i:Fin k,ξ i (Algebra.norm K (algebraMap K L (z i)-x))
  have one (x:L):
      (∑ d∈n.divisors,∑ P:Monics K d,if minpoly K x=P.val then w x else 0)=w x:=by
    let D:=(minpoly K x).natDegree
    let P:Monics K D:=⟨minpoly K x,minpoly.monic (Algebra.IsIntegral.isIntegral x),rfl⟩
    have hd:D∈n.divisors:=Nat.mem_divisors.mpr ⟨⟨_,(deg_count (K:=K) x).symm⟩,Module.finrank_pos.ne'⟩
    rw [sum_eq_single_of_mem D hd]
    · rw [sum_eq_single_of_mem P (mem_univ _),if_pos rfl]
      intro Q _ hQ;apply if_neg;intro h;exact hQ (Subtype.ext h.symm)
    · intro d _ hd';apply sum_eq_zero;intro Q _;apply if_neg
      intro h;exact hd' (Q.prop.2.symm.trans (congrArg natDegree h.symm))
  change (∑ x:L,w x)=_
  calc
    _ = ∑ x:L,∑ d∈n.divisors,∑ P:Monics K d,if minpoly K x=P.val then w x else 0:=by simp_rw [one]
    _ = ∑ d∈n.divisors,∑ P:Monics K d,∑ x:L,if minpoly K x=P.val then w x else 0:=by
      rw [sum_comm];apply sum_congr rfl;intro d _;rw [sum_comm]
    _ = _:=by
      unfold logCoeff
      apply sum_congr rfl;intro d hd;apply sum_congr rfl;intro P _
      rw [←sum_filter]
      by_cases hP:Irreducible P.val
      · rw [if_pos hP]
        have hh:=fiber_weight (L:=L) z ξ P.prop.1 hP (by rw [P.prop.2];exact (Nat.mem_divisors.mp hd).1)
        simpa only [P.prop.2,fiber,w,n] using hh
      · rw [if_neg hP];apply sum_eq_zero;intro x hx
        exact (hP ((mem_filter.mp hx).2 ▸ minpoly.irreducible (Algebra.IsIntegral.isIntegral x))).elim
end
end PetrowYoungField
#print axioms PetrowYoungField.trace_logCoeff