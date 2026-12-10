import PetrowYoungBlueFiniteFieldSpectral
import Mathlib.Analysis.Complex.Polynomial.Basic
open Finset Polynomial
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 900000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]

lemma zero_coeff {k:ℕ} (z:Fin k→F) (ξ:Fin k→MulChar F ℂ):lcoeff z ξ 0=1:=by
  simp [lcoeff,ofFn_zero']
/-- Exact degree-two characteristic factor of the monic L-polynomial
after the trivial infinity eigenvalue is removed. -/
theorem quartic_roots (a b c d:F) (hz:Function.Injective (quadNodes a b c d)) (χ:MulChar F ℂ) (hn:χ≠1):
    let z:=quadNodes a b c d
    let ξ:=quadChars χ
    ∃ u v:ℂ,
      (∑ j∈range 4,C (lcoeff z ξ j)*X^j)=(1-X)*(1-C u*X)*(1-C v*X) ∧
      (∑ x:F,χ (PetrowYoungBalancedDigit.quad a b x)/χ (PetrowYoungBalancedDigit.quad c d x))=-(1+u+v):=by
  let z:=quadNodes a b c d
  let ξ:=quadChars χ
  let C₁:=lcoeff z ξ 1
  let C₂:=lcoeff z ξ 2
  let C₃:=lcoeff z ξ 3
  have h23:1+C₁+C₂+C₃=0:=by simpa only [zero_coeff] using (quartic_rank_two a b c d hz χ hn).2
  let S:=-(1+C₁)
  obtain ⟨g,hg⟩:=IsAlgClosed.exists_pow_nat_eq (S^2+4*C₃) (by decide:0<2)
  let u:=(S+g)/2
  let v:=(S-g)/2
  have uv:u*v= -C₃:=by dsimp [u,v];linear_combination -hg/4
  have us:u+v=S:=by dsimp [u,v];ring
  have e1:C₁=-(1+u+v):=by dsimp [S] at us;linear_combination -us
  have e2:C₂=u+v+u*v:=by dsimp [S] at us;linear_combination h23-us-uv
  have e3:C₃= -(u*v):=by linear_combination uv
  refine ⟨u,v,?_,(quartic_eq_coeff a b c d χ).trans e1⟩
  change (∑ j∈range 4,C (lcoeff z ξ j)*X^j)=_
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one,zero_coeff,map_one]
  change 1+C C₁*X+C C₂*X^2+C C₃*X^3=_
  rw [e1,e2,e3];simp only [map_neg,map_add,map_one,map_mul];ring
end
end PetrowYoungField
#print axioms PetrowYoungField.quartic_roots