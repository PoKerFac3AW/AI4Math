import PetrowYoungBlueFiniteFieldEuler
import PetrowYoungBlueFiniteFieldRoots
open Finset Polynomial
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 1100000
def lin (r:ℂ):ℂ[X]:=1-C r*X
lemma divided_coeff (r:ℂ) (g:ℂ[X]) (n:ℕ):
    (∑ i∈range (n+1),r^(n-i)*(lin r*g).coeff i)=g.coeff n:=by
  induction n with
  | zero=>simp [lin,sub_mul,mul_assoc]
  | succ n ih=>
    rw [sum_range_succ]
    have he:(∑ i∈range (n+1),r^(n+1-i)*(lin r*g).coeff i)
        =r*∑ i∈range (n+1),r^(n-i)*(lin r*g).coeff i:=by
      rw [mul_sum];apply sum_congr rfl;intro i hi
      have hi':i≤n:=Nat.le_of_lt_succ (mem_range.mp hi)
      rw [show n+1-i=n-i+1 by omega,pow_succ];ring
    rw [he,ih];simp [lin,sub_mul,mul_assoc]

lemma divided_eval (r:ℂ) (g:ℂ[X]) (n:ℕ):
    (∑ j∈Icc 1 (n+1),r^j*(lin r*g).coeff (n+1-j))=r*g.coeff n:=by
  rw [←divided_coeff r g n,mul_sum]
  apply sum_bij' (fun j _=>n+1-j) (fun i _=>n+1-i)
  · intro j hj;have :=mem_Icc.mp hj;apply mem_range.mpr;omega
  · intro i hi;have :=mem_range.mp hi;apply mem_Icc.mpr;omega
  · intro j hj;have :=mem_Icc.mp hj;omega
  · intro i hi;have :=mem_range.mp hi;omega
  · intro j hj;obtain ⟨hj1,hjn⟩:=mem_Icc.mp hj
    have he:n-(n+1-j)+1=j:=by omega
    rw [←mul_assoc,←pow_succ',he]

theorem cubicNewton (u v:ℂ) (n:ℕ):
    let A:=lin 1*lin u*lin v
    (∑ j∈Icc 1 (n+1),-(1+u^j+v^j)* A.coeff (n+1-j))=((n+1:ℕ):ℂ)*A.coeff (n+1):=by
  intro A
  have h (r:ℂ) (g:ℂ[X]) (he:A=lin r*g):
      (∑ j∈Icc 1 (n+1),r^j*A.coeff (n+1-j))=r*g.coeff n:=he ▸ divided_eval r g n
  have h1:=h 1 (lin u*lin v) (by dsimp [A];ring)
  have hu:=h u (lin 1*lin v) (by dsimp [A];ring)
  have hv:=h v (lin 1*lin u) (by dsimp [A];ring)
  simp only [one_pow,one_mul] at h1
  have hd (r:ℂ):derivative (lin r)= -C r:=by simp [lin]
  have de:derivative A= -(lin u*lin v)-C u*(lin 1*lin v)-C v*(lin 1*lin u):=by
    dsimp [A];simp only [derivative_mul,hd,map_one];ring
  have ce:=congrArg (fun P:ℂ[X]=>P.coeff n) de
  simp only [coeff_derivative,coeff_sub,coeff_neg,coeff_C_mul] at ce
  simp_rw [neg_mul,add_mul,one_mul,sum_neg_distrib,sum_add_distrib,h1,hu,hv]
  rw [Nat.cast_succ]
  linear_combination -ce
end
end PetrowYoungField
#print axioms PetrowYoungField.cubicNewton