import PetrowYoungBlueSingletonCharacter
open Finset Polynomial PetrowYoungField PetrowYoungWeil
open scoped Classical
namespace PetrowYoungSingleton
noncomputable section
set_option maxHeartbeats 1100000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
theorem simple_rank (a b c d:F) (hab:b≠a) (hac:c≠a) (had:d≠a)
    (χ:MulChar F ℂ) (hn:χ≠1):
    let z:=quadNodes a b c d
    let ξ:=quadChars χ
    (∀ j:ℕ,4≤j→lcoeff z ξ j=0) ∧ lcoeff z ξ 0+lcoeff z ξ 1+lcoeff z ξ 2+lcoeff z ξ 3=0:=by
  let z:=quadNodes a b c d
  let ξ:=quadChars χ
  have alone:∀j:Fin 4,j≠0→z j≠z 0:=by intro j hj;fin_cases j <;> simp_all [z,quadNodes]
  have nh:ξ 0≠1:=by simpa [ξ,quadChars] using hn
  have high (j:ℕ) (hj:4≤j):lcoeff z ξ j=0:=affine_vanish z ξ 0 alone nh hj (X^j)
  have raw:rawCoeff z ξ 4=0:=by simpa only [rawCoeff,zero_add] using (affine_vanish z ξ 0 alone nh (by decide:4≤4) 0)
  have hc (t:F) (ht:t≠0):(∏ i,ξ i t)=1:=by
    have hn':χ t≠0:=MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr ht)
    simp [ξ,quadChars,Fin.prod_univ_four,MulChar.inv_apply_eq_inv',hn',mul_assoc]
  have h (j:ℕ):rawCoeff z ξ j=((Fintype.card F:ℂ)-1)*(∑ d∈range j,lcoeff z ξ d):=by
    induction j with
    | zero => simp [raw_origin (by decide:0<4)]
    | succ j ih => rw [raw_step z ξ j hc,ih,sum_range_succ,mul_add]
  have hnz:(Fintype.card F:ℂ)-1≠0:=by apply sub_ne_zero.mpr;exact_mod_cast (ne_of_gt Fintype.one_lt_card)
  have he:=h 4;rw [raw] at he
  refine ⟨high,?_⟩
  simpa [sum_range_succ] using (mul_eq_zero.mp he.symm).resolve_left hnz

theorem simple_powers (a b c d:F) (hab:b≠a) (hac:c≠a) (had:d≠a) (χ:MulChar F ℂ) (hn:χ≠1):
    ∃u v:ℂ,(∑ x:F,χ (PetrowYoungBalancedDigit.quad a b x)/χ (PetrowYoungBalancedDigit.quad c d x))=-(1+u+v) ∧
      ∀ n:ℕ,0<n→ logCoeff (quadNodes a b c d) (quadChars χ) n= -(1+u^n+v^n):=by
  let z:=quadNodes a b c d
  let ξ:=quadChars χ
  let C₁:=lcoeff z ξ 1
  let C₂:=lcoeff z ξ 2
  let C₃:=lcoeff z ξ 3
  have h23:1+C₁+C₂+C₃=0:=by simpa only [zero_coeff] using (simple_rank a b c d hab hac had χ hn).2
  let S:=-(1+C₁)
  obtain ⟨g,hg⟩:=IsAlgClosed.exists_pow_nat_eq (S^2+4*C₃) (by decide:0<2)
  let u:=(S+g)/2
  let v:=(S-g)/2
  have uv:u*v= -C₃:=by dsimp [u,v];linear_combination -hg/4
  have us:u+v=S:=by dsimp [u,v];ring
  have e1:C₁=-(1+u+v):=by dsimp [S] at us;linear_combination -us
  have e2:C₂=u+v+u*v:=by dsimp [S] at us;linear_combination h23-us-uv
  have e3:C₃= -(u*v):=by linear_combination uv
  refine ⟨u,v,(quartic_eq_coeff a b c d χ).trans e1,fun n h=> log_powers _ _ u v ?_ h⟩
  intro j
  have E:(∑ i∈range 4,C (lcoeff z ξ i)*X^i)=lin 1*lin u*lin v:=by
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one,zero_coeff,map_one]
    change 1+C C₁*X+C C₂*X^2+C C₃*X^3=_
    rw [e1,e2,e3];simp only [lin,map_neg,map_add,map_one,map_mul];ring
  rw [←coefficient_presentation (simple_rank a b c d hab hac had χ hn).1 j,E]

theorem simple_prime {p:ℕ} [Fact p.Prime] (hp:3≤p) (a b c d:ZMod p)
    (hab:b≠a) (hac:c≠a) (had:d≠a) (χ:MulChar (ZMod p) ℂ) (hχ:χ≠1):
    ‖∑ x:ZMod p,χ (PetrowYoungBalancedDigit.quad a b x)/χ (PetrowYoungBalancedDigit.quad c d x)‖≤1+2*Real.sqrt p:=by
  obtain ⟨u,v,hev,ht⟩:=simple_powers a b c d hab hac had χ hχ
  let C:ℝ:=5+128*((p-1:ℕ):ℝ)^3
  have hp':(1:ℝ)≤p:=by exact_mod_cast (show 1≤p by omega)
  have hpow:∀n:ℕ,‖(u^2)^n+(v^2)^n‖≤ C*(p:ℝ)^n:=by
    intro n;cases n with
    | zero=>
      simp only [pow_zero,mul_one];have hh:=norm_add_le (1:ℂ) 1
      rw [norm_one] at hh;dsimp [C];nlinarith only [hh,show 0≤((p-1:ℕ):ℝ)^3 by positivity]
    | succ n=>
      have ext:=extension_bound hp (Nat.succ_pos n) a b c d hab hac had χ hχ
      rw [ht _ (by omega),norm_neg] at ext
      rw [←pow_mul,←pow_mul]
      have h:‖u^(2*(n+1))+v^(2*(n+1))‖≤‖1+u^(2*(n+1))+v^(2*(n+1))‖+1:=by
        calc
          _ = ‖(1+u^(2*(n+1))+v^(2*(n+1)))-1‖:=by congr 1;ring
          _ ≤ _:=by simpa using norm_sub_le (1+u^(2*(n+1))+v^(2*(n+1))) 1
      have pm:(1:ℝ)≤(p:ℝ)^(n+1):=one_le_pow₀ hp'
      change ‖1+u^(2*(n+1))+v^(2*(n+1))‖≤(4+128*((p-1:ℕ):ℝ)^3)*(p:ℝ)^(n+1) at ext
      calc
        _ ≤ ((4+128*((p-1:ℕ):ℝ)^3)*(p:ℝ)^(n+1))+1:=h.trans (add_le_add ext le_rfl)
        _ ≤ ((4+128*((p-1:ℕ):ℝ)^3)*(p:ℝ)^(n+1))+(p:ℝ)^(n+1):=add_le_add le_rfl pm
        _ = _:=by dsimp only [C];ring
  obtain ⟨hu,hv⟩:=two_roots (u^2) (v^2) p C (by positivity) (by dsimp [C];positivity) hpow
  rw [norm_pow] at hu hv
  have hu':‖u‖≤Real.sqrt p:=by nlinarith only [hu,Real.sq_sqrt (Nat.cast_nonneg p),Real.sqrt_nonneg (p:ℝ),norm_nonneg u]
  have hv':‖v‖≤Real.sqrt p:=by nlinarith only [hv,Real.sq_sqrt (Nat.cast_nonneg p),Real.sqrt_nonneg (p:ℝ),norm_nonneg v]
  rw [hev,norm_neg]
  calc
    _ ≤ ‖1+u‖+‖v‖:=norm_add_le _ _
    _ ≤ _:=by have :=norm_add_le (1:ℂ) u;rw [norm_one] at this;linarith
end
end PetrowYoungSingleton
#print axioms PetrowYoungSingleton.simple_prime