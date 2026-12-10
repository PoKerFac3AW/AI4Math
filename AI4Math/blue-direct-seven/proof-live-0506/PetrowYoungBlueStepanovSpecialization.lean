import PetrowYoungBlueStepanovSystem
open Finset Polynomial
open scoped Classical
namespace PetrowYoungStepanov
noncomputable section
set_option maxHeartbeats 1200000
variable {F:Type*} [Field F] {S:Type*} [CommRing S]
def auxPoly {A B m:ℕ} (Q L:ℕ) (b c d:F) (a:symbols A B m→F):F[X]:=
  ∑ v:symbols A B m,C (a v)*(X^(exponent Q L v)*auxUnit L b c d v)
lemma aux_term {A B m:ℕ} (Q L:ℕ) (b c d:F) (v:symbols A B m):
    X^(exponent Q L v)*auxUnit L b c d v=
      X^v.1.val*(X^Q)^v.2.1.val*fpoly b^(L*v.2.2.val)*hpoly c d^(L*(m-1-v.2.2.val)):=by
  simp only [exponent,auxUnit,fpoly,hpoly,pow_add,mul_pow,pow_mul];ring

/-- Common denominator at a point of the twist: no inverse or divided
factorials appear in the Hasse constraints. -/
lemma fold_twist {m:ℕ} (k:Fin m) (L:ℕ) {f h θ:S} (he:f^L=θ*h^L):
    f^(L*k.val)*h^(L*(m-1-k.val))=h^(L*(m-1))*θ^k.val:=by
  rw [pow_mul,he,mul_pow,←pow_mul]
  have ek:k.val+(m-1-k.val)=m-1:=by have :=k.isLt;omega
  calc
    _ = θ^k.val*(h^(L*k.val)*h^(L*(m-1-k.val))):=by ring
    _ = _:=by rw [←pow_add,←Nat.mul_add,ek];ring

theorem specialization {A B m:ℕ} (Q L:ℕ) (b c d θ x:F) (a:symbols A B m→F)
    (ι:F→+*S) (t:S) (hTw:(fpoly b).eval x^L=θ*((hpoly c d).eval x)^L)
    (hQ:(ι x+ι ((dpoly b c d).eval x)*t)^Q=ι x):
    let u:=ι x+ι ((dpoly b c d).eval x)*t
    let φ:Bi F→+*S:=eval₂RingHom (ι.comp (evalRingHom x)) t
    (auxPoly Q L b c d a).eval₂ ι u=
      (ι ((hpoly c d).eval x))^(L*(m-1))*φ (linearConstraints L b c d θ a):=by
  let u:=ι x+ι ((dpoly b c d).eval x)*t
  let φ:Bi F→+*S:=eval₂RingHom (ι.comp (evalRingHom x)) t
  let ψ:F[X]→+*S:=eval₂RingHom ι u
  have base (v:F[X]):φ (C v)=ι (v.eval x):=by simp [φ]
  have psX:ψ X=u:=by simp [ψ]
  have psC (y:F):ψ (C y)=ι y:=by simp [ψ]
  have us:φ (shiftX b c d)=u:=by
    simp only [shiftX,←C_mul_X_pow_eq_monomial,pow_one,map_add,map_mul,base,eval_X]
    congr 1;change _=ι _*t;rw [show φ X=t by simp [φ]]
  have psf:ψ (fpoly b)=ι ((fpoly b).eval x)*φ (unitF b c d):=by
    have he:=congrArg φ (shift_f b c d)
    simp only [map_mul,map_add,base,us,eval_C] at he
    simpa only [fpoly,map_mul,map_add,psX,psC] using he
  have psh:ψ (hpoly c d)=ι ((hpoly c d).eval x)*φ (unitH b c d):=by
    have he:=congrArg φ (shift_h b c d)
    simp only [map_mul,map_add,base,us,eval_C] at he
    simpa only [hpoly,map_mul,map_add,psX,psC] using he
  have htw:(ι ((fpoly b).eval x))^L=ι θ*(ι ((hpoly c d).eval x))^L:=by simpa only [map_mul,map_pow] using congrArg ι hTw
  change ψ (auxPoly Q L b c d a)=_*φ _
  simp only [auxPoly,linearConstraints,map_sum,mul_sum]
  apply sum_congr rfl;intro v _
  rw [aux_term]
  simp only [constraintTerm,map_mul,map_pow,psC,psX,psf,psh,base,eval_pow,eval_C,eval_X,us,mul_pow]
  change u^Q=ι x at hQ
  rw [hQ]
  have ht:=fold_twist v.2.2 L htw
  linear_combination (ι (a v))*(u^v.1.val)*(ι x)^v.2.1.val*(φ (unitF b c d))^(L*v.2.2.val)*(φ (unitH b c d))^(L*(m-1-v.2.2.val))*ht
end
end PetrowYoungStepanov
#print axioms PetrowYoungStepanov.specialization