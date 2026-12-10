import PetrowYoungBlueHighHasseSystem
open Finset Polynomial
open PetrowYoungStepanov (Bi symbols exponent fold_twist)
open scoped Classical
namespace PetrowYoungHigh
noncomputable section
set_option maxHeartbeats 1300000
variable {F S:Type*} [Field F] [CommRing S] {r:ℕ}
theorem specialize {A B m:ℕ} (Q L:ℕ) (a b:Fin r→F) (i:Fin r) (hi:a i=0) (θ x:F) (coeffs:symbols A B m→F)
    (ι:F→+*S) (t:S) (hTw:(block a).eval x^L=θ*((block b).eval x)^L)
    (hQ:(ι x+ι ((tot a b).eval x)*t)^Q=ι x):
    let u:=ι x+ι ((tot a b).eval x)*t
    let φ:Bi F→+*S:=eval₂RingHom (ι.comp (evalRingHom x)) t
    (auxPoly Q L a b i coeffs).eval₂ ι u=(ι ((block b).eval x))^(L*(m-1))*φ (con L a b θ coeffs):=by
  let u:=ι x+ι ((tot a b).eval x)*t
  let φ:Bi F→+*S:=eval₂RingHom (ι.comp (evalRingHom x)) t
  let ψ:F[X]→+*S:=eval₂RingHom ι u
  have base (v:F[X]):φ (C v)=ι (v.eval x):=by simp [φ]
  have psX:ψ X=u:=by simp [ψ]
  have psC (y:F):ψ (C y)=ι y:=by simp [ψ]
  have us:φ (shift a b)=u:=by
    simp only [shift,←C_mul_X_pow_eq_monomial,pow_one,map_add,map_mul,base,eval_X]
    congr 1;change _=ι _*t;rw [show φ X=t by simp [φ]]
  have both (A D:Fin r→F) (hh:φ (shift A D)=u):ψ (block A)=ι ((block A).eval x)*φ (side A D):=by
    simp only [block,side,map_prod,eval_prod,←prod_mul_distrib]
    apply prod_congr rfl;intro j _
    have he:=congrArg φ (shifted_line A D j)
    simp only [map_add,map_mul,base,hh,eval_C] at he
    simpa only [line,map_add,psX,psC] using he
  have psf:=both a b us
  have psh:=both b a (by simpa only [shift,tot,mul_comm (block b) (block a)] using us)
  have htw:(ι ((block a).eval x))^L=ι θ*(ι ((block b).eval x))^L:=by simpa only [map_mul,map_pow] using congrArg ι hTw
  change ψ (auxPoly Q L a b i coeffs)=_*φ _
  simp only [auxPoly,con,map_sum,mul_sum]
  apply sum_congr rfl;intro v _
  rw [aux_eq Q L a b i hi]
  simp only [conTerm,map_mul,map_pow,psC,psX,psf,psh,base,eval_pow,eval_C,eval_X,us,mul_pow]
  change u^Q=ι x at hQ
  rw [hQ]
  have ht:=fold_twist v.2.2 L htw
  linear_combination (ι (coeffs v))*(u^v.1.val)*(ι x)^v.2.1.val*(φ (side a b))^(L*v.2.2.val)*(φ (side b a))^(L*(m-1-v.2.2.val))*ht
end
end PetrowYoungHigh
#print axioms PetrowYoungHigh.specialize