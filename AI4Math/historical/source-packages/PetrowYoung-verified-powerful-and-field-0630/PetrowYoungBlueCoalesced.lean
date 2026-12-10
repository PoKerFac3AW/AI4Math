import PetrowYoungBlueBalancedZero
open Finset PetrowYoungCurvature PetrowYoungOddDepth
open scoped Classical
namespace PetrowYoungCoalesced
noncomputable section
set_option maxHeartbeats 800000
theorem linear_zero {p s:ℕ} (hp:p.Prime) (hs:0<s) [NeZero (s*p)] [NeZero (s^2*p)]
    (χ:DirichletCharacter ℂ (s^2*p)) (hc:χ.IsPrimitive) (L J:ZMod (s^2*p))
    (ha:p∣L.val) (hb:p∣J.val)
    (hlin:ZMod.castHom (show s*p∣s^2*p from ⟨s,by ring⟩) (ZMod (s*p)) L≠0) :
    (∑ x:ZMod (s*p),χ (jet (s:ZMod (s^2*p)) L J (x.val:ZMod (s^2*p))))=0:=by
  let Q:=s^2*p
  let R:=ZMod Q
  let M:=s*p
  let ρ:R→+*ZMod M:=ZMod.castHom (show s*p∣Q from ⟨s,by dsimp [Q];ring⟩) _
  obtain ⟨a,ea⟩:=ha;obtain ⟨b,eb⟩:=hb
  have hA:L=(p:R)*(a:R):=by rw [←ZMod.natCast_zmod_val L,ea,Nat.cast_mul]
  have hB:J=(p:R)*(b:R):=by rw [←ZMod.natCast_zmod_val J,eb,Nat.cast_mul]
  have hn:(s:R)^2*(p:R)=0:=by rw [←Nat.cast_pow,←Nat.cast_mul];exact ZMod.natCast_self _
  have hj (x:R):jet (s:R) L J x=1+(s:R)*L*x:=by unfold jet;rw [hB];linear_combination (b:R)*x^2*hn
  let z:=χ (1+(s:R)*L)
  have hz:z≠1:=by
    intro hh
    have hZ:χ (1+((s*p:ℕ):R)*(a:R))=1:=by change χ (1+(s:R)*L)=1 at hh;simpa only [Nat.cast_mul,hA,mul_assoc] using hh
    have hsD:= (mixed_kernel_eq (m:=s*p) (n:=s) (Nat.mul_pos hs hp.pos) hs (dvd_mul_right ..) (by ring) χ hc (a:R)).mp hZ
    obtain ⟨t,et⟩:=hsD
    have he:(a:R)=(s:R)*(t:R):=by rw [←ZMod.natCast_zmod_val (a:R),et,Nat.cast_mul]
    have hm:(s:ZMod M)*(p:ZMod M)=0:=by rw [←Nat.cast_mul];exact ZMod.natCast_self _
    apply hlin
    change ρ L=0;rw [hA,he,map_mul,map_mul,map_natCast,map_natCast]
    linear_combination (ρ (t:R))*hm
  let F (x:ZMod M):=χ (jet (s:R) L J (x.val:R))
  have hstep x:F (x+1)=z*F x:=by
    have e:(s:R)*((x+1:ZMod M).val:R)=(s:R)*((x.val:R)+1):=by
      rw [←Nat.cast_one (R:=R),←Nat.cast_add]
      apply lift_eq;apply (ZMod.natCast_eq_natCast_iff ..).mp;simp
    change χ (jet _ _ _ _)=_
    rw [jet_eq e,hj]
    change _=χ (1+(s:R)*L)*χ (jet _ _ _ _)
    rw [hj,←map_mul];congr 1;rw [hA];linear_combination -(p:R)*(a:R)^2*(x.val:R)*hn
  have H:=Equiv.sum_comp (Equiv.addRight (1:ZMod M)) F
  change (∑ x:ZMod M,F (x+1))=∑ x:ZMod M,F x at H
  simp_rw [hstep] at H;rw [←mul_sum] at H
  have e:(z-1)*(∑ x:ZMod M,F x)=0:=by rw [sub_mul,one_mul];exact sub_eq_zero.mpr H
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hz)
end
end PetrowYoungCoalesced
#print axioms PetrowYoungCoalesced.linear_zero