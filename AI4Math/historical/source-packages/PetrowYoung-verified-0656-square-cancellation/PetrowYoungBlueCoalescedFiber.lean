import PetrowYoungBlueCoalesced
open Finset PetrowYoungBalancedDigit PetrowYoungCurvature PetrowYoungOddDepth
open scoped Classical
namespace PetrowYoungCoalesced
noncomputable section
set_option maxHeartbeats 850000
theorem coalesced_zero_fiber {p s:ℕ} (hp:p.Prime) (Hs:0<s) (hps:p∣s)
    [NeZero (s*p)] [NeZero (s^2*p)] (χ:DirichletCharacter ℂ (s^2*p)) (hc:χ.IsPrimitive)
    (a b c d x:ZMod (s^2*p)) (hF:IsUnit (quad a b x)) (hG:IsUnit (quad c d x))
    (hd:let π:=ZMod.castHom (dvd_mul_left p (s^2)) (ZMod p); π (a+b)=π (c+d) ∧ π (a*b)=π (c*d))
    (hs:let π:=ZMod.castHom (show s*p∣s^2*p by exact ⟨s,by ring⟩) (ZMod (s*p));
      π (slope a b x*quad c d x)≠π (quad a b x*slope c d x)) :
    (∑ j:ZMod (s*p),χ (quad a b (x+(s:ZMod (s^2*p))*(j.val:ZMod (s^2*p))))/
                       χ (quad c d (x+(s:ZMod (s^2*p))*(j.val:ZMod (s^2*p)))))=0:=by
  let Q:=s^2*p
  let R:=ZMod Q
  letI :Fact p.Prime:=⟨hp⟩
  let π:R→+*ZMod (s*p):=ZMod.castHom (show s*p∣s^2*p by exact ⟨s,by ring⟩) _
  obtain ⟨u,hu⟩:=hF;obtain ⟨v,hv⟩:=hG
  let A:=slope a b x*((u⁻¹:Rˣ):R)
  let B:R:=(u⁻¹:Rˣ)
  let C:=slope c d x*((v⁻¹:Rˣ):R)
  let D:R:=(v⁻¹:Rˣ)
  have hnil:(s:R)^3=0:=by
    rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff,show s^3=s^2*s by ring];exact Nat.mul_dvd_mul_left (s^2) hps
  let θ:R→+*ZMod p:=ZMod.castHom (dvd_mul_left p (s^2)) _
  obtain ⟨hsum,hprod⟩:=hd
  change θ (a+b)=θ (c+d) at hsum
  change θ (a*b)=θ (c*d) at hprod
  rw [map_add,map_add] at hsum
  rw [map_mul,map_mul] at hprod
  have huv:θ (u:R)=θ (v:R):=by
    rw [hu,hv];simp only [quad,map_mul,map_sub]
    linear_combination -(θ x)*hsum+hprod
  have hsl:θ (slope a b x)=θ (slope c d x):=by
    simp only [PetrowYoungBalancedDigit.slope,map_sub,map_mul,map_ofNat];linear_combination -hsum
  have hi:θ B=θ D:=by
    change θ ((u⁻¹:Rˣ):R)=θ ((v⁻¹:Rˣ):R)
    rw [map_units_inv,map_units_inv,huv]
  have hz:θ (A-C)=0:=by change θ (slope a b x*B-slope c d x*D)=0;rw [map_sub,map_mul,map_mul,hsl,hi,sub_self]
  have hj:θ (B-D-(A-C)*C)=0:=by rw [map_sub,map_sub,map_mul,hz,hi,sub_self,zero_mul,sub_self]
  have divp (z:R) (h:θ z=0):p∣z.val:=by
    rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff] at h
    exact h
  have ht:π (A-C)≠0:=by
    intro h0
    have e:(A-C)*((u:R)*(v:R))=slope a b x*(v:R)-(u:R)*slope c d x:=by
      have hA:A*(u:R)=slope a b x:=by simp [A,mul_assoc]
      have hC:C*(v:R)=slope c d x:=by simp [C,mul_assoc]
      linear_combination (v:R)*hA-(u:R)*hC
    have eq:=congrArg π e
    rw [map_mul,h0,zero_mul,hu,hv,map_sub] at eq
    exact hs (sub_eq_zero.mp eq.symm)
  have hzero:=linear_zero hp Hs χ hc (A-C) (B-D-(A-C)*C) (divp _ hz) (divp _ hj) ht
  have he (j:ZMod (s*p)):χ (quad a b (x+(s:R)*(j.val:R)))/χ (quad c d (x+(s:R)*(j.val:R)))=
      (χ (u:R)/χ (v:R))*χ (jet (s:R) (A-C) (B-D-(A-C)*C) (j.val:R)):=by
    rw [expand a b x s (j.val:R) u hu,expand c d x s (j.val:R) v hv]
    change χ ((u:R)*jet _ A B _)/χ ((v:R)*jet _ C D _)=_
    rw [map_mul,map_mul,jet_quot (s:R) A B C D _ hnil,map_mul]
    have hχ:χ (jet (s:R) C D (j.val:R))≠0:=MulChar.apply_ne_zero_iff.mpr (jet_unit (s:R) C D (j.val:R) hnil)
    have hvχ:χ (v:R)≠0:=(v.isUnit.map χ).ne_zero
    field_simp
  simp_rw [he];rw [←mul_sum,hzero,mul_zero]


end
end PetrowYoungCoalesced
#print axioms PetrowYoungCoalesced.coalesced_zero_fiber
