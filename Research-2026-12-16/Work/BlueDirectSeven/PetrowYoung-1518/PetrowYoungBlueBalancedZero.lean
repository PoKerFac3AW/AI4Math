import PetrowYoungBlueBalancedDigit
import PetrowYoungBlueDigitReduction
open Finset PetrowYoungCurvature PetrowYoungOddDepth PetrowYoungBalancedDigit
open scoped Classical
namespace PetrowYoungBalancedDigit
noncomputable section
set_option maxHeartbeats 780000
/-- Nonstationary active residues vanish at the full p^k depth, rather
than treating every residue critical modulo p as a stationary root. -/
theorem zero_fiber {p s:ℕ} (hp:p.Prime) (Hs:0<s) (hps:p∣s)
    [NeZero (s*p)] [NeZero (s^2*p)] (χ:DirichletCharacter ℂ (s^2*p)) (hc:χ.IsPrimitive)
    (a b c d x:ZMod (s^2*p)) (hF:IsUnit (quad a b x)) (hG:IsUnit (quad c d x))
    (hs:let π:=ZMod.castHom (show s∣s^2*p by exact ⟨s*p,by ring⟩) (ZMod s);
      π (slope a b x*quad c d x)≠π (quad a b x*slope c d x)) :
    (∑ j:ZMod (s*p),χ (quad a b (x+(s:ZMod (s^2*p))*(j.val:ZMod (s^2*p))))/
                       χ (quad c d (x+(s:ZMod (s^2*p))*(j.val:ZMod (s^2*p)))))=0:=by
  let Q:=s^2*p
  let R:=ZMod Q
  let π:R→+*ZMod s:=ZMod.castHom (show s∣s^2*p by exact ⟨s*p,by ring⟩) _
  obtain ⟨u,hu⟩:=hF;obtain ⟨v,hv⟩:=hG
  let A:=slope a b x*((u⁻¹:Rˣ):R)
  let B:R:=(u⁻¹:Rˣ)
  let C:=slope c d x*((v⁻¹:Rˣ):R)
  let D:R:=(v⁻¹:Rˣ)
  have hnil:(s:R)^3=0:=by
    rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff,show s^3=s^2*s by ring];exact Nat.mul_dvd_mul_left (s^2) hps
  have ht:¬s∣(A-C).val:=by
    intro hd
    have h0:π (A-C)=0:=by rw [←ZMod.natCast_zmod_val (A-C),map_natCast];exact (ZMod.natCast_eq_zero_iff ..).mpr hd
    have e:(A-C)*((u:R)*(v:R))=slope a b x*(v:R)-(u:R)*slope c d x:=by
      have hA:A*(u:R)=slope a b x:=by simp [A,mul_assoc]
      have hC:C*(v:R)=slope c d x:=by simp [C,mul_assoc]
      linear_combination (v:R)*hA-(u:R)*hC
    have eq:=congrArg π e
    rw [map_mul,h0,zero_mul,hu,hv,map_sub] at eq
    exact hs (sub_eq_zero.mp eq.symm)
  have hzero:=jet_digit_zero hp Hs χ hc (A-C) (B-D-(A-C)*C) ht
  have he (j:ZMod (s*p)):χ (quad a b (x+(s:R)*(j.val:R)))/χ (quad c d (x+(s:R)*(j.val:R)))=
      (χ (u:R)/χ (v:R))*χ (jet (s:R) (A-C) (B-D-(A-C)*C) (j.val:R)):=by
    rw [expand a b x s (j.val:R) u hu,expand c d x s (j.val:R) v hv]
    change χ ((u:R)*jet _ A B _)/χ ((v:R)*jet _ C D _)=_
    rw [map_mul,map_mul,jet_quot (s:R) A B C D _ hnil,map_mul]
    have hχ:χ (jet (s:R) C D (j.val:R))≠0:=MulChar.apply_ne_zero_iff.mpr (jet_unit (s:R) C D (j.val:R) hnil)
    have hvχ:χ (v:R)≠0:=(v.isUnit.map χ).ne_zero
    field_simp
  simp_rw [he];rw [←mul_sum,hzero,mul_zero]

lemma unit_reduction {p t q:ℕ} (hp:p.Prime) [NeZero q] (ht:0<t) (eh:q=p^t)
    (π:ZMod q→+*ZMod p) (x:ZMod q):IsUnit x ↔ π x≠0:=by
  letI :Fact p.Prime:=⟨hp⟩
  subst q
  rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.isUnit_natCast_iff_not_dvd_pow hp ht,
    ne_eq,ZMod.natCast_eq_zero_iff]

theorem nonunit_fiber {p s t:ℕ} (hp:p.Prime) (ht:0<t) (eh:s^2*p=p^t) (hps:p∣s)
    [NeZero (s*p)] [NeZero (s^2*p)] (χ:DirichletCharacter ℂ (s^2*p)) (a b c d x:ZMod (s^2*p))
    (h:¬IsUnit (quad a b x) ∨ ¬IsUnit (quad c d x)) :
    (∑ j:ZMod (s*p),χ (quad a b (x+(s:ZMod (s^2*p))*(j.val:ZMod (s^2*p))))/
                       χ (quad c d (x+(s:ZMod (s^2*p))*(j.val:ZMod (s^2*p)))))=0:=by
  let π:=ZMod.castHom (dvd_mul_left p (s^2)) (ZMod p)
  have hs0:(s:ZMod p)=0:=(ZMod.natCast_eq_zero_iff ..).mpr hps
  apply sum_eq_zero;intro j _
  have hnu (a b:ZMod (s^2*p)) (hn:¬IsUnit (quad a b x)):χ (quad a b (x+(s:ZMod (s^2*p))*(j.val:ZMod (s^2*p))))=0:=by
    apply χ.map_nonunit;intro hu;apply hn
    apply (unit_reduction hp ht eh π _).mpr
    have H:=(unit_reduction hp ht eh π _).mp hu
    simpa only [quad,map_mul,map_sub,map_add,map_natCast,hs0,zero_mul,add_zero] using H
  rcases h with h|h
  · rw [hnu a b h,zero_div]
  · rw [hnu c d h,div_zero]
end
end PetrowYoungBalancedDigit
#print axioms PetrowYoungBalancedDigit.zero_fiber
#print axioms PetrowYoungBalancedDigit.nonunit_fiber