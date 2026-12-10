import PetrowYoungBlueOddDigit
open Finset Complex PetrowYoungCurvature PetrowYoungOddDepth
open scoped Classical ComplexConjugate
namespace PetrowYoungBalancedDigit
noncomputable section
set_option maxHeartbeats 780000
def quad {R:Type*} [CommRing R] (a b x:R):R:=(x-a)*(x-b)
def slope {R:Type*} [CommRing R] (a b x:R):R:=2*x-a-b
lemma expand {R:Type*} [CommRing R] (a b c s x:R) (u:Rˣ) (hu:(u:R)=quad a b c):
    quad a b (c+s*x)=(u:R)*jet s (slope a b c*(u⁻¹:Rˣ)) ((u⁻¹:Rˣ):R) x:=by
  have eu:(u:R)*((u⁻¹:Rˣ):R)=1:=Units.mul_inv u
  unfold jet quad slope
  calc
    _ = (u:R)+(s*x*(2*c-a-b)+s^2*x^2)*((u:R)*((u⁻¹:Rˣ):R)) := by rw [eu,hu];unfold quad;ring
    _ = _ := by ring
/-- Two monic quadratics giving distinct reduced polynomials at an odd
prime have nonzero logarithmic curvature at every active critical point. -/
lemma curvature {K:Type*} [Field K] {a b c d x:K} (h2:(2:K)≠0)
    (hF:quad a b x≠0) (hG:quad c d x≠0)
    (hd:a+b≠c+d ∨ a*b≠c*d) (hs:slope a b x*quad c d x=quad a b x*slope c d x) :
    2*((quad a b x)⁻¹-(quad c d x)⁻¹-
      (slope a b x*(quad a b x)⁻¹-slope c d x*(quad c d x)⁻¹)*(slope c d x*(quad c d x)⁻¹))-
      (slope a b x*(quad a b x)⁻¹-slope c d x*(quad c d x)⁻¹)^2≠0:=by
  have he:slope a b x*(quad a b x)⁻¹=slope c d x*(quad c d x)⁻¹:=by
    field_simp;linear_combination hs
  rw [he,sub_self,zero_mul,sub_zero,zero_pow (by decide:2 ≠ 0),sub_zero]
  apply mul_ne_zero h2;apply sub_ne_zero.mpr
  intro hi
  have e:quad a b x=quad c d x:=inv_injective hi
  rw [e] at hs
  have ed:slope a b x=slope c d x:=mul_right_cancel₀ hG (hs.trans (mul_comm ..))
  unfold slope at ed
  have eqsum:a+b=c+d:=by linear_combination -ed
  have eqprod:a*b=c*d:=by unfold quad at e;linear_combination e+x*eqsum
  exact hd.elim (fun h=>h eqsum) (fun h=>h eqprod)

theorem fiber {p s:ℕ} (hp:p.Prime) (Hs:0<s) (hps:p∣s)
    [NeZero (s*p)] [NeZero (s^2*p)] (χ:DirichletCharacter ℂ (s^2*p)) (hc:χ.IsPrimitive)
    (a b c d x:ZMod (s^2*p)) (hF:IsUnit (quad a b x)) (hG:IsUnit (quad c d x))
    (h2:(2:ZMod p)≠0)
    (hd:let π:=ZMod.castHom (dvd_mul_left p (s^2)) (ZMod p);π (a+b)≠π (c+d) ∨ π (a*b)≠π (c*d))
    (hs:let π:=ZMod.castHom (dvd_mul_left p (s^2)) (ZMod p);
      π (slope a b x*quad c d x)=π (quad a b x*slope c d x)) :
    ‖∑ j:ZMod (s*p),χ (quad a b (x+(s:ZMod (s^2*p))*(j.val:ZMod (s^2*p))))/
                       χ (quad c d (x+(s:ZMod (s^2*p))*(j.val:ZMod (s^2*p))))‖^2≤((s^2*p:ℕ):ℝ):=by
  letI :Fact p.Prime:=⟨hp⟩
  let Q:=s^2*p
  let R:=ZMod Q
  let π:R→+*ZMod p:=ZMod.castHom (dvd_mul_left p (s^2)) _
  obtain ⟨u,hu⟩:=hF;obtain ⟨v,hv⟩:=hG
  let A:=slope a b x*((u⁻¹:Rˣ):R)
  let B:R:=(u⁻¹:Rˣ)
  let C:=slope c d x*((v⁻¹:Rˣ):R)
  let D:R:=(v⁻¹:Rˣ)
  have hnil:(s:R)^3=0:=by
    rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff,show s^3=s^2*s by ring];exact Nat.mul_dvd_mul_left (s^2) hps
  have hn:(π (2*(B-D-(A-C)*C)-(A-C)^2))≠0:=by
    have hu':π (u:R)≠0:=(u.isUnit.map π).ne_zero
    have hv':π (v:R)≠0:=(v.isUnit.map π).ne_zero
    have eu:π (((u⁻¹:Rˣ):R))=(π (u:R))⁻¹:=map_units_inv π u
    have ev:π (((v⁻¹:Rˣ):R))=(π (v:R))⁻¹:=map_units_inv π v
    simp only [A,B,C,D,map_sub,map_mul,map_pow,map_ofNat,eu,ev,hu,hv,quad,slope] at *
    exact curvature (a:=π a) (b:=π b) (c:=π c) (d:=π d) (x:=π x) h2 hu' hv' (by simpa only [map_add,map_mul] using hd) hs
  have ht:=jet_digit_bound hp Hs hps χ hc (A-C) (B-D-(A-C)*C) hn
  have he (j:ZMod (s*p)):χ (quad a b (x+(s:R)*(j.val:R)))/χ (quad c d (x+(s:R)*(j.val:R)))=
      (χ (u:R)/χ (v:R))*χ (jet (s:R) (A-C) (B-D-(A-C)*C) (j.val:R)):=by
    rw [expand a b x s (j.val:R) u hu,expand c d x s (j.val:R) v hv]
    change χ ((u:R)*jet _ A B _)/χ ((v:R)*jet _ C D _)=_
    rw [map_mul,map_mul,jet_quot (s:R) A B C D _ hnil,map_mul]
    have hχ:χ (jet (s:R) C D (j.val:R))≠0:=MulChar.apply_ne_zero_iff.mpr (jet_unit (s:R) C D (j.val:R) hnil)
    have hvχ:χ (v:R)≠0:=(v.isUnit.map χ).ne_zero
    field_simp
  simp_rw [he]
  rw [←mul_sum,norm_mul,norm_div,χ.unit_norm_eq_one u,χ.unit_norm_eq_one v,div_one,one_mul]
  exact ht
end
end PetrowYoungBalancedDigit
#print axioms PetrowYoungBalancedDigit.fiber