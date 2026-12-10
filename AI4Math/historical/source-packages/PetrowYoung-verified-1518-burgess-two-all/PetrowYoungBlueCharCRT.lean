import PetrowYoungBlueOddPowerContent
import PetrowYoungBlueGeneralAmplify
open Finset Polynomial PetrowYoungGeneral PetrowYoungBalancedDigit PetrowYoungMoment
open scoped Classical
namespace PetrowYoungCRT
noncomputable section
set_option maxHeartbeats 800000
variable {m n:ℕ}
def leftChar (h:m.Coprime n) (χ:DirichletCharacter ℂ (m*n)):DirichletCharacter ℂ m where
  toFun x:=χ ((ZMod.chineseRemainder h).symm (x,1))
  map_one':=by change χ ((ZMod.chineseRemainder h).symm 1)=1;rw [map_one,map_one]
  map_mul' x y:=by
    change χ ((ZMod.chineseRemainder h).symm (x*y,1))=_
    rw [show (x*y,(1:ZMod n))=(x,1)*(y,1) by simp,map_mul,map_mul]
  map_nonunit' x hx:=by
    apply χ.map_nonunit;intro hu;apply hx
    have hh:=hu.map (ZMod.chineseRemainder h)
    rw [RingEquiv.apply_symm_apply] at hh
    exact hh.map (RingHom.fst (ZMod m) (ZMod n))

def rightChar (h:m.Coprime n) (χ:DirichletCharacter ℂ (m*n)):DirichletCharacter ℂ n where
  toFun x:=χ ((ZMod.chineseRemainder h).symm (1,x))
  map_one':=by change χ ((ZMod.chineseRemainder h).symm 1)=1;rw [map_one,map_one]
  map_mul' x y:=by
    change χ ((ZMod.chineseRemainder h).symm (1,x*y))=_
    rw [show ((1:ZMod m),x*y)=(1,x)*(1,y) by simp,map_mul,map_mul]
  map_nonunit' x hx:=by
    apply χ.map_nonunit;intro hu;apply hx
    have hh:=hu.map (ZMod.chineseRemainder h)
    rw [RingEquiv.apply_symm_apply] at hh
    exact hh.map (RingHom.snd (ZMod m) (ZMod n))

theorem split_apply (h:m.Coprime n) (χ:DirichletCharacter ℂ (m*n)) (x:ZMod (m*n)):
    χ x=(leftChar h χ) ((ZMod.chineseRemainder h x).1)*(rightChar h χ) ((ZMod.chineseRemainder h x).2):=by
  let e:=ZMod.chineseRemainder h
  change χ x=χ (e.symm ((e x).1,1))*χ (e.symm (1,(e x).2))
  rw [←map_mul,←map_mul];congr 1
  apply e.injective;rw [RingEquiv.apply_symm_apply];ext <;> simp

lemma projections [NeZero (m*n)] (h:m.Coprime n) (x:ZMod (m*n)):
    (ZMod.chineseRemainder h x).1=ZMod.cast (R:=ZMod m) x ∧
    (ZMod.chineseRemainder h x).2=ZMod.cast (R:=ZMod n) x:=by
  rw [←ZMod.natCast_zmod_val x,map_natCast]
  simp only [Prod.fst_natCast,Prod.snd_natCast,ZMod.cast_natCast (m.dvd_mul_right n),ZMod.cast_natCast (n.dvd_mul_left m),and_self]

theorem primitive_factors [NeZero m] [NeZero n] [NeZero (m*n)] (h:m.Coprime n)
    (χ:DirichletCharacter ℂ (m*n)) (hc:χ.IsPrimitive):
    (leftChar h χ).IsPrimitive ∧ (rightChar h χ).IsPrimitive:=by
  let L:=leftChar h χ
  let R:=rightChar h χ
  let A:=DirichletCharacter.changeLevel (m.dvd_mul_right n) L
  let B:=DirichletCharacter.changeLevel (n.dvd_mul_left m) R
  have e:χ=A*B:=by
    apply MulChar.ext;intro u
    have hh:=split_apply h χ (u:ZMod (m*n))
    rw [(projections h _).1,(projections h _).2] at hh
    simpa only [A,B,MulChar.mul_apply,DirichletCharacter.changeLevel_eq_cast_of_dvd,L,R] using hh
  have div:=DirichletCharacter.conductor_mul_dvd_lcm_conductor A B
  rw [←e,show χ.conductor=m*n from hc] at div
  change m*n∣(DirichletCharacter.changeLevel _ L).conductor.lcm (DirichletCharacter.changeLevel _ R).conductor at div
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel] at div
  have dv:m*n∣L.conductor*R.conductor:=div.trans (Nat.lcm_dvd (L.conductor.dvd_mul_right _) (R.conductor.dvd_mul_left _))
  have hm:=Nat.le_of_dvd (NeZero.pos m) L.conductor_dvd_level
  have hn:=Nat.le_of_dvd (NeZero.pos n) R.conductor_dvd_level
  have hd:=Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero L.conductor_ne_zero) (Nat.pos_of_ne_zero R.conductor_ne_zero)) dv
  constructor
  · change L.conductor=m;by_contra! ht
    exact (not_lt_of_ge hd) (lt_of_le_of_lt (Nat.mul_le_mul_left L.conductor hn) (Nat.mul_lt_mul_of_pos_right (by omega:L.conductor<m) (NeZero.pos n)))
  · change R.conductor=n;by_contra! ht
    exact (not_lt_of_ge hd) (lt_of_le_of_lt (Nat.mul_le_mul_right R.conductor hm) (Nat.mul_lt_mul_of_pos_left (by omega:R.conductor<n) (NeZero.pos m)))
end
end PetrowYoungCRT
#print axioms PetrowYoungCRT.primitive_factors