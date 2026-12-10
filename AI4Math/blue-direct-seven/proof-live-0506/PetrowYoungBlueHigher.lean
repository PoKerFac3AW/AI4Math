import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace PetrowYoungHigher
noncomputable section
private lemma pow_sqzero {S:Type*} [CommRing S] (x:S) (h:x^2=0) (n:ℕ) :
    (1+x)^n=1+(n:S)*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (n:S)*h

/-- For every m (not merely prime) the restriction of a primitive character
modulo m² to 1+m Z is a *faithful* additive character on Z/m. In particular
every nonzero derivative modulo pᵉ is detected, not only unit derivatives. -/
theorem square_kernel_faithful {m:ℕ} (hm:0<m) [NeZero (m^2)]
    (χ:DirichletCharacter ℂ (m^2)) (hc:χ.IsPrimitive) (c:ZMod (m^2)) :
    χ (1+(m:ZMod (m^2))*c)=1 ↔ m ∣ c.val := by
  classical
  have hnil : (m:ZMod (m^2))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have hmc : ((m:ZMod (m^2))*c)^2=0 := by rw [mul_pow,hnil,zero_mul]
  constructor
  · intro hbad
    let d := c.val.gcd m
    have hd : d∣m := Nat.gcd_dvd_right _ _
    have hdpos : 0<d := Nat.gcd_pos_of_pos_right _ hm
    have hdiv : m*d∣m^2 := by rw [pow_two];exact Nat.mul_dvd_mul_left m hd
    let u : ZMod (m^2) := (c.val.gcdA m:ℤ)
    let v : ZMod (m^2) := (c.val.gcdB m:ℤ)
    have hbez : (d:ZMod (m^2))=c*u+(m:ZMod (m^2))*v := by
      have h := congrArg (fun z : ℤ => (z:ZMod (m^2))) (Nat.gcd_eq_gcd_ab c.val m)
      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_zmod_val] using h
    have hstep : χ (1+(m*d:ℕ))=1 := by
      have he : (1+(m:ZMod (m^2))*c)^u.val=1+(m*d:ℕ) := by
        rw [pow_sqzero _ hmc,ZMod.natCast_zmod_val,Nat.cast_mul,hbez]
        linear_combination -v*hnil
      rw [←he,map_pow,hbad,one_pow]
    have hfac : χ.FactorsThrough (m*d) := by
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hdiv]
      intro w hw
      have hw' : ZMod.unitsMap hdiv w=1 := hw
      rw [←Units.val_inj,Units.val_one,ZMod.unitsMap_def,Units.coe_map] at hw'
      have hh : ZMod.castHom hdiv (ZMod (m*d)) w.val = ((w.val.val:ℤ):ZMod (m*d)) := by simp
      rw [MonoidHom.coe_ofClass,hh,←Int.cast_one,eq_comm,ZMod.intCast_eq_intCast_iff_dvd_sub] at hw'
      obtain ⟨b,hb⟩ := hw'
      have hc' : (w:ZMod (m^2))-1=((m*d:ℕ):ZMod (m^2))*(b:ZMod (m^2)) := by
        have hz := congrArg (fun z : ℤ => (z:ZMod (m^2))) hb
        simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_one,Int.cast_mul,ZMod.natCast_zmod_val] using hz
      have hd0 : ((m*d:ℕ):ZMod (m^2))^2=0 := by rw [Nat.cast_mul,mul_pow,hnil,zero_mul]
      have he : (1+((m*d:ℕ):ZMod (m^2)))^(b:ZMod (m^2)).val=(w:ZMod (m^2)) := by
        rw [pow_sqzero _ hd0,ZMod.natCast_zmod_val]
        linear_combination -hc'
      rw [MonoidHom.mem_ker,←Units.val_inj,MulChar.coe_toUnitHom,Units.val_one,←he,map_pow,hstep,one_pow]
    have hdd := χ.conductor_dvd_of_mem_conductorSet ((χ.mem_conductorSet_iff).2 hfac)
    rw [show χ.conductor=m^2 from hc] at hdd
    have hle := Nat.le_of_dvd (Nat.mul_pos hm hdpos) hdd
    have hdle := Nat.le_of_dvd hm hd
    have he:d=m := by nlinarith
    exact dvd_trans (dvd_of_eq he.symm) (show d∣c.val from Nat.gcd_dvd_left _ _)
  · rintro ⟨b,hb⟩
    have hh : c=(m:ZMod (m^2))*(b:ZMod (m^2)) := by
      simpa using congrArg (fun z:ℕ => (z:ZMod (m^2))) hb
    rw [hh,←mul_assoc,←pow_two,hnil,zero_mul,add_zero,map_one]
end
end PetrowYoungHigher
#print axioms PetrowYoungHigher.square_kernel_faithful
