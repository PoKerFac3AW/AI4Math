import PetrowYoungBlueOddDigit
open Finset PetrowYoungCurvature PetrowYoungMixed
open scoped Classical
namespace PetrowYoungOddDepth
noncomputable section
set_option maxHeartbeats 800000
lemma mixed_kernel_eq {m n q:ℕ} [NeZero q] (hm:0<m) (hn:0<n) (hd:n∣m) (eq:q=m*n)
    (χ:DirichletCharacter ℂ q) (hc:χ.IsPrimitive) (t:ZMod q) :
    χ (1+(m:ZMod q)*t)=1 ↔ n∣t.val:=by
  subst q;exact mixed_kernel hm hn hd χ hc t

/-- Translation by p in the middle digits kills the entire fiber unless
the linear logarithmic coefficient is divisible by the full p^k. -/
theorem jet_digit_zero {p s:ℕ} (hp:p.Prime) (hs:0<s)
    [NeZero (s*p)] [NeZero (s^2*p)] (χ:DirichletCharacter ℂ (s^2*p)) (hc:χ.IsPrimitive)
    (a b:ZMod (s^2*p)) (hn:¬s∣a.val) :
    (∑ x:ZMod (s*p),χ (jet (s:ZMod (s^2*p)) a b (x.val:ZMod (s^2*p))))=0:=by
  let Q:=s^2*p
  let R:=ZMod Q
  let M:=s*p
  let F (x:ZMod M):=χ (jet (s:R) a b (x.val:R))
  let z:=χ (1+((s*p:ℕ):R)*a)
  have hz:z≠1:=fun h=>hn ((mixed_kernel_eq (m:=s*p) (n:=s) (Nat.mul_pos hs hp.pos) hs (dvd_mul_right ..)
    (by ring) χ hc a).mp h)
  have h0:(s:R)^2*(p:R)=0:=by rw [←Nat.cast_pow,←Nat.cast_mul];exact ZMod.natCast_self _
  have hj (x:R): jet (s:R) a b (x+(p:R))=(1+((s*p:ℕ):R)*a)*jet (s:R) a b x:=by
    unfold jet;rw [Nat.cast_mul]
    linear_combination (b*(2*x+(p:R))-a^2*x-(s:R)*a*b*x^2)*h0
  have step (x:ZMod M):F (x+(p:ZMod M))=z*F x:=by
    have he : s*((x+(p:ZMod M)).val:R)=(s:R)*((x.val:R)+(p:R)):=by
      rw [←Nat.cast_add]
      apply lift_eq
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      rw [ZMod.natCast_zmod_val,Nat.cast_add,ZMod.natCast_zmod_val]
    change χ (jet _ _ _ _)=_
    rw [jet_eq he,hj,map_mul]
  have hh:=Equiv.sum_comp (Equiv.addRight (p:ZMod M)) F
  change (∑ x:ZMod M,F (x+(p:ZMod M)))=∑ x:ZMod M,F x at hh
  simp_rw [step] at hh;rw [←mul_sum] at hh
  have he:(z-1)*(∑ x:ZMod M,F x)=0:=by rw [sub_mul,one_mul];exact sub_eq_zero.mpr hh
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hz)

/-- Natural radix coordinates, an *additive set bijection*; CRT would
not apply since the two moduli are not coprime. -/
def digits (b d q:ℕ) [NeZero b] [NeZero d] [NeZero q] (he:q=b*d):ZMod b×ZMod d ≃ ZMod q where
  toFun t:=((t.1.val+b*t.2.val:ℕ):ZMod q)
  invFun x:=((x.val:ZMod b),((x.val/b:ℕ):ZMod d))
  left_inv t:=by
    have h:t.1.val+b*t.2.val<q:=by
      rw [he];calc
        _ < b+b*t.2.val := Nat.add_lt_add_right t.1.val_lt _
        _ = b*(t.2.val+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ t.2.val_lt
    dsimp only
    rw [ZMod.val_natCast_of_lt h]
    apply Prod.ext
    · simp [Nat.cast_add,Nat.cast_mul]
    · rw [Nat.add_mul_div_left _ _ (NeZero.pos b),Nat.div_eq_of_lt t.1.val_lt,zero_add,ZMod.natCast_zmod_val]
  right_inv t:=by
    have h:t.val/b<d:=(Nat.div_lt_iff_lt_mul (NeZero.pos b)).mpr (by rw [Nat.mul_comm,←he];exact t.val_lt)
    dsimp only
    rw [ZMod.val_natCast,ZMod.val_natCast_of_lt h,Nat.mod_add_div,ZMod.natCast_zmod_val]
end
end PetrowYoungOddDepth
#print axioms PetrowYoungOddDepth.jet_digit_zero
#print axioms PetrowYoungOddDepth.digits