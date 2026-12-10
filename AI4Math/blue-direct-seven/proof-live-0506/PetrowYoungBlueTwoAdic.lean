import PetrowYoungBlueOddFamily
open Finset Function Polynomial PetrowYoungContent PetrowYoungDepth PetrowYoungHensel
open scoped Classical
namespace PetrowYoungTwoAdic
noncomputable section
set_option maxHeartbeats 850000
/-- At a normalized active dyadic stationary root the derivative is exactly
twice a unit. Odd-prime separability must *not* be assumed at 2. -/
theorem odd_linear {a b c d x:ZMod 2} (hab:a≠0 ∨ b≠0)
    (hu:IsUnit ((G c d).eval x)) (hW:(normalized a b c d).eval x=0) :
    (lin a b).eval x ≠0 := by
  intro h
  rw [normalized,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_mul,h,zero_mul,sub_zero] at hW
  have ha: a=0 := (mul_eq_zero.mp hW).resolve_right hu.ne_zero
  have hb:b=0 := by simpa [lin,ha] using h
  exact hab.elim (fun h=>h ha) (fun h=>h hb)

/-- Uniform bound 8 for *all* normalized dyadic depths, all shifts. The extra
factor 2 comes from cancellation of 2*d, not from ignoring the singular prime. -/
theorem count {k:ℕ} [NeZero (2^k)] (a b c d:ℤ)
    (hab:(a:ZMod 2)≠0 ∨ (b:ZMod 2)≠0) (T:Finset (ZMod (2^k)))
    (hT:∀x∈T,(normalized (a:ZMod (2^k)) b c d).eval x=0 ∧ IsUnit ((G (c:ZMod (2^k)) d).eval x)) :
    T.card≤8 := by
  by_cases hs:k<2
  · have h:=card_le_card (subset_univ T);simp only [card_univ,ZMod.card] at h
    exact h.trans ((Nat.pow_le_pow_right (by decide:0<2) (by omega:k≤2)).trans (by decide))
  have hk:0<k := by omega
  let M:=2^k
  let n:=2^(k-1)
  have en:M=n*2 := by dsimp [M,n];rw [←pow_succ,show k-1+1=k by omega]
  have hn:0<n := by dsimp [n];positivity
  letI : NeZero n:=⟨hn.ne'⟩
  have h4:4∣M := by exact pow_dvd_pow (2:ℕ) (show 2≤k by omega)
  let π4:ZMod M→+*ZMod 4:=ZMod.castHom h4 _
  let π2:=down 2 k hk
  let ρ:ZMod M→+*ZMod n:=ZMod.castHom (show n∣M from ⟨2,en⟩) _
  let P:=normalized (a:ZMod M) b c d
  let L:=lin (a:ZMod M) b
  have hodd y (hy:y∈T) : π2 (L.eval y)≠0 := by
    have hG:=((hT y hy).2).map π2
    rw [←Polynomial.eval_map_apply,PetrowYoungLocalContent.map_G,map_intCast,map_intCast] at hG
    have h0:=congrArg π2 (hT y hy).1
    rw [map_zero,←Polynomial.eval_map_apply,PetrowYoungLocalContent.map_normalized,map_intCast,map_intCast,map_intCast,map_intCast] at h0
    have hh:=odd_linear hab hG h0
    rw [←Polynomial.eval_map_apply]
    simpa only [L,lin,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,map_intCast,Polynomial.map_intCast] using hh
  have uniq x (hx:x∈T) y (hy:y∈T) (ee:π4 x=π4 y) : ρ x=ρ y := by
    let z:=x-y
    have hz:π4 z=0 := by dsimp only [z];rw [map_sub,ee,sub_self]
    have hdiv:4∣z.val := by
      rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff] at hz;exact hz
    obtain ⟨e,he⟩:=hdiv
    have hz4:z=4*(e:ZMod M) := by
      rw [←ZMod.natCast_zmod_val z,he,Nat.cast_mul,Nat.cast_ofNat]
    obtain ⟨C0,h⟩:=P.exists_mul_sq_add_linear_part_eq_eval_add y z
    rw [show y+z=x by dsimp [z];ring,(hT x hx).1,(hT y hy).1,add_zero] at h
    have hd : P.derivative.eval y= -2*L.eval y := by
      simp only [P,L,deriv_normalized,Polynomial.eval_mul,Polynomial.eval_neg,Polynomial.eval_C]
    let w:=2*C0*(e:ZMod M)-L.eval y
    have hw : IsUnit w := unit_of_reduction hk _ (by
      change π2 w≠0
      simp only [w,map_sub,map_mul,map_ofNat]
      have h20 : (2:ZMod 2)=0 := by decide
      rw [h20,zero_mul,zero_mul,zero_sub];exact neg_ne_zero.mpr (hodd y hy))
    rw [hd] at h
    have hz' : w*(2*z)=0 := by dsimp [w];rw [hz4] at h ⊢;linear_combination h
    have hzero : (2:ZMod M)*z=0 := hw.mul_right_injective (by simpa using hz')
    have hcan:=cancel_content (c:=2) (by decide) en ρ hzero
    dsimp only [z] at hcan;rw [map_sub] at hcan;exact sub_eq_zero.mp hcan
  let f (x:T):ZMod 4 × Fin 2:=(π4 x.val,⟨x.val.val/n,(Nat.div_lt_iff_lt_mul hn).mpr
    (by rw [Nat.mul_comm 2 n,←en];exact x.val.val_lt)⟩)
  have hf:Injective f := by
    intro x y hh
    have e:=uniq x.val x.prop y.val y.prop (congrArg Prod.fst hh)
    rw [←ZMod.natCast_zmod_val x.val,←ZMod.natCast_zmod_val y.val,map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff'] at e
    have eqdiv:x.val.val/n=y.val.val/n := congrArg (fun w:ZMod 4×Fin 2=>w.2.val) hh
    have eqv:x.val.val=y.val.val := by
      calc _ = x.val.val%n+n*(x.val.val/n) := (Nat.mod_add_div ..).symm
           _ = y.val.val%n+n*(y.val.val/n) := by rw [e,eqdiv]
           _ = _ := Nat.mod_add_div ..
    apply Subtype.ext
    simpa using congrArg (fun j:ℕ=>(j:ZMod M)) eqv
  simpa only [Fintype.card_coe,Fintype.card_prod,ZMod.card,Fintype.card_fin] using Fintype.card_le_of_injective f hf
end
end PetrowYoungTwoAdic
#print axioms PetrowYoungTwoAdic.count