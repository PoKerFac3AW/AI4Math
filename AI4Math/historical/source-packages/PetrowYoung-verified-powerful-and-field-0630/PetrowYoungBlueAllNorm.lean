import PetrowYoungBlueTwoAdic
open Finset Polynomial PetrowYoungContent PetrowYoungDepth PetrowYoungLocalContent
open scoped Classical
namespace PetrowYoungAllSquare
noncomputable section
set_option maxHeartbeats 900000
theorem chart {n:ℕ} [NeZero n] (a b c d:ℤ) (U:Finset (ZMod n))
    (hU:∀ y∈U,(normalized (a:ZMod n) b c d).eval y=0 ∧ IsUnit ((G (c:ZMod n) d).eval y))
    {e:ℕ} (π:ZMod n→+*ZMod e) (y:ZMod e) (hy:y∈U.image π) :
    (normalized (a:ZMod e) b c d).eval y=0 ∧ IsUnit ((G (c:ZMod e) d).eval y) := by
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
  have h:=congrArg π (hU x hx).1
  have h':=((hU x hx).2).map π
  rw [map_zero,←Polynomial.eval_map_apply,map_normalized,map_intCast,map_intCast,map_intCast,map_intCast] at h
  rw [←Polynomial.eval_map_apply,map_G,map_intCast,map_intCast] at h'
  exact ⟨h,h'⟩

theorem normalized_all {m n g:ℕ} [NeZero m] [NeZero n] (hg:0<g) (hm:m=n*g)
    (a b u v w c d:ℤ) (hz:1=(n:ℤ)*u+a*v+b*w) (T:Finset (ZMod m))
    (hT:∀ x∈T, (g:ZMod m)*(normalized (a:ZMod m) b c d).eval x=0 ∧
        IsUnit ((G (c:ZMod m) d).eval x)) : T.card≤(8*3^n.primeFactors.card)*g := by
  let ρ:ZMod m→+*ZMod n:=ZMod.castHom (show n∣m from ⟨g,hm⟩) _
  let U:=T.image ρ
  have hU y (hy:y∈U) : (normalized (a:ZMod n) b c d).eval y=0 ∧ IsUnit ((G (c:ZMod n) d).eval y) := by
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    obtain ⟨hz',hu⟩:=hT x hx
    have h:=cancel_content hg hm ρ hz'
    have h':=hu.map ρ
    rw [←Polynomial.eval_map_apply,map_normalized,map_intCast,map_intCast,map_intCast,map_intCast] at h
    rw [←Polynomial.eval_map_apply,map_G,map_intCast,map_intCast] at h'
    exact ⟨h,h'⟩
  obtain ⟨k,z,ho,he⟩:=Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
  have hz0:z≠0:=by intro hh;simp [hh] at he;exact (NeZero.ne n) he
  letI :NeZero z:=⟨hz0⟩
  have hd:2^k∣n:=⟨z,he⟩
  have hzn:z∣n:=⟨2^k,he.trans (Nat.mul_comm ..)⟩
  let π:ZMod n→+*ZMod (2^k):=ZMod.castHom hd _
  let σ:ZMod n→+*ZMod z:=ZMod.castHom hzn _
  have hodd:¬2∣z:=by simpa only [←even_iff_two_dvd,Nat.not_even_iff_odd] using ho
  have haz:1=(z:ℤ)*((2:ℤ)^k*u)+a*v+b*w:=by rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hz;linear_combination hz
  have hzcard:(U.image σ).card≤3^z.primeFactors.card := by
    have h:=PetrowYoungGlobal.normalized_global (m:=z) (n:=z) (g:=1) (by decide) (by simp) hodd a b ((2:ℤ)^k*u) v w c d haz (U.image σ) (fun y hy=>by
      simpa only [Nat.cast_one,one_mul] using chart a b c d U hU σ y hy)
    simpa using h
  have hdyad:(U.image π).card≤8:=by
    by_cases hk:k=0
    · have h:=card_le_card (subset_univ (U.image π));simp only [card_univ,ZMod.card,hk,pow_zero] at h;omega
    have h2:2∣n:=(dvd_pow_self (2:ℕ) hk).trans hd
    have hw:(1:ZMod 2)=(n:ZMod 2)*u+(a:ZMod 2)*v+(b:ZMod 2)*w := by exact_mod_cast congrArg (fun t:ℤ=>(t:ZMod 2)) hz
    have hn2:(n:ZMod 2)=0:=(ZMod.natCast_eq_zero_iff ..).mpr h2
    have hab:(a:ZMod 2)≠0 ∨ (b:ZMod 2)≠0:=by by_contra! hh;simp [hn2,hh.1,hh.2] at hw
    exact PetrowYoungTwoAdic.count a b c d hab (U.image π) (chart a b c d U hU π)
  let f (x:U) : (U.image π)×(U.image σ):=(⟨π x.val,mem_image_of_mem _ x.prop⟩,⟨σ x.val,mem_image_of_mem _ x.prop⟩)
  have hcop:(2^k).Coprime z := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left k
  have hf:Function.Injective f:=by
    intro x y h
    have e₁:π x.val=π y.val:=congrArg (fun t:(U.image π)×(U.image σ)=>t.1.val) h
    have e₂:σ x.val=σ y.val:=congrArg (fun t:(U.image π)×(U.image σ)=>t.2.val) h
    rw [←ZMod.natCast_zmod_val x.val,←ZMod.natCast_zmod_val y.val,map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff'] at e₁ e₂
    have e:x.val.val ≡ y.val.val [MOD n]:=by
      have h0:(x.val.val ≡ y.val.val [MOD 2^k*z]):=(Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨e₁,e₂⟩
      exact (congrArg (fun j=> Nat.ModEq j x.val.val y.val.val) he).mpr h0
    apply Subtype.ext
    rw [←ZMod.natCast_zmod_val x.val,←ZMod.natCast_zmod_val y.val,ZMod.natCast_eq_natCast_iff'];exact e
  have hJ:U.card≤(U.image π).card*(U.image σ).card:=by simpa only [Fintype.card_coe,Fintype.card_prod] using Fintype.card_le_of_injective f hf
  have hsub:z.primeFactors⊆n.primeFactors:=by
    intro p hp;exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,(Nat.dvd_of_mem_primeFactors hp).trans hzn,NeZero.ne n⟩
  exact (image_cost hm ρ T).trans (Nat.mul_le_mul_right _ (hJ.trans (Nat.mul_le_mul hdyad (hzcard.trans (Nat.pow_le_pow_right (by decide:0<3) (card_le_card hsub))))))
end
end PetrowYoungAllSquare
#print axioms PetrowYoungAllSquare.normalized_all