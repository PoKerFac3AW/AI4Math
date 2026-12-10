import PetrowYoungBlueUnbounded
import PetrowYoungBlueRadical
open Finset Polynomial PetrowYoungContent PetrowYoungDepth PetrowYoungLocalContent PetrowYoungCRT
open scoped Classical
namespace PetrowYoungGlobal
noncomputable section
set_option maxHeartbeats 850000
/-- Remove the complete shared content against the modulus in one operation.
The Bézout identity ensures every remaining residue prime sees at least one
of a,b nonzero, even if m has repeated prime factors. -/
theorem reduce (m:ℕ) (hm:0<m) (A B:ℤ) :
    ∃ g n:ℕ,0<g ∧ 0<n ∧ m=n*g ∧ ∃ a b u v w:ℤ,
      A=(g:ℤ)*a ∧ B=(g:ℤ)*b ∧ 1=n*u+a*v+b*w := by
  let h:=Int.gcd A B
  let g:=Nat.gcd m h
  have hg:0<g:=Nat.gcd_pos_of_pos_left h hm
  obtain ⟨n,hn⟩:=Nat.gcd_dvd_left m h
  have hd:g∣h:=Nat.gcd_dvd_right m h
  have hd':(g:ℤ)∣h := by exact_mod_cast hd
  obtain ⟨a,ha⟩:=hd'.trans (Int.gcd_dvd_left A B)
  obtain ⟨b,hb⟩:=hd'.trans (Int.gcd_dvd_right A B)
  have g0:(g:ℤ)≠0 := by exact_mod_cast hg.ne'
  have hn':(m:ℤ)=g*n := by exact_mod_cast hn
  have n0:0<n:=by
    by_contra! h₀
    have hn0:n=0:=by omega
    rw [hn0,mul_zero] at hn
    omega
  let u:=Nat.gcdA m h
  let t:=Nat.gcdB m h
  let v:=Int.gcdA A B*t
  let w:=Int.gcdB A B*t
  have hG:(g:ℤ)=m*u+h*t := Nat.gcd_eq_gcd_ab m h
  have hH:(h:ℤ)=A*Int.gcdA A B+B*Int.gcdB A B := Int.gcd_eq_gcd_ab A B
  refine ⟨g,n,hg,n0,by simpa only [Nat.mul_comm n g] using hn,a,b,u,v,w,ha,hb,?_⟩
  apply mul_left_cancel₀ g0
  dsimp only [v,w]
  linear_combination hG + u*hn' + t*hH + (Int.gcdA A B*t)*ha + (Int.gcdB A B*t)*hb

theorem normalized_global {m n g:ℕ} [NeZero m] [NeZero n] (hg:0<g) (hm:m=n*g)
    (hodd:¬2∣m) (a b u v w c d:ℤ) (hz:1=(n:ℤ)*u+a*v+b*w) (T:Finset (ZMod m))
    (hT:∀ x∈T, (g:ZMod m)*(normalized (a:ZMod m) b c d).eval x=0 ∧
        IsUnit ((G (c:ZMod m) d).eval x)) : T.card≤3^n.primeFactors.card*g := by
  let ρ:ZMod m→+*ZMod n:=ZMod.castHom (show n∣m from ⟨g,hm⟩) _
  let P:=normalized (a:ZMod n) b c d
  let G0:=G (c:ZMod n) d
  have hinput (y) (hy:y∈T.image ρ) : P.eval y=0 ∧ IsUnit (G0.eval y) := by
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    obtain ⟨hz',hu⟩:=hT x hx
    have h:=cancel_content hg hm ρ hz'
    have h':=hu.map ρ
    rw [←Polynomial.eval_map_apply,map_normalized,map_intCast,map_intCast,map_intCast,map_intCast] at h
    rw [←Polynomial.eval_map_apply,map_G,map_intCast,map_intCast] at h'
    exact ⟨h,h'⟩
  letI (p:n.primeFactors):Fact p.val.Prime:=⟨Nat.prime_of_mem_primeFactors p.prop⟩
  have hder (y) (hy:y∈T.image ρ) (p:n.primeFactors) : component p (P.derivative.eval y)≠0 := by
    have hP : P.map (component p)=normalized (a:ZMod p.val) b c d := by simp only [P,map_normalized,map_intCast]
    have hG : G0.map (component p)=G (c:ZMod p.val) d := by simp only [G0,map_G,map_intCast]
    have hpn:=Nat.dvd_of_mem_primeFactors p.prop
    have h2:(2:ZMod p.val)≠0 := by
      change ((2:ℕ):ZMod p.val)≠0
      rw [ne_eq,ZMod.natCast_eq_zero_iff];intro hp2
      have hp:=Nat.prime_of_mem_primeFactors p.prop
      have he:p.val=2 := by have := Nat.le_of_dvd (by decide:0<2) hp2;have := hp.two_le;omega
      exact hodd (he ▸ hpn.trans (show n∣m from ⟨g,hm⟩))
    have hw:(1:ZMod p.val)=(n:ZMod p.val)*u+(a:ZMod p.val)*v+(b:ZMod p.val)*w := by
      exact_mod_cast congrArg (fun t:ℤ=>(t:ZMod p.val)) hz
    have hN:(n:ZMod p.val)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hpn
    have hab:(a:ZMod p.val)≠0 ∨ (b:ZMod p.val)≠0 := by
      by_contra! h;simp [hN,h.1,h.2] at hw
    rw [←Polynomial.eval_map_apply,←Polynomial.derivative_map,hP]
    apply nonsingular h2 hab
    · rw [←hG,Polynomial.eval_map_apply];exact ((hinput y hy).2.map _).ne_zero
    · rw [←hP,Polynomial.eval_map_apply,(hinput y hy).1,map_zero]
  have hD (p:n.primeFactors): (P.map (component p)).natDegree≤3 := by
    simp only [P,map_normalized,map_intCast];apply PetrowYoungLocalContent.degree
  have hcard:=PetrowYoungRadical.count P (T.image ρ) 3 (fun y hy=>⟨(hinput y hy).1,hder y hy⟩) hD
  exact (image_cost hm ρ T).trans (Nat.mul_le_mul_right _ hcard)
end
end PetrowYoungGlobal
#print axioms PetrowYoungGlobal.normalized_global