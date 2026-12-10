import PetrowYoungBlueAllNorm
open PetrowYoungGlobal PetrowYoungContent PetrowYoungUnbounded PetrowYoungLocalContent
open Finset Polynomial PetrowYoungLocal PetrowYoungFourth
open scoped Classical
namespace PetrowYoungAllSquare
noncomputable section
set_option maxHeartbeats 800000
/-- For arbitrary odd square modulus m², the real shared divisor g absorbs
all local stationary degeneracies. No squarefreeness or length restriction. -/
theorem content_correlation {m:ℕ} [NeZero m] [NeZero (m^2)] (hm:1<m)
    (χ:DirichletCharacter ℂ (m^2)) (hc:χ.IsPrimitive) (a b c d:ℤ) :
    ∃ g:ℕ,g∣m ∧ (g:ℤ)∣c+d-a-b ∧ (g:ℤ)∣a*b-c*d ∧
    ‖∑ x:ZMod (m^2),χ ((G (a:ZMod (m^2)) b).eval x)/χ ((G (c:ZMod (m^2)) d).eval x)‖ ≤
      (8*(3:ℝ)^m.primeFactors.card)*g*m := by
  let F:=G (a:ZMod (m^2)) b
  let V:=G (c:ZMod (m^2)) d
  let W:=(F.derivative*V-F*V.derivative).map (red m)
  let T:=univ.filter (fun x:ZMod m=>W.eval x=0 ∧ IsUnit ((F.map (red m)).eval x) ∧ IsUnit ((V.map (red m)).eval x))
  obtain ⟨g,n,hg,hn,he,A,B,u,v,w,hA,hB,hbez⟩:=reduce m (by omega) (c+d-a-b) (a*b-c*d)
  have hgm:g∣m:=⟨n,he.trans (Nat.mul_comm ..)⟩
  refine ⟨g,hgm,⟨A,hA⟩,⟨B,hB⟩,?_⟩
  letI : NeZero n := ⟨hn.ne'⟩
  have hfac:F.map (red m) - V.map (red m)=C (g:ZMod m)*lin (A:ZMod m) B := by
    have hA':(c:ZMod m)+d-a-b=(g:ZMod m)*A := by exact_mod_cast congrArg (fun z:ℤ=>(z:ZMod m)) hA
    have hB':(a:ZMod m)*b-c*d=(g:ZMod m)*B := by exact_mod_cast congrArg (fun z:ℤ=>(z:ZMod m)) hB
    simp only [F,V,map_G,map_intCast,diff,hA',hB',lin,map_mul];ring
  have hW: W=C (g:ZMod m)*normalized (A:ZMod m) B c d := by
    change ((F.derivative*V-F*V.derivative).map (red m))=_
    simp only [Polynomial.map_sub,Polynomial.map_mul,←Polynomial.derivative_map]
    have hv:V.map (red m)=G (c:ZMod m) d := by simp only [V,map_G,map_intCast]
    rw [hv] at hfac ⊢;exact PetrowYoungContent.split hfac
  have hT (x) (hx:x∈T) : (g:ZMod m)*(normalized (A:ZMod m) B c d).eval x=0 ∧ IsUnit ((G (c:ZMod m) d).eval x) := by
    obtain ⟨h0,_,hG⟩:=(mem_filter.mp hx).2
    exact ⟨by simpa only [hW,Polynomial.eval_mul,Polynomial.eval_C] using h0,by simpa only [V,map_G,map_intCast] using hG⟩
  have hcount:=normalized_all hg he A B u v w c d hbez T hT
  have hsub:n.primeFactors⊆m.primeFactors:=by
    intro p hp;exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans ⟨g,he⟩,(by omega)⟩
  have hnat:=hcount.trans (Nat.mul_le_mul_right g (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide:0<3) (card_le_card hsub))))
  have hBnd:=active_budget hm χ hc F V
  change ‖_‖≤(T.card:ℝ)*m at hBnd
  exact hBnd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (Nat.cast_nonneg m))
end
end PetrowYoungAllSquare
#print axioms PetrowYoungAllSquare.content_correlation