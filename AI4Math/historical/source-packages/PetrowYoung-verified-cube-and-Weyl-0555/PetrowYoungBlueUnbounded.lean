import PetrowYoungBlueLocalContent
open Polynomial Finset PetrowYoungContent PetrowYoungDepth PetrowYoungLocalContent PetrowYoungFourth PetrowYoungLocal
open scoped Classical
namespace PetrowYoungUnbounded
noncomputable section
set_option maxHeartbeats 800000
lemma diff {R:Type*} [CommRing R] (a b c d:R) : G a b-G c d=lin (c+d-a-b) (a*b-c*d) := by
  simp [G,lin];ring

/-- Complete quartic sum modulo every odd p^(2k), with an *explicit shared*
p-power dividing both the linear and constant coefficient differences of the
two quadratics. There is no shift-range restriction. -/
theorem odd_quartic_content {p k:ℕ} [Fact p.Prime] [NeZero (p^k)] [NeZero ((p^k)^2)]
    (hk:0<k) (hm:1<p^k) (h2:(2:ZMod p)≠0)
    (χ:DirichletCharacter ℂ ((p^k)^2)) (hc:χ.IsPrimitive) (a b c d:ℤ) :
    ∃ g:ℕ,g∣p^k ∧ (g:ℤ)∣c+d-a-b ∧ (g:ℤ)∣a*b-c*d ∧
    ‖∑ x:ZMod ((p^k)^2),χ ((G (a:ZMod ((p^k)^2)) b).eval x)/χ ((G (c:ZMod ((p^k)^2)) d).eval x)‖ ≤
      (3:ℝ)*g*(p^k:ℕ) := by
  let m:=p^k
  let F:=G (a:ZMod (m^2)) b
  let V:=G (c:ZMod (m^2)) d
  let W:=(F.derivative*V-F*V.derivative).map (red m)
  let T:=univ.filter (fun x:ZMod m=>W.eval x=0 ∧ IsUnit ((F.map (red m)).eval x) ∧ IsUnit ((V.map (red m)).eval x))
  obtain ⟨e,he,A,B,hA,hB,hsmall⟩:=PetrowYoungDepth.extract p k (c+d-a-b) (a*b-c*d)
  refine ⟨p^e,pow_dvd_pow _ he,⟨A,by simpa only [Nat.cast_pow] using hA⟩,⟨B,by simpa only [Nat.cast_pow] using hB⟩,?_⟩
  have hBnd:=active_budget hm χ hc F V
  change ‖_‖ ≤ (T.card:ℝ)*m at hBnd
  suffices hcount:T.card≤3*p^e by
    exact hBnd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg m))
  rcases hsmall with heq|hsmall
  · have hcard : T.card ≤ m := by
      have h:=card_le_card (subset_univ T);simpa [ZMod.card] using h
    rw [heq];exact hcard.trans (by dsimp [m];omega)
  · by_cases hh:e=k
    · have hcard : T.card ≤ m := by simpa [ZMod.card] using card_le_card (subset_univ T)
      rw [hh];exact hcard.trans (by dsimp [m];omega)
    let l:=k-e
    have hl:0<l := by dsimp [l];omega
    letI : NeZero (p^l) := ⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
    have hfac:F.map (red m) - V.map (red m) = C ((p^e:ℕ):ZMod m) * lin (A:ZMod m) B := by
      have hA': (c:ZMod m)+d-a-b = ((p^e:ℕ):ZMod m)*A := by exact_mod_cast congrArg (fun z:ℤ=>(z:ZMod m)) hA
      have hB': (a:ZMod m)*b-c*d = ((p^e:ℕ):ZMod m)*B := by exact_mod_cast congrArg (fun z:ℤ=>(z:ZMod m)) hB
      simp only [F,V,map_G,map_intCast,diff,hA',hB',lin,map_mul];ring
    have hW: W = C ((p^e:ℕ):ZMod m)*normalized (A:ZMod m) B c d := by
      change ((F.derivative*V-F*V.derivative).map (red m))=_
      simp only [Polynomial.map_sub,Polynomial.map_mul,←Polynomial.derivative_map]
      have hv : V.map (red m)=G (c:ZMod m) d := by simp only [V,map_G,map_intCast]
      rw [hv] at hfac ⊢
      exact PetrowYoungContent.split hfac
    apply normalized_cost (l:=l) h2 hl (by dsimp [l];omega) A B c d hsmall T
    intro x hx
    obtain ⟨hx0,_,hxG⟩:=(mem_filter.mp hx).2
    refine ⟨?_,?_⟩
    · simpa only [hW,Polynomial.eval_mul,Polynomial.eval_C] using hx0
    · simpa only [V,map_G,map_intCast] using hxG
end
end PetrowYoungUnbounded
#print axioms PetrowYoungUnbounded.odd_quartic_content