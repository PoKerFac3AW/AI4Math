import PetrowYoungBlueOddCut
open PetrowYoungBalancedDigit PetrowYoungOddComplete PetrowYoungContent PetrowYoungDepth PetrowYoungLocal
open Finset Polynomial
open scoped Classical
namespace PetrowYoungCoalesced
noncomputable section
set_option maxHeartbeats 850000
/-- The fiber budget for a balanced complete correlation, with gcd content
measured only at the modulus m at which stationarity is known. -/
theorem correlation_cut {Q m n M:ℕ} [NeZero Q] [NeZero m] [NeZero M]
    (hq:Q=m*n) (ρ:ZMod Q→+*ZMod m) (χ:DirichletCharacter ℂ Q)
    (a b c d:ℤ) (shift:ZMod M→ZMod Q)
    (hz:∀ x:ZMod Q, (W (a:ZMod m) b c d).eval (ρ x)≠0 ∨ ¬IsUnit (quad (c:ZMod m) d (ρ x)) →
      (∑ j:ZMod M,χ (quad (a:ZMod Q) b (x+shift j))/χ (quad (c:ZMod Q) d (x+shift j)))=0) :
    ∃ g:ℕ,g∣m ∧ (g:ℤ)∣c+d-a-b ∧ (g:ℤ)∣a*b-c*d ∧
      ‖∑ x:ZMod Q,χ (quad (a:ZMod Q) b x)/χ (quad (c:ZMod Q) d x)‖≤
        ((8*3^m.primeFactors.card)*g*n:ℕ):=by
  classical
  let T:=univ.filter (fun x:ZMod Q=>(W (a:ZMod m) b c d).eval (ρ x)=0 ∧ IsUnit (quad (c:ZMod m) d (ρ x)))
  have hs x (hx:x∉T):(W (a:ZMod m) b c d).eval (ρ x)≠0 ∨ ¬IsUnit (quad (c:ZMod m) d (ρ x)):=by
    by_contra! h; exact hx (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hb:=averaged_cut (fun x:ZMod Q=>χ (quad (a:ZMod Q) b x)/χ (quad (c:ZMod Q) d x))
    (fun _=>balanced_norm_le_one χ _ _) shift T (fun x hx=>hz x (hs x hx))
  obtain ⟨g,hg,hA,hB,he⟩:=active_count a b c d (T.image ρ) (fun y hy=>by
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy; exact (mem_filter.mp hx).2)
  exact ⟨g,hg,hA,hB,hb.trans (by exact_mod_cast (image_cost hq ρ T).trans (Nat.mul_le_mul_right n he))⟩

theorem coalesced {p s t:ℕ} (hp:p.Prime) (Hs:0<s) (hps:p∣s)
    (ht:0<t) (hq:s^2*p=p^t) [NeZero (s*p)] [NeZero (s^2*p)]
    (χ:DirichletCharacter ℂ (s^2*p)) (hc:χ.IsPrimitive) (a b c d:ℤ)
    (hsum:(a:ZMod p)+b=c+d) (hprod:(a:ZMod p)*b=c*d) :
    ∃ g:ℕ,g∣s*p ∧ (g:ℤ)∣c+d-a-b ∧ (g:ℤ)∣a*b-c*d ∧
      ‖∑ x:ZMod (s^2*p),χ (quad (a:ZMod (s^2*p)) b x)/χ (quad (c:ZMod (s^2*p)) d x)‖≤
        ((8*3^(s*p).primeFactors.card)*g*s:ℕ):=by
  let Q:=s^2*p
  let R:=ZMod Q
  let M:=s*p
  let ρ:R→+*ZMod M:=ZMod.castHom (show M∣Q from ⟨s,by dsimp [M,Q];ring⟩) _
  apply correlation_cut (n:=s) (m:=M) (M:=M) (by dsimp [Q,M];ring) ρ χ a b c d (fun j=>(s:R)*(j.val:R))
  intro x hx
  by_cases hf:IsUnit (quad (a:R) b x)
  · by_cases hg:IsUnit (quad (c:R) d x)
    · have hu':IsUnit (quad (c:ZMod M) d (ρ x)):=by simpa only [quad,map_mul,map_sub,map_intCast] using hg.map ρ
      have hne:=hx.resolve_right (not_not.mpr hu')
      apply coalesced_zero_fiber hp Hs hps χ hc (a:R) b c d x hf hg
      · simpa only [map_add,map_mul,map_intCast] using And.intro hsum hprod
      · change ρ _≠ρ _
        intro he;apply hne
        rw [eval_W]
        simp only [PetrowYoungBalancedDigit.slope,quad,map_mul,map_sub,map_ofNat,map_intCast] at he ⊢
        exact sub_eq_zero.mpr he
    · exact nonunit_fiber hp ht hq hps χ (a:R) b c d x (Or.inr hg)
  · exact nonunit_fiber hp ht hq hps χ (a:R) b c d x (Or.inl hf)

theorem crude {p s t:ℕ} (hp:p.Prime) (Hs:0<s) (hps:p∣s)
    (ht:0<t) (hq:s^2*p=p^t) [NeZero s] [NeZero (s*p)] [NeZero (s^2*p)]
    (χ:DirichletCharacter ℂ (s^2*p)) (hc:χ.IsPrimitive) (a b c d:ℤ) :
    ∃ g:ℕ,g∣s ∧ (g:ℤ)∣c+d-a-b ∧ (g:ℤ)∣a*b-c*d ∧
      ‖∑ x:ZMod (s^2*p),χ (quad (a:ZMod (s^2*p)) b x)/χ (quad (c:ZMod (s^2*p)) d x)‖≤
        ((8*3^s.primeFactors.card)*g*(s*p):ℕ):=by
  let Q:=s^2*p
  let R:=ZMod Q
  let M:=s*p
  let ρ:R→+*ZMod s:=ZMod.castHom (show s∣Q from ⟨M,by dsimp [M,Q];ring⟩) _
  apply correlation_cut (n:=M) (m:=s) (M:=M) (by dsimp [Q,M];ring) ρ χ a b c d (fun j=>(s:R)*(j.val:R))
  intro x hx
  by_cases hf:IsUnit (quad (a:R) b x)
  · by_cases hg:IsUnit (quad (c:R) d x)
    · have hu':IsUnit (quad (c:ZMod s) d (ρ x)):=by simpa only [quad,map_mul,map_sub,map_intCast] using hg.map ρ
      have hne:=hx.resolve_right (not_not.mpr hu')
      apply zero_fiber hp Hs hps χ hc (a:R) b c d x hf hg
      change ρ _≠ρ _
      intro he;apply hne
      rw [eval_W];simp only [PetrowYoungBalancedDigit.slope,quad,map_mul,map_sub,map_ofNat,map_intCast] at he ⊢
      exact sub_eq_zero.mpr he
    · exact nonunit_fiber hp ht hq hps χ (a:R) b c d x (Or.inr hg)
  · exact nonunit_fiber hp ht hq hps χ (a:R) b c d x (Or.inl hf)
end
end PetrowYoungCoalesced
#print axioms PetrowYoungCoalesced.coalesced
#print axioms PetrowYoungCoalesced.crude