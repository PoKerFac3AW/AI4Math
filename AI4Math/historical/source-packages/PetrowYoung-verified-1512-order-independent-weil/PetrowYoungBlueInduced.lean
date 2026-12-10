import PetrowYoungBluePowerful
open Finset PetrowYoungComposite PetrowYoungOptimize PetrowYoungBlueConductor PetrowYoungInterval
open scoped Classical
namespace PetrowYoungConductorFamily
noncomputable section
/-- Select the family at the conductor itself: no downward-closed condition on
the levels is needed if the character is known to be induced from this family. -/
theorem transfer_family {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (P : ℕ → Prop)
    (hprim : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
      ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), 2 ≤ q →
        ψ.IsPrimitive → ψ ≠ 1 → P q → ∀ n h : ℕ, 1 ≤ h →
        ‖∑ k ∈ Ioc n (n+h), ψ k‖ ≤ A*(h:ℝ)^a*(q:ℝ)^(b+η))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → P χ.conductor →
      ∀ N H : ℕ, ‖∑ k ∈ Ioc N (N+H), χ k‖ ≤ C*(H:ℝ)^a*(q:ℝ)^(b+ε) := by
  have he : 0 < ε/2 := by linarith
  obtain ⟨A,hA,hprim⟩ := hprim (ε/2) he
  obtain ⟨D,hD,hτ⟩ := card_divisors_le_rpow he
  refine ⟨D*A, mul_pos hD hA, ?_⟩
  intro q _ χ hχ hP N H
  let ψ := χ.primitiveCharacter
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h₁ : χ.conductor ≠ 1 := fun h => hχ (χ.eq_one_iff_conductor_eq_one.mpr h)
  have h₂ : 2 ≤ χ.conductor := by have h₀ := χ.conductor_ne_zero; omega
  have hp : ψ ≠ 1 := by
    intro h
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter]
    change DirichletCharacter.changeLevel χ.conductor_dvd_level ψ = 1
    rw [h, map_one]
  have hcond : (χ.conductor : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  let B := A*(H:ℝ)^a*(q:ℝ)^(b+ε/2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsub (n h : ℕ) (hh : h ≤ H) : ‖∑ k ∈ Ioc n (n+h), χ.primitiveCharacter k‖ ≤ B := by
    by_cases hz : h = 0
    · subst h
      simpa using hB
    · have ht := hprim χ.conductor ψ h₂ χ.primitiveCharacter_isPrimitive hp
          hP n h (Nat.one_le_iff_ne_zero.mpr hz)
      apply ht.trans
      dsimp [B]
      gcongr <;> first | exact_mod_cast hh | exact hcond | positivity
  calc
    _ ≤ (q.divisors.card : ℝ)*B := transfer_short_interval χ N H hsub
    _ ≤ (D*(q:ℝ)^(ε/2))*B := mul_le_mul_of_nonneg_right (hτ q (NeZero.ne q)) hB
    _ = _ := by
      dsimp [B]
      have heq : b+ε = ε/2+(b+ε/2) := by ring
      rw [heq, Real.rpow_add (by exact_mod_cast NeZero.pos q : 0 < (q:ℝ)) (ε/2) (b+ε/2)]
      ring


/-- Original Burgess exponents at *any level*, with an imprimitive character allowed,
whenever its primitive conductor is a squarefree integer squared. -/
theorem induced_burgess {r:ℕ} (hr:2≤r) {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q), χ≠1 →
    (∃ m:ℕ, 1<m ∧ Squarefree m ∧ χ.conductor=m^2) → ∀ N H:ℕ,
      ‖∑ k∈Ioc N (N+H),χ k‖ ≤ C*(H:ℝ)^(1-1/(r:ℝ))*(q:ℝ)^(((r:ℝ)+1)/(4*(r:ℝ)^2)+ε) := by
  let b:=((r:ℝ)+1)/(4*(r:ℝ)^2)
  have r1 : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by omega)
  have r0 : (0:ℝ)<r := zero_lt_one.trans_le r1
  apply transfer_family (a:=1-1/(r:ℝ)) (b:=b) (by rw [sub_nonneg,div_le_iff₀ r0];linarith)
    (by dsimp [b];positivity) (fun q=>∃ m:ℕ, 1<m ∧ Squarefree m ∧ q=m^2) _ hε
  intro η hη
  obtain ⟨K,hK,h⟩:=burgess_powerful_cubefree hr hη
  refine ⟨K,hK,?_⟩
  intro q _ χ hq hc hn hw N H _
  rcases hw with ⟨m,hm,hs,rfl⟩
  letI : NeZero m := ⟨by omega⟩
  have ht:=h m hm hs χ hc H ((N+1:ℕ):ZMod (m^2))
  have eh : Ioc N (N+H)=Ico (N+1) (N+H+1) := by ext n;simp only [mem_Ioc,mem_Ico];omega
  rw [eh,sum_Ico_eq_sum_range,show N+H+1-(N+1)=H by omega]
  unfold win at ht
  have eg : ((m^2:ℕ):ℝ)^(b+η)=(m:ℝ)^(gamma r η) := by
    rw [Nat.cast_pow,←Real.rpow_two (m:ℝ),←Real.rpow_mul (Nat.cast_nonneg m)];congr 1;dsimp [gamma,b];ring
  rw [eg]
  simpa only [alpha,Nat.cast_add,Nat.cast_one] using ht
end
end PetrowYoungConductorFamily
#print axioms PetrowYoungConductorFamily.induced_burgess
