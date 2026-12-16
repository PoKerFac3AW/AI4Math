import Mathlib
theorem parent (blue856_multiaffine : ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)) (a C : ℝ),
  (∀ S ∈ F, S ⊆ X) →
  (∀ U : Finset ℕ, U ⊆ X →
    ((F.filter (fun S => S ⊆ U)).card : ℝ) ≤ C*(1+a)^U.card) →
  ∀ w : ℕ → ℝ, (∀ i ∈ X, 0 ≤ w i ∧ w i ≤ 1) →
    (∑ S ∈ F, ∏ i ∈ S, w i) ≤ C * ∏ i ∈ X, (1+a*w i))
(blue856_euler : ∀ a : ℝ, 0 ≤ a → ∃ B : ℝ, ∀ᶠ N : ℕ in Filter.atTop, ∀ X : Finset ℕ,
  (∀ p ∈ X, Nat.Prime p ∧ p ≤ N) →
  (∏ p ∈ X, (1+a*(p:ℝ)⁻¹)) ≤ B*(Real.log (N:ℝ))^a)
(blue856_unweighted : (
 let HasEqualUnion (F : Finset (Finset ℕ)) : Prop :=
   ∃ T : Finset (Finset ℕ), T ⊆ F ∧ T.card = 3 ∧
     ∃ U : Finset ℕ, ∀ S ∈ T, ∀ R ∈ T, S ≠ R → S ∪ R = U;
 ∃ a C : ℝ, 0 ≤ a ∧ (a+1)^3 < (27/4 : ℝ) ∧ 0 ≤ C ∧
  ∀ (U : Finset ℕ) (G : Finset (Finset ℕ)), (∀ S ∈ G, S ⊆ U) → ¬ HasEqualUnion G →
   (G.card : ℝ) ≤ C*(1+a)^U.card)) : (
 let HasEqualUnion (F : Finset (Finset ℕ)) : Prop :=
   ∃ T : Finset (Finset ℕ), T ⊆ F ∧ T.card = 3 ∧
     ∃ U : Finset ℕ, ∀ S ∈ T, ∀ R ∈ T, S ≠ R → S ∪ R = U;
 ∃ a M : ℝ, 0 ≤ a ∧ (a+1)^3 < (27/4 : ℝ) ∧
   ∀ᶠ N : ℕ in Filter.atTop, ∀ F : Finset (Finset ℕ),
     (∀ S ∈ F, (∀ p ∈ S, Nat.Prime p) ∧ (∏ p ∈ S, p) ≤ N) → ¬ HasEqualUnion F →
     (∀ S ∈ F, 0.54 * Real.log (Real.log (N:ℝ)) ≤ (S.card:ℝ) ∧
       (S.card:ℝ) ≤ 1.54 * Real.log (Real.log (N:ℝ))) →
     (∑ S ∈ F, ∏ p ∈ S, (p:ℝ)⁻¹) ≤ M*(Real.log (N:ℝ))^a) := by
  classical
  intro HasEqualUnion
  obtain ⟨a,C,ha,hstrict,hC,hcap⟩ := blue856_unweighted
  obtain ⟨B,hB⟩ := blue856_euler a ha
  refine ⟨a,C*B,ha,hstrict,?_⟩
  filter_upwards [hB] with N hN
  intro F hF hfree _
  let X := F.biUnion id
  have hx : ∀ S ∈ F, S ⊆ X := by
    intro S hS p hp
    exact Finset.mem_biUnion.mpr ⟨S,hS,hp⟩
  have hp : ∀ p ∈ X, Nat.Prime p ∧ p ≤ N := by
    intro p h
    obtain ⟨S,hS,hp⟩ := Finset.mem_biUnion.mp h
    have hpos : 0 < ∏ q ∈ S, q := Finset.prod_pos (fun q hq => ((hF S hS).1 q hq).pos)
    exact ⟨(hF S hS).1 p hp, (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hp)).trans (hF S hS).2⟩
  have lift := blue856_multiaffine X F a C hx
  have hh : ∀ U : Finset ℕ, U ⊆ X →
      ((F.filter (fun S => S ⊆ U)).card : ℝ) ≤ C*(1+a)^U.card := by
    intro U _
    refine hcap U _ (fun S hS => (Finset.mem_filter.mp hS).2) ?_
    rintro ⟨T,hT,hcard,hpair⟩
    exact hfree ⟨T,hT.trans (Finset.filter_subset _ _),hcard,hpair⟩
  have hw : ∀ p ∈ X, 0 ≤ (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ ≤ 1 := by
    intro p h
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast (hp p h).1.one_le)⟩
  rw [mul_assoc]
  exact (lift hh (fun p => (p:ℝ)⁻¹) hw).trans (mul_le_mul_of_nonneg_left (hN X hp) hC)
#print axioms parent
