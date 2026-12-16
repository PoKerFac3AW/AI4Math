import Mathlib
theorem assembly (blue188_five_pick : ∀ {F : Finset (Finset ℂ)}, F.card ≤ 5 → (∀ X∈F, X.card=5) →
  (∀ X∈F, ∃ z d : ℂ, ‖d‖=1 ∧ ∀ p∈X, ∃ i : ℕ, i<8 ∧ p=z+(i:ℂ)*d) →
    ∃ R : Finset ℂ, R ⊆ F.biUnion id ∧ (∀ x∈R, ∀ y∈R, dist x y ≠ 1) ∧ ∀ X∈F, ∃ r∈X, r∈R)
(blue188_overlap_eight : (∀ {F : Finset (Finset ℂ)}, F.card ≤ 5 → (∀ X∈F, X.card=5) →
  (∀ X∈F, ∃ z d : ℂ, ‖d‖=1 ∧ ∀ p∈X, ∃ i : ℕ, i<8 ∧ p=z+(i:ℂ)*d) →
    ∃ R : Finset ℂ, R ⊆ F.biUnion id ∧ (∀ x∈R, ∀ y∈R, dist x y ≠ 1) ∧ ∀ X∈F, ∃ r∈X, r∈R) → ∀ (Q : Finset ℂ) (F : Finset (Finset ℂ)),
    (∀ B ∈ F, B ⊆ Q ∧ ∃ z d : ℂ, ‖d‖ = 1 ∧ B = (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)) →
    F.card ≤ 8 → (∃ A∈F, ∃ B∈F, A≠B ∧ ∃ a∈A, a∈B) →
    ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧ ∀ B ∈ F, ∃ b ∈ B, b ∈ R)
(blue188_larger_or_disjoint : (
        let line (z d : ℂ) := (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)
        let aff (F : Finset (Finset ℂ)) (f : ℂ → ZMod 7) : Prop := ∀ z d : ℂ, line z d ∈ F → ‖d‖ = 1 → ∀ i : ℕ, i < 8 → f (z+(i:ℂ)*d) = f z + (i:ZMod 7)*(f (z+d)-f z)
        let monoEdge (f : ℂ → ZMod 7) (e : ℂ × ℂ) : Prop := f e.1 = f e.2
        let covers (F : Finset (Finset ℂ)) (E : Finset (ℂ × ℂ)) : Prop := ∀ f : ℂ → ZMod 7, aff F f → ∃ e ∈ E, monoEdge f e
        let physical (F : Finset (Finset ℂ)) (e : ℂ × ℂ) : Prop := e.1 ∈ F.biUnion id ∧ e.2 ∈ F.biUnion id ∧ dist e.1 e.2 = 1
        let conic (F : Finset (Finset ℂ)) : Prop := ∃ u v : ℂ → ZMod 7, aff F u ∧ aff F v ∧
            ∀ e : ℂ × ℂ, physical F e → (u e.1-u e.2)^2 + (v e.1-v e.2)^2 = 1
        let forced (F : Finset (Finset ℂ)) : Prop := ∃ e : ℂ × ℂ, physical F e ∧ ∀ f : ℂ → ZMod 7, aff F f → monoEdge f e
        let critical (F : Finset (Finset ℂ)) : Prop := ∃ E : Finset (ℂ × ℂ), (∀ e ∈ E, physical F e) ∧ covers F E ∧ 8 ≤ E.card ∧
            (∀ e ∈ E, ∃ f : ℂ → ZMod 7, aff F f ∧ monoEdge f e ∧ ∀ b ∈ E, b ≠ e → ¬ monoEdge f b) ∧
            (E.card = 8 → ∀ a ∈ E, ∀ b ∈ E, a ≠ b → ∀ f : ℂ → ZMod 7, aff F f →
              monoEdge f a → monoEdge f b → ∀ e ∈ E, monoEdge f e)
        let hit (R : Finset ℂ) (F : Finset (Finset ℂ)) := ∀ A ∈ F, ∃ a ∈ A, a ∈ R
        let trans (Q : Finset ℂ) (F : Finset (Finset ℂ)) (R : Finset ℂ) :=
          R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧ hit R F
        ∀ Q : Finset ℂ,
          ¬ (∃ u : ℂ, ‖u‖=1 ∧ ∀ x ∈ Q, ∀ y ∈ Q, dist x y=1 →
            ∃ k : ℕ, 0 < k ∧ ∃ a b c d : ℤ,
              (k:ℝ)*((y-x)*u).re = (a:ℝ)+(b:ℝ)*Real.sqrt 3 ∧
              (k:ℝ)*((y-x)*u).im = (c:ℝ)+(d:ℝ)*Real.sqrt 3) →
          (∀ x ∈ Q, ∃ z d : ℂ, ‖d‖ = 1 ∧ (∀ i : ℕ, i < 8 → z + (i : ℂ) * d ∈ Q) ∧ ∃ i : ℕ, i < 8 ∧ z + (i : ℂ) * d = x) →
          ¬ (∃ T U : Finset ℂ, Q = T ∪ U ∧ T.card < Q.card ∧ U.card < Q.card ∧ ∀ x ∈ T, ∀ y ∈ U, dist x y ≠ 1) →
          ¬ (∃ c : ℂ → Bool, ∀ p ∈ Q, ∀ q ∈ Q, dist p q = 1 → c p ≠ c q) →
          ∀ F : Finset (Finset ℂ), F.Nonempty →
          (∀ A ∈ F, A ⊆ Q ∧ ∃ z d : ℂ, ‖d‖=1 ∧ A=line z d) →
          6 ≤ F.card →
          (∀ A ∈ F, ∃ R : Finset ℂ, trans Q (F.erase A) R ∧ Disjoint R A ∧
            (∀ x ∈ R, ∃ B ∈ F.erase A, B ∩ R = {x}) ∧
            4 ≤ (R.filter (fun x => ∃ a ∈ A, dist x a = 1)).card ∧
            (∀ a ∈ A, ∃ B ∈ F.erase A, a ∉ B ∧ (B ∩ R).Nonempty ∧ ∀ x ∈ B ∩ R, dist x a = 1)) →
          ¬ conic F → (¬ forced F ∧ critical F) → 8 ≤ F.card → (F.card = 8 → ¬ (∃ A∈F, ∃ B∈F, A≠B ∧ ∃ a∈A, a∈B)) → ∃ R : Finset ℂ, trans Q F R
      ))
(p188_seven_unconditional : ∀ (Q : Finset ℂ) (F : Finset (Finset ℂ)),
    (∀ B ∈ F, B ⊆ Q ∧ ∃ z d : ℂ, ‖d‖ = 1 ∧
      B = (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)) →
    F.card ≤ 7 → ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧
      ∀ B ∈ F, ∃ b ∈ B, b ∈ R) : (
        let line (z d : ℂ) := (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)
        let aff (F : Finset (Finset ℂ)) (f : ℂ → ZMod 7) : Prop := ∀ z d : ℂ, line z d ∈ F → ‖d‖ = 1 → ∀ i : ℕ, i < 8 → f (z+(i:ℂ)*d) = f z + (i:ZMod 7)*(f (z+d)-f z)
        let monoEdge (f : ℂ → ZMod 7) (e : ℂ × ℂ) : Prop := f e.1 = f e.2
        let covers (F : Finset (Finset ℂ)) (E : Finset (ℂ × ℂ)) : Prop := ∀ f : ℂ → ZMod 7, aff F f → ∃ e ∈ E, monoEdge f e
        let physical (F : Finset (Finset ℂ)) (e : ℂ × ℂ) : Prop := e.1 ∈ F.biUnion id ∧ e.2 ∈ F.biUnion id ∧ dist e.1 e.2 = 1
        let conic (F : Finset (Finset ℂ)) : Prop := ∃ u v : ℂ → ZMod 7, aff F u ∧ aff F v ∧
            ∀ e : ℂ × ℂ, physical F e → (u e.1-u e.2)^2 + (v e.1-v e.2)^2 = 1
        let forced (F : Finset (Finset ℂ)) : Prop := ∃ e : ℂ × ℂ, physical F e ∧ ∀ f : ℂ → ZMod 7, aff F f → monoEdge f e
        let critical (F : Finset (Finset ℂ)) : Prop := ∃ E : Finset (ℂ × ℂ), (∀ e ∈ E, physical F e) ∧ covers F E ∧ 8 ≤ E.card ∧
            (∀ e ∈ E, ∃ f : ℂ → ZMod 7, aff F f ∧ monoEdge f e ∧ ∀ b ∈ E, b ≠ e → ¬ monoEdge f b) ∧
            (E.card = 8 → ∀ a ∈ E, ∀ b ∈ E, a ≠ b → ∀ f : ℂ → ZMod 7, aff F f →
              monoEdge f a → monoEdge f b → ∀ e ∈ E, monoEdge f e)
        let hit (R : Finset ℂ) (F : Finset (Finset ℂ)) := ∀ A ∈ F, ∃ a ∈ A, a ∈ R
        let trans (Q : Finset ℂ) (F : Finset (Finset ℂ)) (R : Finset ℂ) :=
          R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧ hit R F
        ∀ Q : Finset ℂ,
          ¬ (∃ u : ℂ, ‖u‖=1 ∧ ∀ x ∈ Q, ∀ y ∈ Q, dist x y=1 →
            ∃ k : ℕ, 0 < k ∧ ∃ a b c d : ℤ,
              (k:ℝ)*((y-x)*u).re = (a:ℝ)+(b:ℝ)*Real.sqrt 3 ∧
              (k:ℝ)*((y-x)*u).im = (c:ℝ)+(d:ℝ)*Real.sqrt 3) →
          (∀ x ∈ Q, ∃ z d : ℂ, ‖d‖ = 1 ∧ (∀ i : ℕ, i < 8 → z + (i : ℂ) * d ∈ Q) ∧ ∃ i : ℕ, i < 8 ∧ z + (i : ℂ) * d = x) →
          ¬ (∃ T U : Finset ℂ, Q = T ∪ U ∧ T.card < Q.card ∧ U.card < Q.card ∧ ∀ x ∈ T, ∀ y ∈ U, dist x y ≠ 1) →
          ¬ (∃ c : ℂ → Bool, ∀ p ∈ Q, ∀ q ∈ Q, dist p q = 1 → c p ≠ c q) →
          ∀ F : Finset (Finset ℂ), F.Nonempty →
          (∀ A ∈ F, A ⊆ Q ∧ ∃ z d : ℂ, ‖d‖=1 ∧ A=line z d) →
          6 ≤ F.card →
          (∀ A ∈ F, ∃ R : Finset ℂ, trans Q (F.erase A) R ∧ Disjoint R A ∧
            (∀ x ∈ R, ∃ B ∈ F.erase A, B ∩ R = {x}) ∧
            4 ≤ (R.filter (fun x => ∃ a ∈ A, dist x a = 1)).card ∧
            (∀ a ∈ A, ∃ B ∈ F.erase A, a ∉ B ∧ (B ∩ R).Nonempty ∧ ∀ x ∈ B ∩ R, dist x a = 1)) →
          ¬ conic F → (¬ forced F ∧ critical F) → ∃ R : Finset ℂ, trans Q F R
      ) := by
  intro line aff monoEdge covers physical conic forced critical hit trans Q h1 h2 h3 h4 F hn hf hc hr hnc hcrit
  by_cases h7 : F.card ≤ 7
  · exact p188_seven_unconditional Q F hf h7
  by_cases hh : F.card = 8 → ¬ (∃ A∈F, ∃ B∈F, A≠B ∧ ∃ a∈A, a∈B)
  · exact blue188_larger_or_disjoint Q h1 h2 h3 h4 F hn hf hc hr hnc hcrit (by omega) hh
  push Not at hh
  exact blue188_overlap_eight (@blue188_five_pick) Q F hf hh.1.le hh.2
#print axioms assembly
