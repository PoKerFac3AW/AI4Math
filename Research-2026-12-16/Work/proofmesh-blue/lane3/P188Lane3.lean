import Mathlib
set_option autoImplicit false

theorem p188_ranked_blocker_tree : ∀ (Q : Finset ℂ) (F : Finset (Finset ℂ)), (∀ B ∈ F, B ⊆ Q) →
  (¬ ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧
    ∀ A ∈ F, ∃ a ∈ A, a ∈ R) →
  ∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
    ∃ T : Finset (Finset ℂ), ∅ ∈ T ∧ ∀ S ∈ T,
      S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      S.card + (F.filter (fun B => Disjoint B S)).card ≤ F.card ∧
      ∃ B ∈ F, Disjoint B S ∧ (∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1) ∧
        ∀ b ∈ B, (∀ s ∈ S, dist b s ≠ 1) → b ∉ R ∧ insert b S ∈ T :=
by
  classical
  intro Q F hQ hn R hr hir
  let miss := fun S : Finset ℂ => F.filter (fun B => Disjoint B S)
  let T := Q.powerset.filter fun S => Disjoint S R ∧
    (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧ S.card + (miss S).card ≤ F.card
  refine ⟨T, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp, by simp, ?_⟩
    simpa only [Finset.card_empty, zero_add] using
      (Finset.card_le_card (show miss ∅ ⊆ F from Finset.filter_subset _ _))
  intro S hS
  obtain ⟨hsq, hsr, hi, hk⟩ := Finset.mem_filter.mp hS
  have hs := Finset.mem_powerset.mp hsq
  refine ⟨hs, hsr, hi, hk, ?_⟩
  let U := R.filter fun r => ∀ s ∈ S, dist r s ≠ 1
  have hu : ∀ r ∈ U, r ∈ R ∧ ∀ s ∈ S, dist r s ≠ 1 := fun _ h => Finset.mem_filter.mp h
  have hex : ∃ B ∈ F, Disjoint B (S ∪ U) := by
    by_contra! h
    apply hn
    refine ⟨S ∪ U, Finset.union_subset hs (fun _ hx => hr (hu _ hx).1), ?_, ?_⟩
    · intro x hx y hy _
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact hi x hx y hy
      · rw [dist_comm]; exact (hu y hy).2 x hx
      · exact (hu x hx).2 y hy
      · exact hir x (hu x hx).1 y (hu y hy).1
    · intro B hB
      exact Finset.not_disjoint_iff.mp (h B hB)
  obtain ⟨B, hB, hd⟩ := hex
  have hdS : Disjoint B S := Finset.disjoint_left.mpr fun _ hx hs' =>
    Finset.disjoint_left.mp hd hx (Finset.mem_union_left _ hs')
  have hblock : ∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1 := by
    intro r hrB hrR
    by_contra! hh
    exact Finset.disjoint_left.mp hd hrB (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrR, hh⟩))
  refine ⟨B, hB, hdS, hblock, ?_⟩
  intro b hb hbS
  have hbr : b ∉ R := by
    intro h
    obtain ⟨s, hs', hbs⟩ := hblock b hb h
    exact hbS s hs' hbs
  have hbs := Finset.disjoint_left.mp hdS hb
  refine ⟨hbr, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset (hQ B hB hb) hs), ?_, ?_, ?_⟩⟩
  · exact Finset.disjoint_left.mpr fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact hbr
      · exact Finset.disjoint_left.mp hsr h
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with hx0 | hxS
    · subst x
      rcases Finset.mem_insert.mp hy with hy0 | hyS
      · simp [hy0]
      · exact hbS y hyS
    · rcases Finset.mem_insert.mp hy with hy0 | hyS
      · rw [hy0, dist_comm]; exact hbS _ hxS
      · exact hi _ hxS _ hyS
  · have hlt : (miss (insert b S)).card < (miss S).card := by
      apply Finset.card_lt_card
      constructor
      · intro A ha
        obtain ⟨haf, had⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨haf, Finset.disjoint_left.mpr fun x hxa hxs =>
          Finset.disjoint_left.mp had hxa (Finset.mem_insert_of_mem hxs)⟩
      · intro h
        have hbad := (Finset.mem_filter.mp (h (show B ∈ miss S from Finset.mem_filter.mpr ⟨hB, hdS⟩))).2
        exact Finset.disjoint_left.mp hbad hb (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hbs]
    omega

theorem p188_glue (p188_geometric_trap_exclusion : (
  let line (z d : ℂ) := (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)
  let aff (F : Finset (Finset ℂ)) (f : ℂ → ZMod 7) : Prop := ∀ z d : ℂ, line z d ∈ F → ‖d‖ = 1 → ∀ i : ℕ, i < 8 → f (z+(i:ℂ)*d) = f z + (i:ZMod 7)*(f (z+d)-f z)
  let monoEdge (f : ℂ → ZMod 7) (e : ℂ × ℂ) : Prop := f e.1 = f e.2
  let physical (F : Finset (Finset ℂ)) (e : ℂ × ℂ) : Prop := e.1 ∈ F.biUnion id ∧ e.2 ∈ F.biUnion id ∧ dist e.1 e.2 = 1
  let conic (F : Finset (Finset ℂ)) : Prop := ∃ u v : ℂ → ZMod 7, aff F u ∧ aff F v ∧
  ∀ e : ℂ × ℂ, physical F e → (u e.1-u e.2)^2 + (v e.1-v e.2)^2 = 1
  let forced (F : Finset (Finset ℂ)) : Prop := ∃ e : ℂ × ℂ, physical F e ∧ ∀ f : ℂ → ZMod 7, aff F f → monoEdge f e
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
  ¬ conic F → forced F → ¬ (∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
    ∃ T : Finset (Finset ℂ), ∅ ∈ T ∧ ∀ S ∈ T,
      S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      S.card + (F.filter (fun B => Disjoint B S)).card ≤ F.card ∧
      ∃ B ∈ F, Disjoint B S ∧ (∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1) ∧
        ∀ b ∈ B, (∀ s ∈ S, dist b s ≠ 1) → b ∉ R ∧ insert b S ∈ T))) : (
        let line (z d : ℂ) := (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)
        let aff (F : Finset (Finset ℂ)) (f : ℂ → ZMod 7) : Prop := ∀ z d : ℂ, line z d ∈ F → ‖d‖ = 1 → ∀ i : ℕ, i < 8 → f (z+(i:ℂ)*d) = f z + (i:ZMod 7)*(f (z+d)-f z)
        let monoEdge (f : ℂ → ZMod 7) (e : ℂ × ℂ) : Prop := f e.1 = f e.2
        let physical (F : Finset (Finset ℂ)) (e : ℂ × ℂ) : Prop := e.1 ∈ F.biUnion id ∧ e.2 ∈ F.biUnion id ∧ dist e.1 e.2 = 1
        let conic (F : Finset (Finset ℂ)) : Prop := ∃ u v : ℂ → ZMod 7, aff F u ∧ aff F v ∧
            ∀ e : ℂ × ℂ, physical F e → (u e.1-u e.2)^2 + (v e.1-v e.2)^2 = 1
        let forced (F : Finset (Finset ℂ)) : Prop := ∃ e : ℂ × ℂ, physical F e ∧ ∀ f : ℂ → ZMod 7, aff F f → monoEdge f e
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
          ¬ conic F → forced F → ∃ R : Finset ℂ, trans Q F R
      ) :=
by
  dsimp only
  intro Q h1 h2 h3 h4 F h5 h6 h7 h8 h9 h10
  by_contra hn
  exact p188_geometric_trap_exclusion Q h1 h2 h3 h4 F h5 h6 h7 h8 h9 h10
    (p188_ranked_blocker_tree Q F (fun B hB => (h6 B hB).1) hn)
#print axioms p188_ranked_blocker_tree
#print axioms p188_glue
theorem p188_exactness :
  ∀ (Q : Finset ℂ) (F : Finset (Finset ℂ)),
  (∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧
    ∀ A ∈ F, ∃ a ∈ A, a ∈ R) →
  ¬ (∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
    ∃ T : Finset (Finset ℂ), ∅ ∈ T ∧ ∀ S ∈ T,
      S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      S.card + (F.filter (fun B => Disjoint B S)).card ≤ F.card ∧
      ∃ B ∈ F, Disjoint B S ∧ (∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1) ∧
        ∀ b ∈ B, (∀ s ∈ S, dist b s ≠ 1) → b ∉ R ∧ insert b S ∈ T) := by
  rintro Q F ⟨R,hr,hi,hh⟩ ht
  have hi' : ∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1 := by
    intro x hx y hy
    by_cases e : x = y
    · simp [e]
    · exact hi x hx y hy e
  obtain ⟨T, h0, hp⟩ := ht R hr hi'
  obtain ⟨_, _, _, _, B, hb, _, hblock, _⟩ := hp ∅ h0
  obtain ⟨r, hrB, hrR⟩ := hh B hb
  obtain ⟨s, hs, _⟩ := hblock r hrB hrR
  exact Finset.notMem_empty s hs
#print axioms p188_exactness
