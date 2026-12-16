import Mathlib

theorem blue778_terminal_six : (
∀ (n : ℕ) (hn : 11 ≤ n), n = 11 →
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  let K := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let U := K.erase (Sym2.mk u v)
  let d := n * (n - 1) / 2
  let clique (G : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Sym2.mk a b ∈ G
  let dominates (R B : Finset (Sym2 (Fin n))) : Prop :=
    ∀ S : Finset (Fin n), clique R S →
      ∃ T : Finset (Fin n), S.card ≤ T.card ∧ clique B T
  let covered (G C : Finset (Sym2 (Fin n))) : Prop :=
    ∀ S : Finset (Fin n), u ∈ S → v ∈ S → clique (K \ C) S →
      ∃ T : Finset (Fin n), S.card ≤ T.card ∧ (clique C T ∨ clique (U \ (G ∪ C)) T)
  let small (G C : Finset (Sym2 (Fin n))) : Prop :=
    ∀ S : Finset (Fin n), S.card ≤ 6 → u ∈ S → v ∈ S → clique (K \ C) S →
      ∃ T : Finset (Fin n), S.card ≤ T.card ∧ (clique C T ∨ clique (U \ (G ∪ C)) T)
  ∀ G C, dominates (U \ C) C → small G C → covered G C
) := by
  intro n hn he u v K U d clique dominates covered small G C hdom hsmall S hu hv hS
  have hred : clique (U \ C) (S.erase u) := by
    intro a ha b hb hab
    obtain ⟨hau, haS⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbu, hbS⟩ := Finset.mem_erase.mp hb
    obtain ⟨heK, heC⟩ := Finset.mem_sdiff.mp (hS a haS b hbS hab)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_, heK⟩, heC⟩
    intro h
    rcases Sym2.eq_iff.mp h with h' | h'
    · exact hau h'.1
    · exact hbu h'.2
  obtain ⟨T, ht, htC⟩ := hdom _ hred
  have hi : (S ∩ T).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨haS,haT⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbS,hbT⟩ := Finset.mem_inter.mp hb
    by_contra hne
    exact (Finset.mem_sdiff.mp (hS a haS b hbS hne)).2 (htC a haT b hbT hne)
  have hsize := Finset.card_union_add_card_inter S T
  have htot : (S ∪ T).card ≤ n := by
    simpa using Finset.card_le_univ (S ∪ T)
  rw [Finset.card_erase_of_mem hu] at ht
  exact hsmall S (by omega) hu hv hS
