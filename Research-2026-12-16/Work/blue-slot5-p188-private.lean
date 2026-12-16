theorem blue188_private (z d : ℂ) (S : Finset ℂ) (hd : ‖d‖ = 1)
    (hdis : ∀ i : ℕ, i < 8 → z + (i:ℂ)*d ∉ S)
    (hblock : ∀ i : ℕ, i < 8 → ∃ s ∈ S, dist s (z + (i:ℂ)*d) = 1)
    (hc : S.card ≤ 5) (a b c : ℂ) (ha : a ∈ S) (hb : b ∈ S) (hcc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (dab : dist a b ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ))
    (dac : dist a c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ))
    (dbc : dist b c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ)) :
    S.card = 5 ∧ ∀ s ∈ S, ∃ i : ℕ, i < 8 ∧ dist s (z+(i:ℂ)*d) = 1 ∧
      ∀ t ∈ S, t ≠ s → dist t (z+(i:ℂ)*d) ≠ 1 := by
  classical
  constructor
  · by_contra hn
    exact dab ((blue188_trap z d S hd hdis hblock (by omega)).2 a ha b hb hab)
  intro s hs
  have hmiss : ¬ ∀ i : ℕ, i < 8 → ∃ t ∈ S.erase s, dist t (z+(i:ℂ)*d) = 1 := by
    intro h
    have he : (S.erase s).card ≤ 4 := by rw [Finset.card_erase_of_mem hs]; omega
    have hedis : ∀ i : ℕ, i < 8 → z + (i:ℂ)*d ∉ S.erase s :=
      fun i hi hmem => hdis i hi (Finset.mem_erase.mp hmem).2
    have H := (blue188_trap z d (S.erase s) hd hedis h he).2
    by_cases hsa : a = s
    · subst s
      exact dbc (H b (Finset.mem_erase.mpr ⟨hab.symm,hb⟩)
        c (Finset.mem_erase.mpr ⟨hac.symm,hcc⟩) hbc)
    have ha' := Finset.mem_erase.mpr ⟨hsa,ha⟩
    by_cases hsb : b = s
    · subst s
      exact dac (H a ha' c (Finset.mem_erase.mpr ⟨hbc.symm,hcc⟩) hac)
    exact dab (H a ha' b (Finset.mem_erase.mpr ⟨hsb,hb⟩) hab)
  push Not at hmiss
  obtain ⟨i,hi,hm⟩ := hmiss
  obtain ⟨t,ht,he⟩ := hblock i hi
  have heq : t = s := by
    by_contra hne
    exact hm t (Finset.mem_erase.mpr ⟨hne,ht⟩) he
  subst t
  exact ⟨i, hi, he, fun r hr hrs => hm r (Finset.mem_erase.mpr ⟨hrs,hr⟩)⟩
#print axioms blue188_private