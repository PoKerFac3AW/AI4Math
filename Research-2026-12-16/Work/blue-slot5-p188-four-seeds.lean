theorem blue188_four_seeds (z d : ℂ) (S P : Finset ℂ) (hd : ‖d‖ = 1)
    (hdis : ∀ i : ℕ, i < 8 → z + (i:ℂ)*d ∉ S)
    (hblock : ∀ i : ℕ, i < 8 → ∃ s ∈ S, dist s (z + (i:ℂ)*d) = 1)
    (hP : P ⊆ S) (hp : 4 ≤ P.card)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      dist x y ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ)) :
    6 ≤ S.card := by
  classical
  by_contra h
  obtain ⟨b,I,hb,hI,_,hl,_,hpair⟩ := blue188_five z d S hd hdis hblock (by omega)
  have hsub : I.image b ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [hI] at hi
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact (hb i (by omega)).1
  have hi : Set.InjOn b (↑I : Set ℕ) := by
    intro i hii j hjj he
    by_contra hne
    exact (hpair i hii j hjj hne).2.1 he
  have hin : (P ∩ I.image b).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx',hx''⟩ := Finset.mem_inter.mp hx
    obtain ⟨hy',hy''⟩ := Finset.mem_inter.mp hy
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hx''
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hy''
    by_contra hne
    exact hsep _ hx' _ hy' hne (hpair i hi' j hj' (fun he => hne (congrArg b he))).2.2
  have hu := Finset.card_le_card (Finset.union_subset hP hsub)
  have he := Finset.card_union_add_card_inter P (I.image b)
  rw [Finset.card_image_of_injOn hi] at he
  omega
#print axioms blue188_four_seeds