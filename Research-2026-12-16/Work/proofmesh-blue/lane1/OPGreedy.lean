import Mathlib
open Finset
theorem blue_op_match : ∀ (f : ℕ → ℕ) (S : Finset ℕ), (∀ p ∈ S, f p ≠ p) →
    ∃ T ⊆ S, Disjoint T (T.image f) ∧ (T.image f).card = T.card ∧ (S.image f).card ≤ 3*T.card := by
  intro f S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hfree
    rcases S.eq_empty_or_nonempty with h | ⟨p,hp⟩
    · subst S; exact ⟨∅, by simp⟩
    let R := S.filter (fun x => x ≠ p ∧ x ≠ f p ∧ f x ≠ p ∧ f x ≠ f p)
    have hsub : R ⊆ S := Finset.filter_subset _ _
    have hr : R ⊂ S := ⟨hsub, fun h => (mem_filter.mp (h hp)).2.1 rfl⟩
    obtain ⟨T, ht, hd, he, hc⟩ := ih R hr (fun x hx => hfree x (hsub hx))
    have ht' : ∀ x ∈ T, x ≠ p ∧ x ≠ f p ∧ f x ≠ p ∧ f x ≠ f p :=
      fun x hx => (mem_filter.mp (ht hx)).2
    have hpT : p ∉ T := fun h => (ht' _ h).1 rfl
    have hfT : f p ∉ T.image f := by
      intro h
      obtain ⟨x,hx,hfx⟩ := mem_image.mp h
      exact (ht' _ hx).2.2.2 hfx
    refine ⟨insert p T, insert_subset hp (ht.trans hsub), ?_, ?_, ?_⟩
    · rw [image_insert]
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases mem_insert.mp hx with rfl | hx
      · rcases mem_insert.mp hy with h | h
        · exact hfree _ hp h.symm
        obtain ⟨y,hy,heq⟩ := mem_image.mp h
        exact (ht' _ hy).2.2.1 heq
      rcases mem_insert.mp hy with h | h
      · exact (ht' _ hx).2.1 h
      exact Finset.disjoint_left.mp hd hx h
    · rw [image_insert, card_insert_of_notMem hfT, card_insert_of_notMem hpT, he]
    · have hcover : S.image f ⊆ insert p (insert (f p) (insert (f (f p)) (R.image f))) := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        simp only [mem_insert]
        by_cases e : x = p
        · exact .inr (.inl (congrArg f e))
        by_cases e' : x = f p
        · exact .inr (.inr (.inl (congrArg f e')))
        by_cases a : f x = p
        · exact .inl a
        by_cases b : f x = f p
        · exact .inr (.inl b)
        exact .inr (.inr (.inr (mem_image_of_mem f (mem_filter.mpr ⟨hx,e,e',a,b⟩ : x ∈ R))))
      have h0 := card_le_card hcover
      have h1 := card_insert_le p (insert (f p) (insert (f (f p)) (R.image f)))
      have h2 := card_insert_le (f p) (insert (f (f p)) (R.image f))
      have h3 := card_insert_le (f (f p)) (R.image f)
      rw [card_insert_of_notMem hpT]
      omega
#print axioms blue_op_match
#check geom_sum_mul_add
#check geom_sum_succ'
#check Nat.minFac_dvd
#check Nat.dvd_of_mod_eq_zero

