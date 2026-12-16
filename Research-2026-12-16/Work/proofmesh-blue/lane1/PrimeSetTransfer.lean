import Mathlib

theorem blue856_prime_set_transfer : (
 let HasEqualLcm (A : Finset ℕ) : Prop :=
   ∃ S : Finset ℕ, S ⊆ A ∧ S.card = 3 ∧
     ∃ L : ℕ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.lcm a b = L
 let HasEqualUnion (F : Finset (Finset ℕ)) : Prop :=
   ∃ T : Finset (Finset ℕ), T ⊆ F ∧ T.card = 3 ∧
     ∃ U : Finset ℕ, ∀ S ∈ T, ∀ R ∈ T, S ≠ R → S ∪ R = U
 ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → ¬ HasEqualLcm A →
   (∀ n ∈ A, Squarefree n) → ∃ F : Finset (Finset ℕ),
   (∀ S ∈ F, (∀ p ∈ S, Nat.Prime p) ∧ (∏ p ∈ S, p) ≤ N) ∧ ¬ HasEqualUnion F ∧
   (∑ S ∈ F, ∏ p ∈ S, (p:ℝ)⁻¹) = ∑ n ∈ A, (n:ℝ)⁻¹) := by
  classical
  intro LC UC N A hA hf hs
  let P (S : Finset ℕ) := ∏ p ∈ S, p
  let F := A.image Nat.primeFactors
  have he (n : ℕ) (hn : n ∈ A) : P n.primeFactors = n :=
    Nat.prod_primeFactors_of_squarefree (hs n hn)
  have hv (S : Finset ℕ) (hS : S ∈ F) : P S ∈ A ∧ (P S).primeFactors = S := by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hS
    rw [he n hn]
    exact ⟨hn,rfl⟩
  refine ⟨F,?_,?_,?_⟩
  · intro S hS
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hS
    refine ⟨fun p hp => (Nat.mem_primeFactors.mp hp).1, ?_⟩
    change P n.primeFactors ≤ N
    rw [he n hn]
    exact (Finset.mem_Icc.mp (hA hn)).2
  · rintro ⟨T,hT,h3,U,hU⟩
    apply hf
    refine ⟨T.image P,?_,?_,P U,?_⟩
    · intro n hn
      obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hn
      exact (hv S (hT hS)).1
    · have hin : Set.InjOn P (T : Set (Finset ℕ)) := by
        intro S hS R hR e
        exact (hv S (hT hS)).2.symm.trans ((congrArg Nat.primeFactors e).trans (hv R (hT hR)).2)
      rw [Finset.card_image_iff.mpr hin,h3]
    · intro a ha b hb hab
      obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hsa,esa⟩ := hv S (hT hS)
      obtain ⟨hrb,erb⟩ := hv R (hT hR)
      rw [← hU S hS R hR (fun e => hab (congrArg P e))]
      have pa : P S ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (hA hsa)).1
      have pb : P R ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (hA hrb)).1
      have hsprime : ∀ p ∈ S ∪ R, Nat.Prime p := by
        intro p hp
        rcases Finset.mem_union.mp hp with h|h
        · exact (Nat.mem_primeFactors.mp (show p ∈ (P S).primeFactors by rw [esa]; exact h)).1
        · exact (Nat.mem_primeFactors.mp (show p ∈ (P R).primeFactors by rw [erb]; exact h)).1
      apply Nat.dvd_antisymm
      · exact Nat.lcm_dvd (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left)
          (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right)
      · have hne := Nat.lcm_ne_zero pa pb
        have hu := Nat.primeFactors_prod hsprime
        have hi := Nat.prod_primeFactors_dvd_iff (n:=P (S ∪ R)) hne
        change (P (S ∪ R)).primeFactors = S ∪ R at hu
        rw [hu] at hi
        apply hi.mpr
        intro p hp
        refine Nat.mem_primeFactors.mpr ⟨hsprime p hp,?_,hne⟩
        rcases Finset.mem_union.mp hp with hx|hx
        · exact dvd_trans (Finset.dvd_prod_of_mem (fun j => j) hx) (Nat.dvd_lcm_left _ _)
        · exact dvd_trans (Finset.dvd_prod_of_mem (fun j => j) hx) (Nat.dvd_lcm_right _ _)
  · have hin : Set.InjOn Nat.primeFactors (A : Set ℕ) := by
      intro x hx y hy e
      exact (he x hx).symm.trans ((congrArg P e).trans (he y hy))
    unfold F
    rw [Finset.sum_image hin]
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [Finset.prod_inv_distrib]
    exact congrArg (fun m : ℝ => m⁻¹) (by rw [← Nat.cast_prod]; exact congrArg Nat.cast (he n hn))
