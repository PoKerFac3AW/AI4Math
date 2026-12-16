import Mathlib
theorem p854_gap_matching_certificate_to_fits : ∀ (g : ℕ) (R T : Finset ℕ),
  (∃ f : {x // x ∈ T} → {p // p ∈ R},
    Function.Injective f ∧ ∀ x, ¬ (f x).val ∣ x.val * (g - x.val)) →
  ∀ S ⊆ R, (T.filter (fun x => ∀ p ∈ S, p ∣ x * (g - x))).card + S.card ≤ R.card := by
  classical
  intro g R T hm S hS
  obtain ⟨f, hfinj, hgood⟩ := hm
  let D := T.filter (fun x => ∀ p ∈ S, p ∣ x * (g - x))
  let F (x : {x // x ∈ D}) : ℕ :=
    (f ⟨x.val, (Finset.mem_filter.mp x.property).1⟩).val
  have hf : Function.Injective F := by
    intro x y eq
    apply Subtype.ext
    have E : f (⟨x.val, (Finset.mem_filter.mp x.property).1⟩ : {x // x ∈ T}) =
        f ⟨y.val, (Finset.mem_filter.mp y.property).1⟩ := Subtype.ext eq
    exact congrArg (fun z : {x // x ∈ T} => z.val) (hfinj E)
  have hsub : D.attach.image F ⊆ R \ S := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_sdiff.mpr ⟨(f ⟨x.val, (Finset.mem_filter.mp x.property).1⟩).property, ?_⟩
    intro hpS
    exact hgood ⟨x.val, (Finset.mem_filter.mp x.property).1⟩
      ((Finset.mem_filter.mp x.property).2 _ hpS)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_attach, Finset.card_sdiff_of_subset hS] at hc
  change D.card + S.card ≤ R.card
  have hs := Finset.card_le_card hS
  omega
#print axioms p854_gap_matching_certificate_to_fits

theorem p854_gap_fits_to_matching_certificate (g : ℕ) (R T : Finset ℕ)
    (h : ∀ S ⊆ R, (T.filter (fun x => ∀ p ∈ S, p ∣ x * (g - x))).card + S.card ≤ R.card) :
    ∃ f : {x // x ∈ T} → {p // p ∈ R}, Function.Injective f ∧
      ∀ x, ¬ (f x).val ∣ x.val * (g - x.val) := by
  classical
  let t (x : {x // x ∈ T}) := R.filter (fun p => ¬ p ∣ x.val * (g - x.val))
  have hall : ∀ s : Finset {x // x ∈ T}, s.card ≤ (s.biUnion t).card := by
    intro s
    let S := R \ s.biUnion t
    have hsub : s.image Subtype.val ⊆ T.filter (fun x => ∀ p ∈ S, p ∣ x * (g - x)) := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_filter.mpr ⟨x.property,?_⟩
      intro p hp
      obtain ⟨hpR,hpnot⟩ := Finset.mem_sdiff.mp hp
      by_contra hx'
      exact hpnot (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hpR,hx'⟩⟩)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
    have hh := h S Finset.sdiff_subset
    have he : S.card = R.card - (s.biUnion t).card := by
      apply Finset.card_sdiff_of_subset
      intro p hp
      obtain ⟨x,_,hpx⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hpx).1
    omega
  obtain ⟨f,hi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨fun x => ⟨f x,(Finset.mem_filter.mp (hf x)).1⟩,?_,fun x => (Finset.mem_filter.mp (hf x)).2⟩
  intro x y he
  exact hi (congrArg (fun z : {p // p ∈ R} => z.val) he)
#print axioms p854_gap_fits_to_matching_certificate
