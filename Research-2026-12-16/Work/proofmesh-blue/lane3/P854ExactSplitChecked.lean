import Mathlib
open Filter
open Filter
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
open Filter
namespace Blue854

noncomputable def Q (k : ℕ) := (Finset.range k).image (Nat.nth Nat.Prime)
def U (g : ℕ) (B : Finset ℕ) (r : ℕ → ℕ) :=
  (Finset.Ioo 0 g).filter (fun x => ∀ p ∈ B, ¬ p ∣ r p + x)
def efficient (g : ℕ) (B : Finset ℕ) (r : ℕ → ℕ) :=
  ∀ p ∈ B, (U g B r).card + 2 ≤ (U g (B.erase p) r).card
def fits (g : ℕ) (R T : Finset ℕ) :=
  ∀ S ⊆ R, (T.filter (fun x => ∀ p ∈ S, p ∣ x * (g - x))).card + S.card ≤ R.card
def anchored (k g : ℕ) :=
  4 ≤ g ∧ 2 ∣ g ∧ ∃ B ⊆ Q k, ∃ r : ℕ → ℕ, efficient g B r ∧
    (∀ p ∈ B, ¬ p ∣ r p ∧ ¬ p ∣ r p + g) ∧ fits g (Q k \ B) (U g B r)
theorem anchored_small (k g : ℕ) (hg : 4 ≤ g) (he : 2 ∣ g) (hb : 2 * g ≤ k) :
    anchored k g := by
  refine ⟨hg,he,∅,Finset.empty_subset _,fun _ => 0,by simp [efficient],by simp,?_⟩
  have hU : U g ∅ (fun _ => 0) = Finset.Ioo 0 g := by simp [U]
  rw [Finset.sdiff_empty, hU]
  intro S hS
  have hQ : (Q k).card = k := by
    unfold Q
    rw [Finset.card_image_of_injective _ (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).injective,
      Finset.card_range]
  let D := (Finset.Ioo 0 g).filter (fun x => ∀ p ∈ S, p ∣ x * (g - x))
  change D.card + S.card ≤ (Q k).card
  by_cases hc : D.card = 0
  · simpa [hc] using Finset.card_le_card hS
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  obtain ⟨hxg,hdiv⟩ := Finset.mem_filter.mp hx
  obtain ⟨h0,h1⟩ := Finset.mem_Ioo.mp hxg
  have hs : S ⊆ Finset.Ioo 0 g := by
    intro p hp
    have hprime : p.Prime := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hS hp)
      exact Nat.prime_nth_prime _
    apply Finset.mem_Ioo.mpr
    refine ⟨hprime.pos,?_⟩
    rcases hprime.dvd_mul.mp (hdiv p hp) with hx'|hx'
    · exact (Nat.le_of_dvd h0 hx').trans_lt h1
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) hx'
      omega
  have hsd := Finset.card_le_card hs
  have hdd : D.card ≤ (Finset.Ioo 0 g).card := Finset.card_le_card (Finset.filter_subset _ _)
  rw [Nat.card_Ioo] at hsd hdd
  omega
end Blue854
private theorem blue854_exact_linear : (let Q : ℕ → Finset ℕ := fun k => (Finset.range k).image (Nat.nth Nat.Prime)
     let U : ℕ → Finset ℕ → (ℕ → ℕ) → Finset ℕ := fun g B r =>
       (Finset.Ioo 0 g).filter (fun x => ∀ p ∈ B, ¬ p ∣ r p + x)
     let efficient : ℕ → Finset ℕ → (ℕ → ℕ) → Prop := fun g B r =>
       ∀ p ∈ B, (U g B r).card + 2 ≤ (U g (B.erase p) r).card
     let loose : ℕ → ℕ → Prop := fun k g =>
       ∃ B ⊆ Q k, ∃ r : ℕ → ℕ, efficient g B r ∧ (U g B r).card ≤ (Q k \ B).card
     let fits : ℕ → Finset ℕ → Finset ℕ → Prop := fun g R T =>
       ∀ S ⊆ R, (T.filter (fun x => ∀ p ∈ S, p ∣ x * (g - x))).card + S.card ≤ R.card
     let anchored : ℕ → ℕ → Prop := fun k g =>
       4 ≤ g ∧ 2 ∣ g ∧ ∃ B ⊆ Q k, ∃ r : ℕ → ℕ, efficient g B r ∧
         (∀ p ∈ B, ¬ p ∣ r p ∧ ¬ p ∣ r p + g) ∧ fits g (Q k \ B) (U g B r)
     ∀ᶠ k : ℕ in Filter.atTop, ∀ G : ℕ, G ≤ k →
       ∃ L : Finset ℕ, G ≤ 16 * L.card ∧ ∀ g ∈ L, anchored k g) := by
  filter_upwards [eventually_ge_atTop 16] with k hk
  intro G hG
  let f (i : ℕ) := 2*i+4
  have hi : Function.Injective f := by
    intro i j he
    unfold f at he
    omega
  refine ⟨(Finset.range (k/8)).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hi, Finset.card_range]
    omega
  · intro g hg
    obtain ⟨i, hik, rfl⟩ := Finset.mem_image.mp hg
    have hi' := Finset.mem_range.mp hik
    unfold f
    exact Blue854.anchored_small _ _ (by omega) (by omega) (by omega)
theorem p854_gap_linear_density_and_hall_bridge : ((let Q : ℕ → Finset ℕ := fun k => (Finset.range k).image (Nat.nth Nat.Prime)
     let U : ℕ → Finset ℕ → (ℕ → ℕ) → Finset ℕ := fun g B r =>
       (Finset.Ioo 0 g).filter (fun x => ∀ p ∈ B, ¬ p ∣ r p + x)
     let efficient : ℕ → Finset ℕ → (ℕ → ℕ) → Prop := fun g B r =>
       ∀ p ∈ B, (U g B r).card + 2 ≤ (U g (B.erase p) r).card
     let loose : ℕ → ℕ → Prop := fun k g =>
       ∃ B ⊆ Q k, ∃ r : ℕ → ℕ, efficient g B r ∧ (U g B r).card ≤ (Q k \ B).card
     let fits : ℕ → Finset ℕ → Finset ℕ → Prop := fun g R T =>
       ∀ S ⊆ R, (T.filter (fun x => ∀ p ∈ S, p ∣ x * (g - x))).card + S.card ≤ R.card
     let anchored : ℕ → ℕ → Prop := fun k g =>
       4 ≤ g ∧ 2 ∣ g ∧ ∃ B ⊆ Q k, ∃ r : ℕ → ℕ, efficient g B r ∧
         (∀ p ∈ B, ¬ p ∣ r p ∧ ¬ p ∣ r p + g) ∧ fits g (Q k \ B) (U g B r)
     ∀ᶠ k : ℕ in Filter.atTop, ∀ G : ℕ, G ≤ k →
       ∃ L : Finset ℕ, G ≤ 16 * L.card ∧ ∀ g ∈ L, anchored k g)) ∧
(∀ (g : ℕ) (R T : Finset ℕ),
  (∃ f : {x // x ∈ T} → {p // p ∈ R},
    Function.Injective f ∧ ∀ x, ¬ (f x).val ∣ x.val * (g - x.val)) →
  ∀ S ⊆ R, (T.filter (fun x => ∀ p ∈ S, p ∣ x * (g - x))).card + S.card ≤ R.card) := by exact ⟨blue854_exact_linear, p854_gap_matching_certificate_to_fits⟩
theorem p854_final_exact_glue (p854_gap_matching_density_above_linear : (∀ (g : ℕ) (B : Finset ℕ) (r : ℕ → ℕ),
      let U : ℕ → Finset ℕ → (ℕ → ℕ) → Finset ℕ := fun g B r =>
        (Finset.Ioo 0 g).filter (fun x => ∀ p ∈ B, ¬ p ∣ r p + x)
      (∀ p ∈ B, (U g B r).card + 2 ≤ (U g (B.erase p) r).card) →
      (∀ p ∈ B, 0 < p → p < g) ∧
      2 * B.card + (U g B r).card ≤ g - 1) →
    (let Q : ℕ → Finset ℕ := fun k => (Finset.range k).image (Nat.nth Nat.Prime)
     let U : ℕ → Finset ℕ → (ℕ → ℕ) → Finset ℕ := fun g B r =>
       (Finset.Ioo 0 g).filter (fun x => ∀ p ∈ B, ¬ p ∣ r p + x)
     let efficient : ℕ → Finset ℕ → (ℕ → ℕ) → Prop := fun g B r =>
       ∀ p ∈ B, (U g B r).card + 2 ≤ (U g (B.erase p) r).card
     let loose : ℕ → ℕ → Prop := fun k g =>
       ∃ B ⊆ Q k, ∃ r : ℕ → ℕ, efficient g B r ∧ (U g B r).card ≤ (Q k \ B).card
     ∃ A : ℕ, 0 < A ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ G : ℕ, 4 ≤ G → k < G → loose k G →
       ∃ L : Finset ℕ, G ≤ A * L.card ∧ ∀ g ∈ L, 
         4 ≤ g ∧ 2 ∣ g ∧ ∃ B ⊆ Q k, ∃ r : ℕ → ℕ, efficient g B r ∧
         (∀ p ∈ B, ¬ p ∣ r p ∧ ¬ p ∣ r p + g) ∧
         ∃ f : {x // x ∈ U g B r} → {p // p ∈ Q k \ B},
           Function.Injective f ∧ ∀ x, ¬ (f x).val ∣ x.val * (g - x.val))) : (∀ (g : ℕ) (B : Finset ℕ) (r : ℕ → ℕ),
      let U : ℕ → Finset ℕ → (ℕ → ℕ) → Finset ℕ := fun g B r =>
        (Finset.Ioo 0 g).filter (fun x => ∀ p ∈ B, ¬ p ∣ r p + x)
      (∀ p ∈ B, (U g B r).card + 2 ≤ (U g (B.erase p) r).card) →
      (∀ p ∈ B, 0 < p → p < g) ∧
      2 * B.card + (U g B r).card ≤ g - 1) →
    (let Q : ℕ → Finset ℕ := fun k => (Finset.range k).image (Nat.nth Nat.Prime)
     let U : ℕ → Finset ℕ → (ℕ → ℕ) → Finset ℕ := fun g B r =>
       (Finset.Ioo 0 g).filter (fun x => ∀ p ∈ B, ¬ p ∣ r p + x)
     let efficient : ℕ → Finset ℕ → (ℕ → ℕ) → Prop := fun g B r =>
       ∀ p ∈ B, (U g B r).card + 2 ≤ (U g (B.erase p) r).card
     let loose : ℕ → ℕ → Prop := fun k g =>
       ∃ B ⊆ Q k, ∃ r : ℕ → ℕ, efficient g B r ∧ (U g B r).card ≤ (Q k \ B).card
     let fits : ℕ → Finset ℕ → Finset ℕ → Prop := fun g R T =>
       ∀ S ⊆ R, (T.filter (fun x => ∀ p ∈ S, p ∣ x * (g - x))).card + S.card ≤ R.card
     let anchored : ℕ → ℕ → Prop := fun k g =>
       4 ≤ g ∧ 2 ∣ g ∧ ∃ B ⊆ Q k, ∃ r : ℕ → ℕ, efficient g B r ∧
         (∀ p ∈ B, ¬ p ∣ r p ∧ ¬ p ∣ r p + g) ∧ fits g (Q k \ B) (U g B r)
     ∃ A : ℕ, 0 < A ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ G : ℕ, 4 ≤ G → loose k G →
       ∃ L : Finset ℕ, G ≤ A * L.card ∧ ∀ g ∈ L, anchored k g) := by
  intro hcap
  obtain ⟨A, hA, hlarge⟩ := p854_gap_matching_density_above_linear hcap
  refine ⟨max 16 A, lt_of_lt_of_le hA (le_max_right _ _), ?_⟩
  filter_upwards [p854_gap_linear_density_and_hall_bridge.1, hlarge] with k hsmall hbig
  intro G hG hloose
  by_cases h : G ≤ k
  · obtain ⟨L, hL, hg⟩ := hsmall G h
    exact ⟨L, hL.trans (Nat.mul_le_mul_right L.card (le_max_left _ _)), hg⟩
  · obtain ⟨L, hL, hg⟩ := hbig G hG (Nat.lt_of_not_ge h) hloose
    refine ⟨L, hL.trans (Nat.mul_le_mul_right L.card (le_max_right _ _)), ?_⟩
    intro g hm
    obtain ⟨h4, he, B, hB, r, heff, hend, hinj⟩ := hg g hm
    exact ⟨h4, he, B, hB, r, heff, hend, p854_gap_linear_density_and_hall_bridge.2 g _ _ hinj⟩
#print axioms p854_gap_linear_density_and_hall_bridge
#print axioms p854_final_exact_glue