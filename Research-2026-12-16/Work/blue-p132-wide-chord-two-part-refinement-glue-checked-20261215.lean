import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
theorem blueP132_exact_wide_chord_glue
  (p132_shell_cross_budget : (open scoped Classical in
∀ (A : Finset (EuclideanSpace ℝ (Fin 2))),
  let R := A.offDiag.image (fun p => dist p.1 p.2)
  ∀ D ∈ R, (∀ d ∈ R, d ≤ D) →
  ∀ s ∈ R, s < D → (∀ d ∈ R, d < D → d ≤ s) →
  ∀ t ∈ R, t < s → (∀ d ∈ R, d < s → d ≤ t) →
  D^2 ≤ 2*t^2 →
  ∀ z ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist z a = t → dist z b = t → dist a b = D →
  (∀ p ∈ A, dist p z ≤ t) →
  let I := A.filter (fun p => dist p z < t)
  let B := A.filter (fun p => dist p z = t)
  ((B.product B).filter (fun p => dist p.1 p.2 = s)).card +
    2*((I.product B).filter (fun p => dist p.1 p.2 = s)).card ≤ 2*I.card + 4))
  (p132_interior_edge_budget : (open scoped Classical in
∀ (A : Finset (EuclideanSpace ℝ (Fin 2))), 5 ≤ A.card →
  let R := A.offDiag.image (fun p => dist p.1 p.2)
  ∀ D ∈ R, (∀ d ∈ R, d ≤ D) →
  (∀ d ∈ R, d < D → 2*A.card < (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card) →
  ∀ s ∈ R, s < D → (∀ d ∈ R, d < D → d ≤ s) →
  ∀ t ∈ R, t < s → (∀ d ∈ R, d < s → d ≤ t) →
  D+t < 2*s → D^2 ≤ 2*t^2 →
  ∀ z ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist z a = t → dist z b = t → dist a b = D →
  (∀ p ∈ A, dist p z ≤ t) →
  let I := A.filter (fun p => dist p z < t)
  let B := A.filter (fun p => dist p z = t)
  ((I.product I).filter (fun p => dist p.1 p.2 = s)).card + 4 ≤ 2*B.card)) :
(open scoped Classical in
∀ (A : Finset (EuclideanSpace ℝ (Fin 2))), 5 ≤ A.card →
  let R := A.offDiag.image (fun p => dist p.1 p.2)
  ∀ D ∈ R, (∀ d ∈ R, d ≤ D) →
  (∀ d ∈ R, d < D → 2*A.card < (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card) →
  ∀ s ∈ R, s < D → (∀ d ∈ R, d < D → d ≤ s) →
  ∀ t ∈ R, t < s → (∀ d ∈ R, d < s → d ≤ t) →
  D+t < 2*s → D^2 ≤ 2*t^2 →
  ∀ z ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist z a = t → dist z b = t → dist a b = D →
  ∃ c ∈ A, t < dist z c) := by
  classical
  have symmetric_cross_card
      (I B : Finset (EuclideanSpace ℝ (Fin 2))) (r : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → Prop) [∀ p q, Decidable (r p q)]
      (hsym : ∀ p q, r p q → r q p) :
      ((I ×ˢ B).filter fun p => r p.1 p.2).card =
        ((B ×ˢ I).filter fun p => r p.1 p.2).card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p h
      have hf := Finset.mem_filter.mp h
      have hp := Finset.mem_product.mp hf.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.2,hp.1⟩,hsym _ _ hf.2⟩
    · intro p _ q _ hh
      exact Prod.ext (congrArg Prod.snd hh) (congrArg Prod.fst hh)
    · intro p h
      have hf := Finset.mem_filter.mp h
      have hp := Finset.mem_product.mp hf.1
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.2,hp.1⟩,hsym _ _ hf.2⟩,rfl⟩

  have s_card_partition_glue
      (A I B : Finset (EuclideanSpace ℝ (Fin 2))) (r : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → Prop) [∀ p q, Decidable (r p q)]
      (hA : A=I∪B) (hdisj : Disjoint I B)
      (hsym : ∀ p q, r p q → r q p)
      (hShell : ((B ×ˢ B).filter fun p => r p.1 p.2).card +
        2 * ((I ×ˢ B).filter fun p => r p.1 p.2).card ≤ 2*I.card + 4)
      (hInside : ((I ×ˢ I).filter fun p => r p.1 p.2).card + 4 ≤ 2*B.card) :
      ((A ×ˢ A).filter fun p => r p.1 p.2).card ≤ 2*A.card := by
    let F (S T : Finset (EuclideanSpace ℝ (Fin 2))) := (S ×ˢ T).filter fun p => r p.1 p.2
    have hUnion : F A A ⊆ (F I I ∪ F I B) ∪ (F B I ∪ F B B) := by
      intro p hp
      have hf := Finset.mem_filter.mp hp
      have hpp := Finset.mem_product.mp hf.1
      rw [hA] at hpp
      rcases Finset.mem_union.mp hpp.1 with h1 | h1 <;>
        rcases Finset.mem_union.mp hpp.2 with h2 | h2
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1,h2⟩,hf.2⟩))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1,h2⟩,hf.2⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1,h2⟩,hf.2⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1,h2⟩,hf.2⟩))))
    have hh (S T : Finset ((EuclideanSpace ℝ (Fin 2))×(EuclideanSpace ℝ (Fin 2)))) : (S∪T).card≤S.card+T.card := Finset.card_union_le _ _
    have hCount := Finset.card_le_card hUnion
    have hCount1 := hh (F I I ∪ F I B) (F B I ∪ F B B)
    have hCount2 := hh (F I I) (F I B)
    have hCount3 := hh (F B I) (F B B)
    have hS : (F B B).card+2*(F I B).card≤2*I.card+4 := hShell
    have hI : (F I I).card+4≤2*B.card := hInside
    have hC : (F I B).card=(F B I).card := symmetric_cross_card I B r hsym
    have hAC : A.card=I.card+B.card := by rw [hA,Finset.card_union_of_disjoint hdisj]
    change (F A A).card≤2*A.card
    omega
  intro A hN R D hDR hmax hfreq s hsR hsD hsmax t htR hts htmax hsum hwide
    z hz a ha b hb hza hzb hab
  by_contra hnot
  have hcap (p : EuclideanSpace ℝ (Fin 2)) (hp : p∈A) : dist p z≤t := by
    by_contra hh
    exact hnot ⟨p,hp,by simpa only [dist_comm p z] using (lt_of_not_ge hh)⟩
  let I := A.filter (fun p => dist p z < t)
  let B := A.filter (fun p => dist p z = t)
  have hpart : A=I∪B := by
    ext p
    simp only [I,B,Finset.mem_union,Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_or_eq_of_le (hcap p hp) with h | h
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr ⟨hp,h⟩
    · exact fun h => h.elim And.left And.left
  have hdj : Disjoint I B := by
    apply Finset.disjoint_left.mpr
    intro p hi hb'
    exact (ne_of_lt (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hb').2
  have hShell := p132_shell_cross_budget A D hDR hmax s hsR hsD hsmax t htR hts htmax
    hwide z hz a ha b hb hza hzb hab hcap
  have hInside := p132_interior_edge_budget A hN D hDR hmax hfreq s hsR hsD hsmax t htR hts htmax
    hsum hwide z hz a ha b hb hza hzb hab hcap
  have hall : ((A.product A).filter (fun p => dist p.1 p.2=s)).card≤2*A.card :=
    s_card_partition_glue A I B (fun p q => dist p q=s)
      hpart hdj (fun p q h => (dist_comm q p).trans h) hShell hInside
  have hsub : A.offDiag.filter (fun p => dist p.1 p.2=s) ⊆
      (A.product A).filter (fun p => dist p.1 p.2=s) := by
    intro p hp
    have hh := Finset.mem_filter.mp hp
    have hm := Finset.mem_offDiag.mp hh.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.1,hm.2.1⟩,hh.2⟩
  exact (not_le_of_gt (hfreq s hsR hsD)) ((Finset.card_le_card hsub).trans hall)
#print axioms blueP132_exact_wide_chord_glue
