import Mathlib
section
namespace ProofMesh.Node_p778_eleven_budget7_rO_eq_5

private abbrev V := Fin 11
private abbrev E := Sym2 V

private def K11 : Finset E := (⊤ : SimpleGraph V).edgeFinset
private def S0 : Finset V := {7, 8, 9, 10}
private def O0 : Finset V := {0, 1, 2, 3, 4, 5, 6}

private def cliqueEdges (S : Finset V) : Finset E :=
  S.offDiag.image (fun p => Sym2.mk p.1 p.2)

private def pairEdges (P : Finset (E × E)) : Finset E :=
  P.biUnion (fun p => ({p.1, p.2} : Finset E))

private def validPairing (F : Finset E) (P : Finset (E × E)) : Prop :=
  (∀ p ∈ P, p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

private abbrev alive (B : Finset E) (P : Finset (E × E)) (Q : Finset V) : Prop :=
  (∀ e ∈ cliqueEdges Q, e ∉ B) ∧ ∀ p ∈ P, ¬ (p.1 ∈ cliqueEdges Q ∧ p.2 ∈ cliqueEdges Q)

private def pot5 (F B : Finset E) (P : Finset (E × E)) : ℕ :=
  ∑ Q ∈ ((Finset.univ : Finset V).powersetCard 5).filter (fun Q => alive B P Q),
    2 ^ (cliqueEdges Q \ (F \ pairEdges P)).card

private def singleSafe (S : Finset V) (red : Bool) (F B : Finset E) : Prop :=
  cliqueEdges S ⊆ B ∧
  ∃ P : Finset (E × E),
    validPairing F P ∧
    pot5 F B P < 1024 ∧
    (red = true → ∀ e ∈ F \ pairEdges P, pot5 (F.erase e) B P < 1024)

/-! ### Basic facts about `S0`, `O0`, `K11`, `cliqueEdges` -/

private lemma disjoint_S0_O0 : Disjoint S0 O0 := by decide
private lemma card_O0 : O0.card = 7 := by decide
private lemma card_S0 : S0.card = 4 := by decide

private lemma mem_S0_or_O0 (v : V) : v ∈ S0 ∨ v ∈ O0 := by
  fin_cases v <;> decide

private lemma mem_cliqueEdges_iff {S : Finset V} {e : E} :
    e ∈ cliqueEdges S ↔ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ s(a, b) = e := by
  simp only [cliqueEdges, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩

private lemma sym2_mk_mem_cliqueEdges {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    s(a, b) ∈ cliqueEdges S :=
  mem_cliqueEdges_iff.mpr ⟨a, ha, b, hb, hab, rfl⟩

private lemma cliqueEdges_subset_of_subset {A B : Finset V} (h : A ⊆ B) :
    cliqueEdges A ⊆ cliqueEdges B := by
  intro e he
  rcases mem_cliqueEdges_iff.mp he with ⟨a, ha, b, hb, hab, rfl⟩
  exact sym2_mk_mem_cliqueEdges (h ha) (h hb) hab

private lemma filter_union_filter_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
  ext x; simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hx : p x <;> simp [hx]

private lemma filter_card_add_filter_not_card {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)),
    filter_union_filter_not]

private lemma sym2_mk_mem_K11 {a b : V} (hab : a ≠ b) : s(a, b) ∈ K11 := by
  simp [K11, hab]

private lemma not_isDiag_of_mem_K11 {e : E} (he : e ∈ K11) : ¬ e.IsDiag := by
  simp [K11] at he
  exact he

private lemma cliqueEdges_subset_K11 (S : Finset V) : cliqueEdges S ⊆ K11 := by
  intro e he
  rcases mem_cliqueEdges_iff.mp he with ⟨a, _, b, _, hab, rfl⟩
  exact sym2_mk_mem_K11 hab

private lemma disjoint_cliqueEdges_S0_O0 : Disjoint (cliqueEdges S0) (cliqueEdges O0) := by
  rw [Finset.disjoint_left]
  intro e heS heO
  rcases mem_cliqueEdges_iff.mp heS with ⟨a, ha, b, _, _, rfl⟩
  rcases mem_cliqueEdges_iff.mp heO with ⟨c, hc, d, hd, _, hEq⟩
  rw [Sym2.eq_iff] at hEq
  have haO : a ∈ O0 := by
    rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ hc
    · exact h2 ▸ hd
  exact Finset.disjoint_left.mp disjoint_S0_O0 ha haO

private lemma cross_edge_not_mem_cliqueEdges_O0 {s v : V} (hs : s ∈ S0) :
    s(s, v) ∉ cliqueEdges O0 := by
  intro h
  rcases mem_cliqueEdges_iff.mp h with ⟨a, ha, b, hb, _, hEq⟩
  rw [Sym2.eq_iff] at hEq
  have hsO : s ∈ O0 := by
    rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ ha
    · exact h2 ▸ hb
  exact Finset.disjoint_left.mp disjoint_S0_O0 hs hsO

private lemma cross_edge_not_mem_cliqueEdges_S0 {s v : V} (hv : v ∈ O0) :
    s(s, v) ∉ cliqueEdges S0 := by
  intro h
  rcases mem_cliqueEdges_iff.mp h with ⟨a, ha, b, hb, _, hEq⟩
  rw [Sym2.eq_iff] at hEq
  have hvS : v ∈ S0 := by
    rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ hb
    · exact h1 ▸ ha
  exact Finset.disjoint_left.mp disjoint_S0_O0 hvS hv

private lemma cross_edge_mem_K11 {s v : V} (hs : s ∈ S0) (hv : v ∈ O0) :
    s(s, v) ∈ K11 := by
  apply sym2_mk_mem_K11
  intro h; subst h
  exact Finset.disjoint_left.mp disjoint_S0_O0 hs hv

private lemma edge_K11_trichotomy {e : E} (he : e ∈ K11) :
    e ∈ cliqueEdges S0 ∨ e ∈ cliqueEdges O0 ∨ ∃ s ∈ S0, ∃ v ∈ O0, e = s(s, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by
      have := not_isDiag_of_mem_K11 he
      simpa using this
    rcases mem_S0_or_O0 a with ha | ha <;> rcases mem_S0_or_O0 b with hb | hb
    · exact Or.inl (sym2_mk_mem_cliqueEdges ha hb hab)
    · exact Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩)
    · exact Or.inr (Or.inr ⟨b, hb, a, ha, Sym2.eq_swap⟩)
    · exact Or.inr (Or.inl (sym2_mk_mem_cliqueEdges ha hb hab))

private lemma cross_edge_eq_iff {s1 s2 v1 v2 : V}
    (hs1 : s1 ∈ S0) (_hs2 : s2 ∈ S0) (_hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0) :
    s(s1, v1) = s(s2, v2) ↔ s1 = s2 ∧ v1 = v2 := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (h | ⟨h1, _⟩)
    · exact h
    · exfalso; exact Finset.disjoint_left.mp disjoint_S0_O0 hs1 (h1 ▸ hv2)
  · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩

/-! ### `edgeVerts` and cardinality helper lemmas -/

private def edgeVerts (T : Finset E) : Finset V :=
  O0.filter (fun v => ∃ e ∈ T, v ∈ e)

private lemma edgeVerts_subset_O0 (T : Finset E) : edgeVerts T ⊆ O0 :=
  Finset.filter_subset _ _

private lemma edgeVerts_empty : edgeVerts ∅ = ∅ := by
  ext v; simp [edgeVerts]

private lemma edgeVerts_union (T0 T1 : Finset E) :
    edgeVerts (T0 ∪ T1) = edgeVerts T0 ∪ edgeVerts T1 := by
  ext v
  simp only [edgeVerts, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hv, e, he | he, hve⟩
    · exact Or.inl ⟨hv, e, he, hve⟩
    · exact Or.inr ⟨hv, e, he, hve⟩
  · rintro (⟨hv, e, he, hve⟩ | ⟨hv, e, he, hve⟩)
    · exact ⟨hv, e, Or.inl he, hve⟩
    · exact ⟨hv, e, Or.inr he, hve⟩

private lemma edgeVerts_mono {T1 T2 : Finset E} (h : T1 ⊆ T2) :
    edgeVerts T1 ⊆ edgeVerts T2 := by
  intro v hv
  rcases Finset.mem_filter.mp hv with ⟨hvO, e, he, hve⟩
  exact Finset.mem_filter.mpr ⟨hvO, e, h he, hve⟩

private lemma edgeVerts_singleton {a b : V} (ha : a ∈ O0) (hb : b ∈ O0) :
    edgeVerts {s(a, b)} = {a, b} := by
  ext v
  simp only [edgeVerts, Finset.mem_filter, Finset.mem_singleton, exists_eq_left,
    Sym2.mem_iff, Finset.mem_insert]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro (rfl | rfl)
    · exact ⟨ha, Or.inl rfl⟩
    · exact ⟨hb, Or.inr rfl⟩

private lemma subset_cliqueEdges_iff_edgeVerts {T : Finset E} (hT : T ⊆ cliqueEdges O0)
    {Q : Finset V} (_hQO : Q ⊆ O0) :
    T ⊆ cliqueEdges Q ↔ edgeVerts T ⊆ Q := by
  constructor
  · intro hTQ v hv
    rcases Finset.mem_filter.mp hv with ⟨_, e, heT, hve⟩
    rcases mem_cliqueEdges_iff.mp (hTQ heT) with ⟨a, ha, b, hb, _, rfl⟩
    rcases Sym2.mem_iff.mp hve with rfl | rfl <;> assumption
  · intro hVQ e heT
    rcases mem_cliqueEdges_iff.mp (hT heT) with ⟨a, ha, b, hb, hab, rfl⟩
    apply sym2_mk_mem_cliqueEdges
    · exact hVQ (Finset.mem_filter.mpr ⟨ha, s(a, b), heT, Sym2.mem_mk_left a b⟩)
    · exact hVQ (Finset.mem_filter.mpr ⟨hb, s(a, b), heT, Sym2.mem_mk_right a b⟩)
    · exact hab

private lemma card_powersetCard_superset_le {U W : Finset V} (hWU : W ⊆ U) (k : ℕ) (hk : W.card ≤ k) :
    ((U.powersetCard k).filter (fun Q => W ⊆ Q)).card = (U.card - W.card).choose (k - W.card) := by
  have hbij : ((U.powersetCard k).filter (fun Q => W ⊆ Q)) =
      ((U \ W).powersetCard (k - W.card)).image (fun X => W ∪ X) := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨hQU, hQk⟩, hWQ⟩
      refine ⟨Q \ W, ⟨Finset.sdiff_subset_sdiff hQU Finset.Subset.rfl, ?_⟩, Finset.union_sdiff_of_subset hWQ⟩
      rw [Finset.card_sdiff_of_subset hWQ, hQk]
    · rintro ⟨X, ⟨hX, hXk⟩, rfl⟩
      have hdisj : Disjoint W X := Disjoint.mono_right hX Finset.disjoint_sdiff
      refine ⟨⟨Finset.union_subset hWU (hX.trans Finset.sdiff_subset), ?_⟩, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hXk, Nat.add_sub_cancel' hk]
  rw [hbij, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_sdiff_of_subset hWU]
  intro X1 hX1 X2 hX2 hEq
  have hd1 : Disjoint W X1 := Disjoint.mono_right (Finset.mem_powersetCard.mp hX1).1 Finset.disjoint_sdiff
  have hd2 : Disjoint W X2 := Disjoint.mono_right (Finset.mem_powersetCard.mp hX2).1 Finset.disjoint_sdiff
  have := congrArg (fun S => S \ W) hEq
  simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this

private lemma card_powersetCard_superset_gt {U W : Finset V} (k : ℕ) (hk : k < W.card) :
    ((U.powersetCard k).filter (fun Q => W ⊆ Q)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro Q hQ hWQ
  have := Finset.card_le_card hWQ
  rw [(Finset.mem_powersetCard.mp hQ).2] at this
  omega

private def c5 (k : ℕ) : ℕ := if k ≤ 5 then (7 - k).choose (5 - k) else 0
private def c4 (k : ℕ) : ℕ := if k ≤ 4 then (7 - k).choose (4 - k) else 0

private lemma card_O0_powersetCard5_superset {W : Finset V} (hW : W ⊆ O0) :
    ((O0.powersetCard 5).filter (fun Q => W ⊆ Q)).card = c5 W.card := by
  unfold c5
  split_ifs with hk
  · rw [card_powersetCard_superset_le hW 5 hk, card_O0]
  · exact card_powersetCard_superset_gt 5 (by omega)

private lemma card_O0_powersetCard4_superset {W : Finset V} (hW : W ⊆ O0) :
    ((O0.powersetCard 4).filter (fun A => W ⊆ A)).card = c4 W.card := by
  unfold c4
  split_ifs with hk
  · rw [card_powersetCard_superset_le hW 4 hk, card_O0]
  · exact card_powersetCard_superset_gt 4 (by omega)

private lemma card_O0_powersetCard4_superset_mem {W : Finset V} (hW : W ⊆ O0) {v : V} (hv : v ∈ O0) :
    (((O0.powersetCard 4).filter (fun A => W ⊆ A)).filter (fun A => v ∈ A)).card =
      if v ∈ W then c4 W.card else c4 (W.card + 1) := by
  have hEq : (((O0.powersetCard 4).filter (fun A => W ⊆ A)).filter (fun A => v ∈ A)) =
      (O0.powersetCard 4).filter (fun A => insert v W ⊆ A) := by
    ext A; simp only [Finset.mem_filter, Finset.insert_subset_iff]; tauto
  rw [hEq, card_O0_powersetCard4_superset (Finset.insert_subset_iff.mpr ⟨hv, hW⟩)]
  by_cases h : v ∈ W
  · simp [h, Finset.insert_eq_of_mem h]
  · simp [h, Finset.card_insert_of_notMem h]

private lemma card_O0_powersetCard4_superset_mem2 {W : Finset V} (hW : W ⊆ O0)
    {v1 v2 : V} (hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0) (hne : v1 ≠ v2) :
    (((O0.powersetCard 4).filter (fun A => W ⊆ A)).filter (fun A => v1 ∈ A ∧ v2 ∈ A)).card =
      c4 (W.card + (if v1 ∈ W then 0 else 1) + (if v2 ∈ W then 0 else 1)) := by
  have hEq : (((O0.powersetCard 4).filter (fun A => W ⊆ A)).filter (fun A => v1 ∈ A ∧ v2 ∈ A)) =
      (O0.powersetCard 4).filter (fun A => insert v1 (insert v2 W) ⊆ A) := by
    ext A; simp only [Finset.mem_filter, Finset.insert_subset_iff]; tauto
  rw [hEq, card_O0_powersetCard4_superset
    (Finset.insert_subset_iff.mpr ⟨hv1, Finset.insert_subset_iff.mpr ⟨hv2, hW⟩⟩)]
  congr 1
  by_cases h1 : v1 ∈ W <;> by_cases h2 : v2 ∈ W
  · simp [h1, h2, Finset.insert_eq_of_mem]
  · have h1' : v1 ∈ insert v2 W := Finset.mem_insert_of_mem h1
    simp [h1, h2, Finset.insert_eq_of_mem h1', Finset.card_insert_of_notMem h2]
  · have h1' : v1 ∉ insert v2 W := by simp [h1, hne]
    simp [h1, h2, Finset.insert_eq_of_mem h2, Finset.card_insert_of_notMem h1]
  · have h1' : v1 ∉ insert v2 W := by simp [h1, hne]
    rw [Finset.card_insert_of_notMem h1', Finset.card_insert_of_notMem h2]
    simp [h1, h2]

private lemma card_cliqueEdges_le (S : Finset V) : (cliqueEdges S).card ≤ S.card.choose 2 := by
  have h : 2 * (cliqueEdges S).card ≤ S.offDiag.card := by
    have hfib : S.offDiag.card = ∑ e ∈ cliqueEdges S, (S.offDiag.filter (fun p => s(p.1, p.2) = e)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, cliqueEdges, Finset.mem_image]
        exact ⟨fun hp => ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      · intro e1 _ e2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hfib]
    calc 2 * (cliqueEdges S).card
        = ∑ _e ∈ cliqueEdges S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ cliqueEdges S, (S.offDiag.filter (fun p => s(p.1, p.2) = e)).card := by
          refine Finset.sum_le_sum (fun e he => ?_)
          rcases mem_cliqueEdges_iff.mp he with ⟨a, ha, b, hb, hab, rfl⟩
          have hsub : ({(a, b), (b, a)} : Finset (V × V)) ⊆ S.offDiag.filter (fun p => s(p.1, p.2) = s(a, b)) := by
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb, ha, hab.symm⟩, Sym2.eq_swap⟩
          have hne : (a, b) ≠ (b, a) := fun h => hab (Prod.mk.inj h).1
          calc 2 = ({(a, b), (b, a)} : Finset (V × V)).card := (Finset.card_pair hne).symm
            _ ≤ _ := Finset.card_le_card hsub
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rw [hoff] at h
  have hch : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self S.card).two_dvd]
  omega

private lemma card_edgeVerts_ge_of_card {T : Finset E} (hT : T ⊆ cliqueEdges O0) :
    (T.card ≥ 1 → (edgeVerts T).card ≥ 2) ∧
    (T.card ≥ 2 → (edgeVerts T).card ≥ 3) ∧
    (T.card ≥ 4 → (edgeVerts T).card ≥ 4) := by
  have hsub : T ⊆ cliqueEdges (edgeVerts T) :=
    (subset_cliqueEdges_iff_edgeVerts hT (Finset.filter_subset _ _)).mpr Finset.Subset.rfl
  have hle : T.card ≤ (edgeVerts T).card.choose 2 :=
    (Finset.card_le_card hsub).trans (card_cliqueEdges_le _)
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h4 => ?_⟩
  · by_contra hc; push Not at hc
    have h0 : (edgeVerts T).card.choose 2 = 0 := by interval_cases (edgeVerts T).card <;> decide
    omega
  · by_contra hc; push Not at hc
    have h0 : (edgeVerts T).card.choose 2 ≤ 1 := by interval_cases (edgeVerts T).card <;> decide
    omega
  · by_contra hc; push Not at hc
    have h0 : (edgeVerts T).card.choose 2 ≤ 3 := by interval_cases (edgeVerts T).card <;> decide
    omega

private lemma card_triangles_le_two {R1 : Finset E} (hR1 : R1 ⊆ cliqueEdges O0) (hcard : R1.card ≤ 5) :
    ((R1.powersetCard 3).filter (fun T => (edgeVerts T).card ≤ 3)).card ≤ 2 := by
  set 𝒯 := (R1.powersetCard 3).filter (fun T => (edgeVerts T).card ≤ 3)
  have hT_eq : ∀ T ∈ 𝒯, (edgeVerts T).card = 3 ∧ T = cliqueEdges (edgeVerts T) := by
    intro T hT
    have hT3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
    have hTR := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1.trans hR1
    have hle3 := (Finset.mem_filter.mp hT).2
    have hge3 := (card_edgeVerts_ge_of_card hTR).2.1 (by omega)
    have hc3 : (edgeVerts T).card = 3 := by omega
    have hsub : T ⊆ cliqueEdges (edgeVerts T) :=
      (subset_cliqueEdges_iff_edgeVerts hTR (Finset.filter_subset _ _)).mpr Finset.Subset.rfl
    have hcle : (cliqueEdges (edgeVerts T)).card ≤ 3 := by
      have := card_cliqueEdges_le (edgeVerts T); rw [hc3] at this; simpa using this
    exact ⟨hc3, Finset.eq_of_subset_of_card_le hsub (by omega)⟩
  have hinter_le1 : ∀ T1 ∈ 𝒯, ∀ T2 ∈ 𝒯, T1 ≠ T2 → (T1 ∩ T2).card ≤ 1 := by
    intro T1 h1 T2 h2 hne
    by_contra hgt; push Not at hgt
    have hTR1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1.trans hR1
    have hge3 := (card_edgeVerts_ge_of_card (Finset.inter_subset_left.trans hTR1)).2.1 hgt
    have hsub1 : edgeVerts (T1 ∩ T2) ⊆ edgeVerts T1 := edgeVerts_mono Finset.inter_subset_left
    have hsub2 : edgeVerts (T1 ∩ T2) ⊆ edgeVerts T2 := edgeVerts_mono Finset.inter_subset_right
    have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [(hT_eq T1 h1).1]; exact hge3)
    have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [(hT_eq T2 h2).1]; exact hge3)
    exact hne ((hT_eq T1 h1).2.trans (by rw [← heq1, heq2, ← (hT_eq T2 h2).2]))
  by_contra hgt2; push Not at hgt2
  rcases Finset.exists_subset_card_eq hgt2 with ⟨𝒯3, h𝒯3sub, h𝒯3card⟩
  rcases Finset.card_eq_three.mp h𝒯3card with ⟨T1, T2, T3, h12, h13, h23, rfl⟩
  have h1 : T1 ∈ 𝒯 := h𝒯3sub (by simp)
  have h2 : T2 ∈ 𝒯 := h𝒯3sub (by simp)
  have h3 : T3 ∈ 𝒯 := h𝒯3sub (by simp)
  have hc1 : T1.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
  have hc2 : T2.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
  have hc3 : T3.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h3).1).2
  have h12i := hinter_le1 T1 h1 T2 h2 h12
  have h13i := hinter_le1 T1 h1 T3 h3 h13
  have h23i := hinter_le1 T2 h2 T3 h3 h23
  have hu12 : (T1 ∪ T2).card ≥ 5 := by
    have := Finset.card_union_add_card_inter T1 T2; omega
  have hu123_inter : ((T1 ∪ T2) ∩ T3).card ≤ 2 := by
    rw [Finset.union_inter_distrib_right]
    exact (Finset.card_union_le _ _).trans (by omega)
  have hu123 : (T1 ∪ T2 ∪ T3).card ≥ 6 := by
    have := Finset.card_union_add_card_inter (T1 ∪ T2) T3; omega
  have hsubR : T1 ∪ T2 ∪ T3 ⊆ R1 :=
    Finset.union_subset (Finset.union_subset
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).1)
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h3).1).1
  have := Finset.card_le_card hsubR
  omega

/-! ### Universal subset expansion for `pot5 F (cliqueEdges S0) P` -/

private noncomputable def mP (F : Finset E) (P : Finset (E × E)) (A : Finset V) : ℕ :=
  ∑ s ∈ S0.filter (fun s => ∀ p ∈ P, ¬ (p.1 ∈ cliqueEdges (insert s A) ∧ p.2 ∈ cliqueEdges (insert s A))),
    2 ^ ((A.image (fun v => s(s, v))) \ (F \ pairEdges P)).card

private lemma cliqueEdges_insert_disjoint {s : V} {A : Finset V} (hs : s ∈ S0) (hA : A ⊆ O0) :
    cliqueEdges (insert s A) = cliqueEdges A ∪ A.image (fun v => s(s, v)) ∧
    Disjoint (cliqueEdges A) (A.image (fun v => s(s, v))) := by
  constructor
  · ext e
    simp only [Finset.mem_union, Finset.mem_image, mem_cliqueEdges_iff, Finset.mem_insert]
    constructor
    · rintro ⟨a, ha, b, hb, hab, rfl⟩
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact Or.inr ⟨b, hb, rfl⟩
      · exact Or.inr ⟨a, ha, Sym2.eq_swap⟩
      · exact Or.inl ⟨a, ha, b, hb, hab, rfl⟩
    · rintro (⟨a, ha, b, hb, hab, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨a, Or.inr ha, b, Or.inr hb, hab, rfl⟩
      · have hsv : s ≠ v := fun h => Finset.disjoint_left.mp disjoint_S0_O0 hs (h ▸ hA hv)
        exact ⟨s, Or.inl rfl, v, Or.inr hv, hsv, rfl⟩
  · rw [Finset.disjoint_left]
    intro e heA heImg
    rcases Finset.mem_image.mp heImg with ⟨v, _, rfl⟩
    exact cross_edge_not_mem_cliqueEdges_O0 hs (cliqueEdges_subset_of_subset hA heA)

private lemma cliqueEdges_sdiff_eq_inter_RO {F : Finset E} {P : Finset (E × E)}
    (hP_disj : Disjoint (pairEdges P) (cliqueEdges O0))
    {Q : Finset V} (hQ : Q ⊆ O0) :
    cliqueEdges Q \ (F \ pairEdges P) =
      cliqueEdges Q ∩ ((K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0) := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨heQ, hnot⟩
    have heO : e ∈ cliqueEdges O0 := cliqueEdges_subset_of_subset hQ heQ
    have heK : e ∈ K11 := cliqueEdges_subset_K11 O0 heO
    have heS : e ∉ cliqueEdges S0 := Finset.disjoint_right.mp disjoint_cliqueEdges_S0_O0 heO
    have heP : e ∉ pairEdges P := Finset.disjoint_right.mp hP_disj heO
    have heF : e ∉ F := fun hf => hnot ⟨hf, heP⟩
    exact ⟨heQ, ⟨heK, fun h => h.elim heF heS⟩, heO⟩
  · rintro ⟨heQ, ⟨_, hnot⟩, _⟩
    exact ⟨heQ, fun ⟨hf, _⟩ => hnot (Or.inl hf)⟩

private lemma two_pow_inter_eq_card_powerset {R_O : Finset E} (hRO : R_O ⊆ cliqueEdges O0)
    {Q : Finset V} (hQ : Q ⊆ O0) :
    2 ^ (cliqueEdges Q ∩ R_O).card =
      (R_O.powerset.filter (fun T => edgeVerts T ⊆ Q)).card := by
  rw [← Finset.card_powerset]
  congr 1
  ext T
  simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
  constructor
  · rintro ⟨hTQ, hTRO⟩
    exact ⟨hTRO, (subset_cliqueEdges_iff_edgeVerts (hTRO.trans hRO) hQ).mp hTQ⟩
  · rintro ⟨hTRO, hVQ⟩
    exact ⟨(subset_cliqueEdges_iff_edgeVerts (hTRO.trans hRO) hQ).mpr hVQ, hTRO⟩

private lemma pot5_expansion {F : Finset E} {P : Finset (E × E)}
    (hP_disj : Disjoint (pairEdges P) (cliqueEdges O0))
    (hP_no_O : ∀ Q ∈ O0.powersetCard 5, ∀ p ∈ P, ¬ (p.1 ∈ cliqueEdges Q ∧ p.2 ∈ cliqueEdges Q)) :
    let R_O := (K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0
    pot5 F (cliqueEdges S0) P =
      ∑ T ∈ R_O.powerset,
        (((O0.powersetCard 5).filter (fun Q => edgeVerts T ⊆ Q)).card +
         ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A), mP F P A) := by
  intro R_O
  have hRO : R_O ⊆ cliqueEdges O0 := Finset.inter_subset_right
  set 𝒬 := ((Finset.univ : Finset V).powersetCard 5).filter (fun Q => alive (cliqueEdges S0) P Q)
  set 𝒬0 := O0.powersetCard 5
  set 𝒬1 := 𝒬.filter (fun Q => ¬ Q ⊆ O0)
  have h𝒬0_sub : 𝒬0 ⊆ 𝒬 := by
    intro Q hQ
    have hQO := (Finset.mem_powersetCard.mp hQ).1
    have hQ5 := (Finset.mem_powersetCard.mp hQ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ5⟩, ?_, hP_no_O Q hQ⟩
    intro e heQ heS
    exact Finset.disjoint_left.mp disjoint_cliqueEdges_S0_O0 heS (cliqueEdges_subset_of_subset hQO heQ)
  have h𝒬_split : 𝒬 = 𝒬0 ∪ 𝒬1 := by
    ext Q
    simp only [Finset.mem_union, 𝒬1, Finset.mem_filter]
    constructor
    · intro hQ
      by_cases hQO : Q ⊆ O0
      · exact Or.inl (Finset.mem_powersetCard.mpr ⟨hQO, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2⟩)
      · exact Or.inr ⟨hQ, hQO⟩
    · rintro (hQ | ⟨hQ, _⟩)
      · exact h𝒬0_sub hQ
      · exact hQ
  have h𝒬_disj : Disjoint 𝒬0 𝒬1 := by
    rw [Finset.disjoint_left]
    intro Q h0 h1
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_powersetCard.mp h0).1
  -- Rewrite pot5 as sum over 𝒬0 plus sum over 𝒬1
  unfold pot5
  change ∑ Q ∈ 𝒬, 2 ^ (cliqueEdges Q \ (F \ pairEdges P)).card = _
  rw [h𝒬_split, Finset.sum_union h𝒬_disj]
  -- Part 1: sum over 𝒬0 = O0.powersetCard 5
  have hpart0 :
      ∑ Q ∈ 𝒬0, 2 ^ (cliqueEdges Q \ (F \ pairEdges P)).card =
        ∑ T ∈ R_O.powerset, ((O0.powersetCard 5).filter (fun Q => edgeVerts T ⊆ Q)).card := by
    calc ∑ Q ∈ 𝒬0, 2 ^ (cliqueEdges Q \ (F \ pairEdges P)).card
        = ∑ Q ∈ 𝒬0, (R_O.powerset.filter (fun T => edgeVerts T ⊆ Q)).card := by
            refine Finset.sum_congr rfl (fun Q hQ => ?_)
            have hQO := (Finset.mem_powersetCard.mp hQ).1
            rw [cliqueEdges_sdiff_eq_inter_RO hP_disj hQO, two_pow_inter_eq_card_powerset hRO hQO]
      _ = ∑ Q ∈ 𝒬0, ∑ T ∈ R_O.powerset, if edgeVerts T ⊆ Q then 1 else 0 := by
            refine Finset.sum_congr rfl (fun Q _ => ?_)
            rw [Finset.card_filter]
      _ = ∑ T ∈ R_O.powerset, ∑ Q ∈ 𝒬0, if edgeVerts T ⊆ Q then 1 else 0 := Finset.sum_comm
      _ = ∑ T ∈ R_O.powerset, ((O0.powersetCard 5).filter (fun Q => edgeVerts T ⊆ Q)).card := by
            refine Finset.sum_congr rfl (fun T _ => ?_)
            rw [← Finset.card_filter]
  -- Part 2: sum over 𝒬1 equals sum over (A ∈ O0.powersetCard 4, s ∈ S0 surviving)
  set pairs := (O0.powersetCard 4 ×ˢ S0).filter
    (fun p => ∀ q ∈ P, ¬ (q.1 ∈ cliqueEdges (insert p.2 p.1) ∧ q.2 ∈ cliqueEdges (insert p.2 p.1)))
  have h𝒬1_bij : 𝒬1 = pairs.image (fun p => insert p.2 p.1) := by
    ext Q
    simp only [𝒬1, 𝒬, pairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image,
      Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨⟨_, hQ5⟩, halive⟩, hnotO⟩
      have hex : ∃ s ∈ Q, s ∈ S0 := by
        by_contra h; push Not at h
        apply hnotO; intro v hv
        rcases mem_S0_or_O0 v with hvS | hvO
        · exact absurd hvS (h v hv)
        · exact hvO
      rcases hex with ⟨s, hsQ, hsS⟩
      have huniq : ∀ x ∈ Q, x ∈ S0 → x = s := by
        intro x hxQ hxS
        by_contra hne
        exact halive.1 s(x, s) (sym2_mk_mem_cliqueEdges hxQ hsQ hne)
          (sym2_mk_mem_cliqueEdges hxS hsS hne)
      have hA_sub : Q.erase s ⊆ O0 := by
        intro v hv
        rcases mem_S0_or_O0 v with hvS | hvO
        · exact absurd (huniq v (Finset.mem_of_mem_erase hv) hvS) (Finset.ne_of_mem_erase hv)
        · exact hvO
      have hA_card : (Q.erase s).card = 4 := by
        rw [Finset.card_erase_of_mem hsQ, hQ5]
      refine ⟨Q.erase s, s, ⟨⟨⟨hA_sub, hA_card⟩, hsS⟩, ?_⟩, Finset.insert_erase hsQ⟩
      rw [Finset.insert_erase hsQ]; exact halive.2
    · rintro ⟨A, s, ⟨⟨⟨hAO, hA4⟩, hsS⟩, hP⟩, rfl⟩
      have hsnotA : s ∉ A := fun h => Finset.disjoint_left.mp disjoint_S0_O0 hsS (hAO h)
      refine ⟨⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hsnotA, hA4]⟩, ?_, hP⟩, ?_⟩
      · intro e heQ heS
        rcases (cliqueEdges_insert_disjoint hsS hAO).1 ▸ heQ with h1
        rcases Finset.mem_union.mp h1 with heA | heImg
        · exact Finset.disjoint_left.mp disjoint_cliqueEdges_S0_O0 heS (cliqueEdges_subset_of_subset hAO heA)
        · rcases Finset.mem_image.mp heImg with ⟨v, hvA, rfl⟩
          exact cross_edge_not_mem_cliqueEdges_S0 (hAO hvA) heS
      · intro hsub
        exact Finset.disjoint_left.mp disjoint_S0_O0 hsS (hsub (Finset.mem_insert_self s A))
  have h𝒬1_inj : Set.InjOn (fun p : Finset V × V => insert p.2 p.1) (pairs : Set (Finset V × V)) := by
    rintro ⟨A1, s1⟩ h1 ⟨A2, s2⟩ h2 hEq
    have h1' := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1)
    have h2' := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1)
    have hA1O := (Finset.mem_powersetCard.mp h1'.1).1
    have hA2O := (Finset.mem_powersetCard.mp h2'.1).1
    have hs1S := h1'.2
    have hs2S := h2'.2
    have hs1_in : s1 ∈ insert s2 A2 := by dsimp only at hEq; exact hEq ▸ Finset.mem_insert_self s1 A1
    have hsEq : s1 = s2 := by
      rcases Finset.mem_insert.mp hs1_in with h | h
      · exact h
      · exact absurd (hA2O h) (Finset.disjoint_left.mp disjoint_S0_O0 hs1S)
    subst hsEq
    have hsnotA1 : s1 ∉ A1 := fun h => Finset.disjoint_left.mp disjoint_S0_O0 hs1S (hA1O h)
    have hsnotA2 : s1 ∉ A2 := fun h => Finset.disjoint_left.mp disjoint_S0_O0 hs1S (hA2O h)
    have hAEq : A1 = A2 := by
      have := congrArg (fun X => X.erase s1) hEq
      simpa [Finset.erase_insert hsnotA1, Finset.erase_insert hsnotA2] using this
    exact Prod.ext hAEq rfl
  have hpart1 :
      ∑ Q ∈ 𝒬1, 2 ^ (cliqueEdges Q \ (F \ pairEdges P)).card =
        ∑ T ∈ R_O.powerset, ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A), mP F P A := by
    rw [h𝒬1_bij, Finset.sum_image h𝒬1_inj]
    have hterm : ∀ p ∈ pairs,
        2 ^ (cliqueEdges (insert p.2 p.1) \ (F \ pairEdges P)).card =
          2 ^ (cliqueEdges p.1 ∩ R_O).card * 2 ^ ((p.1.image (fun v => s(p.2, v))) \ (F \ pairEdges P)).card := by
      rintro ⟨A, s⟩ hp
      have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hAO := (Finset.mem_powersetCard.mp hp'.1).1
      have hsS := hp'.2
      rcases cliqueEdges_insert_disjoint hsS hAO with ⟨hu, hd⟩
      rw [hu, Finset.union_sdiff_distrib,
        Finset.card_union_of_disjoint (hd.mono Finset.sdiff_subset Finset.sdiff_subset),
        pow_add, cliqueEdges_sdiff_eq_inter_RO hP_disj hAO]
    rw [Finset.sum_congr rfl hterm]
    -- Convert sum over `pairs` to double sum over `A ∈ O0.powersetCard 4` and `s ∈ S0.filter ...`
    have hprod :
        ∑ p ∈ pairs,
            2 ^ (cliqueEdges p.1 ∩ R_O).card * 2 ^ ((p.1.image (fun v => s(p.2, v))) \ (F \ pairEdges P)).card =
          ∑ A ∈ O0.powersetCard 4, 2 ^ (cliqueEdges A ∩ R_O).card * mP F P A := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      unfold mP
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [hprod]
    calc ∑ A ∈ O0.powersetCard 4, 2 ^ (cliqueEdges A ∩ R_O).card * mP F P A
        = ∑ A ∈ O0.powersetCard 4,
            (R_O.powerset.filter (fun T => edgeVerts T ⊆ A)).card * mP F P A := by
            refine Finset.sum_congr rfl (fun A hA => ?_)
            rw [two_pow_inter_eq_card_powerset hRO (Finset.mem_powersetCard.mp hA).1]
      _ = ∑ A ∈ O0.powersetCard 4, ∑ T ∈ R_O.powerset, if edgeVerts T ⊆ A then mP F P A else 0 := by
            refine Finset.sum_congr rfl (fun A _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ T ∈ R_O.powerset, ∑ A ∈ O0.powersetCard 4, if edgeVerts T ⊆ A then mP F P A else 0 :=
            Finset.sum_comm
      _ = ∑ T ∈ R_O.powerset, ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A), mP F P A := by
            refine Finset.sum_congr rfl (fun T _ => ?_)
            rw [Finset.sum_filter]
  rw [hpart0, hpart1, ← Finset.sum_add_distrib]

/-! ### Helper for `mP F ∅ A` in terms of `R_C` -/

private lemma card_cross_sdiff_F {F : Finset E} {s : V} (hs : s ∈ S0) {A : Finset V} (hA : A ⊆ O0) :
    ((A.image (fun v => s(s, v))) \ F).card =
      (A.filter (fun v => s(s, v) ∈ (K11 \ (F ∪ cliqueEdges S0)) \ cliqueEdges O0)).card := by
  have hbij : (A.image (fun v => s(s, v))) \ F =
      (A.filter (fun v => s(s, v) ∈ (K11 \ (F ∪ cliqueEdges S0)) \ cliqueEdges O0)).image
        (fun v => s(s, v)) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨⟨v, hvA, rfl⟩, hnotF⟩
      exact ⟨v, ⟨hvA, ⟨⟨cross_edge_mem_K11 hs (hA hvA),
        fun h => h.elim hnotF (cross_edge_not_mem_cliqueEdges_S0 (hA hvA))⟩,
        cross_edge_not_mem_cliqueEdges_O0 hs⟩⟩, rfl⟩
    · rintro ⟨v, ⟨hvA, ⟨⟨_, hnot⟩, _⟩⟩, rfl⟩
      exact ⟨⟨v, hvA, rfl⟩, fun hf => hnot (Or.inl hf)⟩
  rw [hbij, Finset.card_image_of_injOn]
  intro v1 hv1 v2 hv2 hEq
  exact ((cross_edge_eq_iff hs hs (hA (Finset.mem_filter.mp hv1).1)
    (hA (Finset.mem_filter.mp hv2).1)).mp hEq).2

/-! ### Case B1: `R_C = {s(s1, v0), s(s2, v0)}` with `s1 ≠ s2` -/

private def wB1 : Bool → ℕ → ℕ
  | true, 0 => 135
  | true, 1 => 70
  | true, 2 => 30
  | true, 3 => 9
  | true, 4 => 1
  | true, _ => 0
  | false, 0 => 201
  | false, 1 => 115
  | false, 2 => 58
  | false, 3 => 24
  | false, 4 => 7
  | false, 5 => 1
  | false, _ => 0

private lemma wB1_mono_true {a b : ℕ} (h : a ≤ b) : wB1 true b ≤ wB1 true a := by
  by_cases ha : a ≤ 5 <;> by_cases hb : b ≤ 5
  · interval_cases a <;> interval_cases b <;> first | omega | decide
  · have : wB1 true b = 0 := by cases b with | zero => omega | succ b' => match b' with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl
    omega
  · omega
  · have : wB1 true b = 0 := by cases b with | zero => omega | succ b' => match b' with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl
    omega

private lemma wB1_mono_false {a b : ℕ} (h : a ≤ b) : wB1 false b ≤ wB1 false a := by
  by_cases ha : a ≤ 6 <;> by_cases hb : b ≤ 6
  · interval_cases a <;> interval_cases b <;> first | omega | decide
  · have : wB1 false b = 0 := by cases b with | zero => omega | succ b' => match b' with | 0 | 1 | 2 | 3 | 4 | 5 => omega | _ + 6 => rfl
    omega
  · omega
  · have : wB1 false b = 0 := by cases b with | zero => omega | succ b' => match b' with | 0 | 1 | 2 | 3 | 4 | 5 => omega | _ + 6 => rfl
    omega

private lemma mP_case_B1 {F : Finset E} {s1 s2 v0 : V}
    (hs1 : s1 ∈ S0) (hs2 : s2 ∈ S0) (hs12 : s1 ≠ s2) (hv0 : v0 ∈ O0)
    (hRC : (K11 \ (F ∪ cliqueEdges S0)) \ cliqueEdges O0 = {s(s1, v0), s(s2, v0)})
    {A : Finset V} (hA : A ⊆ O0) :
    mP F ∅ A = 4 + if v0 ∈ A then 2 else 0 := by
  unfold mP
  have hfilt : S0.filter (fun s => ∀ p ∈ (∅ : Finset (E × E)),
      ¬ (p.1 ∈ cliqueEdges (insert s A) ∧ p.2 ∈ cliqueEdges (insert s A))) = S0 := by
    simp
  rw [hfilt]
  have hterm : ∀ s ∈ S0,
      2 ^ ((A.image (fun v => s(s, v))) \ (F \ pairEdges ∅)).card =
        if (s = s1 ∨ s = s2) ∧ v0 ∈ A then 2 else 1 := by
    intro s hs
    have hpe : pairEdges ∅ = ∅ := by simp [pairEdges]
    rw [hpe, Finset.sdiff_empty, card_cross_sdiff_F hs hA, hRC]
    have hset : A.filter (fun v => s(s, v) ∈ ({s(s1, v0), s(s2, v0)} : Finset E)) =
        if (s = s1 ∨ s = s2) ∧ v0 ∈ A then {v0} else ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      split_ifs with hc
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hvA, h | h⟩
          · exact ((cross_edge_eq_iff hs hs1 (hA hvA) hv0).mp h).2
          · exact ((cross_edge_eq_iff hs hs2 (hA hvA) hv0).mp h).2
        · rintro rfl
          refine ⟨hc.2, ?_⟩
          rcases hc.1 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨hvA, h | h⟩
        · rcases (cross_edge_eq_iff hs hs1 (hA hvA) hv0).mp h with ⟨rfl, rfl⟩
          exact hc ⟨Or.inl rfl, hvA⟩
        · rcases (cross_edge_eq_iff hs hs2 (hA hvA) hv0).mp h with ⟨rfl, rfl⟩
          exact hc ⟨Or.inr rfl, hvA⟩
    rw [hset]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  have hpair : ({s1, s2} : Finset V) ⊆ S0 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  by_cases hv : v0 ∈ A
  · simp only [hv, and_true, ite_true]
    have hsplit : ∑ s ∈ S0, (if s = s1 ∨ s = s2 then 2 else 1) =
        ∑ _s ∈ ({s1, s2} : Finset V), 2 + ∑ _s ∈ S0 \ {s1, s2}, 1 := by
      rw [← Finset.sum_filter_add_sum_filter_not S0 (fun s => s = s1 ∨ s = s2)]
      congr 1
      · have hflt : S0.filter (fun s => s = s1 ∨ s = s2) = {s1, s2} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (rfl | rfl) <;> [exact ⟨hs1, Or.inl rfl⟩; exact ⟨hs2, Or.inr rfl⟩]
        rw [hflt]
        refine Finset.sum_congr rfl (fun s hs => ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        simp [hs]
      · have hflt : S0.filter (fun s => ¬ (s = s1 ∨ s = s2)) = S0 \ {s1, s2} := by
          ext s; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        rw [hflt]
        refine Finset.sum_congr rfl (fun s hs => ?_)
        have hnot : ¬ (s = s1 ∨ s = s2) := by
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
          exact fun h => h.elim hs.2.1 hs.2.2
        simp [hnot]
    rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      Finset.card_sdiff_of_subset hpair, Finset.card_pair hs12, card_S0]
  · simp [hv, card_S0]

private lemma weight_B1 {v0 : V} (hv0 : v0 ∈ O0) {W : Finset V} (hW : W ⊆ O0) :
    ((O0.powersetCard 5).filter (fun Q => W ⊆ Q)).card +
      ∑ A ∈ (O0.powersetCard 4).filter (fun A => W ⊆ A), (4 + if v0 ∈ A then 2 else 0) =
      if v0 ∈ W then wB1 true (W.card - 1) else wB1 false W.card := by
  rw [card_O0_powersetCard5_superset hW, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
    card_O0_powersetCard4_superset hW, card_O0_powersetCard4_superset_mem hW hv0]
  have hle7 : W.card ≤ 7 := by rw [← card_O0]; exact Finset.card_le_card hW
  by_cases hv : v0 ∈ W
  · have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨v0, hv⟩
    simp only [hv, ite_true]
    interval_cases hk : W.card <;> decide
  · simp only [hv, ite_false]
    interval_cases hk : W.card <;> decide

private def innerB1 (d0 w1 m : ℕ) : ℕ :=
  wB1 false w1 + (2 ^ m - 1) * wB1 true w1 +
    2 ^ m * ∑ s ∈ Finset.range (d0 - m), ((d0 - m).choose (s + 1)) * wB1 true (w1 + s + 1)

private lemma innerB1_mono_m {d0 w1 m1 m2 : ℕ} (hd0 : d0 ≤ 5) (hw1 : w1 ≤ 7)
    (hm : m1 ≤ m2) (hm2 : m2 ≤ d0) :
    innerB1 d0 w1 m1 ≤ innerB1 d0 w1 m2 := by
  have hm1 : m1 ≤ 5 := by omega
  have hm2' : m2 ≤ 5 := by omega
  interval_cases d0 <;> interval_cases w1 <;> interval_cases m1 <;> interval_cases m2 <;>
    first | omega | decide

private lemma innerB1_mono_w1 {d0 w1a w1b m : ℕ} (hw : w1a ≤ w1b) :
    innerB1 d0 w1b m ≤ innerB1 d0 w1a m := by
  unfold innerB1
  refine Nat.add_le_add (Nat.add_le_add (wB1_mono_false hw) (Nat.mul_le_mul_left _ (wB1_mono_true hw))) ?_
  refine Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun s _ => ?_))
  exact Nat.mul_le_mul_left _ (wB1_mono_true (by omega))

private lemma sum_T0_le_innerB1 {v0 : V} (hv0 : v0 ∈ O0)
    {R0 R1 : Finset E} (hR0 : R0 ⊆ cliqueEdges O0) (_hR1 : R1 ⊆ cliqueEdges O0)
    (hR0_v0 : ∀ e ∈ R0, v0 ∈ e) (hR1_v0 : ∀ e ∈ R1, v0 ∉ e)
    (hR0_le5 : R0.card ≤ 5)
    {T1 : Finset E} (hT1 : T1 ⊆ R1) :
    ∑ T0 ∈ R0.powerset,
      (if v0 ∈ edgeVerts (T0 ∪ T1) then wB1 true ((edgeVerts (T0 ∪ T1)).card - 1)
       else wB1 false (edgeVerts (T0 ∪ T1)).card) ≤
      innerB1 R0.card (edgeVerts T1).card
        (min R0.card (edgeVerts T1).card) := by
  set W1 := edgeVerts T1
  have hW1_le7 : W1.card ≤ 7 := by rw [← card_O0]; exact Finset.card_le_card (edgeVerts_subset_O0 T1)
  have hv0_not_W1 : v0 ∉ W1 := by
    intro h
    rcases Finset.mem_filter.mp h with ⟨_, e, heT1, hv0e⟩
    exact hR1_v0 e (hT1 heT1) hv0e
  -- Partition R0 into R0_in (edges whose other endpoint is in W1) and R0_out (other endpoint not in W1)
  set R0_in := R0.filter (fun e => ∃ u ∈ W1, u ∈ e)
  set R0_out := R0.filter (fun e => ¬ ∃ u ∈ W1, u ∈ e)
  have hdisj_io : Disjoint R0_in R0_out := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion_io : R0_in ∪ R0_out = R0 := filter_union_filter_not _ _
  have hcard_io : R0_in.card + R0_out.card = R0.card := by
    rw [← Finset.card_union_of_disjoint hdisj_io, hunion_io]
  have hR0_in_le_W1 : R0_in.card ≤ W1.card := by
    have hsub : R0_in ⊆ W1.image (fun u => s(v0, u)) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heR0, u, huW1, hue⟩
      have hv0e := hR0_v0 e heR0
      rcases mem_cliqueEdges_iff.mp (hR0 heR0) with ⟨a, _, b, _, _, rfl⟩
      rcases Sym2.mem_iff.mp hv0e with ha | hb <;> rcases Sym2.mem_iff.mp hue with hu1 | hu2
      · exact absurd (hu1.trans ha.symm ▸ huW1) hv0_not_W1
      · exact Finset.mem_image.mpr ⟨u, huW1, by rw [ha, hu2]⟩
      · exact Finset.mem_image.mpr ⟨u, huW1, by rw [hb, hu1, Sym2.eq_swap]⟩
      · exact absurd (hu2.trans hb.symm ▸ huW1) hv0_not_W1
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hm_le : R0_in.card ≤ min R0.card W1.card := le_min (by omega) hR0_in_le_W1
  -- Helper: any Tin ⊆ R0_in has (edgeVerts Tin).erase v0 ⊆ W1
  have hTin_sub_W1 : ∀ Tin ⊆ R0_in, (edgeVerts Tin).erase v0 ⊆ W1 := by
    intro Tin hTin x hx
    rcases Finset.mem_erase.mp hx with ⟨hxv0, hxEV⟩
    rcases Finset.mem_filter.mp hxEV with ⟨_, e, heTin, hxe⟩
    rcases Finset.mem_filter.mp (hTin heTin) with ⟨heR0, u, huW1, hue⟩
    have hv0e := hR0_v0 e heR0
    rcases mem_cliqueEdges_iff.mp (hR0 heR0) with ⟨a, _, b, _, _, rfl⟩
    rcases Sym2.mem_iff.mp hv0e with ha | hb <;> rcases Sym2.mem_iff.mp hue with hu1 | hu2 <;>
      rcases Sym2.mem_iff.mp hxe with hx1 | hx2
    · exact absurd (hx1.trans ha.symm) hxv0
    · exact absurd (hu1.trans ha.symm ▸ huW1) hv0_not_W1
    · exact absurd (hx1.trans ha.symm) hxv0
    · exact (hx2.trans hu2.symm) ▸ huW1
    · exact (hx1.trans hu1.symm) ▸ huW1
    · exact absurd (hx2.trans hb.symm) hxv0
    · exact absurd (hu2.trans hb.symm ▸ huW1) hv0_not_W1
    · exact absurd (hx2.trans hb.symm) hxv0
  -- Helper: any Tout ⊆ R0_out has Disjoint ((edgeVerts Tout).erase v0) W1 and card = Tout.card
  have hTout_disj : ∀ Tout ⊆ R0_out, Disjoint ((edgeVerts Tout).erase v0) W1 := by
    intro Tout hTout
    rw [Finset.disjoint_left]
    intro x hx hxW1
    rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase hx) with ⟨_, e, heTout, hxe⟩
    exact (Finset.mem_filter.mp (hTout heTout)).2 ⟨x, hxW1, hxe⟩
  have hTout_card : ∀ Tout ⊆ R0_out, ((edgeVerts Tout).erase v0).card = Tout.card := by
    intro Tout hTout
    have hToutR : Tout ⊆ R0 := hTout.trans (Finset.filter_subset _ _)
    have hbij : Tout = ((edgeVerts Tout).erase v0).image (fun u => s(v0, u)) := by
      ext e
      simp only [Finset.mem_image, Finset.mem_erase, edgeVerts, Finset.mem_filter]
      constructor
      · intro he
        rcases mem_cliqueEdges_iff.mp (hR0 (hToutR he)) with ⟨a, ha, b, hb, hab, rfl⟩
        rcases Sym2.mem_iff.mp (hR0_v0 s(a, b) (hToutR he)) with hv0a | hv0b
        · subst hv0a; exact ⟨b, ⟨hab.symm, hb, s(v0, b), he, Sym2.mem_mk_right v0 b⟩, rfl⟩
        · subst hv0b; exact ⟨a, ⟨hab, ha, s(a, v0), he, Sym2.mem_mk_left a v0⟩, Sym2.eq_swap⟩
      · rintro ⟨u, ⟨huv, _, e', he', hue'⟩, rfl⟩
        have hv0e' := hR0_v0 e' (hToutR he')
        rcases mem_cliqueEdges_iff.mp (hR0 (hToutR he')) with ⟨a, _, b, _, _, he'eq⟩
        subst he'eq
        rcases Sym2.mem_iff.mp hv0e' with ha | hb <;>
          rcases Sym2.mem_iff.mp hue' with hu1 | hu2
        · exact absurd (hu1.trans ha.symm) huv
        · rw [ha, hu2]; exact he'
        · rw [hb, hu1, Sym2.eq_swap]; exact he'
        · exact absurd (hu2.trans hb.symm) huv
    conv_rhs => rw [hbij]
    rw [Finset.card_image_of_injOn]
    intro u1 _ u2 _ hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  -- Rewrite sum over R0.powerset as double sum over Tout ∈ R0_out.powerset, Tin ∈ R0_in.powerset
  have hpow_bij : R0.powerset = (R0_out.powerset ×ˢ R0_in.powerset).image (fun p => p.2 ∪ p.1) := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hT
      refine ⟨T ∩ R0_out, T ∩ R0_in, ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
      rw [← Finset.inter_union_distrib_left, hunion_io, Finset.inter_eq_left.mpr hT]
    · rintro ⟨Tout, Tin, ⟨ho, hi⟩, rfl⟩
      rw [← hunion_io]; exact Finset.union_subset_union hi ho
  have hpow_inj : Set.InjOn (fun p : Finset E × Finset E => p.2 ∪ p.1)
      ((R0_out.powerset ×ˢ R0_in.powerset : Finset (Finset E × Finset E)) : Set (Finset E × Finset E)) := by
    rintro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 hEq
    have hA1 : A1 ⊆ R0_out := Finset.mem_powerset.mp (Finset.mem_product.mp h1).1
    have hB1 : B1 ⊆ R0_in := Finset.mem_powerset.mp (Finset.mem_product.mp h1).2
    have hA2 : A2 ⊆ R0_out := Finset.mem_powerset.mp (Finset.mem_product.mp h2).1
    have hB2 : B2 ⊆ R0_in := Finset.mem_powerset.mp (Finset.mem_product.mp h2).2
    have h1' : B1 = B2 := by
      have := congrArg (fun X => X ∩ R0_in) hEq
      simp only [Finset.union_inter_distrib_right,
        Finset.inter_eq_left.mpr hB1, Finset.inter_eq_left.mpr hB2,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_io.symm.mono_left hA1),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_io.symm.mono_left hA2),
        Finset.union_empty] at this
      exact this
    have h2' : A1 = A2 := by
      have := congrArg (fun X => X ∩ R0_out) hEq
      simp only [Finset.union_inter_distrib_right,
        Finset.inter_eq_left.mpr hA1, Finset.inter_eq_left.mpr hA2,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_io.mono_left hB1),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_io.mono_left hB2),
        Finset.empty_union] at this
      exact this
    exact Prod.ext h2' h1'
  have hexact :
      ∑ T0 ∈ R0.powerset,
        (if v0 ∈ edgeVerts (T0 ∪ T1) then wB1 true ((edgeVerts (T0 ∪ T1)).card - 1)
         else wB1 false (edgeVerts (T0 ∪ T1)).card) =
      innerB1 R0.card W1.card R0_in.card := by
    rw [hpow_bij, Finset.sum_image hpow_inj, Finset.sum_product]
    have hempty_out : (∅ : Finset E) ∈ R0_out.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    have hempty_in : (∅ : Finset E) ∈ R0_in.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [← Finset.add_sum_erase _ _ hempty_out]
    -- Term for Tout = ∅
    have hTout_empty :
        ∑ Tin ∈ R0_in.powerset,
          (if v0 ∈ edgeVerts (Tin ∪ ∅ ∪ T1) then wB1 true ((edgeVerts (Tin ∪ ∅ ∪ T1)).card - 1)
           else wB1 false (edgeVerts (Tin ∪ ∅ ∪ T1)).card) =
        wB1 false W1.card + (2 ^ R0_in.card - 1) * wB1 true W1.card := by
      rw [← Finset.add_sum_erase _ _ hempty_in]
      congr 1
      · simp [W1, hv0_not_W1]
      · have hterm : ∀ Tin ∈ R0_in.powerset.erase ∅,
            (if v0 ∈ edgeVerts (Tin ∪ ∅ ∪ T1) then wB1 true ((edgeVerts (Tin ∪ ∅ ∪ T1)).card - 1)
             else wB1 false (edgeVerts (Tin ∪ ∅ ∪ T1)).card) = wB1 true W1.card := by
          intro Tin hTin
          have hTin_sub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hTin)
          rcases Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hTin) with ⟨e0, he0⟩
          have hv0_in : v0 ∈ edgeVerts (Tin ∪ ∅ ∪ T1) := by
            rw [Finset.union_empty, edgeVerts_union]
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv0, e0, he0, hR0_v0 e0 ((Finset.filter_subset _ _) (hTin_sub he0))⟩)
          have hU_erase : (edgeVerts (Tin ∪ ∅ ∪ T1)).erase v0 = W1 := by
            rw [Finset.union_empty, edgeVerts_union, Finset.erase_union_distrib,
              Finset.erase_eq_of_notMem hv0_not_W1, Finset.union_eq_right.mpr (hTin_sub_W1 Tin hTin_sub)]
          have hcard : (edgeVerts (Tin ∪ ∅ ∪ T1)).card - 1 = W1.card := by
            rw [← hU_erase, Finset.card_erase_of_mem hv0_in]
          simp only [hv0_in, ite_true, hcard]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem hempty_in, Finset.card_powerset]
    -- Term for Tout ≠ ∅
    have hTout_ne :
        ∑ Tout ∈ R0_out.powerset.erase ∅, ∑ Tin ∈ R0_in.powerset,
          (if v0 ∈ edgeVerts (Tin ∪ Tout ∪ T1) then wB1 true ((edgeVerts (Tin ∪ Tout ∪ T1)).card - 1)
           else wB1 false (edgeVerts (Tin ∪ Tout ∪ T1)).card) =
        2 ^ R0_in.card * ∑ s ∈ Finset.range (R0.card - R0_in.card),
          ((R0.card - R0_in.card).choose (s + 1)) * wB1 true (W1.card + s + 1) := by
      have hinner : ∀ Tout ∈ R0_out.powerset.erase ∅,
          ∑ Tin ∈ R0_in.powerset,
            (if v0 ∈ edgeVerts (Tin ∪ Tout ∪ T1) then wB1 true ((edgeVerts (Tin ∪ Tout ∪ T1)).card - 1)
             else wB1 false (edgeVerts (Tin ∪ Tout ∪ T1)).card) =
          2 ^ R0_in.card * wB1 true (W1.card + Tout.card) := by
        intro Tout hTout
        have hTout_sub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hTout)
        rcases Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hTout) with ⟨e0, he0⟩
        have hterm : ∀ Tin ∈ R0_in.powerset,
            (if v0 ∈ edgeVerts (Tin ∪ Tout ∪ T1) then wB1 true ((edgeVerts (Tin ∪ Tout ∪ T1)).card - 1)
             else wB1 false (edgeVerts (Tin ∪ Tout ∪ T1)).card) =
            wB1 true (W1.card + Tout.card) := by
          intro Tin hTin
          have hTin_sub := Finset.mem_powerset.mp hTin
          have hv0_in : v0 ∈ edgeVerts (Tin ∪ Tout ∪ T1) := by
            rw [edgeVerts_union, edgeVerts_union]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hv0, e0, he0, hR0_v0 e0 ((Finset.filter_subset _ _) (hTout_sub he0))⟩))
          have hU_erase : (edgeVerts (Tin ∪ Tout ∪ T1)).erase v0 = (edgeVerts Tout).erase v0 ∪ W1 := by
            rw [edgeVerts_union, edgeVerts_union, Finset.erase_union_distrib, Finset.erase_union_distrib,
              Finset.erase_eq_of_notMem hv0_not_W1]
            ext x; simp only [Finset.mem_union]
            constructor
            · rintro ((h | h) | h)
              · exact Or.inr (hTin_sub_W1 Tin hTin_sub h)
              · exact Or.inl h
              · exact Or.inr h
            · rintro (h | h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
          have hcard : (edgeVerts (Tin ∪ Tout ∪ T1)).card - 1 = W1.card + Tout.card := by
            rw [← Finset.card_erase_of_mem hv0_in, hU_erase,
              Finset.card_union_of_disjoint (hTout_disj Tout hTout_sub),
              hTout_card Tout hTout_sub, add_comm]
          simp only [hv0_in, ite_true, hcard]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powerset]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      congr 1
      have hpart : R0_out.powerset.erase ∅ =
          (Finset.range R0_out.card).biUnion (fun s => R0_out.powersetCard (s + 1)) := by
        ext Tout; simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hne, hsub⟩
          have hpos : 1 ≤ Tout.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
          have hle : Tout.card ≤ R0_out.card := Finset.card_le_card hsub
          exact ⟨Tout.card - 1, by omega, hsub, by omega⟩
        · rintro ⟨s, _, hsub, hcard⟩
          exact ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)), hsub⟩
      have hR0_out_eq : R0_out.card = R0.card - R0_in.card := by omega
      rw [hpart, Finset.sum_biUnion]
      · rw [hR0_out_eq]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        have hterm : ∀ Tout ∈ R0_out.powersetCard (s + 1),
            wB1 true (W1.card + Tout.card) = wB1 true (W1.card + s + 1) := by
          intro Tout hTout; rw [(Finset.mem_powersetCard.mp hTout).2, add_assoc]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
          Finset.card_powersetCard, hR0_out_eq]
      · intro s1 _ s2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro Tout h1 h2
        have := (Finset.mem_powersetCard.mp h1).2
        have := (Finset.mem_powersetCard.mp h2).2
        omega
    rw [hTout_empty, hTout_ne]; rfl
  rw [hexact]
  exact innerB1_mono_m hR0_le5 hW1_le7 hm_le (min_le_left _ _)

private lemma case_B1_bound {v0 : V} (hv0 : v0 ∈ O0) {R_O : Finset E}
    (hRO : R_O ⊆ cliqueEdges O0) (hRO5 : R_O.card = 5) :
    ∑ T ∈ R_O.powerset,
      (if v0 ∈ edgeVerts T then wB1 true ((edgeVerts T).card - 1)
       else wB1 false (edgeVerts T).card) < 1024 := by
  set R0 := R_O.filter (fun e => v0 ∈ e)
  set R1 := R_O.filter (fun e => v0 ∉ e)
  have hdisj : Disjoint R0 R1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : R0 ∪ R1 = R_O := filter_union_filter_not _ _
  have hsum_card : R0.card + R1.card = 5 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hRO5]
  have hR0_sub : R0 ⊆ cliqueEdges O0 := (Finset.filter_subset _ _).trans hRO
  have hR1_sub : R1 ⊆ cliqueEdges O0 := (Finset.filter_subset _ _).trans hRO
  -- Rewrite sum over R_O.powerset as double sum over T1 ∈ R1.powerset, T0 ∈ R0.powerset
  have hpow_bij : R_O.powerset = (R1.powerset ×ˢ R0.powerset).image (fun p => p.2 ∪ p.1) := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hT
      refine ⟨T ∩ R1, T ∩ R0, ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
      rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hT]
    · rintro ⟨T1, T0, ⟨h1, h0⟩, rfl⟩
      rw [← hunion]; exact Finset.union_subset_union h0 h1
  have hpow_inj : Set.InjOn (fun p : Finset E × Finset E => p.2 ∪ p.1)
      ((R1.powerset ×ˢ R0.powerset : Finset (Finset E × Finset E)) : Set (Finset E × Finset E)) := by
    rintro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 hEq
    have hA1 : A1 ⊆ R1 := Finset.mem_powerset.mp (Finset.mem_product.mp h1).1
    have hB1 : B1 ⊆ R0 := Finset.mem_powerset.mp (Finset.mem_product.mp h1).2
    have hA2 : A2 ⊆ R1 := Finset.mem_powerset.mp (Finset.mem_product.mp h2).1
    have hB2 : B2 ⊆ R0 := Finset.mem_powerset.mp (Finset.mem_product.mp h2).2
    have h1' : B1 = B2 := by
      have := congrArg (fun X => X ∩ R0) hEq
      simp only [Finset.union_inter_distrib_right,
        Finset.inter_eq_left.mpr hB1, Finset.inter_eq_left.mpr hB2,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hA1), Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hA2),
        Finset.union_empty] at this
      exact this
    have h2' : A1 = A2 := by
      have := congrArg (fun X => X ∩ R1) hEq
      simp only [Finset.union_inter_distrib_right,
        Finset.inter_eq_left.mpr hA1, Finset.inter_eq_left.mpr hA2,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hB1), Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hB2),
        Finset.empty_union] at this
      exact this
    exact Prod.ext h2' h1'
  rw [hpow_bij, Finset.sum_image hpow_inj, Finset.sum_product]
  have hle_inner :
      ∑ T1 ∈ R1.powerset, ∑ T0 ∈ R0.powerset,
        (if v0 ∈ edgeVerts (T0 ∪ T1) then wB1 true ((edgeVerts (T0 ∪ T1)).card - 1)
         else wB1 false (edgeVerts (T0 ∪ T1)).card) ≤
      ∑ T1 ∈ R1.powerset, innerB1 R0.card (edgeVerts T1).card (min R0.card (edgeVerts T1).card) := by
    refine Finset.sum_le_sum (fun T1 hT1 => ?_)
    exact sum_T0_le_innerB1 hv0 hR0_sub hR1_sub
      (fun e he => (Finset.mem_filter.mp he).2)
      (fun e he => (Finset.mem_filter.mp he).2)
      (by omega)
      (Finset.mem_powerset.mp hT1)
  refine lt_of_le_of_lt hle_inner ?_
  -- Partition R1.powerset by cardinality k ∈ 0..R1.card
  have hpart : R1.powerset = (Finset.range (R1.card + 1)).biUnion (fun k => R1.powersetCard k) := by
    ext T1; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro h; exact ⟨T1.card, Nat.lt_succ_of_le (Finset.card_le_card h), h, rfl⟩
    · rintro ⟨_, _, h, _⟩; exact h
  rw [hpart, Finset.sum_biUnion]
  swap
  · intro i _ j _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro T h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  -- Helper: bound each layer k of R1
  have hlayer0 : ∑ T1 ∈ R1.powersetCard 0,
      innerB1 R0.card (edgeVerts T1).card (min R0.card (edgeVerts T1).card) =
      innerB1 R0.card 0 0 := by
    simp [Finset.powersetCard_zero, edgeVerts_empty]
  have hlayer1 : ∑ T1 ∈ R1.powersetCard 1,
      innerB1 R0.card (edgeVerts T1).card (min R0.card (edgeVerts T1).card) ≤
      R1.card * innerB1 R0.card 2 (min R0.card 2) := by
    calc _ ≤ ∑ _T1 ∈ R1.powersetCard 1, innerB1 R0.card 2 (min R0.card 2) := by
          refine Finset.sum_le_sum (fun T1 hT1 => ?_)
          have hT1sub := (Finset.mem_powersetCard.mp hT1).1
          have hT1c := (Finset.mem_powersetCard.mp hT1).2
          rcases Finset.card_eq_one.mp hT1c with ⟨e, rfl⟩
          rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_singleton_self e))) with ⟨a, ha, b, hb, hab, rfl⟩
          have hcard2 : (edgeVerts {s(a, b)}).card = 2 := by
            rw [edgeVerts_singleton ha hb, Finset.card_pair hab]
          rw [hcard2]
      _ = R1.card * innerB1 R0.card 2 (min R0.card 2) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Nat.choose_one_right]
  have hlayer2 : ∑ T1 ∈ R1.powersetCard 2,
      innerB1 R0.card (edgeVerts T1).card (min R0.card (edgeVerts T1).card) ≤
      (R1.card.choose 2) * max (innerB1 R0.card 3 (min R0.card 3))
          (innerB1 R0.card 4 (min R0.card 4)) := by
    calc _ ≤ ∑ _T1 ∈ R1.powersetCard 2,
              max (innerB1 R0.card 3 (min R0.card 3)) (innerB1 R0.card 4 (min R0.card 4)) := by
          refine Finset.sum_le_sum (fun T1 hT1 => ?_)
          have hT1sub := (Finset.mem_powersetCard.mp hT1).1
          have hT1c := (Finset.mem_powersetCard.mp hT1).2
          have hge3 := (card_edgeVerts_ge_of_card (hT1sub.trans hR1_sub)).2.1 (by omega)
          by_cases h3 : (edgeVerts T1).card = 3
          · rw [h3]; exact le_max_left _ _
          · have hge4 : 4 ≤ (edgeVerts T1).card := by omega
            have hm : min R0.card (edgeVerts T1).card ≤ min R0.card 4 := by
              -- wait: (edgeVerts T1).card ≤ 4 for 2 edges!
              rcases Finset.card_eq_two.mp hT1c with ⟨e1, e2, _, rfl⟩
              rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_insert_self e1 {e2}))) with ⟨a1, ha1, b1, hb1, _, rfl⟩
              rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self e2)))) with ⟨a2, ha2, b2, hb2, _, rfl⟩
              have hle4 : (edgeVerts {s(a1, b1), s(a2, b2)}).card ≤ 4 := by
                have hu : ({s(a1, b1), s(a2, b2)} : Finset E) = {s(a1, b1)} ∪ {s(a2, b2)} := by ext; simp
                rw [hu, edgeVerts_union, edgeVerts_singleton ha1 hb1, edgeVerts_singleton ha2 hb2]
                exact (Finset.card_union_le _ _).trans (by
                  have := Finset.card_le_two (a := a1) (b := b1)
                  have := Finset.card_le_two (a := a2) (b := b2); omega)
              omega
            have heq4 : (edgeVerts T1).card = 4 := by
              rcases Finset.card_eq_two.mp hT1c with ⟨e1, e2, _, rfl⟩
              rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_insert_self e1 {e2}))) with ⟨a1, ha1, b1, hb1, _, rfl⟩
              rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self e2)))) with ⟨a2, ha2, b2, hb2, _, rfl⟩
              have hle4 : (edgeVerts {s(a1, b1), s(a2, b2)}).card ≤ 4 := by
                have hu : ({s(a1, b1), s(a2, b2)} : Finset E) = {s(a1, b1)} ∪ {s(a2, b2)} := by ext; simp
                rw [hu, edgeVerts_union, edgeVerts_singleton ha1 hb1, edgeVerts_singleton ha2 hb2]
                exact (Finset.card_union_le _ _).trans (by
                  have := Finset.card_le_two (a := a1) (b := b1)
                  have := Finset.card_le_two (a := a2) (b := b2); omega)
              omega
            rw [heq4]; exact le_max_right _ _
      _ = (R1.card.choose 2) * max (innerB1 R0.card 3 (min R0.card 3))
            (innerB1 R0.card 4 (min R0.card 4)) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  have hlayer3 : ∑ T1 ∈ R1.powersetCard 3,
      innerB1 R0.card (edgeVerts T1).card (min R0.card (edgeVerts T1).card) ≤
      min 2 (R1.card.choose 3) * innerB1 R0.card 3 (min R0.card 3) +
      (R1.card.choose 3 - 2) * innerB1 R0.card 4 R0.card := by
    set 𝒯 := (R1.powersetCard 3).filter (fun T => (edgeVerts T).card ≤ 3)
    set 𝒩 := (R1.powersetCard 3).filter (fun T => ¬ (edgeVerts T).card ≤ 3)
    have hsplit := Finset.sum_filter_add_sum_filter_not (R1.powersetCard 3)
      (fun T => (edgeVerts T).card ≤ 3)
      (fun T1 => innerB1 R0.card (edgeVerts T1).card (min R0.card (edgeVerts T1).card))
    rw [← hsplit]
    have h𝒯le : 𝒯.card ≤ 2 := card_triangles_le_two hR1_sub (by omega)
    have h𝒯sum : ∑ T1 ∈ 𝒯, innerB1 R0.card (edgeVerts T1).card (min R0.card (edgeVerts T1).card) ≤
        𝒯.card * innerB1 R0.card 3 (min R0.card 3) := by
      calc _ ≤ ∑ _T1 ∈ 𝒯, innerB1 R0.card 3 (min R0.card 3) := by
            refine Finset.sum_le_sum (fun T1 hT1 => ?_)
            have hT1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1
            have hT1c := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).2
            have hle3 := (Finset.mem_filter.mp hT1).2
            have hge3 := (card_edgeVerts_ge_of_card (hT1sub.trans hR1_sub)).2.1 (by omega)
            have heq3 : (edgeVerts T1).card = 3 := by omega
            rw [heq3]
        _ = 𝒯.card * innerB1 R0.card 3 (min R0.card 3) := by rw [Finset.sum_const, smul_eq_mul]
    have h𝒩sum : ∑ T1 ∈ 𝒩, innerB1 R0.card (edgeVerts T1).card (min R0.card (edgeVerts T1).card) ≤
        𝒩.card * innerB1 R0.card 4 R0.card := by
      calc _ ≤ ∑ _T1 ∈ 𝒩, innerB1 R0.card 4 R0.card := by
            refine Finset.sum_le_sum (fun T1 hT1 => ?_)
            have hgt3 : 4 ≤ (edgeVerts T1).card := by have := (Finset.mem_filter.mp hT1).2; omega
            exact (innerB1_mono_w1 hgt3).trans (innerB1_mono_m (by omega) (by decide) (min_le_left _ _) le_rfl)
        _ = 𝒩.card * innerB1 R0.card 4 R0.card := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_sum : 𝒯.card + 𝒩.card = R1.card.choose 3 := by
      rw [← Finset.card_powersetCard]
      exact filter_card_add_filter_not_card _ _
    have hcmp : innerB1 R0.card 4 R0.card ≤ innerB1 R0.card 3 (min R0.card 3) := by
      have hR0le5 : R0.card ≤ 5 := by omega
      interval_cases hr : R0.card <;> decide
    by_cases hch : R1.card.choose 3 ≤ 2
    · calc ∑ T1 ∈ 𝒯, _ + ∑ T1 ∈ 𝒩, _
          ≤ 𝒯.card * innerB1 R0.card 3 (min R0.card 3) + 𝒩.card * innerB1 R0.card 4 R0.card :=
            Nat.add_le_add h𝒯sum h𝒩sum
        _ ≤ (𝒯.card + 𝒩.card) * innerB1 R0.card 3 (min R0.card 3) := by
            rw [add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hcmp) _
        _ ≤ min 2 (R1.card.choose 3) * innerB1 R0.card 3 (min R0.card 3) + (R1.card.choose 3 - 2) * innerB1 R0.card 4 R0.card := by
            rw [hcard_sum, Nat.min_eq_right hch]; exact Nat.le_add_right _ _
    · rw [Nat.min_eq_left (by omega : 2 ≤ R1.card.choose 3)]
      have h1 : 𝒯.card * innerB1 R0.card 3 (min R0.card 3) + 𝒩.card * innerB1 R0.card 4 R0.card ≤
          2 * innerB1 R0.card 3 (min R0.card 3) + (R1.card.choose 3 - 2) * innerB1 R0.card 4 R0.card := by
        have hdiff : 𝒩.card = (R1.card.choose 3 - 2) + (2 - 𝒯.card) := by omega
        rw [hdiff, add_mul, ← add_assoc]
        have hswap : 𝒯.card * innerB1 R0.card 3 (min R0.card 3) +
            (2 - 𝒯.card) * innerB1 R0.card 4 R0.card ≤ 2 * innerB1 R0.card 3 (min R0.card 3) := by
          calc _ ≤ 𝒯.card * innerB1 R0.card 3 (min R0.card 3) +
                  (2 - 𝒯.card) * innerB1 R0.card 3 (min R0.card 3) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ hcmp) _
            _ = (𝒯.card + (2 - 𝒯.card)) * innerB1 R0.card 3 (min R0.card 3) := by rw [← add_mul]
            _ = 2 * innerB1 R0.card 3 (min R0.card 3) := by rw [Nat.add_sub_cancel' h𝒯le]
        omega
      exact (Nat.add_le_add h𝒯sum h𝒩sum).trans h1
  have hlayer_ge4 : ∀ k ≥ 4, ∑ T1 ∈ R1.powersetCard k,
      innerB1 R0.card (edgeVerts T1).card (min R0.card (edgeVerts T1).card) ≤
      (R1.card.choose k) * innerB1 R0.card 4 R0.card := by
    intro k hk
    calc _ ≤ ∑ _T1 ∈ R1.powersetCard k, innerB1 R0.card 4 R0.card := by
          refine Finset.sum_le_sum (fun T1 hT1 => ?_)
          have hT1sub := (Finset.mem_powersetCard.mp hT1).1
          have hT1c := (Finset.mem_powersetCard.mp hT1).2
          have hge4 := (card_edgeVerts_ge_of_card (hT1sub.trans hR1_sub)).2.2 (by omega)
          exact (innerB1_mono_w1 hge4).trans (innerB1_mono_m (by omega) (by decide) (min_le_left _ _) le_rfl)
      _ = (R1.card.choose k) * innerB1 R0.card 4 R0.card := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  -- Now finish by interval_cases on R0.card ∈ 0..5
  have hR0le5 : R0.card ≤ 5 := by omega
  interval_cases h0 : R0.card
  · have h1 : R1.card = 5 := by omega
    rw [h1] at hlayer1 hlayer2 hlayer3 hlayer_ge4 ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h4 := hlayer_ge4 4 (by omega)
    have h5 := hlayer_ge4 5 (by omega)
    have hnum : innerB1 0 0 0 + 5 * innerB1 0 2 (min 0 2) +
        (Nat.choose 5 2) * max (innerB1 0 3 (min 0 3)) (innerB1 0 4 (min 0 4)) +
        (min 2 (Nat.choose 5 3) * innerB1 0 3 (min 0 3) + (Nat.choose 5 3 - 2) * innerB1 0 4 0) +
        (Nat.choose 5 4) * innerB1 0 4 0 + (Nat.choose 5 5) * innerB1 0 4 0 < 1024 := by decide
    omega
  · have h1 : R1.card = 4 := by omega
    rw [h1] at hlayer1 hlayer2 hlayer3 hlayer_ge4 ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h4 := hlayer_ge4 4 (by omega)
    have hnum : innerB1 1 0 0 + 4 * innerB1 1 2 (min 1 2) +
        (Nat.choose 4 2) * max (innerB1 1 3 (min 1 3)) (innerB1 1 4 (min 1 4)) +
        (min 2 (Nat.choose 4 3) * innerB1 1 3 (min 1 3) + (Nat.choose 4 3 - 2) * innerB1 1 4 1) +
        (Nat.choose 4 4) * innerB1 1 4 1 < 1024 := by decide
    omega
  · have h1 : R1.card = 3 := by omega
    rw [h1] at hlayer1 hlayer2 hlayer3 ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hnum : innerB1 2 0 0 + 3 * innerB1 2 2 (min 2 2) +
        (Nat.choose 3 2) * max (innerB1 2 3 (min 2 3)) (innerB1 2 4 (min 2 4)) +
        (min 2 (Nat.choose 3 3) * innerB1 2 3 (min 2 3) + (Nat.choose 3 3 - 2) * innerB1 2 4 2) < 1024 := by decide
    omega
  · have h1 : R1.card = 2 := by omega
    rw [h1] at hlayer1 hlayer2 ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hnum : innerB1 3 0 0 + 2 * innerB1 3 2 (min 3 2) +
        (Nat.choose 2 2) * max (innerB1 3 3 (min 3 3)) (innerB1 3 4 (min 3 4)) < 1024 := by decide
    omega
  · have h1 : R1.card = 1 := by omega
    rw [h1] at hlayer1 ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hnum : innerB1 4 0 0 + 1 * innerB1 4 2 (min 4 2) < 1024 := by decide
    omega
  · have h1 : R1.card = 0 := by omega
    rw [h1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hnum : innerB1 5 0 0 < 1024 := by decide
    omega

/-! ### Case B2: `R_C = {s(s1, v1), s(s2, v2)}` with `s1 ≠ s2, v1 ≠ v2` -/

private def wB2 (k h : ℕ) : ℕ :=
  c5 k + (4 + h) * c4 k + (2 - h) * c4 (k + 1)

private lemma mP_case_B2 {F : Finset E} {s1 s2 v1 v2 : V}
    (hs1 : s1 ∈ S0) (hs2 : s2 ∈ S0) (hs12 : s1 ≠ s2)
    (hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0)
    (hRC : (K11 \ (F ∪ cliqueEdges S0)) \ cliqueEdges O0 = {s(s1, v1), s(s2, v2)})
    {A : Finset V} (hA : A ⊆ O0) :
    mP F ∅ A = 4 + (if v1 ∈ A then 1 else 0) + (if v2 ∈ A then 1 else 0) := by
  unfold mP
  have hfilt : S0.filter (fun s => ∀ p ∈ (∅ : Finset (E × E)),
      ¬ (p.1 ∈ cliqueEdges (insert s A) ∧ p.2 ∈ cliqueEdges (insert s A))) = S0 := by simp
  rw [hfilt]
  have hterm : ∀ s ∈ S0,
      2 ^ ((A.image (fun v => s(s, v))) \ (F \ pairEdges ∅)).card =
        if s = s1 then (if v1 ∈ A then 2 else 1)
        else if s = s2 then (if v2 ∈ A then 2 else 1)
        else 1 := by
    intro s hs
    have hpe : pairEdges ∅ = ∅ := by simp [pairEdges]
    rw [hpe, Finset.sdiff_empty, card_cross_sdiff_F hs hA, hRC]
    by_cases h1 : s = s1
    · subst h1
      have hset : A.filter (fun v => s(s, v) ∈ ({s(s, v1), s(s2, v2)} : Finset E)) =
          if v1 ∈ A then {v1} else ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        split_ifs with hv1A
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨hvA, h | h⟩
            · exact ((cross_edge_eq_iff hs1 hs1 (hA hvA) hv1).mp h).2
            · exact absurd ((cross_edge_eq_iff hs1 hs2 (hA hvA) hv2).mp h).1 hs12
          · rintro rfl; exact ⟨hv1A, Or.inl rfl⟩
        · simp only [Finset.notMem_empty, iff_false]
          rintro ⟨hvA, h | h⟩
          · rcases (cross_edge_eq_iff hs1 hs1 (hA hvA) hv1).mp h with ⟨_, rfl⟩; exact hv1A hvA
          · exact hs12 ((cross_edge_eq_iff hs1 hs2 (hA hvA) hv2).mp h).1
      rw [hset]; simp only [ite_true]; split_ifs <;> simp
    · by_cases h2 : s = s2
      · subst h2
        have hset : A.filter (fun v => s(s, v) ∈ ({s(s1, v1), s(s, v2)} : Finset E)) =
            if v2 ∈ A then {v2} else ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          split_ifs with hv2A
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hvA, h | h⟩
              · exact absurd ((cross_edge_eq_iff hs2 hs1 (hA hvA) hv1).mp h).1 h1
              · exact ((cross_edge_eq_iff hs2 hs2 (hA hvA) hv2).mp h).2
            · rintro rfl; exact ⟨hv2A, Or.inr rfl⟩
          · simp only [Finset.notMem_empty, iff_false]
            rintro ⟨hvA, h | h⟩
            · exact h1 ((cross_edge_eq_iff hs2 hs1 (hA hvA) hv1).mp h).1
            · rcases (cross_edge_eq_iff hs2 hs2 (hA hvA) hv2).mp h with ⟨_, rfl⟩; exact hv2A hvA
        rw [hset]; simp only [h1, ite_false, ite_true]; split_ifs <;> simp
      · have hset : A.filter (fun v => s(s, v) ∈ ({s(s1, v1), s(s2, v2)} : Finset E)) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨hvA, h | h⟩
          · exact h1 ((cross_edge_eq_iff hs hs1 (hA hvA) hv1).mp h).1
          · exact h2 ((cross_edge_eq_iff hs hs2 (hA hvA) hv2).mp h).1
        rw [hset]; simp [h1, h2]
  rw [Finset.sum_congr rfl hterm]
  have hs2_in : s2 ∈ S0.erase s1 := Finset.mem_erase.mpr ⟨hs12.symm, hs2⟩
  rw [← Finset.add_sum_erase _ _ hs1, ← Finset.add_sum_erase _ _ hs2_in]
  have hrest : ∑ x ∈ (S0.erase s1).erase s2,
      (if x = s1 then (if v1 ∈ A then 2 else 1)
       else if x = s2 then (if v2 ∈ A then 2 else 1) else 1) = 2 := by
    have h1 : ∀ x ∈ (S0.erase s1).erase s2,
        (if x = s1 then (if v1 ∈ A then 2 else 1)
         else if x = s2 then (if v2 ∈ A then 2 else 1) else 1) = 1 := by
      intro x hx
      have hx2 := Finset.ne_of_mem_erase hx
      have hx1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      simp [hx1, hx2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hs2_in, Finset.card_erase_of_mem hs1, card_S0]
  rw [hrest]
  simp only [ite_true, hs12.symm, ite_false]
  split_ifs <;> omega

private lemma weight_B2 {v1 v2 : V} (hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0) {W : Finset V} (hW : W ⊆ O0) :
    ((O0.powersetCard 5).filter (fun Q => W ⊆ Q)).card +
      ∑ A ∈ (O0.powersetCard 4).filter (fun A => W ⊆ A),
        (4 + (if v1 ∈ A then 1 else 0) + (if v2 ∈ A then 1 else 0)) =
      wB2 W.card ((if v1 ∈ W then 1 else 0) + (if v2 ∈ W then 1 else 0)) := by
  rw [card_O0_powersetCard5_superset hW, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one,
    card_O0_powersetCard4_superset hW,
    card_O0_powersetCard4_superset_mem hW hv1,
    card_O0_powersetCard4_superset_mem hW hv2]
  unfold wB2
  by_cases h1 : v1 ∈ W <;> by_cases h2 : v2 ∈ W <;> simp [h1, h2] <;> ring

private lemma wB2_le_of_ge {k k0 h : ℕ} (hk : k0 ≤ k) (hh : h ≤ 2) (hk0 : k0 ≤ 5) :
    wB2 k h ≤ wB2 k0 2 := by
  by_cases hk5 : k ≤ 5
  · interval_cases k0 <;> interval_cases k <;> interval_cases h <;> first | omega | decide
  · have : wB2 k h = 0 := by unfold wB2 c5 c4; split_ifs <;> omega
    omega

private lemma case_B2_bound {v1 v2 : V} (hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0) (hv12 : v1 ≠ v2)
    {R_O : Finset E} (hRO : R_O ⊆ cliqueEdges O0) (hRO5 : R_O.card = 5) :
    ∑ T ∈ R_O.powerset,
      wB2 (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) < 1024 := by
  have hpart : R_O.powerset = (Finset.range 6).biUnion (fun k => R_O.powersetCard k) := by
    ext T; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro h; exact ⟨T.card, by have := Finset.card_le_card h; omega, h, rfl⟩
    · rintro ⟨_, _, h, _⟩; exact h
  rw [hpart, Finset.sum_biUnion]
  swap
  · intro i _ j _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro T h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : ∑ T ∈ R_O.powersetCard 0,
      wB2 (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) = 201 := by
    simp [Finset.powersetCard_zero, edgeVerts_empty]; decide
  have h1 : ∑ T ∈ R_O.powersetCard 1,
      wB2 (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) ≤ 326 := by
    set 𝒮 := (R_O.powersetCard 1).filter (fun T => T = {s(v1, v2)})
    set 𝒩 := (R_O.powersetCard 1).filter (fun T => T ≠ {s(v1, v2)})
    have hsplit := Finset.sum_filter_add_sum_filter_not (R_O.powersetCard 1)
      (fun T => T = {s(v1, v2)})
      (fun T => wB2 (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)))
    rw [← hsplit]
    have h𝒮c : 𝒮.card ≤ 1 := by
      have hsub : 𝒮 ⊆ {{s(v1, v2)}} := by
        intro T hT; simp [(Finset.mem_filter.mp hT).2]
      exact (Finset.card_le_card hsub).trans (by simp)
    have h𝒮sum : ∑ T ∈ 𝒮, wB2 (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) ≤ 𝒮.card * 70 := by
      calc _ ≤ ∑ _T ∈ 𝒮, 70 := by
            refine Finset.sum_le_sum (fun T hT => ?_)
            have hTeq := (Finset.mem_filter.mp hT).2
            subst hTeq
            have hc2 : (edgeVerts {s(v1, v2)}).card = 2 := by
              rw [edgeVerts_singleton hv1 hv2, Finset.card_pair hv12]
            rw [hc2]
            exact (wB2_le_of_ge (k0 := 2) le_rfl (by split_ifs <;> omega) (by omega)).trans (by decide)
        _ = 𝒮.card * 70 := by rw [Finset.sum_const, smul_eq_mul]
    have h𝒩sum : ∑ T ∈ 𝒩, wB2 (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) ≤ 𝒩.card * 64 := by
      calc _ ≤ ∑ _T ∈ 𝒩, 64 := by
            refine Finset.sum_le_sum (fun T hT => ?_)
            have hTsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
            have hTc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
            have hTne := (Finset.mem_filter.mp hT).2
            rcases Finset.card_eq_one.mp hTc with ⟨e, rfl⟩
            rcases mem_cliqueEdges_iff.mp (hRO (hTsub (Finset.mem_singleton_self e))) with ⟨a, ha, b, hb, hab, rfl⟩
            have hc2 : (edgeVerts {s(a, b)}).card = 2 := by
              rw [edgeVerts_singleton ha hb, Finset.card_pair hab]
            have hnot2 : ¬ (v1 ∈ edgeVerts {s(a, b)} ∧ v2 ∈ edgeVerts {s(a, b)}) := by
              rw [edgeVerts_singleton ha hb]
              rintro ⟨h1', h2'⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
              apply hTne; congr 1
              rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
              · exact absurd rfl hv12
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl hv12
            rw [hc2]
            by_cases hv1m : v1 ∈ edgeVerts {s(a, b)} <;> by_cases hv2m : v2 ∈ edgeVerts {s(a, b)}
            · exact absurd ⟨hv1m, hv2m⟩ hnot2
            · simp [hv1m, hv2m]; decide
            · simp [hv1m, hv2m]; decide
            · simp [hv1m, hv2m]; decide
        _ = 𝒩.card * 64 := by rw [Finset.sum_const, smul_eq_mul]
    have hcsum : 𝒮.card + 𝒩.card = 5 := by
      have := filter_card_add_filter_not_card (s := R_O.powersetCard 1)
        (p := fun T => T = {s(v1, v2)})
      rw [Finset.card_powersetCard, hRO5] at this; exact this
    change ∑ T ∈ 𝒮, _ + ∑ T ∈ 𝒩, _ ≤ 326
    omega
  have h2 : ∑ T ∈ R_O.powersetCard 2,
      wB2 (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) ≤ 300 := by
    calc _ ≤ ∑ _T ∈ R_O.powersetCard 2, 30 := by
          refine Finset.sum_le_sum (fun T hT => ?_)
          have hge3 := (card_edgeVerts_ge_of_card ((Finset.mem_powersetCard.mp hT).1.trans hRO)).2.1
            (by rw [(Finset.mem_powersetCard.mp hT).2])
          exact (wB2_le_of_ge hge3 (by split_ifs <;> omega) (by omega)).trans (by decide)
      _ = 300 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hRO5]; decide
  have h3 : ∑ T ∈ R_O.powersetCard 3,
      wB2 (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) ≤ 132 := by
    set 𝒯 := (R_O.powersetCard 3).filter (fun T => (edgeVerts T).card ≤ 3)
    set 𝒩 := (R_O.powersetCard 3).filter (fun T => ¬ (edgeVerts T).card ≤ 3)
    have hsplit := Finset.sum_filter_add_sum_filter_not (R_O.powersetCard 3)
      (fun T => (edgeVerts T).card ≤ 3)
      (fun T => wB2 (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)))
    rw [← hsplit]
    have h𝒯c : 𝒯.card ≤ 2 := card_triangles_le_two hRO (by omega)
    have h𝒯sum : ∑ T ∈ 𝒯, wB2 (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) ≤ 𝒯.card * 30 := by
      calc _ ≤ ∑ _T ∈ 𝒯, 30 := by
            refine Finset.sum_le_sum (fun T hT => ?_)
            have hge3 := (card_edgeVerts_ge_of_card
              ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1.trans hRO)).2.1
              (by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2]; omega)
            exact (wB2_le_of_ge hge3 (by split_ifs <;> omega) (by omega)).trans (by decide)
        _ = 𝒯.card * 30 := by rw [Finset.sum_const, smul_eq_mul]
    have h𝒩sum : ∑ T ∈ 𝒩, wB2 (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) ≤ 𝒩.card * 9 := by
      calc _ ≤ ∑ _T ∈ 𝒩, 9 := by
            refine Finset.sum_le_sum (fun T hT => ?_)
            have hge4 : 4 ≤ (edgeVerts T).card := by have := (Finset.mem_filter.mp hT).2; omega
            exact (wB2_le_of_ge hge4 (by split_ifs <;> omega) (by omega)).trans (by decide)
        _ = 𝒩.card * 9 := by rw [Finset.sum_const, smul_eq_mul]
    have hcsum : 𝒯.card + 𝒩.card = 10 := by
      have := filter_card_add_filter_not_card (s := R_O.powersetCard 3)
        (p := fun T => (edgeVerts T).card ≤ 3)
      rw [Finset.card_powersetCard, hRO5] at this; exact this
    change ∑ T ∈ 𝒯, _ + ∑ T ∈ 𝒩, _ ≤ 132
    omega
  have h4 : ∑ T ∈ R_O.powersetCard 4,
      wB2 (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) ≤ 45 := by
    calc _ ≤ ∑ _T ∈ R_O.powersetCard 4, 9 := by
          refine Finset.sum_le_sum (fun T hT => ?_)
          have hge4 := (card_edgeVerts_ge_of_card ((Finset.mem_powersetCard.mp hT).1.trans hRO)).2.2
            (by rw [(Finset.mem_powersetCard.mp hT).2])
          exact (wB2_le_of_ge hge4 (by split_ifs <;> omega) (by omega)).trans (by decide)
      _ = 45 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hRO5]; decide
  have h5 : ∑ T ∈ R_O.powersetCard 5,
      wB2 (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) ≤ 9 := by
    calc _ ≤ ∑ _T ∈ R_O.powersetCard 5, 9 := by
          refine Finset.sum_le_sum (fun T hT => ?_)
          have hge4 := (card_edgeVerts_ge_of_card ((Finset.mem_powersetCard.mp hT).1.trans hRO)).2.2
            (by rw [(Finset.mem_powersetCard.mp hT).2]; omega)
          exact (wB2_le_of_ge hge4 (by split_ifs <;> omega) (by omega)).trans (by decide)
      _ = 9 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hRO5]; decide
  omega

/-! ### Case A-small: `R_C = {s(s*, v1), s(s*, v2)}`, `s(v1, v2) ∈ R_O`, `(edgeVerts R_O).card = 4` -/

private def wAP (k h : ℕ) : ℕ :=
  if h = 2 then c5 k + 4 * c4 k
  else if h = 1 then c5 k + 8 * c4 k - 4 * c4 (k + 1)
  else c5 k + 4 * c4 k + 8 * (c4 (k + 1) - c4 (k + 2))

private def pairingA (sStar v1 v2 : V) : Finset (E × E) :=
  (S0.erase sStar).image (fun s => (s(s, v1), s(s, v2)))

private lemma pairingA_valid {F : Finset E} {sStar v1 v2 : V}
    (hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0) (hv12 : v1 ≠ v2)
    (hRC : (K11 \ (F ∪ cliqueEdges S0)) \ cliqueEdges O0 = {s(sStar, v1), s(sStar, v2)}) :
    validPairing F (pairingA sStar v1 v2) ∧
    Disjoint (pairEdges (pairingA sStar v1 v2)) (cliqueEdges O0) ∧
    (∀ Q ∈ O0.powersetCard 5, ∀ p ∈ pairingA sStar v1 v2,
      ¬ (p.1 ∈ cliqueEdges Q ∧ p.2 ∈ cliqueEdges Q)) := by
  have hmemF : ∀ s ∈ S0.erase sStar, ∀ v ∈ O0, s(s, v) ∈ F := by
    intro s hs v hv
    have hsS := Finset.mem_of_mem_erase hs
    have hsne := Finset.ne_of_mem_erase hs
    by_contra hnotF
    have hin : s(s, v) ∈ (K11 \ (F ∪ cliqueEdges S0)) \ cliqueEdges O0 := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨cross_edge_mem_K11 hsS hv, ?_⟩,
        cross_edge_not_mem_cliqueEdges_O0 hsS⟩
      rw [Finset.mem_union]; rintro (h | h)
      · exact hnotF h
      · exact cross_edge_not_mem_cliqueEdges_S0 hv h
    rw [hRC, Finset.mem_insert, Finset.mem_singleton] at hin
    rcases hin with h | h
    · have := (Sym2.eq_iff.mp h)
      rcases this with ⟨rfl, _⟩ | ⟨h1, _⟩
      · exact hsne rfl
      · exact Finset.disjoint_left.mp disjoint_S0_O0 hsS (h1 ▸ hv1)
    · have := (Sym2.eq_iff.mp h)
      rcases this with ⟨rfl, _⟩ | ⟨h1, _⟩
      · exact hsne rfl
      · exact Finset.disjoint_left.mp disjoint_S0_O0 hsS (h1 ▸ hv2)
  have hdisj : Disjoint (pairEdges (pairingA sStar v1 v2)) (cliqueEdges O0) := by
    rw [Finset.disjoint_left]
    intro e heP heO
    rcases Finset.mem_biUnion.mp heP with ⟨p, hp, hep⟩
    rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
    have hsS := Finset.mem_of_mem_erase hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hep
    rcases hep with rfl | rfl
    · exact cross_edge_not_mem_cliqueEdges_O0 hsS heO
    · exact cross_edge_not_mem_cliqueEdges_O0 hsS heO
  refine ⟨⟨?_, ?_⟩, hdisj, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
    refine ⟨hmemF s hs v1 hv1, hmemF s hs v2 hv2, ?_⟩
    intro hEq
    exact hv12 ((cross_edge_eq_iff (Finset.mem_of_mem_erase hs) (Finset.mem_of_mem_erase hs) hv1 hv2).mp hEq).2
  · intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨s2, hs2, rfl⟩
    have hs12 : s1 ≠ s2 := fun h => hpq (by rw [h])
    have hs1S := Finset.mem_of_mem_erase hs1
    have hs2S := Finset.mem_of_mem_erase hs2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact hs12 ((cross_edge_eq_iff hs1S hs2S hv1 hv1).mp h).1
    · intro h; exact hs12 ((cross_edge_eq_iff hs1S hs2S hv1 hv2).mp h).1
    · intro h; exact hs12 ((cross_edge_eq_iff hs1S hs2S hv2 hv1).mp h).1
    · intro h; exact hs12 ((cross_edge_eq_iff hs1S hs2S hv2 hv2).mp h).1
  · intro Q hQ p hp ⟨hp1, _⟩
    have hQO := (Finset.mem_powersetCard.mp hQ).1
    rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
    exact cross_edge_not_mem_cliqueEdges_O0 (Finset.mem_of_mem_erase hs)
      (cliqueEdges_subset_of_subset hQO hp1)

private lemma mP_case_A_small {F : Finset E} {sStar v1 v2 : V}
    (hsStar : sStar ∈ S0) (hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0) (hv12 : v1 ≠ v2)
    (hRC : (K11 \ (F ∪ cliqueEdges S0)) \ cliqueEdges O0 = {s(sStar, v1), s(sStar, v2)})
    {A : Finset V} (hA : A ⊆ O0) :
    mP F (pairingA sStar v1 v2) A =
      4 + if (v1 ∈ A ∧ v2 ∉ A) ∨ (v1 ∉ A ∧ v2 ∈ A) then 4 else 0 := by
  set P := pairingA sStar v1 v2
  unfold mP
  -- Helper: s(s, v) ∈ pairEdges P ↔ s ∈ S0.erase sStar ∧ (v = v1 ∨ v = v2)
  have hmemP : ∀ s ∈ S0, ∀ v ∈ O0,
      s(s, v) ∈ pairEdges P ↔ s ≠ sStar ∧ (v = v1 ∨ v = v2) := by
    intro s hs v hv
    simp only [pairEdges, P, pairingA, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro ⟨_, ⟨s', ⟨hs'ne, hs'S⟩, rfl⟩, h | h⟩
      · rcases (cross_edge_eq_iff hs hs'S hv hv1).mp h with ⟨rfl, rfl⟩
        exact ⟨hs'ne, Or.inl rfl⟩
      · rcases (cross_edge_eq_iff hs hs'S hv hv2).mp h with ⟨rfl, rfl⟩
        exact ⟨hs'ne, Or.inr rfl⟩
    · rintro ⟨hne, hv_eq⟩
      rcases hv_eq with rfl | rfl
      · exact ⟨(s(s, v), s(s, v2)), ⟨s, ⟨hne, hs⟩, rfl⟩, Or.inl rfl⟩
      · exact ⟨(s(s, v1), s(s, v)), ⟨s, ⟨hne, hs⟩, rfl⟩, Or.inr rfl⟩
  -- Helper: when does s ∈ S0 survive the filter?
  have hsurv : ∀ s ∈ S0,
      (∀ p ∈ P, ¬ (p.1 ∈ cliqueEdges (insert s A) ∧ p.2 ∈ cliqueEdges (insert s A))) ↔
        (s = sStar ∨ ¬ (v1 ∈ A ∧ v2 ∈ A)) := by
    intro s hs
    simp only [P, pairingA, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h
      by_cases hss : s = sStar
      · exact Or.inl hss
      · right; rintro ⟨hv1A, hv2A⟩
        have hsne : s ∈ S0.erase sStar := Finset.mem_erase.mpr ⟨hss, hs⟩
        have h1 : s(s, v1) ∈ cliqueEdges (insert s A) := by
          rw [(cliqueEdges_insert_disjoint hs hA).1]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v1, hv1A, rfl⟩)
        have h2 : s(s, v2) ∈ cliqueEdges (insert s A) := by
          rw [(cliqueEdges_insert_disjoint hs hA).1]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v2, hv2A, rfl⟩)
        exact h s hsne ⟨h1, h2⟩
    · intro h s' hs' ⟨h1, h2⟩
      have hs'ne := Finset.ne_of_mem_erase hs'
      have hs'S := Finset.mem_of_mem_erase hs'
      rw [(cliqueEdges_insert_disjoint hs hA).1] at h1 h2
      have h1' : s(s', v1) ∈ A.image (fun v => s(s, v)) := by
        rcases Finset.mem_union.mp h1 with hc | hi
        · exact absurd (cliqueEdges_subset_of_subset hA hc) (cross_edge_not_mem_cliqueEdges_O0 hs'S)
        · exact hi
      have h2' : s(s', v2) ∈ A.image (fun v => s(s, v)) := by
        rcases Finset.mem_union.mp h2 with hc | hi
        · exact absurd (cliqueEdges_subset_of_subset hA hc) (cross_edge_not_mem_cliqueEdges_O0 hs'S)
        · exact hi
      rcases Finset.mem_image.mp h1' with ⟨u1, hu1A, hu1Eq⟩
      rcases Finset.mem_image.mp h2' with ⟨u2, hu2A, hu2Eq⟩
      rcases (cross_edge_eq_iff hs hs'S (hA hu1A) hv1).mp hu1Eq with ⟨rfl, rfl⟩
      rcases (cross_edge_eq_iff hs hs'S (hA hu2A) hv2).mp hu2Eq with ⟨_, rfl⟩
      rcases h with rfl | hnot
      · exact hs'ne rfl
      · exact hnot ⟨hu1A, hu2A⟩
  -- Compute exponent for each s ∈ S0
  have hexp : ∀ s ∈ S0,
      ((A.image (fun v => s(s, v))) \ (F \ pairEdges P)).card =
        (if v1 ∈ A then 1 else 0) + (if v2 ∈ A then 1 else 0) := by
    intro s hs
    have hbij : (A.image (fun v => s(s, v))) \ (F \ pairEdges P) =
        (A.filter (fun v => v = v1 ∨ v = v2)).image (fun v => s(s, v)) := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨v, hvA, rfl⟩, hnot⟩
        refine ⟨v, ⟨hvA, ?_⟩, rfl⟩
        by_cases hF : s(s, v) ∈ F
        · have hP : s(s, v) ∈ pairEdges P := by by_contra h; exact hnot ⟨hF, h⟩
          exact ((hmemP s hs v (hA hvA)).mp hP).2
        · have hin : s(s, v) ∈ (K11 \ (F ∪ cliqueEdges S0)) \ cliqueEdges O0 := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨cross_edge_mem_K11 hs (hA hvA), ?_⟩,
              cross_edge_not_mem_cliqueEdges_O0 hs⟩
            rw [Finset.mem_union]; rintro (h | h)
            · exact hF h
            · exact cross_edge_not_mem_cliqueEdges_S0 (hA hvA) h
          rw [hRC, Finset.mem_insert, Finset.mem_singleton] at hin
          rcases hin with h | h
          · exact Or.inl ((cross_edge_eq_iff hs hsStar (hA hvA) hv1).mp h).2
          · exact Or.inr ((cross_edge_eq_iff hs hsStar (hA hvA) hv2).mp h).2
      · rintro ⟨v, ⟨hvA, hv12_or⟩, rfl⟩
        rcases hv12_or with rfl | rfl
        · refine ⟨⟨v, hvA, rfl⟩, ?_⟩
          by_cases hss : s = sStar
          · subst hss
            rintro ⟨hF, _⟩
            have hin : s(s, v) ∈ (K11 \ (F ∪ cliqueEdges S0)) \ cliqueEdges O0 := by
              rw [hRC]; exact Finset.mem_insert_self _ _
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hin).1).2 (Finset.mem_union_left _ hF)
          · rintro ⟨_, hnotP⟩
            exact hnotP ((hmemP s hs v hv1).mpr ⟨hss, Or.inl rfl⟩)
        · refine ⟨⟨v, hvA, rfl⟩, ?_⟩
          by_cases hss : s = sStar
          · subst hss
            rintro ⟨hF, _⟩
            have hin : s(s, v) ∈ (K11 \ (F ∪ cliqueEdges S0)) \ cliqueEdges O0 := by
              rw [hRC]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hin).1).2 (Finset.mem_union_left _ hF)
          · rintro ⟨_, hnotP⟩
            exact hnotP ((hmemP s hs v hv2).mpr ⟨hss, Or.inr rfl⟩)
    rw [hbij, Finset.card_image_of_injOn]
    · by_cases h1 : v1 ∈ A <;> by_cases h2 : v2 ∈ A
      · have : A.filter (fun v => v = v1 ∨ v = v2) = {v1, v2} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (rfl | rfl) <;> [exact ⟨h1, Or.inl rfl⟩; exact ⟨h2, Or.inr rfl⟩]
        rw [this, Finset.card_pair hv12]; simp [h1, h2]
      · have : A.filter (fun v => v = v1 ∨ v = v2) = {v1} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl⟩; rfl; exact absurd hv h2
          · rintro rfl; exact ⟨h1, Or.inl rfl⟩
        rw [this]; simp [h1, h2]
      · have : A.filter (fun v => v = v1 ∨ v = v2) = {v2} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl⟩; exact absurd hv h1; rfl
          · rintro rfl; exact ⟨h2, Or.inr rfl⟩
        rw [this]; simp [h1, h2]
      · have : A.filter (fun v => v = v1 ∨ v = v2) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hv, rfl | rfl⟩ <;> [exact h1 hv; exact h2 hv]
        rw [this]; simp [h1, h2]
    · intro u1 hu1 u2 hu2 hEq
      exact ((cross_edge_eq_iff hs hs (hA (Finset.mem_filter.mp hu1).1)
        (hA (Finset.mem_filter.mp hu2).1)).mp hEq).2
  -- Evaluate the sum over surviving s ∈ S0
  have hfilt_eq :
      S0.filter (fun s => ∀ p ∈ P, ¬ (p.1 ∈ cliqueEdges (insert s A) ∧ p.2 ∈ cliqueEdges (insert s A))) =
        if v1 ∈ A ∧ v2 ∈ A then {sStar} else S0 := by
    ext s; simp only [Finset.mem_filter]
    split_ifs with hboth
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hs, h⟩
        rcases (hsurv s hs).mp h with rfl | hnot
        · rfl
        · exact absurd hboth hnot
      · rintro rfl
        exact ⟨hsStar, (hsurv s hsStar).mpr (Or.inl rfl)⟩
    · constructor
      · rintro ⟨hs, _⟩; exact hs
      · intro hs; exact ⟨hs, (hsurv s hs).mpr (Or.inr hboth)⟩
  rw [hfilt_eq]
  by_cases h1 : v1 ∈ A <;> by_cases h2 : v2 ∈ A
  · simp only [h1, h2, and_self, ite_true, not_true_eq_false, and_false]
    rw [Finset.sum_singleton, hexp sStar hsStar]
    simp [h1, h2]
  · simp only [h1, h2, and_false, ite_false, not_false_eq_true, and_self, true_or, ite_true]
    rw [Finset.sum_congr rfl (fun s hs => congrArg (2 ^ ·) (hexp s hs)), Finset.sum_const,
      smul_eq_mul, card_S0]
    simp [h1, h2]
  · simp only [h1, h2, false_and, ite_false, not_false_eq_true, and_self, or_true, ite_true]
    rw [Finset.sum_congr rfl (fun s hs => congrArg (2 ^ ·) (hexp s hs)), Finset.sum_const,
      smul_eq_mul, card_S0]
    simp [h1, h2]
  · simp only [h1, h2, and_self, ite_false, and_false, false_and, or_self]
    rw [Finset.sum_congr rfl (fun s hs => congrArg (2 ^ ·) (hexp s hs)), Finset.sum_const,
      smul_eq_mul, card_S0]
    simp [h1, h2]

private lemma weight_AP {v1 v2 : V} (hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0) (hv12 : v1 ≠ v2)
    {W : Finset V} (hW : W ⊆ O0) :
    ((O0.powersetCard 5).filter (fun Q => W ⊆ Q)).card +
      ∑ A ∈ (O0.powersetCard 4).filter (fun A => W ⊆ A),
        (4 + if (v1 ∈ A ∧ v2 ∉ A) ∨ (v1 ∉ A ∧ v2 ∈ A) then 4 else 0) =
      wAP W.card ((if v1 ∈ W then 1 else 0) + (if v2 ∈ W then 1 else 0)) := by
  set 𝒜 := (O0.powersetCard 4).filter (fun A => W ⊆ A)
  rw [card_O0_powersetCard5_superset hW, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
    card_O0_powersetCard4_superset hW]
  -- Count A ∈ 𝒜 with (v1 ∈ A ∧ v2 ∉ A) ∨ (v1 ∉ A ∧ v2 ∈ A)
  have hdisj : Disjoint (𝒜.filter (fun A => v1 ∈ A ∧ v2 ∉ A)) (𝒜.filter (fun A => v1 ∉ A ∧ v2 ∈ A)) := by
    rw [Finset.disjoint_left]; intro A h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hunion : 𝒜.filter (fun A => (v1 ∈ A ∧ v2 ∉ A) ∨ (v1 ∉ A ∧ v2 ∈ A)) =
      𝒜.filter (fun A => v1 ∈ A ∧ v2 ∉ A) ∪ 𝒜.filter (fun A => v1 ∉ A ∧ v2 ∈ A) := by
    ext A; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have h1c : (𝒜.filter (fun A => v1 ∈ A ∧ v2 ∉ A)).card +
      (𝒜.filter (fun A => v1 ∈ A ∧ v2 ∈ A)).card = (𝒜.filter (fun A => v1 ∈ A)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext A; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro A h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have h2c : (𝒜.filter (fun A => v1 ∉ A ∧ v2 ∈ A)).card +
      (𝒜.filter (fun A => v1 ∈ A ∧ v2 ∈ A)).card = (𝒜.filter (fun A => v2 ∈ A)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext A; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro A h1 h2
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hm1 : (𝒜.filter (fun A => v1 ∈ A)).card = if v1 ∈ W then c4 W.card else c4 (W.card + 1) :=
    card_O0_powersetCard4_superset_mem hW hv1
  have hm2 : (𝒜.filter (fun A => v2 ∈ A)).card = if v2 ∈ W then c4 W.card else c4 (W.card + 1) :=
    card_O0_powersetCard4_superset_mem hW hv2
  have hm12 : (𝒜.filter (fun A => v1 ∈ A ∧ v2 ∈ A)).card =
      c4 ((W.card + if v1 ∈ W then 0 else 1) + if v2 ∈ W then 0 else 1) :=
    card_O0_powersetCard4_superset_mem2 hW hv1 hv2 hv12
  change c5 W.card + (c4 W.card * 4 + (𝒜.filter (fun A => (v1 ∈ A ∧ v2 ∉ A) ∨ (v1 ∉ A ∧ v2 ∈ A))).card * 4) = _
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hle7 : W.card ≤ 7 := by rw [← card_O0]; exact Finset.card_le_card hW
  unfold wAP
  by_cases h1 : v1 ∈ W <;> by_cases h2 : v2 ∈ W <;>
    simp only [h1, h2, ite_true, ite_false] at hm1 hm2 hm12 ⊢
  · norm_num at hm12 ⊢; omega
  · norm_num at hm12 ⊢
    have hsub1 : c4 (W.card + 1) ≤ c4 W.card := by interval_cases hk : W.card <;> decide
    omega
  · norm_num at hm12 ⊢
    have hsub1 : c4 (W.card + 1) ≤ c4 W.card := by interval_cases hk : W.card <;> decide
    omega
  · norm_num at hm12 ⊢
    have h2eq : W.card + 1 + 1 = W.card + 2 := by omega
    rw [h2eq] at hm12
    have hsub2 : c4 (W.card + 2) ≤ c4 (W.card + 1) := by interval_cases hk : W.card <;> decide
    omega

private def K4edges : Finset (Sym2 (Fin 4)) :=
  (Finset.univ : Finset (Fin 4)).offDiag.image (fun p => Sym2.mk p.1 p.2)

private def edgeVerts4 (T : Finset (Sym2 (Fin 4))) : Finset (Fin 4) :=
  Finset.univ.filter (fun v => ∃ e ∈ T, v ∈ e)

private def wAP_fast : ℕ → ℕ → ℕ
  | 0, 0 => 241
  | 0, 1 => 221
  | 0, 2 => 161
  | 1, 0 => 143
  | 1, 1 => 135
  | 1, 2 => 95
  | 2, 0 => 74
  | 2, 1 => 74
  | 2, 2 => 50
  | 3, 0 => 30
  | 3, 1 => 34
  | 3, 2 => 22
  | 4, 0 => 7
  | 4, 1 => 11
  | 4, 2 => 7
  | _, _ => 0

private lemma wAP_eq_fast {k h : ℕ} (hk : k ≤ 4) (hh : h ≤ 2) : wAP k h = wAP_fast k h := by
  interval_cases k <;> interval_cases h <;> decide

private lemma case_A_small_fin4_check :
    ∀ M ∈ (K4edges.powersetCard 5).filter (fun M => s((0 : Fin 4), 1) ∈ M),
      ∑ T ∈ M.powerset,
        wAP (edgeVerts4 T).card
          ((if (0 : Fin 4) ∈ edgeVerts4 T then 1 else 0) +
           (if (1 : Fin 4) ∈ edgeVerts4 T then 1 else 0)) < 1024 := by
  have hterm_eq : ∀ M : Finset (Sym2 (Fin 4)),
      ∑ T ∈ M.powerset,
        wAP (edgeVerts4 T).card
          ((if (0 : Fin 4) ∈ edgeVerts4 T then 1 else 0) +
           (if (1 : Fin 4) ∈ edgeVerts4 T then 1 else 0)) =
      ∑ T ∈ M.powerset,
        wAP_fast (edgeVerts4 T).card
          ((if (0 : Fin 4) ∈ edgeVerts4 T then 1 else 0) +
           (if (1 : Fin 4) ∈ edgeVerts4 T then 1 else 0)) := by
    intro M
    refine Finset.sum_congr rfl (fun T _ => ?_)
    exact wAP_eq_fast (by simpa using Finset.card_le_univ (edgeVerts4 T)) (by split_ifs <;> omega)
  have hK4_eq : K4edges = {s((0 : Fin 4), 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} := by
    decide
  have hK4_card : K4edges.card = 6 := by decide
  intro M hM
  rw [hterm_eq]
  rcases Finset.mem_filter.mp hM with ⟨hM5, h01⟩
  rcases Finset.mem_powersetCard.mp hM5 with ⟨hMK, hMc⟩
  have hdiff_card : (K4edges \ M).card = 1 := by
    rw [Finset.card_sdiff_of_subset hMK, hK4_card, hMc]
  rcases Finset.card_eq_one.mp hdiff_card with ⟨e_miss, he_miss⟩
  have he_in : e_miss ∈ K4edges := by
    have : e_miss ∈ K4edges \ M := by rw [he_miss]; exact Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.mp this).1
  have he_notM : e_miss ∉ M := by
    have : e_miss ∈ K4edges \ M := by rw [he_miss]; exact Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.mp this).2
  have hM_eq : M = K4edges.erase e_miss := by
    ext e
    by_cases h : e = e_miss
    · subst h; simp [he_notM]
    · simp only [Finset.mem_erase, h, ne_eq, not_false_eq_true, true_and]
      constructor
      · exact fun hm => hMK hm
      · intro hk
        by_contra hm
        have : e ∈ K4edges \ M := Finset.mem_sdiff.mpr ⟨hk, hm⟩
        rw [he_miss, Finset.mem_singleton] at this
        exact h this
  rw [hM_eq, hK4_eq]
  rw [hK4_eq] at he_in
  simp only [Finset.mem_insert, Finset.mem_singleton] at he_in
  rcases he_in with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd h01 he_notM
  · decide
  · decide
  · decide
  · decide
  · decide

private lemma case_A_small_bound {v1 v2 : V} (hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0) (hv12 : v1 ≠ v2)
    {R_O : Finset E} (hRO : R_O ⊆ cliqueEdges O0) (hRO5 : R_O.card = 5)
    (he12 : s(v1, v2) ∈ R_O) (hV4 : (edgeVerts R_O).card = 4) :
    ∑ T ∈ R_O.powerset,
      wAP (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) < 1024 := by
  have hv1V : v1 ∈ edgeVerts R_O :=
    Finset.mem_filter.mpr ⟨hv1, s(v1, v2), he12, Sym2.mem_mk_left v1 v2⟩
  have hv2V : v2 ∈ edgeVerts R_O :=
    Finset.mem_filter.mpr ⟨hv2, s(v1, v2), he12, Sym2.mem_mk_right v1 v2⟩
  have hrest_card : (((edgeVerts R_O).erase v1).erase v2).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12.symm, hv2V⟩),
      Finset.card_erase_of_mem hv1V, hV4]
  rcases Finset.card_eq_two.mp hrest_card with ⟨u, w, huw, hrest_eq⟩
  have hu_mem : u ∈ ((edgeVerts R_O).erase v1).erase v2 := by rw [hrest_eq]; simp
  have hw_mem : w ∈ ((edgeVerts R_O).erase v1).erase v2 := by rw [hrest_eq]; simp
  have huV : u ∈ edgeVerts R_O := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu_mem)
  have hwV : w ∈ edgeVerts R_O := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_mem)
  have huv2 : u ≠ v2 := Finset.ne_of_mem_erase hu_mem
  have huv1 : u ≠ v1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu_mem)
  have hwv2 : w ≠ v2 := Finset.ne_of_mem_erase hw_mem
  have hwv1 : w ≠ v1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw_mem)
  let f : Fin 4 → V := ![v1, v2, u, w]
  have hf_inj : Function.Injective f := by
    intro i j hEq
    fin_cases i <;> fin_cases j <;> simp [f] at hEq ⊢
    · exact absurd hEq hv12
    · exact absurd hEq huv1.symm
    · exact absurd hEq hwv1.symm
    · exact absurd hEq hv12.symm
    · exact absurd hEq huv2.symm
    · exact absurd hEq hwv2.symm
    · exact absurd hEq huv1
    · exact absurd hEq huv2
    · exact absurd hEq huw
    · exact absurd hEq hwv1
    · exact absurd hEq hwv2
    · exact absurd hEq huw.symm
  have hf_mem : ∀ i : Fin 4, f i ∈ edgeVerts R_O := by
    intro i; fin_cases i <;> simp [f, hv1V, hv2V, huV, hwV]
  have hf_surj : ∀ v ∈ edgeVerts R_O, ∃ i : Fin 4, f i = v := by
    intro v hv
    by_cases h1 : v = v1
    · exact ⟨0, by simp [f, h1]⟩
    · by_cases h2 : v = v2
      · exact ⟨1, by simp [f, h2]⟩
      · have : v ∈ ((edgeVerts R_O).erase v1).erase v2 :=
          Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hv⟩⟩
        rw [hrest_eq, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
  let fE : Sym2 (Fin 4) → E := Sym2.map f
  have hfE_inj : Function.Injective fE := Sym2.map.injective hf_inj
  set M : Finset (Sym2 (Fin 4)) := K4edges.filter (fun e => fE e ∈ R_O)
  have hR_O_eq : R_O = M.image fE := by
    ext e
    simp only [Finset.mem_image, M, Finset.mem_filter]
    constructor
    · intro he
      rcases mem_cliqueEdges_iff.mp (hRO he) with ⟨a, ha, b, hb, hab, rfl⟩
      have haV : a ∈ edgeVerts R_O := Finset.mem_filter.mpr ⟨ha, s(a, b), he, Sym2.mem_mk_left a b⟩
      have hbV : b ∈ edgeVerts R_O := Finset.mem_filter.mpr ⟨hb, s(a, b), he, Sym2.mem_mk_right a b⟩
      rcases hf_surj a haV with ⟨i, rfl⟩
      rcases hf_surj b hbV with ⟨j, rfl⟩
      have hij : i ≠ j := fun h => hab (by rw [h])
      refine ⟨s(i, j), ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩, rfl⟩
      · exact he
    · rintro ⟨_, ⟨_, h⟩, rfl⟩; exact h
  have hM_mem : M ∈ (K4edges.powersetCard 5).filter (fun M => s((0 : Fin 4), 1) ∈ M) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · rw [← Finset.card_image_of_injective M hfE_inj, ← hR_O_eq, hRO5]
    · refine Finset.mem_filter.mpr ⟨by decide, ?_⟩
      simpa [fE, f] using he12
  have hpow_eq : R_O.powerset = M.powerset.image (fun T => T.image fE) := by
    rw [hR_O_eq, Finset.powerset_image]
  rw [hpow_eq, Finset.sum_image]
  · have hterm : ∀ T ∈ M.powerset,
        wAP (edgeVerts (T.image fE)).card
          ((if v1 ∈ edgeVerts (T.image fE) then 1 else 0) +
           (if v2 ∈ edgeVerts (T.image fE) then 1 else 0)) =
        wAP (edgeVerts4 T).card
          ((if (0 : Fin 4) ∈ edgeVerts4 T then 1 else 0) +
           (if (1 : Fin 4) ∈ edgeVerts4 T then 1 else 0)) := by
      intro T _
      have hEV : edgeVerts (T.image fE) = (edgeVerts4 T).image f := by
        ext v
        simp only [edgeVerts, edgeVerts4, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, _, ⟨e, heT, rfl⟩, hve⟩
          rcases Sym2.mem_map.mp hve with ⟨i, hi, rfl⟩
          exact ⟨i, ⟨e, heT, hi⟩, rfl⟩
        · rintro ⟨i, ⟨e, heT, hi⟩, rfl⟩
          exact ⟨edgeVerts_subset_O0 R_O (hf_mem i), fE e, ⟨e, heT, rfl⟩, Sym2.mem_map.mpr ⟨i, hi, rfl⟩⟩
      rw [hEV, Finset.card_image_of_injective _ hf_inj]
      have h0 : v1 ∈ (edgeVerts4 T).image f ↔ (0 : Fin 4) ∈ edgeVerts4 T := by
        constructor
        · intro hm; rcases Finset.mem_image.mp hm with ⟨i, hi, heq⟩
          have : i = 0 := hf_inj (by simpa [f] using heq)
          rwa [← this]
        · intro hi; exact Finset.mem_image.mpr ⟨0, hi, rfl⟩
      have h1 : v2 ∈ (edgeVerts4 T).image f ↔ (1 : Fin 4) ∈ edgeVerts4 T := by
        constructor
        · intro hm; rcases Finset.mem_image.mp hm with ⟨i, hi, heq⟩
          have : i = 1 := hf_inj (by simpa [f] using heq)
          rwa [← this]
        · intro hi; exact Finset.mem_image.mpr ⟨1, hi, rfl⟩
      simp [h0, h1]
    rw [Finset.sum_congr rfl hterm]
    exact case_A_small_fin4_check M hM_mem
  · intro T1 _ T2 _ hEq
    exact Finset.image_injective hfE_inj hEq

/-! ### Case A (`P = ∅`): exact weight `wA` and `innerA` -/

private def wA (k h : ℕ) : ℕ :=
  c5 k + (4 + h) * c4 k + (2 - h) * c4 (k + 1) + c4 (k + 2 - h)

private lemma wA_mono_k {k1 k2 h : ℕ} (hk : k1 ≤ k2) (hh : h ≤ 2) :
    wA k2 h ≤ wA k1 h := by
  by_cases h1 : k1 ≤ 6 <;> by_cases h2 : k2 ≤ 6
  · interval_cases k1 <;> interval_cases k2 <;> interval_cases h <;> first | omega | decide
  · have : wA k2 h = 0 := by unfold wA c5 c4; split_ifs <;> omega
    omega
  · omega
  · have : wA k2 h = 0 := by unfold wA c5 c4; split_ifs <;> omega
    omega

private lemma wA_mono_h {k h1 h2 : ℕ} (hh : h1 ≤ h2) (hh2 : h2 ≤ 2) :
    wA k h1 ≤ wA k h2 := by
  have hh1 : h1 ≤ 2 := by omega
  by_cases hk : k ≤ 6
  · interval_cases k <;> interval_cases h1 <;> interval_cases h2 <;> first | omega | decide
  · have : wA k h1 = 0 := by unfold wA c5 c4; split_ifs <;> omega
    omega

private lemma mP_case_A_empty {F : Finset E} {sStar v1 v2 : V}
    (hsStar : sStar ∈ S0) (hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0) (hv12 : v1 ≠ v2)
    (hRC : (K11 \ (F ∪ cliqueEdges S0)) \ cliqueEdges O0 = {s(sStar, v1), s(sStar, v2)})
    {A : Finset V} (hA : A ⊆ O0) :
    mP F ∅ A = 4 + (if v1 ∈ A then 1 else 0) + (if v2 ∈ A then 1 else 0) +
      (if v1 ∈ A ∧ v2 ∈ A then 1 else 0) := by
  unfold mP
  have hfilt : S0.filter (fun s => ∀ p ∈ (∅ : Finset (E × E)),
      ¬ (p.1 ∈ cliqueEdges (insert s A) ∧ p.2 ∈ cliqueEdges (insert s A))) = S0 := by simp
  rw [hfilt]
  have hterm : ∀ s ∈ S0,
      2 ^ ((A.image (fun v => s(s, v))) \ (F \ pairEdges ∅)).card =
        if s = sStar then 2 ^ ((if v1 ∈ A then 1 else 0) + (if v2 ∈ A then 1 else 0)) else 1 := by
    intro s hs
    have hpe : pairEdges ∅ = ∅ := by simp [pairEdges]
    rw [hpe, Finset.sdiff_empty, card_cross_sdiff_F hs hA, hRC]
    by_cases hss : s = sStar
    · subst hss
      have hset : A.filter (fun v => s(s, v) ∈ ({s(s, v1), s(s, v2)} : Finset E)) =
          A.filter (fun v => v = v1 ∨ v = v2) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hvA, h | h⟩
          · exact ⟨hvA, Or.inl ((cross_edge_eq_iff hsStar hsStar (hA hvA) hv1).mp h).2⟩
          · exact ⟨hvA, Or.inr ((cross_edge_eq_iff hsStar hsStar (hA hvA) hv2).mp h).2⟩
        · rintro ⟨hvA, rfl | rfl⟩
          · exact ⟨hvA, Or.inl rfl⟩
          · exact ⟨hvA, Or.inr rfl⟩
      rw [hset]; simp only [ite_true]
      congr 1
      by_cases h1 : v1 ∈ A <;> by_cases h2 : v2 ∈ A
      · have : A.filter (fun v => v = v1 ∨ v = v2) = {v1, v2} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (rfl | rfl) <;> [exact ⟨h1, Or.inl rfl⟩; exact ⟨h2, Or.inr rfl⟩]
        rw [this, Finset.card_pair hv12]; simp [h1, h2]
      · have : A.filter (fun v => v = v1 ∨ v = v2) = {v1} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl⟩; rfl; exact absurd hv h2
          · rintro rfl; exact ⟨h1, Or.inl rfl⟩
        rw [this]; simp [h1, h2]
      · have : A.filter (fun v => v = v1 ∨ v = v2) = {v2} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl⟩; exact absurd hv h1; rfl
          · rintro rfl; exact ⟨h2, Or.inr rfl⟩
        rw [this]; simp [h1, h2]
      · have : A.filter (fun v => v = v1 ∨ v = v2) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hv, rfl | rfl⟩ <;> [exact h1 hv; exact h2 hv]
        rw [this]; simp [h1, h2]
    · have hset : A.filter (fun v => s(s, v) ∈ ({s(sStar, v1), s(sStar, v2)} : Finset E)) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨hvA, h | h⟩
        · exact hss ((cross_edge_eq_iff hs hsStar (hA hvA) hv1).mp h).1
        · exact hss ((cross_edge_eq_iff hs hsStar (hA hvA) hv2).mp h).1
      rw [hset]; simp [hss]
  rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hsStar]
  have hrest : ∑ x ∈ S0.erase sStar,
      (if x = sStar then 2 ^ ((if v1 ∈ A then 1 else 0) + (if v2 ∈ A then 1 else 0)) else 1) = 3 := by
    have h1 : ∀ x ∈ S0.erase sStar,
        (if x = sStar then 2 ^ ((if v1 ∈ A then 1 else 0) + (if v2 ∈ A then 1 else 0)) else 1) = 1 := by
      intro x hx; simp [Finset.ne_of_mem_erase hx]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hsStar, card_S0]
  rw [hrest]; simp only [ite_true]
  by_cases h1 : v1 ∈ A <;> by_cases h2 : v2 ∈ A <;> simp [h1, h2]

private lemma weight_A {v1 v2 : V} (hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0) (hv12 : v1 ≠ v2)
    {W : Finset V} (hW : W ⊆ O0) :
    ((O0.powersetCard 5).filter (fun Q => W ⊆ Q)).card +
      ∑ A ∈ (O0.powersetCard 4).filter (fun A => W ⊆ A),
        (4 + (if v1 ∈ A then 1 else 0) + (if v2 ∈ A then 1 else 0) +
          (if v1 ∈ A ∧ v2 ∈ A then 1 else 0)) =
      wA W.card ((if v1 ∈ W then 1 else 0) + (if v2 ∈ W then 1 else 0)) := by
  rw [card_O0_powersetCard5_superset hW, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one,
    card_O0_powersetCard4_superset hW,
    card_O0_powersetCard4_superset_mem hW hv1,
    card_O0_powersetCard4_superset_mem hW hv2,
    card_O0_powersetCard4_superset_mem2 hW hv1 hv2 hv12]
  unfold wA
  by_cases h1 : v1 ∈ W <;> by_cases h2 : v2 ∈ W <;> simp [h1, h2] <;> ring

private lemma binom_sum_shift_le (f : ℕ → ℕ) (hdec : ∀ a b, a ≤ b → f b ≤ f a) (r : ℕ) :
    ∑ k ∈ Finset.range (r + 2), ((r + 1).choose k) * f k ≤
      2 * ∑ k ∈ Finset.range (r + 1), (r.choose k) * f k := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul]
  have hstep : ∑ k ∈ Finset.range (r + 1), ((r + 1).choose (k + 1)) * f (k + 1) =
      ∑ k ∈ Finset.range (r + 1), (r.choose k) * f (k + 1) +
      ∑ k ∈ Finset.range (r + 1), (r.choose (k + 1)) * f (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.choose_succ_succ, add_mul]
  rw [hstep]
  have h1 : ∑ k ∈ Finset.range (r + 1), (r.choose k) * f (k + 1) ≤
      ∑ k ∈ Finset.range (r + 1), (r.choose k) * f k :=
    Finset.sum_le_sum (fun k _ => Nat.mul_le_mul_left _ (hdec k (k + 1) (Nat.le_succ k)))
  have h2 : f 0 + ∑ k ∈ Finset.range (r + 1), (r.choose (k + 1)) * f (k + 1) =
      ∑ k ∈ Finset.range (r + 1), (r.choose k) * f k := by
    rw [Finset.sum_range_succ' (fun k => r.choose k * f k) r]
    simp only [Nat.choose_zero_right, one_mul]
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r), zero_mul, add_zero, add_comm]
  omega

private def sumRange : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

private lemma finset_sum_range_eq_sumRange (n : ℕ) (f : ℕ → ℕ) :
    ∑ s ∈ Finset.range n, f s = sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [Finset.sum_range_succ, sumRange, ih]

private def innerA (e12 d0p b2 w1 m : ℕ) : ℕ :=
  let s0 := wA w1 b2 + (2 ^ m - 1) * wA (w1 + 1) (1 + b2) +
    2 ^ m * sumRange (d0p - m) (fun s => ((d0p - m).choose (s + 1)) * wA (w1 + 2 + s) (1 + b2))
  if e12 = 0 then s0
  else s0 + 2 ^ m * wA (w1 + 2 - b2) 2 +
    2 ^ m * sumRange (d0p - m) (fun s => ((d0p - m).choose (s + 1)) * wA (w1 + 2 - b2 + (s + 1)) 2)

private lemma innerA_mono_m_step {e12 d0p b2 w1 m : ℕ} (hm : m < d0p) (hb2 : b2 ≤ 1) :
    innerA e12 d0p b2 w1 m ≤ innerA e12 d0p b2 w1 (m + 1) := by
  set r := d0p - (m + 1) with hr_def
  have hr1 : d0p - m = r + 1 := by omega
  have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [pow_succ]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hs0 :
      (2 ^ m - 1) * wA (w1 + 1) (1 + b2) +
        2 ^ m * ∑ s ∈ Finset.range (r + 1), ((r + 1).choose (s + 1)) * wA (w1 + 2 + s) (1 + b2) ≤
      (2 ^ (m + 1) - 1) * wA (w1 + 1) (1 + b2) +
        2 ^ (m + 1) * ∑ s ∈ Finset.range r, (r.choose (s + 1)) * wA (w1 + 2 + s) (1 + b2) := by
    let f : ℕ → ℕ := fun k => wA (w1 + 1 + k) (1 + b2)
    have hdec : ∀ a b, a ≤ b → f b ≤ f a := fun a b hab => wA_mono_k (by omega) (by omega)
    have hsh := binom_sum_shift_le f hdec r
    have hlhs : ∑ k ∈ Finset.range (r + 2), ((r + 1).choose k) * f k =
        wA (w1 + 1) (1 + b2) +
        ∑ s ∈ Finset.range (r + 1), ((r + 1).choose (s + 1)) * wA (w1 + 2 + s) (1 + b2) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.choose_zero_right, one_mul, f, add_zero]
      congr 1; refine Finset.sum_congr rfl (fun s _ => ?_); congr 2; omega
    have hrhs : ∑ k ∈ Finset.range (r + 1), (r.choose k) * f k =
        wA (w1 + 1) (1 + b2) +
        ∑ s ∈ Finset.range r, (r.choose (s + 1)) * wA (w1 + 2 + s) (1 + b2) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.choose_zero_right, one_mul, f, add_zero]
      congr 1; refine Finset.sum_congr rfl (fun s _ => ?_); congr 2; omega
    rw [hlhs, hrhs] at hsh
    have hmul := Nat.mul_le_mul_left (2 ^ m) hsh
    have hsub1 : (2 ^ m - 1) * wA (w1 + 1) (1 + b2) + wA (w1 + 1) (1 + b2) =
        2 ^ m * wA (w1 + 1) (1 + b2) := by
      rw [← add_one_mul, Nat.sub_add_cancel hpos]
    have hsub2 : (2 ^ (m + 1) - 1) * wA (w1 + 1) (1 + b2) + wA (w1 + 1) (1 + b2) =
        2 ^ (m + 1) * wA (w1 + 1) (1 + b2) := by
      have hpos2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
      rw [← add_one_mul, Nat.sub_add_cancel hpos2]
    rw [hpow] at hsub2 ⊢
    rw [Nat.mul_add (2 ^ m), Nat.mul_add 2, Nat.mul_add (2 ^ m), ← mul_assoc, ← mul_assoc] at hmul
    omega
  have hs1 :
      2 ^ m * wA (w1 + 2 - b2) 2 +
        2 ^ m * ∑ s ∈ Finset.range (r + 1), ((r + 1).choose (s + 1)) * wA (w1 + 2 - b2 + (s + 1)) 2 ≤
      2 ^ (m + 1) * wA (w1 + 2 - b2) 2 +
        2 ^ (m + 1) * ∑ s ∈ Finset.range r, (r.choose (s + 1)) * wA (w1 + 2 - b2 + (s + 1)) 2 := by
    let f : ℕ → ℕ := fun k => wA (w1 + 2 - b2 + k) 2
    have hdec : ∀ a b, a ≤ b → f b ≤ f a := fun a b hab => wA_mono_k (by omega) (by omega)
    have hsh := binom_sum_shift_le f hdec r
    have hlhs : ∑ k ∈ Finset.range (r + 2), ((r + 1).choose k) * f k =
        wA (w1 + 2 - b2) 2 +
        ∑ s ∈ Finset.range (r + 1), ((r + 1).choose (s + 1)) * wA (w1 + 2 - b2 + (s + 1)) 2 := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.choose_zero_right, one_mul, f, add_zero]
    have hrhs : ∑ k ∈ Finset.range (r + 1), (r.choose k) * f k =
        wA (w1 + 2 - b2) 2 +
        ∑ s ∈ Finset.range r, (r.choose (s + 1)) * wA (w1 + 2 - b2 + (s + 1)) 2 := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.choose_zero_right, one_mul, f, add_zero]
    rw [hlhs, hrhs] at hsh
    have hmul := Nat.mul_le_mul_left (2 ^ m) hsh
    rw [hpow]
    rw [Nat.mul_add (2 ^ m), Nat.mul_add 2, Nat.mul_add (2 ^ m), ← mul_assoc, ← mul_assoc] at hmul
    omega
  unfold innerA
  simp only [hr1, ← hr_def, ← finset_sum_range_eq_sumRange]
  split_ifs <;> omega

private lemma innerA_mono_m {e12 d0p b2 w1 m1 m2 : ℕ} (hm : m1 ≤ m2) (hm2 : m2 ≤ d0p) (hb2 : b2 ≤ 1) :
    innerA e12 d0p b2 w1 m1 ≤ innerA e12 d0p b2 w1 m2 := by
  induction m2 with
  | zero =>
    have : m1 = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    by_cases h : m1 = k + 1
    · subst h; exact le_rfl
    · exact (ih (by omega) (by omega)).trans (innerA_mono_m_step (by omega) hb2)

private lemma innerA_mono_w1 {e12 d0p b2 w1a w1b m : ℕ} (hw : w1a ≤ w1b) (hb2 : b2 ≤ 1) :
    innerA e12 d0p b2 w1b m ≤ innerA e12 d0p b2 w1a m := by
  unfold innerA
  simp only [← finset_sum_range_eq_sumRange]
  have hs0 :
      wA w1b b2 + (2 ^ m - 1) * wA (w1b + 1) (1 + b2) +
        2 ^ m * ∑ s ∈ Finset.range (d0p - m), ((d0p - m).choose (s + 1)) * wA (w1b + 2 + s) (1 + b2) ≤
      wA w1a b2 + (2 ^ m - 1) * wA (w1a + 1) (1 + b2) +
        2 ^ m * ∑ s ∈ Finset.range (d0p - m), ((d0p - m).choose (s + 1)) * wA (w1a + 2 + s) (1 + b2) := by
    refine Nat.add_le_add (Nat.add_le_add (wA_mono_k hw (by omega))
      (Nat.mul_le_mul_left _ (wA_mono_k (by omega) (by omega)))) ?_
    refine Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun s _ => ?_))
    exact Nat.mul_le_mul_left _ (wA_mono_k (by omega) (by omega))
  split_ifs
  · exact hs0
  · refine Nat.add_le_add (Nat.add_le_add hs0 (Nat.mul_le_mul_left _ (wA_mono_k (by omega) (by omega)))) ?_
    refine Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun s _ => ?_))
    exact Nat.mul_le_mul_left _ (wA_mono_k (by omega) (by omega))

/-! ### Sum over `R0` (edges incident to `v1`, excluding `s(v1, v2)`) for Case A1 & A2 -/

private lemma card_other_verts_eq {v1 : V} (_hv1 : v1 ∈ O0) {R0 : Finset E}
    (hR0 : R0 ⊆ cliqueEdges O0) (hR0_v1 : ∀ e ∈ R0, v1 ∈ e) {T0 : Finset E} (hT0 : T0 ⊆ R0) :
    ((edgeVerts T0).erase v1).card = T0.card := by
  have hbij : T0 = ((edgeVerts T0).erase v1).image (fun u => s(v1, u)) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_erase, edgeVerts, Finset.mem_filter]
    constructor
    · intro he
      rcases mem_cliqueEdges_iff.mp (hR0 (hT0 he)) with ⟨a, ha, b, hb, hab, rfl⟩
      rcases Sym2.mem_iff.mp (hR0_v1 s(a, b) (hT0 he)) with hv1a | hv1b
      · subst hv1a; exact ⟨b, ⟨hab.symm, hb, s(v1, b), he, Sym2.mem_mk_right v1 b⟩, rfl⟩
      · subst hv1b; exact ⟨a, ⟨hab, ha, s(a, v1), he, Sym2.mem_mk_left a v1⟩, Sym2.eq_swap⟩
    · rintro ⟨u, ⟨huv, _, e', he', hue'⟩, rfl⟩
      have hv1e' := hR0_v1 e' (hT0 he')
      rcases mem_cliqueEdges_iff.mp (hR0 (hT0 he')) with ⟨a, _, b, _, _, he'eq⟩
      subst he'eq
      rcases Sym2.mem_iff.mp hv1e' with ha | hb <;>
        rcases Sym2.mem_iff.mp hue' with hu1 | hu2
      · exact absurd (hu1.trans ha.symm) huv
      · rw [ha, hu2]; exact he'
      · rw [hb, hu1, Sym2.eq_swap]; exact he'
      · exact absurd (hu2.trans hb.symm) huv
  conv_rhs => rw [hbij]
  rw [Finset.card_image_of_injOn]
  intro u1 _ u2 _ hEq
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact h
  · exact h2.trans h1

private lemma sum_powerset_erase_empty_card {α : Type*} [DecidableEq α]
    (S : Finset α) (f : ℕ → ℕ) :
    ∑ T ∈ S.powerset.erase ∅, f T.card =
      ∑ s ∈ Finset.range S.card, (S.card.choose (s + 1)) * f (s + 1) := by
  have hpart : S.powerset.erase ∅ =
      (Finset.range S.card).biUnion (fun s => S.powersetCard (s + 1)) := by
    ext T; simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hne, hsub⟩
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hle : T.card ≤ S.card := Finset.card_le_card hsub
      exact ⟨T.card - 1, by omega, hsub, by omega⟩
    · rintro ⟨s, _, hsub, hcard⟩
      exact ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)), hsub⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    have hterm : ∀ T ∈ S.powersetCard (s + 1), f T.card = f (s + 1) := by
      intro T hT; rw [(Finset.mem_powersetCard.mp hT).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  · intro s1 _ s2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro T h1 h2
    have := (Finset.mem_powersetCard.mp h1).2
    have := (Finset.mem_powersetCard.mp h2).2
    omega

private lemma sum_T0_le_innerA0 {v1 v2 : V} (hv1 : v1 ∈ O0) (hv12 : v1 ≠ v2)
    {R0 R1 : Finset E} (hR0 : R0 ⊆ cliqueEdges O0) (_hR1 : R1 ⊆ cliqueEdges O0)
    (hR0_v1 : ∀ e ∈ R0, v1 ∈ e) (hR0_no12 : s(v1, v2) ∉ R0)
    (hR1_v1 : ∀ e ∈ R1, v1 ∉ e)
    {T1 : Finset E} (hT1 : T1 ⊆ R1) :
    let W1 := edgeVerts T1
    let N0 := (edgeVerts R0).erase v1
    let b2 := if v2 ∈ W1 then 1 else 0
    ∑ T0 ∈ R0.powerset,
      wA (edgeVerts (T0 ∪ T1)).card
        ((if v1 ∈ edgeVerts (T0 ∪ T1) then 1 else 0) +
         (if v2 ∈ edgeVerts (T0 ∪ T1) then 1 else 0)) ≤
      innerA 0 R0.card b2 W1.card (N0 ∩ W1).card := by
  intro W1 N0 b2
  have hv1_not_W1 : v1 ∉ W1 := by
    intro h; rcases Finset.mem_filter.mp h with ⟨_, e, heT1, hv1e⟩
    exact hR1_v1 e (hT1 heT1) hv1e
  have hv2_not_R0 : ∀ e ∈ R0, v2 ∉ e := by
    intro e he hv2e
    have hv1e := hR0_v1 e he
    rcases mem_cliqueEdges_iff.mp (hR0 he) with ⟨a, _, b, _, _, rfl⟩
    rcases Sym2.mem_iff.mp hv1e with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hv2e with rfl | rfl
    · exact hv12 rfl
    · exact hR0_no12 he
    · rw [Sym2.eq_swap] at he; exact hR0_no12 he
    · exact hv12 rfl
  have hv2_iff : ∀ T0 ⊆ R0, v2 ∈ edgeVerts (T0 ∪ T1) ↔ v2 ∈ W1 := by
    intro T0 hT0
    rw [edgeVerts_union, Finset.mem_union]
    constructor
    · rintro (h | h)
      · rcases Finset.mem_filter.mp h with ⟨_, e, he, hv2e⟩
        exact absurd hv2e (hv2_not_R0 e (hT0 he))
      · exact h
    · exact Or.inr
  -- Partition R0 into R0_in (other endpoint in W1) and R0_out (other endpoint not in W1)
  set R0_in := R0.filter (fun e => ∃ u ∈ W1, u ∈ e)
  set R0_out := R0.filter (fun e => ¬ ∃ u ∈ W1, u ∈ e)
  have hdisj_io : Disjoint R0_in R0_out := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion_io : R0_in ∪ R0_out = R0 := filter_union_filter_not _ _
  have hcard_io : R0_in.card + R0_out.card = R0.card := by
    rw [← Finset.card_union_of_disjoint hdisj_io, hunion_io]
  have hR0_in_card : R0_in.card = (N0 ∩ W1).card := by
    have hbij : R0_in = (N0 ∩ W1).image (fun u => s(v1, u)) := by
      ext e; simp only [R0_in, N0, Finset.mem_filter, Finset.mem_image, Finset.mem_inter,
        Finset.mem_erase, edgeVerts]
      constructor
      · rintro ⟨heR0, u, huW1, hue⟩
        have hv1e := hR0_v1 e heR0
        rcases mem_cliqueEdges_iff.mp (hR0 heR0) with ⟨a, ha, b, hb, hab, rfl⟩
        rcases Sym2.mem_iff.mp hv1e with h1 | h2 <;> rcases Sym2.mem_iff.mp hue with hu1 | hu2
        · exact absurd (hu1.trans h1.symm ▸ huW1) hv1_not_W1
        · exact ⟨u, ⟨⟨by rw [hu2, h1]; exact hab.symm, hu2 ▸ hb, s(a, b), heR0, hue⟩, huW1⟩, by rw [h1, hu2]⟩
        · exact ⟨u, ⟨⟨by rw [hu1, h2]; exact hab, hu1 ▸ ha, s(a, b), heR0, hue⟩, huW1⟩, by rw [h2, hu1, Sym2.eq_swap]⟩
        · exact absurd (hu2.trans h2.symm ▸ huW1) hv1_not_W1
      · rintro ⟨u, ⟨⟨huv, _, e', he'R0, hue'⟩, huW1⟩, rfl⟩
        have hv1e' := hR0_v1 e' he'R0
        rcases mem_cliqueEdges_iff.mp (hR0 he'R0) with ⟨a, _, b, _, _, he'eq⟩
        subst he'eq
        have heq : s(v1, u) = s(a, b) := by
          rcases Sym2.mem_iff.mp hv1e' with ha | hb <;> rcases Sym2.mem_iff.mp hue' with hu1 | hu2
          · exact absurd (hu1.trans ha.symm) huv
          · rw [ha, hu2]
          · rw [hb, hu1, Sym2.eq_swap]
          · exact absurd (hu2.trans hb.symm) huv
        exact ⟨heq ▸ he'R0, u, huW1, Sym2.mem_mk_right v1 u⟩
    rw [hbij, Finset.card_image_of_injOn]
    intro u1 _ u2 _ hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hTin_sub_W1 : ∀ Tin ⊆ R0_in, (edgeVerts Tin).erase v1 ⊆ W1 := by
    intro Tin hTin x hx
    rcases Finset.mem_erase.mp hx with ⟨hxv1, hxEV⟩
    rcases Finset.mem_filter.mp hxEV with ⟨_, e, heTin, hxe⟩
    rcases Finset.mem_filter.mp (hTin heTin) with ⟨heR0, u, huW1, hue⟩
    have hv1e := hR0_v1 e heR0
    rcases mem_cliqueEdges_iff.mp (hR0 heR0) with ⟨a, _, b, _, _, rfl⟩
    rcases Sym2.mem_iff.mp hv1e with ha | hb <;> rcases Sym2.mem_iff.mp hue with hu1 | hu2 <;>
      rcases Sym2.mem_iff.mp hxe with hx1 | hx2
    · exact absurd (hx1.trans ha.symm) hxv1
    · exact absurd (hu1.trans ha.symm ▸ huW1) hv1_not_W1
    · exact absurd (hx1.trans ha.symm) hxv1
    · exact (hx2.trans hu2.symm) ▸ huW1
    · exact (hx1.trans hu1.symm) ▸ huW1
    · exact absurd (hx2.trans hb.symm) hxv1
    · exact absurd (hu2.trans hb.symm ▸ huW1) hv1_not_W1
    · exact absurd (hx2.trans hb.symm) hxv1
  have hTout_disj : ∀ Tout ⊆ R0_out, Disjoint ((edgeVerts Tout).erase v1) W1 := by
    intro Tout hTout; rw [Finset.disjoint_left]; intro x hx hxW1
    rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase hx) with ⟨_, e, heTout, hxe⟩
    exact (Finset.mem_filter.mp (hTout heTout)).2 ⟨x, hxW1, hxe⟩
  have hpow_bij : R0.powerset = (R0_out.powerset ×ˢ R0_in.powerset).image (fun p => p.2 ∪ p.1) := by
    ext T; simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hT; refine ⟨T ∩ R0_out, T ∩ R0_in, ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
      rw [← Finset.inter_union_distrib_left, hunion_io, Finset.inter_eq_left.mpr hT]
    · rintro ⟨Tout, Tin, ⟨ho, hi⟩, rfl⟩; rw [← hunion_io]; exact Finset.union_subset_union hi ho
  have hpow_inj : Set.InjOn (fun p : Finset E × Finset E => p.2 ∪ p.1)
      ((R0_out.powerset ×ˢ R0_in.powerset : Finset (Finset E × Finset E)) : Set (Finset E × Finset E)) := by
    rintro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 hEq
    have hA1 : A1 ⊆ R0_out := Finset.mem_powerset.mp (Finset.mem_product.mp h1).1
    have hB1 : B1 ⊆ R0_in := Finset.mem_powerset.mp (Finset.mem_product.mp h1).2
    have hA2 : A2 ⊆ R0_out := Finset.mem_powerset.mp (Finset.mem_product.mp h2).1
    have hB2 : B2 ⊆ R0_in := Finset.mem_powerset.mp (Finset.mem_product.mp h2).2
    have h1' : B1 = B2 := by
      have := congrArg (fun X => X ∩ R0_in) hEq
      simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB1, Finset.inter_eq_left.mpr hB2,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_io.symm.mono_left hA1),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_io.symm.mono_left hA2), Finset.union_empty] at this
      exact this
    have h2' : A1 = A2 := by
      have := congrArg (fun X => X ∩ R0_out) hEq
      simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA1, Finset.inter_eq_left.mpr hA2,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_io.mono_left hB1),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_io.mono_left hB2), Finset.empty_union] at this
      exact this
    exact Prod.ext h2' h1'
  rw [hpow_bij, Finset.sum_image hpow_inj, Finset.sum_product]
  have hempty_out : (∅ : Finset E) ∈ R0_out.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hempty_in : (∅ : Finset E) ∈ R0_in.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.add_sum_erase _ _ hempty_out]
  have hTout_empty :
      ∑ Tin ∈ R0_in.powerset,
        wA (edgeVerts (Tin ∪ ∅ ∪ T1)).card
          ((if v1 ∈ edgeVerts (Tin ∪ ∅ ∪ T1) then 1 else 0) +
           (if v2 ∈ edgeVerts (Tin ∪ ∅ ∪ T1) then 1 else 0)) =
      wA W1.card b2 + (2 ^ R0_in.card - 1) * wA (W1.card + 1) (1 + b2) := by
    rw [← Finset.add_sum_erase _ _ hempty_in]
    congr 1
    · rw [Finset.union_empty, Finset.empty_union]
      change wA W1.card ((if v1 ∈ W1 then 1 else 0) + (if v2 ∈ W1 then 1 else 0)) = _
      simp [hv1_not_W1, b2]
    · have hterm : ∀ Tin ∈ R0_in.powerset.erase ∅,
          wA (edgeVerts (Tin ∪ ∅ ∪ T1)).card
            ((if v1 ∈ edgeVerts (Tin ∪ ∅ ∪ T1) then 1 else 0) +
             (if v2 ∈ edgeVerts (Tin ∪ ∅ ∪ T1) then 1 else 0)) = wA (W1.card + 1) (1 + b2) := by
        intro Tin hTin
        have hTin_sub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hTin)
        have hTinR : Tin ⊆ R0 := hTin_sub.trans (Finset.filter_subset _ _)
        rcases Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hTin) with ⟨e0, he0⟩
        have hv1_in : v1 ∈ edgeVerts (Tin ∪ ∅ ∪ T1) := by
          rw [Finset.union_empty, edgeVerts_union]
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv1, e0, he0, hR0_v1 e0 (hTinR he0)⟩)
        have hU_erase : (edgeVerts (Tin ∪ ∅ ∪ T1)).erase v1 = W1 := by
          rw [Finset.union_empty, edgeVerts_union, Finset.erase_union_distrib,
            Finset.erase_eq_of_notMem hv1_not_W1, Finset.union_eq_right.mpr (hTin_sub_W1 Tin hTin_sub)]
        have hcard : (edgeVerts (Tin ∪ ∅ ∪ T1)).card = W1.card + 1 := by
          have := Finset.card_erase_add_one hv1_in; rw [hU_erase] at this; exact this.symm
        rw [Finset.union_empty] at hv1_in hcard ⊢
        simp only [hv1_in, ite_true, hv2_iff Tin hTinR, hcard, b2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem hempty_in, Finset.card_powerset]
  have hTout_ne :
      ∑ Tout ∈ R0_out.powerset.erase ∅, ∑ Tin ∈ R0_in.powerset,
        wA (edgeVerts (Tin ∪ Tout ∪ T1)).card
          ((if v1 ∈ edgeVerts (Tin ∪ Tout ∪ T1) then 1 else 0) +
           (if v2 ∈ edgeVerts (Tin ∪ Tout ∪ T1) then 1 else 0)) =
      2 ^ R0_in.card * ∑ s ∈ Finset.range (R0.card - R0_in.card),
        ((R0.card - R0_in.card).choose (s + 1)) * wA (W1.card + 2 + s) (1 + b2) := by
    have hinner : ∀ Tout ∈ R0_out.powerset.erase ∅,
        ∑ Tin ∈ R0_in.powerset,
          wA (edgeVerts (Tin ∪ Tout ∪ T1)).card
            ((if v1 ∈ edgeVerts (Tin ∪ Tout ∪ T1) then 1 else 0) +
             (if v2 ∈ edgeVerts (Tin ∪ Tout ∪ T1) then 1 else 0)) =
        2 ^ R0_in.card * wA (W1.card + 1 + Tout.card) (1 + b2) := by
      intro Tout hTout
      have hTout_sub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hTout)
      have hToutR : Tout ⊆ R0 := hTout_sub.trans (Finset.filter_subset _ _)
      rcases Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hTout) with ⟨e0, he0⟩
      have hterm : ∀ Tin ∈ R0_in.powerset,
          wA (edgeVerts (Tin ∪ Tout ∪ T1)).card
            ((if v1 ∈ edgeVerts (Tin ∪ Tout ∪ T1) then 1 else 0) +
             (if v2 ∈ edgeVerts (Tin ∪ Tout ∪ T1) then 1 else 0)) =
          wA (W1.card + 1 + Tout.card) (1 + b2) := by
        intro Tin hTin
        have hTin_sub := Finset.mem_powerset.mp hTin
        have hTinR : Tin ⊆ R0 := hTin_sub.trans (Finset.filter_subset _ _)
        have hv1_in : v1 ∈ edgeVerts (Tin ∪ Tout ∪ T1) := by
          rw [edgeVerts_union, edgeVerts_union]
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hv1, e0, he0, hR0_v1 e0 (hToutR he0)⟩))
        have hU_erase : (edgeVerts (Tin ∪ Tout ∪ T1)).erase v1 = (edgeVerts Tout).erase v1 ∪ W1 := by
          rw [edgeVerts_union, edgeVerts_union, Finset.erase_union_distrib, Finset.erase_union_distrib,
            Finset.erase_eq_of_notMem hv1_not_W1]
          ext x; simp only [Finset.mem_union]
          constructor
          · rintro ((h | h) | h)
            · exact Or.inr (hTin_sub_W1 Tin hTin_sub h)
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
        have hcard : (edgeVerts (Tin ∪ Tout ∪ T1)).card = W1.card + 1 + Tout.card := by
          have h1 := Finset.card_erase_add_one hv1_in
          rw [hU_erase, Finset.card_union_of_disjoint (hTout_disj Tout hTout_sub),
            card_other_verts_eq hv1 hR0 hR0_v1 hToutR] at h1
          omega
        simp only [hv1_in, ite_true, hv2_iff (Tin ∪ Tout) (Finset.union_subset hTinR hToutR), hcard, b2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powerset]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hR0_out_eq : R0_out.card = R0.card - R0_in.card := by omega
    have hsum_out := sum_powerset_erase_empty_card R0_out (fun k => wA (W1.card + 1 + k) (1 + b2))
    rw [hsum_out, hR0_out_eq]
    refine congrArg (2 ^ R0_in.card * ·) (Finset.sum_congr rfl (fun s _ => ?_))
    congr 2; omega
  rw [hTout_empty, hTout_ne, hR0_in_card]
  unfold innerA; simp only [ite_true, ← finset_sum_range_eq_sumRange, le_refl]

private lemma sum_T0_le_innerA1 {v1 v2 : V} (hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0) (hv12 : v1 ≠ v2)
    {R0p R1 : Finset E} (hR0p : R0p ⊆ cliqueEdges O0) (hR1 : R1 ⊆ cliqueEdges O0)
    (hR0p_v1 : ∀ e ∈ R0p, v1 ∈ e) (hR0p_no12 : s(v1, v2) ∉ R0p)
    (hR1_v1 : ∀ e ∈ R1, v1 ∉ e)
    {T1 : Finset E} (hT1 : T1 ⊆ R1) :
    let W1 := edgeVerts T1
    let N0p := (edgeVerts R0p).erase v1
    let b2 := if v2 ∈ W1 then 1 else 0
    ∑ T0 ∈ (insert s(v1, v2) R0p).powerset,
      wA (edgeVerts (T0 ∪ T1)).card
        ((if v1 ∈ edgeVerts (T0 ∪ T1) then 1 else 0) +
         (if v2 ∈ edgeVerts (T0 ∪ T1) then 1 else 0)) ≤
      innerA 1 R0p.card b2 W1.card (N0p ∩ W1).card := by
  intro W1 N0p b2
  have hv1_not_W1 : v1 ∉ W1 := by
    intro h; rcases Finset.mem_filter.mp h with ⟨_, e, heT1, hv1e⟩
    exact hR1_v1 e (hT1 heT1) hv1e
  have hv2_not_R0p : ∀ e ∈ R0p, v2 ∉ e := by
    intro e he hv2e
    have hv1e := hR0p_v1 e he
    rcases mem_cliqueEdges_iff.mp (hR0p he) with ⟨a, _, b, _, _, rfl⟩
    rcases Sym2.mem_iff.mp hv1e with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hv2e with rfl | rfl
    · exact hv12 rfl
    · exact hR0p_no12 he
    · rw [Sym2.eq_swap] at he; exact hR0p_no12 he
    · exact hv12 rfl
  have hv2_not_N0p : v2 ∉ N0p := by
    intro h
    rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase h) with ⟨_, e, he, hv2e⟩
    exact hv2_not_R0p e he hv2e
  -- Split `(insert s(v1, v2) R0p).powerset` into `T0 ⊆ R0p` and `insert s(v1, v2) T0`
  rw [Finset.powerset_insert, Finset.sum_union]
  swap
  · rw [Finset.disjoint_left]; intro T h1 h2
    rcases Finset.mem_image.mp h2 with ⟨T', _, rfl⟩
    exact hR0p_no12 (Finset.mem_powerset.mp h1 (Finset.mem_insert_self _ _))
  rw [Finset.sum_image]
  swap
  · intro T1' h1 T2' h2 hEq
    have hnot1 : s(v1, v2) ∉ T1' := fun h => hR0p_no12 (Finset.mem_powerset.mp h1 h)
    have hnot2 : s(v1, v2) ∉ T2' := fun h => hR0p_no12 (Finset.mem_powerset.mp h2 h)
    have := congrArg (fun X => X.erase s(v1, v2)) hEq
    simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
  have hsum_no := sum_T0_le_innerA0 hv1 hv12 hR0p hR1 hR0p_v1 hR0p_no12 hR1_v1 hT1
  -- Partition R0p into R0_in and R0_out to compute the second sum exactly
  set R0_in := R0p.filter (fun e => ∃ u ∈ W1, u ∈ e)
  set R0_out := R0p.filter (fun e => ¬ ∃ u ∈ W1, u ∈ e)
  have hdisj_io : Disjoint R0_in R0_out := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion_io : R0_in ∪ R0_out = R0p := filter_union_filter_not _ _
  have hcard_io : R0_in.card + R0_out.card = R0p.card := by
    rw [← Finset.card_union_of_disjoint hdisj_io, hunion_io]
  have hR0_in_card : R0_in.card = (N0p ∩ W1).card := by
    have hbij : R0_in = (N0p ∩ W1).image (fun u => s(v1, u)) := by
      ext e; simp only [R0_in, N0p, Finset.mem_filter, Finset.mem_image, Finset.mem_inter,
        Finset.mem_erase, edgeVerts]
      constructor
      · rintro ⟨heR0, u, huW1, hue⟩
        have hv1e := hR0p_v1 e heR0
        rcases mem_cliqueEdges_iff.mp (hR0p heR0) with ⟨a, ha, b, hb, hab, rfl⟩
        rcases Sym2.mem_iff.mp hv1e with h1 | h2 <;> rcases Sym2.mem_iff.mp hue with hu1 | hu2
        · exact absurd (hu1.trans h1.symm ▸ huW1) hv1_not_W1
        · exact ⟨u, ⟨⟨by rw [hu2, h1]; exact hab.symm, hu2 ▸ hb, s(a, b), heR0, hue⟩, huW1⟩, by rw [h1, hu2]⟩
        · exact ⟨u, ⟨⟨by rw [hu1, h2]; exact hab, hu1 ▸ ha, s(a, b), heR0, hue⟩, huW1⟩, by rw [h2, hu1, Sym2.eq_swap]⟩
        · exact absurd (hu2.trans h2.symm ▸ huW1) hv1_not_W1
      · rintro ⟨u, ⟨⟨huv, _, e', he'R0, hue'⟩, huW1⟩, rfl⟩
        have hv1e' := hR0p_v1 e' he'R0
        rcases mem_cliqueEdges_iff.mp (hR0p he'R0) with ⟨a, _, b, _, _, he'eq⟩
        subst he'eq
        have heq : s(v1, u) = s(a, b) := by
          rcases Sym2.mem_iff.mp hv1e' with ha | hb <;> rcases Sym2.mem_iff.mp hue' with hu1 | hu2
          · exact absurd (hu1.trans ha.symm) huv
          · rw [ha, hu2]
          · rw [hb, hu1, Sym2.eq_swap]
          · exact absurd (hu2.trans hb.symm) huv
        exact ⟨heq ▸ he'R0, u, huW1, Sym2.mem_mk_right v1 u⟩
    rw [hbij, Finset.card_image_of_injOn]
    intro u1 _ u2 _ hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hTin_sub_W1 : ∀ Tin ⊆ R0_in, (edgeVerts Tin).erase v1 ⊆ W1 := by
    intro Tin hTin x hx
    rcases Finset.mem_erase.mp hx with ⟨hxv1, hxEV⟩
    rcases Finset.mem_filter.mp hxEV with ⟨_, e, heTin, hxe⟩
    rcases Finset.mem_filter.mp (hTin heTin) with ⟨heR0, u, huW1, hue⟩
    have hv1e := hR0p_v1 e heR0
    rcases mem_cliqueEdges_iff.mp (hR0p heR0) with ⟨a, _, b, _, _, rfl⟩
    rcases Sym2.mem_iff.mp hv1e with ha | hb <;> rcases Sym2.mem_iff.mp hue with hu1 | hu2 <;>
      rcases Sym2.mem_iff.mp hxe with hx1 | hx2
    · exact absurd (hx1.trans ha.symm) hxv1
    · exact absurd (hu1.trans ha.symm ▸ huW1) hv1_not_W1
    · exact absurd (hx1.trans ha.symm) hxv1
    · exact (hx2.trans hu2.symm) ▸ huW1
    · exact (hx1.trans hu1.symm) ▸ huW1
    · exact absurd (hx2.trans hb.symm) hxv1
    · exact absurd (hu2.trans hb.symm ▸ huW1) hv1_not_W1
    · exact absurd (hx2.trans hb.symm) hxv1
  have hTout_disj : ∀ Tout ⊆ R0_out, Disjoint ((edgeVerts Tout).erase v1) (insert v2 W1) := by
    intro Tout hTout; rw [Finset.disjoint_left]; intro x hx hxW
    rcases Finset.mem_insert.mp hxW with rfl | hxW1
    · exact hv2_not_N0p (Finset.erase_subset_erase v1 (edgeVerts_mono (hTout.trans (Finset.filter_subset _ _))) hx)
    · rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase hx) with ⟨_, e, heTout, hxe⟩
      exact (Finset.mem_filter.mp (hTout heTout)).2 ⟨x, hxW1, hxe⟩
  have hpow_bij : R0p.powerset = (R0_out.powerset ×ˢ R0_in.powerset).image (fun p => p.2 ∪ p.1) := by
    ext T; simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hT; refine ⟨T ∩ R0_out, T ∩ R0_in, ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
      rw [← Finset.inter_union_distrib_left, hunion_io, Finset.inter_eq_left.mpr hT]
    · rintro ⟨Tout, Tin, ⟨ho, hi⟩, rfl⟩; rw [← hunion_io]; exact Finset.union_subset_union hi ho
  have hpow_inj : Set.InjOn (fun p : Finset E × Finset E => p.2 ∪ p.1)
      ((R0_out.powerset ×ˢ R0_in.powerset : Finset (Finset E × Finset E)) : Set (Finset E × Finset E)) := by
    rintro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 hEq
    have hA1 : A1 ⊆ R0_out := Finset.mem_powerset.mp (Finset.mem_product.mp h1).1
    have hB1 : B1 ⊆ R0_in := Finset.mem_powerset.mp (Finset.mem_product.mp h1).2
    have hA2 : A2 ⊆ R0_out := Finset.mem_powerset.mp (Finset.mem_product.mp h2).1
    have hB2 : B2 ⊆ R0_in := Finset.mem_powerset.mp (Finset.mem_product.mp h2).2
    have h1' : B1 = B2 := by
      have := congrArg (fun X => X ∩ R0_in) hEq
      simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB1, Finset.inter_eq_left.mpr hB2,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_io.symm.mono_left hA1),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_io.symm.mono_left hA2), Finset.union_empty] at this
      exact this
    have h2' : A1 = A2 := by
      have := congrArg (fun X => X ∩ R0_out) hEq
      simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA1, Finset.inter_eq_left.mpr hA2,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_io.mono_left hB1),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj_io.mono_left hB2), Finset.empty_union] at this
      exact this
    exact Prod.ext h2' h1'
  have hcard_insW1 : (insert v2 W1).card = W1.card + 1 - b2 := by
    by_cases hv2m : v2 ∈ W1
    · simp [b2, hv2m, Finset.insert_eq_of_mem hv2m]
    · simp [b2, hv2m, Finset.card_insert_of_notMem hv2m]
  have hsum_yes :
      ∑ T0 ∈ R0p.powerset,
        wA (edgeVerts (insert s(v1, v2) T0 ∪ T1)).card
          ((if v1 ∈ edgeVerts (insert s(v1, v2) T0 ∪ T1) then 1 else 0) +
           (if v2 ∈ edgeVerts (insert s(v1, v2) T0 ∪ T1) then 1 else 0)) =
      2 ^ R0_in.card * wA (W1.card + 2 - b2) 2 +
        2 ^ R0_in.card * ∑ s ∈ Finset.range (R0p.card - R0_in.card),
          ((R0p.card - R0_in.card).choose (s + 1)) * wA (W1.card + 2 - b2 + (s + 1)) 2 := by
    rw [hpow_bij, Finset.sum_image hpow_inj, Finset.sum_product]
    have hinner : ∀ Tout ∈ R0_out.powerset,
        ∑ Tin ∈ R0_in.powerset,
          wA (edgeVerts (insert s(v1, v2) (Tin ∪ Tout) ∪ T1)).card
            ((if v1 ∈ edgeVerts (insert s(v1, v2) (Tin ∪ Tout) ∪ T1) then 1 else 0) +
             (if v2 ∈ edgeVerts (insert s(v1, v2) (Tin ∪ Tout) ∪ T1) then 1 else 0)) =
        2 ^ R0_in.card * wA (W1.card + 2 - b2 + Tout.card) 2 := by
      intro Tout hTout
      have hTout_sub := Finset.mem_powerset.mp hTout
      have hToutR : Tout ⊆ R0p := hTout_sub.trans (Finset.filter_subset _ _)
      have hterm : ∀ Tin ∈ R0_in.powerset,
          wA (edgeVerts (insert s(v1, v2) (Tin ∪ Tout) ∪ T1)).card
            ((if v1 ∈ edgeVerts (insert s(v1, v2) (Tin ∪ Tout) ∪ T1) then 1 else 0) +
             (if v2 ∈ edgeVerts (insert s(v1, v2) (Tin ∪ Tout) ∪ T1) then 1 else 0)) =
          wA (W1.card + 2 - b2 + Tout.card) 2 := by
        intro Tin hTin
        have hTin_sub := Finset.mem_powerset.mp hTin
        have hU : edgeVerts (insert s(v1, v2) (Tin ∪ Tout) ∪ T1) =
            insert v1 ((edgeVerts Tout).erase v1 ∪ insert v2 W1) := by
          have h1 : insert s(v1, v2) (Tin ∪ Tout) = {s(v1, v2)} ∪ (Tin ∪ Tout) := by ext; simp
          rw [h1, Finset.union_assoc, edgeVerts_union, edgeVerts_union, edgeVerts_union,
            edgeVerts_singleton hv1 hv2]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
          by_cases hx1 : x = v1
          · simp [hx1]
          · constructor
            · rintro ((rfl | rfl) | ((hxTin | hxTout) | hxT1))
              · exact absurd rfl hx1
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (hTin_sub_W1 Tin hTin_sub (Finset.mem_erase.mpr ⟨hx1, hxTin⟩))))
              · exact Or.inr (Or.inl ⟨hx1, hxTout⟩)
              · exact Or.inr (Or.inr (Or.inr hxT1))
            · rintro (h | (⟨_, hxTout⟩ | (rfl | hxW1)))
              · exact absurd h hx1
              · exact Or.inr (Or.inl (Or.inr hxTout))
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr (Or.inr hxW1)
        have hv1_in : v1 ∈ edgeVerts (insert s(v1, v2) (Tin ∪ Tout) ∪ T1) := by
          rw [hU]; exact Finset.mem_insert_self _ _
        have hv2_in : v2 ∈ edgeVerts (insert s(v1, v2) (Tin ∪ Tout) ∪ T1) := by
          rw [hU]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        have hv1_not : v1 ∉ (edgeVerts Tout).erase v1 ∪ insert v2 W1 := by
          simp [hv12, hv1_not_W1]
        have hcard : (edgeVerts (insert s(v1, v2) (Tin ∪ Tout) ∪ T1)).card = W1.card + 2 - b2 + Tout.card := by
          rw [hU, Finset.card_insert_of_notMem hv1_not,
            Finset.card_union_of_disjoint (hTout_disj Tout hTout_sub),
            card_other_verts_eq hv1 hR0p hR0p_v1 hToutR, hcard_insW1]
          have : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
          omega
        simp only [hv1_in, hv2_in, ite_true, hcard]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powerset]
    rw [Finset.sum_congr rfl hinner]
    have hempty_out : (∅ : Finset E) ∈ R0_out.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [← Finset.add_sum_erase _ _ hempty_out, Finset.card_empty, add_zero, ← Finset.mul_sum]
    have hR0_out_eq : R0_out.card = R0p.card - R0_in.card := by omega
    have hsum_out := sum_powerset_erase_empty_card R0_out (fun k => wA (W1.card + 2 - b2 + k) 2)
    rw [hsum_out, hR0_out_eq]
  rw [hsum_yes, hR0_in_card]
  unfold innerA at hsum_no ⊢
  simp only [ite_true, Nat.one_ne_zero, ite_false, ← finset_sum_range_eq_sumRange] at hsum_no ⊢
  change ∑ T0 ∈ R0p.powerset, _ ≤
    wA W1.card b2 + (2 ^ (N0p ∩ W1).card - 1) * wA (W1.card + 1) (1 + b2) +
      2 ^ (N0p ∩ W1).card * ∑ s ∈ Finset.range (R0p.card - (N0p ∩ W1).card),
        ((R0p.card - (N0p ∩ W1).card).choose (s + 1)) * wA (W1.card + 2 + s) (1 + b2) at hsum_no
  omega

/-! ### Case A1: `s(v1, v2) ∉ R_O` -/

private lemma case_A1_bound_d2 {v2 : V} {R1 : Finset E} {N0 : Finset V}
    (hR1_sub : R1 ⊆ cliqueEdges O0) (h1 : R1.card = 3) (hN0_card : N0.card = 2)
    (hv2_not_N0 : v2 ∉ N0)
    (hR1_v2_le : (R1.filter (fun e => v2 ∈ e)).card ≤ 2) :
    ∑ k ∈ Finset.range (3 + 1),
      ∑ T1 ∈ R1.powersetCard k,
        innerA 0 2 (if v2 ∈ edgeVerts T1 then 1 else 0)
          (edgeVerts T1).card (N0 ∩ edgeVerts T1).card < 1024 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  set R1_v2 := R1.filter (fun e => v2 ∈ e)
  have hv2_in_iff : ∀ T1 ⊆ R1, v2 ∈ edgeVerts T1 ↔ (T1 ∩ R1_v2).Nonempty := by
    intro T1 hT1
    constructor
    · intro h
      rcases Finset.mem_filter.mp h with ⟨_, e, he, hv2e⟩
      exact ⟨e, Finset.mem_inter.mpr ⟨he, Finset.mem_filter.mpr ⟨hT1 he, hv2e⟩⟩⟩
    · rintro ⟨e, he⟩
      have heT := (Finset.mem_inter.mp he).1
      have hev2 := (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2
      have hv2O : v2 ∈ O0 := by
        rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1 heT)) with ⟨a, ha, b, hb, _, rfl⟩
        rcases Sym2.mem_iff.mp hev2 with rfl | rfl <;> assumption
      exact Finset.mem_filter.mpr ⟨hv2O, e, heT, hev2⟩
  have hterm_b0 : ∀ T1 ∈ R1.powerset, v2 ∉ edgeVerts T1 →
      innerA 0 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
        innerA 0 2 0 (edgeVerts T1).card (min 2 (edgeVerts T1).card) := by
    intro T1 _ hv2n
    simp only [hv2n, ite_false]
    apply innerA_mono_m _ (by omega) (by omega)
    have h1' : (N0 ∩ edgeVerts T1).card ≤ N0.card := Finset.card_le_card Finset.inter_subset_left
    have h2' : (N0 ∩ edgeVerts T1).card ≤ (edgeVerts T1).card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hterm_b1 : ∀ T1 ∈ R1.powerset, v2 ∈ edgeVerts T1 →
      innerA 0 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
        innerA 0 2 1 (edgeVerts T1).card (min 2 ((edgeVerts T1).card - 1)) := by
    intro T1 _ hv2m
    simp only [hv2m, ite_true]
    apply innerA_mono_m _ (by omega) (by omega)
    have h1' : (N0 ∩ edgeVerts T1).card ≤ N0.card := Finset.card_le_card Finset.inter_subset_left
    have hsub : N0 ∩ edgeVerts T1 ⊆ (edgeVerts T1).erase v2 := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hv2_not_N0 (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
    have h2' : (N0 ∩ edgeVerts T1).card ≤ (edgeVerts T1).card - 1 := by
      have := Finset.card_le_card hsub; rwa [Finset.card_erase_of_mem hv2m] at this
    omega
  have hcount_no : ∀ k, ((R1.powersetCard k).filter (fun T1 => v2 ∉ edgeVerts T1)).card =
      (3 - R1_v2.card).choose k := by
    intro k
    have hEq : (R1.powersetCard k).filter (fun T1 => v2 ∉ edgeVerts T1) =
        (R1 \ R1_v2).powersetCard k := by
      ext T1
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, hk⟩, hv2n⟩
        refine ⟨?_, hk⟩
        intro e he
        exact Finset.mem_sdiff.mpr ⟨hsub he, fun he2 =>
          hv2n ((hv2_in_iff T1 hsub).mpr ⟨e, Finset.mem_inter.mpr ⟨he, he2⟩⟩)⟩
      · rintro ⟨hsub, hk⟩
        have hsubR : T1 ⊆ R1 := hsub.trans Finset.sdiff_subset
        refine ⟨⟨hsubR, hk⟩, fun hv2m => ?_⟩
        rcases (hv2_in_iff T1 hsubR).mp hv2m with ⟨e, he⟩
        exact (Finset.mem_sdiff.mp (hsub (Finset.mem_inter.mp he).1)).2 (Finset.mem_inter.mp he).2
    rw [hEq, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), h1]
  have hS0 : ∑ T1 ∈ R1.powersetCard 0,
      innerA 0 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card = 375 := by
    simp [Finset.powersetCard_zero, edgeVerts_empty]; decide
  have hS1 : ∑ T1 ∈ R1.powersetCard 1,
      innerA 0 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
      (3 - R1_v2.card) * 143 + R1_v2.card * 122 := by
    have hsp := Finset.sum_filter_add_sum_filter_not (R1.powersetCard 1) (fun T1 => v2 ∉ edgeVerts T1)
      (fun T1 => innerA 0 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card)
    rw [← hsp]
    have hc0 := hcount_no 1
    have hc_tot : ((R1.powersetCard 1).filter (fun T1 => v2 ∉ edgeVerts T1)).card +
        ((R1.powersetCard 1).filter (fun T1 => ¬ v2 ∉ edgeVerts T1)).card = 3 := by
      have := filter_card_add_filter_not_card (s := R1.powersetCard 1) (p := fun T1 => v2 ∉ edgeVerts T1)
      rw [Finset.card_powersetCard, h1] at this; exact this
    have hA : ∑ T1 ∈ (R1.powersetCard 1).filter (fun T1 => v2 ∉ edgeVerts T1), innerA 0 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
        (3 - R1_v2.card) * 143 := by
      calc _ ≤ ∑ _T1 ∈ (R1.powersetCard 1).filter (fun T1 => v2 ∉ edgeVerts T1), 143 := by
            refine Finset.sum_le_sum (fun T1 hT1 => ?_)
            have hT1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1
            rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).2 with ⟨e, rfl⟩
            rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_singleton_self e))) with ⟨a, ha, b, hb, hab, rfl⟩
            have hc2 : (edgeVerts {s(a, b)}).card = 2 := by rw [edgeVerts_singleton ha hb, Finset.card_pair hab]
            exact (hterm_b0 _ (Finset.mem_powerset.mpr hT1sub) (Finset.mem_filter.mp hT1).2).trans
              (by rw [hc2]; decide)
        _ = (3 - R1_v2.card) * 143 := by rw [Finset.sum_const, smul_eq_mul, hc0, Nat.choose_one_right]
    have hB : ∑ T1 ∈ (R1.powersetCard 1).filter (fun T1 => ¬ v2 ∉ edgeVerts T1), innerA 0 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
        R1_v2.card * 122 := by
      calc _ ≤ ∑ _T1 ∈ (R1.powersetCard 1).filter (fun T1 => ¬ v2 ∉ edgeVerts T1), 122 := by
            refine Finset.sum_le_sum (fun T1 hT1 => ?_)
            have hT1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1
            rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).2 with ⟨e, rfl⟩
            rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_singleton_self e))) with ⟨a, ha, b, hb, hab, rfl⟩
            have hc2 : (edgeVerts {s(a, b)}).card = 2 := by rw [edgeVerts_singleton ha hb, Finset.card_pair hab]
            exact (hterm_b1 _ (Finset.mem_powerset.mpr hT1sub) (not_not.mp (Finset.mem_filter.mp hT1).2)).trans
              (by rw [hc2]; decide)
        _ = ((R1.powersetCard 1).filter (fun T1 => ¬ v2 ∉ edgeVerts T1)).card * 122 := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = R1_v2.card * 122 := by congr 1; rw [Nat.choose_one_right] at hc0; omega
    omega
  have hS2 : ∑ T1 ∈ R1.powersetCard 2,
      innerA 0 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
      ((3 - R1_v2.card).choose 2) * 48 + (3 - (3 - R1_v2.card).choose 2) * 58 := by
    have hsp := Finset.sum_filter_add_sum_filter_not (R1.powersetCard 2) (fun T1 => v2 ∉ edgeVerts T1)
      (fun T1 => innerA 0 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card)
    rw [← hsp]
    have hc0 := hcount_no 2
    have hc_tot : ((R1.powersetCard 2).filter (fun T1 => v2 ∉ edgeVerts T1)).card +
        ((R1.powersetCard 2).filter (fun T1 => ¬ v2 ∉ edgeVerts T1)).card = 3 := by
      have := filter_card_add_filter_not_card (s := R1.powersetCard 2) (p := fun T1 => v2 ∉ edgeVerts T1)
      rw [Finset.card_powersetCard, h1] at this; exact this
    have hA : ∑ T1 ∈ (R1.powersetCard 2).filter (fun T1 => v2 ∉ edgeVerts T1), innerA 0 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
        ((3 - R1_v2.card).choose 2) * 48 := by
      calc _ ≤ ∑ _T1 ∈ (R1.powersetCard 2).filter (fun T1 => v2 ∉ edgeVerts T1), 48 := by
            refine Finset.sum_le_sum (fun T1 hT1 => ?_)
            have hT1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1
            have hge3 := (card_edgeVerts_ge_of_card (hT1sub.trans hR1_sub)).2.1
              (by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).2])
            exact (hterm_b0 _ (Finset.mem_powerset.mpr hT1sub) (Finset.mem_filter.mp hT1).2).trans
              ((innerA_mono_w1 hge3 (by omega)).trans ((innerA_mono_m (min_le_left _ _) le_rfl (by omega)).trans (by decide : innerA 0 2 0 3 2 ≤ 48)))
        _ = ((3 - R1_v2.card).choose 2) * 48 := by rw [Finset.sum_const, smul_eq_mul, hc0]
    have hB : ∑ T1 ∈ (R1.powersetCard 2).filter (fun T1 => ¬ v2 ∉ edgeVerts T1), innerA 0 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
        (3 - (3 - R1_v2.card).choose 2) * 58 := by
      calc _ ≤ ∑ _T1 ∈ (R1.powersetCard 2).filter (fun T1 => ¬ v2 ∉ edgeVerts T1), 58 := by
            refine Finset.sum_le_sum (fun T1 hT1 => ?_)
            have hT1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1
            have hge3 := (card_edgeVerts_ge_of_card (hT1sub.trans hR1_sub)).2.1
              (by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).2])
            exact (hterm_b1 _ (Finset.mem_powerset.mpr hT1sub) (not_not.mp (Finset.mem_filter.mp hT1).2)).trans
              ((innerA_mono_w1 hge3 (by omega)).trans ((innerA_mono_m (min_le_left _ _) le_rfl (by omega)).trans (by decide : innerA 0 2 1 3 2 ≤ 58)))
        _ = ((R1.powersetCard 2).filter (fun T1 => ¬ v2 ∉ edgeVerts T1)).card * 58 := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = (3 - (3 - R1_v2.card).choose 2) * 58 := by congr 1; omega
    omega
  have hS3 : ∑ T1 ∈ R1.powersetCard 3,
      innerA 0 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
      if R1_v2.card = 0 then 48 else 58 := by
    have hR1eq : R1.powersetCard 3 = {R1} := by
      ext T; simp only [Finset.mem_powersetCard, Finset.mem_singleton]
      exact ⟨fun ⟨hsub, hc⟩ => Finset.eq_of_subset_of_card_le hsub (by omega), fun h => by subst h; exact ⟨Finset.Subset.rfl, h1⟩⟩
    rw [hR1eq, Finset.sum_singleton]
    have hge3 := (card_edgeVerts_ge_of_card hR1_sub).2.1 (by omega)
    by_cases hc0 : R1_v2.card = 0
    · simp only [hc0, ite_true]
      have hv2n : v2 ∉ edgeVerts R1 := by
        intro hm
        rcases (hv2_in_iff R1 Finset.Subset.rfl).mp hm with ⟨e, he⟩
        have : 0 < R1_v2.card := Finset.card_pos.mpr ⟨e, (Finset.mem_inter.mp he).2⟩
        omega
      exact (hterm_b0 R1 (Finset.mem_powerset.mpr Finset.Subset.rfl) hv2n).trans
        ((innerA_mono_w1 hge3 (by omega)).trans ((innerA_mono_m (min_le_left _ _) le_rfl (by omega)).trans (by decide : innerA 0 2 0 3 2 ≤ 48)))
    · simp only [hc0, ite_false]
      by_cases hv2m : v2 ∈ edgeVerts R1
      · exact (hterm_b1 R1 (Finset.mem_powerset.mpr Finset.Subset.rfl) hv2m).trans
          ((innerA_mono_w1 hge3 (by omega)).trans ((innerA_mono_m (min_le_left _ _) le_rfl (by omega)).trans (by decide : innerA 0 2 1 3 2 ≤ 58)))
      · exact (hterm_b0 R1 (Finset.mem_powerset.mpr Finset.Subset.rfl) hv2m).trans
          ((innerA_mono_w1 hge3 (by omega)).trans ((innerA_mono_m (min_le_left _ _) le_rfl (by omega)).trans (by decide : innerA 0 2 0 3 2 ≤ 58)))
  interval_cases R1_v2.card
  · simp only [ite_true] at hS1 hS2 hS3
    have hc : (3 - 0).choose 2 = 3 := by decide
    rw [hc] at hS2; omega
  · simp only [Nat.one_ne_zero, ite_false] at hS1 hS2 hS3
    have hc : (3 - 1).choose 2 = 1 := by decide
    rw [hc] at hS2; omega
  · simp only [OfNat.ofNat_ne_zero, ite_false] at hS1 hS2 hS3
    have hc : (3 - 2).choose 2 = 0 := by decide
    rw [hc] at hS2; omega

private def maxInnerA0 (d0 w1 : ℕ) : ℕ :=
  max (innerA 0 d0 0 w1 (min d0 w1)) (innerA 0 d0 1 w1 (min d0 (w1 - 1)))

set_option maxHeartbeats 400000 in
private lemma case_A1_bound {v1 v2 : V} (hv1 : v1 ∈ O0) (hv12 : v1 ≠ v2)
    {R_O : Finset E} (hRO : R_O ⊆ cliqueEdges O0) (hRO5 : R_O.card = 5)
    (hno12 : s(v1, v2) ∉ R_O)
    (hdeg : (R_O.filter (fun e => v2 ∈ e)).card ≤ (R_O.filter (fun e => v1 ∈ e)).card) :
    ∑ T ∈ R_O.powerset,
      wA (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) < 1024 := by
  set R0 := R_O.filter (fun e => v1 ∈ e)
  set R1 := R_O.filter (fun e => v1 ∉ e)
  have hdisj : Disjoint R0 R1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : R0 ∪ R1 = R_O := filter_union_filter_not _ _
  have hsum_card : R0.card + R1.card = 5 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hRO5]
  have hR0_sub : R0 ⊆ cliqueEdges O0 := (Finset.filter_subset _ _).trans hRO
  have hR1_sub : R1 ⊆ cliqueEdges O0 := (Finset.filter_subset _ _).trans hRO
  have hR0_no12 : s(v1, v2) ∉ R0 := fun h => hno12 (Finset.mem_filter.mp h).1
  set N0 := (edgeVerts R0).erase v1
  have hN0_card : N0.card = R0.card :=
    card_other_verts_eq hv1 hR0_sub (fun e he => (Finset.mem_filter.mp he).2) Finset.Subset.rfl
  have hv2_not_N0 : v2 ∉ N0 := by
    intro h
    rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase h) with ⟨_, e, he, hv2e⟩
    have hv1e := (Finset.mem_filter.mp he).2
    rcases mem_cliqueEdges_iff.mp (hR0_sub he) with ⟨a, _, b, _, _, rfl⟩
    rcases Sym2.mem_iff.mp hv1e with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hv2e with rfl | rfl
    · exact hv12 rfl
    · exact hR0_no12 he
    · rw [Sym2.eq_swap] at he; exact hR0_no12 he
    · exact hv12 rfl
  -- Split sum over R_O.powerset into R1.powerset × R0.powerset
  have hpow_bij : R_O.powerset = (R1.powerset ×ˢ R0.powerset).image (fun p => p.2 ∪ p.1) := by
    ext T; simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hT; refine ⟨T ∩ R1, T ∩ R0, ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
      rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hT]
    · rintro ⟨T1, T0, ⟨h1, h0⟩, rfl⟩; rw [← hunion]; exact Finset.union_subset_union h0 h1
  have hpow_inj : Set.InjOn (fun p : Finset E × Finset E => p.2 ∪ p.1)
      ((R1.powerset ×ˢ R0.powerset : Finset (Finset E × Finset E)) : Set (Finset E × Finset E)) := by
    rintro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 hEq
    have hA1 : A1 ⊆ R1 := Finset.mem_powerset.mp (Finset.mem_product.mp h1).1
    have hB1 : B1 ⊆ R0 := Finset.mem_powerset.mp (Finset.mem_product.mp h1).2
    have hA2 : A2 ⊆ R1 := Finset.mem_powerset.mp (Finset.mem_product.mp h2).1
    have hB2 : B2 ⊆ R0 := Finset.mem_powerset.mp (Finset.mem_product.mp h2).2
    have h1' : B1 = B2 := by
      have := congrArg (fun X => X ∩ R0) hEq
      simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB1,
        Finset.inter_eq_left.mpr hB2, Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hA1),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hA2), Finset.union_empty] at this; exact this
    have h2' : A1 = A2 := by
      have := congrArg (fun X => X ∩ R1) hEq
      simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA1,
        Finset.inter_eq_left.mpr hA2, Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hB1),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hB2), Finset.empty_union] at this; exact this
    exact Prod.ext h2' h1'
  rw [hpow_bij, Finset.sum_image hpow_inj, Finset.sum_product]
  have hle_inner :
      ∑ T1 ∈ R1.powerset, ∑ T0 ∈ R0.powerset,
        wA (edgeVerts (T0 ∪ T1)).card
          ((if v1 ∈ edgeVerts (T0 ∪ T1) then 1 else 0) +
           (if v2 ∈ edgeVerts (T0 ∪ T1) then 1 else 0)) ≤
      ∑ T1 ∈ R1.powerset,
        innerA 0 R0.card (if v2 ∈ edgeVerts T1 then 1 else 0)
          (edgeVerts T1).card (N0 ∩ edgeVerts T1).card := by
    refine Finset.sum_le_sum (fun T1 hT1 => ?_)
    exact sum_T0_le_innerA0 hv1 hv12 hR0_sub hR1_sub
      (fun e he => (Finset.mem_filter.mp he).2) hR0_no12
      (fun e he => (Finset.mem_filter.mp he).2) (Finset.mem_powerset.mp hT1)
  refine lt_of_le_of_lt hle_inner ?_
  -- Bound each term by `maxInnerA0 R0.card (edgeVerts T1).card`
  have hterm_max : ∀ T1 ∈ R1.powerset,
      innerA 0 R0.card (if v2 ∈ edgeVerts T1 then 1 else 0)
        (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
      maxInnerA0 R0.card (edgeVerts T1).card := by
    intro T1 _
    unfold maxInnerA0
    by_cases hv2m : v2 ∈ edgeVerts T1
    · simp only [hv2m, ite_true]
      have hm : (N0 ∩ edgeVerts T1).card ≤ min R0.card ((edgeVerts T1).card - 1) := by
        have h1 : (N0 ∩ edgeVerts T1).card ≤ N0.card := Finset.card_le_card Finset.inter_subset_left
        have hsub : N0 ∩ edgeVerts T1 ⊆ (edgeVerts T1).erase v2 := by
          intro x hx
          have hxN := (Finset.mem_inter.mp hx).1
          have hxW := (Finset.mem_inter.mp hx).2
          exact Finset.mem_erase.mpr ⟨fun h => hv2_not_N0 (h ▸ hxN), hxW⟩
        have h2 : (N0 ∩ edgeVerts T1).card ≤ (edgeVerts T1).card - 1 := by
          have := Finset.card_le_card hsub
          rwa [Finset.card_erase_of_mem hv2m] at this
        omega
      exact (innerA_mono_m hm (by omega) (by omega)).trans (le_max_right _ _)
    · simp only [hv2m, ite_false]
      have hm : (N0 ∩ edgeVerts T1).card ≤ min R0.card (edgeVerts T1).card := by
        have h1 : (N0 ∩ edgeVerts T1).card ≤ N0.card := Finset.card_le_card Finset.inter_subset_left
        have h2 : (N0 ∩ edgeVerts T1).card ≤ (edgeVerts T1).card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      exact (innerA_mono_m hm (by omega) (by omega)).trans (le_max_left _ _)
  -- Partition R1.powerset by cardinality
  have hpart : R1.powerset = (Finset.range (R1.card + 1)).biUnion (fun k => R1.powersetCard k) := by
    ext T1; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro h; exact ⟨T1.card, Nat.lt_succ_of_le (Finset.card_le_card h), h, rfl⟩
    · rintro ⟨_, _, h, _⟩; exact h
  rw [hpart, Finset.sum_biUnion]
  swap
  · intro i _ j _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro T h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hR0le5 : R0.card ≤ 5 := by omega
  -- Helper layer bounds using maxInnerA0 (for R0.card ≠ 2)
  have hL0 : ∑ T1 ∈ R1.powersetCard 0,
      innerA 0 R0.card (if v2 ∈ edgeVerts T1 then 1 else 0)
        (edgeVerts T1).card (N0 ∩ edgeVerts T1).card = innerA 0 R0.card 0 0 0 := by
    simp [Finset.powersetCard_zero, edgeVerts_empty]
  have hL1 : ∑ T1 ∈ R1.powersetCard 1,
      innerA 0 R0.card (if v2 ∈ edgeVerts T1 then 1 else 0)
        (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤ R1.card * maxInnerA0 R0.card 2 := by
    calc _ ≤ ∑ _T1 ∈ R1.powersetCard 1, maxInnerA0 R0.card 2 := by
          refine Finset.sum_le_sum (fun T1 hT1 => ?_)
          have hT1sub := (Finset.mem_powersetCard.mp hT1).1
          rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT1).2 with ⟨e, rfl⟩
          rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_singleton_self e))) with ⟨a, ha, b, hb, hab, rfl⟩
          have hc2 : (edgeVerts {s(a, b)}).card = 2 := by
            rw [edgeVerts_singleton ha hb, Finset.card_pair hab]
          simpa [hc2] using hterm_max {s(a, b)} (Finset.mem_powerset.mpr hT1sub)
      _ = R1.card * maxInnerA0 R0.card 2 := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Nat.choose_one_right]
  have hL2 : ∑ T1 ∈ R1.powersetCard 2,
      innerA 0 R0.card (if v2 ∈ edgeVerts T1 then 1 else 0)
        (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
      (R1.card.choose 2) * max (maxInnerA0 R0.card 3) (maxInnerA0 R0.card 4) := by
    calc _ ≤ ∑ _T1 ∈ R1.powersetCard 2, max (maxInnerA0 R0.card 3) (maxInnerA0 R0.card 4) := by
          refine Finset.sum_le_sum (fun T1 hT1 => ?_)
          have hT1sub := (Finset.mem_powersetCard.mp hT1).1
          have hT1c := (Finset.mem_powersetCard.mp hT1).2
          have hge3 := (card_edgeVerts_ge_of_card (hT1sub.trans hR1_sub)).2.1 (by omega)
          have hle4 : (edgeVerts T1).card ≤ 4 := by
            rcases Finset.card_eq_two.mp hT1c with ⟨e1, e2, _, rfl⟩
            rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_insert_self e1 {e2}))) with ⟨a1, ha1, b1, hb1, _, rfl⟩
            rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self e2)))) with ⟨a2, ha2, b2, hb2, _, rfl⟩
            have hu : ({s(a1, b1), s(a2, b2)} : Finset E) = {s(a1, b1)} ∪ {s(a2, b2)} := by ext; simp
            rw [hu, edgeVerts_union, edgeVerts_singleton ha1 hb1, edgeVerts_singleton ha2 hb2]
            exact (Finset.card_union_le _ _).trans (by
              have := Finset.card_le_two (a := a1) (b := b1)
              have := Finset.card_le_two (a := a2) (b := b2); omega)
          have hmx := hterm_max T1 (Finset.mem_powerset.mpr hT1sub)
          by_cases h3 : (edgeVerts T1).card = 3
          · exact hmx.trans (by rw [h3]; exact le_max_left _ _)
          · have h4 : (edgeVerts T1).card = 4 := by omega
            exact hmx.trans (by rw [h4]; exact le_max_right _ _)
      _ = (R1.card.choose 2) * max (maxInnerA0 R0.card 3) (maxInnerA0 R0.card 4) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  have hmax_mono_ge4 : ∀ k ≥ 4, maxInnerA0 R0.card k ≤ max (innerA 0 R0.card 0 4 R0.card) (innerA 0 R0.card 1 4 R0.card) := by
    intro k hk
    unfold maxInnerA0
    exact max_le_max
      ((innerA_mono_w1 hk (by omega)).trans (innerA_mono_m (min_le_left _ _) le_rfl (by omega)))
      ((innerA_mono_w1 hk (by omega)).trans (innerA_mono_m (min_le_left _ _) le_rfl (by omega)))
  have hL3 : ∑ T1 ∈ R1.powersetCard 3,
      innerA 0 R0.card (if v2 ∈ edgeVerts T1 then 1 else 0)
        (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
      2 * maxInnerA0 R0.card 3 +
      (R1.card.choose 3 - 2) * max (innerA 0 R0.card 0 4 R0.card) (innerA 0 R0.card 1 4 R0.card) := by
    set 𝒯 := (R1.powersetCard 3).filter (fun T => (edgeVerts T).card ≤ 3)
    set 𝒩 := (R1.powersetCard 3).filter (fun T => ¬ (edgeVerts T).card ≤ 3)
    have hsplit := Finset.sum_filter_add_sum_filter_not (R1.powersetCard 3)
      (fun T => (edgeVerts T).card ≤ 3)
      (fun T1 => innerA 0 R0.card (if v2 ∈ edgeVerts T1 then 1 else 0)
        (edgeVerts T1).card (N0 ∩ edgeVerts T1).card)
    rw [← hsplit]
    have h𝒯c : 𝒯.card ≤ 2 := card_triangles_le_two hR1_sub (by omega)
    have h𝒯sum : ∑ T1 ∈ 𝒯, innerA 0 R0.card (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤ 𝒯.card * maxInnerA0 R0.card 3 := by
      calc _ ≤ ∑ _T1 ∈ 𝒯, maxInnerA0 R0.card 3 := by
            refine Finset.sum_le_sum (fun T1 hT1 => ?_)
            have hT1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1
            have hT1c := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).2
            have hle3 := (Finset.mem_filter.mp hT1).2
            have hge3 := (card_edgeVerts_ge_of_card (hT1sub.trans hR1_sub)).2.1 (by omega)
            have heq3 : (edgeVerts T1).card = 3 := by omega
            simpa [heq3] using hterm_max T1 (Finset.mem_powerset.mpr hT1sub)
        _ = 𝒯.card * maxInnerA0 R0.card 3 := by rw [Finset.sum_const, smul_eq_mul]
    have h𝒩sum : ∑ T1 ∈ 𝒩, innerA 0 R0.card (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
        𝒩.card * max (innerA 0 R0.card 0 4 R0.card) (innerA 0 R0.card 1 4 R0.card) := by
      calc _ ≤ ∑ _T1 ∈ 𝒩, max (innerA 0 R0.card 0 4 R0.card) (innerA 0 R0.card 1 4 R0.card) := by
            refine Finset.sum_le_sum (fun T1 hT1 => ?_)
            have hT1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1
            have hge4 : 4 ≤ (edgeVerts T1).card := by have := (Finset.mem_filter.mp hT1).2; omega
            exact (hterm_max T1 (Finset.mem_powerset.mpr hT1sub)).trans (hmax_mono_ge4 _ hge4)
        _ = 𝒩.card * _ := by rw [Finset.sum_const, smul_eq_mul]
    have hcsum : 𝒯.card + 𝒩.card = R1.card.choose 3 := by
      rw [← Finset.card_powersetCard]; exact filter_card_add_filter_not_card _ _
    have hcmp : max (innerA 0 R0.card 0 4 R0.card) (innerA 0 R0.card 1 4 R0.card) ≤ maxInnerA0 R0.card 3 := by
      interval_cases hr : R0.card <;> decide
    by_cases hch : R1.card.choose 3 ≤ 2
    · have h1 := Nat.add_le_add h𝒯sum h𝒩sum
      have h2 : 𝒯.card * maxInnerA0 R0.card 3 +
          𝒩.card * max (innerA 0 R0.card 0 4 R0.card) (innerA 0 R0.card 1 4 R0.card) ≤
          (𝒯.card + 𝒩.card) * maxInnerA0 R0.card 3 := by
        rw [add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hcmp) _
      have h3 : (𝒯.card + 𝒩.card) * maxInnerA0 R0.card 3 ≤ 2 * maxInnerA0 R0.card 3 := by
        rw [hcsum]; exact Nat.mul_le_mul_right _ hch
      change ∑ T1 ∈ 𝒯, _ + ∑ T1 ∈ 𝒩, _ ≤ _
      omega
    · have hdiff : 𝒩.card = (R1.card.choose 3 - 2) + (2 - 𝒯.card) := by omega
      have h1 := Nat.add_le_add h𝒯sum h𝒩sum
      rw [hdiff, add_mul] at h1
      have hswap : 𝒯.card * maxInnerA0 R0.card 3 +
          (2 - 𝒯.card) * max (innerA 0 R0.card 0 4 R0.card) (innerA 0 R0.card 1 4 R0.card) ≤
          2 * maxInnerA0 R0.card 3 := by
        calc _ ≤ 𝒯.card * maxInnerA0 R0.card 3 + (2 - 𝒯.card) * maxInnerA0 R0.card 3 :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hcmp) _
          _ = (𝒯.card + (2 - 𝒯.card)) * maxInnerA0 R0.card 3 := by rw [← add_mul]
          _ = 2 * maxInnerA0 R0.card 3 := by rw [Nat.add_sub_cancel' h𝒯c]
      change ∑ T1 ∈ 𝒯, _ + ∑ T1 ∈ 𝒩, _ ≤ _
      omega
  have hLge4 : ∀ k ≥ 4, ∑ T1 ∈ R1.powersetCard k,
      innerA 0 R0.card (if v2 ∈ edgeVerts T1 then 1 else 0)
        (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
      (R1.card.choose k) * max (innerA 0 R0.card 0 4 R0.card) (innerA 0 R0.card 1 4 R0.card) := by
    intro k hk
    calc _ ≤ ∑ _T1 ∈ R1.powersetCard k, max (innerA 0 R0.card 0 4 R0.card) (innerA 0 R0.card 1 4 R0.card) := by
          refine Finset.sum_le_sum (fun T1 hT1 => ?_)
          have hT1sub := (Finset.mem_powersetCard.mp hT1).1
          have hge4 := (card_edgeVerts_ge_of_card (hT1sub.trans hR1_sub)).2.2
            (by rw [(Finset.mem_powersetCard.mp hT1).2]; omega)
          exact (hterm_max T1 (Finset.mem_powerset.mpr hT1sub)).trans (hmax_mono_ge4 _ hge4)
      _ = (R1.card.choose k) * _ := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  -- Case split on R0.card ∈ 0..5
  interval_cases h0 : R0.card
  · have h1 : R1.card = 5 := by omega
    rw [h1] at hL1 hL2 hL3 hLge4 ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h4 := hLge4 4 (by omega); have h5 := hLge4 5 (by omega)
    have hnum : innerA 0 0 0 0 0 + 5 * maxInnerA0 0 2 +
        (Nat.choose 5 2) * max (maxInnerA0 0 3) (maxInnerA0 0 4) +
        (2 * maxInnerA0 0 3 + (Nat.choose 5 3 - 2) * max (innerA 0 0 0 4 0) (innerA 0 0 1 4 0)) +
        (Nat.choose 5 4) * max (innerA 0 0 0 4 0) (innerA 0 0 1 4 0) +
        (Nat.choose 5 5) * max (innerA 0 0 0 4 0) (innerA 0 0 1 4 0) < 1024 := by decide
    omega
  · have h1 : R1.card = 4 := by omega
    rw [h1] at hL1 hL2 hL3 hLge4 ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h4 := hLge4 4 (by omega)
    have hnum : innerA 0 1 0 0 0 + 4 * maxInnerA0 1 2 +
        (Nat.choose 4 2) * max (maxInnerA0 1 3) (maxInnerA0 1 4) +
        (2 * maxInnerA0 1 3 + (Nat.choose 4 3 - 2) * max (innerA 0 1 0 4 1) (innerA 0 1 1 4 1)) +
        (Nat.choose 4 4) * max (innerA 0 1 0 4 1) (innerA 0 1 1 4 1) < 1024 := by decide
    omega
  · have h1 : R1.card = 3 := by omega
    rw [h1]
    have hR1_v2_le : (R1.filter (fun e => v2 ∈ e)).card ≤ 2 := by
      have hsub : R1.filter (fun e => v2 ∈ e) ⊆ R_O.filter (fun e => v2 ∈ e) := by
        intro e he; exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩
      have := Finset.card_le_card hsub
      change R0.card = 2 at h0
      omega
    exact case_A1_bound_d2 hR1_sub h1 hN0_card hv2_not_N0 hR1_v2_le
  · have h1 : R1.card = 2 := by omega
    rw [h1] at hL1 hL2 ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hnum : innerA 0 3 0 0 0 + 2 * maxInnerA0 3 2 +
        (Nat.choose 2 2) * max (maxInnerA0 3 3) (maxInnerA0 3 4) < 1024 := by decide
    omega
  · have h1 : R1.card = 1 := by omega
    rw [h1] at hL1 ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hnum : innerA 0 4 0 0 0 + 1 * maxInnerA0 4 2 < 1024 := by decide
    omega
  · have h1 : R1.card = 0 := by omega
    rw [h1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hnum : innerA 0 5 0 0 0 < 1024 := by decide
    omega

/-! ### Case A2: `s(v1, v2) ∈ R_O ∧ (edgeVerts R_O).card ≥ 5` -/

private def maxInnerA1 (d0p w1 : ℕ) : ℕ :=
  max (innerA 1 d0p 0 w1 (min d0p w1)) (innerA 1 d0p 1 w1 (min d0p (w1 - 1)))


private lemma iA_10000 : innerA 1 0 0 0 0 = 291 := by decide
private lemma iA_10020 : innerA 1 0 0 2 0 ≤ 69 := by decide
private lemma iA_10030 : innerA 1 0 0 3 0 ≤ 25 := by decide
private lemma iA_10040 : innerA 1 0 0 4 0 ≤ 7 := by decide
private lemma iA_11000 : innerA 1 1 0 0 0 = 393 := by decide
private lemma iA_11121 : innerA 1 1 1 2 (min 1 (2 - 1)) ≤ 170 := by decide
private lemma iA_11021 : innerA 1 1 0 2 (min 1 2) ≤ 107 := by decide
private lemma iA_11131 : innerA 1 1 1 3 1 ≤ 58 := by decide
private lemma iA_11031_34 : innerA 1 1 0 3 1 ≤ 34 := by decide
private lemma iA_11031_58 : innerA 1 1 0 3 1 ≤ 58 := by decide
private lemma iA_11141 : innerA 1 1 1 4 1 ≤ 58 := by decide
private lemma iA_11130 : innerA 1 1 1 3 0 ≤ 58 := by decide
private lemma iA_12000 : innerA 1 2 0 0 0 = 533 := by decide
private lemma iA_12120 : innerA 1 2 1 2 0 ≤ 144 := by decide
private lemma iA_12021 : innerA 1 2 0 2 1 ≤ 144 := by decide
private lemma iA_m22 : maxInnerA1 2 2 ≤ 210 := by decide
private lemma iA_12131 : innerA 1 2 1 3 1 ≤ 62 := by decide
private lemma iA_12142 : innerA 1 2 1 4 2 ≤ 62 := by decide
private lemma iA_12032 : innerA 1 2 0 3 2 ≤ 62 := by decide
private lemma iA_13000 : innerA 1 3 0 0 0 = 720 := by decide
private lemma iA_13121 : innerA 1 3 1 2 1 ≤ 254 := by decide
private lemma iA_13022 : innerA 1 3 0 2 2 ≤ 254 := by decide
private lemma iA_14000 : innerA 1 4 0 0 0 = 964 := by decide

private lemma case_A2_bound_d0 {v2 : V} {R1 : Finset E} {N0p : Finset V}
    (hR1_sub : R1 ⊆ cliqueEdges O0) (h1 : R1.card = 4) (hN0p_card : N0p.card = 0)
    (hv2_not_T1 : ∀ T1 ⊆ R1, v2 ∉ edgeVerts T1) :
    ∑ k ∈ Finset.range (4 + 1),
      ∑ T1 ∈ R1.powersetCard k,
        innerA 1 0 (if v2 ∈ edgeVerts T1 then 1 else 0)
          (edgeVerts T1).card (N0p ∩ edgeVerts T1).card < 1024 := by
  have hterm_b0 : ∀ T1 ∈ R1.powerset, v2 ∉ edgeVerts T1 →
      innerA 1 0 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤
        innerA 1 0 0 (edgeVerts T1).card 0 := by
    intro T1 _ hv2n
    simp only [hv2n, ite_false]
    have h1' : (N0p ∩ edgeVerts T1).card ≤ N0p.card := Finset.card_le_card Finset.inter_subset_left
    have hz : (N0p ∩ edgeVerts T1).card = 0 := by omega
    rw [hz]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hS0 : ∑ T1 ∈ R1.powersetCard 0, innerA 1 0 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card = 291 := by
    simp [Finset.powersetCard_zero, edgeVerts_empty]; exact iA_10000
  have hS1 : ∑ T1 ∈ R1.powersetCard 1, innerA 1 0 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤ 4 * 69 := by
    calc _ ≤ ∑ _T1 ∈ R1.powersetCard 1, 69 := by
          refine Finset.sum_le_sum (fun T1 hT1 => ?_)
          have hT1sub := (Finset.mem_powersetCard.mp hT1).1
          rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT1).2 with ⟨e, rfl⟩
          rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_singleton_self e))) with ⟨a, ha, b, hb, hab, rfl⟩
          have hc2 : (edgeVerts {s(a, b)}).card = 2 := by rw [edgeVerts_singleton ha hb, Finset.card_pair hab]
          have hb := hterm_b0 _ (Finset.mem_powerset.mpr hT1sub) (hv2_not_T1 _ hT1sub)
          rw [hc2] at hb ⊢; exact hb.trans iA_10020
      _ = 4 * 69 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, h1]; decide
  have hS2 : ∑ T1 ∈ R1.powersetCard 2, innerA 1 0 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤ 6 * 25 := by
    calc _ ≤ ∑ _T1 ∈ R1.powersetCard 2, 25 := by
          refine Finset.sum_le_sum (fun T1 hT1 => ?_)
          have hT1sub := (Finset.mem_powersetCard.mp hT1).1
          have hge3 := (card_edgeVerts_ge_of_card (hT1sub.trans hR1_sub)).2.1
            (by rw [(Finset.mem_powersetCard.mp hT1).2])
          have hb := hterm_b0 _ (Finset.mem_powerset.mpr hT1sub) (hv2_not_T1 _ hT1sub)
          exact hb.trans ((innerA_mono_w1 hge3 (by omega)).trans iA_10030)
      _ = 6 * 25 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, h1]; decide
  have hS3 : ∑ T1 ∈ R1.powersetCard 3, innerA 1 0 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤ 4 * 25 := by
    calc _ ≤ ∑ _T1 ∈ R1.powersetCard 3, 25 := by
          refine Finset.sum_le_sum (fun T1 hT1 => ?_)
          have hT1sub := (Finset.mem_powersetCard.mp hT1).1
          have hge3 := (card_edgeVerts_ge_of_card (hT1sub.trans hR1_sub)).2.1
            (by rw [(Finset.mem_powersetCard.mp hT1).2]; omega)
          have hb := hterm_b0 _ (Finset.mem_powerset.mpr hT1sub) (hv2_not_T1 _ hT1sub)
          exact hb.trans ((innerA_mono_w1 hge3 (by omega)).trans iA_10030)
      _ = 4 * 25 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, h1]; decide
  have hS4 : ∑ T1 ∈ R1.powersetCard 4, innerA 1 0 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤ 7 := by
    calc _ ≤ ∑ _T1 ∈ R1.powersetCard 4, 7 := by
          refine Finset.sum_le_sum (fun T1 hT1 => ?_)
          have hT1sub := (Finset.mem_powersetCard.mp hT1).1
          have hge4 := (card_edgeVerts_ge_of_card (hT1sub.trans hR1_sub)).2.2
            (by rw [(Finset.mem_powersetCard.mp hT1).2])
          have hb := hterm_b0 _ (Finset.mem_powerset.mpr hT1sub) (hv2_not_T1 _ hT1sub)
          exact hb.trans ((innerA_mono_w1 hge4 (by omega)).trans iA_10040)
      _ = 7 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, h1]; decide
  omega

private lemma case_A2_bound_d1 {v1 v2 : V} {R_O R1 : Finset E} {N0p : Finset V}
    (hR1_sub : R1 ⊆ cliqueEdges O0) (h1 : R1.card = 3) (hN0p_card : N0p.card = 1)
    (hv2_not_N0p : v2 ∉ N0p) (hVge5 : (edgeVerts R_O).card ≥ 5)
    (hEV_RO : edgeVerts R_O ⊆ insert v1 (insert v2 (N0p ∪ edgeVerts R1)))
    (hR1v2_le1 : (R1.filter (fun e => v2 ∈ e)).card ≤ 1)
    (hv2_in_iff : ∀ T1 ⊆ R1, v2 ∈ edgeVerts T1 ↔ (T1 ∩ R1.filter (fun e => v2 ∈ e)).Nonempty) :
    ∑ k ∈ Finset.range (3 + 1),
      ∑ T1 ∈ R1.powersetCard k,
        innerA 1 1 (if v2 ∈ edgeVerts T1 then 1 else 0)
          (edgeVerts T1).card (N0p ∩ edgeVerts T1).card < 1024 := by
  set R1_v2 := R1.filter (fun e => v2 ∈ e)
  have hterm_b0 : ∀ T1 ∈ R1.powerset, v2 ∉ edgeVerts T1 →
      innerA 1 1 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤
        innerA 1 1 0 (edgeVerts T1).card (min 1 (edgeVerts T1).card) := by
    intro T1 _ hv2n
    simp only [hv2n, ite_false]
    apply innerA_mono_m _ (by omega) (by omega)
    have h1' : (N0p ∩ edgeVerts T1).card ≤ N0p.card := Finset.card_le_card Finset.inter_subset_left
    have h2' : (N0p ∩ edgeVerts T1).card ≤ (edgeVerts T1).card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hterm_b1 : ∀ T1 ∈ R1.powerset, v2 ∈ edgeVerts T1 →
      innerA 1 1 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤
        innerA 1 1 1 (edgeVerts T1).card (min 1 ((edgeVerts T1).card - 1)) := by
    intro T1 _ hv2m
    simp only [hv2m, ite_true]
    apply innerA_mono_m _ (by omega) (by omega)
    have h1' : (N0p ∩ edgeVerts T1).card ≤ N0p.card := Finset.card_le_card Finset.inter_subset_left
    have hsub : N0p ∩ edgeVerts T1 ⊆ (edgeVerts T1).erase v2 := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hv2_not_N0p (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
    have h2' : (N0p ∩ edgeVerts T1).card ≤ (edgeVerts T1).card - 1 := by
      have := Finset.card_le_card hsub; rwa [Finset.card_erase_of_mem hv2m] at this
    omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hS0 : ∑ T1 ∈ R1.powersetCard 0, innerA 1 1 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card = 393 := by
    simp [Finset.powersetCard_zero, edgeVerts_empty]; exact iA_11000
  have hS1 : ∑ T1 ∈ R1.powersetCard 1, innerA 1 1 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤ 170 + 2 * 107 := by
    have hsp := Finset.sum_filter_add_sum_filter_not (R1.powersetCard 1) (fun T1 => v2 ∈ edgeVerts T1)
      (fun T1 => innerA 1 1 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card)
    rw [← hsp]
    have hc1 : ((R1.powersetCard 1).filter (fun T1 => v2 ∈ edgeVerts T1)).card ≤ 1 := by
      have hsub : (R1.powersetCard 1).filter (fun T1 => v2 ∈ edgeVerts T1) ⊆ R1_v2.image (fun e => ({e} : Finset E)) := by
        intro T1 hT1
        have hT1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1
        rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).2 with ⟨e, rfl⟩
        rcases (hv2_in_iff {e} hT1sub).mp (Finset.mem_filter.mp hT1).2 with ⟨e', he'⟩
        have heq : e' = e := Finset.mem_singleton.mp (Finset.mem_inter.mp he').1
        exact Finset.mem_image.mpr ⟨e, heq ▸ (Finset.mem_inter.mp he').2, rfl⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans hR1v2_le1)
    have hcsum : ((R1.powersetCard 1).filter (fun T1 => v2 ∈ edgeVerts T1)).card +
        ((R1.powersetCard 1).filter (fun T1 => ¬ v2 ∈ edgeVerts T1)).card = 3 := by
      have := filter_card_add_filter_not_card (s := R1.powersetCard 1) (p := fun T1 => v2 ∈ edgeVerts T1)
      rw [Finset.card_powersetCard, h1] at this; exact this
    have hA : ∑ T1 ∈ (R1.powersetCard 1).filter (fun T1 => v2 ∈ edgeVerts T1), innerA 1 1 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤
        ((R1.powersetCard 1).filter (fun T1 => v2 ∈ edgeVerts T1)).card * 170 := by
      calc _ ≤ ∑ _T1 ∈ (R1.powersetCard 1).filter (fun T1 => v2 ∈ edgeVerts T1), 170 := by
            refine Finset.sum_le_sum (fun T1 hT1 => ?_)
            have hT1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1
            rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).2 with ⟨e, rfl⟩
            rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_singleton_self e))) with ⟨a, ha, b, hb, hab, rfl⟩
            have hc2 : (edgeVerts {s(a, b)}).card = 2 := by rw [edgeVerts_singleton ha hb, Finset.card_pair hab]
            have hb := hterm_b1 _ (Finset.mem_powerset.mpr hT1sub) (Finset.mem_filter.mp hT1).2
            rw [hc2] at hb ⊢; exact hb.trans iA_11121
        _ = _ * 170 := by rw [Finset.sum_const, smul_eq_mul]
    have hB : ∑ T1 ∈ (R1.powersetCard 1).filter (fun T1 => ¬ v2 ∈ edgeVerts T1), innerA 1 1 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤
        ((R1.powersetCard 1).filter (fun T1 => ¬ v2 ∈ edgeVerts T1)).card * 107 := by
      calc _ ≤ ∑ _T1 ∈ (R1.powersetCard 1).filter (fun T1 => ¬ v2 ∈ edgeVerts T1), 107 := by
            refine Finset.sum_le_sum (fun T1 hT1 => ?_)
            have hT1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1
            rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).2 with ⟨e, rfl⟩
            rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_singleton_self e))) with ⟨a, ha, b, hb, hab, rfl⟩
            have hc2 : (edgeVerts {s(a, b)}).card = 2 := by rw [edgeVerts_singleton ha hb, Finset.card_pair hab]
            have hb := hterm_b0 _ (Finset.mem_powerset.mpr hT1sub) (Finset.mem_filter.mp hT1).2
            rw [hc2] at hb ⊢; exact hb.trans iA_11021
        _ = _ * 107 := by rw [Finset.sum_const, smul_eq_mul]
    omega
  have hS2 : ∑ T1 ∈ R1.powersetCard 2, innerA 1 1 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤ 2 * 58 + 34 := by
    have hsp := Finset.sum_filter_add_sum_filter_not (R1.powersetCard 2) (fun T1 => v2 ∈ edgeVerts T1)
      (fun T1 => innerA 1 1 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card)
    rw [← hsp]
    have hcsum : ((R1.powersetCard 2).filter (fun T1 => v2 ∈ edgeVerts T1)).card +
        ((R1.powersetCard 2).filter (fun T1 => ¬ v2 ∈ edgeVerts T1)).card = 3 := by
      have := filter_card_add_filter_not_card (s := R1.powersetCard 2) (p := fun T1 => v2 ∈ edgeVerts T1)
      rw [Finset.card_powersetCard, h1] at this; exact this
    have hc2 : ((R1.powersetCard 2).filter (fun T1 => v2 ∈ edgeVerts T1)).card ≤ 2 := by
      have hno_ge1 : 1 ≤ ((R1.powersetCard 2).filter (fun T1 => ¬ v2 ∈ edgeVerts T1)).card := by
        have hsub : (R1 \ R1_v2).powersetCard 2 ⊆ (R1.powersetCard 2).filter (fun T1 => ¬ v2 ∈ edgeVerts T1) := by
          intro T1 hT1
          have hT1s := (Finset.mem_powersetCard.mp hT1).1
          have hT1c := (Finset.mem_powersetCard.mp hT1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hT1s.trans Finset.sdiff_subset, hT1c⟩, ?_⟩
          intro hm
          rcases (hv2_in_iff T1 (hT1s.trans Finset.sdiff_subset)).mp hm with ⟨e, he⟩
          exact (Finset.mem_sdiff.mp (hT1s (Finset.mem_inter.mp he).1)).2 (Finset.mem_inter.mp he).2
        have hcard : ((R1 \ R1_v2).powersetCard 2).card = (3 - R1_v2.card).choose 2 := by
          rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), h1]
        have hge : 1 ≤ (3 - R1_v2.card).choose 2 := by interval_cases R1_v2.card <;> decide
        exact hge.trans (hcard ▸ Finset.card_le_card hsub)
      omega
    have hA : ∑ T1 ∈ (R1.powersetCard 2).filter (fun T1 => v2 ∈ edgeVerts T1), innerA 1 1 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤
        ((R1.powersetCard 2).filter (fun T1 => v2 ∈ edgeVerts T1)).card * 58 := by
      calc _ ≤ ∑ _T1 ∈ (R1.powersetCard 2).filter (fun T1 => v2 ∈ edgeVerts T1), 58 := by
            refine Finset.sum_le_sum (fun T1 hT1 => ?_)
            have hT1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1
            have hge3 := (card_edgeVerts_ge_of_card (hT1sub.trans hR1_sub)).2.1
              (by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).2])
            have hb := hterm_b1 _ (Finset.mem_powerset.mpr hT1sub) (Finset.mem_filter.mp hT1).2
            exact hb.trans ((innerA_mono_w1 hge3 (by omega)).trans ((innerA_mono_m (min_le_left _ _) le_rfl (by omega)).trans iA_11131))
        _ = _ * 58 := by rw [Finset.sum_const, smul_eq_mul]
    have hB : ∑ T1 ∈ (R1.powersetCard 2).filter (fun T1 => ¬ v2 ∈ edgeVerts T1), innerA 1 1 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤
        ((R1.powersetCard 2).filter (fun T1 => ¬ v2 ∈ edgeVerts T1)).card * 34 := by
      calc _ ≤ ∑ _T1 ∈ (R1.powersetCard 2).filter (fun T1 => ¬ v2 ∈ edgeVerts T1), 34 := by
            refine Finset.sum_le_sum (fun T1 hT1 => ?_)
            have hT1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1
            have hge3 := (card_edgeVerts_ge_of_card (hT1sub.trans hR1_sub)).2.1
              (by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).2])
            have hb := hterm_b0 _ (Finset.mem_powerset.mpr hT1sub) (Finset.mem_filter.mp hT1).2
            exact hb.trans ((innerA_mono_w1 hge3 (by omega)).trans ((innerA_mono_m (min_le_left _ _) le_rfl (by omega)).trans iA_11031_34))
        _ = _ * 34 := by rw [Finset.sum_const, smul_eq_mul]
    omega
  have hS3 : ∑ T1 ∈ R1.powersetCard 3, innerA 1 1 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤ 58 := by
    have hR1eq : R1.powersetCard 3 = {R1} := by
      ext T; simp only [Finset.mem_powersetCard, Finset.mem_singleton]
      exact ⟨fun ⟨hsub, hc⟩ => Finset.eq_of_subset_of_card_le hsub (by omega), fun h => by subst h; exact ⟨Finset.Subset.rfl, h1⟩⟩
    rw [hR1eq, Finset.sum_singleton]
    have hge3 := (card_edgeVerts_ge_of_card hR1_sub).2.1 (by omega)
    by_cases hv2m : v2 ∈ edgeVerts R1
    · by_cases hge4 : 4 ≤ (edgeVerts R1).card
      · have hb := hterm_b1 R1 (Finset.mem_powerset.mpr Finset.Subset.rfl) hv2m
        exact hb.trans ((innerA_mono_w1 hge4 (by omega)).trans ((innerA_mono_m (min_le_left _ _) le_rfl (by omega)).trans iA_11141))
      · have heq3 : (edgeVerts R1).card = 3 := by omega
        have hm0 : (N0p ∩ edgeVerts R1).card = 0 := by
          have hle : (edgeVerts R_O).card ≤ (insert v1 (insert v2 (N0p ∪ edgeVerts R1))).card :=
            Finset.card_le_card hEV_RO
          have h2in : v2 ∈ N0p ∪ edgeVerts R1 := Finset.mem_union_right _ hv2m
          rw [Finset.insert_eq_of_mem h2in] at hle
          have h1le : (insert v1 (N0p ∪ edgeVerts R1)).card ≤ (N0p ∪ edgeVerts R1).card + 1 :=
            Finset.card_insert_le _ _
          have hu := Finset.card_union_add_card_inter N0p (edgeVerts R1)
          omega
        simp only [hv2m, ite_true]; rw [heq3, hm0]; exact iA_11130
    · have hb := hterm_b0 R1 (Finset.mem_powerset.mpr Finset.Subset.rfl) hv2m
      exact hb.trans ((innerA_mono_w1 hge3 (by omega)).trans ((innerA_mono_m (min_le_left _ _) le_rfl (by omega)).trans iA_11031_58))
  omega

private lemma case_A2_bound_d2 {v1 v2 : V} {R_O R1 : Finset E} {N0p : Finset V}
    (hR1_sub : R1 ⊆ cliqueEdges O0) (h1 : R1.card = 2) (hN0p_card : N0p.card = 2)
    (hv2_not_N0p : v2 ∉ N0p) (hVge5 : (edgeVerts R_O).card ≥ 5)
    (hEV_RO : edgeVerts R_O ⊆ insert v1 (insert v2 (N0p ∪ edgeVerts R1))) :
    ∑ k ∈ Finset.range (2 + 1),
      ∑ T1 ∈ R1.powersetCard k,
        innerA 1 2 (if v2 ∈ edgeVerts T1 then 1 else 0)
          (edgeVerts T1).card (N0p ∩ edgeVerts T1).card < 1024 := by
  have hterm_max : ∀ T1 ∈ R1.powerset,
      innerA 1 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤
        maxInnerA1 2 (edgeVerts T1).card := by
    intro T1 _; unfold maxInnerA1
    by_cases hv2m : v2 ∈ edgeVerts T1
    · simp only [hv2m, ite_true]
      refine (innerA_mono_m ?_ (by omega) (by omega)).trans (le_max_right _ _)
      have h1' : (N0p ∩ edgeVerts T1).card ≤ N0p.card := Finset.card_le_card Finset.inter_subset_left
      have hsub : N0p ∩ edgeVerts T1 ⊆ (edgeVerts T1).erase v2 := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hv2_not_N0p (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
      have h2' : (N0p ∩ edgeVerts T1).card ≤ (edgeVerts T1).card - 1 := by
        have := Finset.card_le_card hsub; rwa [Finset.card_erase_of_mem hv2m] at this
      omega
    · simp only [hv2m, ite_false]
      refine (innerA_mono_m ?_ (by omega) (by omega)).trans (le_max_left _ _)
      have h1' : (N0p ∩ edgeVerts T1).card ≤ N0p.card := Finset.card_le_card Finset.inter_subset_left
      have h2' : (N0p ∩ edgeVerts T1).card ≤ (edgeVerts T1).card := Finset.card_le_card Finset.inter_subset_right
      omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hS0 : ∑ T1 ∈ R1.powersetCard 0, innerA 1 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card = 533 := by
    simp [Finset.powersetCard_zero, edgeVerts_empty]; exact iA_12000
  have hex_z : ∃ z ∈ edgeVerts R1, z ∉ N0p ∧ z ≠ v2 := by
    by_contra h; push Not at h
    have hsub : edgeVerts R1 ⊆ insert v2 N0p := by
      intro x hx
      by_cases hx2 : x = v2
      · exact hx2 ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (by by_contra hn; exact hx2 (h x hx hn))
    have hsub2 : edgeVerts R_O ⊆ insert v1 (insert v2 N0p) := by
      refine hEV_RO.trans (Finset.insert_subset_insert v1 ?_)
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_union.mp hx' with hN | hR
        · exact Finset.mem_insert_of_mem hN
        · exact hsub hR
    have hle := Finset.card_le_card hsub2
    have h1le := Finset.card_insert_le v1 (insert v2 N0p)
    have h2le := Finset.card_insert_le v2 N0p
    omega
  rcases hex_z with ⟨z, hzR1, hzN0p, hzv2⟩
  rcases Finset.mem_filter.mp hzR1 with ⟨_, ez, hezR1, hzez⟩
  rcases Finset.card_eq_two.mp h1 with ⟨ea, eb, heab, hR1eq⟩
  have hez_cases : ez = ea ∨ ez = eb := by
    have : ez ∈ ({ea, eb} : Finset E) := hR1eq ▸ hezR1
    simpa using this
  have hpair_R1 : ∃ e_other ∈ R1, e_other ≠ ez ∧ R1 = {ez, e_other} := by
    rcases hez_cases with rfl | rfl
    · exact ⟨eb, by rw [hR1eq]; simp, heab.symm, hR1eq⟩
    · exact ⟨ea, by rw [hR1eq]; simp, heab, by rw [hR1eq, Finset.pair_comm]⟩
  rcases hpair_R1 with ⟨e_other, he_other, hne_eo, hR1_pair⟩
  have hS1 : ∑ T1 ∈ R1.powersetCard 1, innerA 1 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤ 144 + 210 := by
    have hpc1 : R1.powersetCard 1 = {{ez}, {e_other}} := by
      rw [hR1_pair]
      ext T; simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, hc1⟩
        rcases Finset.card_eq_one.mp hc1 with ⟨e, rfl⟩
        have : e ∈ ({ez, e_other} : Finset E) := hsub (Finset.mem_singleton_self e)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> [left; right] <;> rfl
      · rintro (rfl | rfl) <;> exact ⟨by intro x hx; simp_all, by simp⟩
    have hne_s : ({ez} : Finset E) ≠ {e_other} := fun h => hne_eo (Finset.singleton_injective h).symm
    rw [hpc1, Finset.sum_pair hne_s]
    have hbez : innerA 1 2 (if v2 ∈ edgeVerts {ez} then 1 else 0)
        (edgeVerts {ez}).card (N0p ∩ edgeVerts {ez}).card ≤ 144 := by
      rcases mem_cliqueEdges_iff.mp (hR1_sub hezR1) with ⟨a, ha, b, hb, hab, hezEq⟩
      have hc2 : (edgeVerts {ez}).card = 2 := by
        rw [← hezEq, edgeVerts_singleton ha hb, Finset.card_pair hab]
      have hz_in : z ∈ edgeVerts {ez} :=
        Finset.mem_filter.mpr ⟨(edgeVerts_subset_O0 R1) hzR1, ez, Finset.mem_singleton_self ez, hzez⟩
      rw [hc2]
      by_cases hv2m : v2 ∈ edgeVerts {ez}
      · have hm0 : (N0p ∩ edgeVerts {ez}).card = 0 := by
          have hsub : N0p ∩ edgeVerts {ez} ⊆ ((edgeVerts {ez}).erase z).erase v2 := by
            intro x hx
            have hxN := (Finset.mem_inter.mp hx).1
            have hxW := (Finset.mem_inter.mp hx).2
            exact Finset.mem_erase.mpr ⟨fun h => hv2_not_N0p (h ▸ hxN),
              Finset.mem_erase.mpr ⟨fun h => hzN0p (h ▸ hxN), hxW⟩⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzv2.symm, hv2m⟩),
            Finset.card_erase_of_mem hz_in, hc2] at hle
          omega
        simp only [hv2m, ite_true]; rw [hm0]; exact iA_12120
      · have hm1 : (N0p ∩ edgeVerts {ez}).card ≤ 1 := by
          have hsub : N0p ∩ edgeVerts {ez} ⊆ (edgeVerts {ez}).erase z := by
            intro x hx
            exact Finset.mem_erase.mpr ⟨fun h => hzN0p (h ▸ (Finset.mem_inter.mp hx).1),
              (Finset.mem_inter.mp hx).2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hz_in, hc2] at hle; exact hle
        simp only [hv2m, ite_false]
        exact (innerA_mono_m hm1 (by omega) (by omega)).trans iA_12021
    have hbeo : innerA 1 2 (if v2 ∈ edgeVerts {e_other} then 1 else 0)
        (edgeVerts {e_other}).card (N0p ∩ edgeVerts {e_other}).card ≤ 210 := by
      rcases mem_cliqueEdges_iff.mp (hR1_sub he_other) with ⟨a, ha, b, hb, hab, heoEq⟩
      have hc2 : (edgeVerts {e_other}).card = 2 := by
        rw [← heoEq, edgeVerts_singleton ha hb, Finset.card_pair hab]
      have hm := hterm_max {e_other} (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he_other))
      rw [hc2] at hm ⊢; exact hm.trans iA_m22
    omega
  have hS2 : ∑ T1 ∈ R1.powersetCard 2, innerA 1 2 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤ 62 := by
    have hR1eq : R1.powersetCard 2 = {R1} := by
      ext T; simp only [Finset.mem_powersetCard, Finset.mem_singleton]
      exact ⟨fun ⟨hsub, hc⟩ => Finset.eq_of_subset_of_card_le hsub (by omega), fun h => by subst h; exact ⟨Finset.Subset.rfl, h1⟩⟩
    rw [hR1eq, Finset.sum_singleton]
    have hge3 := (card_edgeVerts_ge_of_card hR1_sub).2.1 (by omega)
    by_cases hv2m : v2 ∈ edgeVerts R1
    · have hm : (N0p ∩ edgeVerts R1).card ≤ min 2 ((edgeVerts R1).card - 2) := by
        have h1' : (N0p ∩ edgeVerts R1).card ≤ N0p.card := Finset.card_le_card Finset.inter_subset_left
        have hsub : N0p ∩ edgeVerts R1 ⊆ ((edgeVerts R1).erase z).erase v2 := by
          intro x hx
          have hxN := (Finset.mem_inter.mp hx).1
          have hxW := (Finset.mem_inter.mp hx).2
          exact Finset.mem_erase.mpr ⟨fun h => hv2_not_N0p (h ▸ hxN),
            Finset.mem_erase.mpr ⟨fun h => hzN0p (h ▸ hxN), hxW⟩⟩
        have h2' := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzv2.symm, hv2m⟩),
          Finset.card_erase_of_mem hzR1] at h2'
        omega
      simp only [hv2m, ite_true]
      by_cases h3 : (edgeVerts R1).card = 3
      · rw [h3] at hm ⊢
        exact (innerA_mono_m hm (by omega) (by omega)).trans iA_12131
      · have hge4 : 4 ≤ (edgeVerts R1).card := by omega
        exact (innerA_mono_w1 hge4 (by omega)).trans ((innerA_mono_m (hm.trans (min_le_left _ _)) (by omega) (by omega)).trans iA_12142)
    · have hm : (N0p ∩ edgeVerts R1).card ≤ 2 := by
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := N0p) (s₂ := edgeVerts R1)); omega
      simp only [hv2m, ite_false]
      exact (innerA_mono_w1 hge3 (by omega)).trans ((innerA_mono_m hm (by omega) (by omega)).trans iA_12032)
  omega

private lemma case_A2_bound {v1 v2 : V} (hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0) (hv12 : v1 ≠ v2)
    {R_O : Finset E} (hRO : R_O ⊆ cliqueEdges O0) (hRO5 : R_O.card = 5)
    (he12 : s(v1, v2) ∈ R_O) (hVge5 : (edgeVerts R_O).card ≥ 5)
    (hdeg : ((R_O.erase s(v1, v2)).filter (fun e => v2 ∈ e)).card ≤
            ((R_O.erase s(v1, v2)).filter (fun e => v1 ∈ e)).card) :
    ∑ T ∈ R_O.powerset,
      wA (edgeVerts T).card
        ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) < 1024 := by
  set Rp := R_O.erase s(v1, v2)
  have hRp4 : Rp.card = 4 := by rw [Finset.card_erase_of_mem he12, hRO5]
  set R0p := Rp.filter (fun e => v1 ∈ e)
  set R1 := Rp.filter (fun e => v1 ∉ e)
  have hdisj_p : Disjoint R0p R1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion_p : R0p ∪ R1 = Rp := filter_union_filter_not _ _
  have hsum_card : R0p.card + R1.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj_p, hunion_p, hRp4]
  have hR0p_sub : R0p ⊆ cliqueEdges O0 := (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans hRO)
  have hR1_sub : R1 ⊆ cliqueEdges O0 := (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans hRO)
  have hR0p_no12 : s(v1, v2) ∉ R0p := fun h => Finset.notMem_erase _ _ (Finset.mem_filter.mp h).1
  have hR1_no12 : s(v1, v2) ∉ R1 := fun h => Finset.notMem_erase _ _ (Finset.mem_filter.mp h).1
  set R0 := insert s(v1, v2) R0p
  have hdisj : Disjoint R0 R1 := by
    rw [Finset.disjoint_insert_left]; exact ⟨hR1_no12, hdisj_p⟩
  have hunion : R0 ∪ R1 = R_O := by
    rw [Finset.insert_union, hunion_p, Finset.insert_erase he12]
  set N0p := (edgeVerts R0p).erase v1
  have hN0p_card : N0p.card = R0p.card :=
    card_other_verts_eq hv1 hR0p_sub (fun e he => (Finset.mem_filter.mp he).2) Finset.Subset.rfl
  have hv2_not_N0p : v2 ∉ N0p := by
    intro h
    rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase h) with ⟨_, e, he, hv2e⟩
    have hv1e := (Finset.mem_filter.mp he).2
    rcases mem_cliqueEdges_iff.mp (hR0p_sub he) with ⟨a, _, b, _, _, rfl⟩
    rcases Sym2.mem_iff.mp hv1e with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hv2e with rfl | rfl
    · exact hv12 rfl
    · exact hR0p_no12 he
    · rw [Sym2.eq_swap] at he; exact hR0p_no12 he
    · exact hv12 rfl
  have hpow_bij : R_O.powerset = (R1.powerset ×ˢ R0.powerset).image (fun p => p.2 ∪ p.1) := by
    ext T; simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hT; refine ⟨T ∩ R1, T ∩ R0, ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
      rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hT]
    · rintro ⟨T1, T0, ⟨h1, h0⟩, rfl⟩; rw [← hunion]; exact Finset.union_subset_union h0 h1
  have hpow_inj : Set.InjOn (fun p : Finset E × Finset E => p.2 ∪ p.1)
      ((R1.powerset ×ˢ R0.powerset : Finset (Finset E × Finset E)) : Set (Finset E × Finset E)) := by
    rintro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 hEq
    have hA1 : A1 ⊆ R1 := Finset.mem_powerset.mp (Finset.mem_product.mp h1).1
    have hB1 : B1 ⊆ R0 := Finset.mem_powerset.mp (Finset.mem_product.mp h1).2
    have hA2 : A2 ⊆ R1 := Finset.mem_powerset.mp (Finset.mem_product.mp h2).1
    have hB2 : B2 ⊆ R0 := Finset.mem_powerset.mp (Finset.mem_product.mp h2).2
    have h1' : B1 = B2 := by
      have := congrArg (fun X => X ∩ R0) hEq
      simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB1,
        Finset.inter_eq_left.mpr hB2, Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hA1),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hA2), Finset.union_empty] at this; exact this
    have h2' : A1 = A2 := by
      have := congrArg (fun X => X ∩ R1) hEq
      simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA1,
        Finset.inter_eq_left.mpr hA2, Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hB1),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hB2), Finset.empty_union] at this; exact this
    exact Prod.ext h2' h1'
  rw [hpow_bij, Finset.sum_image hpow_inj, Finset.sum_product]
  have hle_inner :
      ∑ T1 ∈ R1.powerset, ∑ T0 ∈ R0.powerset,
        wA (edgeVerts (T0 ∪ T1)).card
          ((if v1 ∈ edgeVerts (T0 ∪ T1) then 1 else 0) +
           (if v2 ∈ edgeVerts (T0 ∪ T1) then 1 else 0)) ≤
      ∑ T1 ∈ R1.powerset,
        innerA 1 R0p.card (if v2 ∈ edgeVerts T1 then 1 else 0)
          (edgeVerts T1).card (N0p ∩ edgeVerts T1).card := by
    refine Finset.sum_le_sum (fun T1 hT1 => ?_)
    exact sum_T0_le_innerA1 hv1 hv2 hv12 hR0p_sub hR1_sub
      (fun e he => (Finset.mem_filter.mp he).2) hR0p_no12
      (fun e he => (Finset.mem_filter.mp he).2) (Finset.mem_powerset.mp hT1)
  refine lt_of_le_of_lt hle_inner ?_
  have hEV_RO : edgeVerts R_O ⊆ insert v1 (insert v2 (N0p ∪ edgeVerts R1)) := by
    rw [← hunion]
    intro x hx
    rw [edgeVerts_union, Finset.mem_union] at hx
    rcases hx with h0 | h1
    · have hR0eq : R0 = {s(v1, v2)} ∪ R0p := by ext; simp [R0]
      rw [hR0eq, edgeVerts_union, edgeVerts_singleton hv1 hv2, Finset.mem_union] at h0
      rcases h0 with h12 | h0p
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h12 ⊢
        rcases h12 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · by_cases hx1 : x = v1
        · exact hx1 ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hx1, h0p⟩)))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1))
  set R1_v2 := R1.filter (fun e => v2 ∈ e)
  have hR1_v2_le : R1_v2.card ≤ R0p.card := by
    have hsub : R1_v2 ⊆ Rp.filter (fun e => v2 ∈ e) := by
      intro e he; exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩
    exact (Finset.card_le_card hsub).trans hdeg
  have hv2_in_iff : ∀ T1 ⊆ R1, v2 ∈ edgeVerts T1 ↔ (T1 ∩ R1_v2).Nonempty := by
    intro T1 hT1
    constructor
    · intro h
      rcases Finset.mem_filter.mp h with ⟨_, e, he, hv2e⟩
      exact ⟨e, Finset.mem_inter.mpr ⟨he, Finset.mem_filter.mpr ⟨hT1 he, hv2e⟩⟩⟩
    · rintro ⟨e, he⟩
      exact Finset.mem_filter.mpr ⟨hv2, e, (Finset.mem_inter.mp he).1,
        (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2⟩
  have hpart : R1.powerset = (Finset.range (R1.card + 1)).biUnion (fun k => R1.powersetCard k) := by
    ext T1; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro h; exact ⟨T1.card, Nat.lt_succ_of_le (Finset.card_le_card h), h, rfl⟩
    · rintro ⟨_, _, h, _⟩; exact h
  rw [hpart, Finset.sum_biUnion]
  swap
  · intro i _ j _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro T h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hR0ple4 : R0p.card ≤ 4 := by omega
  interval_cases h0 : R0p.card
  · have h1 : R1.card = 4 := by omega
    rw [h1]
    have hv2_not_T1 : ∀ T1 ⊆ R1, v2 ∉ edgeVerts T1 := by
      intro T1 hT1 hm
      rcases (hv2_in_iff T1 hT1).mp hm with ⟨e, he⟩
      have : 0 < R1_v2.card := Finset.card_pos.mpr ⟨e, (Finset.mem_inter.mp he).2⟩
      omega
    exact case_A2_bound_d0 hR1_sub h1 hN0p_card hv2_not_T1
  · have h1 : R1.card = 3 := by omega
    rw [h1]
    exact case_A2_bound_d1 hR1_sub h1 hN0p_card hv2_not_N0p hVge5 hEV_RO hR1_v2_le hv2_in_iff
  · have h1 : R1.card = 2 := by omega
    rw [h1]
    exact case_A2_bound_d2 hR1_sub h1 hN0p_card hv2_not_N0p hVge5 hEV_RO
  · have h1 : R1.card = 1 := by omega
    rw [h1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hS0 : ∑ T1 ∈ R1.powersetCard 0, innerA 1 3 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card = 720 := by
      simp [Finset.powersetCard_zero, edgeVerts_empty]; exact iA_13000
    have hS1 : ∑ T1 ∈ R1.powersetCard 1, innerA 1 3 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card ≤ 254 := by
      calc _ ≤ ∑ _T1 ∈ R1.powersetCard 1, 254 := by
            refine Finset.sum_le_sum (fun T1 hT1 => ?_)
            have hT1sub := (Finset.mem_powersetCard.mp hT1).1
            rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT1).2 with ⟨e, rfl⟩
            rcases mem_cliqueEdges_iff.mp (hR1_sub (hT1sub (Finset.mem_singleton_self e))) with ⟨a, ha, b, hb, hab, rfl⟩
            have hc2 : (edgeVerts {s(a, b)}).card = 2 := by rw [edgeVerts_singleton ha hb, Finset.card_pair hab]
            by_cases hv2m : v2 ∈ edgeVerts {s(a, b)}
            · simp only [hv2m, ite_true, hc2]
              have hsub : N0p ∩ edgeVerts {s(a, b)} ⊆ (edgeVerts {s(a, b)}).erase v2 := by
                intro x hx
                exact Finset.mem_erase.mpr ⟨fun h => hv2_not_N0p (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
              have h2' : (N0p ∩ edgeVerts {s(a, b)}).card ≤ 1 := by
                have := Finset.card_le_card hsub; rwa [Finset.card_erase_of_mem hv2m, hc2] at this
              exact (innerA_mono_m h2' (by omega) (by omega)).trans iA_13121
            · simp only [hv2m, ite_false, hc2]
              have h2' : (N0p ∩ edgeVerts {s(a, b)}).card ≤ 2 := by
                have := Finset.card_le_card (Finset.inter_subset_right (s₁ := N0p) (s₂ := edgeVerts {s(a, b)})); omega
              exact (innerA_mono_m h2' (by omega) (by omega)).trans iA_13022
        _ = 254 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, h1]; decide
    omega
  · have h1 : R1.card = 0 := by omega
    rw [h1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hS0 : ∑ T1 ∈ R1.powersetCard 0, innerA 1 4 (if v2 ∈ edgeVerts T1 then 1 else 0) (edgeVerts T1).card (N0p ∩ edgeVerts T1).card = 964 := by
      simp [Finset.powersetCard_zero, edgeVerts_empty]; exact iA_14000
    omega

/-! ### Master theorem combining B1, B2, A-small, A1, A2 -/

private lemma main_rO_eq_5 (F : Finset E)
    (_hF : F ⊆ K11) (_hdisj : Disjoint F (cliqueEdges S0))
    (hR7 : (K11 \ (F ∪ cliqueEdges S0)).card = 7)
    (hRO5 : ((K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).card = 5) :
    singleSafe S0 false F (cliqueEdges S0) := by
  set R := K11 \ (F ∪ cliqueEdges S0)
  set R_O := R ∩ cliqueEdges O0
  set R_C := R \ cliqueEdges O0
  have hRO_sub : R_O ⊆ cliqueEdges O0 := Finset.inter_subset_right
  have hRC2 : R_C.card = 2 := by
    have h1 := Finset.card_sdiff_add_card_inter R (cliqueEdges O0)
    change R.card = 7 at hR7
    change R_O.card = 5 at hRO5
    change R_C.card + R_O.card = R.card at h1
    omega
  rcases Finset.card_eq_two.mp hRC2 with ⟨e1, e2, he12, hRC_eq⟩
  have he1_in : e1 ∈ R_C := by rw [hRC_eq]; simp
  have he2_in : e2 ∈ R_C := by rw [hRC_eq]; simp
  have hcross_form : ∀ e ∈ R_C, ∃ s ∈ S0, ∃ v ∈ O0, e = s(s, v) := by
    intro e he
    have heR := (Finset.mem_sdiff.mp he).1
    have heO := (Finset.mem_sdiff.mp he).2
    have heK := (Finset.mem_sdiff.mp heR).1
    have heS : e ∉ cliqueEdges S0 := fun h => (Finset.mem_sdiff.mp heR).2 (Finset.mem_union_right _ h)
    rcases edge_K11_trichotomy heK with hS | hO | hC
    · exact absurd hS heS
    · exact absurd hO heO
    · exact hC
  rcases hcross_form e1 he1_in with ⟨s1, hs1, v1, hv1, rfl⟩
  rcases hcross_form e2 he2_in with ⟨s2, hs2, v2, hv2, rfl⟩
  have hPempty_valid : validPairing F ∅ := ⟨by simp, by simp⟩
  have hPempty_disj : Disjoint (pairEdges ∅) (cliqueEdges O0) := by simp [pairEdges]
  have hPempty_noO : ∀ Q ∈ O0.powersetCard 5, ∀ p ∈ (∅ : Finset (E × E)),
      ¬ (p.1 ∈ cliqueEdges Q ∧ p.2 ∈ cliqueEdges Q) := by simp
  by_cases hsEq : s1 = s2
  · -- Case A: s1 = s2, so v1 ≠ v2
    subst hsEq
    have hv12 : v1 ≠ v2 := fun h => he12 (by rw [h])
    by_cases h12in : s(v1, v2) ∈ R_O
    · by_cases hV4 : (edgeVerts R_O).card = 4
      · -- Subcase A-small: use P = pairingA s1 v1 v2
        rcases pairingA_valid hv1 hv2 hv12 hRC_eq with ⟨hPv, hPd, hPn⟩
        refine ⟨Finset.Subset.rfl, pairingA s1 v1 v2, hPv, ?_, by simp⟩
        rw [pot5_expansion hPd hPn]
        have hcongr : ∀ T ∈ R_O.powerset,
            ((O0.powersetCard 5).filter (fun Q => edgeVerts T ⊆ Q)).card +
              ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A),
                mP F (pairingA s1 v1 v2) A =
            wAP (edgeVerts T).card
              ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) := by
          intro T _
          have hsum : ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A),
                mP F (pairingA s1 v1 v2) A =
              ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A),
                (4 + if (v1 ∈ A ∧ v2 ∉ A) ∨ (v1 ∉ A ∧ v2 ∈ A) then 4 else 0) :=
            Finset.sum_congr rfl (fun A hA =>
              mP_case_A_small hs1 hv1 hv2 hv12 hRC_eq (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1)
          rw [hsum, weight_AP hv1 hv2 hv12 (edgeVerts_subset_O0 T)]
        rw [Finset.sum_congr rfl hcongr]
        exact case_A_small_bound hv1 hv2 hv12 hRO_sub hRO5 h12in hV4
      · -- Subcase A2: s(v1, v2) ∈ R_O and (edgeVerts R_O).card ≥ 5
        have hVge4 := (card_edgeVerts_ge_of_card hRO_sub).2.2 (by omega)
        have hVge5 : (edgeVerts R_O).card ≥ 5 := by omega
        refine ⟨Finset.Subset.rfl, ∅, hPempty_valid, ?_, by simp⟩
        rw [pot5_expansion hPempty_disj hPempty_noO]
        have hcongr : ∀ T ∈ R_O.powerset,
            ((O0.powersetCard 5).filter (fun Q => edgeVerts T ⊆ Q)).card +
              ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A), mP F ∅ A =
            wA (edgeVerts T).card
              ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) := by
          intro T _
          have hsum : ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A), mP F ∅ A =
              ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A),
                (4 + (if v1 ∈ A then 1 else 0) + (if v2 ∈ A then 1 else 0) +
                  (if v1 ∈ A ∧ v2 ∈ A then 1 else 0)) :=
            Finset.sum_congr rfl (fun A hA =>
              mP_case_A_empty hs1 hv1 hv2 hv12 hRC_eq (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1)
          rw [hsum, weight_A hv1 hv2 hv12 (edgeVerts_subset_O0 T)]
        rw [Finset.sum_congr rfl hcongr]
        by_cases hdeg : ((R_O.erase s(v1, v2)).filter (fun e => v2 ∈ e)).card ≤
                        ((R_O.erase s(v1, v2)).filter (fun e => v1 ∈ e)).card
        · exact case_A2_bound hv1 hv2 hv12 hRO_sub hRO5 h12in hVge5 hdeg
        · have hdeg' : ((R_O.erase s(v2, v1)).filter (fun e => v1 ∈ e)).card ≤
                       ((R_O.erase s(v2, v1)).filter (fun e => v2 ∈ e)).card := by
            rw [Sym2.eq_swap]; omega
          have h12in' : s(v2, v1) ∈ R_O := by rwa [Sym2.eq_swap]
          have hcomm : ∑ T ∈ R_O.powerset,
              wA (edgeVerts T).card
                ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) =
              ∑ T ∈ R_O.powerset,
              wA (edgeVerts T).card
                ((if v2 ∈ edgeVerts T then 1 else 0) + (if v1 ∈ edgeVerts T then 1 else 0)) :=
            Finset.sum_congr rfl (fun _ _ => by rw [add_comm])
          rw [hcomm]
          exact case_A2_bound hv2 hv1 hv12.symm hRO_sub hRO5 h12in' hVge5 hdeg'
    · -- Subcase A1: s(v1, v2) ∉ R_O
      refine ⟨Finset.Subset.rfl, ∅, hPempty_valid, ?_, by simp⟩
      rw [pot5_expansion hPempty_disj hPempty_noO]
      have hcongr : ∀ T ∈ R_O.powerset,
          ((O0.powersetCard 5).filter (fun Q => edgeVerts T ⊆ Q)).card +
            ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A), mP F ∅ A =
          wA (edgeVerts T).card
            ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) := by
        intro T _
        have hsum : ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A), mP F ∅ A =
            ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A),
              (4 + (if v1 ∈ A then 1 else 0) + (if v2 ∈ A then 1 else 0) +
                (if v1 ∈ A ∧ v2 ∈ A then 1 else 0)) :=
          Finset.sum_congr rfl (fun A hA =>
            mP_case_A_empty hs1 hv1 hv2 hv12 hRC_eq (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1)
        rw [hsum, weight_A hv1 hv2 hv12 (edgeVerts_subset_O0 T)]
      rw [Finset.sum_congr rfl hcongr]
      by_cases hdeg : (R_O.filter (fun e => v2 ∈ e)).card ≤ (R_O.filter (fun e => v1 ∈ e)).card
      · exact case_A1_bound hv1 hv12 hRO_sub hRO5 h12in hdeg
      · have hdeg' : (R_O.filter (fun e => v1 ∈ e)).card ≤ (R_O.filter (fun e => v2 ∈ e)).card := by omega
        have hno12' : s(v2, v1) ∉ R_O := by rwa [Sym2.eq_swap]
        have hcomm : ∑ T ∈ R_O.powerset,
            wA (edgeVerts T).card
              ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) =
            ∑ T ∈ R_O.powerset,
            wA (edgeVerts T).card
              ((if v2 ∈ edgeVerts T then 1 else 0) + (if v1 ∈ edgeVerts T then 1 else 0)) :=
          Finset.sum_congr rfl (fun _ _ => by rw [add_comm])
        rw [hcomm]
        exact case_A1_bound hv2 hv12.symm hRO_sub hRO5 hno12' hdeg'
  · -- Case B: s1 ≠ s2
    by_cases hvEq : v1 = v2
    · -- Case B1: v1 = v2
      subst hvEq
      refine ⟨Finset.Subset.rfl, ∅, hPempty_valid, ?_, by simp⟩
      rw [pot5_expansion hPempty_disj hPempty_noO]
      have hcongr : ∀ T ∈ R_O.powerset,
          ((O0.powersetCard 5).filter (fun Q => edgeVerts T ⊆ Q)).card +
            ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A), mP F ∅ A =
          if v1 ∈ edgeVerts T then wB1 true ((edgeVerts T).card - 1)
          else wB1 false (edgeVerts T).card := by
        intro T _
        have hsum : ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A), mP F ∅ A =
            ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A),
              (4 + if v1 ∈ A then 2 else 0) :=
          Finset.sum_congr rfl (fun A hA =>
            mP_case_B1 hs1 hs2 hsEq hv1 hRC_eq (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1)
        rw [hsum, weight_B1 hv1 (edgeVerts_subset_O0 T)]
      rw [Finset.sum_congr rfl hcongr]
      exact case_B1_bound hv1 hRO_sub hRO5
    · -- Case B2: v1 ≠ v2
      refine ⟨Finset.Subset.rfl, ∅, hPempty_valid, ?_, by simp⟩
      rw [pot5_expansion hPempty_disj hPempty_noO]
      have hcongr : ∀ T ∈ R_O.powerset,
          ((O0.powersetCard 5).filter (fun Q => edgeVerts T ⊆ Q)).card +
            ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A), mP F ∅ A =
          wB2 (edgeVerts T).card
            ((if v1 ∈ edgeVerts T then 1 else 0) + (if v2 ∈ edgeVerts T then 1 else 0)) := by
        intro T _
        have hsum : ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A), mP F ∅ A =
            ∑ A ∈ (O0.powersetCard 4).filter (fun A => edgeVerts T ⊆ A),
              (4 + (if v1 ∈ A then 1 else 0) + (if v2 ∈ A then 1 else 0)) :=
          Finset.sum_congr rfl (fun A hA =>
            mP_case_B2 hs1 hs2 hsEq hv1 hv2 hRC_eq (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1)
        rw [hsum, weight_B2 hv1 hv2 (edgeVerts_subset_O0 T)]
      rw [Finset.sum_congr rfl hcongr]
      exact case_B2_bound hv1 hv2 hvEq hRO_sub hRO5

theorem goal : (
  let K := (⊤ : SimpleGraph (Fin 11)).edgeFinset;
  let S0 : Finset (Fin 11) := {7, 8, 9, 10};
  let O0 : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 6};
  let cliqueEdges (S : Finset (Fin 11)) : Finset (Sym2 (Fin 11)) :=
    S.offDiag.image (fun p => Sym2.mk p.1 p.2);
  let pairEdges (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : Finset (Sym2 (Fin 11)) :=
    P.biUnion (fun p => ({p.1, p.2} : Finset (Sym2 (Fin 11))));
  let validPairing (F : Finset (Sym2 (Fin 11)))
      (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : Prop :=
    (∀ p ∈ P, p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2);
  let alive (B : Finset (Sym2 (Fin 11))) (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11)))
      (Q : Finset (Fin 11)) : Prop :=
    (∀ e ∈ cliqueEdges Q, e ∉ B) ∧ ∀ p ∈ P, ¬ (p.1 ∈ cliqueEdges Q ∧ p.2 ∈ cliqueEdges Q);
  let pot5 (F B : Finset (Sym2 (Fin 11))) (P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : ℕ :=
    ∑ Q ∈ ((Finset.univ : Finset (Fin 11)).powersetCard 5).filter (fun Q => alive B P Q),
      2 ^ (cliqueEdges Q \ (F \ pairEdges P)).card;
  let singleSafe (S : Finset (Fin 11)) (red : Bool) (F B : Finset (Sym2 (Fin 11))) : Prop :=
    cliqueEdges S ⊆ B ∧
    ∃ P : Finset (Sym2 (Fin 11) × Sym2 (Fin 11)),
      validPairing F P ∧
      pot5 F B P < 1024 ∧
      (red = true → ∀ e ∈ F \ pairEdges P, pot5 (F.erase e) B P < 1024);
  let mixedPot (O : Finset (Fin 11)) (𝒜 : Finset (Finset (Fin 11)))
      (FO B : Finset (Sym2 (Fin 11))) (PO : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) : ℕ :=
    (∑ Q ∈ (O.powersetCard 5).filter (fun Q => alive B PO Q ∧ ∀ A ∈ 𝒜, ¬ A ⊆ Q),
        2 ^ (cliqueEdges Q \ (FO \ pairEdges PO)).card) +
    16 * (∑ A ∈ 𝒜.filter (fun A => alive B PO A),
        2 ^ (cliqueEdges A \ (FO \ pairEdges PO)).card);
  let boardSafe (S : Finset (Fin 11)) (red : Bool) (F B : Finset (Sym2 (Fin 11))) : Prop :=
    cliqueEdges S ⊆ B ∧
    let O := Finset.univ \ S
    let FO := F ∩ cliqueEdges O
    ∃ (Pcross PO : Finset (Sym2 (Fin 11) × Sym2 (Fin 11))) (𝒜 : Finset (Finset (Fin 11))),
      𝒜 ⊆ O.powersetCard 4 ∧
      validPairing (F \ cliqueEdges O) Pcross ∧
      validPairing FO PO ∧
      (∀ s ∈ S, ∀ A ∈ O.powersetCard 4, A ∉ 𝒜 → ¬ alive B Pcross (insert s A)) ∧
      mixedPot O 𝒜 FO B PO < 1024 ∧
      (red = true → ∀ e ∈ FO \ pairEdges PO, mixedPot O 𝒜 (FO.erase e) B PO < 1024);
  let safe (S : Finset (Fin 11)) (red : Bool) (F B : Finset (Sym2 (Fin 11))) : Prop :=
    singleSafe S red F B ∨ boardSafe S red F B;
  ∀ (F : Finset (Sym2 (Fin 11))),
    F ⊆ K → Disjoint F (cliqueEdges S0) →
    (K \ (F ∪ cliqueEdges S0)).card = 7 →
    ((K \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).card = 5 →
    safe S0 false F (cliqueEdges S0)
) :=
  fun F hF hdisj hR7 hRO5 => Or.inl (main_rO_eq_5 F hF hdisj hR7 hRO5)
end ProofMesh.Node_p778_eleven_budget7_rO_eq_5
end
