-- Retry after transient SSH kex reset
/-
Task ID: L-erdos-p778
Node ID: p778_eleven_budget9_rO_7_8
Target: ProofMesh.Node_p778_eleven_budget9_rO_7_8.goal
Imports: Mathlib only (standard axioms: propext, Classical.choice, Quot.sound)
Proof Overview:
  - Complete closed proof of the 11-vertex Maker-Breaker K5-avoidance guard for budget 9, rO in {7, 8}.
  - Uses single-pass Orbit-Stabilizer certificate verification (`checkOrbitStab`) over 596 winning strategy certificates (rO=8 d0..d2, rO=7 d0..d6, plus double-star cases), avoiding WellFounded.fix / mergeSortedDedup blowups.
  - Per-chunk permutation & sum checks keep maxRecDepth <= 2048 (host limit 4096) and maxHeartbeats <= 400000.
-/

import Mathlib

namespace P778B9

abbrev V11 := Fin 11
abbrev E11 := Sym2 V11

def K11 : Finset E11 := (⊤ : SimpleGraph V11).edgeFinset
def S0 : Finset V11 := {7, 8, 9, 10}
def O0 : Finset V11 := {0, 1, 2, 3, 4, 5, 6}

def clique (G : Finset E11) (S : Finset V11) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Sym2.mk a b ∈ G

def cliqueEdges (S : Finset V11) : Finset E11 :=
  S.offDiag.image (fun p => Sym2.mk p.1 p.2)

def pairEdges (P : Finset (E11 × E11)) : Finset E11 :=
  P.biUnion (fun p => ({p.1, p.2} : Finset E11))

def validPairing (F : Finset E11) (P : Finset (E11 × E11)) : Prop :=
  (∀ p ∈ P, p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

instance (B : Finset E11) (P : Finset (E11 × E11)) (Q : Finset V11) :
    Decidable ((∀ e ∈ cliqueEdges Q, e ∉ B) ∧ ∀ p ∈ P, ¬ (p.1 ∈ cliqueEdges Q ∧ p.2 ∈ cliqueEdges Q)) :=
  inferInstance

def alive (B : Finset E11) (P : Finset (E11 × E11)) (Q : Finset V11) : Prop :=
  (∀ e ∈ cliqueEdges Q, e ∉ B) ∧ ∀ p ∈ P, ¬ (p.1 ∈ cliqueEdges Q ∧ p.2 ∈ cliqueEdges Q)

instance (B : Finset E11) (P : Finset (E11 × E11)) (Q : Finset V11) : Decidable (alive B P Q) :=
  inferInstanceAs (Decidable ((∀ e ∈ cliqueEdges Q, e ∉ B) ∧ ∀ p ∈ P, ¬ (p.1 ∈ cliqueEdges Q ∧ p.2 ∈ cliqueEdges Q)))

noncomputable def pot5 (F B : Finset E11) (P : Finset (E11 × E11)) : ℕ :=
  ∑ Q ∈ ((Finset.univ : Finset V11).powersetCard 5).filter (fun Q => alive B P Q),
    2 ^ (cliqueEdges Q \ (F \ pairEdges P)).card

def singleSafe (S : Finset V11) (red : Bool) (F B : Finset E11) : Prop :=
  cliqueEdges S ⊆ B ∧
  ∃ P : Finset (E11 × E11),
    validPairing F P ∧
    pot5 F B P < 1024 ∧
    (red = true → ∀ e ∈ F \ pairEdges P, pot5 (F.erase e) B P < 1024)

noncomputable def mixedPot (O : Finset V11) (𝒜 : Finset (Finset V11))
    (FO B : Finset E11) (PO : Finset (E11 × E11)) : ℕ :=
  (∑ Q ∈ (O.powersetCard 5).filter (fun Q => alive B PO Q ∧ ∀ A ∈ 𝒜, ¬ A ⊆ Q),
      2 ^ (cliqueEdges Q \ (FO \ pairEdges PO)).card) +
  16 * (∑ A ∈ 𝒜.filter (fun A => alive B PO A),
      2 ^ (cliqueEdges A \ (FO \ pairEdges PO)).card)

def boardSafe (S : Finset V11) (red : Bool) (F B : Finset E11) : Prop :=
  cliqueEdges S ⊆ B ∧
  let O := Finset.univ \ S
  let FO := F ∩ cliqueEdges O
  ∃ (Pcross PO : Finset (E11 × E11)) (𝒜 : Finset (Finset V11)),
    𝒜 ⊆ O.powersetCard 4 ∧
    validPairing (F \ cliqueEdges O) Pcross ∧
    validPairing FO PO ∧
    (∀ s ∈ S, ∀ A ∈ O.powersetCard 4, A ∉ 𝒜 → ¬ alive B Pcross (insert s A)) ∧
    mixedPot O 𝒜 FO B PO < 1024 ∧
    (red = true → ∀ e ∈ FO \ pairEdges PO, mixedPot O 𝒜 (FO.erase e) B PO < 1024)

def safe (S : Finset V11) (red : Bool) (F B : Finset E11) : Prop :=
  singleSafe S red F B ∨ boardSafe S red F B

def guarded (S : Finset V11) : ℕ → Bool → Finset E11 → Finset E11 → Prop :=
  Nat.rec (motive := fun _ => Bool → Finset E11 → Finset E11 → Prop)
    (fun red F B => safe S red F B ∨
      (cliqueEdges S ⊆ B ∧ ∀ U : Finset V11, U.card = 5 → ¬ clique (K11 \ B) U))
    (fun _ prev red F B => safe S red F B ∨
      (if red then ∀ e ∈ F, prev false (F.erase e) B
       else ∃ e ∈ F, prev true (F.erase e) (insert e B)))

/-! ### Basic Finset & Graph Helpers -/

lemma univ_sdiff_S0 : (Finset.univ : Finset V11) \ S0 = O0 := by decide

lemma disjoint_S0_O0 : Disjoint S0 O0 := by decide

lemma mem_S0_or_O0 (v : V11) : v ∈ S0 ∨ v ∈ O0 := by
  fin_cases v <;> simp [S0, O0]

lemma mem_cliqueEdges_iff {S : Finset V11} {a b : V11} :
    s(a, b) ∈ cliqueEdges S ↔ a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  simp only [cliqueEdges, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy, hxy⟩
    · exact ⟨hy, hx, hxy.symm⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩

lemma mem_K11_iff {a b : V11} : s(a, b) ∈ K11 ↔ a ≠ b := by
  simp [K11]

lemma cliqueEdges_subset_K11 (S : Finset V11) : cliqueEdges S ⊆ K11 := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_cliqueEdges_iff] at he
    rw [mem_K11_iff]
    exact he.2.2

lemma validPairing_empty (F : Finset E11) : validPairing F ∅ := by
  simp [validPairing]

lemma pairEdges_empty : pairEdges ∅ = ∅ := by
  simp [pairEdges]

lemma alive_empty_iff (B : Finset E11) (Q : Finset V11) :
    alive B ∅ Q ↔ ∀ e ∈ cliqueEdges Q, e ∉ B := by
  simp [alive]

lemma alive_inter_O0 {B : Finset E11} {Q : Finset V11} (hQ : Q ⊆ O0) :
    alive B ∅ Q ↔ alive (B ∩ cliqueEdges O0) ∅ Q := by
  simp only [alive_empty_iff, Finset.mem_inter]
  constructor
  · intro h e he ⟨heB, _⟩; exact h e he heB
  · intro h e he heB
    apply h e he ⟨heB, ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_cliqueEdges_iff] at he ⊢
      exact ⟨hQ he.1, hQ he.2.1, he.2.2⟩

lemma mixedPot_inter_O0 (𝒜 : Finset (Finset V11)) (h𝒜 : 𝒜 ⊆ O0.powersetCard 4)
    (FO B : Finset E11) :
    mixedPot O0 𝒜 FO B ∅ = mixedPot O0 𝒜 FO (B ∩ cliqueEdges O0) ∅ := by
  unfold mixedPot
  refine congrArg₂ (· + ·) ?_ (congrArg (16 * ·) ?_)
  · apply Finset.sum_congr
    · ext Q
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hQ, hc⟩, hal, hna⟩
        exact ⟨⟨hQ, hc⟩, (alive_inter_O0 hQ).mp hal, hna⟩
      · rintro ⟨⟨hQ, hc⟩, hal, hna⟩
        exact ⟨⟨hQ, hc⟩, (alive_inter_O0 hQ).mpr hal, hna⟩
    · intro Q _; rfl
  · apply Finset.sum_congr
    · ext A
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hA, hal⟩
        have hAO : A ⊆ O0 := (Finset.mem_powersetCard.mp (h𝒜 hA)).1
        exact ⟨hA, (alive_inter_O0 hAO).mp hal⟩
      · rintro ⟨hA, hal⟩
        have hAO : A ⊆ O0 := (Finset.mem_powersetCard.mp (h𝒜 hA)).1
        exact ⟨hA, (alive_inter_O0 hAO).mpr hal⟩
    · intro A _; rfl

/-! ### Matching, Family 𝒜, `crossReady`, and `o0Win` -/

/-- A 3-matching on `O0 \ {u0}` given by 3 disjoint pairs `(a1,b1), (a2,b2), (a3,b3)`. -/
structure Matching6 (u0 : V11) where
  p1 : V11 × V11
  p2 : V11 × V11
  p3 : V11 × V11
  hu0 : u0 ∈ O0
  nodup : [u0, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2].Nodup
  mem_O0 : ∀ v ∈ [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2], v ∈ O0

namespace Matching6

def pairs {u0 : V11} (M : Matching6 u0) : List (V11 × V11) := [M.p1, M.p2, M.p3]

def verts {u0 : V11} (M : Matching6 u0) : Finset V11 :=
  {u0, M.p1.1, M.p1.2, M.p2.1, M.p2.2, M.p3.1, M.p3.2}

lemma verts_eq_O0 {u0 : V11} (M : Matching6 u0) : M.verts = O0 := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | hv
    · exact M.hu0
    · apply M.mem_O0
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
  · have hc : M.verts.card = 7 := by
      have hnd := M.nodup
      have hlen : ([u0, M.p1.1, M.p1.2, M.p2.1, M.p2.2, M.p3.1, M.p3.2] : List V11).toFinset.card = 7 := by
        rw [List.toFinset_card_of_nodup hnd]; rfl
      simpa [verts, List.toFinset_cons] using hlen
    have hO : O0.card = 7 := by decide
    omega

def familyA {u0 : V11} (M : Matching6 u0) : Finset (Finset V11) :=
  (O0.powersetCard 4).filter (fun A =>
    u0 ∈ A ∧
    ¬ (M.p1.1 ∈ A ∧ M.p1.2 ∈ A) ∧
    ¬ (M.p2.1 ∈ A ∧ M.p2.2 ∈ A) ∧
    ¬ (M.p3.1 ∈ A ∧ M.p3.2 ∈ A))

lemma familyA_subset {u0 : V11} (M : Matching6 u0) : M.familyA ⊆ O0.powersetCard 4 :=
  Finset.filter_subset _ _

lemma not_mem_familyA_contains_pair {u0 : V11} (M : Matching6 u0) {A : Finset V11}
    (hA : A ∈ O0.powersetCard 4) (hnot : A ∉ M.familyA) :
    (M.p1.1 ∈ A ∧ M.p1.2 ∈ A) ∨ (M.p2.1 ∈ A ∧ M.p2.2 ∈ A) ∨ (M.p3.1 ∈ A ∧ M.p3.2 ∈ A) := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3⟩
  have hu : u0 ∈ A := by
    by_contra hu
    -- A ⊆ {p1.1, p1.2, p2.1, p2.2, p3.1, p3.2} has card 4, but at most 1 from each pair -> card ≤ 3!
    have hAO : A ⊆ O0 := (Finset.mem_powersetCard.mp hA).1
    have hcA : A.card = 4 := (Finset.mem_powersetCard.mp hA).2
    have hsub : A ⊆ ({M.p1.1, M.p1.2} : Finset V11) ∪ {M.p2.1, M.p2.2} ∪ {M.p3.1, M.p3.2} := by
      intro x hx
      have hxO : x ∈ M.verts := M.verts_eq_O0 ▸ hAO hx
      simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hxO
      rcases hxO with rfl | hxO
      · exact absurd hx hu
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
    have hle1 : (A ∩ ({M.p1.1, M.p1.2} : Finset V11)).card ≤ 1 := by
      by_contra hgt
      have hge : 2 ≤ (A ∩ ({M.p1.1, M.p1.2} : Finset V11)).card := by omega
      have hsub1 : A ∩ ({M.p1.1, M.p1.2} : Finset V11) ⊆ {M.p1.1, M.p1.2} := Finset.inter_subset_right
      have hcard2 : ({M.p1.1, M.p1.2} : Finset V11).card ≤ 2 := Finset.card_le_two
      have heq : A ∩ ({M.p1.1, M.p1.2} : Finset V11) = {M.p1.1, M.p1.2} :=
        Finset.eq_of_subset_of_card_le hsub1 (by omega)
      have hm1 : M.p1.1 ∈ A := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self _ _)).1
      have hm2 : M.p1.2 ∈ A := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
      exact h1 hm1 hm2
    have hle2 : (A ∩ ({M.p2.1, M.p2.2} : Finset V11)).card ≤ 1 := by
      by_contra hgt
      have hge : 2 ≤ (A ∩ ({M.p2.1, M.p2.2} : Finset V11)).card := by omega
      have hsub2 : A ∩ ({M.p2.1, M.p2.2} : Finset V11) ⊆ {M.p2.1, M.p2.2} := Finset.inter_subset_right
      have hcard2 : ({M.p2.1, M.p2.2} : Finset V11).card ≤ 2 := Finset.card_le_two
      have heq : A ∩ ({M.p2.1, M.p2.2} : Finset V11) = {M.p2.1, M.p2.2} :=
        Finset.eq_of_subset_of_card_le hsub2 (by omega)
      have hm1 : M.p2.1 ∈ A := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self _ _)).1
      have hm2 : M.p2.2 ∈ A := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
      exact h2 hm1 hm2
    have hle3 : (A ∩ ({M.p3.1, M.p3.2} : Finset V11)).card ≤ 1 := by
      by_contra hgt
      have hge : 2 ≤ (A ∩ ({M.p3.1, M.p3.2} : Finset V11)).card := by omega
      have hsub3 : A ∩ ({M.p3.1, M.p3.2} : Finset V11) ⊆ {M.p3.1, M.p3.2} := Finset.inter_subset_right
      have hcard2 : ({M.p3.1, M.p3.2} : Finset V11).card ≤ 2 := Finset.card_le_two
      have heq : A ∩ ({M.p3.1, M.p3.2} : Finset V11) = {M.p3.1, M.p3.2} :=
        Finset.eq_of_subset_of_card_le hsub3 (by omega)
      have hm1 : M.p3.1 ∈ A := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self _ _)).1
      have hm2 : M.p3.2 ∈ A := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
      exact h3 hm1 hm2
    have hA_eq : A = (A ∩ {M.p1.1, M.p1.2}) ∪ (A ∩ {M.p2.1, M.p2.2}) ∪ (A ∩ {M.p3.1, M.p3.2}) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx
        have := hsub hx
        simp only [Finset.mem_union] at this
        rcases this with (h' | h') | h'
        · exact Or.inl (Or.inl ⟨hx, h'⟩)
        · exact Or.inl (Or.inr ⟨hx, h'⟩)
        · exact Or.inr ⟨hx, h'⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hcard_le : A.card ≤ 3 := by
      rw [hA_eq]
      calc ((A ∩ {M.p1.1, M.p1.2}) ∪ (A ∩ {M.p2.1, M.p2.2}) ∪ (A ∩ {M.p3.1, M.p3.2})).card
          ≤ ((A ∩ {M.p1.1, M.p1.2}) ∪ (A ∩ {M.p2.1, M.p2.2})).card + (A ∩ {M.p3.1, M.p3.2}).card :=
            Finset.card_union_le _ _
        _ ≤ (A ∩ {M.p1.1, M.p1.2}).card + (A ∩ {M.p2.1, M.p2.2}).card + (A ∩ {M.p3.1, M.p3.2}).card := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ 1 + 1 + 1 := by omega
        _ = 3 := rfl
    omega
  exact hnot (Finset.mem_filter.mpr ⟨hA, hu, fun ⟨ha, hb⟩ => h1 ha hb, fun ⟨ha, hb⟩ => h2 ha hb, fun ⟨ha, hb⟩ => h3 ha hb⟩)

end Matching6

def crossReady {u0 : V11} (M : Matching6 u0) (F B : Finset E11) : Prop :=
  ∀ s ∈ S0, ∀ p ∈ M.pairs,
    s(s, p.1) ∈ B ∨ s(s, p.2) ∈ B ∨ (s(s, p.1) ∈ F ∧ s(s, p.2) ∈ F)

lemma cross_not_mem_cliqueEdges_O0 {s v : V11} (hs : s ∈ S0) :
    s(s, v) ∉ cliqueEdges O0 := by
  rw [mem_cliqueEdges_iff]
  rintro ⟨hsO, _, _⟩
  exact Finset.disjoint_left.mp disjoint_S0_O0 hs hsO

lemma crossReady_erase_O0 {u0 : V11} {M : Matching6 u0} {F B : Finset E11} {e : E11}
    (he : e ∈ cliqueEdges O0) (hcr : crossReady M F B) :
    crossReady M (F.erase e) B := by
  intro s hs p hp
  rcases hcr s hs p hp with h1 | h2 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · refine Or.inr (Or.inr ⟨Finset.mem_erase.mpr ⟨?_, h1⟩, Finset.mem_erase.mpr ⟨?_, h2⟩⟩)
    · intro h; subst h; exact cross_not_mem_cliqueEdges_O0 hs he
    · intro h; subst h; exact cross_not_mem_cliqueEdges_O0 hs he

lemma crossReady_move_O0 {u0 : V11} {M : Matching6 u0} {F B : Finset E11} {e : E11}
    (he : e ∈ cliqueEdges O0) (hcr : crossReady M F B) :
    crossReady M (F.erase e) (insert e B) := by
  intro s hs p hp
  rcases hcr s hs p hp with h1 | h2 | ⟨h1, h2⟩
  · exact Or.inl (Finset.mem_insert_of_mem h1)
  · exact Or.inr (Or.inl (Finset.mem_insert_of_mem h2))
  · refine Or.inr (Or.inr ⟨Finset.mem_erase.mpr ⟨?_, h1⟩, Finset.mem_erase.mpr ⟨?_, h2⟩⟩)
    · intro h; subst h; exact cross_not_mem_cliqueEdges_O0 hs he
    · intro h; subst h; exact cross_not_mem_cliqueEdges_O0 hs he

/-- Build `Pcross` from `crossReady`: for each `s ∈ S0` and `p ∈ M.pairs`, include `(s(s,p.1), s(s,p.2))`
    whenever neither edge is in `B`. -/
noncomputable def buildPcross {u0 : V11} (M : Matching6 u0) (B : Finset E11) :
    Finset (E11 × E11) :=
  (S0 ×ˢ M.pairs.toFinset).filter (fun sp => s(sp.1, sp.2.1) ∉ B ∧ s(sp.1, sp.2.2) ∉ B)
    |>.image (fun sp => (s(sp.1, sp.2.1), s(sp.1, sp.2.2)))

lemma cross_eq_iff {s1 s2 : V11} {v1 v2 : V11}
    (hs1 : s1 ∈ S0) (hs2 : s2 ∈ S0) (_ : v1 ∈ O0) (hv2 : v2 ∈ O0) :
    s(s1, v1) = s(s2, v2) ↔ s1 = s2 ∧ v1 = v2 := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2⟩
    · exfalso; subst h1; exact Finset.disjoint_left.mp disjoint_S0_O0 hs1 hv2
  · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩

lemma pair_mem_O0 {u0 : V11} (M : Matching6 u0) {p : V11 × V11} (hp : p ∈ M.pairs) :
    p.1 ∈ O0 ∧ p.2 ∈ O0 ∧ p.1 ≠ p.2 := by
  have hnd := M.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  simp only [Matching6.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨M.mem_O0 _ (by simp), M.mem_O0 _ (by simp), hnd.2.1.1⟩
  · exact ⟨M.mem_O0 _ (by simp), M.mem_O0 _ (by simp), hnd.2.2.2.1.1⟩
  · exact ⟨M.mem_O0 _ (by simp), M.mem_O0 _ (by simp), hnd.2.2.2.2.2.1⟩

lemma pair_disjoint {u0 : V11} (M : Matching6 u0) {p q : V11 × V11}
    (hp : p ∈ M.pairs) (hq : q ∈ M.pairs) (hne : p ≠ q) :
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  have hnd := M.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  simp only [Matching6.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨hnd.2.1.2.1, hnd.2.1.2.2.1, hnd.2.2.1.1, hnd.2.2.1.2.1⟩
  · exact ⟨hnd.2.1.2.2.2.1, hnd.2.1.2.2.2.2, hnd.2.2.1.2.2.1, hnd.2.2.1.2.2.2⟩
  · exact ⟨Ne.symm hnd.2.1.2.1, Ne.symm hnd.2.2.1.1, Ne.symm hnd.2.1.2.2.1, Ne.symm hnd.2.2.1.2.1⟩
  · exact absurd rfl hne
  · exact ⟨hnd.2.2.2.1.2.1, hnd.2.2.2.1.2.2, hnd.2.2.2.2.1.1, hnd.2.2.2.2.1.2⟩
  · exact ⟨Ne.symm hnd.2.1.2.2.2.1, Ne.symm hnd.2.2.1.2.2.1, Ne.symm hnd.2.1.2.2.2.2, Ne.symm hnd.2.2.1.2.2.2⟩
  · exact ⟨Ne.symm hnd.2.2.2.1.2.1, Ne.symm hnd.2.2.2.2.1.1, Ne.symm hnd.2.2.2.1.2.2, Ne.symm hnd.2.2.2.2.1.2⟩
  · exact absurd rfl hne

lemma validPairing_buildPcross {u0 : V11} (M : Matching6 u0) {F B : Finset E11}
    (hcr : crossReady M F B) :
    validPairing (F \ cliqueEdges O0) (buildPcross M B) := by
  constructor
  · intro e he
    simp only [buildPcross, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      List.mem_toFinset] at he
    rcases he with ⟨⟨s, p⟩, ⟨⟨hs, hp⟩, h1B, h2B⟩, rfl⟩
    have ⟨hp1, hp2, hpne⟩ := pair_mem_O0 M hp
    rcases hcr s hs p hp with h1 | h2 | ⟨h1F, h2F⟩
    · exact absurd h1 h1B
    · exact absurd h2 h2B
    · refine ⟨Finset.mem_sdiff.mpr ⟨h1F, cross_not_mem_cliqueEdges_O0 hs⟩,
              Finset.mem_sdiff.mpr ⟨h2F, cross_not_mem_cliqueEdges_O0 hs⟩, ?_⟩
      intro heq
      exact hpne ((cross_eq_iff hs hs hp1 hp2).mp heq).2
  · intro e1 he1 e2 he2 hne
    simp only [buildPcross, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      List.mem_toFinset] at he1 he2
    rcases he1 with ⟨⟨s1, p1⟩, ⟨⟨hs1, hp1⟩, _, _⟩, rfl⟩
    rcases he2 with ⟨⟨s2, p2⟩, ⟨⟨hs2, hp2⟩, _, _⟩, rfl⟩
    have ⟨hp1a, hp1b, hp1ne⟩ := pair_mem_O0 M hp1
    have ⟨hp2a, hp2b, _⟩ := pair_mem_O0 M hp2
    have hsp : s1 ≠ s2 ∨ p1 ≠ p2 := by
      by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; exact hne rfl
    rcases hsp with hsne | hpne
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> exact hsne ((cross_eq_iff hs1 hs2 (by assumption) (by assumption)).mp h).1
    · have ⟨d1, d2, d3, d4⟩ := pair_disjoint M hp1 hp2 hpne
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; exact d1 ((cross_eq_iff hs1 hs2 hp1a hp2a).mp h).2
      · intro h; exact d2 ((cross_eq_iff hs1 hs2 hp1a hp2b).mp h).2
      · intro h; exact d3 ((cross_eq_iff hs1 hs2 hp1b hp2a).mp h).2
      · intro h; exact d4 ((cross_eq_iff hs1 hs2 hp1b hp2b).mp h).2

lemma buildPcross_kills_not_familyA {u0 : V11} (M : Matching6 u0) {B : Finset E11}
    {s : V11} (hs : s ∈ S0) {A : Finset V11} (hA : A ∈ O0.powersetCard 4) (hnot : A ∉ M.familyA) :
    ¬ alive B (buildPcross M B) (insert s A) := by
  intro ⟨hnoB, hnoP⟩
  have hpair := M.not_mem_familyA_contains_pair hA hnot
  have hkill : ∀ p ∈ M.pairs, p.1 ∈ A → p.2 ∈ A → False := by
    intro p hp h1 h2
    have ⟨hp1, hp2, _⟩ := pair_mem_O0 M hp
    have hs1 : s ≠ p.1 := fun h => Finset.disjoint_left.mp disjoint_S0_O0 hs (h ▸ hp1)
    have hs2 : s ≠ p.2 := fun h => Finset.disjoint_left.mp disjoint_S0_O0 hs (h ▸ hp2)
    have he1 : s(s, p.1) ∈ cliqueEdges (insert s A) :=
      mem_cliqueEdges_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h1, hs1⟩
    have he2 : s(s, p.2) ∈ cliqueEdges (insert s A) :=
      mem_cliqueEdges_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h2, hs2⟩
    have h1B : s(s, p.1) ∉ B := hnoB _ he1
    have h2B : s(s, p.2) ∉ B := hnoB _ he2
    have hmem : (s(s, p.1), s(s, p.2)) ∈ buildPcross M B := by
      simp only [buildPcross, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        List.mem_toFinset]
      exact ⟨(s, p), ⟨⟨hs, hp⟩, h1B, h2B⟩, rfl⟩
    exact hnoP _ hmem ⟨he1, he2⟩
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hkill M.p1 (by simp [Matching6.pairs]) h1 h2
  · exact hkill M.p2 (by simp [Matching6.pairs]) h1 h2
  · exact hkill M.p3 (by simp [Matching6.pairs]) h1 h2

/-! ### Pure `O0` Game `o0Win` and `crossReady_O0_win` -/

def o0Win {u0 : V11} (M : Matching6 u0) : ℕ → Bool → Finset E11 → Finset E11 → Prop
  | 0, red, FO, BO =>
      mixedPot O0 M.familyA FO BO ∅ < 1024 ∧
      (red = true → ∀ e ∈ FO, mixedPot O0 M.familyA (FO.erase e) BO ∅ < 1024)
  | k + 1, false, FO, BO =>
      o0Win M 0 false FO BO ∨
      ∃ e ∈ FO, o0Win M k true (FO.erase e) (insert e BO)
  | k + 1, true, FO, BO =>
      o0Win M 0 true FO BO ∨
      (o0Win M k false FO BO ∧ ∀ r ∈ FO, o0Win M k false (FO.erase r) BO)

lemma boardSafe_of_o0Win_zero {u0 : V11} {M : Matching6 u0} {red : Bool} {F B : Finset E11}
    (hS : cliqueEdges S0 ⊆ B) (hcr : crossReady M F B)
    (h0 : o0Win M 0 red (F ∩ cliqueEdges O0) (B ∩ cliqueEdges O0)) :
    boardSafe S0 red F B := by
  refine ⟨hS, ?_⟩
  rw [univ_sdiff_S0]
  refine ⟨buildPcross M B, ∅, M.familyA, M.familyA_subset, validPairing_buildPcross M hcr,
    validPairing_empty _, fun s hs A hA hnot => buildPcross_kills_not_familyA M hs hA hnot, ?_, ?_⟩
  · rw [mixedPot_inter_O0 M.familyA M.familyA_subset]
    rw [o0Win] at h0; exact h0.1
  · intro hr e he
    rw [pairEdges_empty, Finset.sdiff_empty] at he
    rw [mixedPot_inter_O0 M.familyA M.familyA_subset]
    rw [o0Win] at h0; exact h0.2 hr e he

lemma o0Win_zero_false_of_any {u0 : V11} {M : Matching6 u0} :
    ∀ k FO BO, FO = ∅ → o0Win M k false FO BO → o0Win M 0 false FO BO := by
  intro k
  induction k with
  | zero => intro _ _ _ h; exact h
  | succ k _ =>
    intro FO BO hFO h
    rw [o0Win] at h
    rcases h with h0 | ⟨e, he, _⟩
    · exact h0
    · rw [hFO] at he; exact absurd he (Finset.notMem_empty _)

lemma o0Win_zero_true_of_empty {u0 : V11} {M : Matching6 u0} {BO : Finset E11}
    (h : o0Win M 0 false ∅ BO) : o0Win M 0 true ∅ BO := by
  simp only [o0Win] at h ⊢
  exact ⟨h.1, fun _ e he => absurd he (Finset.notMem_empty _)⟩

lemma guarded_of_safe {S : Finset V11} {n : ℕ} {red : Bool} {F B : Finset E11}
    (hs : safe S red F B) : guarded S n red F B := by
  cases n with
  | zero => exact Or.inl hs
  | succ n => exact Or.inl hs

/-- Main induction theorem: once `crossReady M F B` holds, any `o0Win` strategy in `O0` lifts to `guarded`! -/
theorem crossReady_O0_win {u0 : V11} (M : Matching6 u0) :
    ∀ n : ℕ, ∀ (k : ℕ) (red : Bool) (F B : Finset E11),
      F ⊆ K11 → Disjoint F B → cliqueEdges S0 ⊆ B → F.card = n →
      crossReady M F B →
      o0Win M k red (F ∩ cliqueEdges O0) (B ∩ cliqueEdges O0) →
      guarded S0 n red F B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k red F B hFK hdisj hS hcard hcr hwin
    cases k with
    | zero =>
      exact guarded_of_safe (Or.inr (boardSafe_of_o0Win_zero hS hcr hwin))
    | succ k =>
      cases red with
      | false =>
        rw [o0Win] at hwin
        rcases hwin with h0 | ⟨e, he, hnext⟩
        · exact guarded_of_safe (Or.inr (boardSafe_of_o0Win_zero hS hcr h0))
        · have heF : e ∈ F := (Finset.mem_inter.mp he).1
          have heO : e ∈ cliqueEdges O0 := (Finset.mem_inter.mp he).2
          have hpos : 0 < F.card := Finset.card_pos.mpr ⟨e, heF⟩
          obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          subst hm
          right
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨e, heF, ?_⟩
          have hcard' : (F.erase e).card = m := by
            have := Finset.card_erase_of_mem heF; omega
          have hdisj' : Disjoint (F.erase e) (insert e B) := by
            rw [Finset.disjoint_insert_right]
            exact ⟨Finset.notMem_erase e F, Disjoint.mono_left (Finset.erase_subset e F) hdisj⟩
          have hFO' : F.erase e ∩ cliqueEdges O0 = (F ∩ cliqueEdges O0).erase e := by
            ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
          have hBO' : insert e B ∩ cliqueEdges O0 = insert e (B ∩ cliqueEdges O0) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxB, hxO⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxB, hxO⟩
            · rintro (rfl | ⟨hxB, hxO⟩)
              · exact ⟨Or.inl rfl, heO⟩
              · exact ⟨Or.inr hxB, hxO⟩
          apply ih m (by omega) k true (F.erase e) (insert e B)
            ((Finset.erase_subset e F).trans hFK) hdisj'
            (hS.trans (Finset.subset_insert e B)) hcard'
            (crossReady_move_O0 heO hcr)
          rw [hFO', hBO']
          exact hnext
      | true =>
        rw [o0Win] at hwin
        rcases hwin with h0 | ⟨hpass, hstep⟩
        · exact guarded_of_safe (Or.inr (boardSafe_of_o0Win_zero hS hcr h0))
        · cases n with
          | zero =>
            have hFempty : F = ∅ := Finset.card_eq_zero.mp hcard
            have hFOempty : F ∩ cliqueEdges O0 = ∅ := by rw [hFempty]; simp
            have h0f : o0Win M 0 false (F ∩ cliqueEdges O0) (B ∩ cliqueEdges O0) :=
              o0Win_zero_false_of_any k _ _ hFOempty hpass
            rw [hFOempty] at h0f
            have h0t : o0Win M 0 true (F ∩ cliqueEdges O0) (B ∩ cliqueEdges O0) := by
              rw [hFOempty]; exact o0Win_zero_true_of_empty h0f
            exact guarded_of_safe (Or.inr (boardSafe_of_o0Win_zero hS hcr h0t))
          | succ m =>
            right
            simp only [↓reduceIte]
            intro r hrF
            have hcard_r : (F.erase r).card = m := by
              have := Finset.card_erase_of_mem hrF; omega
            by_cases hrO : r ∈ cliqueEdges O0
            · -- Case 1: Red plays an edge inside O0
              have hFO' : F.erase r ∩ cliqueEdges O0 = (F ∩ cliqueEdges O0).erase r := by
                ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
              apply ih m (by omega) k false (F.erase r) B
                ((Finset.erase_subset r F).trans hFK)
                (Disjoint.mono_left (Finset.erase_subset r F) hdisj)
                hS hcard_r (crossReady_erase_O0 hrO hcr)
              rw [hFO']
              exact hstep r (Finset.mem_inter.mpr ⟨hrF, hrO⟩)
            · -- Case 2: Red plays a cross edge (cannot be in cliqueEdges S0 since Disjoint F B and cliqueEdges S0 ⊆ B)
              have hFO_eq : F.erase r ∩ cliqueEdges O0 = F ∩ cliqueEdges O0 := by
                ext x
                simp only [Finset.mem_inter, Finset.mem_erase]
                constructor
                · rintro ⟨⟨_, hxF⟩, hxO⟩; exact ⟨hxF, hxO⟩
                · rintro ⟨hxF, hxO⟩; exact ⟨⟨fun h => hrO (h ▸ hxO), hxF⟩, hxO⟩
              -- Does erasing r break crossReady?
              by_cases hcr_ok : crossReady M (F.erase r) B
              · -- Subcase 2a: crossReady still holds! Pass to Blue at red = false!
                apply ih m (by omega) k false (F.erase r) B
                  ((Finset.erase_subset r F).trans hFK)
                  (Disjoint.mono_left (Finset.erase_subset r F) hdisj)
                  hS hcard_r hcr_ok
                rw [hFO_eq]
                exact hpass
              · -- Subcase 2b: r broke a free pair (s, p.1), (s, p.2) -> Blue immediately takes the partner!
                unfold crossReady at hcr_ok
                push Not at hcr_ok
                rcases hcr_ok with ⟨s, hs, p, hp, h1B, h2B, hnotboth⟩
                have hcr_sp := hcr s hs p hp
                rcases hcr_sp with h1 | h2 | ⟨h1F, h2F⟩
                · exact absurd h1 h1B
                · exact absurd h2 h2B
                · have ⟨hp1, hp2, hpne⟩ := pair_mem_O0 M hp
                  have hne_edges : s(s, p.1) ≠ s(s, p.2) := fun heq =>
                    hpne ((cross_eq_iff hs hs hp1 hp2).mp heq).2
                  -- Either r = s(s, p.1) (so partner is s(s, p.2)) or r = s(s, p.2) (partner is s(s, p.1))
                  have hr_or : (r = s(s, p.1) ∧ s(s, p.2) ∈ F.erase r) ∨
                               (r = s(s, p.2) ∧ s(s, p.1) ∈ F.erase r) := by
                    by_cases h1 : r = s(s, p.1)
                    · exact Or.inl ⟨h1, Finset.mem_erase.mpr ⟨h1 ▸ hne_edges.symm, h2F⟩⟩
                    · by_cases h2 : r = s(s, p.2)
                      · exact Or.inr ⟨h2, Finset.mem_erase.mpr ⟨h2 ▸ hne_edges, h1F⟩⟩
                      · exfalso
                        exact hnotboth (Finset.mem_erase.mpr ⟨Ne.symm h1, h1F⟩)
                          (Finset.mem_erase.mpr ⟨Ne.symm h2, h2F⟩)
                  -- Helper: given partner e' ∈ F.erase r with e' ∉ cliqueEdges O0 and crossReady restored
                  have hreply : ∀ e' ∈ F.erase r, e' ∉ cliqueEdges O0 →
                      crossReady M ((F.erase r).erase e') (insert e' B) →
                      guarded S0 m false (F.erase r) B := by
                    intro e' he' he'O hcr'
                    have hpos_m : 0 < (F.erase r).card := Finset.card_pos.mpr ⟨e', he'⟩
                    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
                    subst hm'
                    right
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    refine ⟨e', he', ?_⟩
                    have hcard'' : ((F.erase r).erase e').card = m' := by
                      have := Finset.card_erase_of_mem he'; omega
                    have hdisj'' : Disjoint ((F.erase r).erase e') (insert e' B) := by
                      rw [Finset.disjoint_insert_right]
                      exact ⟨Finset.notMem_erase _ _,
                        Disjoint.mono_left ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hdisj⟩
                    have hFO'' : (F.erase r).erase e' ∩ cliqueEdges O0 = F ∩ cliqueEdges O0 := by
                      rw [← hFO_eq]
                      ext x
                      simp only [Finset.mem_inter, Finset.mem_erase]
                      constructor
                      · rintro ⟨⟨_, hx⟩, hxO⟩; exact ⟨hx, hxO⟩
                      · rintro ⟨hx, hxO⟩; exact ⟨⟨fun h => he'O (h ▸ hxO), hx⟩, hxO⟩
                    have hBO'' : insert e' B ∩ cliqueEdges O0 = B ∩ cliqueEdges O0 := by
                      ext x
                      simp only [Finset.mem_inter, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hxB, hxO⟩
                        · exact absurd hxO he'O
                        · exact ⟨hxB, hxO⟩
                      · rintro ⟨hxB, hxO⟩; exact ⟨Or.inr hxB, hxO⟩
                    apply ih m' (by omega) (k + 1) true ((F.erase r).erase e') (insert e' B)
                      (((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hFK)
                      hdisj'' (hS.trans (Finset.subset_insert _ _)) hcard'' hcr'
                    rw [hFO'', hBO'']
                    rw [o0Win]; exact Or.inr ⟨hpass, hstep⟩
                  -- Prove crossReady is restored when Blue takes the partner of r
                  have hrestore : ∀ (v_r v_b : V11),
                      (v_r = p.1 ∧ v_b = p.2 ∨ v_r = p.2 ∧ v_b = p.1) →
                      r = s(s, v_r) → s(s, v_b) ∈ F.erase r →
                      crossReady M ((F.erase r).erase (s(s, v_b))) (insert (s(s, v_b)) B) := by
                    intro v_r v_b hvb hr_eq _ s' hs' q hq
                    rcases hcr s' hs' q hq with h1 | h2 | ⟨h1, h2⟩
                    · exact Or.inl (Finset.mem_insert_of_mem h1)
                    · exact Or.inr (Or.inl (Finset.mem_insert_of_mem h2))
                    · by_cases hsame : s' = s ∧ q = p
                      · rcases hsame with ⟨rfl, rfl⟩
                        rcases hvb with ⟨_, rfl⟩ | ⟨_, rfl⟩
                        · exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
                        · exact Or.inl (Finset.mem_insert_self _ _)
                      · have ⟨hq1, hq2, _⟩ := pair_mem_O0 M hq
                        have hv_rO : v_r ∈ O0 := by rcases hvb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
                        have hv_bO : v_b ∈ O0 := by rcases hvb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
                        have hneq : ∀ w ∈ ({v_r, v_b} : Finset V11),
                            s(s', q.1) ≠ s(s, w) ∧ s(s', q.2) ≠ s(s, w) := by
                          intro w hw
                          have hwO : w ∈ O0 := by
                            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                            rcases hw with rfl | rfl <;> assumption
                          by_cases hs_eq : s' = s
                          · subst hs_eq
                            have hqp : q ≠ p := fun h => hsame ⟨rfl, h⟩
                            have ⟨d1, d2, d3, d4⟩ := pair_disjoint M hq hp hqp
                            have hw_p : w = p.1 ∨ w = p.2 := by
                              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                              rcases hw with rfl | rfl <;> rcases hvb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                            constructor
                            · intro heq
                              have h := ((cross_eq_iff hs' hs' hq1 hwO).mp heq).2
                              rcases hw_p with rfl | rfl
                              · exact d1 h
                              · exact d2 h
                            · intro heq
                              have h := ((cross_eq_iff hs' hs' hq2 hwO).mp heq).2
                              rcases hw_p with rfl | rfl
                              · exact d3 h
                              · exact d4 h
                          · constructor
                            · intro heq; exact hs_eq ((cross_eq_iff hs' hs hq1 hwO).mp heq).1
                            · intro heq; exact hs_eq ((cross_eq_iff hs' hs hq2 hwO).mp heq).1
                        have hne_r := hneq v_r (Finset.mem_insert_self _ _)
                        have hne_b := hneq v_b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                        refine Or.inr (Or.inr ⟨?_, ?_⟩)
                        · exact Finset.mem_erase.mpr ⟨hne_b.1, Finset.mem_erase.mpr ⟨hr_eq ▸ hne_r.1, h1⟩⟩
                        · exact Finset.mem_erase.mpr ⟨hne_b.2, Finset.mem_erase.mpr ⟨hr_eq ▸ hne_r.2, h2⟩⟩
                  rcases hr_or with ⟨hr1, he2⟩ | ⟨hr2, he1⟩
                  · exact hreply (s(s, p.2)) he2 (cross_not_mem_cliqueEdges_O0 hs)
                      (hrestore p.1 p.2 (Or.inl ⟨rfl, rfl⟩) hr1 he2)
                  · exact hreply (s(s, p.1)) he1 (cross_not_mem_cliqueEdges_O0 hs)
                      (hrestore p.2 p.1 (Or.inr ⟨rfl, rfl⟩) hr2 he1)


/-! ### Stage 2: Fin 7 Bitmask Evaluator, `Strat` Soundness, and Orbit-Stabilizer Completeness -/

def e7Pair (k : Fin 21) : Fin 7 × Fin 7 :=
  match k.val with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (1, 4) | 8 => (1, 5)
  | 9 => (2, 3) | 10 => (2, 4) | 11 => (2, 5)
  | 12 => (3, 4) | 13 => (3, 5) | 14 => (4, 5)
  | 15 => (0, 6) | 16 => (1, 6) | 17 => (2, 6)
  | 18 => (3, 6) | 19 => (4, 6) | _ => (5, 6)

def m6Data : Fin 15 → (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6)
  | ⟨0, _⟩ => ((0, 1), (2, 3), (4, 5))
  | ⟨1, _⟩ => ((0, 1), (2, 4), (3, 5))
  | ⟨2, _⟩ => ((0, 1), (2, 5), (3, 4))
  | ⟨3, _⟩ => ((0, 2), (1, 3), (4, 5))
  | ⟨4, _⟩ => ((0, 2), (1, 4), (3, 5))
  | ⟨5, _⟩ => ((0, 2), (1, 5), (3, 4))
  | ⟨6, _⟩ => ((0, 3), (1, 2), (4, 5))
  | ⟨7, _⟩ => ((0, 3), (1, 4), (2, 5))
  | ⟨8, _⟩ => ((0, 3), (1, 5), (2, 4))
  | ⟨9, _⟩ => ((0, 4), (1, 2), (3, 5))
  | ⟨10, _⟩ => ((0, 4), (1, 3), (2, 5))
  | ⟨11, _⟩ => ((0, 4), (1, 5), (2, 3))
  | ⟨12, _⟩ => ((0, 5), (1, 2), (3, 4))
  | ⟨13, _⟩ => ((0, 5), (1, 3), (2, 4))
  | ⟨_, _⟩ => ((0, 5), (1, 4), (2, 3))

def qEdgePows : Fin 15 → List (List Nat)
  | ⟨0, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 4, 32768, 32, 64, 65536, 512, 131072, 262144], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [1, 8, 16, 32768, 128, 256, 65536, 16384, 524288, 1048576], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [512, 1024, 2048, 131072, 4096, 8192, 262144, 16384, 524288, 1048576]]
  | ⟨1, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 2, 8, 32768, 32, 128, 65536, 1024, 131072, 524288], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [1, 4, 16, 32768, 64, 256, 65536, 8192, 262144, 1048576], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [512, 1024, 2048, 131072, 4096, 8192, 262144, 16384, 524288, 1048576]]
  | ⟨2, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 2, 16, 32768, 32, 256, 65536, 2048, 131072, 1048576], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [1, 4, 8, 32768, 64, 128, 65536, 4096, 262144, 524288], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [512, 1024, 2048, 131072, 4096, 8192, 262144, 16384, 524288, 1048576]]
  | ⟨3, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 4, 32768, 32, 64, 65536, 512, 131072, 262144], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [2, 8, 16, 32768, 1024, 2048, 131072, 16384, 524288, 1048576], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [64, 128, 256, 65536, 4096, 8192, 262144, 16384, 524288, 1048576]]
  | ⟨4, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 2, 8, 32768, 32, 128, 65536, 1024, 131072, 524288], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [2, 4, 16, 32768, 512, 2048, 131072, 8192, 262144, 1048576], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [64, 128, 256, 65536, 4096, 8192, 262144, 16384, 524288, 1048576]]
  | ⟨5, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 2, 16, 32768, 32, 256, 65536, 2048, 131072, 1048576], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [2, 4, 8, 32768, 512, 1024, 131072, 4096, 262144, 524288], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [64, 128, 256, 65536, 4096, 8192, 262144, 16384, 524288, 1048576]]
  | ⟨6, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 4, 32768, 32, 64, 65536, 512, 131072, 262144], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [4, 8, 16, 32768, 4096, 8192, 262144, 16384, 524288, 1048576], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [32, 128, 256, 65536, 1024, 2048, 131072, 16384, 524288, 1048576]]
  | ⟨7, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [1, 4, 8, 32768, 64, 128, 65536, 4096, 262144, 524288], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [2, 4, 16, 32768, 512, 2048, 131072, 8192, 262144, 1048576], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [32, 128, 256, 65536, 1024, 2048, 131072, 16384, 524288, 1048576]]
  | ⟨8, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [1, 4, 16, 32768, 64, 256, 65536, 8192, 262144, 1048576], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [2, 4, 8, 32768, 512, 1024, 131072, 4096, 262144, 524288], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [32, 128, 256, 65536, 1024, 2048, 131072, 16384, 524288, 1048576]]
  | ⟨9, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 2, 8, 32768, 32, 128, 65536, 1024, 131072, 524288], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [4, 8, 16, 32768, 4096, 8192, 262144, 16384, 524288, 1048576], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [32, 64, 256, 65536, 512, 2048, 131072, 8192, 262144, 1048576]]
  | ⟨10, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [1, 4, 8, 32768, 64, 128, 65536, 4096, 262144, 524288], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [2, 8, 16, 32768, 1024, 2048, 131072, 16384, 524288, 1048576], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [32, 64, 256, 65536, 512, 2048, 131072, 8192, 262144, 1048576]]
  | ⟨11, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [1, 8, 16, 32768, 128, 256, 65536, 16384, 524288, 1048576], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [2, 4, 8, 32768, 512, 1024, 131072, 4096, 262144, 524288], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [32, 64, 256, 65536, 512, 2048, 131072, 8192, 262144, 1048576]]
  | ⟨12, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 2, 16, 32768, 32, 256, 65536, 2048, 131072, 1048576], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [4, 8, 16, 32768, 4096, 8192, 262144, 16384, 524288, 1048576], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [32, 64, 128, 65536, 512, 1024, 131072, 4096, 262144, 524288]]
  | ⟨13, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [1, 4, 16, 32768, 64, 256, 65536, 8192, 262144, 1048576], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [2, 8, 16, 32768, 1024, 2048, 131072, 16384, 524288, 1048576], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [32, 64, 128, 65536, 512, 1024, 131072, 4096, 262144, 524288]]
  | ⟨_, _⟩ => [[1, 2, 4, 8, 32, 64, 128, 512, 1024, 4096], [1, 2, 4, 16, 32, 64, 256, 512, 2048, 8192], [1, 2, 8, 16, 32, 128, 256, 1024, 2048, 16384], [1, 4, 8, 16, 64, 128, 256, 4096, 8192, 16384], [1, 8, 16, 32768, 128, 256, 65536, 16384, 524288, 1048576], [2, 4, 8, 16, 512, 1024, 2048, 4096, 8192, 16384], [2, 4, 16, 32768, 512, 2048, 131072, 8192, 262144, 1048576], [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], [32, 64, 128, 65536, 512, 1024, 131072, 4096, 262144, 524288]]

def aEdgePows : Fin 15 → List (List Nat)
  | ⟨0, _⟩ => [[2, 8, 32768, 1024, 131072, 524288], [2, 16, 32768, 2048, 131072, 1048576], [4, 8, 32768, 4096, 262144, 524288], [4, 16, 32768, 8192, 262144, 1048576], [32, 128, 65536, 1024, 131072, 524288], [32, 256, 65536, 2048, 131072, 1048576], [64, 128, 65536, 4096, 262144, 524288], [64, 256, 65536, 8192, 262144, 1048576]]
  | ⟨1, _⟩ => [[2, 4, 32768, 512, 131072, 262144], [2, 16, 32768, 2048, 131072, 1048576], [4, 8, 32768, 4096, 262144, 524288], [8, 16, 32768, 16384, 524288, 1048576], [32, 64, 65536, 512, 131072, 262144], [32, 256, 65536, 2048, 131072, 1048576], [64, 128, 65536, 4096, 262144, 524288], [128, 256, 65536, 16384, 524288, 1048576]]
  | ⟨2, _⟩ => [[2, 4, 32768, 512, 131072, 262144], [2, 8, 32768, 1024, 131072, 524288], [4, 16, 32768, 8192, 262144, 1048576], [8, 16, 32768, 16384, 524288, 1048576], [32, 64, 65536, 512, 131072, 262144], [32, 128, 65536, 1024, 131072, 524288], [64, 256, 65536, 8192, 262144, 1048576], [128, 256, 65536, 16384, 524288, 1048576]]
  | ⟨3, _⟩ => [[1, 8, 32768, 128, 65536, 524288], [1, 16, 32768, 256, 65536, 1048576], [4, 8, 32768, 4096, 262144, 524288], [4, 16, 32768, 8192, 262144, 1048576], [32, 128, 65536, 1024, 131072, 524288], [32, 256, 65536, 2048, 131072, 1048576], [512, 1024, 131072, 4096, 262144, 524288], [512, 2048, 131072, 8192, 262144, 1048576]]
  | ⟨4, _⟩ => [[1, 4, 32768, 64, 65536, 262144], [1, 16, 32768, 256, 65536, 1048576], [4, 8, 32768, 4096, 262144, 524288], [8, 16, 32768, 16384, 524288, 1048576], [32, 64, 65536, 512, 131072, 262144], [32, 256, 65536, 2048, 131072, 1048576], [512, 1024, 131072, 4096, 262144, 524288], [1024, 2048, 131072, 16384, 524288, 1048576]]
  | ⟨5, _⟩ => [[1, 4, 32768, 64, 65536, 262144], [1, 8, 32768, 128, 65536, 524288], [4, 16, 32768, 8192, 262144, 1048576], [8, 16, 32768, 16384, 524288, 1048576], [32, 64, 65536, 512, 131072, 262144], [32, 128, 65536, 1024, 131072, 524288], [512, 2048, 131072, 8192, 262144, 1048576], [1024, 2048, 131072, 16384, 524288, 1048576]]
  | ⟨6, _⟩ => [[1, 8, 32768, 128, 65536, 524288], [1, 16, 32768, 256, 65536, 1048576], [2, 8, 32768, 1024, 131072, 524288], [2, 16, 32768, 2048, 131072, 1048576], [64, 128, 65536, 4096, 262144, 524288], [64, 256, 65536, 8192, 262144, 1048576], [512, 1024, 131072, 4096, 262144, 524288], [512, 2048, 131072, 8192, 262144, 1048576]]
  | ⟨7, _⟩ => [[1, 2, 32768, 32, 65536, 131072], [1, 16, 32768, 256, 65536, 1048576], [2, 8, 32768, 1024, 131072, 524288], [8, 16, 32768, 16384, 524288, 1048576], [32, 64, 65536, 512, 131072, 262144], [64, 256, 65536, 8192, 262144, 1048576], [512, 1024, 131072, 4096, 262144, 524288], [4096, 8192, 262144, 16384, 524288, 1048576]]
  | ⟨8, _⟩ => [[1, 2, 32768, 32, 65536, 131072], [1, 8, 32768, 128, 65536, 524288], [2, 16, 32768, 2048, 131072, 1048576], [8, 16, 32768, 16384, 524288, 1048576], [32, 64, 65536, 512, 131072, 262144], [64, 128, 65536, 4096, 262144, 524288], [512, 2048, 131072, 8192, 262144, 1048576], [4096, 8192, 262144, 16384, 524288, 1048576]]
  | ⟨9, _⟩ => [[1, 4, 32768, 64, 65536, 262144], [1, 16, 32768, 256, 65536, 1048576], [2, 4, 32768, 512, 131072, 262144], [2, 16, 32768, 2048, 131072, 1048576], [64, 128, 65536, 4096, 262144, 524288], [128, 256, 65536, 16384, 524288, 1048576], [512, 1024, 131072, 4096, 262144, 524288], [1024, 2048, 131072, 16384, 524288, 1048576]]
  | ⟨10, _⟩ => [[1, 2, 32768, 32, 65536, 131072], [1, 16, 32768, 256, 65536, 1048576], [2, 4, 32768, 512, 131072, 262144], [4, 16, 32768, 8192, 262144, 1048576], [32, 128, 65536, 1024, 131072, 524288], [128, 256, 65536, 16384, 524288, 1048576], [512, 1024, 131072, 4096, 262144, 524288], [4096, 8192, 262144, 16384, 524288, 1048576]]
  | ⟨11, _⟩ => [[1, 2, 32768, 32, 65536, 131072], [1, 4, 32768, 64, 65536, 262144], [2, 16, 32768, 2048, 131072, 1048576], [4, 16, 32768, 8192, 262144, 1048576], [32, 128, 65536, 1024, 131072, 524288], [64, 128, 65536, 4096, 262144, 524288], [1024, 2048, 131072, 16384, 524288, 1048576], [4096, 8192, 262144, 16384, 524288, 1048576]]
  | ⟨12, _⟩ => [[1, 4, 32768, 64, 65536, 262144], [1, 8, 32768, 128, 65536, 524288], [2, 4, 32768, 512, 131072, 262144], [2, 8, 32768, 1024, 131072, 524288], [64, 256, 65536, 8192, 262144, 1048576], [128, 256, 65536, 16384, 524288, 1048576], [512, 2048, 131072, 8192, 262144, 1048576], [1024, 2048, 131072, 16384, 524288, 1048576]]
  | ⟨13, _⟩ => [[1, 2, 32768, 32, 65536, 131072], [1, 8, 32768, 128, 65536, 524288], [2, 4, 32768, 512, 131072, 262144], [4, 8, 32768, 4096, 262144, 524288], [32, 256, 65536, 2048, 131072, 1048576], [128, 256, 65536, 16384, 524288, 1048576], [512, 2048, 131072, 8192, 262144, 1048576], [4096, 8192, 262144, 16384, 524288, 1048576]]
  | ⟨_, _⟩ => [[1, 2, 32768, 32, 65536, 131072], [1, 4, 32768, 64, 65536, 262144], [2, 8, 32768, 1024, 131072, 524288], [4, 8, 32768, 4096, 262144, 524288], [32, 256, 65536, 2048, 131072, 1048576], [64, 256, 65536, 8192, 262144, 1048576], [1024, 2048, 131072, 16384, 524288, 1048576], [4096, 8192, 262144, 16384, 524288, 1048576]]

def bitAt (m k : Nat) : Bool := (m / 2 ^ k) % 2 == 1

def countIn (ro : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => ((ro / p) % 2) + countIn ro ps

def hitAny (bo : Nat) : List Nat → Bool
  | [] => false
  | p :: ps => ((bo / p) % 2 == 1) || hitAny bo ps

def pow2Nat : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32
  | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512 | _ => 1024

def mpMask (ro bo : Nat) (mIdx : Fin 15) : Nat :=
  ((qEdgePows mIdx).foldl (fun acc ps => if hitAny bo ps then acc else acc + pow2Nat (countIn ro ps)) 0) +
  16 * ((aEdgePows mIdx).foldl (fun acc ps => if hitAny bo ps then acc else acc + pow2Nat (countIn ro ps)) 0)

def collectWts (ro bo mult : Nat) : List (List Nat) → List (List Nat × Nat)
  | [] => []
  | ps :: rest =>
    if hitAny bo ps then collectWts ro bo mult rest
    else (ps, mult * pow2Nat (countIn ro ps)) :: collectWts ro bo mult rest

def sumWts : List (List Nat × Nat) → Nat
  | [] => 0
  | (_, w) :: rest => w + sumWts rest

def deltaWts (p : Nat) : List (List Nat × Nat) → Nat
  | [] => 0
  | (ps, w) :: rest => (if ps.contains p then w else 0) + deltaWts p rest

def allFreeIdxLoop (ro bo : Nat) (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (if bitAt ro k || bitAt bo k then true else f k) && allFreeIdxLoop ro bo f k

def mpRtOk (ro bo : Nat) (mIdx : Fin 15) : Bool :=
  let qw := collectWts ro bo 1 (qEdgePows mIdx)
  let aw := collectWts ro bo 16 (aEdgePows mIdx)
  let base := sumWts qw + sumWts aw
  base < 1024 && allFreeIdxLoop ro bo (fun k =>
    let p := 2 ^ k
    base + deltaWts p qw + deltaWts p aw < 1024) 21

inductive Strat where
  | leaf : Strat
  | blue (e : Nat) (next : Strat) : Strat
  | red (pass : Strat) (defE : Nat) (overrides : List (Nat × Strat)) : Strat

def lookupStrat (r : Nat) : List (Nat × Strat) → Option Strat
  | [] => none
  | (k, s) :: rest => if k == r then some s else lookupStrat r rest

def checkStrat : Nat → Nat → Nat → Fin 15 → Bool → Strat → Bool
  | 0, _, _, _, _, _ => false
  | _ + 1, ro, bo, mIdx, red, .leaf =>
    if red then mpRtOk ro bo mIdx else mpMask ro bo mIdx < 1024
  | fuel + 1, ro, bo, mIdx, red, .blue e next =>
    !red && e < 21 && !bitAt ro e && !bitAt bo e &&
    checkStrat fuel ro (bo + 2 ^ e) mIdx true next
  | fuel + 1, ro, bo, mIdx, red, .red pass defE ovs =>
    red && checkStrat fuel ro bo mIdx false pass &&
    allFreeIdxLoop ro bo (fun r =>
      match lookupStrat r ovs with
      | some s => checkStrat fuel (ro + 2 ^ r) bo mIdx false s
      | none => defE < 21 && defE != r && !bitAt ro defE && !bitAt bo defE &&
                mpRtOk (ro + 2 ^ r) (bo + 2 ^ defE) mIdx) 21

/-! ### Bitmask Arithmetic Lemmas -/

lemma bitAt_sum_fin {n : Nat} (P : Fin n → Prop) [DecidablePred P] (k : Fin n) :
    bitAt (∑ i : Fin n, if P i then 2 ^ i.val else 0) k.val = decide (P k) := by
  have hbit : ∀ (S : Finset (Fin n)) (j : Fin n),
      ((∑ i ∈ S, if P i then 2 ^ i.val else 0) / 2 ^ j.val) % 2 =
        if j ∈ S ∧ P j then 1 else 0 := by
    intro S j
    have hsplit : ∑ i ∈ S, (if P i then 2 ^ i.val else 0) =
        (∑ i ∈ S.filter (fun i => i.val < j.val), if P i then 2 ^ i.val else 0) +
        (if j ∈ S ∧ P j then 2 ^ j.val else 0) +
        (∑ i ∈ S.filter (fun i => j.val < i.val), if P i then 2 ^ i.val else 0) := by
      have h1 : S = S.filter (fun i => i.val < j.val) ∪
          (S.filter (fun i => i.val = j.val) ∪ S.filter (fun i => j.val < i.val)) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · intro hi; rcases lt_trichotomy i.val j.val with h | h | h
          · exact Or.inl ⟨hi, h⟩
          · exact Or.inr (Or.inl ⟨hi, h⟩)
          · exact Or.inr (Or.inr ⟨hi, h⟩)
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      have hd1 : Disjoint (S.filter (fun i => i.val < j.val))
          (S.filter (fun i => i.val = j.val) ∪ S.filter (fun i => j.val < i.val)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_union] at hi1 hi2; omega
      have hd2 : Disjoint (S.filter (fun i => i.val = j.val)) (S.filter (fun i => j.val < i.val)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_filter] at hi1 hi2; omega
      conv_lhs => rw [h1, Finset.sum_union hd1, Finset.sum_union hd2]
      have hmid : (∑ i ∈ S.filter (fun i => i.val = j.val), if P i then 2 ^ i.val else 0) =
          if j ∈ S ∧ P j then 2 ^ j.val else 0 := by
        by_cases hj : j ∈ S
        · have heq : S.filter (fun i => i.val = j.val) = {j} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.ext h ▸ hj, h⟩⟩
          rw [heq, Finset.sum_singleton]; simp [hj]
        · have heq : S.filter (fun i => i.val = j.val) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hi h; exact hj (Fin.ext h ▸ hi)
          rw [heq, Finset.sum_empty]; simp [hj]
      rw [hmid, add_assoc]
    have hlt : (∑ i ∈ S.filter (fun i => i.val < j.val), if P i then 2 ^ i.val else 0) < 2 ^ j.val := by
      calc (∑ i ∈ S.filter (fun i => i.val < j.val), if P i then 2 ^ i.val else 0)
          ≤ ∑ i ∈ S.filter (fun i => i.val < j.val), 2 ^ i.val := by
            apply Finset.sum_le_sum; intro i _; split_ifs <;> simp
        _ ≤ ∑ i ∈ (Finset.range j.val), 2 ^ i := by
            have hinj : ∀ a ∈ S.filter (fun i => i.val < j.val), ∀ b ∈ S.filter (fun i => i.val < j.val),
                a.val = b.val → a = b := fun a _ b _ h => Fin.ext h
            rw [← Finset.sum_image (f := fun i => 2 ^ i) hinj]
            apply Finset.sum_le_sum_of_subset
            intro x hx; simp only [Finset.mem_image, Finset.mem_filter] at hx
            rcases hx with ⟨i, ⟨_, hi⟩, rfl⟩; exact Finset.mem_range.mpr hi
        _ = 2 ^ j.val - 1 := by
            have := Nat.geomSum_eq (by omega : 2 ≤ 2) j.val
            simp only [Nat.reduceSub, Nat.div_one] at this
            exact this
        _ < 2 ^ j.val := Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) (by omega)
    have hdvd : 2 ^ (j.val + 1) ∣ ∑ i ∈ S.filter (fun i => j.val < i.val), if P i then 2 ^ i.val else 0 := by
      apply Finset.dvd_sum; intro i hi
      have hgt : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
      split_ifs
      · exact Nat.pow_dvd_pow 2 hgt
      · exact dvd_zero _
    rcases hdvd with ⟨q, hq⟩
    rw [hsplit, hq, pow_succ]
    have hpos : 0 < 2 ^ j.val := by positivity
    by_cases hjp : j ∈ S ∧ P j
    · simp only [hjp, and_self, ↓reduceIte]
      have hre : (∑ i ∈ S.filter (fun i => i.val < j.val), if P i then 2 ^ i.val else 0) + 2 ^ j.val + 2 ^ j.val * 2 * q =
          (∑ i ∈ S.filter (fun i => i.val < j.val), if P i then 2 ^ i.val else 0) + 2 ^ j.val * (1 + 2 * q) := by ring
      rw [hre, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
      omega
    · simp only [hjp, ↓reduceIte, add_zero]
      have hre : (∑ i ∈ S.filter (fun i => i.val < j.val), if P i then 2 ^ i.val else 0) + 2 ^ j.val * 2 * q =
          (∑ i ∈ S.filter (fun i => i.val < j.val), if P i then 2 ^ i.val else 0) + 2 ^ j.val * (2 * q) := by ring
      rw [hre, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
      omega
  unfold bitAt
  rw [hbit Finset.univ k]
  by_cases hk : P k <;> simp [hk]

lemma bitAt_add_pow2 {ro k j : Nat} (h0 : bitAt ro k = false) :
    bitAt (ro + 2 ^ k) j = (decide (j = k) || bitAt ro j) := by
  unfold bitAt at h0 ⊢
  have hmod0 : (ro / 2 ^ k) % 2 = 0 := by
    have : (ro / 2 ^ k) % 2 ≠ 1 := by simpa using h0
    omega
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hdvd : 2 ^ (j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hlt
    rcases hdvd with ⟨q, hq⟩
    have hpos : 0 < 2 ^ j := by positivity
    rw [hq, pow_succ, mul_assoc, Nat.add_mul_div_left _ _ hpos]
    have hne : j ≠ k := Nat.ne_of_lt hlt
    simp [hne]
  · have hpos : 0 < 2 ^ j := by positivity
    have h1 : (ro + 2 ^ j) / 2 ^ j = ro / 2 ^ j + 1 := by
      simpa only [mul_one] using Nat.add_mul_div_left ro 1 hpos
    rw [h1]; simp; omega
  · -- j > k: adding 2^k to ro when bit k is 0 does not carry past bit k!
    have hle : k + 1 ≤ j := hgt
    have hdiv : (ro + 2 ^ k) / 2 ^ (k + 1) = ro / 2 ^ (k + 1) := by
      have hro_eq : ro = 2 ^ (k + 1) * (ro / 2 ^ (k + 1)) + ro % 2 ^ (k + 1) :=
        (Nat.div_add_mod ro (2 ^ (k + 1))).symm
      have hrem_lt : ro % 2 ^ (k + 1) < 2 ^ k := by
        have h1 : (ro % 2 ^ (k + 1)) / 2 ^ k = (ro / 2 ^ k) % 2 := by
          rw [pow_succ, Nat.mod_mul_right_div_self]
        rw [hmod0] at h1
        exact (Nat.div_eq_zero_iff_lt (by positivity)).mp h1
      have hsum_lt : ro % 2 ^ (k + 1) + 2 ^ k < 2 ^ (k + 1) := by have hp2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k; omega
      conv_lhs => rw [hro_eq, add_assoc]
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hsum_lt, add_zero]
    have hpow : 2 ^ j = 2 ^ (k + 1) * 2 ^ (j - (k + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
    have hne : j ≠ k := Nat.ne_of_gt hgt
    simp [hne]

lemma countIn_add_pow2 {ro k : Nat} (h0 : bitAt ro k = false) :
    ∀ (ps : List Nat), (∀ p ∈ ps, ∃ j, p = 2 ^ j) → ps.Nodup →
      countIn (ro + 2 ^ k) ps = countIn ro ps + if ps.contains (2 ^ k) then 1 else 0 := by
  intro ps hpow hnd
  induction ps with
  | nil => simp [countIn]
  | cons p rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_rest⟩
    rcases hpow p (List.mem_cons_self ..) with ⟨j, rfl⟩
    have hih := ih (fun q hq => hpow q (List.mem_cons_of_mem _ hq)) hnd_rest
    simp only [countIn, List.contains_cons]
    have hbit := bitAt_add_pow2 (ro := ro) (k := k) (j := j) h0
    have hmod : ((ro + 2 ^ k) / 2 ^ j) % 2 = (ro / 2 ^ j) % 2 + if 2 ^ j = 2 ^ k then 1 else 0 := by
      by_cases hjk : j = k
      · subst hjk
        have h0' : (ro / 2 ^ j) % 2 = 0 := by
          unfold bitAt at h0
          have hlt : (ro / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
          have hne1 : (ro / 2 ^ j) % 2 ≠ 1 := by simpa using h0
          omega
        have h1' : ((ro + 2 ^ j) / 2 ^ j) % 2 = 1 := by
          unfold bitAt at hbit; simpa using hbit
        rw [h0', h1']; simp
      · have hne : (2 ^ j : Nat) ≠ 2 ^ k := fun h => hjk (Nat.pow_right_injective (by omega) h)
        have hsame : ((ro + 2 ^ k) / 2 ^ j) % 2 = (ro / 2 ^ j) % 2 := by
          unfold bitAt at hbit; simp [hjk] at hbit
          have hlt1 : ((ro + 2 ^ k) / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
          have hlt2 : (ro / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
          by_cases h1 : (ro / 2 ^ j) % 2 = 1
          · simp [h1] at hbit; omega
          · simp [h1] at hbit; omega
        simp [hne, hsame]
    rw [hmod, hih]
    by_cases hjk : (2 ^ j : Nat) = 2 ^ k
    · have hnotm : 2 ^ k ∉ rest := hjk ▸ hnotmem
      simp [hjk, hnotm]; omega
    · have hne' : (2 ^ k == 2 ^ j) = false := beq_false_of_ne (Ne.symm hjk)
      simp [hjk, hne']; omega

lemma pow2Nat_succ_eq_double {c : Nat} (hc : c ≤ 9) :
    pow2Nat (c + 1) = pow2Nat c + pow2Nat c := by
  interval_cases c <;> rfl

lemma countIn_le_length (ro : Nat) : ∀ ps : List Nat, countIn ro ps ≤ ps.length
  | [] => by simp [countIn]
  | p :: rest => by
    simp only [countIn, List.length_cons]
    have h1 : (ro / p) % 2 ≤ 1 := by omega
    have h2 := countIn_le_length ro rest
    omega

lemma foldl_add_shift {α : Type*} (f : α → Nat) :
    ∀ (l : List α) (a : Nat), l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons x xs ih =>
    intro a
    simp only [List.foldl_cons, zero_add]
    rw [ih (a + f x), ih (f x), add_assoc]

lemma foldl_eq_sumWts (ro bo mult : Nat) :
    ∀ ls : List (List Nat),
      mult * ls.foldl (fun acc ps => if hitAny bo ps then acc else acc + pow2Nat (countIn ro ps)) 0 =
      sumWts (collectWts ro bo mult ls) := by
  intro ls
  induction ls with
  | nil => simp [collectWts, sumWts]
  | cons ps rest ih =>
    simp only [List.foldl_cons, collectWts]
    split_ifs with h
    · exact ih
    · rw [zero_add]
      have hshift : ∀ (l : List (List Nat)) (a : Nat),
          l.foldl (fun acc x => if hitAny bo x then acc else acc + pow2Nat (countIn ro x)) a =
          a + l.foldl (fun acc x => if hitAny bo x then acc else acc + pow2Nat (countIn ro x)) 0 := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons y ys ihy =>
          intro a; simp only [List.foldl_cons]
          split_ifs
          · exact ihy a
          · rw [zero_add, ihy (a + pow2Nat (countIn ro y)), ihy (pow2Nat (countIn ro y)), add_assoc]
      rw [hshift rest (pow2Nat (countIn ro ps)), mul_add, ih]
      simp [sumWts]

lemma sumWts_add_deltaWts {ro bo mult k : Nat} (h0 : bitAt ro k = false) :
    ∀ ls : List (List Nat),
      (∀ ps ∈ ls, (∀ p ∈ ps, ∃ j, p = 2 ^ j) ∧ ps.Nodup ∧ ps.length ≤ 10 ∧
        (ps.contains (2 ^ k) = true → countIn ro ps ≤ 9)) →
      sumWts (collectWts (ro + 2 ^ k) bo mult ls) =
      sumWts (collectWts ro bo mult ls) + deltaWts (2 ^ k) (collectWts ro bo mult ls) := by
  intro ls hls
  induction ls with
  | nil => simp [collectWts, sumWts, deltaWts]
  | cons ps rest ih =>
    have ⟨hpow, hnd, _, hlt9⟩ := hls ps (List.mem_cons_self ..)
    have hih := ih (fun q hq => hls q (List.mem_cons_of_mem _ hq))
    simp only [collectWts]
    split_ifs with hhit
    · exact hih
    · simp only [sumWts, deltaWts]
      rw [countIn_add_pow2 h0 ps hpow hnd, hih]
      by_cases hc : ps.contains (2 ^ k) = true
      · simp only [hc, ↓reduceIte]
        rw [pow2Nat_succ_eq_double (hlt9 hc), mul_add]
        omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, add_zero]
        omega

lemma qEdgePows_valid : ∀ (mIdx : Fin 15) (ps : List Nat), ps ∈ qEdgePows mIdx →
    (∀ p ∈ ps, ∃ j < 21, p = 2 ^ j) ∧ ps.Nodup ∧ ps.length = 10 := by
  intro mIdx
  fin_cases mIdx <;> decide

lemma aEdgePows_valid : ∀ (mIdx : Fin 15) (ps : List Nat), ps ∈ aEdgePows mIdx →
    (∀ p ∈ ps, ∃ j < 21, p = 2 ^ j) ∧ ps.Nodup ∧ ps.length = 6 := by
  intro mIdx
  fin_cases mIdx <;> decide

lemma countIn_le_of_mem_bit0 {ro k : Nat} (h0 : bitAt ro k = false) :
    ∀ (ps : List Nat), (∀ p ∈ ps, ∃ j, p = 2 ^ j) → ps.Nodup →
      ps.contains (2 ^ k) = true → countIn ro ps + 1 ≤ ps.length := by
  intro ps hpow hnd hmem
  induction ps with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_rest⟩
    simp only [countIn, List.length_cons]
    simp only [List.contains_cons, beq_iff_eq, Bool.or_eq_true] at hmem
    rcases hmem with heq | hmem_rest
    · have h0' : (ro / p) % 2 = 0 := by
        rw [← heq]; unfold bitAt at h0
        have hlt : (ro / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hne1 : (ro / 2 ^ k) % 2 ≠ 1 := by simpa using h0
        omega
      have hlen := countIn_le_length ro rest
      omega
    · have h1 : (ro / p) % 2 ≤ 1 := by omega
      have hih := ih (fun q hq => hpow q (List.mem_cons_of_mem _ hq)) hnd_rest hmem_rest
      omega

lemma allFreeIdxLoop_sound (ro bo : Nat) (f : Nat → Bool) :
    ∀ n : Nat, allFreeIdxLoop ro bo f n = true →
      ∀ k < n, bitAt ro k = false → bitAt bo k = false → f k = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk hro hbo
    simp only [allFreeIdxLoop, Bool.and_eq_true] at h
    by_cases hkn : k = n
    · subst hkn
      have := h.1
      simp [hro, hbo] at this
      exact this
    · exact ih h.2 k (by omega) hro hbo

lemma mpRtOk_sound {ro bo : Nat} {mIdx : Fin 15} (h : mpRtOk ro bo mIdx = true) :
    mpMask ro bo mIdx < 1024 ∧
    ∀ k < 21, bitAt ro k = false → bitAt bo k = false → mpMask (ro + 2 ^ k) bo mIdx < 1024 := by
  unfold mpRtOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hbase : mpMask ro bo mIdx =
      sumWts (collectWts ro bo 1 (qEdgePows mIdx)) + sumWts (collectWts ro bo 16 (aEdgePows mIdx)) := by
    unfold mpMask
    rw [← foldl_eq_sumWts ro bo 1 (qEdgePows mIdx), ← foldl_eq_sumWts ro bo 16 (aEdgePows mIdx), one_mul]
  refine ⟨by rw [hbase]; exact h.1, ?_⟩
  intro k hk hro hbo
  have hstep := allFreeIdxLoop_sound ro bo _ 21 h.2 k hk hro hbo
  simp only [decide_eq_true_eq] at hstep
  have hq_valid : ∀ ps ∈ qEdgePows mIdx, (∀ p ∈ ps, ∃ j, p = 2 ^ j) ∧ ps.Nodup ∧ ps.length ≤ 10 ∧
      (ps.contains (2 ^ k) = true → countIn ro ps ≤ 9) := by
    intro ps hps
    have ⟨hp, hnd, hlen⟩ := qEdgePows_valid mIdx ps hps
    refine ⟨fun p hp' => let ⟨j, _, hj⟩ := hp p hp'; ⟨j, hj⟩, hnd, by omega, ?_⟩
    intro hc
    have := countIn_le_of_mem_bit0 hro ps (fun p hp' => let ⟨j, _, hj⟩ := hp p hp'; ⟨j, hj⟩) hnd hc
    omega
  have ha_valid : ∀ ps ∈ aEdgePows mIdx, (∀ p ∈ ps, ∃ j, p = 2 ^ j) ∧ ps.Nodup ∧ ps.length ≤ 10 ∧
      (ps.contains (2 ^ k) = true → countIn ro ps ≤ 9) := by
    intro ps hps
    have ⟨hp, hnd, hlen⟩ := aEdgePows_valid mIdx ps hps
    refine ⟨fun p hp' => let ⟨j, _, hj⟩ := hp p hp'; ⟨j, hj⟩, hnd, by omega, ?_⟩
    intro hc
    have := countIn_le_of_mem_bit0 hro ps (fun p hp' => let ⟨j, _, hj⟩ := hp p hp'; ⟨j, hj⟩) hnd hc
    omega
  have hmp' : mpMask (ro + 2 ^ k) bo mIdx =
      sumWts (collectWts (ro + 2 ^ k) bo 1 (qEdgePows mIdx)) +
      sumWts (collectWts (ro + 2 ^ k) bo 16 (aEdgePows mIdx)) := by
    unfold mpMask
    rw [← foldl_eq_sumWts (ro + 2 ^ k) bo 1 (qEdgePows mIdx),
        ← foldl_eq_sumWts (ro + 2 ^ k) bo 16 (aEdgePows mIdx), one_mul]
  rw [hmp', sumWts_add_deltaWts hro _ hq_valid, sumWts_add_deltaWts hro _ ha_valid]
  omega

/-! ### Embedding `Fin 7` into `O0` and Bridging `mpMask` to `mixedPot` -/

lemma e7Pair_lt (k : Fin 21) : (e7Pair k).1 < (e7Pair k).2 := by
  fin_cases k <;> decide

lemma e7Pair_ne (k : Fin 21) : (e7Pair k).1 ≠ (e7Pair k).2 :=
  fun h => ne_of_lt (e7Pair_lt k) h

lemma e7Pair_inj : Function.Injective e7Pair := by decide

lemma e7Pair_sym2_inj : Function.Injective (fun k : Fin 21 => s((e7Pair k).1, (e7Pair k).2)) := by
  intro k1 k2 h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact e7Pair_inj (Prod.ext h1 h2)
  · have lt1 := e7Pair_lt k1
    have lt2 := e7Pair_lt k2
    rw [h1, h2] at lt1
    exact absurd (lt_trans lt1 lt2) (lt_irrefl _)

lemma e7Pair_surj (a b : Fin 7) (hab : a ≠ b) :
    ∃ k : Fin 21, s((e7Pair k).1, (e7Pair k).2) = s(a, b) := by
  revert a b hab
  decide

lemma m6Data_nodup (mIdx : Fin 15) :
    [(6 : Fin 7),
     (m6Data mIdx).1.1.castSucc, (m6Data mIdx).1.2.castSucc,
     (m6Data mIdx).2.1.1.castSucc, (m6Data mIdx).2.1.2.castSucc,
     (m6Data mIdx).2.2.1.castSucc, (m6Data mIdx).2.2.2.castSucc].Nodup := by
  fin_cases mIdx <;> decide

structure O0Emb where
  f : Fin 7 → V11
  mem : ∀ i, f i ∈ O0
  inj : Function.Injective f

namespace O0Emb

def edge (φ : O0Emb) (k : Fin 21) : E11 :=
  s(φ.f (e7Pair k).1, φ.f (e7Pair k).2)

lemma edge_mem_O0 (φ : O0Emb) (k : Fin 21) : φ.edge k ∈ cliqueEdges O0 := by
  rw [edge, mem_cliqueEdges_iff]
  exact ⟨φ.mem _, φ.mem _, fun h => e7Pair_ne k (φ.inj h)⟩

lemma edge_inj (φ : O0Emb) : Function.Injective φ.edge := by
  intro k1 k2 h
  apply e7Pair_sym2_inj
  dsimp only
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [φ.inj h1, φ.inj h2]
  · rw [φ.inj h1, φ.inj h2, Sym2.eq_swap]

lemma image_univ (φ : O0Emb) : Finset.univ.image φ.f = O0 := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact φ.mem i
  · rw [Finset.card_image_of_injective _ φ.inj, Finset.card_univ, Fintype.card_fin]
    decide

lemma f_surj (φ : O0Emb) {v : V11} (hv : v ∈ O0) : ∃ i : Fin 7, φ.f i = v := by
  rw [← φ.image_univ] at hv
  rcases Finset.mem_image.mp hv with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

lemma edge_surj (φ : O0Emb) {e : E11} (he : e ∈ cliqueEdges O0) :
    ∃ k : Fin 21, φ.edge k = e := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_cliqueEdges_iff] at he
    rcases φ.f_surj he.1 with ⟨i, rfl⟩
    rcases φ.f_surj he.2.1 with ⟨j, rfl⟩
    have hij : i ≠ j := fun h => he.2.2 (congrArg φ.f h)
    rcases e7Pair_surj i j hij with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    unfold edge
    rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]

def matching (φ : O0Emb) (mIdx : Fin 15) : Matching6 (φ.f 6) where
  p1 := (φ.f (m6Data mIdx).1.1.castSucc, φ.f (m6Data mIdx).1.2.castSucc)
  p2 := (φ.f (m6Data mIdx).2.1.1.castSucc, φ.f (m6Data mIdx).2.1.2.castSucc)
  p3 := (φ.f (m6Data mIdx).2.2.1.castSucc, φ.f (m6Data mIdx).2.2.2.castSucc)
  hu0 := φ.mem 6
  nodup := by
    have h := (m6Data_nodup mIdx).map φ.inj
    simpa only [List.map_cons, List.map_nil] using h
  mem_O0 := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact φ.mem _

def mask (φ : O0Emb) (S : Finset E11) : Nat :=
  ∑ k : Fin 21, if φ.edge k ∈ S then 2 ^ k.val else 0

lemma bitAt_mask (φ : O0Emb) (S : Finset E11) (k : Fin 21) :
    bitAt (φ.mask S) k.val = decide (φ.edge k ∈ S) :=
  bitAt_sum_fin (fun i : Fin 21 => φ.edge i ∈ S) k

lemma mask_insert (φ : O0Emb) {S : Finset E11} {k : Fin 21} (hnot : φ.edge k ∉ S) :
    φ.mask (insert (φ.edge k) S) = φ.mask S + 2 ^ k.val := by
  unfold mask
  have hsplit : ∀ i : Fin 21,
      (if φ.edge i ∈ insert (φ.edge k) S then 2 ^ i.val else 0) =
      (if φ.edge i ∈ S then 2 ^ i.val else 0) + (if i = k then 2 ^ i.val else 0) := by
    intro i
    by_cases hik : i = k
    · subst hik; simp [hnot]
    · have hne : φ.edge i ≠ φ.edge k := fun h => hik (φ.edge_inj h)
      simp [Finset.mem_insert, hne, hik]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

end O0Emb

def stdFamilyA (mIdx : Fin 15) : Finset (Finset (Fin 7)) :=
  ((Finset.univ : Finset (Fin 7)).powersetCard 4).filter (fun A =>
    (6 : Fin 7) ∈ A ∧
    ¬ ((m6Data mIdx).1.1.castSucc ∈ A ∧ (m6Data mIdx).1.2.castSucc ∈ A) ∧
    ¬ ((m6Data mIdx).2.1.1.castSucc ∈ A ∧ (m6Data mIdx).2.1.2.castSucc ∈ A) ∧
    ¬ ((m6Data mIdx).2.2.1.castSucc ∈ A ∧ (m6Data mIdx).2.2.2.castSucc ∈ A))

def stdQSets (mIdx : Fin 15) : Finset (Finset (Fin 7)) :=
  ((Finset.univ : Finset (Fin 7)).powersetCard 5).filter (fun Q =>
    ∀ A ∈ stdFamilyA mIdx, ¬ A ⊆ Q)

def pow2_21 (k : Fin 21) : Nat :=
  match k.val with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384
  | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144 | 19 => 524288
  | _ => 1048576

lemma pow2_21_eq (k : Fin 21) : pow2_21 k = 2 ^ k.val := by
  fin_cases k <;> rfl

def vertsOfPows (ps : List Nat) : Finset (Fin 7) :=
  (Finset.univ : Finset (Fin 7)).filter (fun v =>
    ∃ k : Fin 21, pow2_21 k ∈ ps ∧ ((e7Pair k).1 = v ∨ (e7Pair k).2 = v))

def mask7 (S : Finset (Fin 7)) : Nat :=
  ∑ i : Fin 7, if i ∈ S then 2 ^ i.val else 0

lemma mask7_lt (S : Finset (Fin 7)) : mask7 S < 128 := by
  unfold mask7
  calc ∑ i : Fin 7, (if i ∈ S then 2 ^ i.val else 0)
      ≤ ∑ i : Fin 7, 2 ^ i.val := by apply Finset.sum_le_sum; intro i _; split_ifs <;> simp
    _ < 128 := by decide

lemma bitAt_mask7 (S : Finset (Fin 7)) (i : Fin 7) :
    bitAt (mask7 S) i.val = decide (i ∈ S) :=
  bitAt_sum_fin (fun j : Fin 7 => j ∈ S) i

lemma mask7_inj : Function.Injective mask7 := by
  intro S1 S2 h
  ext i
  have hb : bitAt (mask7 S1) i.val = bitAt (mask7 S2) i.val := by rw [h]
  rw [bitAt_mask7, bitAt_mask7] at hb
  simpa using hb

def popcount7 (m : Nat) : Nat :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2) +
  ((m / 16) % 2) + ((m / 32) % 2) + ((m / 64) % 2)

lemma popcount7_mask7 (S : Finset (Fin 7)) : popcount7 (mask7 S) = S.card := by
  have hsum : popcount7 (mask7 S) = ∑ i : Fin 7, if i ∈ S then 1 else 0 := by
    have hbit : ∀ i : Fin 7, (mask7 S / 2 ^ i.val) % 2 = if i ∈ S then 1 else 0 := by
      intro i
      have hb := bitAt_mask7 S i
      unfold bitAt at hb
      have hlt : (mask7 S / 2 ^ i.val) % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases hi : i ∈ S
      · simp [hi] at hb ⊢; exact hb
      · simp [hi] at hb ⊢; omega
    simp only [Fin.sum_univ_seven, ← hbit, popcount7]
    norm_num
  rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]

def vertsMaskOfPows (ps : List Nat) : Nat :=
  (List.finRange 7).foldl (fun acc v =>
    if (List.finRange 21).any (fun k => ps.contains (pow2_21 k) &&
      ((e7Pair k).1 == v || (e7Pair k).2 == v))
    then acc + 2 ^ v.val else acc) 0

lemma vertsMaskOfPows_eq (ps : List Nat) : vertsMaskOfPows ps = mask7 (vertsOfPows ps) := by
  unfold vertsMaskOfPows mask7 vertsOfPows
  have hfold : ∀ (P : Fin 7 → Bool),
      (List.finRange 7).foldl (fun acc v => if P v then acc + 2 ^ v.val else acc) 0 =
      ∑ i : Fin 7, if P i = true then 2 ^ i.val else 0 := by
    intro P
    have h1 : (List.finRange 7).foldl (fun acc v => if P v then acc + 2 ^ v.val else acc) 0 =
        (List.finRange 7).foldl (fun acc v => acc + if P v = true then 2 ^ v.val else 0) 0 := by
      congr 1; funext acc v; cases P v <;> simp
    rw [h1]
    have hnd : (List.finRange 7).Nodup := List.nodup_finRange 7
    have hto : (List.finRange 7).toFinset = (Finset.univ : Finset (Fin 7)) := by
      ext i; simp
    rw [← hto]
    clear h1 hto
    generalize hl : List.finRange 7 = l at hnd ⊢
    clear hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      simp only [List.foldl_cons, zero_add, List.toFinset_cons]
      rw [foldl_add_shift _ xs, ih hnd', Finset.sum_insert (by simpa using hnot)]
  rw [hfold]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, List.mem_finRange,
    Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq]

def stdAMaskPred (mIdx : Fin 15) (m : Nat) : Bool :=
  let d := m6Data mIdx
  popcount7 m == 4 &&
  bitAt m 6 &&
  !(bitAt m d.1.1.val && bitAt m d.1.2.val) &&
  !(bitAt m d.2.1.1.val && bitAt m d.2.1.2.val) &&
  !(bitAt m d.2.2.1.val && bitAt m d.2.2.2.val)

def stdQMaskPred (mIdx : Fin 15) (m : Nat) : Bool :=
  let d := m6Data mIdx
  popcount7 m == 5 &&
  !(bitAt m 6 &&
    (bitAt m d.1.1.val || bitAt m d.1.2.val) &&
    (bitAt m d.2.1.1.val || bitAt m d.2.1.2.val) &&
    (bitAt m d.2.2.1.val || bitAt m d.2.2.2.val))

lemma mem_stdFamilyA_iff_mask (mIdx : Fin 15) (A : Finset (Fin 7)) :
    A ∈ stdFamilyA mIdx ↔ stdAMaskPred mIdx (mask7 A) = true := by
  simp only [stdFamilyA, stdAMaskPred, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_iff_eq, popcount7_mask7]
  have hb : ∀ i : Fin 7, (bitAt (mask7 A) i.val = true ↔ i ∈ A) ∧
      (bitAt (mask7 A) i.val = false ↔ i ∉ A) := by
    intro i; rw [bitAt_mask7]; simp
  have hb6 : bitAt (mask7 A) 6 = true ↔ (6 : Fin 7) ∈ A := (hb 6).1
  have h1a := (hb (m6Data mIdx).1.1.castSucc).2
  have h1b := (hb (m6Data mIdx).1.2.castSucc).2
  have h2a := (hb (m6Data mIdx).2.1.1.castSucc).2
  have h2b := (hb (m6Data mIdx).2.1.2.castSucc).2
  have h3a := (hb (m6Data mIdx).2.2.1.castSucc).2
  have h3b := (hb (m6Data mIdx).2.2.2.castSucc).2
  simp only [Fin.val_castSucc] at h1a h1b h2a h2b h3a h3b
  rw [hb6, h1a, h1b, h2a, h2b, h3a, h3b, ← not_and_or, ← not_and_or, ← not_and_or, and_assoc, and_assoc, and_assoc]

lemma m6Data_cover (mIdx : Fin 15) (v : Fin 7) :
    v = 6 ∨ v = (m6Data mIdx).1.1.castSucc ∨ v = (m6Data mIdx).1.2.castSucc ∨
    v = (m6Data mIdx).2.1.1.castSucc ∨ v = (m6Data mIdx).2.1.2.castSucc ∨
    v = (m6Data mIdx).2.2.1.castSucc ∨ v = (m6Data mIdx).2.2.2.castSucc := by
  revert v; fin_cases mIdx <;> decide

lemma pick4_in_stdFamilyA (mIdx : Fin 15) (x1 x2 x3 : Fin 7)
    (h1 : x1 = (m6Data mIdx).1.1.castSucc ∨ x1 = (m6Data mIdx).1.2.castSucc)
    (h2 : x2 = (m6Data mIdx).2.1.1.castSucc ∨ x2 = (m6Data mIdx).2.1.2.castSucc)
    (h3 : x3 = (m6Data mIdx).2.2.1.castSucc ∨ x3 = (m6Data mIdx).2.2.2.castSucc) :
    ({6, x1, x2, x3} : Finset (Fin 7)) ∈ stdFamilyA mIdx := by
  rw [mem_stdFamilyA_iff_mask]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    (fin_cases mIdx <;> decide)

lemma mem_stdQSets_iff_mask (mIdx : Fin 15) (Q : Finset (Fin 7)) :
    Q ∈ stdQSets mIdx ↔ stdQMaskPred mIdx (mask7 Q) = true := by
  simp only [stdQSets, stdQMaskPred, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_iff_eq, popcount7_mask7]
  have hb : ∀ i : Fin 7, bitAt (mask7 Q) i.val = false ↔ i ∉ Q := by
    intro i; rw [bitAt_mask7]; simp
  have hb6 : bitAt (mask7 Q) 6 = false ↔ (6 : Fin 7) ∉ Q := hb 6
  have h1a := hb (m6Data mIdx).1.1.castSucc
  have h1b := hb (m6Data mIdx).1.2.castSucc
  have h2a := hb (m6Data mIdx).2.1.1.castSucc
  have h2b := hb (m6Data mIdx).2.1.2.castSucc
  have h3a := hb (m6Data mIdx).2.2.1.castSucc
  have h3b := hb (m6Data mIdx).2.2.2.castSucc
  simp only [Fin.val_castSucc] at h1a h1b h2a h2b h3a h3b
  rw [hb6, h1a, h1b, h2a, h2b, h3a, h3b]
  constructor
  · rintro ⟨hc5, hna⟩
    refine ⟨hc5, ?_⟩
    by_contra h
    push Not at h
    rcases h with ⟨⟨⟨h6, h1⟩, h2⟩, h3⟩
    have pick : ∀ a b : Fin 7, (a ∉ Q → b ∈ Q) → ∃ x ∈ Q, x = a ∨ x = b :=
      fun a b hab => if ha : a ∈ Q then ⟨a, ha, Or.inl rfl⟩ else ⟨b, hab ha, Or.inr rfl⟩
    rcases pick _ _ h1 with ⟨x1, hx1Q, hx1⟩
    rcases pick _ _ h2 with ⟨x2, hx2Q, hx2⟩
    rcases pick _ _ h3 with ⟨x3, hx3Q, hx3⟩
    let A : Finset (Fin 7) := {6, x1, x2, x3}
    have hAQ : A ⊆ Q := by
      intro v hv; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    have hA_in : A ∈ stdFamilyA mIdx := pick4_in_stdFamilyA mIdx x1 x2 x3 hx1 hx2 hx3
    exact hna A hA_in hAQ
  · rintro ⟨hc5, hnot⟩
    refine ⟨hc5, ?_⟩
    intro A hA hAQ
    simp only [stdFamilyA, Finset.mem_filter, Finset.mem_powersetCard] at hA
    rcases hA with ⟨⟨_, hcA⟩, h6A, h1A, h2A, h3A⟩
    have hcard_le3 : ∀ (u1 v1 u2 v2 : Fin 7),
        (¬ (u1 ∈ A ∧ v1 ∈ A)) → (¬ (u2 ∈ A ∧ v2 ∈ A)) →
        A ⊆ ({6, u1, v1, u2, v2} : Finset (Fin 7)) → A.card ≤ 3 := by
      intro u1 v1 u2 v2 hu1 hu2 hsub
      have hle1 : (A ∩ {u1, v1}).card ≤ 1 := by
        by_contra hg
        have heq : A ∩ {u1, v1} = {u1, v1} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by have := Finset.card_le_two (a := u1) (b := v1); omega)
        exact hu1 ⟨(Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self _ _)).1,
          (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1⟩
      have hle2 : (A ∩ {u2, v2}).card ≤ 1 := by
        by_contra hg
        have heq : A ∩ {u2, v2} = {u2, v2} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by have := Finset.card_le_two (a := u2) (b := v2); omega)
        exact hu2 ⟨(Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self _ _)).1,
          (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1⟩
      have hAeq : A = (A ∩ ({6} : Finset (Fin 7))) ∪ (A ∩ {u1, v1}) ∪ (A ∩ {u2, v2}) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [hx]
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hle0 : (A ∩ ({6} : Finset (Fin 7))).card ≤ 1 := Finset.card_le_card Finset.inter_subset_right
      calc A.card ≤ ((A ∩ ({6} : Finset (Fin 7))) ∪ (A ∩ {u1, v1})).card + (A ∩ {u2, v2}).card := by
            conv_lhs => rw [hAeq]
            exact Finset.card_union_le _ _
        _ ≤ (A ∩ ({6} : Finset (Fin 7))).card + (A ∩ {u1, v1}).card + (A ∩ {u2, v2}).card := by
            have := Finset.card_union_le (A ∩ ({6} : Finset (Fin 7))) (A ∩ {u1, v1}); omega
        _ ≤ 3 := by omega
    have hhit1 : (m6Data mIdx).1.1.castSucc ∈ A ∨ (m6Data mIdx).1.2.castSucc ∈ A := by
      by_contra h; push Not at h
      have := hcard_le3 _ _ _ _ h2A h3A (fun v hv => by
        rcases m6Data_cover mIdx v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · exact absurd hv h.1
        · exact absurd hv h.2
        · simp
        · simp
        · simp
        · simp)
      omega
    have hhit2 : (m6Data mIdx).2.1.1.castSucc ∈ A ∨ (m6Data mIdx).2.1.2.castSucc ∈ A := by
      by_contra h; push Not at h
      have := hcard_le3 _ _ _ _ h1A h3A (fun v hv => by
        rcases m6Data_cover mIdx v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · exact absurd hv h.1
        · exact absurd hv h.2
        · simp
        · simp)
      omega
    have hhit3 : (m6Data mIdx).2.2.1.castSucc ∈ A ∨ (m6Data mIdx).2.2.2.castSucc ∈ A := by
      by_contra h; push Not at h
      have := hcard_le3 _ _ _ _ h1A h2A (fun v hv => by
        rcases m6Data_cover mIdx v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · simp
        · simp
        · exact absurd hv h.1
        · exact absurd hv h.2)
      omega
    rcases hnot with ((h6n | ⟨h1a, h1b⟩) | ⟨h2a, h2b⟩) | ⟨h3a, h3b⟩
    · exact h6n (hAQ h6A)
    · exact hhit1.elim (fun ha => h1a (hAQ ha)) (fun hb => h1b (hAQ hb))
    · exact hhit2.elim (fun ha => h2a (hAQ ha)) (fun hb => h2b (hAQ hb))
    · exact hhit3.elim (fun ha => h3a (hAQ ha)) (fun hb => h3b (hAQ hb))

def checkListNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && checkListNodupNat xs

lemma nodup_of_checkListNodupNat : ∀ l : List Nat, checkListNodupNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [checkListNodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_checkListNodupNat xs h.2⟩
    intro hm; exact Bool.false_ne_true (h.1.symm.trans (List.contains_iff_mem.mpr hm))

def checkPowsList (ls : List (List Nat)) (pred : Nat → Bool) : Bool :=
  let ms := ls.map vertsMaskOfPows
  checkListNodupNat ms &&
  (List.range 128).all (fun m => ms.contains m == pred m) &&
  ls.all (fun ps =>
    let vm := vertsMaskOfPows ps
    checkListNodupNat ps &&
    ps.all (fun x => (List.finRange 21).any (fun k =>
      x == pow2_21 k && bitAt vm (e7Pair k).1.val && bitAt vm (e7Pair k).2.val)) &&
    (List.finRange 21).all (fun k =>
      !(bitAt vm (e7Pair k).1.val && bitAt vm (e7Pair k).2.val) || ps.contains (pow2_21 k)))

lemma checkPowsList_q : ∀ mIdx : Fin 15, checkPowsList (qEdgePows mIdx) (stdQMaskPred mIdx) = true := by
  intro mIdx; fin_cases mIdx <;> rfl

lemma checkPowsList_a : ∀ mIdx : Fin 15, checkPowsList (aEdgePows mIdx) (stdAMaskPred mIdx) = true := by
  intro mIdx; fin_cases mIdx <;> rfl

lemma pows_corresp_of_check (ls : List (List Nat)) (Sset : Finset (Finset (Fin 7)))
    (pred : Nat → Bool) (hpred : ∀ S : Finset (Fin 7), S ∈ Sset ↔ pred (mask7 S) = true)
    (hchk : checkPowsList ls pred = true) :
    (ls.map vertsOfPows).Nodup ∧
    (ls.map vertsOfPows).toFinset = Sset ∧
    ∀ ps ∈ ls, ps.Nodup ∧
      (∀ x ∈ ps, ∃ k : Fin 21, x = 2 ^ k.val ∧
        (e7Pair k).1 ∈ vertsOfPows ps ∧ (e7Pair k).2 ∈ vertsOfPows ps) ∧
      (∀ k : Fin 21, (e7Pair k).1 ∈ vertsOfPows ps → (e7Pair k).2 ∈ vertsOfPows ps →
        2 ^ k.val ∈ ps) := by
  unfold checkPowsList at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨hnd_m, hall_m⟩, hall_ps⟩
  have hmap_eq : ls.map vertsMaskOfPows = (ls.map vertsOfPows).map mask7 := by
    rw [List.map_map]; apply List.map_congr_left; intro ps _; exact vertsMaskOfPows_eq ps
  have hnd_v : (ls.map vertsOfPows).Nodup := by
    have hnd' := nodup_of_checkListNodupNat _ hnd_m
    rw [hmap_eq] at hnd'
    exact List.Nodup.of_map mask7 hnd'
  have hset : (ls.map vertsOfPows).toFinset = Sset := by
    ext S
    rw [hpred S, List.mem_toFinset]
    have hm := hall_m (mask7 S) (mask7_lt S)
    rw [beq_iff_eq, hmap_eq] at hm
    have hiff : pred (mask7 S) = true ↔ mask7 S ∈ (ls.map vertsOfPows).map mask7 := by
      rw [← hm, List.contains_iff_mem]
    rw [hiff]
    constructor
    · intro hS; exact List.mem_map_of_mem hS
    · intro h; rcases List.mem_map.mp h with ⟨S', hS', heq⟩; exact (mask7_inj heq) ▸ hS'
  refine ⟨hnd_v, hset, fun ps hps => ?_⟩
  have hps_chk := hall_ps ps hps
  simp only [Bool.and_eq_true, List.mem_finRange, List.any_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    List.contains_iff_mem, beq_iff_eq] at hps_chk
  rcases hps_chk with ⟨⟨hnd_p, hfwd⟩, hbwd⟩
  have hvm : vertsMaskOfPows ps = mask7 (vertsOfPows ps) := vertsMaskOfPows_eq ps
  refine ⟨nodup_of_checkListNodupNat ps hnd_p, ?_, ?_⟩
  · intro x hx
    rcases hfwd x hx with ⟨k, _, ⟨hxk, hb1⟩, hb2⟩
    rw [hvm, bitAt_mask7, decide_eq_true_eq] at hb1 hb2
    exact ⟨k, hxk.trans (pow2_21_eq k), hb1, hb2⟩
  · intro k hk1 hk2
    have hk := hbwd k (by simp)
    rw [hvm, bitAt_mask7, bitAt_mask7] at hk
    have h1 : decide ((e7Pair k).1 ∈ vertsOfPows ps) = true := decide_eq_true hk1
    have h2 : decide ((e7Pair k).2 ∈ vertsOfPows ps) = true := decide_eq_true hk2
    rw [h1, h2] at hk
    simp only [Bool.true_eq_false, or_self, false_or] at hk
    exact pow2_21_eq k ▸ hk

lemma qEdgePows_corresp (mIdx : Fin 15) :
    ((qEdgePows mIdx).map vertsOfPows).Nodup ∧
    ((qEdgePows mIdx).map vertsOfPows).toFinset = stdQSets mIdx ∧
    ∀ ps ∈ qEdgePows mIdx, ps.Nodup ∧
      (∀ x ∈ ps, ∃ k : Fin 21, x = 2 ^ k.val ∧
        (e7Pair k).1 ∈ vertsOfPows ps ∧ (e7Pair k).2 ∈ vertsOfPows ps) ∧
      (∀ k : Fin 21, (e7Pair k).1 ∈ vertsOfPows ps → (e7Pair k).2 ∈ vertsOfPows ps →
        2 ^ k.val ∈ ps) :=
  pows_corresp_of_check _ _ _ (mem_stdQSets_iff_mask mIdx) (checkPowsList_q mIdx)

lemma aEdgePows_corresp (mIdx : Fin 15) :
    ((aEdgePows mIdx).map vertsOfPows).Nodup ∧
    ((aEdgePows mIdx).map vertsOfPows).toFinset = stdFamilyA mIdx ∧
    ∀ ps ∈ aEdgePows mIdx, ps.Nodup ∧
      (∀ x ∈ ps, ∃ k : Fin 21, x = 2 ^ k.val ∧
        (e7Pair k).1 ∈ vertsOfPows ps ∧ (e7Pair k).2 ∈ vertsOfPows ps) ∧
      (∀ k : Fin 21, (e7Pair k).1 ∈ vertsOfPows ps → (e7Pair k).2 ∈ vertsOfPows ps →
        2 ^ k.val ∈ ps) :=
  pows_corresp_of_check _ _ _ (mem_stdFamilyA_iff_mask mIdx) (checkPowsList_a mIdx)

lemma hitAny_iff_exists (bo : Nat) : ∀ ps : List Nat,
    hitAny bo ps = true ↔ ∃ p ∈ ps, (bo / p) % 2 = 1 := by
  intro ps
  induction ps with
  | nil => simp [hitAny]
  | cons p rest ih =>
    simp only [hitAny, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, hmod⟩)
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, hmod⟩
    · rintro ⟨q, rfl | hq, hmod⟩
      · exact Or.inl hmod
      · exact Or.inr ⟨q, hq, hmod⟩

lemma countIn_eq_card_filter (ro : Nat) (ps : List Nat) (hnd : ps.Nodup) :
    countIn ro ps = (ps.toFinset.filter (fun p => (ro / p) % 2 = 1)).card := by
  induction ps with
  | nil => simp [countIn]
  | cons p rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_rest⟩
    have hih := ih hnd_rest
    simp only [countIn, List.toFinset_cons, Finset.filter_insert]
    have hnotf : p ∉ rest.toFinset.filter (fun q => (ro / q) % 2 = 1) := by
      intro hm; exact hnotmem (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases h1 : (ro / p) % 2 = 1
    · simp only [h1, ↓reduceIte]; rw [Finset.card_insert_of_notMem hnotf, hih]; omega
    · have h0 : (ro / p) % 2 = 0 := by have := Nat.mod_lt (ro / p) (by omega : 0 < 2); omega
      simp only [h1, ↓reduceIte]; rw [h0, zero_add, hih]

lemma pow2Nat_eq_two_pow {c : Nat} (hc : c ≤ 10) : pow2Nat c = 2 ^ c := by
  interval_cases c <;> rfl

lemma foldl_list_eq_sum_finset {α : Type*} [DecidableEq α] (g : α → Nat) :
    ∀ (l : List α), l.Nodup →
      l.foldl (fun acc x => acc + g x) 0 = ∑ x ∈ l.toFinset, g x := by
  intro l hnd
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    simp only [List.foldl_cons, zero_add, List.toFinset_cons]
    rw [foldl_add_shift g xs (g x), ih hnd', Finset.sum_insert (by simpa using hnot)]

lemma foldl_pows_eq_sum (φ : O0Emb) (FO BO : Finset E11)
    (_hFO : FO ⊆ cliqueEdges O0) (_hBO : BO ⊆ cliqueEdges O0) (_hdisj : Disjoint FO BO)
    (ls : List (List Nat)) (Sset : Finset (Finset (Fin 7)))
    (hnd_v : (ls.map vertsOfPows).Nodup)
    (hset : (ls.map vertsOfPows).toFinset = Sset)
    (hlen : ∀ ps ∈ ls, ps.length ≤ 10)
    (hcor : ∀ ps ∈ ls, ps.Nodup ∧
      (∀ x ∈ ps, ∃ k : Fin 21, x = 2 ^ k.val ∧
        (e7Pair k).1 ∈ vertsOfPows ps ∧ (e7Pair k).2 ∈ vertsOfPows ps) ∧
      (∀ k : Fin 21, (e7Pair k).1 ∈ vertsOfPows ps → (e7Pair k).2 ∈ vertsOfPows ps →
        2 ^ k.val ∈ ps)) :
    ls.foldl (fun acc ps =>
      if hitAny (φ.mask BO) ps then acc
      else acc + pow2Nat (countIn (φ.mask (cliqueEdges O0 \ (FO ∪ BO))) ps)) 0 =
    ∑ S ∈ Sset.filter (fun S => alive BO ∅ (S.image φ.f)),
      2 ^ (cliqueEdges (S.image φ.f) \ FO).card := by
  set RO := cliqueEdges O0 \ (FO ∪ BO)
  have hterm : ∀ ps ∈ ls,
      (if hitAny (φ.mask BO) ps then 0
       else pow2Nat (countIn (φ.mask RO) ps)) =
      (if alive BO ∅ ((vertsOfPows ps).image φ.f) then
        2 ^ (cliqueEdges ((vertsOfPows ps).image φ.f) \ FO).card else 0) := by
    intro ps hps
    have ⟨hnd_ps, hfwd, hbwd⟩ := hcor ps hps
    have hal_iff : alive BO ∅ ((vertsOfPows ps).image φ.f) ↔ hitAny (φ.mask BO) ps = false := by
      rw [alive_empty_iff]
      have hne : hitAny (φ.mask BO) ps = false ↔ ¬ hitAny (φ.mask BO) ps = true := by
        cases hitAny (φ.mask BO) ps <;> simp
      rw [hne, hitAny_iff_exists]
      constructor
      · intro hal ⟨p, hp, hmod⟩
        rcases hfwd p hp with ⟨k, rfl, hk1, hk2⟩
        have hbit : bitAt (φ.mask BO) k.val = true := by unfold bitAt; simpa using hmod
        rw [φ.bitAt_mask BO k, decide_eq_true_eq] at hbit
        apply hal (φ.edge k) _ hbit
        rw [O0Emb.edge, mem_cliqueEdges_iff]
        exact ⟨Finset.mem_image_of_mem _ hk1, Finset.mem_image_of_mem _ hk2,
          fun h => e7Pair_ne k (φ.inj h)⟩
      · intro hnot e he heB
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_cliqueEdges_iff] at he
          rcases Finset.mem_image.mp he.1 with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp he.2.1 with ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h => he.2.2 (congrArg φ.f h)
          rcases e7Pair_surj i j hij with ⟨k, hk⟩
          have hedge : φ.edge k = s(φ.f i, φ.f j) := by
            unfold O0Emb.edge
            rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, Sym2.eq_swap]
          have hmem_k : (e7Pair k).1 ∈ vertsOfPows ps ∧ (e7Pair k).2 ∈ vertsOfPows ps := by
            rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1 ▸ hi, h2 ▸ hj⟩
            · exact ⟨h1 ▸ hj, h2 ▸ hi⟩
          have hp_mem : 2 ^ k.val ∈ ps := hbwd k hmem_k.1 hmem_k.2
          have hbit : bitAt (φ.mask BO) k.val = true := by
            rw [φ.bitAt_mask BO k, decide_eq_true_eq, hedge]; exact heB
          unfold bitAt at hbit
          exact hnot ⟨2 ^ k.val, hp_mem, by simpa using hbit⟩
    by_cases hal : alive BO ∅ ((vertsOfPows ps).image φ.f)
    · have hhit : hitAny (φ.mask BO) ps = false := hal_iff.mp hal
      simp only [hhit, Bool.false_eq_true, ↓reduceIte, hal]
      have hcnt_le : countIn (φ.mask RO) ps ≤ 10 := le_trans (countIn_le_length _ ps) (hlen ps hps)
      rw [pow2Nat_eq_two_pow hcnt_le]
      congr 1
      rw [countIn_eq_card_filter _ ps hnd_ps]
      -- Bijection between ps.toFinset.filter (...) and cliqueEdges ((vertsOfPows ps).image φ.f) \ FO
      have hbij : (ps.toFinset.filter (fun p => (φ.mask RO / p) % 2 = 1)).card =
          (cliqueEdges ((vertsOfPows ps).image φ.f) \ FO).card := by
        apply Finset.card_bij (fun p _ =>
          if h : ∃ k : Fin 21, p = 2 ^ k.val then φ.edge h.choose else s(0, 0))
        · intro p hp
          simp only [Finset.mem_filter, List.mem_toFinset] at hp
          rcases hfwd p hp.1 with ⟨k, rfl, hk1, hk2⟩
          have hex : ∃ k' : Fin 21, 2 ^ k.val = 2 ^ k'.val := ⟨k, rfl⟩
          simp only [hex, ↓reduceDIte]
          have hkeq : hex.choose = k := Fin.ext (Nat.pow_right_injective (by omega) hex.choose_spec.symm)
          rw [hkeq]
          have hbit : bitAt (φ.mask RO) k.val = true := by unfold bitAt; simpa using hp.2
          rw [φ.bitAt_mask RO k, decide_eq_true_eq] at hbit
          rw [Finset.mem_sdiff]
          refine ⟨?_, ?_⟩
          · rw [O0Emb.edge, mem_cliqueEdges_iff]
            exact ⟨Finset.mem_image_of_mem _ hk1, Finset.mem_image_of_mem _ hk2,
              fun h => e7Pair_ne k (φ.inj h)⟩
          · intro heF; exact (Finset.mem_sdiff.mp hbit).2 (Finset.mem_union_left _ heF)
        · intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_filter, List.mem_toFinset] at hp1 hp2
          rcases hfwd p1 hp1.1 with ⟨k1, rfl, _, _⟩
          rcases hfwd p2 hp2.1 with ⟨k2, rfl, _, _⟩
          have hex1 : ∃ k' : Fin 21, 2 ^ k1.val = 2 ^ k'.val := ⟨k1, rfl⟩
          have hex2 : ∃ k' : Fin 21, 2 ^ k2.val = 2 ^ k'.val := ⟨k2, rfl⟩
          simp only [hex1, hex2, ↓reduceDIte] at heq
          have hk1 : hex1.choose = k1 := Fin.ext (Nat.pow_right_injective (by omega) hex1.choose_spec.symm)
          have hk2 : hex2.choose = k2 := Fin.ext (Nat.pow_right_injective (by omega) hex2.choose_spec.symm)
          rw [hk1, hk2] at heq
          rw [φ.edge_inj heq]
        · intro e he
          rw [Finset.mem_sdiff] at he
          rcases he with ⟨heC, henotF⟩
          have henotB : e ∉ BO := (alive_empty_iff BO _).mp hal e heC
          induction e using Sym2.ind with
          | _ a b =>
            rw [mem_cliqueEdges_iff] at heC
            rcases Finset.mem_image.mp heC.1 with ⟨i, hi, rfl⟩
            rcases Finset.mem_image.mp heC.2.1 with ⟨j, hj, rfl⟩
            have hij : i ≠ j := fun h => heC.2.2 (congrArg φ.f h)
            rcases e7Pair_surj i j hij with ⟨k, hk⟩
            have hedge : φ.edge k = s(φ.f i, φ.f j) := by
              unfold O0Emb.edge
              rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]
              · rw [h1, h2, Sym2.eq_swap]
            have hmem_k : (e7Pair k).1 ∈ vertsOfPows ps ∧ (e7Pair k).2 ∈ vertsOfPows ps := by
              rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨h1 ▸ hi, h2 ▸ hj⟩
              · exact ⟨h1 ▸ hj, h2 ▸ hi⟩
            have hp_mem : 2 ^ k.val ∈ ps := hbwd k hmem_k.1 hmem_k.2
            have heRO : φ.edge k ∈ RO := by
              rw [Finset.mem_sdiff]
              refine ⟨φ.edge_mem_O0 k, ?_⟩
              rw [Finset.mem_union, hedge]; push Not; exact ⟨henotF, henotB⟩
            have hbit : bitAt (φ.mask RO) k.val = true := by
              rw [φ.bitAt_mask RO k, decide_eq_true_eq]; exact heRO
            refine ⟨2 ^ k.val, ?_, ?_⟩
            · simp only [Finset.mem_filter, List.mem_toFinset]
              exact ⟨hp_mem, by unfold bitAt at hbit; simpa using hbit⟩
            · have hex : ∃ k' : Fin 21, 2 ^ k.val = 2 ^ k'.val := ⟨k, rfl⟩
              simp only [hex, ↓reduceDIte]
              have hkeq : hex.choose = k := Fin.ext (Nat.pow_right_injective (by omega) hex.choose_spec.symm)
              rw [hkeq, hedge]
      exact hbij
    · have hhit : hitAny (φ.mask BO) ps = true := by
        cases h : hitAny (φ.mask BO) ps
        · exact absurd (hal_iff.mpr h) hal
        · rfl
      simp [hhit, hal]
  -- Convert foldl to sum over ls.toFinset, then reindex via vertsOfPows to Sset
  have hfold_eq :
      ls.foldl (fun acc ps =>
        if hitAny (φ.mask BO) ps then acc
        else acc + pow2Nat (countIn (φ.mask RO) ps)) 0 =
      ls.foldl (fun acc ps =>
        acc + (if hitAny (φ.mask BO) ps then 0
               else pow2Nat (countIn (φ.mask RO) ps))) 0 := by
    congr 1; funext acc ps; split_ifs <;> omega
  rw [hfold_eq, foldl_list_eq_sum_finset _ ls (List.Nodup.of_map _ hnd_v)]
  have hsum1 : ∑ ps ∈ ls.toFinset,
      (if hitAny (φ.mask BO) ps then 0 else pow2Nat (countIn (φ.mask RO) ps)) =
      ∑ ps ∈ ls.toFinset,
        (if alive BO ∅ ((vertsOfPows ps).image φ.f) then
          2 ^ (cliqueEdges ((vertsOfPows ps).image φ.f) \ FO).card else 0) :=
    Finset.sum_congr rfl (fun ps hps => hterm ps (List.mem_toFinset.mp hps))
  rw [hsum1, ← Finset.sum_filter]
  -- Reindex via vertsOfPows using Finset.sum_nbij
  have hvinj : ∀ ps1 ∈ ls, ∀ ps2 ∈ ls, vertsOfPows ps1 = vertsOfPows ps2 → ps1 = ps2 := by
    clear hsum1 hfold_eq hterm hset hlen hcor _hFO _hBO _hdisj
    induction ls with
    | nil => intro ps1 h1; simp at h1
    | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd_v
      rcases hnd_v with ⟨hnotx, hnd_xs⟩
      intro ps1 h1 ps2 h2 heq
      rcases List.mem_cons.mp h1 with rfl | h1xs <;> rcases List.mem_cons.mp h2 with rfl | h2xs
      · rfl
      · exfalso; exact hnotx (List.mem_map.mpr ⟨ps2, h2xs, heq.symm⟩)
      · exfalso; exact hnotx (List.mem_map.mpr ⟨ps1, h1xs, heq⟩)
      · exact ih hnd_xs ps1 h1xs ps2 h2xs heq
  apply Finset.sum_nbij vertsOfPows
  · intro ps hps
    simp only [Finset.mem_filter, List.mem_toFinset] at hps ⊢
    rw [← hset, List.mem_toFinset]
    exact ⟨List.mem_map_of_mem hps.1, hps.2⟩
  · intro ps1 h1 ps2 h2 heq
    exact hvinj ps1 (List.mem_toFinset.mp (Finset.mem_filter.mp h1).1)
      ps2 (List.mem_toFinset.mp (Finset.mem_filter.mp h2).1) heq
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter] at hS
    rcases List.mem_map.mp (List.mem_toFinset.mp (hset.symm ▸ hS.1)) with ⟨ps, hps, rfl⟩
    exact ⟨ps, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hps, hS.2⟩), rfl⟩
  · intro _ _; rfl

lemma mpMask_eq_mixedPot (φ : O0Emb) (FO BO : Finset E11)
    (hFO : FO ⊆ cliqueEdges O0) (hBO : BO ⊆ cliqueEdges O0) (hdisj : Disjoint FO BO)
    (mIdx : Fin 15) :
    mpMask (φ.mask (cliqueEdges O0 \ (FO ∪ BO))) (φ.mask BO) mIdx =
    mixedPot O0 (φ.matching mIdx).familyA FO BO ∅ := by
  unfold mpMask mixedPot
  rw [pairEdges_empty, Finset.sdiff_empty]
  have ⟨hnd_q, hset_q, hcor_q⟩ := qEdgePows_corresp mIdx
  have ⟨hnd_a, hset_a, hcor_a⟩ := aEdgePows_corresp mIdx
  have hlen_q : ∀ ps ∈ qEdgePows mIdx, ps.length ≤ 10 := fun ps hps =>
    le_of_eq (qEdgePows_valid mIdx ps hps).2.2
  have hlen_a : ∀ ps ∈ aEdgePows mIdx, ps.length ≤ 10 := fun ps hps =>
    by have := (aEdgePows_valid mIdx ps hps).2.2; omega
  rw [foldl_pows_eq_sum φ FO BO hFO hBO hdisj (qEdgePows mIdx) (stdQSets mIdx) hnd_q hset_q hlen_q hcor_q]
  rw [foldl_pows_eq_sum φ FO BO hFO hBO hdisj (aEdgePows mIdx) (stdFamilyA mIdx) hnd_a hset_a hlen_a hcor_a]
  -- Now reindex both Fin 7 Finset sums via S ↦ S.image φ.f!
  have himg_inj : Function.Injective (fun S : Finset (Fin 7) => S.image φ.f) :=
    Finset.image_injective φ.inj
  have hA_eq : (stdFamilyA mIdx).image (fun S => S.image φ.f) = (φ.matching mIdx).familyA := by
    ext A
    simp only [Finset.mem_image, stdFamilyA, Matching6.familyA, Finset.mem_filter,
      Finset.mem_powersetCard]
    dsimp only [O0Emb.matching]
    constructor
    · rintro ⟨A', ⟨⟨_, hc4⟩, h6, h1, h2, h3⟩, rfl⟩
      refine ⟨⟨?_, by rw [Finset.card_image_of_injective _ φ.inj, hc4]⟩, ?_, ?_, ?_, ?_⟩
      · intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact φ.mem i
      · exact Finset.mem_image_of_mem _ h6
      · rintro ⟨ha, hb⟩; exact h1 ⟨(φ.inj.mem_finset_image).mp ha, (φ.inj.mem_finset_image).mp hb⟩
      · rintro ⟨ha, hb⟩; exact h2 ⟨(φ.inj.mem_finset_image).mp ha, (φ.inj.mem_finset_image).mp hb⟩
      · rintro ⟨ha, hb⟩; exact h3 ⟨(φ.inj.mem_finset_image).mp ha, (φ.inj.mem_finset_image).mp hb⟩
    · rintro ⟨⟨hAO, hc4⟩, h6, h1, h2, h3⟩
      let A' : Finset (Fin 7) := Finset.univ.filter (fun i => φ.f i ∈ A)
      have hA'_img : A'.image φ.f = A := by
        ext v; simp only [A', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hv; rcases φ.f_surj (hAO hv) with ⟨i, rfl⟩; exact ⟨i, hv, rfl⟩
      refine ⟨A', ⟨⟨Finset.subset_univ _, ?_⟩, ?_, ?_, ?_, ?_⟩, hA'_img⟩
      · have := Finset.card_image_of_injective A' φ.inj; rw [hA'_img] at this; omega
      · simp [A', h6]
      · simp [A']; exact fun ha hb => h1 ⟨ha, hb⟩
      · simp [A']; exact fun ha hb => h2 ⟨ha, hb⟩
      · simp [A']; exact fun ha hb => h3 ⟨ha, hb⟩
  have hQ_eq : (stdQSets mIdx).image (fun S => S.image φ.f) =
      (O0.powersetCard 5).filter (fun Q => ∀ A ∈ (φ.matching mIdx).familyA, ¬ A ⊆ Q) := by
    ext Q
    simp only [Finset.mem_image, stdQSets, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨Q', ⟨⟨_, hc5⟩, hna⟩, rfl⟩
      refine ⟨⟨?_, by rw [Finset.card_image_of_injective _ φ.inj, hc5]⟩, ?_⟩
      · intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact φ.mem i
      · intro A hA hsub
        rw [← hA_eq] at hA
        rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
        apply hna A' hA'
        intro i hi
        exact (φ.inj.mem_finset_image).mp (hsub (Finset.mem_image_of_mem _ hi))
    · rintro ⟨⟨hQO, hc5⟩, hna⟩
      let Q' : Finset (Fin 7) := Finset.univ.filter (fun i => φ.f i ∈ Q)
      have hQ'_img : Q'.image φ.f = Q := by
        ext v; simp only [Q', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hv; rcases φ.f_surj (hQO hv) with ⟨i, rfl⟩; exact ⟨i, hv, rfl⟩
      refine ⟨Q', ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, hQ'_img⟩
      · have := Finset.card_image_of_injective Q' φ.inj; rw [hQ'_img] at this; omega
      · intro A' hA' hsub
        apply hna (A'.image φ.f) (hA_eq ▸ Finset.mem_image_of_mem _ hA')
        rw [← hQ'_img]
        exact Finset.image_subset_image hsub
  refine congrArg₂ (· + ·) ?_ (congrArg (16 * ·) ?_)
  · rw [← Finset.sum_image (f := fun Q => 2 ^ (cliqueEdges Q \ FO).card)
      (g := fun S : Finset (Fin 7) => S.image φ.f) (fun a _ b _ h => himg_inj h)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext Q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨Q', ⟨hQ', hal⟩, rfl⟩
      have hmem : Q'.image φ.f ∈ (stdQSets mIdx).image (fun S => S.image φ.f) :=
        Finset.mem_image_of_mem _ hQ'
      rw [hQ_eq, Finset.mem_filter, Finset.mem_powersetCard] at hmem
      exact ⟨hmem.1, hal, hmem.2⟩
    · rintro ⟨hQO5, hal, hna⟩
      have hmem : Q ∈ (O0.powersetCard 5).filter (fun Q => ∀ A ∈ (φ.matching mIdx).familyA, ¬ A ⊆ Q) := by
        rw [Finset.mem_filter, Finset.mem_powersetCard]; exact ⟨hQO5, hna⟩
      rw [← hQ_eq, Finset.mem_image] at hmem
      rcases hmem with ⟨Q', hQ', rfl⟩
      exact ⟨Q', ⟨hQ', hal⟩, rfl⟩
  · rw [← Finset.sum_image (f := fun A => 2 ^ (cliqueEdges A \ FO).card)
      (g := fun S : Finset (Fin 7) => S.image φ.f) (fun a _ b _ h => himg_inj h)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext A
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨A', ⟨hA', hal⟩, rfl⟩
      exact ⟨hA_eq ▸ Finset.mem_image_of_mem _ hA', hal⟩
    · rintro ⟨hA, hal⟩
      rw [← hA_eq, Finset.mem_image] at hA
      rcases hA with ⟨A', hA', rfl⟩
      exact ⟨A', ⟨hA', hal⟩, rfl⟩

/-! ### Soundness of `checkStrat` -> `o0Win` -/

lemma o0Win_mono {u0 : V11} {M : Matching6 u0} :
    ∀ {k1 k2 : ℕ}, k1 ≤ k2 → ∀ {red : Bool} {FO BO : Finset E11},
      o0Win M k1 red FO BO → o0Win M k2 red FO BO := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 _ red FO BO h
    cases k2 with
    | zero => exact h
    | succ k2 =>
      cases red with
      | false => rw [o0Win]; exact Or.inl h
      | true => rw [o0Win]; exact Or.inl h
  | succ k1 ih =>
    intro k2 hle red FO BO h
    obtain ⟨k2', rfl⟩ : ∃ k2', k2 = k2' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hle' : k1 ≤ k2' := by omega
    cases red with
    | false =>
      rw [o0Win] at h ⊢
      rcases h with h0 | ⟨e, he, hnext⟩
      · exact Or.inl h0
      · exact Or.inr ⟨e, he, ih hle' hnext⟩
    | true =>
      rw [o0Win] at h ⊢
      rcases h with h0 | ⟨hpass, hstep⟩
      · exact Or.inl h0
      · exact Or.inr ⟨ih hle' hpass, fun e he => ih hle' (hstep e he)⟩

lemma o0Win_of_checkStrat (φ : O0Emb) (mIdx : Fin 15) :
    ∀ (fuel : Nat) (red : Bool) (FO BO : Finset E11) (st : Strat),
      FO ⊆ cliqueEdges O0 → BO ⊆ cliqueEdges O0 → Disjoint FO BO →
      checkStrat fuel (φ.mask (cliqueEdges O0 \ (FO ∪ BO))) (φ.mask BO) mIdx red st = true →
      o0Win (φ.matching mIdx) (fuel + 1) red FO BO := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [checkStrat] at h
  | succ fuel ih =>
    intro red FO BO st hFO hBO hdisj hchk
    set RO := cliqueEdges O0 \ (FO ∪ BO)
    -- Helper: if k < 21, bitAt ro k = false, bitAt bo k = false, then φ.edge ⟨k, _⟩ ∈ FO
    have hmem_FO : ∀ (k : Nat) (hk : k < 21),
        bitAt (φ.mask RO) k = false → bitAt (φ.mask BO) k = false → φ.edge ⟨k, hk⟩ ∈ FO := by
      intro k hk hro hbo
      rw [φ.bitAt_mask RO ⟨k, hk⟩, decide_eq_false_iff_not] at hro
      rw [φ.bitAt_mask BO ⟨k, hk⟩, decide_eq_false_iff_not] at hbo
      by_contra hnotF
      exact hro (Finset.mem_sdiff.mpr ⟨φ.edge_mem_O0 _, fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hnotF h1
        · exact hbo h2⟩)
    -- Helper: RO after Red erases e ∈ FO is insert e RO
    have hRO_erase : ∀ {e : E11}, e ∈ FO →
        cliqueEdges O0 \ (FO.erase e ∪ BO) = insert e RO := by
      intro e heF
      have heO : e ∈ cliqueEdges O0 := hFO heF
      have henotB : e ∉ BO := Finset.disjoint_left.mp hdisj heF
      ext x
      simp only [RO, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
      by_cases hxe : x = e
      · subst hxe; simp [heO, henotB]
      · simp [hxe]
    -- Helper: RO unchanged when Blue takes e ∈ FO (FO.erase e, insert e BO)
    have hRO_blue : ∀ {e : E11}, e ∈ FO →
        cliqueEdges O0 \ (FO.erase e ∪ insert e BO) = RO := by
      intro e heF
      ext x
      simp only [RO, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
      by_cases hxe : x = e
      · subst hxe; simp [heF]
      · simp [hxe]
    -- Helper: mpRtOk implies o0Win M 0 true FO BO
    have hrt_win : ∀ (FO' BO' : Finset E11),
        FO' ⊆ cliqueEdges O0 → BO' ⊆ cliqueEdges O0 → Disjoint FO' BO' →
        mpRtOk (φ.mask (cliqueEdges O0 \ (FO' ∪ BO'))) (φ.mask BO') mIdx = true →
        o0Win (φ.matching mIdx) 0 true FO' BO' := by
      intro FO' BO' hFO' hBO' hdisj' hrt
      have ⟨h0, h1⟩ := mpRtOk_sound hrt
      rw [o0Win]
      refine ⟨?_, ?_⟩
      · rw [← mpMask_eq_mixedPot φ FO' BO' hFO' hBO' hdisj' mIdx]; exact h0
      · intro _ e heF'
        rcases φ.edge_surj (hFO' heF') with ⟨k, rfl⟩
        have henotB' : φ.edge k ∉ BO' := Finset.disjoint_left.mp hdisj' heF'
        have henotRO' : φ.edge k ∉ cliqueEdges O0 \ (FO' ∪ BO') := by
          intro h; exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ heF')
        have hbitR : bitAt (φ.mask (cliqueEdges O0 \ (FO' ∪ BO'))) k.val = false := by
          rw [φ.bitAt_mask, decide_eq_false_iff_not]; exact henotRO'
        have hbitB : bitAt (φ.mask BO') k.val = false := by
          rw [φ.bitAt_mask, decide_eq_false_iff_not]; exact henotB'
        have hRO'_er : cliqueEdges O0 \ (FO'.erase (φ.edge k) ∪ BO') =
            insert (φ.edge k) (cliqueEdges O0 \ (FO' ∪ BO')) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          by_cases hxe : x = φ.edge k
          · subst hxe; simp [φ.edge_mem_O0 k, henotB']
          · simp [hxe]
        rw [← mpMask_eq_mixedPot φ (FO'.erase (φ.edge k)) BO'
              ((Finset.erase_subset _ _).trans hFO') hBO'
              (Disjoint.mono_left (Finset.erase_subset _ _) hdisj') mIdx,
            hRO'_er, φ.mask_insert henotRO']
        exact h1 k.val k.isLt hbitR hbitB
    cases st with
    | leaf =>
      simp only [checkStrat] at hchk
      cases red with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
        apply o0Win_mono (Nat.zero_le _)
        rw [o0Win]
        refine ⟨?_, fun h => absurd h (by decide)⟩
        rw [← mpMask_eq_mixedPot φ FO BO hFO hBO hdisj mIdx]; exact hchk
      | true =>
        simp only [↓reduceIte] at hchk
        exact o0Win_mono (Nat.zero_le _) (hrt_win FO BO hFO hBO hdisj hchk)
    | blue e next =>
      simp only [checkStrat, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hred, he21⟩, hro_e⟩, hbo_e⟩, hnext⟩
      subst hred
      have heF : φ.edge ⟨e, he21⟩ ∈ FO := hmem_FO e he21 hro_e hbo_e
      have henotB : φ.edge ⟨e, he21⟩ ∉ BO := Finset.disjoint_left.mp hdisj heF
      rw [o0Win]
      right
      refine ⟨φ.edge ⟨e, he21⟩, heF, ?_⟩
      have hFO' : FO.erase (φ.edge ⟨e, he21⟩) ⊆ cliqueEdges O0 := (Finset.erase_subset _ _).trans hFO
      have hBO' : insert (φ.edge ⟨e, he21⟩) BO ⊆ cliqueEdges O0 :=
        Finset.insert_subset (φ.edge_mem_O0 _) hBO
      have hdisj' : Disjoint (FO.erase (φ.edge ⟨e, he21⟩)) (insert (φ.edge ⟨e, he21⟩) BO) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨Finset.notMem_erase _ _, Disjoint.mono_left (Finset.erase_subset _ _) hdisj⟩
      apply ih true (FO.erase (φ.edge ⟨e, he21⟩)) (insert (φ.edge ⟨e, he21⟩) BO) next hFO' hBO' hdisj'
      rw [hRO_blue heF, φ.mask_insert henotB]
      exact hnext
    | red pass defE ovs =>
      simp only [checkStrat, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨hred, hpass_chk⟩, hov_chk⟩
      subst hred
      rw [o0Win]
      right
      refine ⟨ih false FO BO pass hFO hBO hdisj hpass_chk, ?_⟩
      intro e heF
      rcases φ.edge_surj (hFO heF) with ⟨r, rfl⟩
      have hrnotB : φ.edge r ∉ BO := Finset.disjoint_left.mp hdisj heF
      have hrnotRO : φ.edge r ∉ RO := by
        intro h; exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ heF)
      have hbitR : bitAt (φ.mask RO) r.val = false := by
        rw [φ.bitAt_mask, decide_eq_false_iff_not]; exact hrnotRO
      have hbitB : bitAt (φ.mask BO) r.val = false := by
        rw [φ.bitAt_mask, decide_eq_false_iff_not]; exact hrnotB
      have hstep := allFreeIdxLoop_sound (φ.mask RO) (φ.mask BO) _ 21 hov_chk r.val r.isLt hbitR hbitB
      have hFO' : FO.erase (φ.edge r) ⊆ cliqueEdges O0 := (Finset.erase_subset _ _).trans hFO
      have hdisj' : Disjoint (FO.erase (φ.edge r)) BO := Disjoint.mono_left (Finset.erase_subset _ _) hdisj
      cases hlu : lookupStrat r.val ovs with
      | some s =>
        rw [hlu] at hstep
        apply ih false (FO.erase (φ.edge r)) BO s hFO' hBO hdisj'
        rw [hRO_erase heF, φ.mask_insert hrnotRO]
        exact hstep
      | none =>
        rw [hlu] at hstep
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq] at hstep
        rcases hstep with ⟨⟨⟨⟨hdef21, hne_dr⟩, hro_d⟩, hbo_d⟩, hrt_d⟩
        have hdF : φ.edge ⟨defE, hdef21⟩ ∈ FO := hmem_FO defE hdef21 hro_d hbo_d
        have hne_ed : φ.edge ⟨defE, hdef21⟩ ≠ φ.edge r := fun h => hne_dr (congrArg Fin.val (φ.edge_inj h))
        have hdF' : φ.edge ⟨defE, hdef21⟩ ∈ FO.erase (φ.edge r) := Finset.mem_erase.mpr ⟨hne_ed, hdF⟩
        have hdnotB : φ.edge ⟨defE, hdef21⟩ ∉ BO := Finset.disjoint_left.mp hdisj hdF
        rw [o0Win]
        right
        refine ⟨φ.edge ⟨defE, hdef21⟩, hdF', ?_⟩
        apply o0Win_mono (Nat.zero_le fuel)
        have hFO'' : (FO.erase (φ.edge r)).erase (φ.edge ⟨defE, hdef21⟩) ⊆ cliqueEdges O0 :=
          (Finset.erase_subset _ _).trans hFO'
        have hBO'' : insert (φ.edge ⟨defE, hdef21⟩) BO ⊆ cliqueEdges O0 :=
          Finset.insert_subset (φ.edge_mem_O0 _) hBO
        have hdisj'' : Disjoint ((FO.erase (φ.edge r)).erase (φ.edge ⟨defE, hdef21⟩))
            (insert (φ.edge ⟨defE, hdef21⟩) BO) := by
          rw [Finset.disjoint_insert_right]
          exact ⟨Finset.notMem_erase _ _, Disjoint.mono_left (Finset.erase_subset _ _) hdisj'⟩
        apply hrt_win _ _ hFO'' hBO'' hdisj''
        have hRO'' : cliqueEdges O0 \ ((FO.erase (φ.edge r)).erase (φ.edge ⟨defE, hdef21⟩) ∪
            insert (φ.edge ⟨defE, hdef21⟩) BO) = insert (φ.edge r) RO := by
          ext x
          simp only [RO, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          by_cases hxr : x = φ.edge r
          · subst hxr; simp [φ.edge_mem_O0 r, hrnotB, hne_ed.symm]
          · by_cases hxd : x = φ.edge ⟨defE, hdef21⟩
            · subst hxd; simp [hdF, hxr]
            · simp [hxr, hxd]
        rw [hRO'', φ.mask_insert hrnotRO, φ.mask_insert hdnotB]
        exact hrt_d

/-! ### Stage 2c: `S_{d0} × S_{6 - d0}` Orbit-Stabilizer Completeness & Permuted `O0Emb` -/

structure P6 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  deriving DecidableEq

def P6.code (p : P6) : Nat :=
  ((((p.a0 * 6 + p.a1) * 6 + p.a2) * 6 + p.a3) * 6 + p.a4) * 6 + p.a5

def P6.get (p : P6) (i : Fin 6) : Nat :=
  match i.val with
  | 0 => p.a0
  | 1 => p.a1
  | 2 => p.a2
  | 3 => p.a3
  | 4 => p.a4
  | _ => p.a5

def P6.isValid (p : P6) : Bool :=
  p.a0 < 6 && p.a1 < 6 && p.a2 < 6 && p.a3 < 6 && p.a4 < 6 && p.a5 < 6 &&
  checkListNodupNat [p.a0, p.a1, p.a2, p.a3, p.a4, p.a5]

def P6.isBlock (d0 : Nat) (p : P6) : Bool :=
  p.isValid &&
  (decide (0 < d0) == decide (p.a0 < d0)) &&
  (decide (1 < d0) == decide (p.a1 < d0)) &&
  (decide (2 < d0) == decide (p.a2 < d0)) &&
  (decide (3 < d0) == decide (p.a3 < d0)) &&
  (decide (4 < d0) == decide (p.a4 < d0)) &&
  (decide (5 < d0) == decide (p.a5 < d0))

def edgePow6 : Nat → Nat → Nat
  | 0, 1 | 1, 0 => 1
  | 0, 2 | 2, 0 => 2
  | 0, 3 | 3, 0 => 4
  | 0, 4 | 4, 0 => 8
  | 0, 5 | 5, 0 => 16
  | 1, 2 | 2, 1 => 32
  | 1, 3 | 3, 1 => 64
  | 1, 4 | 4, 1 => 128
  | 1, 5 | 5, 1 => 256
  | 2, 3 | 3, 2 => 512
  | 2, 4 | 4, 2 => 1024
  | 2, 5 | 5, 2 => 2048
  | 3, 4 | 4, 3 => 4096
  | 3, 5 | 5, 3 => 8192
  | _, _ => 16384

def edgeIdx6 : Fin 6 → Fin 6 → Fin 15
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨0, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨0, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨0, _⟩ => ⟨3, by omega⟩
  | ⟨0, _⟩, ⟨5, _⟩ | ⟨5, _⟩, ⟨0, _⟩ => ⟨4, by omega⟩
  | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => ⟨5, by omega⟩
  | ⟨1, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨1, _⟩ => ⟨6, by omega⟩
  | ⟨1, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨1, _⟩ => ⟨7, by omega⟩
  | ⟨1, _⟩, ⟨5, _⟩ | ⟨5, _⟩, ⟨1, _⟩ => ⟨8, by omega⟩
  | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => ⟨9, by omega⟩
  | ⟨2, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨2, _⟩ => ⟨10, by omega⟩
  | ⟨2, _⟩, ⟨5, _⟩ | ⟨5, _⟩, ⟨2, _⟩ => ⟨11, by omega⟩
  | ⟨3, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨3, _⟩ => ⟨12, by omega⟩
  | ⟨3, _⟩, ⟨5, _⟩ | ⟨5, _⟩, ⟨3, _⟩ => ⟨13, by omega⟩
  | _, _ => ⟨14, by omega⟩

lemma edgePow6_eq (a b : Fin 6) (hab : a ≠ b) :
    edgePow6 a.val b.val = 2 ^ (edgeIdx6 a b).val := by
  revert a b hab; decide

def applyP6 (p : P6) (m : Nat) : Nat :=
  (if m % 2 == 1 then edgePow6 p.a0 p.a1 else 0) +
  (if (m / 2) % 2 == 1 then edgePow6 p.a0 p.a2 else 0) +
  (if (m / 4) % 2 == 1 then edgePow6 p.a0 p.a3 else 0) +
  (if (m / 8) % 2 == 1 then edgePow6 p.a0 p.a4 else 0) +
  (if (m / 16) % 2 == 1 then edgePow6 p.a0 p.a5 else 0) +
  (if (m / 32) % 2 == 1 then edgePow6 p.a1 p.a2 else 0) +
  (if (m / 64) % 2 == 1 then edgePow6 p.a1 p.a3 else 0) +
  (if (m / 128) % 2 == 1 then edgePow6 p.a1 p.a4 else 0) +
  (if (m / 256) % 2 == 1 then edgePow6 p.a1 p.a5 else 0) +
  (if (m / 512) % 2 == 1 then edgePow6 p.a2 p.a3 else 0) +
  (if (m / 1024) % 2 == 1 then edgePow6 p.a2 p.a4 else 0) +
  (if (m / 2048) % 2 == 1 then edgePow6 p.a2 p.a5 else 0) +
  (if (m / 4096) % 2 == 1 then edgePow6 p.a3 p.a4 else 0) +
  (if (m / 8192) % 2 == 1 then edgePow6 p.a3 p.a5 else 0) +
  (if (m / 16384) % 2 == 1 then edgePow6 p.a4 p.a5 else 0)

def popcount15 (m : Nat) : Nat :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2) + ((m / 16) % 2) +
  ((m / 32) % 2) + ((m / 64) % 2) + ((m / 128) % 2) + ((m / 256) % 2) + ((m / 512) % 2) +
  ((m / 1024) % 2) + ((m / 2048) % 2) + ((m / 4096) % 2) + ((m / 8192) % 2) + ((m / 16384) % 2)

def e6Pair (k : Fin 15) : Fin 6 × Fin 6 :=
  match k.val with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (1, 4) | 8 => (1, 5)
  | 9 => (2, 3) | 10 => (2, 4) | 11 => (2, 5)
  | 12 => (3, 4) | 13 => (3, 5) | _ => (4, 5)

lemma e6Pair_ne (k : Fin 15) : (e6Pair k).1 ≠ (e6Pair k).2 := by
  fin_cases k <;> decide

lemma e6Pair_cast (k : Fin 15) :
    e7Pair ⟨k.val, by omega⟩ = ((e6Pair k).1.castSucc, (e6Pair k).2.castSucc) := by
  fin_cases k <;> rfl

lemma edgeIdx6_e6Pair (k : Fin 15) : edgeIdx6 (e6Pair k).1 (e6Pair k).2 = k := by
  fin_cases k <;> rfl

lemma edgeIdx6_symm (a b : Fin 6) : edgeIdx6 a b = edgeIdx6 b a := by
  revert a b; decide

lemma e6Pair_edgeIdx6 (a b : Fin 6) (hab : a ≠ b) :
    ((e6Pair (edgeIdx6 a b)).1 = a ∧ (e6Pair (edgeIdx6 a b)).2 = b) ∨
    ((e6Pair (edgeIdx6 a b)).1 = b ∧ (e6Pair (edgeIdx6 a b)).2 = a) := by
  revert a b hab; decide

lemma edgeIdx6_eq_iff (a b c d : Fin 6) (hab : a ≠ b) (hcd : c ≠ d) :
    edgeIdx6 a b = edgeIdx6 c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have h1 := e6Pair_edgeIdx6 a b hab
    have h2 := e6Pair_edgeIdx6 c d hcd
    rw [h] at h1
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact Or.inl ⟨ha.symm.trans hc, hb.symm.trans hd⟩
    · exact Or.inr ⟨ha.symm.trans hc, hb.symm.trans hd⟩
    · exact Or.inr ⟨hb.symm.trans hd, ha.symm.trans hc⟩
    · exact Or.inl ⟨hb.symm.trans hd, ha.symm.trans hc⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact edgeIdx6_symm a b

def permEdge (σ : Equiv.Perm (Fin 6)) (k : Fin 15) : Fin 15 :=
  edgeIdx6 (σ (e6Pair k).1) (σ (e6Pair k).2)

lemma permEdge_inj (σ : Equiv.Perm (Fin 6)) : Function.Injective (permEdge σ) := by
  intro k1 k2 h
  unfold permEdge at h
  have h1 := e6Pair_ne k1
  have h2 := e6Pair_ne k2
  rw [edgeIdx6_eq_iff _ _ _ _ (σ.injective.ne h1) (σ.injective.ne h2)] at h
  have heq : edgeIdx6 (e6Pair k1).1 (e6Pair k1).2 = edgeIdx6 (e6Pair k2).1 (e6Pair k2).2 := by
    rw [edgeIdx6_eq_iff _ _ _ _ h1 h2]
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨σ.injective ha, σ.injective hb⟩
    · exact Or.inr ⟨σ.injective ha, σ.injective hb⟩
  rwa [edgeIdx6_e6Pair, edgeIdx6_e6Pair] at heq

noncomputable def permEdgeEquiv (σ : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 15) :=
  Equiv.ofBijective (permEdge σ) ((Finite.injective_iff_bijective).mp (permEdge_inj σ))

lemma permEdge_one (k : Fin 15) : permEdge 1 k = k := by
  simp [permEdge, edgeIdx6_e6Pair]

lemma permEdge_mul (σ τ : Equiv.Perm (Fin 6)) (k : Fin 15) :
    permEdge (σ * τ) k = permEdge σ (permEdge τ k) := by
  unfold permEdge
  have hne : τ (e6Pair k).1 ≠ τ (e6Pair k).2 := τ.injective.ne (e6Pair_ne k)
  rcases e6Pair_edgeIdx6 (τ (e6Pair k).1) (τ (e6Pair k).2) hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2]
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2, edgeIdx6_symm]

def applyPerm15 (σ : Equiv.Perm (Fin 6)) (m : Nat) : Nat :=
  ∑ k : Fin 15, if bitAt m k.val then 2 ^ (permEdge σ k).val else 0

lemma applyPerm15_eq_sum_inv (σ : Equiv.Perm (Fin 6)) (m : Nat) :
    applyPerm15 σ m = ∑ j : Fin 15, if bitAt m ((permEdgeEquiv σ).symm j).val then 2 ^ j.val else 0 := by
  unfold applyPerm15
  exact Fintype.sum_equiv (permEdgeEquiv σ) _ _ (fun k => by simp [permEdgeEquiv])

lemma bitAt_applyPerm15 (σ : Equiv.Perm (Fin 6)) (m : Nat) (j : Fin 15) :
    bitAt (applyPerm15 σ m) j.val = bitAt m ((permEdgeEquiv σ).symm j).val := by
  rw [applyPerm15_eq_sum_inv]
  have := bitAt_sum_fin (fun i : Fin 15 => bitAt m ((permEdgeEquiv σ).symm i).val = true) j
  simpa using this

lemma bitAt_applyPerm15_fwd (σ : Equiv.Perm (Fin 6)) (m : Nat) (k : Fin 15) :
    bitAt (applyPerm15 σ m) (permEdge σ k).val = bitAt m k.val := by
  have h := bitAt_applyPerm15 σ m (permEdge σ k)
  have hinv : (permEdgeEquiv σ).symm (permEdge σ k) = k :=
    (permEdgeEquiv σ).symm_apply_apply k
  rwa [hinv] at h

lemma applyPerm15_lt (σ : Equiv.Perm (Fin 6)) (m : Nat) : applyPerm15 σ m < 32768 := by
  rw [applyPerm15_eq_sum_inv]
  calc ∑ j : Fin 15, (if bitAt m ((permEdgeEquiv σ).symm j).val = true then 2 ^ j.val else 0)
      ≤ ∑ j : Fin 15, 2 ^ j.val := by apply Finset.sum_le_sum; intro j _; split_ifs <;> simp
    _ < 32768 := by decide

lemma nat_eq_sum_bits15 {m : Nat} (hm : m < 32768) :
    m = ∑ k : Fin 15, if bitAt m k.val then 2 ^ k.val else 0 := by
  have hgen : ∀ n x, x < 2 ^ n → x = ∑ k : Fin n, if bitAt x k.val then 2 ^ k.val else 0 := by
    intro n
    induction n with
    | zero => intro x hx; simp at hx ⊢; omega
    | succ n ih =>
      intro x hx
      rw [Fin.sum_univ_castSucc]
      have hdiv : x / 2 ^ n < 2 := by
        rw [pow_succ] at hx; exact Nat.div_lt_of_lt_mul (by omega)
      have hrem : x % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
      have hsame : ∀ k : Fin n, bitAt x k.val = bitAt (x % 2 ^ n) k.val := by
        intro k
        unfold bitAt
        have hle : k.val + 1 ≤ n := k.isLt
        have hdvd : 2 ^ (k.val + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 hle
        rcases hdvd with ⟨q, hq⟩
        have hpos : 0 < 2 ^ k.val := by positivity
        conv_lhs => rw [← Nat.div_add_mod x (2 ^ n), hq, pow_succ]
        have hre : 2 ^ k.val * 2 * q * (x / (2 ^ k.val * 2 * q)) + x % (2 ^ k.val * 2 * q) =
            x % (2 ^ k.val * 2 * q) + 2 ^ k.val * (2 * (q * (x / (2 ^ k.val * 2 * q)))) := by ring
        rw [hre, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left, ← pow_succ, ← hq]
      have hsum_low : (∑ k : Fin n, if bitAt x k.val = true then 2 ^ k.val else 0) = x % 2 ^ n := by
        have := ih (x % 2 ^ n) hrem
        rw [this]
        apply Finset.sum_congr rfl; intro k _; rw [hsame k]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [hsum_low]
      unfold bitAt
      have hmod : (x / 2 ^ n) % 2 = x / 2 ^ n := Nat.mod_eq_of_lt hdiv
      rw [hmod]
      have hsplit := Nat.div_add_mod x (2 ^ n)
      by_cases h1 : x / 2 ^ n = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte]; rw [h1, mul_one] at hsplit; omega
      · have h0 : x / 2 ^ n = 0 := by omega
        simp only [h0, Nat.zero_ne_one, beq_iff_eq, ↓reduceIte, add_zero]; rw [h0, mul_zero, zero_add] at hsplit; omega
  exact hgen 15 m hm

lemma applyPerm15_one {m : Nat} (hm : m < 32768) : applyPerm15 1 m = m := by
  unfold applyPerm15
  simp_rw [permEdge_one]
  exact (nat_eq_sum_bits15 hm).symm

lemma applyPerm15_mul (σ τ : Equiv.Perm (Fin 6)) (m : Nat) :
    applyPerm15 (σ * τ) m = applyPerm15 σ (applyPerm15 τ m) := by
  show (∑ k : Fin 15, if bitAt m k.val then 2 ^ (permEdge (σ * τ) k).val else 0) =
       (∑ j : Fin 15, if bitAt (applyPerm15 τ m) j.val then 2 ^ (permEdge σ j).val else 0)
  exact Fintype.sum_equiv (permEdgeEquiv τ) _ _ (fun k => by
    simp only [permEdgeEquiv, Equiv.ofBijective_apply, permEdge_mul, bitAt_applyPerm15_fwd])

lemma popcount15_eq_sum (m : Nat) :
    popcount15 m = ∑ k : Fin 15, if bitAt m k.val then 1 else 0 := by
  have hb : ∀ k : Fin 15, (m / 2 ^ k.val) % 2 = if bitAt m k.val then 1 else 0 := by
    intro k; unfold bitAt
    have hlt : (m / 2 ^ k.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h1 : (m / 2 ^ k.val) % 2 = 1
    · simp [h1]
    · simp [h1]; omega
  have h15 : (∑ k : Fin 15, if bitAt m k.val then 1 else 0) =
      (if bitAt m 0 then 1 else 0) + (if bitAt m 1 then 1 else 0) + (if bitAt m 2 then 1 else 0) +
      (if bitAt m 3 then 1 else 0) + (if bitAt m 4 then 1 else 0) + (if bitAt m 5 then 1 else 0) +
      (if bitAt m 6 then 1 else 0) + (if bitAt m 7 then 1 else 0) + (if bitAt m 8 then 1 else 0) +
      (if bitAt m 9 then 1 else 0) + (if bitAt m 10 then 1 else 0) + (if bitAt m 11 then 1 else 0) +
      (if bitAt m 12 then 1 else 0) + (if bitAt m 13 then 1 else 0) + (if bitAt m 14 then 1 else 0) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ, add_assoc]; rfl
  rw [h15]
  have hb' : ∀ k : Nat, (m / 2 ^ k) % 2 = if bitAt m k then 1 else 0 := by
    intro k; unfold bitAt
    have hlt : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h1 : (m / 2 ^ k) % 2 = 1
    · simp [h1]
    · simp [h1]; omega
  have h0 : m % 2 = if bitAt m 0 then 1 else 0 := by simpa using hb' 0
  unfold popcount15
  change (m % 2) + ((m / 2 ^ 1) % 2) + ((m / 2 ^ 2) % 2) + ((m / 2 ^ 3) % 2) + ((m / 2 ^ 4) % 2) +
    ((m / 2 ^ 5) % 2) + ((m / 2 ^ 6) % 2) + ((m / 2 ^ 7) % 2) + ((m / 2 ^ 8) % 2) + ((m / 2 ^ 9) % 2) +
    ((m / 2 ^ 10) % 2) + ((m / 2 ^ 11) % 2) + ((m / 2 ^ 12) % 2) + ((m / 2 ^ 13) % 2) + ((m / 2 ^ 14) % 2) = _
  rw [h0, hb' 1, hb' 2, hb' 3, hb' 4, hb' 5, hb' 6, hb' 7, hb' 8, hb' 9, hb' 10, hb' 11, hb' 12, hb' 13, hb' 14]

lemma popcount15_applyPerm15 (σ : Equiv.Perm (Fin 6)) (m : Nat) :
    popcount15 (applyPerm15 σ m) = popcount15 m := by
  rw [popcount15_eq_sum, popcount15_eq_sum]
  symm
  exact Fintype.sum_equiv (permEdgeEquiv σ) _ _ (fun k => by
    simp only [permEdgeEquiv, Equiv.ofBijective_apply, bitAt_applyPerm15_fwd])

noncomputable def P6.toPerm (p : P6) (h : p.isValid = true) : Equiv.Perm (Fin 6) := by
  have hlt : ∀ i : Fin 6, p.get i < 6 := by
    unfold P6.isValid at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro ⟨v, hv⟩; interval_cases v
    · exact h.1.1.1.1.1.1
    · exact h.1.1.1.1.1.2
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
  have hinj : Function.Injective (fun i : Fin 6 => (⟨p.get i, hlt i⟩ : Fin 6)) := by
    unfold P6.isValid at h
    simp only [Bool.and_eq_true] at h
    have hnd := nodup_of_checkListNodupNat _ h.2
    let l : List Nat := [p.a0, p.a1, p.a2, p.a3, p.a4, p.a5]
    have hget : ∀ i : Fin 6, l[i.val]'(by simp [l]) = p.get i := by
      intro i; fin_cases i <;> rfl
    intro i j hij
    have hv : l[i.val]'(by simp [l]) = l[j.val]'(by simp [l]) := by
      rw [hget i, hget j]; exact congrArg Fin.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hv)
  exact Equiv.ofBijective (fun i : Fin 6 => ⟨p.get i, hlt i⟩)
    ((Finite.injective_iff_bijective).mp hinj)

lemma P6.toPerm_val (p : P6) (h : p.isValid = true) (i : Fin 6) :
    (p.toPerm h i).val = p.get i := rfl

lemma P6.toPerm_inj {p q : P6} (hp : p.isValid = true) (hq : q.isValid = true)
    (heq : p.toPerm hp = q.toPerm hq) : p = q := by
  have hget : ∀ i : Fin 6, p.get i = q.get i := fun i => by
    have := congrArg (fun (f : Equiv.Perm (Fin 6)) => (f i).val) heq
    simpa [P6.toPerm_val] using this
  have h0 := hget 0; have h1 := hget 1; have h2 := hget 2
  have h3 := hget 3; have h4 := hget 4; have h5 := hget 5
  cases p; cases q; simp [P6.get] at h0 h1 h2 h3 h4 h5
  subst h0 h1 h2 h3 h4 h5; rfl

lemma applyP6_eq_applyPerm15 (p : P6) (h : p.isValid = true) (m : Nat) :
    applyP6 p m = applyPerm15 (p.toPerm h) m := by
  unfold applyPerm15
  have h15 : (∑ k : Fin 15, if bitAt m k.val then 2 ^ (permEdge (p.toPerm h) k).val else 0) =
      (if bitAt m 0 then 2 ^ (permEdge (p.toPerm h) 0).val else 0) +
      (if bitAt m 1 then 2 ^ (permEdge (p.toPerm h) 1).val else 0) +
      (if bitAt m 2 then 2 ^ (permEdge (p.toPerm h) 2).val else 0) +
      (if bitAt m 3 then 2 ^ (permEdge (p.toPerm h) 3).val else 0) +
      (if bitAt m 4 then 2 ^ (permEdge (p.toPerm h) 4).val else 0) +
      (if bitAt m 5 then 2 ^ (permEdge (p.toPerm h) 5).val else 0) +
      (if bitAt m 6 then 2 ^ (permEdge (p.toPerm h) 6).val else 0) +
      (if bitAt m 7 then 2 ^ (permEdge (p.toPerm h) 7).val else 0) +
      (if bitAt m 8 then 2 ^ (permEdge (p.toPerm h) 8).val else 0) +
      (if bitAt m 9 then 2 ^ (permEdge (p.toPerm h) 9).val else 0) +
      (if bitAt m 10 then 2 ^ (permEdge (p.toPerm h) 10).val else 0) +
      (if bitAt m 11 then 2 ^ (permEdge (p.toPerm h) 11).val else 0) +
      (if bitAt m 12 then 2 ^ (permEdge (p.toPerm h) 12).val else 0) +
      (if bitAt m 13 then 2 ^ (permEdge (p.toPerm h) 13).val else 0) +
      (if bitAt m 14 then 2 ^ (permEdge (p.toPerm h) 14).val else 0) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ, add_assoc]; rfl
  rw [h15]
  have hp : ∀ k : Fin 15,
      2 ^ (permEdge (p.toPerm h) k).val = edgePow6 (p.get (e6Pair k).1) (p.get (e6Pair k).2) := by
    intro k
    unfold permEdge
    rw [← edgePow6_eq _ _ ((p.toPerm h).injective.ne (e6Pair_ne k)), P6.toPerm_val, P6.toPerm_val]
  simp_rw [hp]
  unfold applyP6 bitAt e6Pair P6.get
  simp only [pow_zero, Nat.div_one]
  rfl

/-! ### Block Subgroup `blockGroup d0` and Orbit-Stabilizer Completeness -/

def blockGroup (d0 : Nat) : Finset (Equiv.Perm (Fin 6)) :=
  Finset.univ.filter (fun σ => ∀ i : Fin 6, i.val < d0 ↔ (σ i).val < d0)

lemma blockGroup_one (d0 : Nat) : (1 : Equiv.Perm (Fin 6)) ∈ blockGroup d0 := by
  simp [blockGroup]

lemma blockGroup_mul {d0 : Nat} {σ τ : Equiv.Perm (Fin 6)}
    (hσ : σ ∈ blockGroup d0) (hτ : τ ∈ blockGroup d0) : σ * τ ∈ blockGroup d0 := by
  simp only [blockGroup, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hτ ⊢
  intro i; exact (hτ i).trans (hσ (τ i))

lemma blockGroup_inv {d0 : Nat} {σ : Equiv.Perm (Fin 6)}
    (hσ : σ ∈ blockGroup d0) : σ⁻¹ ∈ blockGroup d0 := by
  simp only [blockGroup, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
  intro i; have := hσ (σ⁻¹ i); simpa using this.symm

lemma P6.toPerm_mem_blockGroup {d0 : Nat} {p : P6} (h : p.isBlock d0 = true) :
    p.toPerm (by unfold P6.isBlock at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1) ∈ blockGroup d0 := by
  unfold P6.isBlock at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at h
  simp only [blockGroup, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  rw [P6.toPerm_val]
  fin_cases i <;> simp [P6.get]
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

lemma blockGroup_card_le (d0 : Nat) (hd : d0 ≤ 6) :
    (blockGroup d0).card ≤ d0.factorial * (6 - d0).factorial := by
  -- Injection blockGroup d0 -> Equiv.Perm (Fin d0) × Equiv.Perm (Fin (6 - d0))
  have hcard_rhs : (Finset.univ : Finset (Equiv.Perm (Fin d0) × Equiv.Perm (Fin (6 - d0)))).card =
      d0.factorial * (6 - d0).factorial := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
        Fintype.card_fin, Fintype.card_fin]
  rw [← hcard_rhs]
  refine Finset.card_le_card_of_injOn (fun σ =>
    if h : σ ∈ blockGroup d0 then
      let hmem := (Finset.mem_filter.mp h).2
      let f1 : Fin d0 → Fin d0 := fun i => ⟨(σ ⟨i.val, by omega⟩).val, (hmem ⟨i.val, by omega⟩).mp i.isLt⟩
      let f2 : Fin (6 - d0) → Fin (6 - d0) := fun i =>
        ⟨(σ ⟨d0 + i.val, by omega⟩).val - d0, by
          have hnotlt : ¬ (⟨d0 + i.val, by omega⟩ : Fin 6).val < d0 := by dsimp only; omega
          have hge : ¬ (σ ⟨d0 + i.val, by omega⟩).val < d0 :=
            mt (hmem ⟨d0 + i.val, by omega⟩).mpr hnotlt
          have hlt := (σ ⟨d0 + i.val, by omega⟩).isLt
          omega⟩
      have hf1 : Function.Injective f1 := by
        intro a b hab
        have hv : (σ ⟨a.val, by omega⟩).val = (σ ⟨b.val, by omega⟩).val := by
          simpa [f1] using congrArg Fin.val hab
        have hfin : (⟨a.val, by omega⟩ : Fin 6) = ⟨b.val, by omega⟩ := σ.injective (Fin.ext hv)
        have hveq : a.val = b.val := by simpa using congrArg Fin.val hfin
        exact Fin.ext hveq
      have hf2 : Function.Injective f2 := by
        intro a b hab
        have hnotlta : ¬ (⟨d0 + a.val, by omega⟩ : Fin 6).val < d0 := by dsimp only; omega
        have hnotltb : ¬ (⟨d0 + b.val, by omega⟩ : Fin 6).val < d0 := by dsimp only; omega
        have hgea : ¬ (σ ⟨d0 + a.val, by omega⟩).val < d0 := mt (hmem ⟨d0 + a.val, by omega⟩).mpr hnotlta
        have hgeb : ¬ (σ ⟨d0 + b.val, by omega⟩).val < d0 := mt (hmem ⟨d0 + b.val, by omega⟩).mpr hnotltb
        have hv : (σ ⟨d0 + a.val, by omega⟩).val - d0 = (σ ⟨d0 + b.val, by omega⟩).val - d0 := congrArg Fin.val hab
        have hv' : (σ ⟨d0 + a.val, by omega⟩).val = (σ ⟨d0 + b.val, by omega⟩).val := by omega
        have hfin : (⟨d0 + a.val, by omega⟩ : Fin 6) = ⟨d0 + b.val, by omega⟩ := σ.injective (Fin.ext hv')
        have hveq : d0 + a.val = d0 + b.val := congrArg Fin.val hfin
        exact Fin.ext (by omega)
      (Equiv.ofBijective f1 ((Finite.injective_iff_bijective).mp hf1),
       Equiv.ofBijective f2 ((Finite.injective_iff_bijective).mp hf2))
    else (1, 1))
    (fun _ _ => Finset.mem_univ _) ?_
  intro σ hσ τ hτ heq
  simp only [Finset.mem_coe] at hσ hτ
  simp only [hσ, hτ, ↓reduceDIte, Prod.mk.injEq] at heq
  ext i
  by_cases hi : i.val < d0
  · have h1 := congrArg (fun (e : Equiv.Perm (Fin d0)) => (e ⟨i.val, hi⟩).val) heq.1
    simpa [Equiv.ofBijective_apply] using h1
  · have h2 := congrArg (fun (e : Equiv.Perm (Fin (6 - d0))) => (e ⟨i.val - d0, by omega⟩).val) heq.2
    simp only [Equiv.ofBijective_apply] at h2
    have hadd : d0 + (i.val - d0) = i.val := by omega
    have hgeσ : ¬ (σ i).val < d0 := mt ((Finset.mem_filter.mp hσ).2 i).mpr hi
    have hgeτ : ¬ (τ i).val < d0 := mt ((Finset.mem_filter.mp hτ).2 i).mpr hi
    have hfin : (⟨d0 + (i.val - d0), by omega⟩ : Fin 6) = i := Fin.ext hadd
    rw [hfin] at h2
    omega

/-! ### Fast Sorted-Dedup Orbit Evaluator -/

def insertSortedDedup (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSortedDedup x ys

def mergeSortedDedupAux : Nat → List Nat → List Nat → List Nat
  | 0, as, bs => as ++ bs
  | _ + 1, [], bs => bs
  | _ + 1, as, [] => as
  | fuel + 1, a :: as, b :: bs =>
    if a < b then a :: mergeSortedDedupAux fuel as (b :: bs)
    else if a == b then a :: mergeSortedDedupAux fuel as bs
    else b :: mergeSortedDedupAux fuel (a :: as) bs

def mergeSortedDedup (as bs : List Nat) : List Nat :=
  mergeSortedDedupAux (as.length + bs.length) as bs

def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlySorted (b :: rest)

def orbitChunk (c : List P6) (r : Nat) : List Nat :=
  c.foldl (fun acc p => insertSortedDedup (applyP6 p r) acc) []

def orbitSorted (chunks : List (List P6)) (r : Nat) : List Nat :=
  chunks.foldl (fun acc c => mergeSortedDedup acc (orbitChunk c r)) []

def orbitMin (chunks : List (List P6)) (r : Nat) : Nat :=
  match orbitSorted chunks r with
  | [] => r
  | x :: _ => x

def orbitCard (chunks : List (List P6)) (r : Nat) : Nat :=
  (orbitSorted chunks r).length

lemma mem_insertSortedDedup (x z : Nat) :
    ∀ l : List Nat, z ∈ insertSortedDedup x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertSortedDedup]
  | y :: ys => by
    unfold insertSortedDedup
    split_ifs with h1 h2
    · simp [List.mem_cons]
    · have hxy : x = y := beq_iff_eq.mp h2
      subst hxy; simp [List.mem_cons]
    · simp only [List.mem_cons, mem_insertSortedDedup x z ys]
      tauto

lemma sorted_insertSortedDedup (x : Nat) :
    ∀ l : List Nat, l.Pairwise (· < ·) → (insertSortedDedup x l).Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    rcases List.pairwise_cons.mp h with ⟨hy, hys⟩
    unfold insertSortedDedup
    split_ifs with h1 h2
    · exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hzy
        · exact h1
        · exact lt_trans h1 (hy z hzy), h⟩
    · exact h
    · have hne : x ≠ y := fun heq => h2 (beq_iff_eq.mpr heq)
      have hgt : y < x := by omega
      refine List.pairwise_cons.mpr ⟨?_, sorted_insertSortedDedup x ys hys⟩
      intro z hz
      rcases (mem_insertSortedDedup x z ys).mp hz with rfl | hzy
      · exact hgt
      · exact hy z hzy

lemma mem_mergeSortedDedupAux (z : Nat) :
    ∀ (fuel : Nat) (l1 l2 : List Nat),
      z ∈ mergeSortedDedupAux fuel l1 l2 ↔ z ∈ l1 ∨ z ∈ l2
  | 0, l1, l2 => by simp [mergeSortedDedupAux, List.mem_append]
  | _ + 1, [], l2 => by simp [mergeSortedDedupAux]
  | _ + 1, a :: as, [] => by simp [mergeSortedDedupAux]
  | fuel + 1, a :: as, b :: bs => by
    unfold mergeSortedDedupAux
    split_ifs with h1 h2
    · simp only [List.mem_cons, mem_mergeSortedDedupAux z fuel as (b :: bs)]; tauto
    · have hab : a = b := beq_iff_eq.mp h2
      subst hab; simp only [List.mem_cons, mem_mergeSortedDedupAux z fuel as bs]; tauto
    · simp only [List.mem_cons, mem_mergeSortedDedupAux z fuel (a :: as) bs]; tauto

lemma mem_mergeSortedDedup (z : Nat) (l1 l2 : List Nat) :
    z ∈ mergeSortedDedup l1 l2 ↔ z ∈ l1 ∨ z ∈ l2 :=
  mem_mergeSortedDedupAux z (l1.length + l2.length) l1 l2

lemma sorted_mergeSortedDedupAux :
    ∀ (fuel : Nat) (l1 l2 : List Nat),
      l1.length + l2.length ≤ fuel →
      l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
      (mergeSortedDedupAux fuel l1 l2).Pairwise (· < ·)
  | 0, l1, l2, hlen, _, _ => by
    have h1 : l1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : l2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2; exact List.Pairwise.nil
  | _ + 1, [], l2, _, _, h2 => by simpa [mergeSortedDedupAux] using h2
  | _ + 1, a :: as, [], _, h1, _ => by simpa [mergeSortedDedupAux] using h1
  | fuel + 1, a :: as, b :: bs, hlen, h1, h2 => by
    rcases List.pairwise_cons.mp h1 with ⟨ha, has⟩
    rcases List.pairwise_cons.mp h2 with ⟨hb, hbs⟩
    unfold mergeSortedDedupAux
    split_ifs with hlt heq
    · refine List.pairwise_cons.mpr ⟨?_, sorted_mergeSortedDedupAux fuel as (b :: bs) (by simp at hlen ⊢; omega) has (List.pairwise_cons.mpr ⟨hb, hbs⟩)⟩
      intro z hz
      rcases (mem_mergeSortedDedupAux z fuel as (b :: bs)).mp hz with hza | hzb
      · exact ha z hza
      · rcases List.mem_cons.mp hzb with rfl | hzbs
        · exact hlt
        · exact lt_trans hlt (hb z hzbs)
    · have hab : a = b := beq_iff_eq.mp heq
      subst hab
      refine List.pairwise_cons.mpr ⟨?_, sorted_mergeSortedDedupAux fuel as bs (by simp at hlen ⊢; omega) has hbs⟩
      intro z hz
      rcases (mem_mergeSortedDedupAux z fuel as bs).mp hz with hza | hzb
      · exact ha z hza
      · exact hb z hzb
    · have hba : b < a := by have hne : a ≠ b := fun h => heq (beq_iff_eq.mpr h); omega
      refine List.pairwise_cons.mpr ⟨?_, sorted_mergeSortedDedupAux fuel (a :: as) bs (by simp at hlen ⊢; omega) (List.pairwise_cons.mpr ⟨ha, has⟩) hbs⟩
      intro z hz
      rcases (mem_mergeSortedDedupAux z fuel (a :: as) bs).mp hz with hza | hzb
      · rcases List.mem_cons.mp hza with rfl | hzas
        · exact hba
        · exact lt_trans hba (ha z hzas)
      · exact hb z hzb

lemma sorted_mergeSortedDedup (l1 l2 : List Nat) (h1 : l1.Pairwise (· < ·)) (h2 : l2.Pairwise (· < ·)) :
    (mergeSortedDedup l1 l2).Pairwise (· < ·) :=
  sorted_mergeSortedDedupAux (l1.length + l2.length) l1 l2 le_rfl h1 h2

lemma pairwise_of_isStrictlySorted : ∀ l : List Nat, isStrictlySorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have hrest := pairwise_of_isStrictlySorted (b :: rest) h.2
    rcases List.pairwise_cons.mp hrest with ⟨hb, _⟩
    exact List.pairwise_cons.mpr ⟨fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hzr
      · exact h.1
      · exact lt_trans h.1 (hb z hzr), hrest⟩

lemma mem_orbitChunk (c : List P6) (r z : Nat) :
    z ∈ orbitChunk c r ↔ ∃ p ∈ c, applyP6 p r = z := by
  unfold orbitChunk
  have hgen : ∀ (l : List P6) (acc : List Nat),
      z ∈ l.foldl (fun a p => insertSortedDedup (applyP6 p r) a) acc ↔
      z ∈ acc ∨ ∃ p ∈ l, applyP6 p r = z := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons, ih, mem_insertSortedDedup, List.mem_cons]
      constructor
      · rintro ((rfl | hacc) | ⟨q, hq, rfl⟩)
        · exact Or.inr ⟨p, Or.inl rfl, rfl⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨q, Or.inr hq, rfl⟩
      · rintro (hacc | ⟨q, rfl | hq, rfl⟩)
        · exact Or.inl (Or.inr hacc)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨q, hq, rfl⟩
  simpa using hgen c []

lemma sorted_orbitChunk (c : List P6) (r : Nat) : (orbitChunk c r).Pairwise (· < ·) := by
  unfold orbitChunk
  have hgen : ∀ (l : List P6) (acc : List Nat), acc.Pairwise (· < ·) →
      (l.foldl (fun a p => insertSortedDedup (applyP6 p r) a) acc).Pairwise (· < ·) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons p ps ih => intro acc h; exact ih _ (sorted_insertSortedDedup _ _ h)
  exact hgen c [] List.Pairwise.nil

lemma mem_orbitSorted (chunks : List (List P6)) (r z : Nat) :
    z ∈ orbitSorted chunks r ↔ ∃ c ∈ chunks, ∃ p ∈ c, applyP6 p r = z := by
  unfold orbitSorted
  have hgen : ∀ (cs : List (List P6)) (acc : List Nat),
      z ∈ cs.foldl (fun a c => mergeSortedDedup a (orbitChunk c r)) acc ↔
      z ∈ acc ∨ ∃ c ∈ cs, ∃ p ∈ c, applyP6 p r = z := by
    intro cs
    induction cs with
    | nil => intro acc; simp
    | cons c cs ih =>
      intro acc
      simp only [List.foldl_cons, ih, mem_mergeSortedDedup, mem_orbitChunk, List.mem_cons]
      constructor
      · rintro ((hacc | ⟨p, hp, rfl⟩) | ⟨c', hc', p, hp, rfl⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨c, Or.inl rfl, p, hp, rfl⟩
        · exact Or.inr ⟨c', Or.inr hc', p, hp, rfl⟩
      · rintro (hacc | ⟨c', rfl | hc', p, hp, rfl⟩)
        · exact Or.inl (Or.inl hacc)
        · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
        · exact Or.inr ⟨c', hc', p, hp, rfl⟩
  simpa using hgen chunks []

lemma sorted_orbitSorted (chunks : List (List P6)) (r : Nat) :
    (orbitSorted chunks r).Pairwise (· < ·) := by
  unfold orbitSorted
  have hgen : ∀ (cs : List (List P6)) (acc : List Nat), acc.Pairwise (· < ·) →
      (cs.foldl (fun a c => mergeSortedDedup a (orbitChunk c r)) acc).Pairwise (· < ·) := by
    intro cs
    induction cs with
    | nil => intro acc h; exact h
    | cons c cs ih => intro acc h; exact ih _ (sorted_mergeSortedDedup _ _ h (sorted_orbitChunk c r))
  exact hgen chunks [] List.Pairwise.nil

def chunksStrictlySorted : List (List P6) → Bool
  | [] => true
  | [c] => !c.isEmpty && isStrictlySorted (c.map P6.code)
  | c1 :: c2 :: rest =>
    !c1.isEmpty && isStrictlySorted (c1.map P6.code) &&
    (match c1.getLast?, c2.head? with
     | some x, some y => decide (x.code < y.code)
     | _, _ => false) &&
    chunksStrictlySorted (c2 :: rest)

lemma pairwise_lt_le_last : ∀ (l : List Nat) (x : Nat),
    l.Pairwise (· < ·) → l.getLast? = some x → ∀ z ∈ l, z ≤ x
  | [], _, _, hlast, _, hz => by simp at hz
  | [a], x, _, hlast, z, hz => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    simp only [List.mem_singleton] at hz
    omega
  | a :: b :: rest, x, hpw, hlast, z, hz => by
    have hlast' : (b :: rest).getLast? = some x := by simpa using hlast
    rcases List.pairwise_cons.mp hpw with ⟨ha, hbr⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · have hb_le := pairwise_lt_le_last (b :: rest) x hbr hlast' b List.mem_cons_self
      have hab : z < b := ha b List.mem_cons_self
      omega
    · exact pairwise_lt_le_last (b :: rest) x hbr hlast' z hz'

lemma pairwise_head_le : ∀ (l : List Nat) (y : Nat),
    l.Pairwise (· < ·) → l.head? = some y → ∀ z ∈ l, y ≤ z
  | [], _, _, hhead, _, hz => by simp at hz
  | a :: rest, y, hpw, hhead, z, hz => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rcases List.pairwise_cons.mp hpw with ⟨ha, _⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact le_rfl
    · exact le_of_lt (ha z hz')

lemma pairwise_of_chunksStrictlySorted : ∀ (chunks : List (List P6)),
    chunksStrictlySorted chunks = true →
    (chunks.flatten.map P6.code).Pairwise (· < ·) ∧
    (∀ c0 rest, chunks = c0 :: rest → ∀ y, c0.head? = some y → ∀ z ∈ chunks.flatten.map P6.code, y.code ≤ z)
  | [], _ => ⟨List.Pairwise.nil, fun _ _ h => by cases h⟩
  | [c], h => by
    simp only [chunksStrictlySorted, Bool.and_eq_true] at h
    have hpw := pairwise_of_isStrictlySorted _ h.2
    refine ⟨by simpa using hpw, ?_⟩
    intro c0 rest heq y hy z hz
    cases heq
    have hy' : (c.map P6.code).head? = some y.code := by
      cases c with
      | nil => simp at hy
      | cons a as => simp at hy ⊢; rw [hy]
    exact pairwise_head_le _ _ hpw hy' z (by simpa using hz)
  | c1 :: c2 :: rest, h => by
    simp only [chunksStrictlySorted, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨_, hs1⟩, hbd⟩, hrest⟩
    have hpw1 := pairwise_of_isStrictlySorted _ hs1
    have ⟨hpw2, hhead2⟩ := pairwise_of_chunksStrictlySorted (c2 :: rest) hrest
    cases hlast : c1.getLast? with
    | none => simp [hlast] at hbd
    | some x =>
      cases hhd : c2.head? with
      | none => simp [hlast, hhd] at hbd
      | some y =>
        simp only [hlast, hhd, decide_eq_true_eq] at hbd
        have hlast_map : (c1.map P6.code).getLast? = some x.code := by
          rw [List.getLast?_map, hlast]; rfl
        have hlt_all : ∀ a ∈ c1.map P6.code, ∀ b ∈ ((c2 :: rest).flatten.map P6.code), a < b := by
          intro a ha b hb
          have ha_le := pairwise_lt_le_last _ _ hpw1 hlast_map a ha
          have hb_ge := hhead2 c2 rest rfl y hhd b hb
          omega
        have hpw_all : ((c1 :: c2 :: rest).flatten.map P6.code).Pairwise (· < ·) := by
          rw [List.flatten_cons, List.map_append, List.pairwise_append]
          exact ⟨hpw1, hpw2, hlt_all⟩
        refine ⟨hpw_all, ?_⟩
        intro c0 r0 heq y0 hy0 z hz
        cases heq
        have hy0' : ((c1 :: c2 :: rest).flatten.map P6.code).head? = some y0.code := by
          cases c1 with
          | nil => simp at hy0
          | cons a as => simp at hy0 ⊢; rw [hy0]
        exact pairwise_head_le _ _ hpw_all hy0' z hz

def checkPermChunks (d0 : Nat) (chunks : List (List P6)) : Bool :=
  (chunks.map List.length).sum == d0.factorial * (6 - d0).factorial &&
  chunksStrictlySorted chunks &&
  chunks.all (fun c => c.all (P6.isBlock d0))

lemma permChunks_cover_blockGroup {d0 : Nat} (hd : d0 ≤ 6) {chunks : List (List P6)}
    (hchk : checkPermChunks d0 chunks = true) :
    (∀ c ∈ chunks, ∀ p ∈ c, p.isBlock d0 = true) ∧
    (∀ σ ∈ blockGroup d0, ∃ c ∈ chunks, ∃ p ∈ c, ∃ hp : p.isValid = true, p.toPerm hp = σ) := by
  unfold checkPermChunks at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨hlen_sum, hsort⟩, hblk⟩
  have hlen : chunks.flatten.length = d0.factorial * (6 - d0).factorial := by
    rw [List.length_flatten]; exact hlen_sum
  have hall_blk : ∀ c ∈ chunks, ∀ p ∈ c, p.isBlock d0 = true := hblk
  refine ⟨hall_blk, ?_⟩
  have hnd_code : (chunks.flatten.map P6.code).Nodup :=
    (pairwise_of_chunksStrictlySorted chunks hsort).1.imp (fun h => ne_of_lt h)
  have hnd_p : chunks.flatten.Nodup := List.Nodup.of_map P6.code hnd_code
  let toG : P6 → Equiv.Perm (Fin 6) := fun p =>
    if h : p.isValid = true then p.toPerm h else 1
  have hblk_flat : ∀ p ∈ chunks.flatten, p.isBlock d0 = true := fun p hp => by
    rcases List.mem_flatten.mp hp with ⟨c, hc, hpc⟩
    exact hall_blk c hc p hpc
  have hvalid : ∀ p ∈ chunks.flatten, p.isValid = true := fun p hp => by
    have hb := hblk_flat p hp; unfold P6.isBlock at hb; simp only [Bool.and_eq_true] at hb; exact hb.1.1.1.1.1.1
  have hsub : (chunks.flatten.toFinset.image toG) ⊆ blockGroup d0 := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨p, hp, rfl⟩
    have hp' := List.mem_toFinset.mp hp
    have hv := hvalid p hp'
    simp only [toG, hv, ↓reduceDIte]
    exact P6.toPerm_mem_blockGroup (hblk_flat p hp')
  have hinj : Set.InjOn toG (chunks.flatten.toFinset : Set P6) := by
    intro p1 hp1 p2 hp2 heq
    have hv1 := hvalid p1 (List.mem_toFinset.mp hp1)
    have hv2 := hvalid p2 (List.mem_toFinset.mp hp2)
    simp only [toG, hv1, hv2, ↓reduceDIte] at heq
    exact P6.toPerm_inj hv1 hv2 heq
  have hcard_img : (chunks.flatten.toFinset.image toG).card = d0.factorial * (6 - d0).factorial := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd_p, hlen]
  have heq_G : chunks.flatten.toFinset.image toG = blockGroup d0 :=
    Finset.eq_of_subset_of_card_le hsub (by have := blockGroup_card_le d0 hd; omega)
  intro σ hσ
  rw [← heq_G] at hσ
  rcases Finset.mem_image.mp hσ with ⟨p, hp, hto⟩
  have hp' := List.mem_toFinset.mp hp
  rcases List.mem_flatten.mp hp' with ⟨c, hc, hpc⟩
  have hv := hvalid p hp'
  simp only [toG, hv, ↓reduceDIte] at hto
  exact ⟨c, hc, p, hpc, hv, hto⟩

lemma card_masks15_popcount (k : Nat) :
    ((Finset.range 32768).filter (fun m => popcount15 m = k)).card = Nat.choose 15 k := by
  -- Bijection with (Finset.univ : Finset (Fin 15)).powersetCard k
  have hpow : ((Finset.univ : Finset (Fin 15)).powersetCard k).card = Nat.choose 15 k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  apply Finset.card_bij (fun m _ => (Finset.univ : Finset (Fin 15)).filter (fun i => bitAt m i.val = true))
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [← hm.2, popcount15_eq_sum, Finset.sum_boole, Nat.cast_id]
  · intro m1 hm1 m2 hm2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hm1 hm2
    rw [nat_eq_sum_bits15 hm1.1, nat_eq_sum_bits15 hm2.1]
    apply Finset.sum_congr rfl
    intro i _
    have hi : i ∈ (Finset.univ : Finset (Fin 15)).filter (fun j => bitAt m1 j.val = true) ↔
              i ∈ (Finset.univ : Finset (Fin 15)).filter (fun j => bitAt m2 j.val = true) := by
      rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hb : bitAt m1 i.val = true
    · simp [hb, hi.mp hb]
    · have hb2 : ¬ bitAt m2 i.val = true := fun h => hb (hi.mpr h)
      simp [hb, hb2]
  · intro S hS
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    let m : Nat := ∑ i : Fin 15, if i ∈ S then 2 ^ i.val else 0
    have hbit : ∀ i : Fin 15, bitAt m i.val = decide (i ∈ S) :=
      bitAt_sum_fin (fun i : Fin 15 => i ∈ S)
    have hlt : m < 32768 := by
      calc m ≤ ∑ i : Fin 15, 2 ^ i.val := by apply Finset.sum_le_sum; intro i _; split_ifs <;> simp
        _ < 32768 := by decide
    refine ⟨m, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hlt, ?_⟩
      rw [popcount15_eq_sum]
      simp_rw [hbit, decide_eq_true_eq]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id, hS]
    · ext i; simp [hbit]

def edgeOfIdx6 (p : P6) : Nat → Nat
  | 0 => edgePow6 p.a0 p.a1
  | 1 => edgePow6 p.a0 p.a2
  | 2 => edgePow6 p.a0 p.a3
  | 3 => edgePow6 p.a0 p.a4
  | 4 => edgePow6 p.a0 p.a5
  | 5 => edgePow6 p.a1 p.a2
  | 6 => edgePow6 p.a1 p.a3
  | 7 => edgePow6 p.a1 p.a4
  | 8 => edgePow6 p.a1 p.a5
  | 9 => edgePow6 p.a2 p.a3
  | 10 => edgePow6 p.a2 p.a4
  | 11 => edgePow6 p.a2 p.a5
  | 12 => edgePow6 p.a3 p.a4
  | 13 => edgePow6 p.a3 p.a5
  | _ => edgePow6 p.a4 p.a5

def activeBits15 (m : Nat) : List Nat :=
  let l := if (m / 16384) % 2 == 1 then [14] else []
  let l := if (m / 8192) % 2 == 1 then 13 :: l else l
  let l := if (m / 4096) % 2 == 1 then 12 :: l else l
  let l := if (m / 2048) % 2 == 1 then 11 :: l else l
  let l := if (m / 1024) % 2 == 1 then 10 :: l else l
  let l := if (m / 512) % 2 == 1 then 9 :: l else l
  let l := if (m / 256) % 2 == 1 then 8 :: l else l
  let l := if (m / 128) % 2 == 1 then 7 :: l else l
  let l := if (m / 64) % 2 == 1 then 6 :: l else l
  let l := if (m / 32) % 2 == 1 then 5 :: l else l
  let l := if (m / 16) % 2 == 1 then 4 :: l else l
  let l := if (m / 8) % 2 == 1 then 3 :: l else l
  let l := if (m / 4) % 2 == 1 then 2 :: l else l
  let l := if (m / 2) % 2 == 1 then 1 :: l else l
  if m % 2 == 1 then 0 :: l else l

def applyP6Active (p : P6) : List Nat → Nat
  | [] => 0
  | k :: ks => edgeOfIdx6 p k + applyP6Active p ks

lemma applyP6Active_cond_cons (p : P6) (b : Bool) (k : Nat) (l : List Nat) :
    applyP6Active p (if b then k :: l else l) =
      (if b then edgeOfIdx6 p k else 0) + applyP6Active p l := by
  cases b <;> simp [applyP6Active]

lemma applyP6Active_cond_singleton (p : P6) (b : Bool) (k : Nat) :
    applyP6Active p (if b then [k] else []) =
      if b then edgeOfIdx6 p k else 0 := by
  cases b <;> simp [applyP6Active]

lemma applyP6Active_eq (p : P6) (m : Nat) :
    applyP6Active p (activeBits15 m) = applyP6 p m := by
  unfold activeBits15 applyP6
  simp only [applyP6Active_cond_cons, applyP6Active_cond_singleton, edgeOfIdx6, Nat.add_assoc]

def checkOrbitStabChunk (c : List P6) (r : Nat) (bits : List Nat) (ok : Bool) (cnt : Nat) : Bool × Nat :=
  match c with
  | [] => (ok, cnt)
  | p :: ps =>
    let y := applyP6Active p bits
    checkOrbitStabChunk ps r bits (ok && Nat.ble r y) (if y == r then cnt + 1 else cnt)

def checkOrbitStab (chunks : List (List P6)) (r stabSz : Nat) : Bool :=
  let bits := activeBits15 r
  let res := chunks.foldl (fun acc c => checkOrbitStabChunk c r bits acc.1 acc.2) (true, 0)
  res.1 && res.2 == stabSz

lemma checkOrbitStabChunk_spec (c : List P6) (r : Nat) :
    ∀ (ok : Bool) (cnt : Nat),
      (checkOrbitStabChunk c r (activeBits15 r) ok cnt).1 = (ok && c.all (fun p => Nat.ble r (applyP6 p r))) ∧
      (checkOrbitStabChunk c r (activeBits15 r) ok cnt).2 = cnt + (c.filter (fun p => applyP6 p r == r)).length := by
  induction c with
  | nil => intro ok cnt; simp [checkOrbitStabChunk]
  | cons p ps ih =>
    intro ok cnt
    unfold checkOrbitStabChunk
    dsimp only
    rw [applyP6Active_eq p r]
    have ⟨h1, h2⟩ := ih (ok && Nat.ble r (applyP6 p r)) (if applyP6 p r == r then cnt + 1 else cnt)
    constructor
    · rw [h1]; simp [List.all_cons, Bool.and_assoc]
    · rw [h2]; simp only [List.filter_cons]
      split_ifs
      · simp; omega
      · simp

lemma checkOrbitStab_spec (chunks : List (List P6)) (r stabSz : Nat)
    (hchk : checkOrbitStab chunks r stabSz = true) :
    (∀ c ∈ chunks, ∀ p ∈ c, r ≤ applyP6 p r) ∧
    (chunks.flatten.filter (fun p => applyP6 p r == r)).length = stabSz := by
  unfold checkOrbitStab at hchk
  dsimp only at hchk
  have hgen : ∀ (cs : List (List P6)) (ok : Bool) (cnt : Nat),
      (cs.foldl (fun acc c => checkOrbitStabChunk c r (activeBits15 r) acc.1 acc.2) (ok, cnt)).1 =
        (ok && cs.all (fun c => c.all (fun p => Nat.ble r (applyP6 p r)))) ∧
      (cs.foldl (fun acc c => checkOrbitStabChunk c r (activeBits15 r) acc.1 acc.2) (ok, cnt)).2 =
        cnt + (cs.flatten.filter (fun p => applyP6 p r == r)).length := by
    intro cs
    induction cs with
    | nil => intro ok cnt; simp
    | cons c rest ih =>
      intro ok cnt
      simp only [List.foldl_cons]
      have ⟨hc1, hc2⟩ := checkOrbitStabChunk_spec c r ok cnt
      have ⟨hr1, hr2⟩ := ih (checkOrbitStabChunk c r (activeBits15 r) ok cnt).1 (checkOrbitStabChunk c r (activeBits15 r) ok cnt).2
      constructor
      · rw [hr1, hc1]; simp [List.all_cons, Bool.and_assoc]
      · rw [hr2, hc2, List.flatten_cons, List.filter_append, List.length_append]; omega
  have ⟨h1, h2⟩ := hgen chunks true 0
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rw [h1] at hchk
  rw [h2] at hchk
  simp only [Bool.true_and, List.all_eq_true, zero_add] at hchk
  exact ⟨fun c hc p hp => Nat.le_of_ble_eq_true (hchk.1 c hc p hp), hchk.2⟩

lemma blockGroup_card_eq {d0 : Nat} (hd : d0 ≤ 6) {chunks : List (List P6)}
    (hperm : checkPermChunks d0 chunks = true) :
    (blockGroup d0).card = d0.factorial * (6 - d0).factorial := by
  have hle := blockGroup_card_le d0 hd
  unfold checkPermChunks at hperm
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hperm
  rcases hperm with ⟨⟨hlen_sum, hsort⟩, hblk⟩
  have hlen : chunks.flatten.length = d0.factorial * (6 - d0).factorial := by
    rw [List.length_flatten]; exact hlen_sum
  have hnd_code : (chunks.flatten.map P6.code).Nodup :=
    (pairwise_of_chunksStrictlySorted chunks hsort).1.imp (fun h => ne_of_lt h)
  have hnd_p : chunks.flatten.Nodup := List.Nodup.of_map P6.code hnd_code
  have hblk_flat : ∀ p ∈ chunks.flatten, p.isBlock d0 = true := fun p hp => by
    rcases List.mem_flatten.mp hp with ⟨c, hc, hpc⟩; exact hblk c hc p hpc
  have hvalid : ∀ p ∈ chunks.flatten, p.isValid = true := fun p hp => by
    have hb := hblk_flat p hp; unfold P6.isBlock at hb; simp only [Bool.and_eq_true] at hb; exact hb.1.1.1.1.1.1
  let toG : P6 → Equiv.Perm (Fin 6) := fun p => if h : p.isValid = true then p.toPerm h else 1
  have hsub : (chunks.flatten.toFinset.image toG) ⊆ blockGroup d0 := by
    intro σ hσ; rcases Finset.mem_image.mp hσ with ⟨p, hp, rfl⟩
    have hp' := List.mem_toFinset.mp hp; have hv := hvalid p hp'
    simp only [toG, hv, ↓reduceDIte]; exact P6.toPerm_mem_blockGroup (hblk_flat p hp')
  have hinj : Set.InjOn toG (chunks.flatten.toFinset : Set P6) := by
    intro p1 hp1 p2 hp2 heq
    have hv1 := hvalid p1 (List.mem_toFinset.mp hp1); have hv2 := hvalid p2 (List.mem_toFinset.mp hp2)
    simp only [toG, hv1, hv2, ↓reduceDIte] at heq; exact P6.toPerm_inj hv1 hv2 heq
  have hge : d0.factorial * (6 - d0).factorial ≤ (blockGroup d0).card := by
    calc d0.factorial * (6 - d0).factorial = chunks.flatten.length := hlen.symm
      _ = (chunks.flatten.toFinset.image toG).card := by
          rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd_p]
      _ ≤ (blockGroup d0).card := Finset.card_le_card hsub
  omega

lemma orbit_card_mul_stab_eq {d0 : Nat} (r : Nat) (hr : r < 32768) :
    ((blockGroup d0).image (fun σ => applyPerm15 σ r)).card *
      ((blockGroup d0).filter (fun σ => applyPerm15 σ r = r)).card =
    (blockGroup d0).card := by
  set G := blockGroup d0
  set orb := G.image (fun σ => applyPerm15 σ r)
  set stab := G.filter (fun σ => applyPerm15 σ r = r)
  have hfib : ∀ y ∈ orb, (G.filter (fun σ => applyPerm15 σ r = y)).card = stab.card := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨σ0, hσ0, rfl⟩
    symm
    apply Finset.card_bij (fun τ _ => σ0 * τ)
    · intro τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨hτG, hτr⟩
      refine Finset.mem_filter.mpr ⟨blockGroup_mul hσ0 hτG, ?_⟩
      rw [applyPerm15_mul σ0 τ r, hτr]
    · intro τ1 _ τ2 _ h; exact mul_left_cancel h
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσG, hσr⟩
      refine ⟨σ0⁻¹ * σ, Finset.mem_filter.mpr ⟨blockGroup_mul (blockGroup_inv hσ0) hσG, ?_⟩, by simp⟩
      rw [applyPerm15_mul σ0⁻¹ σ r, hσr, ← applyPerm15_mul σ0⁻¹ σ0 r, inv_mul_cancel, applyPerm15_one hr]
  have hpart : G = orb.biUnion (fun y => G.filter (fun σ => applyPerm15 σ r = y)) := by
    ext σ; simp only [Finset.mem_biUnion, Finset.mem_filter, orb, Finset.mem_image]
    constructor
    · intro hσ; exact ⟨applyPerm15 σ r, ⟨σ, hσ, rfl⟩, hσ, rfl⟩
    · rintro ⟨_, _, hσ, _⟩; exact hσ
  have hcard : G.card = ∑ y ∈ orb, (G.filter (fun σ => applyPerm15 σ r = y)).card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro y1 _ y2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro σ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hcard, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

lemma orbit_cover_of_check_stab {d0 k : Nat} (hd : d0 ≤ 6) {chunks : List (List P6)}
    (hperm : checkPermChunks d0 chunks = true)
    {entries : List (Nat × Nat)}
    (hsort : isStrictlySorted (entries.map Prod.fst) = true)
    (hreps : ∀ e ∈ entries,
      e.1 < 32768 ∧ popcount15 e.1 = k ∧
      e.2 ∣ d0.factorial * (6 - d0).factorial ∧
      checkOrbitStab chunks e.1 (d0.factorial * (6 - d0).factorial / e.2) = true)
    (hsum : (entries.map Prod.snd).sum = Nat.choose 15 k) :
    ∀ m : Nat, m < 32768 → popcount15 m = k →
      ∃ e ∈ entries, ∃ σ ∈ blockGroup d0, applyPerm15 σ m = e.1 := by
  have ⟨hall_blk, hcover⟩ := permChunks_cover_blockGroup hd hperm
  have hGcard : (blockGroup d0).card = d0.factorial * (6 - d0).factorial := blockGroup_card_eq hd hperm
  -- Extract Nodup and bijection for chunks.flatten
  have hperm' := hperm
  unfold checkPermChunks at hperm'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hperm'
  have hnd_p : chunks.flatten.Nodup :=
    List.Nodup.of_map P6.code ((pairwise_of_chunksStrictlySorted chunks hperm'.1.2).1.imp (fun h => ne_of_lt h))
  have hvalid : ∀ p ∈ chunks.flatten, p.isValid = true := fun p hp => by
    rcases List.mem_flatten.mp hp with ⟨c, hc, hpc⟩
    have hb := hall_blk c hc p hpc; unfold P6.isBlock at hb; simp only [Bool.and_eq_true] at hb; exact hb.1.1.1.1.1.1
  let orb : Nat → Finset Nat := fun r => (blockGroup d0).image (fun σ => applyPerm15 σ r)
  have hmin_orb : ∀ e ∈ entries, ∀ σ ∈ blockGroup d0, e.1 ≤ applyPerm15 σ e.1 := by
    intro e he σ hσ
    have ⟨hmin_p, _⟩ := checkOrbitStab_spec chunks e.1 _ (hreps e he).2.2.2
    rcases hcover σ hσ with ⟨c, hc, p, hpc, hpv, rfl⟩
    rw [← applyP6_eq_applyPerm15 p hpv]
    exact hmin_p c hc p hpc
  have hstab_eq : ∀ e ∈ entries,
      ((blockGroup d0).filter (fun σ => applyPerm15 σ e.1 = e.1)).card =
        d0.factorial * (6 - d0).factorial / e.2 := by
    intro e he
    have ⟨_, hcnt⟩ := checkOrbitStab_spec chunks e.1 _ (hreps e he).2.2.2
    rw [← hcnt]
    let toG : P6 → Equiv.Perm (Fin 6) := fun p => if h : p.isValid = true then p.toPerm h else 1
    symm
    have hnd_f : (chunks.flatten.filter (fun p => applyP6 p e.1 == e.1)).Nodup := hnd_p.filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    apply Finset.card_bij (fun p _ => toG p)
    · intro p hp
      have hp' := List.mem_filter.mp (List.mem_toFinset.mp hp)
      have hv := hvalid p hp'.1
      simp only [toG, hv, ↓reduceDIte]
      rcases List.mem_flatten.mp hp'.1 with ⟨c, hc, hpc⟩
      refine Finset.mem_filter.mpr ⟨P6.toPerm_mem_blockGroup (hall_blk c hc p hpc), ?_⟩
      rw [← applyP6_eq_applyPerm15 p hv]
      exact beq_iff_eq.mp hp'.2
    · intro p1 hp1 p2 hp2 heq
      have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hp1)).1
      have h2 := (List.mem_filter.mp (List.mem_toFinset.mp hp2)).1
      have hv1 := hvalid p1 h1; have hv2 := hvalid p2 h2
      simp only [toG, hv1, hv2, ↓reduceDIte] at heq
      exact P6.toPerm_inj hv1 hv2 heq
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσG, hσr⟩
      rcases hcover σ hσG with ⟨c, hc, p, hpc, hpv, rfl⟩
      have hp_fl : p ∈ chunks.flatten := List.mem_flatten.mpr ⟨c, hc, hpc⟩
      refine ⟨p, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hp_fl, beq_iff_eq.mpr ?_⟩), ?_⟩
      · rw [applyP6_eq_applyPerm15 p hpv]; exact hσr
      · simp only [toG, hpv, ↓reduceDIte]
  have horb_card : ∀ e ∈ entries, (orb e.1).card = e.2 := by
    intro e he
    have ⟨hlt, _, hdvd, _⟩ := hreps e he
    have hmul := orbit_card_mul_stab_eq (d0 := d0) e.1 hlt
    rw [hstab_eq e he, hGcard] at hmul
    have hstab_pos : 0 < d0.factorial * (6 - d0).factorial / e.2 := by
      rw [← hstab_eq e he]
      exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨blockGroup_one d0, applyPerm15_one hlt⟩⟩
    have hmul2 : e.2 * (d0.factorial * (6 - d0).factorial / e.2) = d0.factorial * (6 - d0).factorial :=
      Nat.mul_div_cancel' hdvd
    exact Nat.eq_of_mul_eq_mul_right hstab_pos (hmul.trans hmul2.symm)
  have hnd_e : entries.Nodup :=
    List.Nodup.of_map Prod.fst ((pairwise_of_isStrictlySorted _ hsort).imp (fun h => ne_of_lt h))
  have hdisj : ∀ e1 ∈ entries, ∀ e2 ∈ entries, e1 ≠ e2 → Disjoint (orb e1.1) (orb e2.1) := by
    intro e1 h1 e2 h2 hne
    have hne1 : e1.1 ≠ e2.1 := by
      intro heq
      have hnd_fst : (entries.map Prod.fst).Nodup := (pairwise_of_isStrictlySorted _ hsort).imp (fun h => ne_of_lt h)
      -- Use Pairwise on entries.map Prod.fst
      have hpw := pairwise_of_isStrictlySorted _ hsort
      -- Since e1, e2 ∈ entries and e1 ≠ e2, either e1 before e2 or e2 before e1 in entries
      have hmem_ne : ∀ (l : List (Nat × Nat)), (l.map Prod.fst).Nodup →
          ∀ x ∈ l, ∀ y ∈ l, x ≠ y → x.1 ≠ y.1 := by
        intro l
        induction l with
        | nil => intro _ _ hx; simp at hx
        | cons a as ih =>
          intro hnd x hx y hy hxy
          rw [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · exact fun h => hnd.1 (List.mem_map.mpr ⟨y, hy', h.symm⟩)
          · exact fun h => hnd.1 (List.mem_map.mpr ⟨x, hx', h⟩)
          · exact ih hnd.2 x hx' y hy' hxy
      exact hmem_ne entries hnd_fst e1 h1 e2 h2 hne heq
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨σ1, hσ1, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨σ2, hσ2, heq⟩
    have h1lt := (hreps e1 h1).1
    have h2lt := (hreps e2 h2).1
    have hle1 : e1.1 ≤ e2.1 := by
      have h := hmin_orb e1 h1 (σ2⁻¹ * σ1) (blockGroup_mul (blockGroup_inv hσ2) hσ1)
      rw [applyPerm15_mul σ2⁻¹ σ1 e1.1, ← heq, ← applyPerm15_mul σ2⁻¹ σ2 e2.1,
        inv_mul_cancel, applyPerm15_one h2lt] at h
      exact h
    have hle2 : e2.1 ≤ e1.1 := by
      have h := hmin_orb e2 h2 (σ1⁻¹ * σ2) (blockGroup_mul (blockGroup_inv hσ1) hσ2)
      rw [applyPerm15_mul σ1⁻¹ σ2 e2.1, heq, ← applyPerm15_mul σ1⁻¹ σ1 e1.1,
        inv_mul_cancel, applyPerm15_one h1lt] at h
      exact h
    exact hne1 (le_antisymm hle1 hle2)
  set target := (Finset.range 32768).filter (fun m => popcount15 m = k)
  set U := entries.toFinset.biUnion (fun e => orb e.1)
  have hU_sub : U ⊆ target := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨e, he, hy_orb⟩
    rcases Finset.mem_image.mp hy_orb with ⟨σ, _, rfl⟩
    have he' := List.mem_toFinset.mp he
    have ⟨hlt, hpop, _, _⟩ := hreps e he'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (applyPerm15_lt σ e.1),
      by rw [popcount15_applyPerm15 σ e.1, hpop]⟩
  have hU_card : U.card = Nat.choose 15 k := by
    rw [Finset.card_biUnion]
    · calc ∑ e ∈ entries.toFinset, (orb e.1).card
          = ∑ e ∈ entries.toFinset, e.2 := Finset.sum_congr rfl (fun e he => horb_card e (List.mem_toFinset.mp he))
        _ = (entries.map Prod.snd).sum := by rw [List.sum_toFinset _ hnd_e]
        _ = Nat.choose 15 k := hsum
    · intro e1 h1 e2 h2 hne
      exact hdisj e1 (List.mem_toFinset.mp h1) e2 (List.mem_toFinset.mp h2) hne
  have hU_eq : U = target :=
    Finset.eq_of_subset_of_card_le hU_sub (by rw [hU_card, card_masks15_popcount k])
  intro m hmlt hmpop
  have hmU : m ∈ U := hU_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmlt, hmpop⟩
  rcases Finset.mem_biUnion.mp hmU with ⟨e, he, hm_orb⟩
  rcases Finset.mem_image.mp hm_orb with ⟨σ, hσ, hσr⟩
  have he' := List.mem_toFinset.mp he
  refine ⟨e, he', σ⁻¹, blockGroup_inv hσ, ?_⟩
  rw [← hσr, ← applyPerm15_mul σ⁻¹ σ e.1, inv_mul_cancel, applyPerm15_one (hreps e he').1]

def topMask (d0 : Nat) : Nat :=
  (List.range d0).foldl (fun acc i => acc + 2 ^ (15 + i)) 0

def perm6To7 (σ : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 7) where
  toFun i := if h : i.val < 6 then (σ ⟨i.val, h⟩).castSucc else 6
  invFun i := if h : i.val < 6 then (σ⁻¹ ⟨i.val, h⟩).castSucc else 6
  left_inv i := by
    by_cases h : i.val < 6
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt]
      exact Fin.ext (by simp [Equiv.Perm.inv_def])
    · have hi6 : i = 6 := Fin.ext (by omega)
      subst hi6; simp
  right_inv i := by
    by_cases h : i.val < 6
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt]
      exact Fin.ext (by simp [Equiv.Perm.inv_def])
    · have hi6 : i = 6 := Fin.ext (by omega)
      subst hi6; simp

def O0Emb.compPerm6 (φ : O0Emb) (σ : Equiv.Perm (Fin 6)) : O0Emb where
  f i := φ.f (perm6To7 σ⁻¹ i)
  mem _ := φ.mem _
  inj := φ.inj.comp (perm6To7 σ⁻¹).injective

lemma O0Emb.compPerm6_f6 (φ : O0Emb) (σ : Equiv.Perm (Fin 6)) :
    (φ.compPerm6 σ).f 6 = φ.f 6 := by
  simp [O0Emb.compPerm6, perm6To7]

lemma O0Emb.mask_compPerm6 (φ : O0Emb) {d0 : Nat} (hd : d0 ≤ 6) {σ : Equiv.Perm (Fin 6)}
    (hσ : σ ∈ blockGroup d0) {RO : Finset E11}
    (htop : ∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ RO ↔ i.val < d0) :
    (φ.compPerm6 σ).mask RO =
      applyPerm15 σ (φ.mask RO % 32768) + topMask d0 := by
  -- Split the 21-edge sum into k < 15 and k = 15..20
  have hsplit : ∀ (ψ : O0Emb), ψ.mask RO =
      (∑ k : Fin 15, if ψ.edge ⟨k.val, by omega⟩ ∈ RO then 2 ^ k.val else 0) +
      (∑ i : Fin 6, if ψ.edge ⟨15 + i.val, by omega⟩ ∈ RO then 2 ^ (15 + i.val) else 0) := by
    intro ψ
    unfold O0Emb.mask
    simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using Fin.sum_univ_add (a := 15) (b := 6) (f := fun x : Fin 21 => if ψ.edge x ∈ RO then 2 ^ x.val else 0)
  -- Low 15 bits of φ.mask RO equal φ.mask RO % 32768
  have hmod : φ.mask RO % 32768 =
      ∑ k : Fin 15, if φ.edge ⟨k.val, by omega⟩ ∈ RO then 2 ^ k.val else 0 := by
    rw [hsplit φ]
    have hlt : (∑ k : Fin 15, if φ.edge ⟨k.val, by omega⟩ ∈ RO then 2 ^ k.val else 0) < 32768 := by
      calc _ ≤ ∑ k : Fin 15, 2 ^ k.val := by apply Finset.sum_le_sum; intro k _; split_ifs <;> simp
        _ < 32768 := by decide
    have hdvd : 32768 ∣ ∑ i : Fin 6, if φ.edge ⟨15 + i.val, by omega⟩ ∈ RO then 2 ^ (15 + i.val) else 0 := by
      apply Finset.dvd_sum; intro i _
      split_ifs
      · rw [pow_add]; exact dvd_mul_right (2 ^ 15) _
      · exact dvd_zero _
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  -- Now evaluate both halves of (φ.compPerm6 σ).mask RO
  rw [hsplit (φ.compPerm6 σ)]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- Low 15 bits
    rw [applyPerm15_eq_sum_inv]
    apply Finset.sum_congr rfl
    intro j _
    -- Show (φ.compPerm6 σ).edge ⟨j.val, _⟩ = φ.edge ⟨((permEdgeEquiv σ).symm j).val, _⟩
    have hedge_eq : (φ.compPerm6 σ).edge ⟨j.val, by omega⟩ =
        φ.edge ⟨((permEdgeEquiv σ).symm j).val, by omega⟩ := by
      set k := (permEdgeEquiv σ).symm j
      have hjk : permEdge σ k = j := (permEdgeEquiv σ).apply_symm_apply j
      unfold O0Emb.edge O0Emb.compPerm6
      rw [e6Pair_cast j, e6Pair_cast k]
      simp only [perm6To7]
      have hpe : edgeIdx6 (σ (e6Pair k).1) (σ (e6Pair k).2) = j := hjk
      have hpair := e6Pair_edgeIdx6 (σ (e6Pair k).1) (σ (e6Pair k).2) (σ.injective.ne (e6Pair_ne k))
      rw [hpe] at hpair
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp [Equiv.Perm.inv_def]
      · rw [h1, h2, Sym2.eq_swap]; simp [Equiv.Perm.inv_def]
    rw [hedge_eq]
    have hbit : bitAt (φ.mask RO % 32768) ((permEdgeEquiv σ).symm j).val =
        decide (φ.edge ⟨((permEdgeEquiv σ).symm j).val, by omega⟩ ∈ RO) := by
      rw [hmod]
      exact bitAt_sum_fin (fun k : Fin 15 => φ.edge ⟨k.val, by omega⟩ ∈ RO) ((permEdgeEquiv σ).symm j)
    rw [hbit]; simp
  · -- Top 6 bits: (φ.compPerm6 σ).edge ⟨15 + i.val, _⟩ ∈ RO ↔ i.val < d0
    have htop' : ∀ i : Fin 6, (φ.compPerm6 σ).edge ⟨15 + i.val, by omega⟩ ∈ RO ↔ i.val < d0 := by
      intro i
      have he : (φ.compPerm6 σ).edge ⟨15 + i.val, by omega⟩ =
          φ.edge ⟨15 + (σ⁻¹ i).val, by omega⟩ := by
        unfold O0Emb.edge O0Emb.compPerm6
        have he7 : ∀ x : Fin 6, e7Pair ⟨15 + x.val, by omega⟩ = (x.castSucc, 6) := by
          intro x; fin_cases x <;> rfl
        rw [he7 i, he7 (σ⁻¹ i)]
        simp [perm6To7]
      rw [he, htop (σ⁻¹ i)]
      exact ((Finset.mem_filter.mp (blockGroup_inv hσ)).2 i).symm
    have hsum_top : (∑ i : Fin 6, if (φ.compPerm6 σ).edge ⟨15 + i.val, by omega⟩ ∈ RO then 2 ^ (15 + i.val) else 0) =
        ∑ i : Fin 6, if i.val < d0 then 2 ^ (15 + i.val) else 0 := by
      apply Finset.sum_congr rfl; intro i _; simp [htop' i]
    rw [hsum_top]
    rw [Fin.sum_univ_six]; interval_cases d0 <;> rfl


/-! ### Stage 3: Block Permutation Chunks & Certificate Tables -/

def permChunk_d0_0 : List P6 := [⟨0,1,2,3,4,5⟩, ⟨0,1,2,3,5,4⟩, ⟨0,1,2,4,3,5⟩, ⟨0,1,2,4,5,3⟩, ⟨0,1,2,5,3,4⟩, ⟨0,1,2,5,4,3⟩, ⟨0,1,3,2,4,5⟩, ⟨0,1,3,2,5,4⟩, ⟨0,1,3,4,2,5⟩, ⟨0,1,3,4,5,2⟩, ⟨0,1,3,5,2,4⟩, ⟨0,1,3,5,4,2⟩, ⟨0,1,4,2,3,5⟩, ⟨0,1,4,2,5,3⟩, ⟨0,1,4,3,2,5⟩, ⟨0,1,4,3,5,2⟩, ⟨0,1,4,5,2,3⟩, ⟨0,1,4,5,3,2⟩, ⟨0,1,5,2,3,4⟩, ⟨0,1,5,2,4,3⟩, ⟨0,1,5,3,2,4⟩, ⟨0,1,5,3,4,2⟩, ⟨0,1,5,4,2,3⟩, ⟨0,1,5,4,3,2⟩, ⟨0,2,1,3,4,5⟩, ⟨0,2,1,3,5,4⟩, ⟨0,2,1,4,3,5⟩, ⟨0,2,1,4,5,3⟩, ⟨0,2,1,5,3,4⟩, ⟨0,2,1,5,4,3⟩, ⟨0,2,3,1,4,5⟩, ⟨0,2,3,1,5,4⟩, ⟨0,2,3,4,1,5⟩, ⟨0,2,3,4,5,1⟩, ⟨0,2,3,5,1,4⟩, ⟨0,2,3,5,4,1⟩, ⟨0,2,4,1,3,5⟩, ⟨0,2,4,1,5,3⟩, ⟨0,2,4,3,1,5⟩, ⟨0,2,4,3,5,1⟩, ⟨0,2,4,5,1,3⟩, ⟨0,2,4,5,3,1⟩, ⟨0,2,5,1,3,4⟩, ⟨0,2,5,1,4,3⟩, ⟨0,2,5,3,1,4⟩, ⟨0,2,5,3,4,1⟩, ⟨0,2,5,4,1,3⟩, ⟨0,2,5,4,3,1⟩, ⟨0,3,1,2,4,5⟩, ⟨0,3,1,2,5,4⟩, ⟨0,3,1,4,2,5⟩, ⟨0,3,1,4,5,2⟩, ⟨0,3,1,5,2,4⟩, ⟨0,3,1,5,4,2⟩, ⟨0,3,2,1,4,5⟩, ⟨0,3,2,1,5,4⟩, ⟨0,3,2,4,1,5⟩, ⟨0,3,2,4,5,1⟩, ⟨0,3,2,5,1,4⟩, ⟨0,3,2,5,4,1⟩, ⟨0,3,4,1,2,5⟩, ⟨0,3,4,1,5,2⟩, ⟨0,3,4,2,1,5⟩, ⟨0,3,4,2,5,1⟩, ⟨0,3,4,5,1,2⟩, ⟨0,3,4,5,2,1⟩, ⟨0,3,5,1,2,4⟩, ⟨0,3,5,1,4,2⟩, ⟨0,3,5,2,1,4⟩, ⟨0,3,5,2,4,1⟩, ⟨0,3,5,4,1,2⟩, ⟨0,3,5,4,2,1⟩, ⟨0,4,1,2,3,5⟩, ⟨0,4,1,2,5,3⟩, ⟨0,4,1,3,2,5⟩, ⟨0,4,1,3,5,2⟩, ⟨0,4,1,5,2,3⟩, ⟨0,4,1,5,3,2⟩, ⟨0,4,2,1,3,5⟩, ⟨0,4,2,1,5,3⟩, ⟨0,4,2,3,1,5⟩, ⟨0,4,2,3,5,1⟩, ⟨0,4,2,5,1,3⟩, ⟨0,4,2,5,3,1⟩, ⟨0,4,3,1,2,5⟩, ⟨0,4,3,1,5,2⟩, ⟨0,4,3,2,1,5⟩, ⟨0,4,3,2,5,1⟩, ⟨0,4,3,5,1,2⟩, ⟨0,4,3,5,2,1⟩, ⟨0,4,5,1,2,3⟩, ⟨0,4,5,1,3,2⟩, ⟨0,4,5,2,1,3⟩, ⟨0,4,5,2,3,1⟩, ⟨0,4,5,3,1,2⟩, ⟨0,4,5,3,2,1⟩, ⟨0,5,1,2,3,4⟩, ⟨0,5,1,2,4,3⟩, ⟨0,5,1,3,2,4⟩, ⟨0,5,1,3,4,2⟩, ⟨0,5,1,4,2,3⟩, ⟨0,5,1,4,3,2⟩, ⟨0,5,2,1,3,4⟩, ⟨0,5,2,1,4,3⟩, ⟨0,5,2,3,1,4⟩, ⟨0,5,2,3,4,1⟩, ⟨0,5,2,4,1,3⟩, ⟨0,5,2,4,3,1⟩, ⟨0,5,3,1,2,4⟩, ⟨0,5,3,1,4,2⟩, ⟨0,5,3,2,1,4⟩, ⟨0,5,3,2,4,1⟩, ⟨0,5,3,4,1,2⟩, ⟨0,5,3,4,2,1⟩, ⟨0,5,4,1,2,3⟩, ⟨0,5,4,1,3,2⟩, ⟨0,5,4,2,1,3⟩, ⟨0,5,4,2,3,1⟩, ⟨0,5,4,3,1,2⟩, ⟨0,5,4,3,2,1⟩]
def permChunk_d0_1 : List P6 := [⟨1,0,2,3,4,5⟩, ⟨1,0,2,3,5,4⟩, ⟨1,0,2,4,3,5⟩, ⟨1,0,2,4,5,3⟩, ⟨1,0,2,5,3,4⟩, ⟨1,0,2,5,4,3⟩, ⟨1,0,3,2,4,5⟩, ⟨1,0,3,2,5,4⟩, ⟨1,0,3,4,2,5⟩, ⟨1,0,3,4,5,2⟩, ⟨1,0,3,5,2,4⟩, ⟨1,0,3,5,4,2⟩, ⟨1,0,4,2,3,5⟩, ⟨1,0,4,2,5,3⟩, ⟨1,0,4,3,2,5⟩, ⟨1,0,4,3,5,2⟩, ⟨1,0,4,5,2,3⟩, ⟨1,0,4,5,3,2⟩, ⟨1,0,5,2,3,4⟩, ⟨1,0,5,2,4,3⟩, ⟨1,0,5,3,2,4⟩, ⟨1,0,5,3,4,2⟩, ⟨1,0,5,4,2,3⟩, ⟨1,0,5,4,3,2⟩, ⟨1,2,0,3,4,5⟩, ⟨1,2,0,3,5,4⟩, ⟨1,2,0,4,3,5⟩, ⟨1,2,0,4,5,3⟩, ⟨1,2,0,5,3,4⟩, ⟨1,2,0,5,4,3⟩, ⟨1,2,3,0,4,5⟩, ⟨1,2,3,0,5,4⟩, ⟨1,2,3,4,0,5⟩, ⟨1,2,3,4,5,0⟩, ⟨1,2,3,5,0,4⟩, ⟨1,2,3,5,4,0⟩, ⟨1,2,4,0,3,5⟩, ⟨1,2,4,0,5,3⟩, ⟨1,2,4,3,0,5⟩, ⟨1,2,4,3,5,0⟩, ⟨1,2,4,5,0,3⟩, ⟨1,2,4,5,3,0⟩, ⟨1,2,5,0,3,4⟩, ⟨1,2,5,0,4,3⟩, ⟨1,2,5,3,0,4⟩, ⟨1,2,5,3,4,0⟩, ⟨1,2,5,4,0,3⟩, ⟨1,2,5,4,3,0⟩, ⟨1,3,0,2,4,5⟩, ⟨1,3,0,2,5,4⟩, ⟨1,3,0,4,2,5⟩, ⟨1,3,0,4,5,2⟩, ⟨1,3,0,5,2,4⟩, ⟨1,3,0,5,4,2⟩, ⟨1,3,2,0,4,5⟩, ⟨1,3,2,0,5,4⟩, ⟨1,3,2,4,0,5⟩, ⟨1,3,2,4,5,0⟩, ⟨1,3,2,5,0,4⟩, ⟨1,3,2,5,4,0⟩, ⟨1,3,4,0,2,5⟩, ⟨1,3,4,0,5,2⟩, ⟨1,3,4,2,0,5⟩, ⟨1,3,4,2,5,0⟩, ⟨1,3,4,5,0,2⟩, ⟨1,3,4,5,2,0⟩, ⟨1,3,5,0,2,4⟩, ⟨1,3,5,0,4,2⟩, ⟨1,3,5,2,0,4⟩, ⟨1,3,5,2,4,0⟩, ⟨1,3,5,4,0,2⟩, ⟨1,3,5,4,2,0⟩, ⟨1,4,0,2,3,5⟩, ⟨1,4,0,2,5,3⟩, ⟨1,4,0,3,2,5⟩, ⟨1,4,0,3,5,2⟩, ⟨1,4,0,5,2,3⟩, ⟨1,4,0,5,3,2⟩, ⟨1,4,2,0,3,5⟩, ⟨1,4,2,0,5,3⟩, ⟨1,4,2,3,0,5⟩, ⟨1,4,2,3,5,0⟩, ⟨1,4,2,5,0,3⟩, ⟨1,4,2,5,3,0⟩, ⟨1,4,3,0,2,5⟩, ⟨1,4,3,0,5,2⟩, ⟨1,4,3,2,0,5⟩, ⟨1,4,3,2,5,0⟩, ⟨1,4,3,5,0,2⟩, ⟨1,4,3,5,2,0⟩, ⟨1,4,5,0,2,3⟩, ⟨1,4,5,0,3,2⟩, ⟨1,4,5,2,0,3⟩, ⟨1,4,5,2,3,0⟩, ⟨1,4,5,3,0,2⟩, ⟨1,4,5,3,2,0⟩, ⟨1,5,0,2,3,4⟩, ⟨1,5,0,2,4,3⟩, ⟨1,5,0,3,2,4⟩, ⟨1,5,0,3,4,2⟩, ⟨1,5,0,4,2,3⟩, ⟨1,5,0,4,3,2⟩, ⟨1,5,2,0,3,4⟩, ⟨1,5,2,0,4,3⟩, ⟨1,5,2,3,0,4⟩, ⟨1,5,2,3,4,0⟩, ⟨1,5,2,4,0,3⟩, ⟨1,5,2,4,3,0⟩, ⟨1,5,3,0,2,4⟩, ⟨1,5,3,0,4,2⟩, ⟨1,5,3,2,0,4⟩, ⟨1,5,3,2,4,0⟩, ⟨1,5,3,4,0,2⟩, ⟨1,5,3,4,2,0⟩, ⟨1,5,4,0,2,3⟩, ⟨1,5,4,0,3,2⟩, ⟨1,5,4,2,0,3⟩, ⟨1,5,4,2,3,0⟩, ⟨1,5,4,3,0,2⟩, ⟨1,5,4,3,2,0⟩]
def permChunk_d0_2 : List P6 := [⟨2,0,1,3,4,5⟩, ⟨2,0,1,3,5,4⟩, ⟨2,0,1,4,3,5⟩, ⟨2,0,1,4,5,3⟩, ⟨2,0,1,5,3,4⟩, ⟨2,0,1,5,4,3⟩, ⟨2,0,3,1,4,5⟩, ⟨2,0,3,1,5,4⟩, ⟨2,0,3,4,1,5⟩, ⟨2,0,3,4,5,1⟩, ⟨2,0,3,5,1,4⟩, ⟨2,0,3,5,4,1⟩, ⟨2,0,4,1,3,5⟩, ⟨2,0,4,1,5,3⟩, ⟨2,0,4,3,1,5⟩, ⟨2,0,4,3,5,1⟩, ⟨2,0,4,5,1,3⟩, ⟨2,0,4,5,3,1⟩, ⟨2,0,5,1,3,4⟩, ⟨2,0,5,1,4,3⟩, ⟨2,0,5,3,1,4⟩, ⟨2,0,5,3,4,1⟩, ⟨2,0,5,4,1,3⟩, ⟨2,0,5,4,3,1⟩, ⟨2,1,0,3,4,5⟩, ⟨2,1,0,3,5,4⟩, ⟨2,1,0,4,3,5⟩, ⟨2,1,0,4,5,3⟩, ⟨2,1,0,5,3,4⟩, ⟨2,1,0,5,4,3⟩, ⟨2,1,3,0,4,5⟩, ⟨2,1,3,0,5,4⟩, ⟨2,1,3,4,0,5⟩, ⟨2,1,3,4,5,0⟩, ⟨2,1,3,5,0,4⟩, ⟨2,1,3,5,4,0⟩, ⟨2,1,4,0,3,5⟩, ⟨2,1,4,0,5,3⟩, ⟨2,1,4,3,0,5⟩, ⟨2,1,4,3,5,0⟩, ⟨2,1,4,5,0,3⟩, ⟨2,1,4,5,3,0⟩, ⟨2,1,5,0,3,4⟩, ⟨2,1,5,0,4,3⟩, ⟨2,1,5,3,0,4⟩, ⟨2,1,5,3,4,0⟩, ⟨2,1,5,4,0,3⟩, ⟨2,1,5,4,3,0⟩, ⟨2,3,0,1,4,5⟩, ⟨2,3,0,1,5,4⟩, ⟨2,3,0,4,1,5⟩, ⟨2,3,0,4,5,1⟩, ⟨2,3,0,5,1,4⟩, ⟨2,3,0,5,4,1⟩, ⟨2,3,1,0,4,5⟩, ⟨2,3,1,0,5,4⟩, ⟨2,3,1,4,0,5⟩, ⟨2,3,1,4,5,0⟩, ⟨2,3,1,5,0,4⟩, ⟨2,3,1,5,4,0⟩, ⟨2,3,4,0,1,5⟩, ⟨2,3,4,0,5,1⟩, ⟨2,3,4,1,0,5⟩, ⟨2,3,4,1,5,0⟩, ⟨2,3,4,5,0,1⟩, ⟨2,3,4,5,1,0⟩, ⟨2,3,5,0,1,4⟩, ⟨2,3,5,0,4,1⟩, ⟨2,3,5,1,0,4⟩, ⟨2,3,5,1,4,0⟩, ⟨2,3,5,4,0,1⟩, ⟨2,3,5,4,1,0⟩, ⟨2,4,0,1,3,5⟩, ⟨2,4,0,1,5,3⟩, ⟨2,4,0,3,1,5⟩, ⟨2,4,0,3,5,1⟩, ⟨2,4,0,5,1,3⟩, ⟨2,4,0,5,3,1⟩, ⟨2,4,1,0,3,5⟩, ⟨2,4,1,0,5,3⟩, ⟨2,4,1,3,0,5⟩, ⟨2,4,1,3,5,0⟩, ⟨2,4,1,5,0,3⟩, ⟨2,4,1,5,3,0⟩, ⟨2,4,3,0,1,5⟩, ⟨2,4,3,0,5,1⟩, ⟨2,4,3,1,0,5⟩, ⟨2,4,3,1,5,0⟩, ⟨2,4,3,5,0,1⟩, ⟨2,4,3,5,1,0⟩, ⟨2,4,5,0,1,3⟩, ⟨2,4,5,0,3,1⟩, ⟨2,4,5,1,0,3⟩, ⟨2,4,5,1,3,0⟩, ⟨2,4,5,3,0,1⟩, ⟨2,4,5,3,1,0⟩, ⟨2,5,0,1,3,4⟩, ⟨2,5,0,1,4,3⟩, ⟨2,5,0,3,1,4⟩, ⟨2,5,0,3,4,1⟩, ⟨2,5,0,4,1,3⟩, ⟨2,5,0,4,3,1⟩, ⟨2,5,1,0,3,4⟩, ⟨2,5,1,0,4,3⟩, ⟨2,5,1,3,0,4⟩, ⟨2,5,1,3,4,0⟩, ⟨2,5,1,4,0,3⟩, ⟨2,5,1,4,3,0⟩, ⟨2,5,3,0,1,4⟩, ⟨2,5,3,0,4,1⟩, ⟨2,5,3,1,0,4⟩, ⟨2,5,3,1,4,0⟩, ⟨2,5,3,4,0,1⟩, ⟨2,5,3,4,1,0⟩, ⟨2,5,4,0,1,3⟩, ⟨2,5,4,0,3,1⟩, ⟨2,5,4,1,0,3⟩, ⟨2,5,4,1,3,0⟩, ⟨2,5,4,3,0,1⟩, ⟨2,5,4,3,1,0⟩]
def permChunk_d0_3 : List P6 := [⟨3,0,1,2,4,5⟩, ⟨3,0,1,2,5,4⟩, ⟨3,0,1,4,2,5⟩, ⟨3,0,1,4,5,2⟩, ⟨3,0,1,5,2,4⟩, ⟨3,0,1,5,4,2⟩, ⟨3,0,2,1,4,5⟩, ⟨3,0,2,1,5,4⟩, ⟨3,0,2,4,1,5⟩, ⟨3,0,2,4,5,1⟩, ⟨3,0,2,5,1,4⟩, ⟨3,0,2,5,4,1⟩, ⟨3,0,4,1,2,5⟩, ⟨3,0,4,1,5,2⟩, ⟨3,0,4,2,1,5⟩, ⟨3,0,4,2,5,1⟩, ⟨3,0,4,5,1,2⟩, ⟨3,0,4,5,2,1⟩, ⟨3,0,5,1,2,4⟩, ⟨3,0,5,1,4,2⟩, ⟨3,0,5,2,1,4⟩, ⟨3,0,5,2,4,1⟩, ⟨3,0,5,4,1,2⟩, ⟨3,0,5,4,2,1⟩, ⟨3,1,0,2,4,5⟩, ⟨3,1,0,2,5,4⟩, ⟨3,1,0,4,2,5⟩, ⟨3,1,0,4,5,2⟩, ⟨3,1,0,5,2,4⟩, ⟨3,1,0,5,4,2⟩, ⟨3,1,2,0,4,5⟩, ⟨3,1,2,0,5,4⟩, ⟨3,1,2,4,0,5⟩, ⟨3,1,2,4,5,0⟩, ⟨3,1,2,5,0,4⟩, ⟨3,1,2,5,4,0⟩, ⟨3,1,4,0,2,5⟩, ⟨3,1,4,0,5,2⟩, ⟨3,1,4,2,0,5⟩, ⟨3,1,4,2,5,0⟩, ⟨3,1,4,5,0,2⟩, ⟨3,1,4,5,2,0⟩, ⟨3,1,5,0,2,4⟩, ⟨3,1,5,0,4,2⟩, ⟨3,1,5,2,0,4⟩, ⟨3,1,5,2,4,0⟩, ⟨3,1,5,4,0,2⟩, ⟨3,1,5,4,2,0⟩, ⟨3,2,0,1,4,5⟩, ⟨3,2,0,1,5,4⟩, ⟨3,2,0,4,1,5⟩, ⟨3,2,0,4,5,1⟩, ⟨3,2,0,5,1,4⟩, ⟨3,2,0,5,4,1⟩, ⟨3,2,1,0,4,5⟩, ⟨3,2,1,0,5,4⟩, ⟨3,2,1,4,0,5⟩, ⟨3,2,1,4,5,0⟩, ⟨3,2,1,5,0,4⟩, ⟨3,2,1,5,4,0⟩, ⟨3,2,4,0,1,5⟩, ⟨3,2,4,0,5,1⟩, ⟨3,2,4,1,0,5⟩, ⟨3,2,4,1,5,0⟩, ⟨3,2,4,5,0,1⟩, ⟨3,2,4,5,1,0⟩, ⟨3,2,5,0,1,4⟩, ⟨3,2,5,0,4,1⟩, ⟨3,2,5,1,0,4⟩, ⟨3,2,5,1,4,0⟩, ⟨3,2,5,4,0,1⟩, ⟨3,2,5,4,1,0⟩, ⟨3,4,0,1,2,5⟩, ⟨3,4,0,1,5,2⟩, ⟨3,4,0,2,1,5⟩, ⟨3,4,0,2,5,1⟩, ⟨3,4,0,5,1,2⟩, ⟨3,4,0,5,2,1⟩, ⟨3,4,1,0,2,5⟩, ⟨3,4,1,0,5,2⟩, ⟨3,4,1,2,0,5⟩, ⟨3,4,1,2,5,0⟩, ⟨3,4,1,5,0,2⟩, ⟨3,4,1,5,2,0⟩, ⟨3,4,2,0,1,5⟩, ⟨3,4,2,0,5,1⟩, ⟨3,4,2,1,0,5⟩, ⟨3,4,2,1,5,0⟩, ⟨3,4,2,5,0,1⟩, ⟨3,4,2,5,1,0⟩, ⟨3,4,5,0,1,2⟩, ⟨3,4,5,0,2,1⟩, ⟨3,4,5,1,0,2⟩, ⟨3,4,5,1,2,0⟩, ⟨3,4,5,2,0,1⟩, ⟨3,4,5,2,1,0⟩, ⟨3,5,0,1,2,4⟩, ⟨3,5,0,1,4,2⟩, ⟨3,5,0,2,1,4⟩, ⟨3,5,0,2,4,1⟩, ⟨3,5,0,4,1,2⟩, ⟨3,5,0,4,2,1⟩, ⟨3,5,1,0,2,4⟩, ⟨3,5,1,0,4,2⟩, ⟨3,5,1,2,0,4⟩, ⟨3,5,1,2,4,0⟩, ⟨3,5,1,4,0,2⟩, ⟨3,5,1,4,2,0⟩, ⟨3,5,2,0,1,4⟩, ⟨3,5,2,0,4,1⟩, ⟨3,5,2,1,0,4⟩, ⟨3,5,2,1,4,0⟩, ⟨3,5,2,4,0,1⟩, ⟨3,5,2,4,1,0⟩, ⟨3,5,4,0,1,2⟩, ⟨3,5,4,0,2,1⟩, ⟨3,5,4,1,0,2⟩, ⟨3,5,4,1,2,0⟩, ⟨3,5,4,2,0,1⟩, ⟨3,5,4,2,1,0⟩]
def permChunk_d0_4 : List P6 := [⟨4,0,1,2,3,5⟩, ⟨4,0,1,2,5,3⟩, ⟨4,0,1,3,2,5⟩, ⟨4,0,1,3,5,2⟩, ⟨4,0,1,5,2,3⟩, ⟨4,0,1,5,3,2⟩, ⟨4,0,2,1,3,5⟩, ⟨4,0,2,1,5,3⟩, ⟨4,0,2,3,1,5⟩, ⟨4,0,2,3,5,1⟩, ⟨4,0,2,5,1,3⟩, ⟨4,0,2,5,3,1⟩, ⟨4,0,3,1,2,5⟩, ⟨4,0,3,1,5,2⟩, ⟨4,0,3,2,1,5⟩, ⟨4,0,3,2,5,1⟩, ⟨4,0,3,5,1,2⟩, ⟨4,0,3,5,2,1⟩, ⟨4,0,5,1,2,3⟩, ⟨4,0,5,1,3,2⟩, ⟨4,0,5,2,1,3⟩, ⟨4,0,5,2,3,1⟩, ⟨4,0,5,3,1,2⟩, ⟨4,0,5,3,2,1⟩, ⟨4,1,0,2,3,5⟩, ⟨4,1,0,2,5,3⟩, ⟨4,1,0,3,2,5⟩, ⟨4,1,0,3,5,2⟩, ⟨4,1,0,5,2,3⟩, ⟨4,1,0,5,3,2⟩, ⟨4,1,2,0,3,5⟩, ⟨4,1,2,0,5,3⟩, ⟨4,1,2,3,0,5⟩, ⟨4,1,2,3,5,0⟩, ⟨4,1,2,5,0,3⟩, ⟨4,1,2,5,3,0⟩, ⟨4,1,3,0,2,5⟩, ⟨4,1,3,0,5,2⟩, ⟨4,1,3,2,0,5⟩, ⟨4,1,3,2,5,0⟩, ⟨4,1,3,5,0,2⟩, ⟨4,1,3,5,2,0⟩, ⟨4,1,5,0,2,3⟩, ⟨4,1,5,0,3,2⟩, ⟨4,1,5,2,0,3⟩, ⟨4,1,5,2,3,0⟩, ⟨4,1,5,3,0,2⟩, ⟨4,1,5,3,2,0⟩, ⟨4,2,0,1,3,5⟩, ⟨4,2,0,1,5,3⟩, ⟨4,2,0,3,1,5⟩, ⟨4,2,0,3,5,1⟩, ⟨4,2,0,5,1,3⟩, ⟨4,2,0,5,3,1⟩, ⟨4,2,1,0,3,5⟩, ⟨4,2,1,0,5,3⟩, ⟨4,2,1,3,0,5⟩, ⟨4,2,1,3,5,0⟩, ⟨4,2,1,5,0,3⟩, ⟨4,2,1,5,3,0⟩, ⟨4,2,3,0,1,5⟩, ⟨4,2,3,0,5,1⟩, ⟨4,2,3,1,0,5⟩, ⟨4,2,3,1,5,0⟩, ⟨4,2,3,5,0,1⟩, ⟨4,2,3,5,1,0⟩, ⟨4,2,5,0,1,3⟩, ⟨4,2,5,0,3,1⟩, ⟨4,2,5,1,0,3⟩, ⟨4,2,5,1,3,0⟩, ⟨4,2,5,3,0,1⟩, ⟨4,2,5,3,1,0⟩, ⟨4,3,0,1,2,5⟩, ⟨4,3,0,1,5,2⟩, ⟨4,3,0,2,1,5⟩, ⟨4,3,0,2,5,1⟩, ⟨4,3,0,5,1,2⟩, ⟨4,3,0,5,2,1⟩, ⟨4,3,1,0,2,5⟩, ⟨4,3,1,0,5,2⟩, ⟨4,3,1,2,0,5⟩, ⟨4,3,1,2,5,0⟩, ⟨4,3,1,5,0,2⟩, ⟨4,3,1,5,2,0⟩, ⟨4,3,2,0,1,5⟩, ⟨4,3,2,0,5,1⟩, ⟨4,3,2,1,0,5⟩, ⟨4,3,2,1,5,0⟩, ⟨4,3,2,5,0,1⟩, ⟨4,3,2,5,1,0⟩, ⟨4,3,5,0,1,2⟩, ⟨4,3,5,0,2,1⟩, ⟨4,3,5,1,0,2⟩, ⟨4,3,5,1,2,0⟩, ⟨4,3,5,2,0,1⟩, ⟨4,3,5,2,1,0⟩, ⟨4,5,0,1,2,3⟩, ⟨4,5,0,1,3,2⟩, ⟨4,5,0,2,1,3⟩, ⟨4,5,0,2,3,1⟩, ⟨4,5,0,3,1,2⟩, ⟨4,5,0,3,2,1⟩, ⟨4,5,1,0,2,3⟩, ⟨4,5,1,0,3,2⟩, ⟨4,5,1,2,0,3⟩, ⟨4,5,1,2,3,0⟩, ⟨4,5,1,3,0,2⟩, ⟨4,5,1,3,2,0⟩, ⟨4,5,2,0,1,3⟩, ⟨4,5,2,0,3,1⟩, ⟨4,5,2,1,0,3⟩, ⟨4,5,2,1,3,0⟩, ⟨4,5,2,3,0,1⟩, ⟨4,5,2,3,1,0⟩, ⟨4,5,3,0,1,2⟩, ⟨4,5,3,0,2,1⟩, ⟨4,5,3,1,0,2⟩, ⟨4,5,3,1,2,0⟩, ⟨4,5,3,2,0,1⟩, ⟨4,5,3,2,1,0⟩]
def permChunk_d0_5 : List P6 := [⟨5,0,1,2,3,4⟩, ⟨5,0,1,2,4,3⟩, ⟨5,0,1,3,2,4⟩, ⟨5,0,1,3,4,2⟩, ⟨5,0,1,4,2,3⟩, ⟨5,0,1,4,3,2⟩, ⟨5,0,2,1,3,4⟩, ⟨5,0,2,1,4,3⟩, ⟨5,0,2,3,1,4⟩, ⟨5,0,2,3,4,1⟩, ⟨5,0,2,4,1,3⟩, ⟨5,0,2,4,3,1⟩, ⟨5,0,3,1,2,4⟩, ⟨5,0,3,1,4,2⟩, ⟨5,0,3,2,1,4⟩, ⟨5,0,3,2,4,1⟩, ⟨5,0,3,4,1,2⟩, ⟨5,0,3,4,2,1⟩, ⟨5,0,4,1,2,3⟩, ⟨5,0,4,1,3,2⟩, ⟨5,0,4,2,1,3⟩, ⟨5,0,4,2,3,1⟩, ⟨5,0,4,3,1,2⟩, ⟨5,0,4,3,2,1⟩, ⟨5,1,0,2,3,4⟩, ⟨5,1,0,2,4,3⟩, ⟨5,1,0,3,2,4⟩, ⟨5,1,0,3,4,2⟩, ⟨5,1,0,4,2,3⟩, ⟨5,1,0,4,3,2⟩, ⟨5,1,2,0,3,4⟩, ⟨5,1,2,0,4,3⟩, ⟨5,1,2,3,0,4⟩, ⟨5,1,2,3,4,0⟩, ⟨5,1,2,4,0,3⟩, ⟨5,1,2,4,3,0⟩, ⟨5,1,3,0,2,4⟩, ⟨5,1,3,0,4,2⟩, ⟨5,1,3,2,0,4⟩, ⟨5,1,3,2,4,0⟩, ⟨5,1,3,4,0,2⟩, ⟨5,1,3,4,2,0⟩, ⟨5,1,4,0,2,3⟩, ⟨5,1,4,0,3,2⟩, ⟨5,1,4,2,0,3⟩, ⟨5,1,4,2,3,0⟩, ⟨5,1,4,3,0,2⟩, ⟨5,1,4,3,2,0⟩, ⟨5,2,0,1,3,4⟩, ⟨5,2,0,1,4,3⟩, ⟨5,2,0,3,1,4⟩, ⟨5,2,0,3,4,1⟩, ⟨5,2,0,4,1,3⟩, ⟨5,2,0,4,3,1⟩, ⟨5,2,1,0,3,4⟩, ⟨5,2,1,0,4,3⟩, ⟨5,2,1,3,0,4⟩, ⟨5,2,1,3,4,0⟩, ⟨5,2,1,4,0,3⟩, ⟨5,2,1,4,3,0⟩, ⟨5,2,3,0,1,4⟩, ⟨5,2,3,0,4,1⟩, ⟨5,2,3,1,0,4⟩, ⟨5,2,3,1,4,0⟩, ⟨5,2,3,4,0,1⟩, ⟨5,2,3,4,1,0⟩, ⟨5,2,4,0,1,3⟩, ⟨5,2,4,0,3,1⟩, ⟨5,2,4,1,0,3⟩, ⟨5,2,4,1,3,0⟩, ⟨5,2,4,3,0,1⟩, ⟨5,2,4,3,1,0⟩, ⟨5,3,0,1,2,4⟩, ⟨5,3,0,1,4,2⟩, ⟨5,3,0,2,1,4⟩, ⟨5,3,0,2,4,1⟩, ⟨5,3,0,4,1,2⟩, ⟨5,3,0,4,2,1⟩, ⟨5,3,1,0,2,4⟩, ⟨5,3,1,0,4,2⟩, ⟨5,3,1,2,0,4⟩, ⟨5,3,1,2,4,0⟩, ⟨5,3,1,4,0,2⟩, ⟨5,3,1,4,2,0⟩, ⟨5,3,2,0,1,4⟩, ⟨5,3,2,0,4,1⟩, ⟨5,3,2,1,0,4⟩, ⟨5,3,2,1,4,0⟩, ⟨5,3,2,4,0,1⟩, ⟨5,3,2,4,1,0⟩, ⟨5,3,4,0,1,2⟩, ⟨5,3,4,0,2,1⟩, ⟨5,3,4,1,0,2⟩, ⟨5,3,4,1,2,0⟩, ⟨5,3,4,2,0,1⟩, ⟨5,3,4,2,1,0⟩, ⟨5,4,0,1,2,3⟩, ⟨5,4,0,1,3,2⟩, ⟨5,4,0,2,1,3⟩, ⟨5,4,0,2,3,1⟩, ⟨5,4,0,3,1,2⟩, ⟨5,4,0,3,2,1⟩, ⟨5,4,1,0,2,3⟩, ⟨5,4,1,0,3,2⟩, ⟨5,4,1,2,0,3⟩, ⟨5,4,1,2,3,0⟩, ⟨5,4,1,3,0,2⟩, ⟨5,4,1,3,2,0⟩, ⟨5,4,2,0,1,3⟩, ⟨5,4,2,0,3,1⟩, ⟨5,4,2,1,0,3⟩, ⟨5,4,2,1,3,0⟩, ⟨5,4,2,3,0,1⟩, ⟨5,4,2,3,1,0⟩, ⟨5,4,3,0,1,2⟩, ⟨5,4,3,0,2,1⟩, ⟨5,4,3,1,0,2⟩, ⟨5,4,3,1,2,0⟩, ⟨5,4,3,2,0,1⟩, ⟨5,4,3,2,1,0⟩]
def permChunks_d0 : List (List P6) := [permChunk_d0_0, permChunk_d0_1, permChunk_d0_2, permChunk_d0_3, permChunk_d0_4, permChunk_d0_5]
set_option maxRecDepth 2048 in
lemma checkPermChunks_d0 : checkPermChunks 0 permChunks_d0 = true := by rfl

def permChunk_d1_0 : List P6 := [⟨0,1,2,3,4,5⟩, ⟨0,1,2,3,5,4⟩, ⟨0,1,2,4,3,5⟩, ⟨0,1,2,4,5,3⟩, ⟨0,1,2,5,3,4⟩, ⟨0,1,2,5,4,3⟩, ⟨0,1,3,2,4,5⟩, ⟨0,1,3,2,5,4⟩, ⟨0,1,3,4,2,5⟩, ⟨0,1,3,4,5,2⟩, ⟨0,1,3,5,2,4⟩, ⟨0,1,3,5,4,2⟩, ⟨0,1,4,2,3,5⟩, ⟨0,1,4,2,5,3⟩, ⟨0,1,4,3,2,5⟩, ⟨0,1,4,3,5,2⟩, ⟨0,1,4,5,2,3⟩, ⟨0,1,4,5,3,2⟩, ⟨0,1,5,2,3,4⟩, ⟨0,1,5,2,4,3⟩, ⟨0,1,5,3,2,4⟩, ⟨0,1,5,3,4,2⟩, ⟨0,1,5,4,2,3⟩, ⟨0,1,5,4,3,2⟩, ⟨0,2,1,3,4,5⟩, ⟨0,2,1,3,5,4⟩, ⟨0,2,1,4,3,5⟩, ⟨0,2,1,4,5,3⟩, ⟨0,2,1,5,3,4⟩, ⟨0,2,1,5,4,3⟩, ⟨0,2,3,1,4,5⟩, ⟨0,2,3,1,5,4⟩, ⟨0,2,3,4,1,5⟩, ⟨0,2,3,4,5,1⟩, ⟨0,2,3,5,1,4⟩, ⟨0,2,3,5,4,1⟩, ⟨0,2,4,1,3,5⟩, ⟨0,2,4,1,5,3⟩, ⟨0,2,4,3,1,5⟩, ⟨0,2,4,3,5,1⟩, ⟨0,2,4,5,1,3⟩, ⟨0,2,4,5,3,1⟩, ⟨0,2,5,1,3,4⟩, ⟨0,2,5,1,4,3⟩, ⟨0,2,5,3,1,4⟩, ⟨0,2,5,3,4,1⟩, ⟨0,2,5,4,1,3⟩, ⟨0,2,5,4,3,1⟩, ⟨0,3,1,2,4,5⟩, ⟨0,3,1,2,5,4⟩, ⟨0,3,1,4,2,5⟩, ⟨0,3,1,4,5,2⟩, ⟨0,3,1,5,2,4⟩, ⟨0,3,1,5,4,2⟩, ⟨0,3,2,1,4,5⟩, ⟨0,3,2,1,5,4⟩, ⟨0,3,2,4,1,5⟩, ⟨0,3,2,4,5,1⟩, ⟨0,3,2,5,1,4⟩, ⟨0,3,2,5,4,1⟩, ⟨0,3,4,1,2,5⟩, ⟨0,3,4,1,5,2⟩, ⟨0,3,4,2,1,5⟩, ⟨0,3,4,2,5,1⟩, ⟨0,3,4,5,1,2⟩, ⟨0,3,4,5,2,1⟩, ⟨0,3,5,1,2,4⟩, ⟨0,3,5,1,4,2⟩, ⟨0,3,5,2,1,4⟩, ⟨0,3,5,2,4,1⟩, ⟨0,3,5,4,1,2⟩, ⟨0,3,5,4,2,1⟩, ⟨0,4,1,2,3,5⟩, ⟨0,4,1,2,5,3⟩, ⟨0,4,1,3,2,5⟩, ⟨0,4,1,3,5,2⟩, ⟨0,4,1,5,2,3⟩, ⟨0,4,1,5,3,2⟩, ⟨0,4,2,1,3,5⟩, ⟨0,4,2,1,5,3⟩, ⟨0,4,2,3,1,5⟩, ⟨0,4,2,3,5,1⟩, ⟨0,4,2,5,1,3⟩, ⟨0,4,2,5,3,1⟩, ⟨0,4,3,1,2,5⟩, ⟨0,4,3,1,5,2⟩, ⟨0,4,3,2,1,5⟩, ⟨0,4,3,2,5,1⟩, ⟨0,4,3,5,1,2⟩, ⟨0,4,3,5,2,1⟩, ⟨0,4,5,1,2,3⟩, ⟨0,4,5,1,3,2⟩, ⟨0,4,5,2,1,3⟩, ⟨0,4,5,2,3,1⟩, ⟨0,4,5,3,1,2⟩, ⟨0,4,5,3,2,1⟩, ⟨0,5,1,2,3,4⟩, ⟨0,5,1,2,4,3⟩, ⟨0,5,1,3,2,4⟩, ⟨0,5,1,3,4,2⟩, ⟨0,5,1,4,2,3⟩, ⟨0,5,1,4,3,2⟩, ⟨0,5,2,1,3,4⟩, ⟨0,5,2,1,4,3⟩, ⟨0,5,2,3,1,4⟩, ⟨0,5,2,3,4,1⟩, ⟨0,5,2,4,1,3⟩, ⟨0,5,2,4,3,1⟩, ⟨0,5,3,1,2,4⟩, ⟨0,5,3,1,4,2⟩, ⟨0,5,3,2,1,4⟩, ⟨0,5,3,2,4,1⟩, ⟨0,5,3,4,1,2⟩, ⟨0,5,3,4,2,1⟩, ⟨0,5,4,1,2,3⟩, ⟨0,5,4,1,3,2⟩, ⟨0,5,4,2,1,3⟩, ⟨0,5,4,2,3,1⟩, ⟨0,5,4,3,1,2⟩, ⟨0,5,4,3,2,1⟩]
def permChunks_d1 : List (List P6) := [permChunk_d1_0]
lemma checkPermChunks_d1 : checkPermChunks 1 permChunks_d1 = true := by rfl

def permChunk_d2_0 : List P6 := [⟨0,1,2,3,4,5⟩, ⟨0,1,2,3,5,4⟩, ⟨0,1,2,4,3,5⟩, ⟨0,1,2,4,5,3⟩, ⟨0,1,2,5,3,4⟩, ⟨0,1,2,5,4,3⟩, ⟨0,1,3,2,4,5⟩, ⟨0,1,3,2,5,4⟩, ⟨0,1,3,4,2,5⟩, ⟨0,1,3,4,5,2⟩, ⟨0,1,3,5,2,4⟩, ⟨0,1,3,5,4,2⟩, ⟨0,1,4,2,3,5⟩, ⟨0,1,4,2,5,3⟩, ⟨0,1,4,3,2,5⟩, ⟨0,1,4,3,5,2⟩, ⟨0,1,4,5,2,3⟩, ⟨0,1,4,5,3,2⟩, ⟨0,1,5,2,3,4⟩, ⟨0,1,5,2,4,3⟩, ⟨0,1,5,3,2,4⟩, ⟨0,1,5,3,4,2⟩, ⟨0,1,5,4,2,3⟩, ⟨0,1,5,4,3,2⟩, ⟨1,0,2,3,4,5⟩, ⟨1,0,2,3,5,4⟩, ⟨1,0,2,4,3,5⟩, ⟨1,0,2,4,5,3⟩, ⟨1,0,2,5,3,4⟩, ⟨1,0,2,5,4,3⟩, ⟨1,0,3,2,4,5⟩, ⟨1,0,3,2,5,4⟩, ⟨1,0,3,4,2,5⟩, ⟨1,0,3,4,5,2⟩, ⟨1,0,3,5,2,4⟩, ⟨1,0,3,5,4,2⟩, ⟨1,0,4,2,3,5⟩, ⟨1,0,4,2,5,3⟩, ⟨1,0,4,3,2,5⟩, ⟨1,0,4,3,5,2⟩, ⟨1,0,4,5,2,3⟩, ⟨1,0,4,5,3,2⟩, ⟨1,0,5,2,3,4⟩, ⟨1,0,5,2,4,3⟩, ⟨1,0,5,3,2,4⟩, ⟨1,0,5,3,4,2⟩, ⟨1,0,5,4,2,3⟩, ⟨1,0,5,4,3,2⟩]
def permChunks_d2 : List (List P6) := [permChunk_d2_0]
lemma checkPermChunks_d2 : checkPermChunks 2 permChunks_d2 = true := by rfl

def permChunk_d3_0 : List P6 := [⟨0,1,2,3,4,5⟩, ⟨0,1,2,3,5,4⟩, ⟨0,1,2,4,3,5⟩, ⟨0,1,2,4,5,3⟩, ⟨0,1,2,5,3,4⟩, ⟨0,1,2,5,4,3⟩, ⟨0,2,1,3,4,5⟩, ⟨0,2,1,3,5,4⟩, ⟨0,2,1,4,3,5⟩, ⟨0,2,1,4,5,3⟩, ⟨0,2,1,5,3,4⟩, ⟨0,2,1,5,4,3⟩, ⟨1,0,2,3,4,5⟩, ⟨1,0,2,3,5,4⟩, ⟨1,0,2,4,3,5⟩, ⟨1,0,2,4,5,3⟩, ⟨1,0,2,5,3,4⟩, ⟨1,0,2,5,4,3⟩, ⟨1,2,0,3,4,5⟩, ⟨1,2,0,3,5,4⟩, ⟨1,2,0,4,3,5⟩, ⟨1,2,0,4,5,3⟩, ⟨1,2,0,5,3,4⟩, ⟨1,2,0,5,4,3⟩, ⟨2,0,1,3,4,5⟩, ⟨2,0,1,3,5,4⟩, ⟨2,0,1,4,3,5⟩, ⟨2,0,1,4,5,3⟩, ⟨2,0,1,5,3,4⟩, ⟨2,0,1,5,4,3⟩, ⟨2,1,0,3,4,5⟩, ⟨2,1,0,3,5,4⟩, ⟨2,1,0,4,3,5⟩, ⟨2,1,0,4,5,3⟩, ⟨2,1,0,5,3,4⟩, ⟨2,1,0,5,4,3⟩]
def permChunks_d3 : List (List P6) := [permChunk_d3_0]
lemma checkPermChunks_d3 : checkPermChunks 3 permChunks_d3 = true := by rfl

def permChunk_d4_0 : List P6 := [⟨0,1,2,3,4,5⟩, ⟨0,1,2,3,5,4⟩, ⟨0,1,3,2,4,5⟩, ⟨0,1,3,2,5,4⟩, ⟨0,2,1,3,4,5⟩, ⟨0,2,1,3,5,4⟩, ⟨0,2,3,1,4,5⟩, ⟨0,2,3,1,5,4⟩, ⟨0,3,1,2,4,5⟩, ⟨0,3,1,2,5,4⟩, ⟨0,3,2,1,4,5⟩, ⟨0,3,2,1,5,4⟩, ⟨1,0,2,3,4,5⟩, ⟨1,0,2,3,5,4⟩, ⟨1,0,3,2,4,5⟩, ⟨1,0,3,2,5,4⟩, ⟨1,2,0,3,4,5⟩, ⟨1,2,0,3,5,4⟩, ⟨1,2,3,0,4,5⟩, ⟨1,2,3,0,5,4⟩, ⟨1,3,0,2,4,5⟩, ⟨1,3,0,2,5,4⟩, ⟨1,3,2,0,4,5⟩, ⟨1,3,2,0,5,4⟩, ⟨2,0,1,3,4,5⟩, ⟨2,0,1,3,5,4⟩, ⟨2,0,3,1,4,5⟩, ⟨2,0,3,1,5,4⟩, ⟨2,1,0,3,4,5⟩, ⟨2,1,0,3,5,4⟩, ⟨2,1,3,0,4,5⟩, ⟨2,1,3,0,5,4⟩, ⟨2,3,0,1,4,5⟩, ⟨2,3,0,1,5,4⟩, ⟨2,3,1,0,4,5⟩, ⟨2,3,1,0,5,4⟩, ⟨3,0,1,2,4,5⟩, ⟨3,0,1,2,5,4⟩, ⟨3,0,2,1,4,5⟩, ⟨3,0,2,1,5,4⟩, ⟨3,1,0,2,4,5⟩, ⟨3,1,0,2,5,4⟩, ⟨3,1,2,0,4,5⟩, ⟨3,1,2,0,5,4⟩, ⟨3,2,0,1,4,5⟩, ⟨3,2,0,1,5,4⟩, ⟨3,2,1,0,4,5⟩, ⟨3,2,1,0,5,4⟩]
def permChunks_d4 : List (List P6) := [permChunk_d4_0]
lemma checkPermChunks_d4 : checkPermChunks 4 permChunks_d4 = true := by rfl

def permChunk_d5_0 : List P6 := [⟨0,1,2,3,4,5⟩, ⟨0,1,2,4,3,5⟩, ⟨0,1,3,2,4,5⟩, ⟨0,1,3,4,2,5⟩, ⟨0,1,4,2,3,5⟩, ⟨0,1,4,3,2,5⟩, ⟨0,2,1,3,4,5⟩, ⟨0,2,1,4,3,5⟩, ⟨0,2,3,1,4,5⟩, ⟨0,2,3,4,1,5⟩, ⟨0,2,4,1,3,5⟩, ⟨0,2,4,3,1,5⟩, ⟨0,3,1,2,4,5⟩, ⟨0,3,1,4,2,5⟩, ⟨0,3,2,1,4,5⟩, ⟨0,3,2,4,1,5⟩, ⟨0,3,4,1,2,5⟩, ⟨0,3,4,2,1,5⟩, ⟨0,4,1,2,3,5⟩, ⟨0,4,1,3,2,5⟩, ⟨0,4,2,1,3,5⟩, ⟨0,4,2,3,1,5⟩, ⟨0,4,3,1,2,5⟩, ⟨0,4,3,2,1,5⟩, ⟨1,0,2,3,4,5⟩, ⟨1,0,2,4,3,5⟩, ⟨1,0,3,2,4,5⟩, ⟨1,0,3,4,2,5⟩, ⟨1,0,4,2,3,5⟩, ⟨1,0,4,3,2,5⟩, ⟨1,2,0,3,4,5⟩, ⟨1,2,0,4,3,5⟩, ⟨1,2,3,0,4,5⟩, ⟨1,2,3,4,0,5⟩, ⟨1,2,4,0,3,5⟩, ⟨1,2,4,3,0,5⟩, ⟨1,3,0,2,4,5⟩, ⟨1,3,0,4,2,5⟩, ⟨1,3,2,0,4,5⟩, ⟨1,3,2,4,0,5⟩, ⟨1,3,4,0,2,5⟩, ⟨1,3,4,2,0,5⟩, ⟨1,4,0,2,3,5⟩, ⟨1,4,0,3,2,5⟩, ⟨1,4,2,0,3,5⟩, ⟨1,4,2,3,0,5⟩, ⟨1,4,3,0,2,5⟩, ⟨1,4,3,2,0,5⟩, ⟨2,0,1,3,4,5⟩, ⟨2,0,1,4,3,5⟩, ⟨2,0,3,1,4,5⟩, ⟨2,0,3,4,1,5⟩, ⟨2,0,4,1,3,5⟩, ⟨2,0,4,3,1,5⟩, ⟨2,1,0,3,4,5⟩, ⟨2,1,0,4,3,5⟩, ⟨2,1,3,0,4,5⟩, ⟨2,1,3,4,0,5⟩, ⟨2,1,4,0,3,5⟩, ⟨2,1,4,3,0,5⟩, ⟨2,3,0,1,4,5⟩, ⟨2,3,0,4,1,5⟩, ⟨2,3,1,0,4,5⟩, ⟨2,3,1,4,0,5⟩, ⟨2,3,4,0,1,5⟩, ⟨2,3,4,1,0,5⟩, ⟨2,4,0,1,3,5⟩, ⟨2,4,0,3,1,5⟩, ⟨2,4,1,0,3,5⟩, ⟨2,4,1,3,0,5⟩, ⟨2,4,3,0,1,5⟩, ⟨2,4,3,1,0,5⟩, ⟨3,0,1,2,4,5⟩, ⟨3,0,1,4,2,5⟩, ⟨3,0,2,1,4,5⟩, ⟨3,0,2,4,1,5⟩, ⟨3,0,4,1,2,5⟩, ⟨3,0,4,2,1,5⟩, ⟨3,1,0,2,4,5⟩, ⟨3,1,0,4,2,5⟩, ⟨3,1,2,0,4,5⟩, ⟨3,1,2,4,0,5⟩, ⟨3,1,4,0,2,5⟩, ⟨3,1,4,2,0,5⟩, ⟨3,2,0,1,4,5⟩, ⟨3,2,0,4,1,5⟩, ⟨3,2,1,0,4,5⟩, ⟨3,2,1,4,0,5⟩, ⟨3,2,4,0,1,5⟩, ⟨3,2,4,1,0,5⟩, ⟨3,4,0,1,2,5⟩, ⟨3,4,0,2,1,5⟩, ⟨3,4,1,0,2,5⟩, ⟨3,4,1,2,0,5⟩, ⟨3,4,2,0,1,5⟩, ⟨3,4,2,1,0,5⟩, ⟨4,0,1,2,3,5⟩, ⟨4,0,1,3,2,5⟩, ⟨4,0,2,1,3,5⟩, ⟨4,0,2,3,1,5⟩, ⟨4,0,3,1,2,5⟩, ⟨4,0,3,2,1,5⟩, ⟨4,1,0,2,3,5⟩, ⟨4,1,0,3,2,5⟩, ⟨4,1,2,0,3,5⟩, ⟨4,1,2,3,0,5⟩, ⟨4,1,3,0,2,5⟩, ⟨4,1,3,2,0,5⟩, ⟨4,2,0,1,3,5⟩, ⟨4,2,0,3,1,5⟩, ⟨4,2,1,0,3,5⟩, ⟨4,2,1,3,0,5⟩, ⟨4,2,3,0,1,5⟩, ⟨4,2,3,1,0,5⟩, ⟨4,3,0,1,2,5⟩, ⟨4,3,0,2,1,5⟩, ⟨4,3,1,0,2,5⟩, ⟨4,3,1,2,0,5⟩, ⟨4,3,2,0,1,5⟩, ⟨4,3,2,1,0,5⟩]
def permChunks_d5 : List (List P6) := [permChunk_d5_0]
lemma checkPermChunks_d5 : checkPermChunks 5 permChunks_d5 = true := by rfl


def checkTableEntry (d0 fuel : Nat) (red : Bool) (chunks : List (List P6))
    (entry : Nat × Nat × Fin 15 × Strat) : Bool :=
  let (r, orbSz, mIdx, st) := entry
  let gOrd := d0.factorial * (6 - d0).factorial
  decide (r < 32768) &&
  decide (gOrd % orbSz = 0) &&
  checkOrbitStab chunks r (gOrd / orbSz) &&
  checkStrat fuel (r + topMask d0) 0 mIdx red st

def checkTableChunk (d0 k fuel : Nat) (red : Bool) (chunks : List (List P6))
    (entries : List (Nat × Nat × Fin 15 × Strat)) : Bool :=
  entries.all (fun e => decide (popcount15 e.1 = k) && checkTableEntry d0 fuel red chunks e)

lemma table_win_of_chunks {d0 rO fuel : Nat} (hd : d0 ≤ 6) (hrO : d0 ≤ rO) (red : Bool)
    {chunks : List (List P6)} (hperm : checkPermChunks d0 chunks = true)
    {entries : List (Nat × Nat × Fin 15 × Strat)}
    (hsort : isStrictlySorted (entries.map Prod.fst) = true)
    (hsum : (entries.map (fun e => e.2.1)).sum = Nat.choose 15 (rO - d0))
    (hall : ∀ e ∈ entries, popcount15 e.1 = rO - d0 ∧ checkTableEntry d0 fuel red chunks e = true) :
    ∀ (φ : O0Emb) (FO : Finset E11),
      FO ⊆ cliqueEdges O0 →
      (cliqueEdges O0 \ FO).card = rO →
      (∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ (cliqueEdges O0 \ FO) ↔ i.val < d0) →
      ∃ (M : Matching6 (φ.f 6)) (steps : Nat), o0Win M steps red FO ∅ := by
  intro φ FO hFO hcardRO htop
  set RO := cliqueEdges O0 \ FO
  let pairs := entries.map (fun e => (e.1, e.2.1))
  have hsort_p : isStrictlySorted (pairs.map Prod.fst) = true := by
    simpa [pairs, List.map_map, Function.comp_def] using hsort
  have hsum_p : (pairs.map Prod.snd).sum = Nat.choose 15 (rO - d0) := by
    simpa [pairs, List.map_map, Function.comp_def] using hsum
  have hreps : ∀ p ∈ pairs,
      p.1 < 32768 ∧ popcount15 p.1 = rO - d0 ∧
      p.2 ∣ d0.factorial * (6 - d0).factorial ∧
      checkOrbitStab chunks p.1 (d0.factorial * (6 - d0).factorial / p.2) = true := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    have ⟨hpop, hchk⟩ := hall e he
    unfold checkTableEntry at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨hchk.1.1.1, hpop, Nat.dvd_of_mod_eq_zero hchk.1.1.2, hchk.1.2⟩
  -- Compute popcount15 (φ.mask RO % 32768) = rO - d0
  have hpop_m : popcount15 (φ.mask RO % 32768) = rO - d0 := by
    have hsplit : φ.mask RO =
        (∑ k : Fin 15, if φ.edge ⟨k.val, by omega⟩ ∈ RO then 2 ^ k.val else 0) +
        (∑ i : Fin 6, if φ.edge ⟨15 + i.val, by omega⟩ ∈ RO then 2 ^ (15 + i.val) else 0) := by
      unfold O0Emb.mask
      simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using
        Fin.sum_univ_add (a := 15) (b := 6) (f := fun x : Fin 21 => if φ.edge x ∈ RO then 2 ^ x.val else 0)
    have hmod : φ.mask RO % 32768 =
        ∑ k : Fin 15, if φ.edge ⟨k.val, by omega⟩ ∈ RO then 2 ^ k.val else 0 := by
      rw [hsplit]
      have hlt : (∑ k : Fin 15, if φ.edge ⟨k.val, by omega⟩ ∈ RO then 2 ^ k.val else 0) < 32768 := by
        calc _ ≤ ∑ k : Fin 15, 2 ^ k.val := by apply Finset.sum_le_sum; intro k _; split_ifs <;> simp
          _ < 32768 := by decide
      have hdvd : 32768 ∣ ∑ i : Fin 6, if φ.edge ⟨15 + i.val, by omega⟩ ∈ RO then 2 ^ (15 + i.val) else 0 := by
        apply Finset.dvd_sum; intro i _
        split_ifs
        · rw [pow_add]; exact dvd_mul_right (2 ^ 15) _
        · exact dvd_zero _
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hbit : ∀ k : Fin 15, bitAt (φ.mask RO % 32768) k.val = decide (φ.edge ⟨k.val, by omega⟩ ∈ RO) := by
      intro k; rw [hmod]; exact bitAt_sum_fin (fun j : Fin 15 => φ.edge ⟨j.val, by omega⟩ ∈ RO) k
    have hcard_all : RO.card =
        (∑ k : Fin 15, if φ.edge ⟨k.val, by omega⟩ ∈ RO then 1 else 0) +
        (∑ i : Fin 6, if φ.edge ⟨15 + i.val, by omega⟩ ∈ RO then 1 else 0) := by
      have hbij : RO.card = (Finset.univ.filter (fun k : Fin 21 => φ.edge k ∈ RO)).card := by
        symm
        apply Finset.card_bij (fun k _ => φ.edge k)
        · intro k hk; exact (Finset.mem_filter.mp hk).2
        · intro k1 _ k2 _ h; exact φ.edge_inj h
        · intro e he
          rcases φ.edge_surj (Finset.mem_sdiff.mp he).1 with ⟨k, rfl⟩
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      rw [hbij, Finset.card_filter]
      simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using
        Fin.sum_univ_add (a := 15) (b := 6) (f := fun k : Fin 21 => if φ.edge k ∈ RO then (1 : Nat) else 0)
    have htop_cnt : (∑ i : Fin 6, if φ.edge ⟨15 + i.val, by omega⟩ ∈ RO then 1 else 0) = d0 := by
      have h1 : (∑ i : Fin 6, if φ.edge ⟨15 + i.val, by omega⟩ ∈ RO then 1 else 0) =
          ∑ i : Fin 6, if i.val < d0 then 1 else 0 :=
        Finset.sum_congr rfl (fun i _ => by simp [htop i])
      rw [h1]; interval_cases d0 <;> decide
    rw [popcount15_eq_sum]
    have hlow : (∑ k : Fin 15, if bitAt (φ.mask RO % 32768) k.val = true then 1 else 0) =
        ∑ k : Fin 15, if φ.edge ⟨k.val, by omega⟩ ∈ RO then 1 else 0 :=
      Finset.sum_congr rfl (fun k _ => by simp [hbit k])
    rw [hlow]
    omega
  have hm_lt : φ.mask RO % 32768 < 32768 := Nat.mod_lt _ (by omega)
  rcases orbit_cover_of_check_stab hd hperm hsort_p hreps hsum_p (φ.mask RO % 32768) hm_lt hpop_m with
    ⟨p, hp, σ, hσ, hσm⟩
  rcases List.mem_map.mp hp with ⟨⟨r', orbSz, mIdx, st⟩, he_mem, rfl⟩
  have hchk := (hall _ he_mem).2
  unfold checkTableEntry at hchk
  simp only [Bool.and_eq_true] at hchk
  have hst : checkStrat fuel (r' + topMask d0) 0 mIdx red st = true := hchk.2
  let φ' := φ.compPerm6 σ
  have hmask' : φ'.mask (cliqueEdges O0 \ (FO ∪ ∅)) = r' + topMask d0 := by
    rw [Finset.union_empty]
    exact (φ.mask_compPerm6 hd hσ htop).trans (by rw [hσm])
  have hmaskB : φ'.mask ∅ = 0 := by simp [O0Emb.mask]
  have hwin := o0Win_of_checkStrat φ' mIdx fuel red FO ∅ st hFO (Finset.empty_subset _)
    (Finset.disjoint_empty_right FO) (by rw [hmask', hmaskB]; exact hst)
  have hf6 : φ'.f 6 = φ.f 6 := φ.compPerm6_f6 σ
  exact ⟨hf6 ▸ φ'.matching mIdx, fuel + 1, by
    have : o0Win (hf6 ▸ φ'.matching mIdx) (fuel + 1) red FO ∅ := by
      cases hf6; exact hwin
    exact this⟩

def tbl_r8_d0_0 : List (Nat × Nat × Fin 15 × Strat) := [
  (255, 120, ⟨3, by omega⟩, (.red .leaf 8 [(8, (.blue 9 (.red .leaf 15 [(10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (15, (.blue 16 .leaf)), (17, .leaf), (18, .leaf)]))), (9, (.blue 12 .leaf)), (10, (.blue 8 (.red .leaf 15 [(9, (.blue 12 .leaf)), (11, .leaf), (12, (.blue 9 .leaf)), (13, .leaf), (14, .leaf), (15, (.blue 19 .leaf)), (17, .leaf), (18, .leaf), (20, .leaf)]))), (12, (.blue 8 (.red .leaf 15 [(9, (.blue 10 .leaf)), (10, (.blue 9 .leaf)), (11, .leaf), (13, .leaf), (14, .leaf), (15, (.blue 18 .leaf)), (16, .leaf), (17, .leaf), (20, .leaf)]))), (14, .leaf), (15, (.blue 16 .leaf)), (16, (.blue 15 .leaf)), (17, .leaf), (18, (.blue 15 .leaf)), (19, (.blue 15 .leaf))])),
  (510, 15, ⟨3, by omega⟩, (.red .leaf 21 [(0, (.blue 9 (.red .leaf 15 [(10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (15, (.blue 16 .leaf)), (17, .leaf), (18, .leaf)]))), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (15, .leaf), (16, .leaf), (17, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (639, 60, ⟨0, by omega⟩, (.red .leaf 10 [(8, (.blue 11 .leaf)), (10, (.blue 12 .leaf)), (11, (.blue 13 .leaf)), (13, (.blue 11 .leaf)), (14, .leaf), (15, (.blue 17 (.red .leaf 12 [(7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 13 .leaf)), (14, .leaf), (16, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)]))), (16, .leaf), (17, (.blue 15 .leaf)), (18, (.blue 15 .leaf)), (19, .leaf), (20, .leaf)])),
  (703, 360, ⟨0, by omega⟩, (.red .leaf 6 [(6, (.blue 10 .leaf)), (8, .leaf), (10, (.blue 6 (.red .leaf 15 [(8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (15, (.blue 17 .leaf)), (16, .leaf), (18, .leaf), (20, .leaf)]))), (13, .leaf), (14, .leaf), (15, (.blue 6 (.red .leaf 17 [(8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 19 .leaf)), (18, .leaf), (19, (.blue 10 .leaf))]))), (16, .leaf), (17, (.blue 10 .leaf)), (18, .leaf), (19, .leaf), (20, .leaf)]))
]
set_option maxRecDepth 2048 in
lemma chk_r8_d0_0 : checkTableChunk 0 8 8 true permChunks_d0 tbl_r8_d0_0 = true := by rfl
def tbl_r8_d0_1 : List (Nat × Nat × Fin 15 × Strat) := [
  (751, 180, ⟨0, by omega⟩, (.red .leaf 10 [(10, (.blue 12 .leaf)), (14, .leaf), (15, (.blue 10 (.red .leaf 12 [(4, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (19, .leaf), (20, .leaf)]))), (16, (.blue 10 (.red .leaf 12 [(4, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (15, .leaf), (17, .leaf), (19, .leaf), (20, .leaf)]))), (18, (.blue 12 .leaf)), (20, .leaf)])),
  (759, 180, ⟨0, by omega⟩, (.red .leaf 3 [(3, (.blue 10 .leaf)), (8, (.blue 11 .leaf)), (11, (.blue 8 .leaf)), (13, (.blue 8 .leaf)), (14, .leaf), (15, (.blue 17 .leaf)), (16, (.blue 17 .leaf)), (17, (.blue 15 .leaf)), (18, (.blue 15 .leaf)), (19, .leaf), (20, .leaf)])),
  (763, 720, ⟨0, by omega⟩, (.red .leaf 2 [(2, (.blue 10 .leaf)), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (15, .leaf), (16, .leaf), (17, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (766, 360, ⟨0, by omega⟩, (.red .leaf 10 [(8, .leaf), (10, (.blue 12 .leaf)), (11, (.blue 0 .leaf)), (13, (.blue 0 .leaf)), (14, .leaf), (15, (.blue 19 .leaf)), (18, (.blue 12 .leaf)), (20, .leaf)]))
]
set_option maxRecDepth 2048 in
lemma chk_r8_d0_1 : checkTableChunk 0 8 8 true permChunks_d0 tbl_r8_d0_1 = true := by rfl
def tbl_r8_d0_2 : List (Nat × Nat × Fin 15 × Strat) := [
  (927, 180, ⟨11, by omega⟩, .leaf),
  (955, 180, ⟨0, by omega⟩, (.red .leaf 10 [(2, .leaf), (6, .leaf), (10, (.blue 11 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (15, .leaf), (16, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (957, 180, ⟨0, by omega⟩, .leaf),
  (958, 360, ⟨11, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r8_d0_2 : checkTableChunk 0 8 8 true permChunks_d0 tbl_r8_d0_2 = true := by rfl
def tbl_r8_d0_3 : List (Nat × Nat × Fin 15 × Strat) := [
  (1743, 90, ⟨0, by omega⟩, (.red .leaf 5 [(5, (.blue 12 .leaf)), (12, (.blue 5 (.red .leaf 15 [(4, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (15, .leaf), (16, .leaf), (17, .leaf), (18, .leaf), (20, .leaf)]))), (14, .leaf), (15, (.blue 12 (.red .leaf 19 [(4, .leaf), (5, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)]))), (18, (.blue 12 .leaf)), (19, (.blue 12 (.red .leaf 15 [(4, .leaf), (5, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (15, .leaf), (16, .leaf), (18, .leaf), (20, .leaf)]))), (20, .leaf)])),
  (1751, 360, ⟨0, by omega⟩, (.red .leaf 3 [(3, (.blue 5 .leaf)), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (15, .leaf), (16, .leaf), (17, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (1781, 720, ⟨0, by omega⟩, (.red .leaf 1 [(1, (.blue 3 .leaf)), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (15, .leaf), (16, (.blue 17 .leaf)), (18, .leaf), (19, (.blue 16 .leaf)), (20, .leaf)])),
  (1788, 180, ⟨13, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r8_d0_3 : checkTableChunk 0 8 8 true permChunks_d0 tbl_r8_d0_3 = true := by rfl
def tbl_r8_d0_4 : List (Nat × Nat × Fin 15 × Strat) := [
  (1883, 360, ⟨0, by omega⟩, .leaf),
  (1885, 720, ⟨0, by omega⟩, .leaf),
  (1916, 360, ⟨6, by omega⟩, .leaf),
  (2012, 90, ⟨7, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r8_d0_4 : checkTableChunk 0 8 8 true permChunks_d0 tbl_r8_d0_4 = true := by rfl
def tbl_r8_d0_5 : List (Nat × Nat × Fin 15 × Strat) := [
  (5873, 120, ⟨12, by omega⟩, .leaf),
  (5911, 180, ⟨0, by omega⟩, .leaf),
  (5941, 180, ⟨0, by omega⟩, .leaf),
  (5948, 180, ⟨5, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r8_d0_5 : checkTableChunk 0 8 8 true permChunks_d0 tbl_r8_d0_5 = true := by rfl
def tbl_r8_d0 : List (Nat × Nat × Fin 15 × Strat) := tbl_r8_d0_0 ++ tbl_r8_d0_1 ++ tbl_r8_d0_2 ++ tbl_r8_d0_3 ++ tbl_r8_d0_4 ++ tbl_r8_d0_5
lemma sort_r8_d0 : isStrictlySorted (tbl_r8_d0.map Prod.fst) = true := by rfl
lemma sum_r8_d0_0 : (tbl_r8_d0_0.map (fun e => e.2.1)).sum = 555 := by rfl
lemma sum_r8_d0_1 : (tbl_r8_d0_1.map (fun e => e.2.1)).sum = 1440 := by rfl
lemma sum_r8_d0_2 : (tbl_r8_d0_2.map (fun e => e.2.1)).sum = 900 := by rfl
lemma sum_r8_d0_3 : (tbl_r8_d0_3.map (fun e => e.2.1)).sum = 1350 := by rfl
lemma sum_r8_d0_4 : (tbl_r8_d0_4.map (fun e => e.2.1)).sum = 1530 := by rfl
lemma sum_r8_d0_5 : (tbl_r8_d0_5.map (fun e => e.2.1)).sum = 660 := by rfl
lemma sum_r8_d0 : (tbl_r8_d0.map (fun e => e.2.1)).sum = Nat.choose 15 8 := by
  simp only [tbl_r8_d0, List.map_append, List.sum_append, sum_r8_d0_0, sum_r8_d0_1, sum_r8_d0_2, sum_r8_d0_3, sum_r8_d0_4, sum_r8_d0_5]; rfl
lemma win_r8_d0 (φ : O0Emb) (FO : Finset E11) (hFO : FO ⊆ cliqueEdges O0)
    (hcard : (cliqueEdges O0 \ FO).card = 8)
    (htop : ∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ (cliqueEdges O0 \ FO) ↔ i.val < 0) :
    ∃ (M : Matching6 (φ.f 6)) (steps : Nat), o0Win M steps true FO ∅ := by
  refine table_win_of_chunks (d0 := 0) (rO := 8) (fuel := 8) (by omega) (by omega) true
    checkPermChunks_d0 sort_r8_d0 sum_r8_d0 ?_ φ FO hFO hcard htop
  intro e he
  simp only [tbl_r8_d0, List.mem_append] at he
  have h : decide (popcount15 e.1 = 8) && checkTableEntry 0 8 true permChunks_d0 e = true := by
    rcases he with he | h5
    swap; · exact List.all_eq_true.mp chk_r8_d0_5 e h5
    rcases he with he | h4
    swap; · exact List.all_eq_true.mp chk_r8_d0_4 e h4
    rcases he with he | h3
    swap; · exact List.all_eq_true.mp chk_r8_d0_3 e h3
    rcases he with he | h2
    swap; · exact List.all_eq_true.mp chk_r8_d0_2 e h2
    rcases he with he | h1
    swap; · exact List.all_eq_true.mp chk_r8_d0_1 e h1
    exact List.all_eq_true.mp chk_r8_d0_0 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h

def tbl_r8_d1_0 : List (Nat × Nat × Fin 15 × Strat) := [
  (127, 30, ⟨0, by omega⟩, (.red .leaf 17 [(7, (.blue 17 (.red .leaf 12 [(8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (14, .leaf), (16, .leaf), (19, .leaf), (20, .leaf)]))), (8, (.blue 17 (.red .leaf 13 [(7, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (16, .leaf), (19, .leaf), (20, .leaf)]))), (9, (.blue 17 (.red .leaf 12 [(7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 13 .leaf)), (14, .leaf), (16, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)]))), (10, (.blue 17 (.red .leaf 7 [(7, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)]))), (11, (.blue 17 (.red .leaf 8 [(7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (12, .leaf), (14, .leaf), (16, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)]))), (12, (.blue 18 (.red .leaf 7 [(7, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (19, .leaf), (20, .leaf)]))), (13, (.blue 18 (.red .leaf 8 [(7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (12, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (19, .leaf), (20, .leaf)]))), (17, (.blue 19 (.red .leaf 11 [(7, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, (.blue 20 .leaf)), (14, .leaf), (18, (.blue 20 .leaf))]))), (18, (.blue 19 (.red .leaf 13 [(7, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, (.blue 20 .leaf)), (14, .leaf), (17, (.blue 20 .leaf))]))), (19, (.blue 17 (.red .leaf 12 [(7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (16, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 13 [(7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (16, .leaf), (19, .leaf)])))])),
  (239, 20, ⟨0, by omega⟩, (.red .leaf 19 [(4, (.blue 17 (.red .leaf 12 [(8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (14, .leaf), (16, .leaf), (19, .leaf), (20, .leaf)]))), (9, (.blue 10 (.red .leaf 12 [(4, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (19, .leaf), (20, .leaf)]))), (10, (.blue 12 (.red .leaf 17 [(4, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf)), (18, .leaf), (20, .leaf)]))), (11, (.blue 10 .leaf)), (12, (.blue 10 (.red .leaf 18 [(4, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (18, (.blue 19 .leaf)), (20, .leaf)]))), (13, (.blue 12 .leaf)), (14, .leaf), (19, (.blue 10 (.red .leaf 12 [(4, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (17, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 12 [(4, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (16, .leaf), (19, .leaf)])))])),
  (247, 60, ⟨0, by omega⟩, (.red .leaf 17 [(3, (.blue 17 (.red .leaf 12 [(8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (14, .leaf), (16, .leaf), (19, .leaf), (20, .leaf)]))), (8, (.blue 20 .leaf)), (10, (.blue 3 .leaf)), (12, (.blue 3 .leaf)), (13, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 19 (.red .leaf 11 [(3, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, (.blue 20 .leaf)), (14, .leaf), (18, (.blue 20 .leaf))]))), (18, (.blue 19 (.red .leaf 13 [(3, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, (.blue 20 .leaf)), (14, .leaf), (17, (.blue 20 .leaf))]))), (19, (.blue 3 (.red .leaf 16 [(8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, (.blue 17 .leaf))]))), (20, (.blue 17 (.red .leaf 13 [(3, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (16, .leaf), (19, .leaf)])))])),
  (254, 20, ⟨0, by omega⟩, (.red .leaf 19 [(0, (.blue 17 (.red .leaf 12 [(8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (14, .leaf), (16, .leaf), (19, .leaf), (20, .leaf)]))), (8, (.blue 17 (.red .leaf 18 [(0, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (14, .leaf), (16, .leaf), (18, (.blue 12 .leaf)), (19, .leaf), (20, .leaf)]))), (11, (.blue 17 .leaf)), (13, (.blue 18 .leaf)), (17, (.blue 19 (.red .leaf 11 [(0, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (18, .leaf)]))), (18, (.blue 19 (.red .leaf 13 [(0, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, (.blue 20 .leaf)), (14, .leaf), (16, .leaf), (17, .leaf)]))), (19, (.blue 17 (.red .leaf 12 [(0, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (16, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 13 [(0, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (16, .leaf), (19, .leaf)])))])),
  (487, 30, ⟨0, by omega⟩, (.red .leaf 16 [(3, (.blue 19 .leaf)), (4, (.blue 20 .leaf)), (9, .leaf), (10, (.blue 3 .leaf)), (11, (.blue 4 .leaf)), (12, (.blue 3 .leaf)), (13, (.blue 4 .leaf)), (14, .leaf), (16, (.blue 17 .leaf))])),
  (494, 20, ⟨3, by omega⟩, (.red .leaf 0 [(0, (.blue 16 .leaf)), (4, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (20, .leaf)])),
  (623, 20, ⟨0, by omega⟩, (.red .leaf 17 [(4, (.blue 17 (.red .leaf 12 [(7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 13 .leaf)), (14, .leaf), (16, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)]))), (7, (.blue 10 (.red .leaf 12 [(4, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (19, .leaf), (20, .leaf)]))), (10, (.blue 7 (.red .leaf 17 [(8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 19 .leaf)), (20, .leaf)]))), (12, (.blue 7 (.red .leaf 18 [(8, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (18, (.blue 19 .leaf)), (20, .leaf)]))), (13, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 10 (.red .leaf 18 [(7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 16 .leaf)), (19, .leaf)]))), (18, (.blue 12 (.red .leaf 17 [(7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (14, .leaf), (17, (.blue 16 .leaf)), (19, .leaf)]))), (19, (.blue 10 (.red .leaf 12 [(4, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (20, .leaf)])))])),
  (635, 30, ⟨0, by omega⟩, (.red .leaf 17 [(2, (.blue 17 (.red .leaf 12 [(7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 13 .leaf)), (14, .leaf), (16, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)]))), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 2 (.red .leaf 10 [(7, .leaf), (8, .leaf), (10, (.blue 19 .leaf)), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (18, .leaf), (20, (.blue 11 .leaf))]))), (18, (.blue 2 .leaf)), (19, (.blue 10 .leaf)), (20, (.blue 11 .leaf))])),
  (671, 15, ⟨0, by omega⟩, (.red .leaf 17 [(5, (.blue 6 (.red .leaf 17 [(8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 19 .leaf)), (18, .leaf), (19, (.blue 10 .leaf))]))), (6, (.blue 5 (.red .leaf 18 [(8, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (18, (.blue 19 .leaf)), (19, (.blue 12 .leaf))]))), (10, (.blue 19 .leaf)), (12, (.blue 19 .leaf)), (13, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 19 (.red .leaf 11 [(5, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (18, .leaf)]))), (18, (.blue 19 (.red .leaf 13 [(5, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, (.blue 20 .leaf)), (14, .leaf), (16, .leaf), (17, .leaf)]))), (19, (.blue 17 (.red .leaf 12 [(5, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (16, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 13 [(5, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (16, .leaf), (19, .leaf)])))])),
  (687, 60, ⟨0, by omega⟩, (.red .leaf 4 [(4, (.blue 6 (.red .leaf 17 [(8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 19 .leaf)), (18, .leaf), (19, (.blue 10 .leaf))]))), (6, (.blue 10 (.red .leaf 12 [(4, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (19, .leaf), (20, .leaf)]))), (8, .leaf), (10, (.blue 6 (.red .leaf 17 [(8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 19 .leaf)), (18, .leaf), (20, .leaf)]))), (12, (.blue 10 (.red .leaf 19 [(4, .leaf), (6, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (19, .leaf), (20, .leaf)]))), (13, .leaf), (14, .leaf), (16, (.blue 17 .leaf)), (17, (.blue 10 .leaf)), (18, (.blue 19 .leaf)), (19, (.blue 10 (.red .leaf 12 [(4, .leaf), (6, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (20, .leaf)])))]))
]
set_option maxRecDepth 2048 in
lemma chk_r8_d1_0 : checkTableChunk 1 7 8 true permChunks_d1 tbl_r8_d1_0 = true := by rfl
def tbl_r8_d1_1 : List (Nat × Nat × Fin 15 × Strat) := [
  (695, 120, ⟨2, by omega⟩, (.red .leaf 17 [(13, (.blue 18 .leaf)), (17, (.blue 18 .leaf)), (20, (.blue 18 .leaf))])),
  (701, 120, ⟨0, by omega⟩, (.red .leaf 18 [(1, (.blue 6 (.red .leaf 17 [(8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 19 .leaf)), (18, .leaf), (19, (.blue 10 .leaf))]))), (6, .leaf), (8, .leaf), (10, (.blue 1 .leaf)), (11, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 1 .leaf)), (18, (.blue 19 .leaf))])),
  (743, 60, ⟨0, by omega⟩, (.red .leaf 16 [(3, (.blue 10 (.red .leaf 12 [(4, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (19, .leaf), (20, .leaf)]))), (4, (.blue 17 .leaf)), (8, .leaf), (10, (.blue 3 .leaf)), (11, (.blue 4 .leaf)), (12, (.blue 3 .leaf)), (13, (.blue 4 .leaf)), (14, .leaf), (16, (.blue 17 .leaf)), (19, (.blue 3 (.red .leaf 17 [(4, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (18, .leaf), (20, .leaf)])))])),
  (747, 120, ⟨0, by omega⟩, (.red .leaf 2 [(2, (.blue 10 (.red .leaf 12 [(4, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (19, .leaf), (20, .leaf)]))), (4, .leaf), (8, .leaf), (10, (.blue 2 (.red .leaf 17 [(4, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 19 .leaf)), (18, .leaf), (20, .leaf)]))), (11, .leaf), (13, .leaf), (14, .leaf), (16, (.blue 17 .leaf)), (17, (.blue 10 .leaf)), (19, (.blue 10 .leaf)), (20, .leaf)])),
  (750, 60, ⟨11, by omega⟩, (.red .leaf 0 [(0, (.blue 16 .leaf)), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (19, .leaf), (20, .leaf)])),
  (755, 120, ⟨2, by omega⟩, (.red .leaf 17 [(3, (.blue 2 .leaf)), (8, (.blue 2 .leaf)), (11, .leaf), (12, .leaf), (13, (.blue 2 .leaf)), (14, .leaf), (17, (.blue 18 .leaf)), (20, (.blue 2 .leaf))])),
  (758, 60, ⟨3, by omega⟩, (.red .leaf 0 [(0, (.blue 16 .leaf)), (3, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (14, .leaf), (17, .leaf), (18, (.blue 13 .leaf)), (19, .leaf), (20, .leaf)])),
  (761, 60, ⟨0, by omega⟩, .leaf),
  (762, 120, ⟨3, by omega⟩, (.red .leaf 0 [(0, (.blue 16 .leaf)), (2, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (911, 60, ⟨0, by omega⟩, (.red .leaf 17 [(5, .leaf), (6, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 10 .leaf)), (18, (.blue 12 .leaf)), (19, (.blue 4 (.red .leaf 17 [(5, .leaf), (6, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (17, (.blue 10 .leaf)), (18, (.blue 12 .leaf)), (20, .leaf)]))), (20, .leaf)]))
]
set_option maxRecDepth 2048 in
lemma chk_r8_d1_1 : checkTableChunk 1 7 8 true permChunks_d1 tbl_r8_d1_1 = true := by rfl
def tbl_r8_d1_2 : List (Nat × Nat × Fin 15 × Strat) := [
  (923, 60, ⟨4, by omega⟩, (.red .leaf 16 [(13, .leaf), (14, (.blue 20 .leaf)), (16, (.blue 20 .leaf)), (17, .leaf), (19, (.blue 20 .leaf))])),
  (926, 30, ⟨11, by omega⟩, (.red .leaf 17 [(0, .leaf), (5, .leaf), (6, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (18, .leaf), (19, .leaf)])),
  (935, 60, ⟨0, by omega⟩, (.red .leaf 16 [(3, .leaf), (4, .leaf), (6, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (939, 120, ⟨0, by omega⟩, (.red .leaf 10 [(2, .leaf), (4, .leaf), (6, .leaf), (10, (.blue 17 .leaf)), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (18, .leaf), (20, .leaf)])),
  (941, 120, ⟨0, by omega⟩, (.red .leaf 12 [(1, .leaf), (4, .leaf), (6, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (18, .leaf), (20, .leaf)])),
  (942, 120, ⟨4, by omega⟩, (.red .leaf 4 [(4, .leaf), (6, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (18, (.blue 12 .leaf)), (19, .leaf), (20, .leaf)])),
  (953, 60, ⟨0, by omega⟩, .leaf),
  (954, 60, ⟨3, by omega⟩, (.red .leaf 0 [(0, (.blue 16 .leaf)), (6, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (18, .leaf)])),
  (956, 60, ⟨11, by omega⟩, .leaf),
  (995, 60, ⟨0, by omega⟩, (.red .leaf 16 [(2, .leaf), (3, .leaf), (4, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, (.blue 17 .leaf)), (18, .leaf), (19, .leaf), (20, .leaf)]))
]
set_option maxRecDepth 2048 in
lemma chk_r8_d1_2 : checkTableChunk 1 7 8 true permChunks_d1 tbl_r8_d1_2 = true := by rfl
def tbl_r8_d1_3 : List (Nat × Nat × Fin 15 × Strat) := [
  (998, 30, ⟨0, by omega⟩, (.red .leaf 16 [(0, .leaf), (3, (.blue 10 .leaf)), (4, (.blue 11 .leaf)), (10, (.blue 17 .leaf)), (11, (.blue 17 .leaf)), (12, (.blue 18 .leaf)), (13, (.blue 18 .leaf)), (14, .leaf), (16, (.blue 17 .leaf))])),
  (1001, 60, ⟨0, by omega⟩, (.red .leaf 17 [(1, .leaf), (2, .leaf), (4, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (1002, 120, ⟨0, by omega⟩, (.red .leaf 10 [(0, .leaf), (4, .leaf), (10, (.blue 17 .leaf)), (11, .leaf), (12, (.blue 2 .leaf)), (13, .leaf), (14, .leaf), (16, (.blue 17 .leaf)), (18, (.blue 16 .leaf)), (20, .leaf)])),
  (1016, 30, ⟨11, by omega⟩, .leaf),
  (1735, 60, ⟨0, by omega⟩, (.red .leaf 3 [(3, (.blue 12 (.red .leaf 19 [(4, .leaf), (5, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)]))), (4, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (16, (.blue 5 .leaf)), (18, (.blue 19 .leaf)), (20, .leaf)])),
  (1747, 30, ⟨0, by omega⟩, (.red .leaf 3 [(2, .leaf), (3, (.blue 17 .leaf)), (5, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 19 .leaf)), (18, .leaf), (20, .leaf)])),
  (1749, 60, ⟨0, by omega⟩, (.red .leaf 20 [(1, .leaf), (3, .leaf), (5, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (19, .leaf), (20, .leaf)])),
  (1763, 30, ⟨0, by omega⟩, (.red .leaf 17 [(2, (.blue 3 .leaf)), (3, (.blue 2 (.red .leaf 17 [(4, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 19 .leaf)), (18, .leaf), (20, .leaf)]))), (4, .leaf), (8, .leaf), (12, (.blue 3 .leaf)), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf)), (18, (.blue 16 .leaf)), (20, .leaf)])),
  (1765, 120, ⟨0, by omega⟩, (.red .leaf 3 [(3, (.blue 1 .leaf)), (4, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (16, (.blue 17 .leaf)), (17, (.blue 16 .leaf)), (18, (.blue 12 .leaf)), (19, (.blue 16 .leaf)), (20, .leaf)])),
  (1772, 30, ⟨0, by omega⟩, (.red .leaf 1 [(1, (.blue 12 (.red .leaf 17 [(0, .leaf), (4, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 19 .leaf)), (18, .leaf), (20, .leaf)]))), (12, (.blue 19 .leaf)), (13, (.blue 12 .leaf)), (14, .leaf), (16, (.blue 19 .leaf)), (17, (.blue 19 .leaf)), (18, (.blue 12 .leaf)), (19, (.blue 17 (.red .leaf 12 [(0, .leaf), (1, .leaf), (4, .leaf), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (16, .leaf), (20, .leaf)]))), (20, (.blue 17 .leaf))]))
]
set_option maxRecDepth 2048 in
lemma chk_r8_d1_3 : checkTableChunk 1 7 8 true permChunks_d1 tbl_r8_d1_3 = true := by rfl
def tbl_r8_d1_4 : List (Nat × Nat × Fin 15 × Strat) := [
  (1777, 60, ⟨0, by omega⟩, (.red .leaf 1 [(1, .leaf), (2, .leaf), (3, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (18, .leaf), (19, (.blue 16 .leaf)), (20, .leaf)])),
  (1780, 60, ⟨6, by omega⟩, .leaf),
  (1863, 60, ⟨0, by omega⟩, (.red .leaf 3 [(3, (.blue 17 .leaf)), (4, .leaf), (7, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (18, (.blue 16 .leaf)), (19, .leaf), (20, .leaf)])),
  (1867, 120, ⟨0, by omega⟩, (.red .leaf 17 [(4, .leaf), (7, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 19 .leaf)), (20, .leaf)])),
  (1869, 120, ⟨8, by omega⟩, .leaf),
  (1870, 120, ⟨8, by omega⟩, .leaf),
  (1881, 120, ⟨0, by omega⟩, .leaf),
  (1884, 60, ⟨8, by omega⟩, .leaf),
  (1891, 60, ⟨1, by omega⟩, (.red .leaf 17 [(3, .leaf), (4, .leaf), (7, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (19, .leaf), (20, .leaf)])),
  (1893, 120, ⟨0, by omega⟩, (.red .leaf 3 [(3, .leaf), (4, .leaf), (7, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)]))
]
set_option maxRecDepth 2048 in
lemma chk_r8_d1_4 : checkTableChunk 1 7 8 true permChunks_d1 tbl_r8_d1_4 = true := by rfl
def tbl_r8_d1_5 : List (Nat × Nat × Fin 15 × Strat) := [
  (1897, 120, ⟨0, by omega⟩, (.red .leaf 1 [(1, (.blue 17 .leaf)), (2, .leaf), (4, .leaf), (7, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (18, .leaf), (20, .leaf)])),
  (1898, 120, ⟨3, by omega⟩, .leaf),
  (1900, 120, ⟨8, by omega⟩, .leaf),
  (1912, 60, ⟨9, by omega⟩, .leaf),
  (1987, 60, ⟨0, by omega⟩, (.red .leaf 3 [(2, .leaf), (3, .leaf), (4, .leaf), (5, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (18, .leaf), (20, .leaf)])),
  (1989, 120, ⟨0, by omega⟩, .leaf),
  (1990, 120, ⟨3, by omega⟩, .leaf),
  (1996, 60, ⟨8, by omega⟩, .leaf),
  (2001, 60, ⟨0, by omega⟩, .leaf),
  (2002, 60, ⟨3, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r8_d1_5 : checkTableChunk 1 7 8 true permChunks_d1 tbl_r8_d1_5 = true := by rfl
def tbl_r8_d1_6 : List (Nat × Nat × Fin 15 × Strat) := [
  (2004, 120, ⟨7, by omega⟩, .leaf),
  (2017, 60, ⟨0, by omega⟩, (.red .leaf 16 [(1, .leaf), (2, .leaf), (3, .leaf), (4, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, (.blue 17 .leaf)), (18, .leaf), (20, .leaf)])),
  (2018, 60, ⟨0, by omega⟩, (.red .leaf 17 [(0, .leaf), (4, .leaf), (11, (.blue 16 .leaf)), (13, (.blue 16 .leaf)), (14, .leaf), (17, (.blue 19 .leaf)), (18, (.blue 16 .leaf)), (20, (.blue 16 .leaf))])),
  (2020, 120, ⟨6, by omega⟩, .leaf),
  (2032, 60, ⟨12, by omega⟩, .leaf),
  (4033, 20, ⟨0, by omega⟩, .leaf),
  (4036, 30, ⟨0, by omega⟩, .leaf),
  (4064, 10, ⟨0, by omega⟩, (.red .leaf 16 [(0, .leaf), (2, .leaf), (12, (.blue 13 (.red .leaf 16 [(0, .leaf), (1, .leaf), (2, .leaf), (3, .leaf), (4, .leaf), (14, .leaf), (16, (.blue 17 .leaf)), (18, .leaf), (20, .leaf)]))), (13, (.blue 12 (.red .leaf 16 [(0, .leaf), (1, .leaf), (2, .leaf), (3, .leaf), (4, .leaf), (14, .leaf), (16, (.blue 17 .leaf)), (18, .leaf), (19, .leaf)]))), (14, (.blue 12 .leaf)), (16, (.blue 17 .leaf))])),
  (5857, 20, ⟨0, by omega⟩, (.red .leaf 16 [(1, (.blue 3 .leaf)), (2, (.blue 3 .leaf)), (3, (.blue 1 .leaf)), (4, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (16, (.blue 19 .leaf)), (20, .leaf)])),
  (5872, 5, ⟨12, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r8_d1_6 : checkTableChunk 1 7 8 true permChunks_d1 tbl_r8_d1_6 = true := by rfl
def tbl_r8_d1_7 : List (Nat × Nat × Fin 15 × Strat) := [
  (5895, 60, ⟨5, by omega⟩, .leaf),
  (5902, 10, ⟨3, by omega⟩, (.red .leaf 18 [(18, (.blue 19 .leaf))])),
  (5907, 30, ⟨5, by omega⟩, .leaf),
  (5923, 60, ⟨5, by omega⟩, .leaf),
  (5925, 120, ⟨0, by omega⟩, .leaf),
  (5926, 120, ⟨5, by omega⟩, .leaf),
  (5932, 60, ⟨5, by omega⟩, .leaf),
  (5937, 60, ⟨0, by omega⟩, .leaf),
  (5938, 60, ⟨5, by omega⟩, .leaf),
  (5940, 120, ⟨5, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r8_d1_7 : checkTableChunk 1 7 8 true permChunks_d1 tbl_r8_d1_7 = true := by rfl
def tbl_r8_d1_8 : List (Nat × Nat × Fin 15 × Strat) := [
  (5985, 60, ⟨0, by omega⟩, .leaf),
  (5986, 120, ⟨5, by omega⟩, .leaf),
  (5992, 60, ⟨11, by omega⟩, .leaf),
  (6000, 60, ⟨0, by omega⟩, .leaf),
  (6112, 20, ⟨12, by omega⟩, (.red .leaf 16 [(0, .leaf), (1, .leaf), (2, .leaf), (3, .leaf), (4, .leaf), (11, .leaf), (13, (.blue 11 .leaf)), (14, (.blue 11 .leaf)), (16, (.blue 18 .leaf)), (20, .leaf)])),
  (6625, 15, ⟨2, by omega⟩, .leaf),
  (6626, 60, ⟨2, by omega⟩, .leaf),
  (7043, 60, ⟨0, by omega⟩, .leaf),
  (7046, 60, ⟨4, by omega⟩, .leaf),
  (7073, 120, ⟨2, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r8_d1_8 : checkTableChunk 1 7 8 true permChunks_d1 tbl_r8_d1_8 = true := by rfl
def tbl_r8_d1_9 : List (Nat × Nat × Fin 15 × Strat) := [
  (7076, 120, ⟨2, by omega⟩, .leaf),
  (7088, 60, ⟨2, by omega⟩, .leaf),
  (7136, 60, ⟨2, by omega⟩, (.red .leaf 10 [(0, .leaf), (1, .leaf), (2, .leaf), (3, .leaf), (4, .leaf), (10, (.blue 13 .leaf)), (16, (.blue 17 .leaf)), (17, (.blue 16 .leaf)), (18, (.blue 16 .leaf)), (19, .leaf), (20, .leaf)])),
  (8128, 30, ⟨2, by omega⟩, (.red .leaf 13 [(0, .leaf), (1, .leaf), (2, .leaf), (3, .leaf), (4, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)]))
]
set_option maxRecDepth 2048 in
lemma chk_r8_d1_9 : checkTableChunk 1 7 8 true permChunks_d1 tbl_r8_d1_9 = true := by rfl
def tbl_r8_d1 : List (Nat × Nat × Fin 15 × Strat) := tbl_r8_d1_0 ++ tbl_r8_d1_1 ++ tbl_r8_d1_2 ++ tbl_r8_d1_3 ++ tbl_r8_d1_4 ++ tbl_r8_d1_5 ++ tbl_r8_d1_6 ++ tbl_r8_d1_7 ++ tbl_r8_d1_8 ++ tbl_r8_d1_9
lemma sort_r8_d1 : isStrictlySorted (tbl_r8_d1.map Prod.fst) = true := by rfl
lemma sum_r8_d1_0 : (tbl_r8_d1_0.map (fun e => e.2.1)).sum = 305 := by rfl
lemma sum_r8_d1_1 : (tbl_r8_d1_1.map (fun e => e.2.1)).sum = 900 := by rfl
lemma sum_r8_d1_2 : (tbl_r8_d1_2.map (fun e => e.2.1)).sum = 750 := by rfl
lemma sum_r8_d1_3 : (tbl_r8_d1_3.map (fun e => e.2.1)).sum = 570 := by rfl
lemma sum_r8_d1_4 : (tbl_r8_d1_4.map (fun e => e.2.1)).sum = 900 := by rfl
lemma sum_r8_d1_5 : (tbl_r8_d1_5.map (fun e => e.2.1)).sum = 900 := by rfl
lemma sum_r8_d1_6 : (tbl_r8_d1_6.map (fun e => e.2.1)).sum = 505 := by rfl
lemma sum_r8_d1_7 : (tbl_r8_d1_7.map (fun e => e.2.1)).sum = 700 := by rfl
lemma sum_r8_d1_8 : (tbl_r8_d1_8.map (fun e => e.2.1)).sum = 635 := by rfl
lemma sum_r8_d1_9 : (tbl_r8_d1_9.map (fun e => e.2.1)).sum = 270 := by rfl
lemma sum_r8_d1 : (tbl_r8_d1.map (fun e => e.2.1)).sum = Nat.choose 15 7 := by
  simp only [tbl_r8_d1, List.map_append, List.sum_append, sum_r8_d1_0, sum_r8_d1_1, sum_r8_d1_2, sum_r8_d1_3, sum_r8_d1_4, sum_r8_d1_5, sum_r8_d1_6, sum_r8_d1_7, sum_r8_d1_8, sum_r8_d1_9]; rfl
lemma win_r8_d1 (φ : O0Emb) (FO : Finset E11) (hFO : FO ⊆ cliqueEdges O0)
    (hcard : (cliqueEdges O0 \ FO).card = 8)
    (htop : ∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ (cliqueEdges O0 \ FO) ↔ i.val < 1) :
    ∃ (M : Matching6 (φ.f 6)) (steps : Nat), o0Win M steps true FO ∅ := by
  refine table_win_of_chunks (d0 := 1) (rO := 8) (fuel := 8) (by omega) (by omega) true
    checkPermChunks_d1 sort_r8_d1 sum_r8_d1 ?_ φ FO hFO hcard htop
  intro e he
  simp only [tbl_r8_d1, List.mem_append] at he
  have h : decide (popcount15 e.1 = 7) && checkTableEntry 1 8 true permChunks_d1 e = true := by
    rcases he with he | h9
    swap; · exact List.all_eq_true.mp chk_r8_d1_9 e h9
    rcases he with he | h8
    swap; · exact List.all_eq_true.mp chk_r8_d1_8 e h8
    rcases he with he | h7
    swap; · exact List.all_eq_true.mp chk_r8_d1_7 e h7
    rcases he with he | h6
    swap; · exact List.all_eq_true.mp chk_r8_d1_6 e h6
    rcases he with he | h5
    swap; · exact List.all_eq_true.mp chk_r8_d1_5 e h5
    rcases he with he | h4
    swap; · exact List.all_eq_true.mp chk_r8_d1_4 e h4
    rcases he with he | h3
    swap; · exact List.all_eq_true.mp chk_r8_d1_3 e h3
    rcases he with he | h2
    swap; · exact List.all_eq_true.mp chk_r8_d1_2 e h2
    rcases he with he | h1
    swap; · exact List.all_eq_true.mp chk_r8_d1_1 e h1
    exact List.all_eq_true.mp chk_r8_d1_0 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h

def tbl_r8_d2_0 : List (Nat × Nat × Fin 15 × Strat) := [
  (63, 8, ⟨0, by omega⟩, (.red .leaf 17 [(12, (.blue 18 .leaf)), (13, (.blue 18 .leaf)), (17, (.blue 19 (.red .leaf 11 [(7, .leaf), (9, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (14, .leaf)]))), (18, (.blue 17 (.red .leaf 12 [(6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 19 .leaf)), (13, (.blue 20 .leaf)), (14, .leaf), (20, (.blue 13 .leaf))]))), (19, (.blue 17 (.red .leaf 12 [(6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 13 [(6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (19, .leaf)])))])),
  (111, 24, ⟨1, by omega⟩, (.red .leaf 17 [(7, (.blue 18 .leaf)), (12, (.blue 18 .leaf)), (13, .leaf), (17, (.blue 18 .leaf)), (18, (.blue 9 (.red .leaf 12 [(4, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 19 .leaf)), (13, .leaf), (14, .leaf), (17, .leaf), (20, (.blue 19 .leaf))]))), (19, (.blue 18 .leaf))])),
  (123, 24, ⟨0, by omega⟩, (.red .leaf 17 [(9, .leaf), (14, .leaf), (17, (.blue 19 (.red .leaf 11 [(7, .leaf), (9, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf)])))])),
  (126, 12, ⟨1, by omega⟩, (.red .leaf 17 [(7, (.blue 18 .leaf)), (12, (.blue 18 .leaf)), (14, (.blue 9 (.red .leaf 19 [(0, .leaf), (10, .leaf), (13, .leaf), (19, (.blue 20 .leaf))]))), (17, (.blue 18 (.red .leaf 11 [(0, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)]))), (18, (.blue 17 (.red .leaf 12 [(0, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 19 .leaf)), (13, .leaf), (14, .leaf), (20, .leaf)]))), (19, (.blue 18 (.red .leaf 14 [(0, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, (.blue 20 .leaf)), (17, .leaf)]))), (20, (.blue 17 (.red .leaf 14 [(0, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, (.blue 19 .leaf)), (18, .leaf)])))])),
  (238, 4, ⟨0, by omega⟩, (.red .leaf 19 [(11, (.blue 17 .leaf)), (13, (.blue 18 .leaf)), (14, (.blue 17 .leaf)), (17, (.blue 19 (.red .leaf 4 [(0, .leaf), (4, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf)]))), (18, (.blue 19 (.red .leaf 4 [(0, .leaf), (4, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf)]))), (19, (.blue 10 (.red .leaf 12 [(9, .leaf), (12, (.blue 18 .leaf)), (14, .leaf)]))), (20, (.blue 19 (.red .leaf 4 [(0, .leaf), (4, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)])))])),
  (246, 12, ⟨1, by omega⟩, (.red .leaf 17 [(3, (.blue 18 .leaf)), (12, (.blue 18 .leaf)), (14, (.blue 9 (.red .leaf 19 [(0, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (17, .leaf), (18, .leaf), (19, (.blue 20 .leaf))]))), (17, (.blue 18 (.red .leaf 11 [(0, .leaf), (3, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)]))), (18, (.blue 17 (.red .leaf 12 [(0, .leaf), (3, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 19 .leaf)), (13, .leaf), (14, .leaf), (20, .leaf)]))), (19, (.blue 17 (.red .leaf 3 [(0, .leaf), (3, (.blue 12 .leaf)), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (18, (.blue 12 .leaf))]))), (20, (.blue 17 (.red .leaf 3 [(0, .leaf), (3, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf)])))])),
  (543, 12, ⟨0, by omega⟩, (.red .leaf 17 [(12, (.blue 18 .leaf)), (13, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 18 (.red .leaf 10 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, (.blue 19 .leaf)), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (20, (.blue 11 .leaf))]))), (18, (.blue 17 (.red .leaf 12 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 19 .leaf)), (13, (.blue 20 .leaf)), (14, .leaf), (20, (.blue 13 .leaf))]))), (19, (.blue 17 (.red .leaf 12 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 13 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (19, .leaf)])))])),
  (559, 48, ⟨1, by omega⟩, (.red .leaf 17 [(12, (.blue 18 .leaf)), (17, (.blue 18 .leaf)), (19, (.blue 18 .leaf))])),
  (571, 24, ⟨0, by omega⟩, (.red .leaf 17 [(6, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 10 (.red .leaf 20 [(2, (.blue 18 .leaf)), (6, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf), (20, (.blue 11 .leaf))]))), (18, (.blue 2 .leaf)), (19, (.blue 10 .leaf)), (20, (.blue 11 .leaf))])),
  (573, 24, ⟨0, by omega⟩, (.red .leaf 18 [(1, (.blue 17 .leaf)), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 1 .leaf)), (18, (.blue 17 (.red .leaf 12 [(1, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 19 .leaf)), (13, (.blue 20 .leaf)), (14, .leaf), (20, (.blue 13 .leaf))])))])),
  (574, 24, ⟨0, by omega⟩, (.red .leaf 17 [(12, (.blue 18 .leaf)), (13, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 19 (.red .leaf 11 [(0, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (14, .leaf)]))), (18, (.blue 17 (.red .leaf 12 [(0, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 19 .leaf)), (13, (.blue 20 .leaf)), (14, .leaf), (20, (.blue 13 .leaf))]))), (19, (.blue 17 (.red .leaf 12 [(0, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 13 [(0, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (19, .leaf)])))])),
  (615, 6, ⟨1, by omega⟩, (.red (.blue 17 .leaf) 17 [(17, (.blue 18 .leaf))]))
]
lemma chk_r8_d2_0 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_0 = true := by rfl
def tbl_r8_d2_1 : List (Nat × Nat × Fin 15 × Strat) := [
  (619, 48, ⟨1, by omega⟩, (.red .leaf 17 [(17, (.blue 18 .leaf))])),
  (622, 24, ⟨1, by omega⟩, (.red (.blue 17 .leaf) 17 [(7, (.blue 18 .leaf)), (12, (.blue 18 .leaf)), (17, (.blue 18 .leaf)), (18, (.blue 17 (.red .leaf 12 [(0, .leaf), (4, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 19 .leaf)), (13, .leaf), (14, .leaf), (20, .leaf)]))), (19, (.blue 18 .leaf))])),
  (633, 12, ⟨0, by omega⟩, (.red .leaf 1 [(1, .leaf), (2, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 2 .leaf)), (19, .leaf), (20, .leaf)])),
  (634, 24, ⟨0, by omega⟩, (.red .leaf 17 [(0, .leaf), (12, (.blue 2 .leaf)), (13, (.blue 2 .leaf)), (14, .leaf), (17, (.blue 19 (.red .leaf 11 [(0, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf)])))])),
  (655, 24, ⟨0, by omega⟩, (.red .leaf 17 [(6, (.blue 18 .leaf)), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf)), (18, (.blue 19 .leaf)), (19, (.blue 10 (.red .leaf 12 [(4, .leaf), (5, .leaf), (6, .leaf), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (17, .leaf), (20, .leaf)])))])),
  (663, 24, ⟨0, by omega⟩, (.red .leaf 17 [(8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 20 .leaf)), (18, (.blue 20 .leaf)), (20, (.blue 17 (.red .leaf 13 [(3, .leaf), (5, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)])))])),
  (667, 48, ⟨0, by omega⟩, (.red .leaf 17 [(5, .leaf), (6, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf))])),
  (670, 24, ⟨0, by omega⟩, (.red .leaf 17 [(6, (.blue 18 .leaf)), (12, (.blue 18 .leaf)), (13, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 19 (.red .leaf 11 [(0, .leaf), (5, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf)]))), (18, (.blue 19 (.red .leaf 13 [(0, .leaf), (5, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, (.blue 20 .leaf)), (14, .leaf), (17, .leaf)]))), (19, (.blue 17 (.red .leaf 12 [(0, .leaf), (5, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 13 [(0, .leaf), (5, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (19, .leaf)])))])),
  (683, 24, ⟨0, by omega⟩, (.red .leaf 10 [(2, (.blue 17 .leaf)), (4, .leaf), (6, (.blue 17 .leaf)), (8, .leaf), (10, (.blue 17 .leaf)), (11, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 17 .leaf))])),
  (685, 24, ⟨0, by omega⟩, (.red .leaf 17 [(4, .leaf), (6, (.blue 18 .leaf)), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf)), (18, (.blue 19 .leaf)), (19, (.blue 10 (.red .leaf 12 [(1, .leaf), (4, .leaf), (6, .leaf), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (17, .leaf), (20, .leaf)])))])),
  (686, 48, ⟨0, by omega⟩, (.red .leaf 17 [(6, (.blue 19 .leaf)), (12, (.blue 19 .leaf)), (14, .leaf), (17, (.blue 19 .leaf)), (18, (.blue 19 .leaf)), (19, (.blue 10 (.red .leaf 12 [(0, .leaf), (4, .leaf), (6, .leaf), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (17, .leaf), (20, .leaf)])))])),
  (691, 24, ⟨0, by omega⟩, (.red .leaf 17 [(3, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 10 (.red .leaf 18 [(3, .leaf), (8, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 20 .leaf)), (19, .leaf), (20, (.blue 11 .leaf))]))), (19, (.blue 10 .leaf)), (20, (.blue 11 .leaf))]))
]
lemma chk_r8_d2_1 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_1 = true := by rfl
def tbl_r8_d2_2 : List (Nat × Nat × Fin 15 × Strat) := [
  (693, 24, ⟨1, by omega⟩, (.red .leaf 17 [(10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf))])),
  (694, 48, ⟨0, by omega⟩, (.red .leaf 17 [(12, (.blue 18 .leaf)), (13, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 19 (.red .leaf 11 [(0, .leaf), (3, .leaf), (8, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf)]))), (18, (.blue 17 (.red .leaf 3 [(0, .leaf), (3, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (13, (.blue 20 .leaf)), (14, .leaf), (19, .leaf), (20, (.blue 13 .leaf))]))), (20, (.blue 17 (.red .leaf 13 [(0, .leaf), (3, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)])))])),
  (697, 48, ⟨0, by omega⟩, (.red .leaf 17 [(1, .leaf), (2, .leaf), (6, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf)), (18, .leaf), (20, (.blue 8 .leaf))])),
  (698, 48, ⟨14, by omega⟩, (.red .leaf 0 [(0, (.blue 17 .leaf)), (6, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)])),
  (700, 48, ⟨0, by omega⟩, (.red .leaf 17 [(0, .leaf), (6, (.blue 18 .leaf)), (12, (.blue 18 .leaf)), (13, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 19 .leaf)), (18, (.blue 19 (.red .leaf 13 [(0, .leaf), (1, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf)]))), (19, (.blue 17 (.red .leaf 12 [(0, .leaf), (1, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 13 [(0, .leaf), (1, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (19, .leaf)])))])),
  (760, 24, ⟨0, by omega⟩, (.red .leaf 17 [(0, .leaf), (2, (.blue 18 .leaf)), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf)), (18, (.blue 19 .leaf)), (19, (.blue 10 (.red .leaf 12 [(0, .leaf), (1, .leaf), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (17, .leaf), (20, (.blue 18 .leaf))]))), (20, (.blue 19 .leaf))])),
  (921, 6, ⟨0, by omega⟩, (.red .leaf 19 [(1, .leaf), (2, .leaf), (5, .leaf), (6, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 20 .leaf))])),
  (922, 24, ⟨11, by omega⟩, (.red .leaf 0 [(0, (.blue 5 .leaf)), (2, .leaf), (5, .leaf), (6, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf)])),
  (1551, 24, ⟨0, by omega⟩, (.red .leaf 17 [(8, .leaf), (12, (.blue 19 .leaf)), (14, .leaf), (17, (.blue 19 .leaf)), (18, (.blue 19 .leaf))])),
  (1559, 48, ⟨1, by omega⟩, (.red .leaf 17 [(7, .leaf), (8, .leaf), (13, .leaf), (17, (.blue 18 .leaf))])),
  (1565, 24, ⟨0, by omega⟩, (.red .leaf 18 [(1, (.blue 17 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (14, .leaf), (17, (.blue 1 .leaf)), (18, (.blue 19 .leaf)), (19, (.blue 1 (.red .leaf 12 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (17, .leaf), (20, .leaf)])))])),
  (1566, 24, ⟨3, by omega⟩, (.red .leaf 0 [(0, (.blue 19 (.red .leaf 8 [(5, .leaf), (6, .leaf), (7, .leaf), (8, (.blue 20 .leaf)), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (18, .leaf)]))), (6, .leaf), (11, (.blue 18 (.red .leaf 7 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (19, .leaf), (20, .leaf)]))), (12, (.blue 18 .leaf)), (13, (.blue 18 .leaf)), (17, (.blue 18 .leaf)), (18, (.blue 19 (.red .leaf 13 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, (.blue 20 .leaf)), (14, .leaf), (17, .leaf)]))), (19, (.blue 0 (.red .leaf 12 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (12, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 18 .leaf)), (20, (.blue 18 .leaf))]))), (20, (.blue 18 (.red .leaf 0 [(0, (.blue 8 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (19, .leaf)])))]))
]
lemma chk_r8_d2_2 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_2 = true := by rfl
def tbl_r8_d2_3 : List (Nat × Nat × Fin 15 × Strat) := [
  (1575, 48, ⟨1, by omega⟩, (.red .leaf 17 [(13, .leaf), (14, .leaf), (17, (.blue 18 .leaf))])),
  (1581, 24, ⟨0, by omega⟩, (.red .leaf 17 [(4, .leaf), (6, (.blue 1 .leaf)), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf)), (18, (.blue 19 .leaf))])),
  (1582, 24, ⟨0, by omega⟩, (.red .leaf 17 [(12, (.blue 19 .leaf)), (17, (.blue 19 .leaf)), (18, (.blue 19 .leaf))])),
  (1587, 24, ⟨0, by omega⟩, (.red .leaf 17 [(6, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 19 (.red .leaf 11 [(2, .leaf), (3, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf)]))), (20, (.blue 11 .leaf))])),
  (1589, 48, ⟨1, by omega⟩, (.red .leaf 17 [(3, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (19, .leaf), (20, .leaf)])),
  (1590, 48, ⟨12, by omega⟩, (.red .leaf 17 [(0, (.blue 18 .leaf)), (6, (.blue 18 .leaf)), (12, .leaf), (14, .leaf), (17, (.blue 18 .leaf))])),
  (1596, 24, ⟨0, by omega⟩, (.red .leaf 17 [(0, .leaf), (6, (.blue 1 .leaf)), (11, (.blue 1 .leaf)), (12, (.blue 18 .leaf)), (13, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 19 .leaf)), (18, (.blue 17 (.red .leaf 12 [(0, .leaf), (1, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, (.blue 19 .leaf)), (13, (.blue 20 .leaf)), (14, .leaf), (20, (.blue 13 .leaf))]))), (19, (.blue 17 (.red .leaf 12 [(0, .leaf), (1, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 13 [(0, .leaf), (1, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)])))])),
  (1607, 48, ⟨1, by omega⟩, (.red .leaf 17 [(13, .leaf), (14, .leaf), (17, (.blue 18 .leaf))])),
  (1611, 48, ⟨0, by omega⟩, (.red .leaf 17 [(4, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf))])),
  (1613, 48, ⟨0, by omega⟩, (.red .leaf 1 [(1, (.blue 17 .leaf)), (4, .leaf), (7, (.blue 12 .leaf)), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (18, (.blue 19 .leaf)), (19, (.blue 1 (.red .leaf 12 [(4, .leaf), (5, .leaf), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (17, .leaf), (20, .leaf)]))), (20, .leaf)])),
  (1614, 48, ⟨0, by omega⟩, (.red .leaf 19 [(0, (.blue 17 .leaf)), (4, (.blue 17 .leaf)), (5, (.blue 17 .leaf)), (8, (.blue 17 .leaf)), (11, (.blue 17 .leaf)), (14, .leaf), (19, (.blue 17 (.red .leaf 12 [(0, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (20, .leaf)])))])),
  (1619, 48, ⟨1, by omega⟩, (.red .leaf 17 [(3, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (19, .leaf)]))
]
lemma chk_r8_d2_3 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_3 = true := by rfl
def tbl_r8_d2_4 : List (Nat × Nat × Fin 15 × Strat) := [
  (1621, 48, ⟨0, by omega⟩, (.red .leaf 1 [(1, .leaf), (3, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 20 .leaf)), (19, .leaf), (20, (.blue 13 .leaf))])),
  (1622, 48, ⟨1, by omega⟩, (.red .leaf 17 [(17, (.blue 18 .leaf))])),
  (1625, 48, ⟨0, by omega⟩, (.red .leaf 1 [(1, .leaf), (2, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, (.blue 17 .leaf)), (20, .leaf)])),
  (1626, 48, ⟨3, by omega⟩, (.red .leaf 0 [(0, (.blue 19 .leaf)), (2, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (18, .leaf)])),
  (1628, 48, ⟨13, by omega⟩, (.red .leaf 1 [(0, (.blue 7 .leaf)), (1, (.blue 17 .leaf)), (5, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 19 .leaf)), (19, (.blue 18 .leaf)), (20, .leaf)])),
  (1638, 24, ⟨1, by omega⟩, (.red (.blue 17 .leaf) 17 [(17, (.blue 18 .leaf))])),
  (1642, 24, ⟨0, by omega⟩, (.red .leaf 17 [(14, .leaf), (17, (.blue 19 .leaf))])),
  (1644, 48, ⟨0, by omega⟩, (.red .leaf 19 [(0, (.blue 1 .leaf)), (1, (.blue 17 .leaf)), (4, (.blue 1 .leaf)), (8, (.blue 17 .leaf)), (11, (.blue 1 .leaf)), (12, (.blue 18 .leaf)), (13, (.blue 18 .leaf)), (14, .leaf), (19, (.blue 17 (.red .leaf 12 [(0, .leaf), (1, .leaf), (4, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (20, .leaf)])))])),
  (1649, 48, ⟨0, by omega⟩, (.red .leaf 2 [(1, .leaf), (2, .leaf), (3, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf)), (19, (.blue 7 .leaf)), (20, .leaf)])),
  (1650, 48, ⟨12, by omega⟩, (.red .leaf 2 [(2, (.blue 18 .leaf)), (3, (.blue 17 .leaf)), (7, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (19, (.blue 17 .leaf)), (20, .leaf)])),
  (1652, 48, ⟨1, by omega⟩, (.red .leaf 17 [(13, .leaf), (17, (.blue 18 .leaf))])),
  (1656, 48, ⟨0, by omega⟩, (.red .leaf 17 [(0, .leaf), (2, (.blue 1 .leaf)), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf))]))
]
lemma chk_r8_d2_4 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_4 = true := by rfl
def tbl_r8_d2_5 : List (Nat × Nat × Fin 15 × Strat) := [
  (1740, 12, ⟨0, by omega⟩, (.red .leaf 18 [(0, (.blue 12 .leaf)), (1, (.blue 19 .leaf)), (5, (.blue 19 .leaf)), (11, .leaf), (13, (.blue 12 .leaf)), (14, .leaf), (17, (.blue 19 .leaf)), (18, (.blue 19 .leaf)), (19, (.blue 17 (.red .leaf 12 [(0, .leaf), (1, .leaf), (4, .leaf), (5, .leaf), (8, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (20, .leaf)])))])),
  (1745, 24, ⟨2, by omega⟩, (.red .leaf 17 [(1, .leaf), (2, (.blue 5 .leaf)), (3, (.blue 5 .leaf)), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 5 .leaf))])),
  (1746, 24, ⟨13, by omega⟩, (.red .leaf 5 [(2, .leaf), (3, .leaf), (5, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (1748, 48, ⟨13, by omega⟩, .leaf),
  (1776, 24, ⟨13, by omega⟩, (.red .leaf 0 [(0, (.blue 17 .leaf)), (1, .leaf), (2, .leaf), (3, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, .leaf)])),
  (1811, 24, ⟨5, by omega⟩, (.red .leaf 2 [(2, (.blue 6 .leaf)), (3, (.blue 7 .leaf)), (5, (.blue 17 .leaf)), (7, (.blue 3 .leaf)), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 5 .leaf)), (19, (.blue 3 .leaf)), (20, (.blue 17 .leaf))])),
  (1813, 48, ⟨0, by omega⟩, (.red .leaf 13 [(1, .leaf), (3, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (19, .leaf), (20, (.blue 18 .leaf))])),
  (1814, 48, ⟨0, by omega⟩, (.red .leaf 17 [(0, .leaf), (7, .leaf), (12, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 11 (.red .leaf 19 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 3 .leaf)), (20, .leaf)]))), (18, (.blue 20 .leaf)), (20, (.blue 11 (.red .leaf 18 [(0, .leaf), (3, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (12, .leaf), (14, .leaf), (17, .leaf), (18, (.blue 13 .leaf))])))])),
  (1820, 24, ⟨8, by omega⟩, (.red .leaf 20 [(0, .leaf), (1, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (18, .leaf), (20, .leaf)])),
  (1842, 12, ⟨0, by omega⟩, (.red .leaf 17 [(0, .leaf), (12, .leaf), (13, (.blue 11 .leaf)), (14, .leaf), (17, (.blue 19 (.red .leaf 11 [(0, .leaf), (2, .leaf), (3, .leaf), (6, .leaf), (7, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf)]))), (20, (.blue 11 .leaf))])),
  (1844, 48, ⟨6, by omega⟩, (.red .leaf 0 [(0, (.blue 20 .leaf)), (3, .leaf), (6, .leaf), (7, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)])),
  (1876, 24, ⟨8, by omega⟩, .leaf)
]
lemma chk_r8_d2_5 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_5 = true := by rfl
def tbl_r8_d2_6 : List (Nat × Nat × Fin 15 × Strat) := [
  (1880, 24, ⟨11, by omega⟩, .leaf),
  (3591, 24, ⟨0, by omega⟩, (.red .leaf 17 [(6, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 5 (.red .leaf 3 [(3, (.blue 19 .leaf)), (4, (.blue 20 .leaf)), (6, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, (.blue 4 .leaf))]))), (19, (.blue 3 .leaf)), (20, (.blue 4 .leaf))])),
  (3597, 24, ⟨0, by omega⟩, (.red .leaf 17 [(4, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 1 .leaf)), (18, (.blue 12 .leaf)), (20, .leaf)])),
  (3598, 24, ⟨0, by omega⟩, (.red .leaf 17 [(12, (.blue 19 .leaf)), (17, (.blue 19 (.red .leaf 4 [(0, .leaf), (4, (.blue 20 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf)]))), (18, (.blue 19 .leaf))])),
  (3612, 8, ⟨0, by omega⟩, (.red .leaf 1 [(0, .leaf), (1, (.blue 17 .leaf)), (6, .leaf), (12, (.blue 19 .leaf)), (13, (.blue 20 .leaf)), (14, .leaf), (18, (.blue 1 (.red .leaf 12 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (12, (.blue 19 .leaf)), (13, (.blue 20 .leaf)), (14, .leaf), (17, .leaf), (20, (.blue 13 .leaf))]))), (19, (.blue 1 (.red .leaf 12 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (17, .leaf), (20, .leaf)]))), (20, (.blue 1 (.red .leaf 13 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (17, .leaf), (19, .leaf)])))])),
  (3619, 4, ⟨3, by omega⟩, (.red .leaf 17 [(3, (.blue 19 .leaf)), (4, (.blue 20 .leaf)), (7, (.blue 19 .leaf)), (8, (.blue 20 .leaf)), (14, .leaf), (17, (.blue 19 (.red .leaf 8 [(3, .leaf), (6, .leaf), (7, .leaf), (8, (.blue 20 .leaf)), (12, .leaf), (14, .leaf)])))])),
  (3621, 24, ⟨6, by omega⟩, (.red .leaf 1 [(1, (.blue 17 .leaf)), (6, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 17 .leaf)), (19, (.blue 3 .leaf)), (20, (.blue 4 .leaf))])),
  (3622, 24, ⟨3, by omega⟩, (.red .leaf 17 [(6, .leaf), (14, .leaf), (17, (.blue 18 (.red .leaf 7 [(0, .leaf), (3, .leaf), (4, .leaf), (6, .leaf), (7, (.blue 19 .leaf)), (8, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (20, (.blue 8 .leaf))])))])),
  (3628, 24, ⟨6, by omega⟩, (.red .leaf 1 [(1, (.blue 17 .leaf)), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, (.blue 17 .leaf)), (20, .leaf)])),
  (3653, 12, ⟨0, by omega⟩, (.red .leaf 1 [(1, .leaf), (3, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 17 .leaf)), (19, .leaf), (20, .leaf)])),
  (3654, 24, ⟨3, by omega⟩, (.red .leaf 5 [(0, .leaf), (3, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 17 .leaf)), (19, .leaf), (20, .leaf)])),
  (3657, 24, ⟨0, by omega⟩, (.red .leaf 1 [(1, .leaf), (2, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, .leaf)]))
]
lemma chk_r8_d2_6 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_6 = true := by rfl
def tbl_r8_d2_7 : List (Nat × Nat × Fin 15 × Strat) := [
  (3658, 48, ⟨3, by omega⟩, (.red .leaf 7 [(0, .leaf), (2, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (18, .leaf), (20, .leaf)])),
  (3660, 48, ⟨8, by omega⟩, (.red .leaf 7 [(1, .leaf), (4, .leaf), (5, (.blue 17 .leaf)), (7, (.blue 0 .leaf)), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 5 .leaf)), (18, (.blue 17 .leaf)), (20, .leaf)])),
  (3672, 24, ⟨10, by omega⟩, .leaf),
  (5639, 24, ⟨0, by omega⟩, (.red .leaf 3 [(3, (.blue 19 .leaf)), (4, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)])),
  (5646, 8, ⟨3, by omega⟩, (.red .leaf 18 [(0, (.blue 19 .leaf)), (5, (.blue 19 .leaf)), (7, (.blue 19 .leaf)), (18, (.blue 19 .leaf)), (19, (.blue 18 (.red .leaf 0 [(0, (.blue 7 .leaf)), (4, .leaf), (5, .leaf), (6, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (20, .leaf)])))])),
  (5651, 24, ⟨0, by omega⟩, (.red .leaf 3 [(2, .leaf), (3, (.blue 17 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf)), (18, .leaf), (20, (.blue 11 .leaf))])),
  (5654, 24, ⟨12, by omega⟩, (.red .leaf 17 [(0, (.blue 18 .leaf)), (5, .leaf), (6, (.blue 18 .leaf)), (8, .leaf), (17, (.blue 18 .leaf))])),
  (5667, 12, ⟨0, by omega⟩, (.red .leaf 17 [(2, (.blue 3 .leaf)), (4, .leaf), (6, (.blue 7 .leaf)), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf)), (20, .leaf)])),
  (5669, 24, ⟨0, by omega⟩, (.red .leaf 19 [(1, (.blue 3 .leaf)), (3, (.blue 18 .leaf)), (4, .leaf), (6, (.blue 7 .leaf)), (7, (.blue 17 .leaf)), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 3 (.red .leaf 7 [(1, .leaf), (4, .leaf), (6, .leaf), (7, (.blue 17 .leaf)), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, .leaf)]))), (20, .leaf)])),
  (5670, 48, ⟨6, by omega⟩, (.red .leaf 17 [(0, (.blue 3 .leaf)), (4, .leaf), (7, (.blue 0 .leaf)), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf)), (20, .leaf)])),
  (5676, 24, ⟨2, by omega⟩, (.red .leaf 17 [(0, .leaf), (4, (.blue 1 .leaf)), (8, .leaf), (11, .leaf), (13, (.blue 1 .leaf)), (14, (.blue 1 .leaf)), (17, (.blue 1 (.red .leaf 6 [(0, .leaf), (4, .leaf), (6, (.blue 18 .leaf)), (7, (.blue 19 .leaf)), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 7 .leaf)), (20, .leaf)])))])),
  (5681, 24, ⟨12, by omega⟩, .leaf)
]
lemma chk_r8_d2_7 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_7 = true := by rfl
def tbl_r8_d2_8 : List (Nat × Nat × Fin 15 × Strat) := [
  (5682, 24, ⟨12, by omega⟩, (.red .leaf 18 [(0, .leaf), (2, .leaf), (3, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (5684, 48, ⟨6, by omega⟩, (.red .leaf 17 [(0, (.blue 19 .leaf)), (1, .leaf), (3, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (20, (.blue 0 .leaf))])),
  (5744, 24, ⟨0, by omega⟩, (.red .leaf 19 [(0, .leaf), (1, (.blue 17 .leaf)), (2, (.blue 18 .leaf)), (3, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 7 .leaf))])),
  (5905, 4, ⟨0, by omega⟩, .leaf),
  (5906, 24, ⟨5, by omega⟩, .leaf),
  (6159, 24, ⟨2, by omega⟩, (.red .leaf 17 [(4, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (20, .leaf)])),
  (6174, 6, ⟨2, by omega⟩, (.red .leaf 17 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (13, (.blue 18 .leaf)), (14, (.blue 19 .leaf)), (17, (.blue 18 (.red .leaf 10 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, (.blue 19 .leaf)), (13, .leaf), (14, .leaf), (20, .leaf)]))), (18, (.blue 17 (.red .leaf 13 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (13, (.blue 20 .leaf)), (14, .leaf), (19, .leaf)]))), (19, (.blue 17 (.red .leaf 14 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (13, .leaf), (14, (.blue 20 .leaf)), (18, .leaf)]))), (20, (.blue 18 (.red .leaf 14 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (13, .leaf), (14, (.blue 19 .leaf)), (17, .leaf)])))])),
  (6183, 48, ⟨2, by omega⟩, (.red .leaf 9 [(3, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (6189, 24, ⟨2, by omega⟩, .leaf),
  (6190, 24, ⟨2, by omega⟩, (.red .leaf 17 [(0, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 9 (.red .leaf 10 [(0, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, (.blue 19 .leaf)), (13, .leaf), (14, .leaf), (18, .leaf), (20, .leaf)]))), (18, (.blue 9 .leaf)), (19, (.blue 10 .leaf)), (20, .leaf)])),
  (6195, 24, ⟨0, by omega⟩, (.red .leaf 17 [(9, .leaf), (14, .leaf), (17, (.blue 20 .leaf))])),
  (6197, 48, ⟨2, by omega⟩, .leaf)
]
lemma chk_r8_d2_8 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_8 = true := by rfl
def tbl_r8_d2_9 : List (Nat × Nat × Fin 15 × Strat) := [
  (6198, 48, ⟨2, by omega⟩, (.red .leaf 17 [(0, .leaf), (3, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (19, .leaf), (20, (.blue 18 .leaf))])),
  (6204, 24, ⟨12, by omega⟩, (.red .leaf 18 [(1, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (6246, 12, ⟨2, by omega⟩, (.red .leaf 9 [(0, .leaf), (3, .leaf), (4, .leaf), (7, .leaf), (8, .leaf), (9, (.blue 17 .leaf)), (10, .leaf), (13, .leaf), (14, .leaf), (19, .leaf), (20, .leaf)])),
  (6250, 24, ⟨10, by omega⟩, (.red .leaf 0 [(0, (.blue 17 .leaf)), (2, .leaf), (4, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (6252, 48, ⟨10, by omega⟩, .leaf),
  (6264, 12, ⟨2, by omega⟩, (.red .leaf 17 [(0, .leaf), (1, .leaf), (2, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (19, (.blue 20 .leaf)), (20, (.blue 19 .leaf))])),
  (6348, 6, ⟨0, by omega⟩, (.red (.blue 18 .leaf) 18 [(18, (.blue 19 .leaf))])),
  (6354, 6, ⟨2, by omega⟩, .leaf),
  (6663, 24, ⟨0, by omega⟩, (.red .leaf 3 [(3, (.blue 18 .leaf)), (4, (.blue 17 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 20 .leaf)), (18, (.blue 19 .leaf)), (20, (.blue 4 .leaf))])),
  (6667, 48, ⟨2, by omega⟩, (.red .leaf 18 [(2, .leaf), (4, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (6669, 48, ⟨0, by omega⟩, (.red .leaf 18 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 19 .leaf))])),
  (6670, 48, ⟨2, by omega⟩, (.red .leaf 17 [(0, .leaf), (7, .leaf), (8, .leaf), (17, (.blue 18 .leaf))]))
]
lemma chk_r8_d2_9 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_9 = true := by rfl
def tbl_r8_d2_10 : List (Nat × Nat × Fin 15 × Strat) := [
  (6681, 24, ⟨2, by omega⟩, .leaf),
  (6682, 48, ⟨5, by omega⟩, (.red .leaf 19 [(2, (.blue 0 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (13, .leaf), (17, (.blue 18 .leaf)), (18, (.blue 2 .leaf)), (19, (.blue 20 .leaf))])),
  (6691, 24, ⟨0, by omega⟩, (.red .leaf 17 [(2, .leaf), (3, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 20 .leaf))])),
  (6693, 24, ⟨0, by omega⟩, (.red .leaf 17 [(1, .leaf), (3, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 20 .leaf)), (18, (.blue 19 .leaf)), (19, (.blue 18 .leaf))])),
  (6694, 48, ⟨2, by omega⟩, (.red .leaf 17 [(0, .leaf), (8, .leaf), (14, .leaf), (17, (.blue 18 .leaf))])),
  (6697, 48, ⟨2, by omega⟩, .leaf),
  (6698, 48, ⟨5, by omega⟩, (.red .leaf 7 [(2, .leaf), (4, .leaf), (6, (.blue 17 .leaf)), (7, (.blue 0 .leaf)), (8, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (18, (.blue 6 .leaf)), (20, .leaf)])),
  (6700, 48, ⟨2, by omega⟩, (.red .leaf 17 [(0, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (19, .leaf), (20, .leaf)])),
  (6705, 48, ⟨12, by omega⟩, .leaf),
  (6706, 48, ⟨0, by omega⟩, (.red .leaf 17 [(0, .leaf), (14, .leaf), (17, (.blue 20 .leaf))])),
  (6708, 48, ⟨2, by omega⟩, (.red .leaf 17 [(0, .leaf), (3, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 18 .leaf)), (19, .leaf), (20, (.blue 18 .leaf))])),
  (6712, 48, ⟨12, by omega⟩, .leaf)
]
lemma chk_r8_d2_10 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_10 = true := by rfl
def tbl_r8_d2_11 : List (Nat × Nat × Fin 15 × Strat) := [
  (6760, 48, ⟨2, by omega⟩, (.red .leaf 17 [(0, .leaf), (2, .leaf), (4, .leaf), (7, .leaf), (8, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf))])),
  (6793, 24, ⟨2, by omega⟩, .leaf),
  (6794, 48, ⟨4, by omega⟩, (.red .leaf 2 [(0, .leaf), (2, .leaf), (4, .leaf), (5, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (20, .leaf)])),
  (6796, 48, ⟨7, by omega⟩, .leaf),
  (6801, 24, ⟨2, by omega⟩, .leaf),
  (6802, 48, ⟨5, by omega⟩, .leaf),
  (6804, 48, ⟨7, by omega⟩, .leaf),
  (6808, 48, ⟨10, by omega⟩, .leaf),
  (7683, 24, ⟨5, by omega⟩, (.red .leaf 6 [(3, (.blue 7 .leaf)), (4, .leaf), (5, .leaf), (6, (.blue 2 .leaf)), (7, (.blue 3 .leaf)), (8, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (19, (.blue 7 .leaf)), (20, .leaf)])),
  (7685, 48, ⟨2, by omega⟩, .leaf),
  (7686, 48, ⟨3, by omega⟩, (.red .leaf 18 [(0, (.blue 3 .leaf)), (5, (.blue 17 .leaf)), (6, .leaf), (7, (.blue 3 .leaf)), (8, .leaf), (13, (.blue 17 .leaf)), (14, .leaf), (18, (.blue 19 .leaf)), (20, (.blue 17 .leaf))])),
  (7692, 24, ⟨2, by omega⟩, (.red .leaf 1 [(0, .leaf), (1, (.blue 17 .leaf)), (4, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)]))
]
lemma chk_r8_d2_11 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_11 = true := by rfl
def tbl_r8_d2_12 : List (Nat × Nat × Fin 15 × Strat) := [
  (7697, 24, ⟨2, by omega⟩, .leaf),
  (7698, 24, ⟨5, by omega⟩, (.red .leaf 18 [(0, .leaf), (2, .leaf), (3, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (7700, 48, ⟨2, by omega⟩, (.red .leaf 17 [(0, .leaf), (3, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (13, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 1 .leaf)), (19, .leaf), (20, (.blue 13 .leaf))])),
  (7714, 12, ⟨3, by omega⟩, (.red .leaf 17 [(6, .leaf), (14, .leaf), (17, (.blue 18 (.red .leaf 7 [(0, .leaf), (2, .leaf), (3, .leaf), (4, .leaf), (6, .leaf), (7, (.blue 19 .leaf)), (8, (.blue 20 .leaf)), (13, .leaf), (14, .leaf), (20, (.blue 8 .leaf))])))])),
  (7716, 48, ⟨6, by omega⟩, (.red .leaf 17 [(0, .leaf), (1, .leaf), (3, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (20, .leaf)])),
  (7728, 24, ⟨12, by omega⟩, .leaf),
  (7748, 24, ⟨0, by omega⟩, (.red .leaf 18 [(0, .leaf), (1, (.blue 3 .leaf)), (4, .leaf), (5, (.blue 7 .leaf)), (8, .leaf), (14, .leaf), (18, (.blue 19 .leaf))])),
  (7752, 24, ⟨10, by omega⟩, .leaf),
  (7760, 48, ⟨13, by omega⟩, .leaf),
  (7952, 12, ⟨2, by omega⟩, .leaf),
  (15363, 24, ⟨1, by omega⟩, .leaf),
  (15366, 12, ⟨4, by omega⟩, (.red .leaf 18 [(0, .leaf), (4, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (14, .leaf), (18, (.blue 19 .leaf)), (19, (.blue 3 .leaf)), (20, (.blue 17 .leaf))]))
]
lemma chk_r8_d2_12 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_12 = true := by rfl
def tbl_r8_d2_13 : List (Nat × Nat × Fin 15 × Strat) := [
  (15370, 24, ⟨1, by omega⟩, (.red .leaf 18 [(0, .leaf), (4, (.blue 17 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (14, .leaf), (17, (.blue 20 .leaf)), (18, (.blue 2 .leaf)), (20, (.blue 4 .leaf))])),
  (15394, 12, ⟨1, by omega⟩, (.red .leaf 9 [(0, .leaf), (2, .leaf), (3, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (14, .leaf), (17, (.blue 20 .leaf)), (19, .leaf), (20, (.blue 17 .leaf))])),
  (15396, 12, ⟨6, by omega⟩, .leaf),
  (15400, 24, ⟨9, by omega⟩, .leaf),
  (15873, 6, ⟨0, by omega⟩, .leaf),
  (15874, 24, ⟨3, by omega⟩, (.red .leaf 17 [(0, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (14, .leaf), (17, (.blue 18 .leaf))])),
  (15880, 24, ⟨11, by omega⟩, .leaf),
  (32256, 1, ⟨0, by omega⟩, (.red .leaf 17 [(0, .leaf), (1, .leaf), (2, .leaf), (3, .leaf), (4, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (17, (.blue 19 .leaf)), (18, (.blue 19 .leaf))]))
]
lemma chk_r8_d2_13 : checkTableChunk 2 6 8 true permChunks_d2 tbl_r8_d2_13 = true := by rfl
def tbl_r8_d2 : List (Nat × Nat × Fin 15 × Strat) := tbl_r8_d2_0 ++ tbl_r8_d2_1 ++ tbl_r8_d2_2 ++ tbl_r8_d2_3 ++ tbl_r8_d2_4 ++ tbl_r8_d2_5 ++ tbl_r8_d2_6 ++ tbl_r8_d2_7 ++ tbl_r8_d2_8 ++ tbl_r8_d2_9 ++ tbl_r8_d2_10 ++ tbl_r8_d2_11 ++ tbl_r8_d2_12 ++ tbl_r8_d2_13
lemma sort_r8_d2 : isStrictlySorted (tbl_r8_d2.map Prod.fst) = true := by rfl
lemma sum_r8_d2_0 : (tbl_r8_d2_0.map (fun e => e.2.1)).sum = 222 := by rfl
lemma sum_r8_d2_1 : (tbl_r8_d2_1.map (fun e => e.2.1)).sum = 348 := by rfl
lemma sum_r8_d2_2 : (tbl_r8_d2_2.map (fun e => e.2.1)).sum = 390 := by rfl
lemma sum_r8_d2_3 : (tbl_r8_d2_3.map (fun e => e.2.1)).sum = 480 := by rfl
lemma sum_r8_d2_4 : (tbl_r8_d2_4.map (fun e => e.2.1)).sum = 528 := by rfl
lemma sum_r8_d2_5 : (tbl_r8_d2_5.map (fun e => e.2.1)).sum = 360 := by rfl
lemma sum_r8_d2_6 : (tbl_r8_d2_6.map (fun e => e.2.1)).sum = 240 := by rfl
lemma sum_r8_d2_7 : (tbl_r8_d2_7.map (fun e => e.2.1)).sum = 332 := by rfl
lemma sum_r8_d2_8 : (tbl_r8_d2_8.map (fun e => e.2.1)).sum = 322 := by rfl
lemma sum_r8_d2_9 : (tbl_r8_d2_9.map (fun e => e.2.1)).sum = 348 := by rfl
lemma sum_r8_d2_10 : (tbl_r8_d2_10.map (fun e => e.2.1)).sum = 504 := by rfl
lemma sum_r8_d2_11 : (tbl_r8_d2_11.map (fun e => e.2.1)).sum = 480 := by rfl
lemma sum_r8_d2_12 : (tbl_r8_d2_12.map (fun e => e.2.1)).sum = 324 := by rfl
lemma sum_r8_d2_13 : (tbl_r8_d2_13.map (fun e => e.2.1)).sum = 127 := by rfl
lemma sum_r8_d2 : (tbl_r8_d2.map (fun e => e.2.1)).sum = Nat.choose 15 6 := by
  simp only [tbl_r8_d2, List.map_append, List.sum_append, sum_r8_d2_0, sum_r8_d2_1, sum_r8_d2_2, sum_r8_d2_3, sum_r8_d2_4, sum_r8_d2_5, sum_r8_d2_6, sum_r8_d2_7, sum_r8_d2_8, sum_r8_d2_9, sum_r8_d2_10, sum_r8_d2_11, sum_r8_d2_12, sum_r8_d2_13]; rfl
lemma win_r8_d2 (φ : O0Emb) (FO : Finset E11) (hFO : FO ⊆ cliqueEdges O0)
    (hcard : (cliqueEdges O0 \ FO).card = 8)
    (htop : ∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ (cliqueEdges O0 \ FO) ↔ i.val < 2) :
    ∃ (M : Matching6 (φ.f 6)) (steps : Nat), o0Win M steps true FO ∅ := by
  refine table_win_of_chunks (d0 := 2) (rO := 8) (fuel := 8) (by omega) (by omega) true
    checkPermChunks_d2 sort_r8_d2 sum_r8_d2 ?_ φ FO hFO hcard htop
  intro e he
  simp only [tbl_r8_d2, List.mem_append] at he
  have h : decide (popcount15 e.1 = 6) && checkTableEntry 2 8 true permChunks_d2 e = true := by
    rcases he with he | h13
    swap; · exact List.all_eq_true.mp chk_r8_d2_13 e h13
    rcases he with he | h12
    swap; · exact List.all_eq_true.mp chk_r8_d2_12 e h12
    rcases he with he | h11
    swap; · exact List.all_eq_true.mp chk_r8_d2_11 e h11
    rcases he with he | h10
    swap; · exact List.all_eq_true.mp chk_r8_d2_10 e h10
    rcases he with he | h9
    swap; · exact List.all_eq_true.mp chk_r8_d2_9 e h9
    rcases he with he | h8
    swap; · exact List.all_eq_true.mp chk_r8_d2_8 e h8
    rcases he with he | h7
    swap; · exact List.all_eq_true.mp chk_r8_d2_7 e h7
    rcases he with he | h6
    swap; · exact List.all_eq_true.mp chk_r8_d2_6 e h6
    rcases he with he | h5
    swap; · exact List.all_eq_true.mp chk_r8_d2_5 e h5
    rcases he with he | h4
    swap; · exact List.all_eq_true.mp chk_r8_d2_4 e h4
    rcases he with he | h3
    swap; · exact List.all_eq_true.mp chk_r8_d2_3 e h3
    rcases he with he | h2
    swap; · exact List.all_eq_true.mp chk_r8_d2_2 e h2
    rcases he with he | h1
    swap; · exact List.all_eq_true.mp chk_r8_d2_1 e h1
    exact List.all_eq_true.mp chk_r8_d2_0 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h

def tbl_r7_d0_0 : List (Nat × Nat × Fin 15 × Strat) := [
  (127, 180, ⟨0, by omega⟩, .leaf),
  (239, 60, ⟨0, by omega⟩, .leaf),
  (247, 180, ⟨0, by omega⟩, .leaf),
  (254, 120, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d0_0 : checkTableChunk 0 7 8 true permChunks_d0 tbl_r7_d0_0 = true := by rfl
def tbl_r7_d0_1 : List (Nat × Nat × Fin 15 × Strat) := [
  (623, 120, ⟨0, by omega⟩, .leaf),
  (635, 180, ⟨0, by omega⟩, .leaf),
  (671, 90, ⟨0, by omega⟩, .leaf),
  (687, 360, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d0_1 : checkTableChunk 0 7 8 true permChunks_d0 tbl_r7_d0_1 = true := by rfl
def tbl_r7_d0_2 : List (Nat × Nat × Fin 15 × Strat) := [
  (695, 720, ⟨0, by omega⟩, .leaf),
  (701, 720, ⟨0, by omega⟩, .leaf),
  (750, 180, ⟨0, by omega⟩, .leaf),
  (758, 180, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d0_2 : checkTableChunk 0 7 8 true permChunks_d0 tbl_r7_d0_2 = true := by rfl
def tbl_r7_d0_3 : List (Nat × Nat × Fin 15 × Strat) := [
  (761, 360, ⟨0, by omega⟩, .leaf),
  (762, 720, ⟨0, by omega⟩, .leaf),
  (923, 360, ⟨0, by omega⟩, .leaf),
  (926, 180, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d0_3 : checkTableChunk 0 7 8 true permChunks_d0 tbl_r7_d0_3 = true := by rfl
def tbl_r7_d0_4 : List (Nat × Nat × Fin 15 × Strat) := [
  (954, 180, ⟨0, by omega⟩, .leaf),
  (956, 180, ⟨0, by omega⟩, .leaf),
  (1749, 360, ⟨0, by omega⟩, .leaf),
  (1780, 360, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d0_4 : checkTableChunk 0 7 8 true permChunks_d0 tbl_r7_d0_4 = true := by rfl
def tbl_r7_d0_5 : List (Nat × Nat × Fin 15 × Strat) := [
  (1881, 360, ⟨0, by omega⟩, .leaf),
  (1884, 180, ⟨0, by omega⟩, .leaf),
  (5872, 15, ⟨0, by omega⟩, .leaf),
  (5907, 90, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d0_5 : checkTableChunk 0 7 8 true permChunks_d0 tbl_r7_d0_5 = true := by rfl
def tbl_r7_d0 : List (Nat × Nat × Fin 15 × Strat) := tbl_r7_d0_0 ++ tbl_r7_d0_1 ++ tbl_r7_d0_2 ++ tbl_r7_d0_3 ++ tbl_r7_d0_4 ++ tbl_r7_d0_5
lemma sort_r7_d0 : isStrictlySorted (tbl_r7_d0.map Prod.fst) = true := by rfl
lemma sum_r7_d0_0 : (tbl_r7_d0_0.map (fun e => e.2.1)).sum = 540 := by rfl
lemma sum_r7_d0_1 : (tbl_r7_d0_1.map (fun e => e.2.1)).sum = 750 := by rfl
lemma sum_r7_d0_2 : (tbl_r7_d0_2.map (fun e => e.2.1)).sum = 1800 := by rfl
lemma sum_r7_d0_3 : (tbl_r7_d0_3.map (fun e => e.2.1)).sum = 1620 := by rfl
lemma sum_r7_d0_4 : (tbl_r7_d0_4.map (fun e => e.2.1)).sum = 1080 := by rfl
lemma sum_r7_d0_5 : (tbl_r7_d0_5.map (fun e => e.2.1)).sum = 645 := by rfl
lemma sum_r7_d0 : (tbl_r7_d0.map (fun e => e.2.1)).sum = Nat.choose 15 7 := by
  simp only [tbl_r7_d0, List.map_append, List.sum_append, sum_r7_d0_0, sum_r7_d0_1, sum_r7_d0_2, sum_r7_d0_3, sum_r7_d0_4, sum_r7_d0_5]; rfl
lemma win_r7_d0 (φ : O0Emb) (FO : Finset E11) (hFO : FO ⊆ cliqueEdges O0)
    (hcard : (cliqueEdges O0 \ FO).card = 7)
    (htop : ∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ (cliqueEdges O0 \ FO) ↔ i.val < 0) :
    ∃ (M : Matching6 (φ.f 6)) (steps : Nat), o0Win M steps true FO ∅ := by
  refine table_win_of_chunks (d0 := 0) (rO := 7) (fuel := 8) (by omega) (by omega) true
    checkPermChunks_d0 sort_r7_d0 sum_r7_d0 ?_ φ FO hFO hcard htop
  intro e he
  simp only [tbl_r7_d0, List.mem_append] at he
  have h : decide (popcount15 e.1 = 7) && checkTableEntry 0 8 true permChunks_d0 e = true := by
    rcases he with he | h5
    swap; · exact List.all_eq_true.mp chk_r7_d0_5 e h5
    rcases he with he | h4
    swap; · exact List.all_eq_true.mp chk_r7_d0_4 e h4
    rcases he with he | h3
    swap; · exact List.all_eq_true.mp chk_r7_d0_3 e h3
    rcases he with he | h2
    swap; · exact List.all_eq_true.mp chk_r7_d0_2 e h2
    rcases he with he | h1
    swap; · exact List.all_eq_true.mp chk_r7_d0_1 e h1
    exact List.all_eq_true.mp chk_r7_d0_0 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h

def tbl_r7_d1_0 : List (Nat × Nat × Fin 15 × Strat) := [
  (63, 10, ⟨0, by omega⟩, (.red .leaf 17 [(6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (17, (.blue 18 (.red .leaf 10 [(6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, (.blue 19 .leaf)), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (20, (.blue 11 .leaf))]))), (18, (.blue 17 (.red .leaf 12 [(6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 19 .leaf)), (13, (.blue 20 .leaf)), (14, .leaf), (16, .leaf), (20, (.blue 13 .leaf))]))), (19, (.blue 17 (.red .leaf 12 [(6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 13 [(6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (16, .leaf), (19, .leaf)])))])),
  (111, 60, ⟨3, by omega⟩, .leaf),
  (123, 60, ⟨1, by omega⟩, .leaf),
  (126, 30, ⟨3, by omega⟩, .leaf),
  (231, 60, ⟨0, by omega⟩, .leaf),
  (238, 20, ⟨3, by omega⟩, .leaf),
  (243, 60, ⟨0, by omega⟩, .leaf),
  (246, 60, ⟨3, by omega⟩, .leaf),
  (483, 20, ⟨0, by omega⟩, .leaf),
  (486, 30, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d1_0 : checkTableChunk 1 6 8 true permChunks_d1 tbl_r7_d1_0 = true := by rfl
def tbl_r7_d1_1 : List (Nat × Nat × Fin 15 × Strat) := [
  (615, 10, ⟨0, by omega⟩, .leaf),
  (619, 60, ⟨0, by omega⟩, .leaf),
  (633, 30, ⟨0, by omega⟩, .leaf),
  (655, 15, ⟨0, by omega⟩, .leaf),
  (663, 60, ⟨0, by omega⟩, .leaf),
  (679, 120, ⟨0, by omega⟩, .leaf),
  (685, 120, ⟨0, by omega⟩, .leaf),
  (691, 60, ⟨0, by omega⟩, .leaf),
  (693, 120, ⟨0, by omega⟩, .leaf),
  (694, 120, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d1_1 : checkTableChunk 1 6 8 true permChunks_d1 tbl_r7_d1_1 = true := by rfl
def tbl_r7_d1_2 : List (Nat × Nat × Fin 15 × Strat) := [
  (700, 60, ⟨0, by omega⟩, .leaf),
  (739, 120, ⟨0, by omega⟩, .leaf),
  (742, 60, ⟨0, by omega⟩, .leaf),
  (745, 60, ⟨0, by omega⟩, .leaf),
  (746, 120, ⟨0, by omega⟩, .leaf),
  (753, 60, ⟨0, by omega⟩, .leaf),
  (754, 120, ⟨0, by omega⟩, .leaf),
  (760, 60, ⟨0, by omega⟩, .leaf),
  (903, 30, ⟨0, by omega⟩, .leaf),
  (907, 120, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d1_2 : checkTableChunk 1 6 8 true permChunks_d1 tbl_r7_d1_2 = true := by rfl
def tbl_r7_d1_3 : List (Nat × Nat × Fin 15 × Strat) := [
  (910, 60, ⟨0, by omega⟩, .leaf),
  (921, 30, ⟨0, by omega⟩, .leaf),
  (922, 60, ⟨0, by omega⟩, .leaf),
  (931, 60, ⟨0, by omega⟩, .leaf),
  (933, 60, ⟨0, by omega⟩, .leaf),
  (934, 60, ⟨0, by omega⟩, .leaf),
  (937, 120, ⟨0, by omega⟩, .leaf),
  (938, 120, ⟨0, by omega⟩, .leaf),
  (940, 120, ⟨0, by omega⟩, .leaf),
  (952, 60, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d1_3 : checkTableChunk 1 6 8 true permChunks_d1 tbl_r7_d1_3 = true := by rfl
def tbl_r7_d1_4 : List (Nat × Nat × Fin 15 × Strat) := [
  (993, 30, ⟨0, by omega⟩, .leaf),
  (994, 60, ⟨0, by omega⟩, .leaf),
  (1000, 60, ⟨0, by omega⟩, .leaf),
  (1731, 30, ⟨0, by omega⟩, .leaf),
  (1733, 60, ⟨0, by omega⟩, .leaf),
  (1745, 60, ⟨0, by omega⟩, .leaf),
  (1761, 60, ⟨0, by omega⟩, .leaf),
  (1764, 60, ⟨0, by omega⟩, .leaf),
  (1776, 30, ⟨0, by omega⟩, .leaf),
  (1859, 60, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d1_4 : checkTableChunk 1 6 8 true permChunks_d1 tbl_r7_d1_4 = true := by rfl
def tbl_r7_d1_5 : List (Nat × Nat × Fin 15 × Strat) := [
  (1861, 120, ⟨0, by omega⟩, .leaf),
  (1865, 120, ⟨0, by omega⟩, .leaf),
  (1866, 120, ⟨1, by omega⟩, .leaf),
  (1868, 120, ⟨0, by omega⟩, .leaf),
  (1880, 60, ⟨0, by omega⟩, .leaf),
  (1889, 120, ⟨0, by omega⟩, .leaf),
  (1892, 60, ⟨0, by omega⟩, .leaf),
  (1896, 120, ⟨0, by omega⟩, .leaf),
  (1985, 60, ⟨0, by omega⟩, .leaf),
  (1986, 60, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d1_5 : checkTableChunk 1 6 8 true permChunks_d1 tbl_r7_d1_5 = true := by rfl
def tbl_r7_d1_6 : List (Nat × Nat × Fin 15 × Strat) := [
  (1988, 120, ⟨0, by omega⟩, .leaf),
  (2000, 60, ⟨0, by omega⟩, .leaf),
  (2016, 60, ⟨0, by omega⟩, .leaf),
  (4032, 10, ⟨0, by omega⟩, .leaf),
  (5856, 5, ⟨12, by omega⟩, .leaf),
  (5891, 60, ⟨0, by omega⟩, .leaf),
  (5894, 30, ⟨0, by omega⟩, .leaf),
  (5905, 10, ⟨0, by omega⟩, .leaf),
  (5921, 60, ⟨0, by omega⟩, .leaf),
  (5922, 60, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d1_6 : checkTableChunk 1 6 8 true permChunks_d1 tbl_r7_d1_6 = true := by rfl
def tbl_r7_d1_7 : List (Nat × Nat × Fin 15 × Strat) := [
  (5924, 120, ⟨0, by omega⟩, .leaf),
  (5936, 60, ⟨0, by omega⟩, .leaf),
  (5984, 60, ⟨0, by omega⟩, .leaf),
  (6624, 15, ⟨2, by omega⟩, .leaf),
  (7041, 60, ⟨0, by omega⟩, .leaf),
  (7072, 60, ⟨0, by omega⟩, .leaf)
]
set_option maxRecDepth 2048 in
lemma chk_r7_d1_7 : checkTableChunk 1 6 8 true permChunks_d1 tbl_r7_d1_7 = true := by rfl
def tbl_r7_d1 : List (Nat × Nat × Fin 15 × Strat) := tbl_r7_d1_0 ++ tbl_r7_d1_1 ++ tbl_r7_d1_2 ++ tbl_r7_d1_3 ++ tbl_r7_d1_4 ++ tbl_r7_d1_5 ++ tbl_r7_d1_6 ++ tbl_r7_d1_7
lemma sort_r7_d1 : isStrictlySorted (tbl_r7_d1.map Prod.fst) = true := by rfl
lemma sum_r7_d1_0 : (tbl_r7_d1_0.map (fun e => e.2.1)).sum = 410 := by rfl
lemma sum_r7_d1_1 : (tbl_r7_d1_1.map (fun e => e.2.1)).sum = 715 := by rfl
lemma sum_r7_d1_2 : (tbl_r7_d1_2.map (fun e => e.2.1)).sum = 810 := by rfl
lemma sum_r7_d1_3 : (tbl_r7_d1_3.map (fun e => e.2.1)).sum = 750 := by rfl
lemma sum_r7_d1_4 : (tbl_r7_d1_4.map (fun e => e.2.1)).sum = 510 := by rfl
lemma sum_r7_d1_5 : (tbl_r7_d1_5.map (fun e => e.2.1)).sum = 960 := by rfl
lemma sum_r7_d1_6 : (tbl_r7_d1_6.map (fun e => e.2.1)).sum = 475 := by rfl
lemma sum_r7_d1_7 : (tbl_r7_d1_7.map (fun e => e.2.1)).sum = 375 := by rfl
lemma sum_r7_d1 : (tbl_r7_d1.map (fun e => e.2.1)).sum = Nat.choose 15 6 := by
  simp only [tbl_r7_d1, List.map_append, List.sum_append, sum_r7_d1_0, sum_r7_d1_1, sum_r7_d1_2, sum_r7_d1_3, sum_r7_d1_4, sum_r7_d1_5, sum_r7_d1_6, sum_r7_d1_7]; rfl
lemma win_r7_d1 (φ : O0Emb) (FO : Finset E11) (hFO : FO ⊆ cliqueEdges O0)
    (hcard : (cliqueEdges O0 \ FO).card = 7)
    (htop : ∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ (cliqueEdges O0 \ FO) ↔ i.val < 1) :
    ∃ (M : Matching6 (φ.f 6)) (steps : Nat), o0Win M steps true FO ∅ := by
  refine table_win_of_chunks (d0 := 1) (rO := 7) (fuel := 8) (by omega) (by omega) true
    checkPermChunks_d1 sort_r7_d1 sum_r7_d1 ?_ φ FO hFO hcard htop
  intro e he
  simp only [tbl_r7_d1, List.mem_append] at he
  have h : decide (popcount15 e.1 = 6) && checkTableEntry 1 8 true permChunks_d1 e = true := by
    rcases he with he | h7
    swap; · exact List.all_eq_true.mp chk_r7_d1_7 e h7
    rcases he with he | h6
    swap; · exact List.all_eq_true.mp chk_r7_d1_6 e h6
    rcases he with he | h5
    swap; · exact List.all_eq_true.mp chk_r7_d1_5 e h5
    rcases he with he | h4
    swap; · exact List.all_eq_true.mp chk_r7_d1_4 e h4
    rcases he with he | h3
    swap; · exact List.all_eq_true.mp chk_r7_d1_3 e h3
    rcases he with he | h2
    swap; · exact List.all_eq_true.mp chk_r7_d1_2 e h2
    rcases he with he | h1
    swap; · exact List.all_eq_true.mp chk_r7_d1_1 e h1
    exact List.all_eq_true.mp chk_r7_d1_0 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h

def tbl_r7_d2_0 : List (Nat × Nat × Fin 15 × Strat) := [
  (31, 2, ⟨0, by omega⟩, (.red .leaf 21 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 (.red .leaf 10 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, (.blue 19 .leaf)), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (20, (.blue 11 .leaf))]))), (18, (.blue 17 (.red .leaf 12 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 19 .leaf)), (13, (.blue 20 .leaf)), (14, .leaf), (20, (.blue 13 .leaf))]))), (19, (.blue 17 (.red .leaf 12 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 13 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)])))])),
  (47, 24, ⟨0, by omega⟩, (.red .leaf 17 [(4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf)), (20, .leaf)])),
  (61, 8, ⟨0, by omega⟩, (.red .leaf 18 [(1, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (18, (.blue 12 (.red .leaf 20 [(1, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (14, .leaf), (19, .leaf), (20, (.blue 13 .leaf))])))])),
  (62, 8, ⟨0, by omega⟩, (.red .leaf 17 [(0, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (12, (.blue 18 .leaf)), (13, (.blue 18 .leaf)), (14, .leaf), (17, (.blue 18 (.red .leaf 10 [(0, .leaf), (6, .leaf), (8, (.blue 11 .leaf)), (9, .leaf), (10, (.blue 19 .leaf)), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (20, (.blue 11 .leaf))]))), (18, (.blue 17 (.red .leaf 12 [(0, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 19 .leaf)), (13, (.blue 20 .leaf)), (14, .leaf), (20, (.blue 13 .leaf))]))), (19, (.blue 17 (.red .leaf 12 [(0, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 13 [(0, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)])))])),
  (103, 6, ⟨0, by omega⟩, (.red .leaf 17 [(3, .leaf), (4, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (19, .leaf), (20, .leaf)])),
  (107, 24, ⟨0, by omega⟩, (.red .leaf 10 [(2, .leaf), (4, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, .leaf)])),
  (110, 24, ⟨3, by omega⟩, (.red .leaf 0 [(0, .leaf), (4, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (18, .leaf), (20, .leaf)])),
  (121, 6, ⟨0, by omega⟩, .leaf),
  (122, 24, ⟨3, by omega⟩, .leaf),
  (527, 24, ⟨0, by omega⟩, .leaf),
  (539, 24, ⟨0, by omega⟩, .leaf),
  (542, 12, ⟨0, by omega⟩, (.red .leaf 21 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 (.red .leaf 10 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, (.blue 19 .leaf)), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (20, (.blue 11 .leaf))]))), (18, (.blue 17 (.red .leaf 12 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 19 .leaf)), (13, (.blue 20 .leaf)), (14, .leaf), (20, (.blue 13 .leaf))]))), (19, (.blue 17 (.red .leaf 12 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 17 (.red .leaf 13 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)])))]))
]
lemma chk_r7_d2_0 : checkTableChunk 2 5 8 true permChunks_d2 tbl_r7_d2_0 = true := by rfl
def tbl_r7_d2_1 : List (Nat × Nat × Fin 15 × Strat) := [
  (551, 24, ⟨0, by omega⟩, (.red .leaf 6 [(3, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (555, 48, ⟨0, by omega⟩, (.red .leaf 10 [(2, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (557, 48, ⟨0, by omega⟩, .leaf),
  (558, 48, ⟨6, by omega⟩, .leaf),
  (569, 24, ⟨0, by omega⟩, .leaf),
  (570, 24, ⟨3, by omega⟩, (.red .leaf 19 [(2, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (572, 24, ⟨6, by omega⟩, .leaf),
  (614, 6, ⟨3, by omega⟩, .leaf),
  (617, 24, ⟨0, by omega⟩, .leaf),
  (618, 48, ⟨3, by omega⟩, .leaf),
  (632, 12, ⟨0, by omega⟩, .leaf),
  (651, 48, ⟨0, by omega⟩, .leaf)
]
lemma chk_r7_d2_1 : checkTableChunk 2 5 8 true permChunks_d2 tbl_r7_d2_1 = true := by rfl
def tbl_r7_d2_2 : List (Nat × Nat × Fin 15 × Strat) := [
  (654, 24, ⟨11, by omega⟩, .leaf),
  (659, 48, ⟨0, by omega⟩, .leaf),
  (662, 24, ⟨4, by omega⟩, .leaf),
  (665, 24, ⟨0, by omega⟩, .leaf),
  (666, 48, ⟨4, by omega⟩, .leaf),
  (682, 24, ⟨4, by omega⟩, .leaf),
  (684, 24, ⟨7, by omega⟩, .leaf),
  (690, 24, ⟨4, by omega⟩, .leaf),
  (692, 24, ⟨0, by omega⟩, .leaf),
  (696, 48, ⟨0, by omega⟩, .leaf),
  (920, 6, ⟨0, by omega⟩, .leaf),
  (1543, 48, ⟨0, by omega⟩, .leaf)
]
lemma chk_r7_d2_2 : checkTableChunk 2 5 8 true permChunks_d2 tbl_r7_d2_2 = true := by rfl
def tbl_r7_d2_3 : List (Nat × Nat × Fin 15 × Strat) := [
  (1549, 24, ⟨0, by omega⟩, .leaf),
  (1550, 24, ⟨0, by omega⟩, (.red .leaf 17 [(0, .leaf), (4, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 19 .leaf)), (20, .leaf)])),
  (1555, 24, ⟨5, by omega⟩, .leaf),
  (1557, 48, ⟨0, by omega⟩, .leaf),
  (1558, 48, ⟨1, by omega⟩, (.red .leaf 17 [(0, .leaf), (3, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 .leaf)), (19, .leaf)])),
  (1564, 24, ⟨8, by omega⟩, .leaf),
  (1571, 12, ⟨0, by omega⟩, (.red .leaf 19 [(2, .leaf), (3, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (1573, 48, ⟨0, by omega⟩, .leaf),
  (1574, 48, ⟨6, by omega⟩, .leaf),
  (1580, 24, ⟨6, by omega⟩, .leaf),
  (1585, 24, ⟨0, by omega⟩, .leaf),
  (1586, 24, ⟨12, by omega⟩, .leaf)
]
lemma chk_r7_d2_3 : checkTableChunk 2 5 8 true permChunks_d2 tbl_r7_d2_3 = true := by rfl
def tbl_r7_d2_4 : List (Nat × Nat × Fin 15 × Strat) := [
  (1588, 48, ⟨6, by omega⟩, .leaf),
  (1605, 24, ⟨0, by omega⟩, .leaf),
  (1606, 48, ⟨3, by omega⟩, .leaf),
  (1609, 24, ⟨0, by omega⟩, .leaf),
  (1610, 48, ⟨3, by omega⟩, .leaf),
  (1612, 48, ⟨8, by omega⟩, .leaf),
  (1617, 48, ⟨0, by omega⟩, .leaf),
  (1618, 48, ⟨3, by omega⟩, .leaf),
  (1620, 48, ⟨0, by omega⟩, .leaf),
  (1624, 48, ⟨0, by omega⟩, .leaf),
  (1648, 48, ⟨0, by omega⟩, .leaf),
  (1744, 24, ⟨12, by omega⟩, .leaf)
]
lemma chk_r7_d2_4 : checkTableChunk 2 5 8 true permChunks_d2 tbl_r7_d2_4 = true := by rfl
def tbl_r7_d2_5 : List (Nat × Nat × Fin 15 × Strat) := [
  (1809, 12, ⟨0, by omega⟩, .leaf),
  (1810, 24, ⟨5, by omega⟩, .leaf),
  (1812, 48, ⟨0, by omega⟩, .leaf),
  (3587, 8, ⟨3, by omega⟩, .leaf),
  (3589, 24, ⟨0, by omega⟩, .leaf),
  (3590, 24, ⟨3, by omega⟩, .leaf),
  (3596, 24, ⟨7, by omega⟩, .leaf),
  (3618, 4, ⟨3, by omega⟩, (.red .leaf 21 [(0, .leaf), (2, .leaf), (3, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (17, (.blue 18 (.red .leaf 7 [(0, .leaf), (2, .leaf), (3, .leaf), (4, .leaf), (6, .leaf), (7, (.blue 19 .leaf)), (8, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (20, (.blue 8 .leaf))]))), (18, .leaf), (19, .leaf), (20, .leaf)])),
  (3620, 24, ⟨6, by omega⟩, .leaf),
  (3652, 12, ⟨0, by omega⟩, .leaf),
  (3656, 24, ⟨0, by omega⟩, .leaf),
  (5635, 24, ⟨0, by omega⟩, .leaf)
]
lemma chk_r7_d2_5 : checkTableChunk 2 5 8 true permChunks_d2 tbl_r7_d2_5 = true := by rfl
def tbl_r7_d2_6 : List (Nat × Nat × Fin 15 × Strat) := [
  (5638, 24, ⟨5, by omega⟩, .leaf),
  (5649, 8, ⟨0, by omega⟩, .leaf),
  (5650, 24, ⟨5, by omega⟩, .leaf),
  (5666, 12, ⟨5, by omega⟩, .leaf),
  (5668, 24, ⟨6, by omega⟩, .leaf),
  (5680, 24, ⟨0, by omega⟩, .leaf),
  (5904, 4, ⟨0, by omega⟩, .leaf),
  (6151, 24, ⟨0, by omega⟩, .leaf),
  (6157, 12, ⟨2, by omega⟩, .leaf),
  (6158, 24, ⟨2, by omega⟩, .leaf),
  (6179, 12, ⟨2, by omega⟩, .leaf),
  (6181, 24, ⟨0, by omega⟩, .leaf)
]
lemma chk_r7_d2_6 : checkTableChunk 2 5 8 true permChunks_d2 tbl_r7_d2_6 = true := by rfl
def tbl_r7_d2_7 : List (Nat × Nat × Fin 15 × Strat) := [
  (6182, 48, ⟨2, by omega⟩, .leaf),
  (6188, 24, ⟨2, by omega⟩, .leaf),
  (6193, 12, ⟨2, by omega⟩, .leaf),
  (6194, 24, ⟨2, by omega⟩, .leaf),
  (6196, 48, ⟨2, by omega⟩, .leaf),
  (6659, 48, ⟨0, by omega⟩, .leaf),
  (6662, 24, ⟨5, by omega⟩, .leaf),
  (6665, 48, ⟨0, by omega⟩, .leaf),
  (6666, 48, ⟨2, by omega⟩, .leaf),
  (6668, 48, ⟨2, by omega⟩, .leaf),
  (6680, 24, ⟨0, by omega⟩, .leaf),
  (6690, 24, ⟨3, by omega⟩, .leaf)
]
lemma chk_r7_d2_7 : checkTableChunk 2 5 8 true permChunks_d2 tbl_r7_d2_7 = true := by rfl
def tbl_r7_d2_8 : List (Nat × Nat × Fin 15 × Strat) := [
  (6692, 24, ⟨0, by omega⟩, .leaf),
  (6696, 48, ⟨0, by omega⟩, .leaf),
  (6704, 48, ⟨2, by omega⟩, .leaf),
  (6792, 24, ⟨2, by omega⟩, .leaf),
  (6800, 24, ⟨0, by omega⟩, .leaf),
  (7681, 12, ⟨0, by omega⟩, .leaf),
  (7682, 24, ⟨3, by omega⟩, .leaf),
  (7684, 48, ⟨0, by omega⟩, .leaf),
  (7696, 24, ⟨0, by omega⟩, .leaf),
  (15361, 3, ⟨0, by omega⟩, .leaf),
  (15362, 24, ⟨1, by omega⟩, .leaf),
  (15872, 6, ⟨0, by omega⟩, .leaf)
]
lemma chk_r7_d2_8 : checkTableChunk 2 5 8 true permChunks_d2 tbl_r7_d2_8 = true := by rfl
def tbl_r7_d2 : List (Nat × Nat × Fin 15 × Strat) := tbl_r7_d2_0 ++ tbl_r7_d2_1 ++ tbl_r7_d2_2 ++ tbl_r7_d2_3 ++ tbl_r7_d2_4 ++ tbl_r7_d2_5 ++ tbl_r7_d2_6 ++ tbl_r7_d2_7 ++ tbl_r7_d2_8
lemma sort_r7_d2 : isStrictlySorted (tbl_r7_d2.map Prod.fst) = true := by rfl
lemma sum_r7_d2_0 : (tbl_r7_d2_0.map (fun e => e.2.1)).sum = 186 := by rfl
lemma sum_r7_d2_1 : (tbl_r7_d2_1.map (fun e => e.2.1)).sum = 378 := by rfl
lemma sum_r7_d2_2 : (tbl_r7_d2_2.map (fun e => e.2.1)).sum = 366 := by rfl
lemma sum_r7_d2_3 : (tbl_r7_d2_3.map (fun e => e.2.1)).sum = 372 := by rfl
lemma sum_r7_d2_4 : (tbl_r7_d2_4.map (fun e => e.2.1)).sum = 504 := by rfl
lemma sum_r7_d2_5 : (tbl_r7_d2_5.map (fun e => e.2.1)).sum = 252 := by rfl
lemma sum_r7_d2_6 : (tbl_r7_d2_6.map (fun e => e.2.1)).sum = 216 := by rfl
lemma sum_r7_d2_7 : (tbl_r7_d2_7.map (fun e => e.2.1)).sum = 420 := by rfl
lemma sum_r7_d2_8 : (tbl_r7_d2_8.map (fun e => e.2.1)).sum = 309 := by rfl
lemma sum_r7_d2 : (tbl_r7_d2.map (fun e => e.2.1)).sum = Nat.choose 15 5 := by
  simp only [tbl_r7_d2, List.map_append, List.sum_append, sum_r7_d2_0, sum_r7_d2_1, sum_r7_d2_2, sum_r7_d2_3, sum_r7_d2_4, sum_r7_d2_5, sum_r7_d2_6, sum_r7_d2_7, sum_r7_d2_8]; rfl
lemma win_r7_d2 (φ : O0Emb) (FO : Finset E11) (hFO : FO ⊆ cliqueEdges O0)
    (hcard : (cliqueEdges O0 \ FO).card = 7)
    (htop : ∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ (cliqueEdges O0 \ FO) ↔ i.val < 2) :
    ∃ (M : Matching6 (φ.f 6)) (steps : Nat), o0Win M steps true FO ∅ := by
  refine table_win_of_chunks (d0 := 2) (rO := 7) (fuel := 8) (by omega) (by omega) true
    checkPermChunks_d2 sort_r7_d2 sum_r7_d2 ?_ φ FO hFO hcard htop
  intro e he
  simp only [tbl_r7_d2, List.mem_append] at he
  have h : decide (popcount15 e.1 = 5) && checkTableEntry 2 8 true permChunks_d2 e = true := by
    rcases he with he | h8
    swap; · exact List.all_eq_true.mp chk_r7_d2_8 e h8
    rcases he with he | h7
    swap; · exact List.all_eq_true.mp chk_r7_d2_7 e h7
    rcases he with he | h6
    swap; · exact List.all_eq_true.mp chk_r7_d2_6 e h6
    rcases he with he | h5
    swap; · exact List.all_eq_true.mp chk_r7_d2_5 e h5
    rcases he with he | h4
    swap; · exact List.all_eq_true.mp chk_r7_d2_4 e h4
    rcases he with he | h3
    swap; · exact List.all_eq_true.mp chk_r7_d2_3 e h3
    rcases he with he | h2
    swap; · exact List.all_eq_true.mp chk_r7_d2_2 e h2
    rcases he with he | h1
    swap; · exact List.all_eq_true.mp chk_r7_d2_1 e h1
    exact List.all_eq_true.mp chk_r7_d2_0 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h

def tbl_r7_d3_0 : List (Nat × Nat × Fin 15 × Strat) := [
  (15, 9, ⟨0, by omega⟩, (.red .leaf 19 [(4, (.blue 18 (.red .leaf 10 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, (.blue 19 .leaf)), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (20, (.blue 11 .leaf))]))), (6, (.blue 18 .leaf)), (7, (.blue 10 .leaf)), (9, .leaf), (11, (.blue 4 (.red .leaf 10 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, (.blue 19 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, .leaf)]))), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (19, (.blue 10 (.red .leaf 18 [(4, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 12 .leaf))]))), (20, (.blue 18 (.red .leaf 4 [(4, (.blue 11 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, (.blue 19 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 10 .leaf))])))])),
  (29, 6, ⟨0, by omega⟩, (.red .leaf 1 [(1, (.blue 18 (.red .leaf 10 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, (.blue 19 .leaf)), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (20, (.blue 11 .leaf))]))), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 19 (.red .leaf 13 [(1, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)]))), (19, (.blue 18 (.red .leaf 1 [(1, (.blue 10 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 18 (.red .leaf 1 [(1, (.blue 11 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)])))])),
  (39, 9, ⟨6, by omega⟩, (.red .leaf 3 [(3, (.blue 19 .leaf)), (4, (.blue 20 .leaf)), (6, (.blue 9 .leaf)), (8, (.blue 4 .leaf)), (9, (.blue 6 .leaf)), (11, (.blue 4 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 6 .leaf)), (20, (.blue 4 .leaf))])),
  (45, 18, ⟨0, by omega⟩, (.red .leaf 19 [(4, .leaf), (6, .leaf), (7, (.blue 10 .leaf)), (8, (.blue 20 .leaf)), (9, .leaf), (11, (.blue 20 .leaf)), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (19, (.blue 10 (.red .leaf 18 [(1, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 12 .leaf))]))), (20, (.blue 18 (.red .leaf 8 [(1, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, (.blue 11 .leaf)), (9, .leaf), (10, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)])))])),
  (60, 3, ⟨6, by omega⟩, (.red .leaf 21 [(0, (.blue 1 (.red .leaf 7 [(6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, (.blue 8 .leaf))]))), (1, (.blue 0 (.red .leaf 10 [(6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, (.blue 11 .leaf))]))), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, (.blue 0 (.red .leaf 10 [(6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, .leaf)]))), (20, (.blue 0 (.red .leaf 11 [(6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf)])))])),
  (71, 18, ⟨1, by omega⟩, (.red .leaf 9 [(4, (.blue 18 .leaf)), (9, (.blue 18 .leaf)), (10, .leaf), (11, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (19, (.blue 18 .leaf)), (20, (.blue 18 .leaf))])),
  (75, 36, ⟨0, by omega⟩, (.red .leaf 19 [(2, (.blue 18 .leaf)), (4, (.blue 10 (.red .leaf 20 [(2, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf), (20, (.blue 11 .leaf))]))), (5, (.blue 10 .leaf)), (7, (.blue 10 .leaf)), (9, .leaf), (11, (.blue 4 (.red .leaf 10 [(2, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, (.blue 19 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, .leaf)]))), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf), (19, (.blue 10 (.red .leaf 2 [(2, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 18 (.red .leaf 4 [(2, .leaf), (4, (.blue 11 .leaf)), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, (.blue 19 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 10 .leaf))])))])),
  (77, 36, ⟨0, by omega⟩, (.red .leaf 18 [(4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 19 .leaf))])),
  (78, 36, ⟨3, by omega⟩, (.red .leaf 12 [(0, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 18 .leaf)), (20, .leaf)])),
  (89, 18, ⟨0, by omega⟩, (.red .leaf 19 [(1, (.blue 10 (.red .leaf 20 [(2, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf), (20, (.blue 11 .leaf))]))), (2, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 1 (.red .leaf 7 [(2, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 1 (.red .leaf 8 [(2, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)])))])),
  (90, 18, ⟨3, by omega⟩, .leaf),
  (92, 18, ⟨0, by omega⟩, (.red .leaf 18 [(0, .leaf), (1, (.blue 18 (.red .leaf 10 [(0, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, (.blue 19 .leaf)), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (20, (.blue 11 .leaf))]))), (9, .leaf), (10, (.blue 1 .leaf)), (11, (.blue 1 .leaf)), (14, .leaf), (18, (.blue 19 (.red .leaf 13 [(0, .leaf), (1, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, (.blue 20 .leaf)), (14, .leaf)]))), (19, (.blue 18 (.red .leaf 1 [(0, .leaf), (1, (.blue 10 .leaf)), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 18 (.red .leaf 1 [(0, .leaf), (1, (.blue 11 .leaf)), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)])))]))
]
lemma chk_r7_d3_0 : checkTableChunk 3 4 8 true permChunks_d3 tbl_r7_d3_0 = true := by rfl
def tbl_r7_d3_1 : List (Nat × Nat × Fin 15 × Strat) := [
  (102, 9, ⟨1, by omega⟩, (.red (.blue 9 .leaf) 9 [(4, (.blue 9 (.red .leaf 11 [(0, .leaf), (3, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf)]))), (8, (.blue 9 (.red .leaf 11 [(0, .leaf), (3, .leaf), (4, .leaf), (7, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf)]))), (9, (.blue 18 .leaf)), (11, (.blue 20 (.red .leaf 9 [(0, .leaf), (3, .leaf), (4, .leaf), (7, .leaf), (8, .leaf), (9, (.blue 18 .leaf)), (10, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)]))), (19, (.blue 18 .leaf)), (20, (.blue 11 (.red .leaf 9 [(0, .leaf), (4, .leaf), (8, .leaf), (9, (.blue 18 .leaf)), (10, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)])))])),
  (106, 18, ⟨3, by omega⟩, (.red .leaf 7 [(2, .leaf), (4, .leaf), (7, (.blue 0 .leaf)), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, .leaf)])),
  (108, 36, ⟨6, by omega⟩, (.red .leaf 0 [(0, .leaf), (1, .leaf), (4, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, .leaf)])),
  (120, 18, ⟨9, by omega⟩, (.red .leaf 0 [(0, (.blue 20 .leaf)), (1, .leaf), (2, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (19, .leaf)])),
  (204, 9, ⟨0, by omega⟩, (.red .leaf 18 [(0, .leaf), (1, (.blue 19 .leaf)), (5, (.blue 19 .leaf)), (9, .leaf), (10, (.blue 19 .leaf)), (11, .leaf), (14, .leaf), (18, (.blue 19 .leaf)), (19, (.blue 10 (.red .leaf 12 [(0, .leaf), (1, .leaf), (5, .leaf), (9, .leaf), (11, .leaf), (12, (.blue 18 .leaf)), (13, .leaf), (14, .leaf)])))])),
  (212, 18, ⟨14, by omega⟩, (.red .leaf 0 [(0, (.blue 18 .leaf)), (1, .leaf), (3, .leaf), (5, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf), (20, .leaf)])),
  (581, 9, ⟨0, by omega⟩, (.red .leaf 1 [(1, .leaf), (3, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf), (20, .leaf)])),
  (585, 36, ⟨0, by omega⟩, .leaf),
  (588, 18, ⟨0, by omega⟩, (.red .leaf 18 [(0, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 19 .leaf))])),
  (600, 9, ⟨10, by omega⟩, .leaf),
  (616, 18, ⟨9, by omega⟩, (.red .leaf 2 [(0, .leaf), (1, .leaf), (2, .leaf), (4, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, .leaf), (20, .leaf)])),
  (652, 18, ⟨7, by omega⟩, (.red .leaf 1 [(0, .leaf), (1, (.blue 5 .leaf)), (4, .leaf), (5, .leaf), (6, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, .leaf)]))
]
lemma chk_r7_d3_1 : checkTableChunk 3 4 8 true permChunks_d3 tbl_r7_d3_1 = true := by rfl
def tbl_r7_d3_2 : List (Nat × Nat × Fin 15 × Strat) := [
  (657, 18, ⟨0, by omega⟩, .leaf),
  (660, 36, ⟨7, by omega⟩, .leaf),
  (4103, 18, ⟨2, by omega⟩, (.red .leaf 18 [(3, .leaf), (4, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 9 .leaf)), (20, .leaf)])),
  (4109, 18, ⟨0, by omega⟩, (.red .leaf 18 [(4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 19 .leaf))])),
  (4115, 9, ⟨2, by omega⟩, .leaf),
  (4117, 36, ⟨12, by omega⟩, (.red .leaf 18 [(5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 6 .leaf)), (20, .leaf)])),
  (4124, 9, ⟨0, by omega⟩, (.red .leaf 18 [(0, .leaf), (1, (.blue 18 (.red .leaf 10 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, (.blue 19 .leaf)), (11, (.blue 20 .leaf)), (13, .leaf), (14, .leaf), (20, (.blue 11 .leaf))]))), (9, .leaf), (10, (.blue 19 .leaf)), (11, (.blue 1 (.red .leaf 18 [(0, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 19 .leaf))]))), (14, .leaf), (18, (.blue 19 (.red .leaf 13 [(0, .leaf), (1, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf)]))), (19, (.blue 18 (.red .leaf 1 [(0, .leaf), (1, (.blue 10 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)]))), (20, (.blue 18 (.red .leaf 1 [(0, .leaf), (1, (.blue 11 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (13, .leaf), (14, .leaf), (19, .leaf)])))])),
  (4131, 3, ⟨2, by omega⟩, (.red .leaf 9 [(2, .leaf), (3, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, (.blue 18 .leaf)), (10, (.blue 19 .leaf)), (11, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 10 .leaf)), (20, .leaf)])),
  (4133, 36, ⟨2, by omega⟩, (.red .leaf 9 [(1, .leaf), (3, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (19, .leaf), (20, .leaf)])),
  (4140, 9, ⟨2, by omega⟩, (.red .leaf 9 [(0, .leaf), (1, (.blue 9 (.red .leaf 10 [(0, .leaf), (4, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, (.blue 19 .leaf)), (11, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, .leaf)]))), (4, .leaf), (7, (.blue 10 .leaf)), (8, .leaf), (9, (.blue 18 .leaf)), (10, (.blue 19 .leaf)), (11, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 1 (.red .leaf 6 [(0, .leaf), (4, .leaf), (6, (.blue 9 .leaf)), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf)]))), (19, (.blue 1 (.red .leaf 7 [(0, .leaf), (4, .leaf), (6, .leaf), (7, (.blue 10 .leaf)), (8, .leaf), (9, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 6 .leaf))]))), (20, .leaf)])),
  (4145, 18, ⟨2, by omega⟩, .leaf),
  (4148, 18, ⟨6, by omega⟩, .leaf)
]
lemma chk_r7_d3_2 : checkTableChunk 3 4 8 true permChunks_d3 tbl_r7_d3_2 = true := by rfl
def tbl_r7_d3_3 : List (Nat × Nat × Fin 15 × Strat) := [
  (4165, 18, ⟨0, by omega⟩, (.red .leaf 18 [(1, .leaf), (3, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 19 .leaf))])),
  (4166, 36, ⟨2, by omega⟩, (.red .leaf 9 [(0, .leaf), (3, (.blue 18 .leaf)), (4, .leaf), (8, .leaf), (9, (.blue 18 .leaf)), (10, (.blue 18 .leaf)), (11, .leaf), (14, .leaf), (19, (.blue 18 .leaf))])),
  (4169, 18, ⟨0, by omega⟩, (.red .leaf 18 [(2, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 19 .leaf)), (20, .leaf)])),
  (4170, 36, ⟨3, by omega⟩, (.red .leaf 18 [(0, .leaf), (2, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (18, .leaf), (20, .leaf)])),
  (4172, 36, ⟨0, by omega⟩, (.red .leaf 18 [(0, .leaf), (9, .leaf), (14, .leaf), (18, (.blue 19 .leaf))])),
  (4177, 36, ⟨2, by omega⟩, .leaf),
  (4178, 36, ⟨3, by omega⟩, .leaf),
  (4180, 36, ⟨12, by omega⟩, (.red .leaf 0 [(0, (.blue 18 .leaf)), (1, .leaf), (3, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (19, .leaf), (20, .leaf)])),
  (4184, 36, ⟨10, by omega⟩, .leaf),
  (4208, 36, ⟨12, by omega⟩, .leaf),
  (4304, 18, ⟨12, by omega⟩, .leaf),
  (4369, 9, ⟨2, by omega⟩, .leaf)
]
lemma chk_r7_d3_3 : checkTableChunk 3 4 8 true permChunks_d3 tbl_r7_d3_3 = true := by rfl
def tbl_r7_d3_4 : List (Nat × Nat × Fin 15 × Strat) := [
  (4370, 18, ⟨5, by omega⟩, .leaf),
  (4372, 36, ⟨8, by omega⟩, .leaf),
  (4676, 6, ⟨0, by omega⟩, (.red .leaf 18 [(0, .leaf), (1, .leaf), (3, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 19 .leaf))])),
  (4680, 18, ⟨0, by omega⟩, (.red .leaf 18 [(0, .leaf), (1, .leaf), (2, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (18, (.blue 19 .leaf)), (20, .leaf)])),
  (4688, 18, ⟨13, by omega⟩, .leaf),
  (4752, 18, ⟨12, by omega⟩, .leaf),
  (4880, 18, ⟨5, by omega⟩, .leaf),
  (6416, 3, ⟨2, by omega⟩, .leaf),
  (12291, 9, ⟨1, by omega⟩, .leaf),
  (12293, 18, ⟨6, by omega⟩, (.red .leaf 7 [(1, .leaf), (3, .leaf), (4, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (14, .leaf), (18, (.blue 19 .leaf)), (20, (.blue 8 .leaf))])),
  (12297, 36, ⟨1, by omega⟩, .leaf),
  (12300, 18, ⟨1, by omega⟩, (.red .leaf 18 [(0, .leaf), (4, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (14, .leaf), (18, (.blue 19 .leaf))]))
]
lemma chk_r7_d3_4 : checkTableChunk 3 4 8 true permChunks_d3 tbl_r7_d3_4 = true := by rfl
def tbl_r7_d3_5 : List (Nat × Nat × Fin 15 × Strat) := [
  (12312, 9, ⟨10, by omega⟩, (.red .leaf 2 [(0, (.blue 20 .leaf)), (1, .leaf), (2, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (14, .leaf), (19, .leaf), (20, (.blue 18 .leaf))])),
  (12324, 9, ⟨6, by omega⟩, .leaf),
  (12328, 18, ⟨9, by omega⟩, .leaf),
  (12356, 9, ⟨3, by omega⟩, (.red .leaf 18 [(0, .leaf), (1, .leaf), (3, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (14, .leaf), (18, (.blue 19 (.red .leaf 4 [(0, .leaf), (1, .leaf), (3, .leaf), (4, .leaf), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (14, .leaf)])))])),
  (12360, 36, ⟨10, by omega⟩, .leaf),
  (12424, 18, ⟨4, by omega⟩, .leaf),
  (12432, 18, ⟨4, by omega⟩, .leaf),
  (28673, 3, ⟨0, by omega⟩, .leaf),
  (28676, 9, ⟨6, by omega⟩, .leaf)
]
lemma chk_r7_d3_5 : checkTableChunk 3 4 8 true permChunks_d3 tbl_r7_d3_5 = true := by rfl
def tbl_r7_d3 : List (Nat × Nat × Fin 15 × Strat) := tbl_r7_d3_0 ++ tbl_r7_d3_1 ++ tbl_r7_d3_2 ++ tbl_r7_d3_3 ++ tbl_r7_d3_4 ++ tbl_r7_d3_5
lemma sort_r7_d3 : isStrictlySorted (tbl_r7_d3.map Prod.fst) = true := by rfl
lemma sum_r7_d3_0 : (tbl_r7_d3_0.map (fun e => e.2.1)).sum = 225 := by rfl
lemma sum_r7_d3_1 : (tbl_r7_d3_1.map (fun e => e.2.1)).sum = 216 := by rfl
lemma sum_r7_d3_2 : (tbl_r7_d3_2.map (fun e => e.2.1)).sum = 228 := by rfl
lemma sum_r7_d3_3 : (tbl_r7_d3_3.map (fun e => e.2.1)).sum = 351 := by rfl
lemma sum_r7_d3_4 : (tbl_r7_d3_4.map (fun e => e.2.1)).sum = 216 := by rfl
lemma sum_r7_d3_5 : (tbl_r7_d3_5.map (fun e => e.2.1)).sum = 129 := by rfl
lemma sum_r7_d3 : (tbl_r7_d3.map (fun e => e.2.1)).sum = Nat.choose 15 4 := by
  simp only [tbl_r7_d3, List.map_append, List.sum_append, sum_r7_d3_0, sum_r7_d3_1, sum_r7_d3_2, sum_r7_d3_3, sum_r7_d3_4, sum_r7_d3_5]; rfl
lemma win_r7_d3 (φ : O0Emb) (FO : Finset E11) (hFO : FO ⊆ cliqueEdges O0)
    (hcard : (cliqueEdges O0 \ FO).card = 7)
    (htop : ∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ (cliqueEdges O0 \ FO) ↔ i.val < 3) :
    ∃ (M : Matching6 (φ.f 6)) (steps : Nat), o0Win M steps true FO ∅ := by
  refine table_win_of_chunks (d0 := 3) (rO := 7) (fuel := 8) (by omega) (by omega) true
    checkPermChunks_d3 sort_r7_d3 sum_r7_d3 ?_ φ FO hFO hcard htop
  intro e he
  simp only [tbl_r7_d3, List.mem_append] at he
  have h : decide (popcount15 e.1 = 4) && checkTableEntry 3 8 true permChunks_d3 e = true := by
    rcases he with he | h5
    swap; · exact List.all_eq_true.mp chk_r7_d3_5 e h5
    rcases he with he | h4
    swap; · exact List.all_eq_true.mp chk_r7_d3_4 e h4
    rcases he with he | h3
    swap; · exact List.all_eq_true.mp chk_r7_d3_3 e h3
    rcases he with he | h2
    swap; · exact List.all_eq_true.mp chk_r7_d3_2 e h2
    rcases he with he | h1
    swap; · exact List.all_eq_true.mp chk_r7_d3_1 e h1
    exact List.all_eq_true.mp chk_r7_d3_0 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h

def tbl_r7_d4_f_0 : List (Nat × Nat × Fin 15 × Strat) := [
  (7, 4, ⟨0, by omega⟩, .leaf),
  (11, 24, ⟨0, by omega⟩, .leaf),
  (25, 12, ⟨0, by omega⟩, .leaf),
  (35, 4, ⟨0, by omega⟩, .leaf),
  (37, 12, ⟨0, by omega⟩, .leaf),
  (41, 48, ⟨0, by omega⟩, .leaf),
  (44, 24, ⟨6, by omega⟩, .leaf),
  (56, 12, ⟨0, by omega⟩, .leaf),
  (104, 24, ⟨0, by omega⟩, .leaf),
  (137, 12, ⟨0, by omega⟩, .leaf),
  (138, 48, ⟨3, by omega⟩, .leaf),
  (145, 12, ⟨0, by omega⟩, .leaf),
  (146, 48, ⟨3, by omega⟩, .leaf),
  (152, 24, ⟨0, by omega⟩, .leaf),
  (648, 12, ⟨0, by omega⟩, .leaf)
]
lemma chk_r7_d4_f_0 : checkTableChunk 4 3 8 false permChunks_d4 tbl_r7_d4_f_0 = true := by rfl
def tbl_r7_d4_f_1 : List (Nat × Nat × Fin 15 × Strat) := [
  (656, 12, ⟨0, by omega⟩, .leaf),
  (1160, 8, ⟨1, by omega⟩, .leaf),
  (1168, 24, ⟨1, by omega⟩, .leaf),
  (16387, 12, ⟨0, by omega⟩, .leaf),
  (16393, 24, ⟨0, by omega⟩, .leaf),
  (16408, 4, ⟨0, by omega⟩, .leaf),
  (16420, 3, ⟨0, by omega⟩, .leaf),
  (16424, 24, ⟨0, by omega⟩, .leaf),
  (16520, 12, ⟨0, by omega⟩, .leaf),
  (16528, 12, ⟨0, by omega⟩, .leaf)
]
lemma chk_r7_d4_f_1 : checkTableChunk 4 3 8 false permChunks_d4 tbl_r7_d4_f_1 = true := by rfl
def tbl_r7_d4_f : List (Nat × Nat × Fin 15 × Strat) := tbl_r7_d4_f_0 ++ tbl_r7_d4_f_1
lemma sort_r7_d4_f : isStrictlySorted (tbl_r7_d4_f.map Prod.fst) = true := by rfl
lemma sum_r7_d4_f_0 : (tbl_r7_d4_f_0.map (fun e => e.2.1)).sum = 320 := by rfl
lemma sum_r7_d4_f_1 : (tbl_r7_d4_f_1.map (fun e => e.2.1)).sum = 135 := by rfl
lemma sum_r7_d4_f : (tbl_r7_d4_f.map (fun e => e.2.1)).sum = Nat.choose 15 3 := by
  simp only [tbl_r7_d4_f, List.map_append, List.sum_append, sum_r7_d4_f_0, sum_r7_d4_f_1]; rfl
lemma win_r7_d4_f (φ : O0Emb) (FO : Finset E11) (hFO : FO ⊆ cliqueEdges O0)
    (hcard : (cliqueEdges O0 \ FO).card = 7)
    (htop : ∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ (cliqueEdges O0 \ FO) ↔ i.val < 4) :
    ∃ (M : Matching6 (φ.f 6)) (steps : Nat), o0Win M steps false FO ∅ := by
  refine table_win_of_chunks (d0 := 4) (rO := 7) (fuel := 8) (by omega) (by omega) false
    checkPermChunks_d4 sort_r7_d4_f sum_r7_d4_f ?_ φ FO hFO hcard htop
  intro e he
  simp only [tbl_r7_d4_f, List.mem_append] at he
  have h : decide (popcount15 e.1 = 3) && checkTableEntry 4 8 false permChunks_d4 e = true := by
    rcases he with he | h1
    swap; · exact List.all_eq_true.mp chk_r7_d4_f_1 e h1
    exact List.all_eq_true.mp chk_r7_d4_f_0 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h

def tbl_r7_d5_f_0 : List (Nat × Nat × Fin 15 × Strat) := [
  (3, 30, ⟨0, by omega⟩, (.blue 3 .leaf)),
  (17, 20, ⟨0, by omega⟩, .leaf),
  (36, 15, ⟨6, by omega⟩, .leaf),
  (48, 30, ⟨6, by omega⟩, .leaf),
  (272, 10, ⟨5, by omega⟩, .leaf)
]
lemma chk_r7_d5_f_0 : checkTableChunk 5 2 8 false permChunks_d5 tbl_r7_d5_f_0 = true := by rfl
def tbl_r7_d5_f : List (Nat × Nat × Fin 15 × Strat) := tbl_r7_d5_f_0
lemma sort_r7_d5_f : isStrictlySorted (tbl_r7_d5_f.map Prod.fst) = true := by rfl
lemma sum_r7_d5_f : (tbl_r7_d5_f.map (fun e => e.2.1)).sum = Nat.choose 15 2 := by rfl
lemma win_r7_d5_f (φ : O0Emb) (FO : Finset E11) (hFO : FO ⊆ cliqueEdges O0)
    (hcard : (cliqueEdges O0 \ FO).card = 7)
    (htop : ∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ (cliqueEdges O0 \ FO) ↔ i.val < 5) :
    ∃ (M : Matching6 (φ.f 6)) (steps : Nat), o0Win M steps false FO ∅ := by
  refine table_win_of_chunks (d0 := 5) (rO := 7) (fuel := 8) (by omega) (by omega) false
    checkPermChunks_d5 sort_r7_d5_f sum_r7_d5_f ?_ φ FO hFO hcard htop
  intro e he
  simp only [tbl_r7_d5_f] at he
  have h := List.all_eq_true.mp chk_r7_d5_f_0 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h

def st_r7_d6_f : Strat := (.blue 1 (.red .leaf 21 [(2, (.blue 12 (.red .leaf 4 [(3, .leaf), (4, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (14, .leaf)]))), (3, .leaf), (4, .leaf), (5, (.blue 7 (.red .leaf 11 [(2, .leaf), (3, .leaf), (4, .leaf), (6, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)]))), (6, (.blue 7 (.red .leaf 8 [(2, .leaf), (3, .leaf), (4, .leaf), (5, .leaf), (8, (.blue 13 .leaf)), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (14, .leaf)]))), (7, (.blue 5 (.red .leaf 6 [(2, .leaf), (3, .leaf), (4, .leaf), (6, (.blue 12 .leaf)), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf)]))), (8, (.blue 5 (.red .leaf 6 [(2, .leaf), (3, .leaf), (4, .leaf), (6, (.blue 13 .leaf)), (7, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (14, .leaf)]))), (9, .leaf), (10, .leaf), (11, .leaf), (12, (.blue 2 (.red .leaf 6 [(3, .leaf), (4, .leaf), (5, .leaf), (6, (.blue 7 .leaf)), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf)]))), (13, (.blue 2 (.red .leaf 6 [(3, .leaf), (4, .leaf), (5, .leaf), (6, (.blue 8 .leaf)), (7, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (14, .leaf)]))), (14, .leaf)]))
lemma chk_r7_d6_f : checkStrat 8 (1 + topMask 6) 0 ⟨0, by omega⟩ false st_r7_d6_f = true := by rfl

def st_ds3 : Strat := (.red .leaf 19 [(4, (.blue 20 .leaf)), (5, (.blue 6 (.red .leaf 19 [(4, (.blue 20 .leaf)), (7, .leaf), (8, .leaf), (9, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 3 (.red .leaf 4 [(4, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)]))), (20, (.blue 4 (.red .leaf 3 [(3, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)])))]))), (6, (.blue 5 (.red .leaf 19 [(4, (.blue 20 .leaf)), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, (.blue 20 .leaf)), (14, .leaf), (19, (.blue 3 (.red .leaf 4 [(4, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)]))), (20, (.blue 4 (.red .leaf 3 [(3, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)])))]))), (8, (.blue 20 .leaf)), (9, (.blue 5 .leaf)), (11, (.blue 20 .leaf)), (13, (.blue 20 .leaf)), (14, .leaf), (19, (.blue 3 (.red .leaf 5 [(4, (.blue 20 .leaf)), (5, (.blue 6 (.red .leaf 4 [(4, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)]))), (6, (.blue 5 (.red .leaf 4 [(4, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)]))), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (20, (.blue 4 (.red .leaf 5 [(5, (.blue 6 .leaf)), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)])))]))), (20, (.blue 4 (.red .leaf 5 [(3, (.blue 19 .leaf)), (5, (.blue 6 (.red .leaf 3 [(3, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)]))), (6, (.blue 5 (.red .leaf 3 [(3, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)]))), (7, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 3 (.red .leaf 5 [(5, (.blue 6 .leaf)), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)])))])))])
lemma chk_ds3 : checkStrat 8 491527 0 ⟨0, by omega⟩ true st_ds3 = true := by rfl
def st_ds2 : Strat := (.red .leaf 19 [(4, (.blue 2 (.red .leaf 19 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 10 (.red .leaf 11 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)]))), (20, (.blue 11 (.red .leaf 10 [(5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)])))]))), (9, (.blue 10 .leaf)), (11, (.blue 2 (.red .leaf 20 [(6, .leaf), (7, (.blue 19 .leaf)), (9, .leaf), (10, (.blue 19 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 10 (.red .leaf 4 [(4, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)]))), (20, (.blue 4 (.red .leaf 5 [(5, (.blue 8 .leaf)), (6, .leaf), (7, .leaf), (9, .leaf), (10, (.blue 19 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 10 .leaf))])))]))), (14, .leaf), (19, (.blue 10 (.red .leaf 2 [(2, (.blue 12 .leaf)), (4, (.blue 20 .leaf)), (5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (20, (.blue 2 (.red .leaf 11 [(5, .leaf), (6, .leaf), (7, .leaf), (9, .leaf), (11, (.blue 4 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf)])))]))), (20, (.blue 4 (.red .leaf 19 [(7, .leaf), (9, .leaf), (11, .leaf), (13, .leaf), (14, .leaf), (19, (.blue 10 (.red .leaf 12 [(5, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (11, .leaf), (12, (.blue 2 .leaf)), (13, .leaf), (14, .leaf)])))])))])
lemma chk_ds2 : checkStrat 8 491531 0 ⟨0, by omega⟩ true st_ds2 = true := by rfl
def st_ds1 : Strat := (.red .leaf 19 [(1, (.blue 19 (.red .leaf 2 [(2, (.blue 9 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, (.blue 20 .leaf)), (12, .leaf), (13, .leaf), (14, .leaf), (20, (.blue 11 .leaf))]))), (2, (.blue 19 (.red .leaf 1 [(1, (.blue 9 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)]))), (5, (.blue 19 (.red .leaf 6 [(1, .leaf), (2, .leaf), (6, (.blue 9 .leaf)), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)]))), (6, (.blue 19 (.red .leaf 5 [(1, .leaf), (2, .leaf), (5, (.blue 9 .leaf)), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)]))), (9, (.blue 19 (.red .leaf 1 [(1, (.blue 2 .leaf)), (5, (.blue 6 .leaf)), (6, (.blue 5 .leaf)), (7, .leaf), (8, .leaf), (10, .leaf), (11, .leaf), (12, .leaf), (13, .leaf), (14, .leaf), (20, .leaf)]))), (10, .leaf), (11, (.blue 1 .leaf)), (12, (.blue 2 .leaf)), (13, .leaf), (19, (.blue 20 (.red .leaf 2 [(1, .leaf), (2, (.blue 12 .leaf)), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (11, .leaf), (13, .leaf), (14, .leaf)]))), (20, (.blue 19 (.red .leaf 1 [(1, (.blue 11 .leaf)), (2, .leaf), (5, .leaf), (6, .leaf), (7, .leaf), (8, .leaf), (9, .leaf), (10, .leaf), (12, .leaf), (13, .leaf), (14, .leaf)])))])
lemma chk_ds1 : checkStrat 8 491545 0 ⟨1, by omega⟩ true st_ds1 = true := by rfl


/-! ### Final Combinatorial Assembly for `budget = 9`, `rO ∈ {7, 8}` -/

lemma o0Win_false_of_true {u0 : V11} {M : Matching6 u0} {k : Nat} {FO BO : Finset E11}
    (h : o0Win M k true FO BO) : o0Win M k false FO BO := by
  cases k with
  | zero =>
    unfold o0Win at h ⊢
    exact ⟨h.1, fun hf => absurd hf (by decide)⟩
  | succ k =>
    unfold o0Win at h
    rcases h with h0 | ⟨hpass, _⟩
    · unfold o0Win
      exact Or.inl (by unfold o0Win at h0 ⊢; exact ⟨h0.1, fun hf => absurd hf (by decide)⟩)
    · exact o0Win_mono (Nat.le_succ k) hpass

/-- Build an `O0Emb` with `φ.f 6 = u0`, `φ.f 0..d0-1` = neighbors of `u0` in `RO`. -/
lemma exists_O0Emb_for_vertex (RO : Finset E11) (_hRO : RO ⊆ cliqueEdges O0) (u0 : V11) (hu0 : u0 ∈ O0) :
    let nbrs := (O0.erase u0).filter (fun v => s(u0, v) ∈ RO)
    ∃ φ : O0Emb, φ.f 6 = u0 ∧
      ∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ RO ↔ i.val < nbrs.card := by
  intro nbrs
  let nonNbrs := (O0.erase u0) \ nbrs
  have hdisj : Disjoint nbrs nonNbrs := Finset.disjoint_sdiff
  have hunion : nbrs ∪ nonNbrs = O0.erase u0 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hcardO : (O0.erase u0).card = 6 := by
    rw [Finset.card_erase_of_mem hu0]; have hO7 : O0.card = 7 := by decide
    omega
  have hsum_card : nbrs.card + nonNbrs.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcardO]
  let l1 := nbrs.toList
  let l2 := nonNbrs.toList
  have hl1 : l1.length = nbrs.card := Finset.length_toList nbrs
  have hl2 : l2.length = nonNbrs.card := Finset.length_toList nonNbrs
  let l := l1 ++ l2
  have hl_len : l.length = 6 := by simp [l, hl1, hl2, hsum_card]
  have hl_nd : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro a ha b hb heq
    subst heq
    exact Finset.disjoint_left.mp hdisj (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
  have hl_mem : ∀ x ∈ l, x ∈ O0.erase u0 := by
    intro x hx
    rw [← hunion, Finset.mem_union]
    rcases List.mem_append.mp hx with h1 | h2
    · exact Or.inl (Finset.mem_toList.mp h1)
    · exact Or.inr (Finset.mem_toList.mp h2)
  let f : Fin 7 → V11 := fun i =>
    if h : i.val < 6 then l[i.val]'(by omega) else u0
  have hf_mem : ∀ i : Fin 7, f i ∈ O0 := by
    intro i; dsimp only [f]
    split_ifs with h
    · exact Finset.mem_of_mem_erase (hl_mem _ (List.getElem_mem _))
    · exact hu0
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hl_nd).mp hij)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := hl_mem _ (List.getElem_mem (by omega : i.val < l.length))
      rw [hij] at this; exact absurd this (Finset.notMem_erase u0 O0)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := hl_mem _ (List.getElem_mem (by omega : j.val < l.length))
      rw [← hij] at this; exact absurd this (Finset.notMem_erase u0 O0)
    · exact Fin.ext (by omega)
  refine ⟨⟨f, hf_mem, hf_inj⟩, by simp [f], ?_⟩
  intro i
  have he7 : e7Pair ⟨15 + i.val, by omega⟩ = (i.castSucc, 6) := by fin_cases i <;> rfl
  have hedge : (O0Emb.mk f hf_mem hf_inj).edge ⟨15 + i.val, by omega⟩ = s(u0, l[i.val]'(by omega)) := by
    unfold O0Emb.edge; rw [he7]; dsimp only [f]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]; exact Sym2.eq_swap
  rw [hedge]
  by_cases hi : i.val < nbrs.card
  · have hmem1 : l[i.val]'(by omega) ∈ nbrs := by
      have : l[i.val]'(by omega) = l1[i.val]'(by omega) := List.getElem_append_left (by omega)
      rw [this]; exact Finset.mem_toList.mp (List.getElem_mem _)
    simp only [hi, iff_true]
    exact (Finset.mem_filter.mp hmem1).2
  · have hmem2 : l[i.val]'(by omega) ∈ nonNbrs := by
      have : l[i.val]'(by omega) = l2[i.val - l1.length]'(by omega) := List.getElem_append_right (by omega)
      rw [this]; exact Finset.mem_toList.mp (List.getElem_mem _)
    simp only [hi, iff_false]
    intro hRO_in
    have hmem_er : l[i.val]'(by omega) ∈ O0.erase u0 := hl_mem _ (List.getElem_mem _)
    have hmem_nbr : l[i.val]'(by omega) ∈ nbrs := Finset.mem_filter.mpr ⟨hmem_er, hRO_in⟩
    exact Finset.disjoint_left.mp hdisj hmem_nbr hmem2

/-- Explicit `win_r7_d6_f`: when `d0 = 6` and `rO = 7`, there is 1 edge on `{0..5}`, map it to `(0, 1)`. -/
lemma win_r7_d6_f (φ : O0Emb) (FO : Finset E11) (hFO : FO ⊆ cliqueEdges O0)
    (hcard : (cliqueEdges O0 \ FO).card = 7)
    (htop : ∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ (cliqueEdges O0 \ FO) ↔ i.val < 6) :
    ∃ (M : Matching6 (φ.f 6)) (steps : Nat), o0Win M steps false FO ∅ := by
  set RO := cliqueEdges O0 \ FO
  -- Find the unique k0 : Fin 15 with φ.edge k0 ∈ RO
  have hpop1 : (Finset.univ.filter (fun k : Fin 15 => φ.edge ⟨k.val, by omega⟩ ∈ RO)).card = 1 := by
    have hbij : RO.card = (Finset.univ.filter (fun k : Fin 21 => φ.edge k ∈ RO)).card := by
      symm
      apply Finset.card_bij (fun k _ => φ.edge k)
      · intro k hk; exact (Finset.mem_filter.mp hk).2
      · intro k1 _ k2 _ h; exact φ.edge_inj h
      · intro e he
        rcases φ.edge_surj (Finset.mem_sdiff.mp he).1 with ⟨k, rfl⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    have hcast : (Finset.univ.filter (fun k : Fin 21 => φ.edge k ∈ RO)).card =
        (Finset.univ.filter (fun k : Fin 15 => φ.edge ⟨k.val, by omega⟩ ∈ RO)).card +
        (Finset.univ.filter (fun i : Fin 6 => φ.edge ⟨15 + i.val, by omega⟩ ∈ RO)).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
      simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using
        Fin.sum_univ_add (a := 15) (b := 6) (f := fun k : Fin 21 => if φ.edge k ∈ RO then (1 : Nat) else 0)
    have htop6 : (Finset.univ.filter (fun i : Fin 6 => φ.edge ⟨15 + i.val, by omega⟩ ∈ RO)).card = 6 := by
      have heq : (Finset.univ.filter (fun i : Fin 6 => φ.edge ⟨15 + i.val, by omega⟩ ∈ RO)) = Finset.univ := by
        ext i; simp [htop i, i.isLt]
      rw [heq]; decide
    omega
  rcases Finset.card_eq_one.mp hpop1 with ⟨k0, hk0⟩
  -- Pick σ ∈ Equiv.Perm (Fin 6) sending (e6Pair k0).1 -> 0 and (e6Pair k0).2 -> 1
  have hσ_ex : ∃ σ : Equiv.Perm (Fin 6), permEdge σ k0 = 0 := by
    have hne := e6Pair_ne k0
    let a := (e6Pair k0).1
    let b := (e6Pair k0).2
    -- Swap a -> 0, then (swap a 0 b) -> 1
    let τ1 : Equiv.Perm (Fin 6) := Equiv.swap a 0
    let b' := τ1 b
    have hb'0 : b' ≠ 0 := by
      intro h; have : b = a := τ1.injective (by simpa [b', τ1] using h); exact hne this.symm
    let τ2 : Equiv.Perm (Fin 6) := Equiv.swap b' 1
    refine ⟨τ2 * τ1, ?_⟩
    unfold permEdge
    have h1 : (τ2 * τ1) a = 0 := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ1, Equiv.swap_apply_left, τ2]
      exact Equiv.swap_apply_of_ne_of_ne hb'0.symm (by decide)
    have h2 : (τ2 * τ1) b = 1 := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ2]
      exact Equiv.swap_apply_left b' 1
    rw [h1, h2]; rfl
  rcases hσ_ex with ⟨σ, hσ0⟩
  have hσ_blk : σ ∈ blockGroup 6 := by
    simp only [blockGroup, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i; simp [i.isLt, (σ i).isLt]
  -- Compute φ.mask RO % 32768 = 2 ^ k0.val
  have hmod : φ.mask RO % 32768 = 2 ^ k0.val := by
    have hsplit : φ.mask RO =
        (∑ k : Fin 15, if φ.edge ⟨k.val, by omega⟩ ∈ RO then 2 ^ k.val else 0) +
        (∑ i : Fin 6, if φ.edge ⟨15 + i.val, by omega⟩ ∈ RO then 2 ^ (15 + i.val) else 0) := by
      unfold O0Emb.mask
      simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using
        Fin.sum_univ_add (a := 15) (b := 6) (f := fun x : Fin 21 => if φ.edge x ∈ RO then 2 ^ x.val else 0)
    rw [hsplit]
    have hlt : (∑ k : Fin 15, if φ.edge ⟨k.val, by omega⟩ ∈ RO then 2 ^ k.val else 0) < 32768 := by
      calc _ ≤ ∑ k : Fin 15, 2 ^ k.val := by apply Finset.sum_le_sum; intro k _; split_ifs <;> simp
        _ < 32768 := by decide
    have hdvd : 32768 ∣ ∑ i : Fin 6, if φ.edge ⟨15 + i.val, by omega⟩ ∈ RO then 2 ^ (15 + i.val) else 0 := by
      apply Finset.dvd_sum; intro i _
      split_ifs
      · rw [pow_add]; exact dvd_mul_right (2 ^ 15) _
      · exact dvd_zero _
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hiff : ∀ k : Fin 15, φ.edge ⟨k.val, by omega⟩ ∈ RO ↔ k = k0 := by
      intro k
      have := Finset.ext_iff.mp hk0 k
      simpa using this
    simp_rw [hiff]
    simp
  have happ : applyPerm15 σ (2 ^ k0.val) = 1 := by
    unfold applyPerm15
    have hbit : ∀ k : Fin 15, bitAt (2 ^ k0.val) k.val = decide (k = k0) := by
      intro k
      have h1 : 2 ^ k0.val = ∑ i : Fin 15, if i = k0 then 2 ^ i.val else 0 := by simp
      rw [h1]; exact bitAt_sum_fin (fun i : Fin 15 => i = k0) k
    simp_rw [hbit, decide_eq_true_eq]
    simp [hσ0]
  let φ' := φ.compPerm6 σ
  have hmask' : φ'.mask (cliqueEdges O0 \ (FO ∪ ∅)) = 1 + topMask 6 := by
    rw [Finset.union_empty]
    exact (φ.mask_compPerm6 (by omega) hσ_blk htop).trans (by rw [hmod, happ])
  have hmaskB : φ'.mask ∅ = 0 := by simp [O0Emb.mask]
  have hwin := o0Win_of_checkStrat φ' ⟨0, by omega⟩ 8 false FO ∅ st_r7_d6_f
    hFO (Finset.empty_subset _) (Finset.disjoint_empty_right FO)
    (by rw [hmask', hmaskB]; exact chk_r7_d6_f)
  have hf6 : φ'.f 6 = φ.f 6 := φ.compPerm6_f6 σ
  exact ⟨hf6 ▸ φ'.matching ⟨0, by omega⟩, 9, by cases hf6; exact hwin⟩

set_option maxHeartbeats 400000 in
/-- Double star case: `rO = 7`, `v1 ≠ v2` in `O0`, `deg(v1) ≥ 4`, `deg(v2) ≥ 4`. -/
lemma win_double_star (FO : Finset E11) (hFO : FO ⊆ cliqueEdges O0)
    (hcard : (cliqueEdges O0 \ FO).card = 7)
    (v1 v2 : V11) (hv1 : v1 ∈ O0) (hv2 : v2 ∈ O0) (hne : v1 ≠ v2)
    (hd1 : 4 ≤ ((O0.erase v1).filter (fun w => s(v1, w) ∈ cliqueEdges O0 \ FO)).card)
    (hd2 : 4 ≤ ((O0.erase v2).filter (fun w => s(v2, w) ∈ cliqueEdges O0 \ FO)).card) :
    ∃ (M : Matching6 v1) (steps : Nat), o0Win M steps true FO ∅ := by
  set RO := cliqueEdges O0 \ FO
  set N1 := (O0.erase v1).filter (fun w => s(v1, w) ∈ RO)
  set N2 := (O0.erase v2).filter (fun w => s(v2, w) ∈ RO)
  -- Edges incident to v1 and edges incident to v2
  let E1 := N1.image (fun w => s(v1, w))
  let E2 := N2.image (fun w => s(v2, w))
  have hE1_sub : E1 ⊆ RO := by
    intro e he; rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩; exact (Finset.mem_filter.mp hw).2
  have hE2_sub : E2 ⊆ RO := by
    intro e he; rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩; exact (Finset.mem_filter.mp hw).2
  have hE1_card : E1.card = N1.card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, h2⟩
    · rfl
    · rw [← h1, h2]
  have hE2_card : E2.card = N2.card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, h2⟩
    · rfl
    · rw [← h1, h2]
  have hE12_inter : E1 ∩ E2 ⊆ {s(v1, v2)} := by
    intro e he
    rcases Finset.mem_inter.mp he with ⟨h1, h2⟩
    rcases Finset.mem_image.mp h1 with ⟨w1, hw1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨w2, hw2, heq⟩
    have hw1ne : w1 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hw1).1).1
    rw [Finset.mem_singleton]
    rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact absurd h1'.symm hne
    · subst h1'; subst h2'; rfl
  have hE12_card_le : (E1 ∩ E2).card ≤ 1 := Finset.card_le_card hE12_inter
  have hE_union_le : (E1 ∪ E2).card ≤ 7 := by
    rw [← hcard]; exact Finset.card_le_card (Finset.union_subset hE1_sub hE2_sub)
  have hinc := Finset.card_union_add_card_inter E1 E2
  have hN1_eq : N1.card = 4 := by omega
  have hN2_eq : N2.card = 4 := by omega
  have hE12_eq1 : (E1 ∩ E2).card = 1 := by omega
  have hE_eq_RO : E1 ∪ E2 = RO := Finset.eq_of_subset_of_card_le (Finset.union_subset hE1_sub hE2_sub) (by omega)
  have hE12_eq : E1 ∩ E2 = {s(v1, v2)} := Finset.eq_of_subset_of_card_le hE12_inter (by simp [hE12_eq1])
  have hv12_RO : s(v1, v2) ∈ RO := hE1_sub (Finset.mem_inter.mp (hE12_eq ▸ Finset.mem_singleton_self _)).1
  have hv2_N1 : v2 ∈ N1 := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, hv2⟩, hv12_RO⟩
  have hv1_N2 : v1 ∈ N2 := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hv1⟩, by rw [Sym2.eq_swap]; exact hv12_RO⟩
  -- Let R5 = O0 \ {v1, v2} (card 5), A = N1 \ {v2} (card 3), B = N2 \ {v1} (card 3)
  let A := N1.erase v2
  let B := N2.erase v1
  let R5 := (O0.erase v1).erase v2
  have hA_sub : A ⊆ R5 := fun w hw => by
    have ⟨hne2, hwN1⟩ := Finset.mem_erase.mp hw
    exact Finset.mem_erase.mpr ⟨hne2, (Finset.mem_filter.mp hwN1).1⟩
  have hB_sub : B ⊆ R5 := fun w hw => by
    have ⟨hne1, hwN2⟩ := Finset.mem_erase.mp hw
    have hw_er2 := (Finset.mem_filter.mp hwN2).1
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw_er2).1, Finset.mem_erase.mpr ⟨hne1, Finset.mem_of_mem_erase hw_er2⟩⟩
  have hA_card : A.card = 3 := by rw [Finset.card_erase_of_mem hv2_N1, hN1_eq]
  have hB_card : B.card = 3 := by rw [Finset.card_erase_of_mem hv1_N2, hN2_eq]
  have hR5_card : R5.card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hv2⟩), Finset.card_erase_of_mem hv1]
    have hO7 : O0.card = 7 := by decide
    omega
  -- Partition R5 into: C = A ∩ B, Aonly = A \ B, Bonly = B \ A, None = R5 \ (A ∪ B)
  let C := A ∩ B
  let Aonly := A \ B
  let Bonly := B \ A
  let Neither := R5 \ (A ∪ B)
  have hC_ge1 : 1 ≤ C.card := by
    have h1 : (A ∪ B).card + C.card = A.card + B.card := Finset.card_union_add_card_inter A B
    have h2 : (A ∪ B).card ≤ 5 := hR5_card ▸ Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
    omega
  have hC_le3 : C.card ≤ 3 := hA_card ▸ Finset.card_le_card Finset.inter_subset_left
  -- Build a list of the 5 vertices of R5 in order: C ++ Aonly ++ Bonly ++ Neither!
  -- Wait: A = C ∪ Aonly (first 3 elements!), B = C ∪ Bonly (C is 1..c, Bonly is 4..4+(3-c)-1)!
  let l := C.toList ++ Aonly.toList ++ Bonly.toList ++ Neither.toList
  have hCA_disj : Disjoint C Aonly := Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)
  have hCA_eq : C ∪ Aonly = A := by ext x; simp only [C, Aonly, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hAB_disj : Disjoint A Bonly := Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 hx1)
  have hAB_eq : A ∪ Bonly = A ∪ B := Finset.union_sdiff_self_eq_union
  have hU_disj : Disjoint (A ∪ B) Neither := Finset.disjoint_sdiff
  have hU_eq : (A ∪ B) ∪ Neither = R5 := Finset.union_sdiff_of_subset (Finset.union_subset hA_sub hB_sub)
  have hAonly_card : Aonly.card = 3 - C.card := by
    have := Finset.card_union_of_disjoint hCA_disj; rw [hCA_eq, hA_card] at this; omega
  have hBonly_card : Bonly.card = 3 - C.card := by
    have hCB_disj : Disjoint C Bonly := Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1)
    have hCB_eq : C ∪ Bonly = B := by ext x; simp only [C, Bonly, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have := Finset.card_union_of_disjoint hCB_disj; rw [hCB_eq, hB_card] at this; omega
  have hNeither_card : Neither.card = C.card - 1 := by
    have h1 := Finset.card_union_of_disjoint hU_disj
    have h2 := Finset.card_union_of_disjoint hAB_disj
    rw [hU_eq, hR5_card] at h1
    rw [hAB_eq, hA_card, hBonly_card] at h2
    omega
  have hl_len : l.length = 5 := by
    simp only [l, List.length_append, Finset.length_toList]
    omega
  have hl_nd : l.Nodup := by
    have h12 : (C.toList ++ Aonly.toList).Nodup := by
      rw [List.nodup_append]
      exact ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb h =>
        Finset.disjoint_left.mp hCA_disj (Finset.mem_toList.mp ha) (h ▸ Finset.mem_toList.mp hb)⟩
    have h12_mem : ∀ x ∈ C.toList ++ Aonly.toList, x ∈ A := fun x hx => by
      rw [← hCA_eq, Finset.mem_union]
      rcases List.mem_append.mp hx with h | h
      · exact Or.inl (Finset.mem_toList.mp h)
      · exact Or.inr (Finset.mem_toList.mp h)
    have h123 : (C.toList ++ Aonly.toList ++ Bonly.toList).Nodup := by
      rw [List.nodup_append]
      exact ⟨h12, Finset.nodup_toList _, fun a ha b hb h =>
        Finset.disjoint_left.mp hAB_disj (h12_mem a ha) (h ▸ Finset.mem_toList.mp hb)⟩
    have h123_mem : ∀ x ∈ C.toList ++ Aonly.toList ++ Bonly.toList, x ∈ A ∪ B := fun x hx => by
      rw [← hAB_eq, Finset.mem_union]
      rcases List.mem_append.mp hx with h | h
      · exact Or.inl (h12_mem x h)
      · exact Or.inr (Finset.mem_toList.mp h)
    rw [List.nodup_append]
    exact ⟨h123, Finset.nodup_toList _, fun a ha b hb h =>
      Finset.disjoint_left.mp hU_disj (h123_mem a ha) (h ▸ Finset.mem_toList.mp hb)⟩
  have hl_mem_R5 : ∀ x ∈ l, x ∈ R5 := fun x hx => by
    rw [← hU_eq, ← hAB_eq, ← hCA_eq]
    simp only [l, List.mem_append, Finset.mem_toList, Finset.mem_union] at hx ⊢
    tauto
  -- Define φ : O0Emb with φ 0 = v2, φ (1..5) = l[0..4], φ 6 = v1
  let f : Fin 7 → V11 := fun i =>
    if i.val = 0 then v2
    else if h : i.val ≤ 5 then l[i.val - 1]'(by omega)
    else v1
  have hf_mem : ∀ i : Fin 7, f i ∈ O0 := by
    intro i; dsimp only [f]
    split_ifs with h0 h5
    · exact hv2
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hl_mem_R5 _ (List.getElem_mem _)))
    · exact hv1
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · by_cases hj5 : j.val ≤ 5
      · simp only [hi0, hj0, hj5, ↓reduceIte, ↓reduceDIte] at hij
        have := hl_mem_R5 _ (List.getElem_mem (by omega : j.val - 1 < l.length))
        rw [← hij] at this; exact absurd this (Finset.notMem_erase v2 _)
      · simp only [hi0, hj0, hj5, ↓reduceIte, ↓reduceDIte] at hij
        exact absurd hij.symm hne
    · by_cases hi5 : i.val ≤ 5
      · simp only [hi0, hj0, hi5, ↓reduceIte, ↓reduceDIte] at hij
        have := hl_mem_R5 _ (List.getElem_mem (by omega : i.val - 1 < l.length))
        rw [hij] at this; exact absurd this (Finset.notMem_erase v2 _)
      · simp only [hi0, hj0, hi5, ↓reduceIte, ↓reduceDIte] at hij
        exact absurd hij hne
    · by_cases hi5 : i.val ≤ 5 <;> by_cases hj5 : j.val ≤ 5
      · simp only [hi0, hj0, hi5, hj5, ↓reduceIte, ↓reduceDIte] at hij
        have heq := (List.Nodup.getElem_inj_iff hl_nd).mp hij
        exact Fin.ext (by omega)
      · simp only [hi0, hj0, hi5, hj5, ↓reduceIte, ↓reduceDIte] at hij
        have := Finset.mem_of_mem_erase (hl_mem_R5 _ (List.getElem_mem (by omega : i.val - 1 < l.length)))
        rw [hij] at this; exact absurd this (Finset.notMem_erase v1 O0)
      · simp only [hi0, hj0, hi5, hj5, ↓reduceIte, ↓reduceDIte] at hij
        have := Finset.mem_of_mem_erase (hl_mem_R5 _ (List.getElem_mem (by omega : j.val - 1 < l.length)))
        rw [← hij] at this; exact absurd this (Finset.notMem_erase v1 O0)
      · exact Fin.ext (by omega)
  let φ : O0Emb := ⟨f, hf_mem, hf_inj⟩
  have hf6 : φ.f 6 = v1 := by simp [φ, f]
  have hf0 : φ.f 0 = v2 := by simp [φ, f]
  -- Characterize which edges k : Fin 21 are in RO!
  -- Every edge in RO is in E1 ∪ E2, so must have endpoint v1 (k ≥ 15) or v2 (k < 5)!
  have hnot_mid : ∀ k : Fin 21, 5 ≤ k.val → k.val < 15 → φ.edge k ∉ RO := by
    intro k h5 h15 hmem
    rw [← hE_eq_RO, Finset.mem_union] at hmem
    have hp1_all : ∀ x : Fin 21, 5 ≤ x.val → x.val < 15 → (e7Pair x).1 ≠ 0 ∧ (e7Pair x).1 ≠ 6 := by decide
    have hp2_all : ∀ x : Fin 21, 5 ≤ x.val → x.val < 15 → (e7Pair x).2 ≠ 0 ∧ (e7Pair x).2 ≠ 6 := by decide
    have hp1 := hp1_all k h5 h15
    have hp2 := hp2_all k h5 h15
    rcases hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨w, _, heq⟩
      unfold O0Emb.edge at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hp1.2 (φ.inj (ha.symm.trans hf6.symm))
      · exact hp2.2 (φ.inj (ha.symm.trans hf6.symm))
    · rcases Finset.mem_image.mp h2 with ⟨w, _, heq⟩
      unfold O0Emb.edge at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hp1.1 (φ.inj (ha.symm.trans hf0.symm))
      · exact hp2.1 (φ.inj (ha.symm.trans hf0.symm))
  -- Membership of l[j] in A (j < 3) and in B (j < C.card ∨ (3 ≤ j ∧ j < 6 - C.card))
  have hl_in_A : ∀ j : Nat, (hj : j < 5) → (l[j]'(by omega) ∈ A ↔ j < 3) := by
    intro j hj
    have hlen12 : (C.toList ++ Aonly.toList).length = 3 := by simp [Finset.length_toList, hAonly_card]; omega
    by_cases hj3 : j < 3
    · simp only [hj3, iff_true]
      have hget : l[j]'(by omega) = (C.toList ++ Aonly.toList)[j]'(by omega) := by
        have hl_eq : l = (C.toList ++ Aonly.toList) ++ (Bonly.toList ++ Neither.toList) := by
          simp [l, List.append_assoc]
        simp only [hl_eq]
        rw [List.getElem_append_left (by omega)]
      rw [hget, ← hCA_eq, Finset.mem_union]
      rcases List.mem_append.mp (List.getElem_mem (by omega : j < (C.toList ++ Aonly.toList).length)) with h | h
      · exact Or.inl (Finset.mem_toList.mp h)
      · exact Or.inr (Finset.mem_toList.mp h)
    · simp only [hj3, iff_false]
      have hget : l[j]'(by omega) = (Bonly.toList ++ Neither.toList)[j - 3]'(by simp [Finset.length_toList]; omega) := by
        have : l = (C.toList ++ Aonly.toList) ++ (Bonly.toList ++ Neither.toList) := by simp [l, List.append_assoc]
        simp only [this]
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rw [hget]
      rcases List.mem_append.mp (List.getElem_mem (by simp [Finset.length_toList]; omega : j - 3 < (Bonly.toList ++ Neither.toList).length)) with h | h
      · exact Finset.disjoint_left.mp hAB_disj.symm (Finset.mem_toList.mp h)
      · intro hA; exact Finset.disjoint_left.mp hU_disj (Finset.mem_union_left B hA) (Finset.mem_toList.mp h)
  have hl_in_B : ∀ j : Nat, (hj : j < 5) → (l[j]'(by omega) ∈ B ↔ j < C.card ∨ (3 ≤ j ∧ j < 6 - C.card)) := by
    intro j hj
    by_cases h1 : j < C.card
    · simp only [h1, true_or, iff_true]
      have hget : l[j]'(by omega) = C.toList[j]'(by simp [Finset.length_toList]; omega) := by
        simp only [l, List.append_assoc]
        rw [List.getElem_append_left (by simp [Finset.length_toList]; omega)]
      rw [hget]; exact (Finset.mem_inter.mp (Finset.mem_toList.mp (List.getElem_mem _))).2
    · by_cases h2 : j < 3
      · simp only [h1, false_or, show ¬ (3 ≤ j ∧ j < 6 - C.card) by omega, iff_false]
        have hget : l[j]'(by omega) = Aonly.toList[j - C.card]'(by simp [Finset.length_toList]; omega) := by
          have : l = C.toList ++ (Aonly.toList ++ (Bonly.toList ++ Neither.toList)) := by simp [l, List.append_assoc]
          simp only [this]
          rw [List.getElem_append_right (by simp [Finset.length_toList]; omega)]
          rw [List.getElem_append_left (by simp [Finset.length_toList]; omega)]
          congr 1; simp [Finset.length_toList]
        rw [hget]; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem _))).2
      · by_cases h3 : j < 6 - C.card
        · simp only [h1, h3, show 3 ≤ j by omega, and_self, or_true, iff_true]
          have hget : l[j]'(by omega) = Bonly.toList[j - 3]'(by simp [Finset.length_toList]; omega) := by
            have : l = (C.toList ++ Aonly.toList) ++ (Bonly.toList ++ Neither.toList) := by simp [l, List.append_assoc]
            simp only [this]
            rw [List.getElem_append_right (by simp [Finset.length_toList]; omega)]
            rw [List.getElem_append_left (by simp [Finset.length_toList]; omega)]
            congr 1; simp [Finset.length_toList]; omega
          rw [hget]; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem _))).1
        · simp only [h1, h3, and_false, or_self, iff_false]
          have hget : l[j]'(by omega) = Neither.toList[j - (6 - C.card)]'(by simp [Finset.length_toList]; omega) := by
            have : l = (C.toList ++ Aonly.toList ++ Bonly.toList) ++ Neither.toList := rfl
            simp only [this]
            rw [List.getElem_append_right (by simp [Finset.length_toList]; omega)]
            congr 1; simp [Finset.length_toList]; omega
          rw [hget]
          intro hB; exact Finset.disjoint_left.mp hU_disj (Finset.mem_union_right A hB) (Finset.mem_toList.mp (List.getElem_mem _))
  -- Now evaluate φ.mask RO for C.card = 1, 2, 3!
  have hedge_v1 : ∀ i : Fin 6, φ.edge ⟨15 + i.val, by omega⟩ ∈ RO ↔ i.val < 4 := by
    intro i
    have he7 : e7Pair ⟨15 + i.val, by omega⟩ = (i.castSucc, 6) := by fin_cases i <;> rfl
    unfold O0Emb.edge; rw [he7, hf6]
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0; subst hi; rw [show Fin.castSucc (0 : Fin 6) = (0 : Fin 7) from rfl, hf0, Sym2.eq_swap]; simp [hv12_RO]
    · have hf_i : φ.f i.castSucc = l[i.val - 1]'(by omega) := by
        dsimp only [φ, f]; simp [hi0, show i.val ≤ 5 by omega]
      rw [hf_i, Sym2.eq_swap]
      have hiffA : s(v1, l[i.val - 1]'(by omega)) ∈ RO ↔ l[i.val - 1]'(by omega) ∈ A := by
        constructor
        · intro hRO_in
          have hm := hl_mem_R5 _ (List.getElem_mem (by omega : i.val - 1 < l.length))
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1,
            Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hm, hRO_in⟩⟩
        · intro hA; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hA)).2
      rw [hiffA, hl_in_A (i.val - 1) (by omega)]; omega
  have hedge_v2 : ∀ j : Fin 5, φ.edge ⟨j.val, by omega⟩ ∈ RO ↔
      j.val < C.card ∨ (3 ≤ j.val ∧ j.val < 6 - C.card) := by
    intro j
    have he7 : e7Pair ⟨j.val, by omega⟩ = (0, ⟨j.val + 1, by omega⟩) := by fin_cases j <;> rfl
    unfold O0Emb.edge; rw [he7, hf0]
    have hf_j : φ.f ⟨j.val + 1, by omega⟩ = l[j.val]'(by omega) := by
      dsimp only [φ, f]; simp [show j.val + 1 ≤ 5 by omega]
    rw [hf_j]
    have hiffB : s(v2, l[j.val]'(by omega)) ∈ RO ↔ l[j.val]'(by omega) ∈ B := by
      constructor
      · intro hRO_in
        have hm := hl_mem_R5 _ (List.getElem_mem (by omega : j.val < l.length))
        have hne1 : l[j.val]'(by omega) ≠ v1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
        have hne2 : l[j.val]'(by omega) ≠ v2 := (Finset.mem_erase.mp hm).1
        have hmO : l[j.val]'(by omega) ∈ O0 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
        exact Finset.mem_erase.mpr ⟨hne1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne2, hmO⟩, hRO_in⟩⟩
      · intro hB; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB)).2
    rw [hiffB, hl_in_B j.val j.isLt]
  have hmask_eq : φ.mask RO =
      (∑ j : Fin 5, if j.val < C.card ∨ (3 ≤ j.val ∧ j.val < 6 - C.card) then 2 ^ j.val else 0) + 491520 := by
    unfold O0Emb.mask
    have h21 : (∑ k : Fin 21, if φ.edge k ∈ RO then 2 ^ k.val else 0) =
        (∑ k : Fin 15, if φ.edge ⟨k.val, by omega⟩ ∈ RO then 2 ^ k.val else 0) +
        (∑ i : Fin 6, if φ.edge ⟨15 + i.val, by omega⟩ ∈ RO then 2 ^ (15 + i.val) else 0) := by
      simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using
        Fin.sum_univ_add (a := 15) (b := 6) (f := fun k : Fin 21 => if φ.edge k ∈ RO then 2 ^ k.val else 0)
    have h15 : (∑ k : Fin 15, if φ.edge ⟨k.val, by omega⟩ ∈ RO then 2 ^ k.val else 0) =
        (∑ j : Fin 5, if φ.edge ⟨j.val, by omega⟩ ∈ RO then 2 ^ j.val else 0) +
        (∑ t : Fin 10, if φ.edge ⟨5 + t.val, by omega⟩ ∈ RO then 2 ^ (5 + t.val) else 0) := by
      simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using
        Fin.sum_univ_add (a := 5) (b := 10) (f := fun k : Fin 15 => if φ.edge ⟨k.val, by omega⟩ ∈ RO then 2 ^ k.val else 0)
    have hmid0 : (∑ t : Fin 10, if φ.edge ⟨5 + t.val, by omega⟩ ∈ RO then 2 ^ (5 + t.val) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro t _
      have hnot := hnot_mid ⟨5 + t.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      simp [hnot]
    have htop4 : (∑ i : Fin 6, if φ.edge ⟨15 + i.val, by omega⟩ ∈ RO then 2 ^ (15 + i.val) else 0) = 491520 := by
      have h1 : (∑ i : Fin 6, if φ.edge ⟨15 + i.val, by omega⟩ ∈ RO then 2 ^ (15 + i.val) else 0) =
          ∑ i : Fin 6, if i.val < 4 then 2 ^ (15 + i.val) else 0 :=
        Finset.sum_congr rfl (fun i _ => by simp [hedge_v1 i])
      rw [h1, Fin.sum_univ_six]; rfl
    rw [h21, h15, hmid0, add_zero, htop4]
    exact congrArg (· + 491520) (Finset.sum_congr rfl (fun j _ => by simp [hedge_v2 j]))
  have hmaskB : φ.mask ∅ = 0 := by simp [O0Emb.mask]
  have hC_cases : C.card = 1 ∨ C.card = 2 ∨ C.card = 3 := by omega
  rcases hC_cases with hC1 | hC2 | hC3
  · have hro : φ.mask (cliqueEdges O0 \ (FO ∪ ∅)) = 491545 := by
      rw [Finset.union_empty, hmask_eq, hC1, Fin.sum_univ_five]; rfl
    have hwin := o0Win_of_checkStrat φ ⟨1, by omega⟩ 8 true FO ∅ st_ds1
      hFO (Finset.empty_subset _) (Finset.disjoint_empty_right FO)
      (by rw [hro, hmaskB]; exact chk_ds1)
    exact ⟨hf6 ▸ φ.matching ⟨1, by omega⟩, 9, by cases hf6; exact hwin⟩
  · have hro : φ.mask (cliqueEdges O0 \ (FO ∪ ∅)) = 491531 := by
      rw [Finset.union_empty, hmask_eq, hC2, Fin.sum_univ_five]; rfl
    have hwin := o0Win_of_checkStrat φ ⟨0, by omega⟩ 8 true FO ∅ st_ds2
      hFO (Finset.empty_subset _) (Finset.disjoint_empty_right FO)
      (by rw [hro, hmaskB]; exact chk_ds2)
    exact ⟨hf6 ▸ φ.matching ⟨0, by omega⟩, 9, by cases hf6; exact hwin⟩
  · have hro : φ.mask (cliqueEdges O0 \ (FO ∪ ∅)) = 491527 := by
      rw [Finset.union_empty, hmask_eq, hC3, Fin.sum_univ_five]; rfl
    have hwin := o0Win_of_checkStrat φ ⟨0, by omega⟩ 8 true FO ∅ st_ds3
      hFO (Finset.empty_subset _) (Finset.disjoint_empty_right FO)
      (by rw [hro, hmaskB]; exact chk_ds3)
    exact ⟨hf6 ▸ φ.matching ⟨0, by omega⟩, 9, by cases hf6; exact hwin⟩

/-- Helper: every edge in `K11 \ (cliqueEdges S0 ∪ cliqueEdges O0)` is a cross edge `s(s, v)` with `s ∈ S0, v ∈ O0`. -/
lemma mem_cross_of_mem_K11 {e : E11} (heK : e ∈ K11) (heS : e ∉ cliqueEdges S0) (heO : e ∉ cliqueEdges O0) :
    ∃ s ∈ S0, ∃ v ∈ O0, e = s(s, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := mem_K11_iff.mp heK
    rcases mem_S0_or_O0 a with haS | haO <;> rcases mem_S0_or_O0 b with hbS | hbO
    · exact absurd (mem_cliqueEdges_iff.mpr ⟨haS, hbS, hab⟩) heS
    · exact ⟨a, haS, b, hbO, rfl⟩
    · exact ⟨b, hbS, a, haO, Sym2.eq_swap⟩
    · exact absurd (mem_cliqueEdges_iff.mpr ⟨haO, hbO, hab⟩) heO

/-- Helper: if `v ∈ O0 \ {u0}`, `M : Matching6 u0` pairs `v` with a unique partner `w ∈ O0 \ {u0, v}`. -/
lemma Matching6.exists_partner {u0 : V11} (M : Matching6 u0) {v : V11} (hv : v ∈ O0) (hne : v ≠ u0) :
    ∃ w ∈ O0, w ≠ u0 ∧ w ≠ v ∧
      (M.p1 = (v, w) ∨ M.p1 = (w, v) ∨ M.p2 = (v, w) ∨ M.p2 = (w, v) ∨ M.p3 = (v, w) ∨ M.p3 = (w, v)) := by
  have hv_verts : v ∈ M.verts := M.verts_eq_O0 ▸ hv
  simp only [Matching6.verts, Finset.mem_insert, Finset.mem_singleton] at hv_verts
  have hnd := M.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hv_verts with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨M.p1.2, M.mem_O0 _ (by simp), Ne.symm hnd.1.2.1, Ne.symm hnd.2.1.1, Or.inl (Prod.mk.eta.symm)⟩
  · exact ⟨M.p1.1, M.mem_O0 _ (by simp), Ne.symm hnd.1.1, hnd.2.1.1, Or.inr (Or.inl (Prod.mk.eta.symm))⟩
  · exact ⟨M.p2.2, M.mem_O0 _ (by simp), Ne.symm hnd.1.2.2.2.1, Ne.symm hnd.2.2.2.1.1, Or.inr (Or.inr (Or.inl (Prod.mk.eta.symm)))⟩
  · exact ⟨M.p2.1, M.mem_O0 _ (by simp), Ne.symm hnd.1.2.2.1, hnd.2.2.2.1.1, Or.inr (Or.inr (Or.inr (Or.inl (Prod.mk.eta.symm))))⟩
  · exact ⟨M.p3.2, M.mem_O0 _ (by simp), Ne.symm hnd.1.2.2.2.2.2, Ne.symm hnd.2.2.2.2.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.mk.eta.symm)))))⟩
  · exact ⟨M.p3.1, M.mem_O0 _ (by simp), Ne.symm hnd.1.2.2.2.2.1, hnd.2.2.2.2.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Prod.mk.eta.symm)))))⟩

/-- One-move Blue cross reply: if every cross edge in `R` is either incident to `u0` or equals `s(s2, v2)`
    with `v2 ∈ O0 \ {u0}`, and we have `M : Matching6 u0` with `o0Win M k true FO ∅`, then `guarded S0 F.card false F (cliqueEdges S0)`. -/
lemma guarded_of_one_bad_cross {u0 : V11} (M : Matching6 u0) {k : Nat}
    {F : Finset E11} (hFK : F ⊆ K11) (hdisjS : Disjoint F (cliqueEdges S0))
    {s2 : V11} (hs2 : s2 ∈ S0) {v2 : V11} (hv2 : v2 ∈ O0) (hv2ne : v2 ≠ u0)
    (hcross : ∀ s ∈ S0, ∀ v ∈ O0, v ≠ u0 → s(s, v) ≠ s(s2, v2) → s(s, v) ∈ F)
    (hwin : o0Win M k true (F ∩ cliqueEdges O0) ∅) :
    guarded S0 F.card false F (cliqueEdges S0) := by
  rcases M.exists_partner hv2 hv2ne with ⟨w, hwO, hwne_u0, hwne_v2, hpair⟩
  have heb_F : s(s2, w) ∈ F := hcross s2 hs2 w hwO hwne_u0 (fun h => hwne_v2 ((cross_eq_iff hs2 hs2 hwO hv2).mp h).2)
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨_, heb_F⟩
  obtain ⟨m, hm⟩ : ∃ m, F.card = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [hm]
  right
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨s(s2, w), heb_F, ?_⟩
  have hcard' : (F.erase (s(s2, w))).card = m := by have := Finset.card_erase_of_mem heb_F; omega
  have hdisj' : Disjoint (F.erase (s(s2, w))) (insert (s(s2, w)) (cliqueEdges S0)) := by
    rw [Finset.disjoint_insert_right]
    exact ⟨Finset.notMem_erase _ _, Disjoint.mono_left (Finset.erase_subset _ _) hdisjS⟩
  have hcr' : crossReady M (F.erase (s(s2, w))) (insert (s(s2, w)) (cliqueEdges S0)) := by
    intro s hs p hp
    have ⟨hp1O, hp2O, _⟩ := pair_mem_O0 M hp
    have hnd := M.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hp1_ne_u0 : p.1 ≠ u0 := by
      simp only [Matching6.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ne.symm hnd.1.1
      · exact Ne.symm hnd.1.2.2.1
      · exact Ne.symm hnd.1.2.2.2.2.1
    have hp2_ne_u0 : p.2 ≠ u0 := by
      simp only [Matching6.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ne.symm hnd.1.2.1
      · exact Ne.symm hnd.1.2.2.2.1
      · exact Ne.symm hnd.1.2.2.2.2.2
    by_cases hkill : s = s2 ∧ (p.1 = w ∨ p.2 = w)
    · rcases hkill with ⟨rfl, rfl | rfl⟩
      · exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
    · push Not at hkill
      have hne_w1 : s(s, p.1) ≠ s(s2, w) := fun heq => by
        have ⟨hs', hp'⟩ := (cross_eq_iff hs hs2 hp1O hwO).mp heq
        exact (hkill hs').1 hp'
      have hne_w2 : s(s, p.2) ≠ s(s2, w) := fun heq => by
        have ⟨hs', hp'⟩ := (cross_eq_iff hs hs2 hp2O hwO).mp heq
        exact (hkill hs').2 hp'
      -- Also neither s(s, p.1) nor s(s, p.2) equals s(s2, v2) because v2 is paired with w!
      have hne_v1 : s(s, p.1) ≠ s(s2, v2) := fun heq => by
        have ⟨hs', hp'⟩ := (cross_eq_iff hs hs2 hp1O hv2).mp heq
        -- p.1 = v2 -> p must be the pair containing v2, so p.2 = w!
        have hp2w : p.2 = w := by
          simp only [Matching6.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> rcases hpair with h | h | h | h | h | h <;>
            simp_all [Prod.ext_iff]
        exact (hkill hs').2 hp2w
      have hne_v2 : s(s, p.2) ≠ s(s2, v2) := fun heq => by
        have ⟨hs', hp'⟩ := (cross_eq_iff hs hs2 hp2O hv2).mp heq
        have hp1w : p.1 = w := by
          simp only [Matching6.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> rcases hpair with h | h | h | h | h | h <;>
            simp_all [Prod.ext_iff]
        exact (hkill hs').1 hp1w
      exact Or.inr (Or.inr ⟨Finset.mem_erase.mpr ⟨hne_w1, hcross s hs p.1 hp1O hp1_ne_u0 hne_v1⟩,
        Finset.mem_erase.mpr ⟨hne_w2, hcross s hs p.2 hp2O hp2_ne_u0 hne_v2⟩⟩)
  have heO : s(s2, w) ∉ cliqueEdges O0 := cross_not_mem_cliqueEdges_O0 hs2
  have hFO' : F.erase (s(s2, w)) ∩ cliqueEdges O0 = F ∩ cliqueEdges O0 := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hxF⟩, hxO⟩ => ⟨hxF, hxO⟩, fun ⟨hxF, hxO⟩ => ⟨⟨fun h => heO (h ▸ hxO), hxF⟩, hxO⟩⟩
  have hBO' : insert (s(s2, w)) (cliqueEdges S0) ∩ cliqueEdges O0 = ∅ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | hxS) hxO
    · exact heO hxO
    · induction x using Sym2.ind with
      | _ a b =>
        rw [mem_cliqueEdges_iff] at hxS hxO
        exact Finset.disjoint_left.mp disjoint_S0_O0 hxS.1 hxO.1
  apply crossReady_O0_win M m k true (F.erase (s(s2, w))) (insert (s(s2, w)) (cliqueEdges S0))
    ((Finset.erase_subset _ _).trans hFK) hdisj' (Finset.subset_insert _ _) hcard' hcr'
  rw [hFO', hBO']
  exact hwin

/-- Direct `crossReady` when all cross edges in `R` are incident to `u0`. -/
lemma crossReady_of_all_cross_at_u0 {u0 : V11} (M : Matching6 u0) {F : Finset E11}
    (hcross : ∀ s ∈ S0, ∀ v ∈ O0, v ≠ u0 → s(s, v) ∈ F) :
    crossReady M F (cliqueEdges S0) := by
  intro s hs p hp
  have ⟨hp1O, hp2O, _⟩ := pair_mem_O0 M hp
  have hnd := M.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hp1_ne : p.1 ≠ u0 := by
    simp only [Matching6.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Ne.symm hnd.1.1
    · exact Ne.symm hnd.1.2.2.1
    · exact Ne.symm hnd.1.2.2.2.2.1
  have hp2_ne : p.2 ≠ u0 := by
    simp only [Matching6.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Ne.symm hnd.1.2.1
    · exact Ne.symm hnd.1.2.2.2.1
    · exact Ne.symm hnd.1.2.2.2.2.2
  exact Or.inr (Or.inr ⟨hcross s hs p.1 hp1O hp1_ne, hcross s hs p.2 hp2O hp2_ne⟩)

lemma inter_cliqueEdges_S0_O0 : cliqueEdges S0 ∩ cliqueEdges O0 = ∅ := by decide

theorem main_budget9_rO_7_8 :
    ∀ (F : Finset E11),
      F ⊆ K11 → Disjoint F (cliqueEdges S0) →
      (K11 \ (F ∪ cliqueEdges S0)).card = 9 →
      7 ≤ ((K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).card →
      ((K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).card ≤ 8 →
      guarded S0 F.card false F (cliqueEdges S0) := by
  intro F hFK hdisjS hR9 hRO7 hRO8
  set R := K11 \ (F ∪ cliqueEdges S0)
  set RO := R ∩ cliqueEdges O0
  set RC := R \ cliqueEdges O0
  set FO := F ∩ cliqueEdges O0
  have hFO_sub : FO ⊆ cliqueEdges O0 := Finset.inter_subset_right
  have hRO_eq : cliqueEdges O0 \ FO = RO := by
    ext e
    simp only [FO, RO, R, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨heO, hnot⟩
      have heK : e ∈ K11 := cliqueEdges_subset_K11 O0 heO
      have henotS : e ∉ cliqueEdges S0 := fun heS => by
        have : e ∈ cliqueEdges S0 ∩ cliqueEdges O0 := Finset.mem_inter.mpr ⟨heS, heO⟩
        rw [inter_cliqueEdges_S0_O0] at this; exact Finset.notMem_empty _ this
      refine ⟨⟨heK, fun h => ?_⟩, heO⟩
      rcases h with heF | heS
      · exact hnot ⟨heF, heO⟩
      · exact henotS heS
    · rintro ⟨⟨_, hnot⟩, heO⟩
      exact ⟨heO, fun ⟨heF, _⟩ => hnot (Or.inl heF)⟩
  have hRO_sub : RO ⊆ cliqueEdges O0 := Finset.inter_subset_right
  have hR_split : RO.card + RC.card = 9 := by
    have h := Finset.card_sdiff_add_card_inter R (cliqueEdges O0)
    change RC.card + RO.card = R.card at h
    omega
  have hcross_mem_F : ∀ s ∈ S0, ∀ v ∈ O0, s(s, v) ∉ RC → s(s, v) ∈ F := by
    intro s hs v hv hnotRC
    have hne : s ≠ v := fun h => Finset.disjoint_left.mp disjoint_S0_O0 hs (h ▸ hv)
    have heK : s(s, v) ∈ K11 := mem_K11_iff.mpr hne
    have henotS : s(s, v) ∉ cliqueEdges S0 := fun h =>
      Finset.disjoint_left.mp disjoint_S0_O0 (mem_cliqueEdges_iff.mp h).2.1 hv
    have henotO : s(s, v) ∉ cliqueEdges O0 := cross_not_mem_cliqueEdges_O0 hs
    by_contra hnotF
    have heR : s(s, v) ∈ R := Finset.mem_sdiff.mpr ⟨heK, by simp [hnotF, henotS]⟩
    exact hnotRC (Finset.mem_sdiff.mpr ⟨heR, henotO⟩)
  -- Split on RO.card = 8 vs RO.card = 7
  have hRO_cases : RO.card = 8 ∨ RO.card = 7 := by omega
  rcases hRO_cases with hRO8' | hRO7'
  · -- CASE 1: rO = 8, rC = 1
    have hRC1 : RC.card = 1 := by omega
    rcases Finset.card_eq_one.mp hRC1 with ⟨ec, hRC_eq⟩
    have hec_mem : ec ∈ RC := hRC_eq ▸ Finset.mem_singleton_self ec
    have hecR : ec ∈ R := (Finset.mem_sdiff.mp hec_mem).1
    have hec_notO : ec ∉ cliqueEdges O0 := (Finset.mem_sdiff.mp hec_mem).2
    have hecK : ec ∈ K11 := (Finset.mem_sdiff.mp hecR).1
    have hec_notS : ec ∉ cliqueEdges S0 := fun h => (Finset.mem_sdiff.mp hecR).2 (Finset.mem_union_right _ h)
    rcases mem_cross_of_mem_K11 hecK hec_notS hec_notO with ⟨s1, hs1, v1, hv1, rfl⟩
    -- Pigeonhole: sum of degrees in RO over O0 is 2 * 8 = 16, so some v0 ∈ O0 has deg ≤ 2!
    have hex_deg2 : ∃ v0 ∈ O0, ((O0.erase v0).filter (fun w => s(v0, w) ∈ RO)).card ≤ 2 := by
      by_contra h
      push Not at h
      have hge3 : ∀ v ∈ O0, 3 ≤ ((O0.erase v).filter (fun w => s(v, w) ∈ RO)).card := fun v hv => h v hv
      have hsum_ge : 21 ≤ ∑ v ∈ O0, ((O0.erase v).filter (fun w => s(v, w) ∈ RO)).card := by
        calc 21 = ∑ _v ∈ O0, 3 := by decide
          _ ≤ ∑ v ∈ O0, ((O0.erase v).filter (fun w => s(v, w) ∈ RO)).card :=
              Finset.sum_le_sum (fun v hv => hge3 v hv)
      -- Handshaking: ∑ v ∈ O0, deg(v) = 2 * RO.card = 16
      have hhand : ∑ v ∈ O0, ((O0.erase v).filter (fun w => s(v, w) ∈ RO)).card = 2 * RO.card := by
        -- Count ordered pairs (v, w) ∈ O0.offDiag with s(v, w) ∈ RO
        have h1 : ∑ v ∈ O0, ((O0.erase v).filter (fun w => s(v, w) ∈ RO)).card =
            (O0.offDiag.filter (fun p => s(p.1, p.2) ∈ RO)).card := by
          -- Wait: use biUnion over v ∈ O0 of { (v, w) | w ∈ O0.erase v ∧ s(v, w) ∈ RO }
          have hbu : O0.offDiag.filter (fun p => s(p.1, p.2) ∈ RO) =
              O0.biUnion (fun v => ((O0.erase v).filter (fun w => s(v, w) ∈ RO)).image (fun w => (v, w))) := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image,
              Finset.mem_erase, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨ha, hb, hab⟩, hRO_in⟩
              exact ⟨a, ha, b, ⟨⟨hab.symm, hb⟩, hRO_in⟩, rfl, rfl⟩
            · rintro ⟨v, hv, w, ⟨⟨hwne, hwO⟩, hRO_in⟩, rfl, rfl⟩
              exact ⟨⟨hv, hwO, hwne.symm⟩, hRO_in⟩
          rw [hbu, Finset.card_biUnion]
          · apply Finset.sum_congr rfl
            intro v _
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
          · intro v1 _ v2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            rcases Finset.mem_image.mp hp1 with ⟨w1, _, rfl⟩
            rcases Finset.mem_image.mp hp2 with ⟨w2, _, heq⟩
            exact hne (Prod.mk.inj heq).1.symm
        have h2 : (O0.offDiag.filter (fun p => s(p.1, p.2) ∈ RO)).card = 2 * RO.card := by
          have hfib : ∀ e ∈ RO, (O0.offDiag.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
            intro e he
            have heO := hRO_sub he
            induction e using Sym2.ind with
            | _ a b =>
              have ⟨ha, hb, hab⟩ := mem_cliqueEdges_iff.mp heO
              have heq : O0.offDiag.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
                ext ⟨x, y⟩
                simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
                  Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
                constructor
                · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
                · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact ⟨⟨ha, hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
                  · exact ⟨⟨hb, ha, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
              rw [heq, Finset.card_pair (fun h => hab (Prod.mk.inj h).1)]
          have hpart : O0.offDiag.filter (fun p => s(p.1, p.2) ∈ RO) =
              RO.biUnion (fun e => O0.offDiag.filter (fun p => s(p.1, p.2) = e)) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨fun ⟨hp, hRO_in⟩ => ⟨s(p.1, p.2), hRO_in, hp, rfl⟩,
              fun ⟨e, he, hp, hpe⟩ => ⟨hp, hpe ▸ he⟩⟩
          rw [hpart, Finset.card_biUnion]
          · rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
          · intro e1 _ e2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro p hp1 hp2
            exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
        omega
      omega
    rcases hex_deg2 with ⟨v0, hv0, hd0_le2⟩
    rcases exists_O0Emb_for_vertex RO hRO_sub v0 hv0 with ⟨φ, hφ6, htop⟩
    set d0 := ((O0.erase v0).filter (fun w => s(v0, w) ∈ RO)).card
    have hwin_ex : ∃ (M : Matching6 v0) (steps : Nat), o0Win M steps true FO ∅ := by
      have hd_cases : d0 = 0 ∨ d0 = 1 ∨ d0 = 2 := by omega
      rcases hd_cases with hd0 | hd1 | hd2
      · rcases win_r8_d0 φ FO hFO_sub (hRO_eq.symm ▸ hRO8') (by rw [hRO_eq]; simpa [hd0] using htop) with ⟨M, k, hw⟩
        exact ⟨hφ6 ▸ M, k, by cases hφ6; exact hw⟩
      · rcases win_r8_d1 φ FO hFO_sub (hRO_eq.symm ▸ hRO8') (by rw [hRO_eq]; simpa [hd1] using htop) with ⟨M, k, hw⟩
        exact ⟨hφ6 ▸ M, k, by cases hφ6; exact hw⟩
      · rcases win_r8_d2 φ FO hFO_sub (hRO_eq.symm ▸ hRO8') (by rw [hRO_eq]; simpa [hd2] using htop) with ⟨M, k, hw⟩
        exact ⟨hφ6 ▸ M, k, by cases hφ6; exact hw⟩
    rcases hwin_ex with ⟨M, k, hwin⟩
    by_cases hv : v1 = v0
    · subst hv
      have hcr : crossReady M F (cliqueEdges S0) := crossReady_of_all_cross_at_u0 M (fun s hs v hv hne =>
        hcross_mem_F s hs v hv (fun hRC => by
          rw [hRC_eq, Finset.mem_singleton] at hRC
          exact hne ((cross_eq_iff hs hs1 hv hv1).mp hRC).2))
      exact crossReady_O0_win M F.card k false F (cliqueEdges S0) hFK hdisjS subset_rfl rfl hcr
        (by rw [inter_cliqueEdges_S0_O0]; exact o0Win_false_of_true hwin)
    · exact guarded_of_one_bad_cross M hFK hdisjS hs1 hv1 hv
        (fun s hs v hv _ hne => hcross_mem_F s hs v hv (by rw [hRC_eq, Finset.mem_singleton]; exact hne))
        hwin
  · -- CASE 2: rO = 7, rC = 2
    have hRC2 : RC.card = 2 := by omega
    rcases Finset.card_eq_two.mp hRC2 with ⟨e1, e2, he12_ne, hRC_eq⟩
    have he1_mem : e1 ∈ RC := hRC_eq ▸ Finset.mem_insert_self _ _
    have he2_mem : e2 ∈ RC := hRC_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hex1 := mem_cross_of_mem_K11 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he1_mem).1).1
      (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he1_mem).1).2 (Finset.mem_union_right _ h))
      (Finset.mem_sdiff.mp he1_mem).2
    have hex2 := mem_cross_of_mem_K11 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he2_mem).1).1
      (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he2_mem).1).2 (Finset.mem_union_right _ h))
      (Finset.mem_sdiff.mp he2_mem).2
    rcases hex1 with ⟨s1, hs1, v1, hv1, rfl⟩
    rcases hex2 with ⟨s2, hs2, v2, hv2, rfl⟩
    -- Helper for rO = 7 with deg(u0) ≤ 3 -> red = true win
    have hwin_r7_le3 : ∀ (u0 : V11) (hu0 : u0 ∈ O0),
        ((O0.erase u0).filter (fun w => s(u0, w) ∈ RO)).card ≤ 3 →
        ∃ (M : Matching6 u0) (steps : Nat), o0Win M steps true FO ∅ := by
      intro u0 hu0 hdle
      rcases exists_O0Emb_for_vertex RO hRO_sub u0 hu0 with ⟨φ, hφ6, htop⟩
      set d0 := ((O0.erase u0).filter (fun w => s(u0, w) ∈ RO)).card
      have hd_cases : d0 = 0 ∨ d0 = 1 ∨ d0 = 2 ∨ d0 = 3 := by omega
      rcases hd_cases with hd0 | hd1 | hd2 | hd3
      · rcases win_r7_d0 φ FO hFO_sub (hRO_eq.symm ▸ hRO7') (by rw [hRO_eq]; simpa [hd0] using htop) with ⟨M, k, hw⟩
        exact ⟨hφ6 ▸ M, k, by cases hφ6; exact hw⟩
      · rcases win_r7_d1 φ FO hFO_sub (hRO_eq.symm ▸ hRO7') (by rw [hRO_eq]; simpa [hd1] using htop) with ⟨M, k, hw⟩
        exact ⟨hφ6 ▸ M, k, by cases hφ6; exact hw⟩
      · rcases win_r7_d2 φ FO hFO_sub (hRO_eq.symm ▸ hRO7') (by rw [hRO_eq]; simpa [hd2] using htop) with ⟨M, k, hw⟩
        exact ⟨hφ6 ▸ M, k, by cases hφ6; exact hw⟩
      · rcases win_r7_d3 φ FO hFO_sub (hRO_eq.symm ▸ hRO7') (by rw [hRO_eq]; simpa [hd3] using htop) with ⟨M, k, hw⟩
        exact ⟨hφ6 ▸ M, k, by cases hφ6; exact hw⟩
    by_cases hv12 : v1 = v2
    · -- Subcase 2a: v1 = v2 -> crossReady holds directly at u0 = v1!
      subst hv12
      rcases exists_O0Emb_for_vertex RO hRO_sub v1 hv1 with ⟨φ, hφ6, htop⟩
      set d0 := ((O0.erase v1).filter (fun w => s(v1, w) ∈ RO)).card
      have hd0_le6 : d0 ≤ 6 := by
        have hsub : (O0.erase v1).filter (fun w => s(v1, w) ∈ RO) ⊆ O0.erase v1 := Finset.filter_subset _ _
        have hc : (O0.erase v1).card = 6 := by rw [Finset.card_erase_of_mem hv1]; decide
        exact (Finset.card_le_card hsub).trans (le_of_eq hc)
      have hwin_f : ∃ (M : Matching6 v1) (steps : Nat), o0Win M steps false FO ∅ := by
        by_cases hle3 : d0 ≤ 3
        · rcases hwin_r7_le3 v1 hv1 hle3 with ⟨M, k, hw⟩
          exact ⟨M, k, o0Win_false_of_true hw⟩
        · have hd_cases : d0 = 4 ∨ d0 = 5 ∨ d0 = 6 := by omega
          rcases hd_cases with hd4 | hd5 | hd6
          · rcases win_r7_d4_f φ FO hFO_sub (hRO_eq.symm ▸ hRO7') (by rw [hRO_eq]; simpa [hd4] using htop) with ⟨M, k, hw⟩
            exact ⟨hφ6 ▸ M, k, by cases hφ6; exact hw⟩
          · rcases win_r7_d5_f φ FO hFO_sub (hRO_eq.symm ▸ hRO7') (by rw [hRO_eq]; simpa [hd5] using htop) with ⟨M, k, hw⟩
            exact ⟨hφ6 ▸ M, k, by cases hφ6; exact hw⟩
          · rcases win_r7_d6_f φ FO hFO_sub (hRO_eq.symm ▸ hRO7') (by rw [hRO_eq]; simpa [hd6] using htop) with ⟨M, k, hw⟩
            exact ⟨hφ6 ▸ M, k, by cases hφ6; exact hw⟩
      rcases hwin_f with ⟨M, k, hw⟩
      have hcr : crossReady M F (cliqueEdges S0) := crossReady_of_all_cross_at_u0 M (fun s hs v hv hne =>
        hcross_mem_F s hs v hv (fun hRC => by
          rw [hRC_eq, Finset.mem_insert, Finset.mem_singleton] at hRC
          rcases hRC with h1 | h2
          · exact hne ((cross_eq_iff hs hs1 hv hv1).mp h1).2
          · exact hne ((cross_eq_iff hs hs2 hv hv1).mp h2).2))
      exact crossReady_O0_win M F.card k false F (cliqueEdges S0) hFK hdisjS subset_rfl rfl hcr
        (by rw [inter_cliqueEdges_S0_O0]; exact hw)
    · -- Subcase 2b/2c: v1 ≠ v2
      by_cases hd1 : ((O0.erase v1).filter (fun w => s(v1, w) ∈ RO)).card ≤ 3
      · rcases hwin_r7_le3 v1 hv1 hd1 with ⟨M, k, hw⟩
        exact guarded_of_one_bad_cross M hFK hdisjS hs2 hv2 (Ne.symm hv12)
          (fun s hs v hv hne1 hne2 => hcross_mem_F s hs v hv (fun hRC => by
            rw [hRC_eq, Finset.mem_insert, Finset.mem_singleton] at hRC
            rcases hRC with h1 | h2
            · exact hne1 ((cross_eq_iff hs hs1 hv hv1).mp h1).2
            · exact hne2 h2))
          hw
      · by_cases hd2 : ((O0.erase v2).filter (fun w => s(v2, w) ∈ RO)).card ≤ 3
        · rcases hwin_r7_le3 v2 hv2 hd2 with ⟨M, k, hw⟩
          exact guarded_of_one_bad_cross M hFK hdisjS hs1 hv1 hv12
            (fun s hs v hv hne2 hne1 => hcross_mem_F s hs v hv (fun hRC => by
              rw [hRC_eq, Finset.mem_insert, Finset.mem_singleton] at hRC
              rcases hRC with h1 | h2
              · exact hne1 h1
              · exact hne2 ((cross_eq_iff hs hs2 hv hv2).mp h2).2))
            hw
        · -- Both deg(v1) ≥ 4 and deg(v2) ≥ 4 -> double star!
          rcases win_double_star FO hFO_sub (hRO_eq.symm ▸ hRO7') v1 v2 hv1 hv2 hv12
            (by rw [hRO_eq]; omega) (by rw [hRO_eq]; omega) with ⟨M, k, hw⟩
          exact guarded_of_one_bad_cross M hFK hdisjS hs2 hv2 (Ne.symm hv12)
            (fun s hs v hv hne1 hne2 => hcross_mem_F s hs v hv (fun hRC => by
              rw [hRC_eq, Finset.mem_insert, Finset.mem_singleton] at hRC
              rcases hRC with h1 | h2
              · exact hne1 ((cross_eq_iff hs hs1 hv hv1).mp h1).2
              · exact hne2 h2))
            hw

end P778B9

namespace ProofMesh.Node_p778_eleven_budget9_rO_7_8

section

theorem goal : (
  let K := (⊤ : SimpleGraph (Fin 11)).edgeFinset;
  let S0 : Finset (Fin 11) := {7, 8, 9, 10};
  let O0 : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 6};
  let clique (G : Finset (Sym2 (Fin 11))) (S : Finset (Fin 11)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Sym2.mk a b ∈ G;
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
  let guarded (S : Finset (Fin 11)) :=
    Nat.rec (motive := fun _ => Bool → Finset (Sym2 (Fin 11)) → Finset (Sym2 (Fin 11)) → Prop)
      (fun red F B => safe S red F B ∨
        (cliqueEdges S ⊆ B ∧ ∀ U : Finset (Fin 11), U.card = 5 → ¬ clique (K \ B) U))
      (fun _ prev red F B => safe S red F B ∨
        (if red then ∀ e ∈ F, prev false (F.erase e) B
         else ∃ e ∈ F, prev true (F.erase e) (insert e B)));
  ∀ (F : Finset (Sym2 (Fin 11))),
    F ⊆ K → Disjoint F (cliqueEdges S0) →
    (K \ (F ∪ cliqueEdges S0)).card = 9 →
    7 ≤ ((K \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).card →
    ((K \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).card ≤ 8 →
    guarded S0 F.card false F (cliqueEdges S0)
) :=
  P778B9.main_budget9_rO_7_8

end

end ProofMesh.Node_p778_eleven_budget9_rO_7_8
