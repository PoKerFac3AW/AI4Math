import Mathlib

namespace P778RO6

abbrev V := Fin 11
abbrev E := Sym2 V
abbrev Pair := E × E

def K11 : Finset E := (⊤ : SimpleGraph V).edgeFinset
def S0 : Finset V := {7, 8, 9, 10}
def O0 : Finset V := {0, 1, 2, 3, 4, 5, 6}

def clique (G : Finset E) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Sym2.mk a b ∈ G

def cliqueEdges (S : Finset V) : Finset E :=
  S.offDiag.image (fun p => Sym2.mk p.1 p.2)

def pairEdges (P : Finset Pair) : Finset E :=
  P.biUnion (fun p => ({p.1, p.2} : Finset E))

def validPairing (F : Finset E) (P : Finset Pair) : Prop :=
  (∀ p ∈ P, p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

abbrev alive (B : Finset E) (P : Finset Pair) (Q : Finset V) : Prop :=
  (∀ e ∈ cliqueEdges Q, e ∉ B) ∧ ∀ p ∈ P, ¬ (p.1 ∈ cliqueEdges Q ∧ p.2 ∈ cliqueEdges Q)

def pot5 (F B : Finset E) (P : Finset Pair) : ℕ :=
  ∑ Q ∈ ((Finset.univ : Finset V).powersetCard 5).filter (fun Q => alive B P Q),
    2 ^ (cliqueEdges Q \ (F \ pairEdges P)).card

def singleSafe (S : Finset V) (red : Bool) (F B : Finset E) : Prop :=
  cliqueEdges S ⊆ B ∧
  ∃ P : Finset Pair,
    validPairing F P ∧
    pot5 F B P < 1024 ∧
    (red = true → ∀ e ∈ F \ pairEdges P, pot5 (F.erase e) B P < 1024)

def mixedPot (O : Finset V) (𝒜 : Finset (Finset V))
    (FO B : Finset E) (PO : Finset Pair) : ℕ :=
  (∑ Q ∈ (O.powersetCard 5).filter (fun Q => alive B PO Q ∧ ∀ A ∈ 𝒜, ¬ A ⊆ Q),
      2 ^ (cliqueEdges Q \ (FO \ pairEdges PO)).card) +
  16 * (∑ A ∈ 𝒜.filter (fun A => alive B PO A),
      2 ^ (cliqueEdges A \ (FO \ pairEdges PO)).card)

def boardSafe (S : Finset V) (red : Bool) (F B : Finset E) : Prop :=
  cliqueEdges S ⊆ B ∧
  let O := Finset.univ \ S
  let FO := F ∩ cliqueEdges O
  ∃ (Pcross PO : Finset Pair) (𝒜 : Finset (Finset V)),
    𝒜 ⊆ O.powersetCard 4 ∧
    validPairing (F \ cliqueEdges O) Pcross ∧
    validPairing FO PO ∧
    (∀ s ∈ S, ∀ A ∈ O.powersetCard 4, A ∉ 𝒜 → ¬ alive B Pcross (insert s A)) ∧
    mixedPot O 𝒜 FO B PO < 1024 ∧
    (red = true → ∀ e ∈ FO \ pairEdges PO, mixedPot O 𝒜 (FO.erase e) B PO < 1024)

def safe (S : Finset V) (red : Bool) (F B : Finset E) : Prop :=
  singleSafe S red F B ∨ boardSafe S red F B

def guarded (S : Finset V) : ℕ → Bool → Finset E → Finset E → Prop :=
  Nat.rec (motive := fun _ => Bool → Finset E → Finset E → Prop)
    (fun red F B => safe S red F B ∨
      (cliqueEdges S ⊆ B ∧ ∀ U : Finset V, U.card = 5 → ¬ clique (K11 \ B) U))
    (fun _ prev red F B => safe S red F B ∨
      (if red then ∀ e ∈ F, prev false (F.erase e) B
       else ∃ e ∈ F, prev true (F.erase e) (insert e B)))

lemma safe_implies_guarded {n : ℕ} {red : Bool} {F B : Finset E}
    (h : safe S0 red F B) : guarded S0 n red F B := by
  cases n <;> exact Or.inl h

lemma guarded_two_step {n : ℕ} {F B : Finset E} {e1 : E} (he1 : e1 ∈ F)
    (h : ∀ e2 ∈ F.erase e1, safe S0 false ((F.erase e1).erase e2) (insert e1 B)) :
    guarded S0 (n + 2) false F B :=
  Or.inr ⟨e1, he1, Or.inr (fun e2 he2 => safe_implies_guarded (h e2 he2))⟩

/-! ### Basic facts about `S0`, `O0`, `K11`, `cliqueEdges` -/

lemma univ_sdiff_S0 : (Finset.univ : Finset V) \ S0 = O0 := by decide
lemma disjoint_S0_O0 : Disjoint S0 O0 := by decide
lemma card_O0 : O0.card = 7 := by decide
lemma card_S0 : S0.card = 4 := by decide
lemma card_K11 : K11.card = 55 := by decide
lemma card_cliqueEdges_S0 : (cliqueEdges S0).card = 6 := by decide
lemma card_cliqueEdges_O0 : (cliqueEdges O0).card = 21 := by decide

lemma mem_S0_or_O0 (v : V) : v ∈ S0 ∨ v ∈ O0 := by
  fin_cases v <;> decide

lemma mem_cliqueEdges_iff {S : Finset V} {e : E} :
    e ∈ cliqueEdges S ↔ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ s(a, b) = e := by
  simp only [cliqueEdges, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩

lemma sym2_mk_mem_cliqueEdges {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    s(a, b) ∈ cliqueEdges S :=
  mem_cliqueEdges_iff.mpr ⟨a, ha, b, hb, hab, rfl⟩

lemma sym2_mk_mem_K11 {a b : V} (hab : a ≠ b) : s(a, b) ∈ K11 := by
  simp [K11, hab]

lemma not_isDiag_of_mem_K11 {e : E} (he : e ∈ K11) : ¬ e.IsDiag := by
  simp [K11] at he
  exact he

lemma cliqueEdges_subset_K11 (S : Finset V) : cliqueEdges S ⊆ K11 := by
  intro e he
  rcases mem_cliqueEdges_iff.mp he with ⟨a, _, b, _, hab, rfl⟩
  exact sym2_mk_mem_K11 hab

lemma disjoint_cliqueEdges_S0_O0 : Disjoint (cliqueEdges S0) (cliqueEdges O0) := by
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

lemma cliqueEdges_subset_of_subset {A B : Finset V} (h : A ⊆ B) :
    cliqueEdges A ⊆ cliqueEdges B := by
  intro e he
  rcases mem_cliqueEdges_iff.mp he with ⟨a, ha, b, hb, hab, rfl⟩
  exact sym2_mk_mem_cliqueEdges (h ha) (h hb) hab

lemma cross_edge_not_mem_cliqueEdges_O0 {s v : V} (hs : s ∈ S0) :
    s(s, v) ∉ cliqueEdges O0 := by
  intro h
  rcases mem_cliqueEdges_iff.mp h with ⟨a, ha, b, hb, _, hEq⟩
  rw [Sym2.eq_iff] at hEq
  have hsO : s ∈ O0 := by
    rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ ha
    · exact h2 ▸ hb
  exact Finset.disjoint_left.mp disjoint_S0_O0 hs hsO

lemma cross_edge_not_mem_cliqueEdges_S0 {s v : V} (hv : v ∈ O0) :
    s(s, v) ∉ cliqueEdges S0 := by
  intro h
  rcases mem_cliqueEdges_iff.mp h with ⟨a, ha, b, hb, _, hEq⟩
  rw [Sym2.eq_iff] at hEq
  have hvS : v ∈ S0 := by
    rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ hb
    · exact h1 ▸ ha
  exact Finset.disjoint_left.mp disjoint_S0_O0 hvS hv

lemma cross_edge_mem_K11 {s v : V} (hs : s ∈ S0) (hv : v ∈ O0) :
    s(s, v) ∈ K11 := by
  apply sym2_mk_mem_K11
  intro h; subst h
  exact Finset.disjoint_left.mp disjoint_S0_O0 hs hv

lemma edge_K11_trichotomy {e : E} (he : e ∈ K11) :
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

/-! ### 15 perfect matchings on `Fin 6` and combinatorial identities -/

def matchings6 : Finset (List (Fin 6 × Fin 6)) :=
  { [(0,1),(2,3),(4,5)], [(0,1),(2,4),(3,5)], [(0,1),(2,5),(3,4)],
    [(0,2),(1,3),(4,5)], [(0,2),(1,4),(3,5)], [(0,2),(1,5),(3,4)],
    [(0,3),(1,2),(4,5)], [(0,3),(1,4),(2,5)], [(0,3),(1,5),(2,4)],
    [(0,4),(1,2),(3,5)], [(0,4),(1,3),(2,5)], [(0,4),(1,5),(2,3)],
    [(0,5),(1,2),(3,4)], [(0,5),(1,3),(2,4)], [(0,5),(1,4),(2,3)] }

lemma card_matchings6 : matchings6.card = 15 := by decide

def m6Avoids (M : List (Fin 6 × Fin 6)) (T : Finset (Fin 6)) : Bool :=
  M.all (fun p => !(p.1 ∈ T && p.2 ∈ T))

def m6NoSub3 (M : List (Fin 6 × Fin 6)) (K : Finset (Fin 6)) : Bool :=
  (M.countP (fun p => p.1 ∈ K && p.2 ∈ K)) == 2

set_option maxRecDepth 4000 in
lemma m6NoSub3_iff :
    ∀ M ∈ matchings6, ∀ K ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
      m6NoSub3 M K = true ↔
        ∀ T ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3, m6Avoids M T = true → ¬ T ⊆ K := by
  intro M hM
  simp only [matchings6, Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma matchings6_valid : ∀ M ∈ matchings6,
    (∀ p ∈ M, p.1 ≠ p.2) ∧
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  have h : ∀ M ∈ matchings6,
      M.all (fun p => decide (p.1 ≠ p.2)) = true ∧
      M.all (fun p => M.all (fun q => decide (p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2))) = true := by
    decide
  intro M hM
  rcases h M hM with ⟨h1, h2⟩
  refine ⟨fun p hp => of_decide_eq_true (List.all_eq_true.mp h1 p hp),
          fun p hp q hq => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h2 p hp) q hq)⟩

lemma matchings6_kills_card4 :
    ∀ M ∈ matchings6, ∀ A ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
      m6Avoids M A = false := by
  decide

lemma matchings6_card3_count :
    ∀ T ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
      (matchings6.filter (fun M => m6Avoids M T = true)).card = 6 := by
  decide

lemma matchings6_card4_noSub3_count :
    ∀ K ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
      (matchings6.filter (fun M => m6NoSub3 M K = true)).card = 3 := by
  decide

lemma matchings6_exists_pair_not01 :
    ∀ a b : Fin 6, a ≠ b → s(a, b) ≠ s((0 : Fin 6), 1) →
      ∃ M ∈ matchings6,
        (∃ p ∈ M, s(p.1, p.2) = s(a, b)) ∧
        (∀ p ∈ M, s(p.1, p.2) ≠ s((0 : Fin 6), 1)) := by
  decide

lemma matchings6_star_surv_bounds :
    ∀ M ∈ matchings6, (∀ p ∈ M, s(p.1, p.2) ≠ s((0 : Fin 6), 1)) →
      (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter
        (fun T => m6Avoids M T = true ∧ ¬ ((0 : Fin 6) ∈ T ∧ (1 : Fin 6) ∈ T))).card = 6 ∧
      (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter
        (fun K => m6NoSub3 M K = true ∧ ¬ ((0 : Fin 6) ∈ K ∧ (1 : Fin 6) ∈ K))).card = 2 := by
  decide

/-! ### Converting a matching `M ∈ matchings6` into `boardSafe` via `Fin 6 ≃ O0.erase v0` -/

lemma card_O0_erase {v0 : V} (hv0 : v0 ∈ O0) : (O0.erase v0).card = 6 := by
  rw [Finset.card_erase_of_mem hv0, card_O0]

noncomputable def equiv6 {v0 : V} (hv0 : v0 ∈ O0) : Fin 6 ≃ {x : V // x ∈ O0.erase v0} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_O0_erase hv0])).symm

noncomputable def liftM6 {v0 : V} (hv0 : v0 ∈ O0) (M : List (Fin 6 × Fin 6)) : Finset Pair :=
  S0.biUnion (fun s =>
    M.toFinset.image (fun p => (s(s, (equiv6 hv0 p.1).1), s(s, (equiv6 hv0 p.2).1))))

noncomputable def familyA {v0 : V} (hv0 : v0 ∈ O0) (M : List (Fin 6 × Fin 6)) : Finset (Finset V) :=
  ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun T => m6Avoids M T = true)
    |>.image (fun T => insert v0 (T.image (fun i => (equiv6 hv0 i).1)))

lemma liftM6_validPairing {v0 : V} (hv0 : v0 ∈ O0) {F : Finset E}
    (hcross : ∀ s ∈ S0, ∀ v ∈ O0.erase v0, s(s, v) ∈ F)
    {M : List (Fin 6 × Fin 6)} (hM : M ∈ matchings6) :
    validPairing (F \ cliqueEdges O0) (liftM6 hv0 M) := by
  have hMv := matchings6_valid M hM
  refine ⟨?_, ?_⟩
  · intro pq hpq
    simp only [liftM6, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at hpq
    rcases hpq with ⟨s, hs, p, hpM, rfl⟩
    have h1 : (equiv6 hv0 p.1).1 ∈ O0.erase v0 := (equiv6 hv0 p.1).2
    have h2 : (equiv6 hv0 p.2).1 ∈ O0.erase v0 := (equiv6 hv0 p.2).2
    refine ⟨Finset.mem_sdiff.mpr ⟨hcross s hs _ h1, cross_edge_not_mem_cliqueEdges_O0 hs⟩,
            Finset.mem_sdiff.mpr ⟨hcross s hs _ h2, cross_edge_not_mem_cliqueEdges_O0 hs⟩, ?_⟩
    intro hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h12⟩ | ⟨hsv, _⟩
    · exact hMv.1 p hpM ((equiv6 hv0).injective (Subtype.ext h12))
    · exact Finset.disjoint_left.mp disjoint_S0_O0 hs (hsv ▸ Finset.mem_of_mem_erase h2)
  · intro pq1 hpq1 pq2 hpq2 hne
    simp only [liftM6, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at hpq1 hpq2
    rcases hpq1 with ⟨s1, hs1, p1, hp1, rfl⟩
    rcases hpq2 with ⟨s2, hs2, p2, hp2, rfl⟩
    have hneq_sv : ∀ (s : V) (i : Fin 6), s ∈ S0 → s ≠ (equiv6 hv0 i).1 := by
      intro s i hs hEq
      exact Finset.disjoint_left.mp disjoint_S0_O0 hs (hEq ▸ Finset.mem_of_mem_erase (equiv6 hv0 i).2)
    have h_sym_ne : ∀ (a b : Fin 6), (s1 ≠ s2 ∨ a ≠ b) →
        s(s1, (equiv6 hv0 a).1) ≠ s(s2, (equiv6 hv0 b).1) := by
      intro a b hor hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨hsEq, hvEq⟩ | ⟨hBad, _⟩
      · rcases hor with hneS | hneV
        · exact hneS hsEq
        · exact hneV ((equiv6 hv0).injective (Subtype.ext hvEq))
      · exact hneq_sv s1 b hs1 hBad
    by_cases hsEq : s1 = s2
    · subst hsEq
      have hpne : p1 ≠ p2 := by intro h; subst h; exact hne rfl
      have hd := hMv.2 p1 hp1 p2 hp2 hpne
      exact ⟨h_sym_ne _ _ (Or.inr hd.1), h_sym_ne _ _ (Or.inr hd.2.1),
             h_sym_ne _ _ (Or.inr hd.2.2.1), h_sym_ne _ _ (Or.inr hd.2.2.2)⟩
    · exact ⟨h_sym_ne _ _ (Or.inl hsEq), h_sym_ne _ _ (Or.inl hsEq),
             h_sym_ne _ _ (Or.inl hsEq), h_sym_ne _ _ (Or.inl hsEq)⟩

lemma familyA_subset {v0 : V} (hv0 : v0 ∈ O0) {M : List (Fin 6 × Fin 6)} :
    familyA hv0 M ⊆ O0.powersetCard 4 := by
  intro A hA
  simp only [familyA, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard] at hA
  rcases hA with ⟨T, ⟨⟨_, hTcard⟩, _⟩, rfl⟩
  rw [Finset.mem_powersetCard]
  have hv0_not : v0 ∉ T.image (fun i => (equiv6 hv0 i).1) := by
    simp only [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    exact (Finset.mem_erase.mp (equiv6 hv0 i).2).1 hi
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hv0
    · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
      exact Finset.mem_of_mem_erase (equiv6 hv0 i).2
  · rw [Finset.card_insert_of_notMem hv0_not,
        Finset.card_image_of_injective _ (fun a b h => (equiv6 hv0).injective (Subtype.ext h)), hTcard]

lemma familyA_covers_any_B {v0 : V} (hv0 : v0 ∈ O0) {B : Finset E}
    {M : List (Fin 6 × Fin 6)} (hM : M ∈ matchings6) :
    ∀ s ∈ S0, ∀ A ∈ O0.powersetCard 4, A ∉ familyA hv0 M →
      ¬ alive B (liftM6 hv0 M) (insert s A) := by
  intro s hs A hA hnotA hal
  rw [Finset.mem_powersetCard] at hA
  let T : Finset (Fin 6) := Finset.univ.filter (fun i => (equiv6 hv0 i).1 ∈ A)
  have hT_img : T.image (fun i => (equiv6 hv0 i).1) = A.erase v0 := by
    ext x
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨(Finset.mem_erase.mp (equiv6 hv0 i).2).1, hi⟩
    · rintro ⟨hne, hxA⟩
      refine ⟨(equiv6 hv0).symm ⟨x, Finset.mem_erase.mpr ⟨hne, hA.1 hxA⟩⟩, ?_, ?_⟩
      · simpa using hxA
      · simp
  have hT_card : T.card = (A.erase v0).card := by
    rw [← hT_img, Finset.card_image_of_injective _ (fun a b h => (equiv6 hv0).injective (Subtype.ext h))]
  have hAv_false : m6Avoids M T = false := by
    by_cases hv0A : v0 ∈ A
    · have hTc3 : T.card = 3 := by rw [hT_card, Finset.card_erase_of_mem hv0A, hA.2]
      by_contra hne
      have htrue : m6Avoids M T = true := by cases h : m6Avoids M T <;> simp_all
      apply hnotA
      simp only [familyA, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨T, ⟨⟨Finset.subset_univ _, hTc3⟩, htrue⟩, ?_⟩
      rw [hT_img, Finset.insert_erase hv0A]
    · have hTc4 : T.card = 4 := by rw [hT_card, Finset.erase_eq_of_notMem hv0A, hA.2]
      exact matchings6_kills_card4 M hM T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc4⟩)
  unfold m6Avoids at hAv_false
  rw [List.all_eq_false] at hAv_false
  rcases hAv_false with ⟨p, hpM, hpF⟩
  have h12 : p.1 ∈ T ∧ p.2 ∈ T := by
    simpa [Bool.and_eq_true] using hpF
  have h1A : (equiv6 hv0 p.1).1 ∈ A := (Finset.mem_filter.mp h12.1).2
  have h2A : (equiv6 hv0 p.2).1 ∈ A := (Finset.mem_filter.mp h12.2).2
  have hp_mem : (s(s, (equiv6 hv0 p.1).1), s(s, (equiv6 hv0 p.2).1)) ∈ liftM6 hv0 M := by
    simp only [liftM6, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]
    exact ⟨s, hs, p, hpM, rfl⟩
  have hne1 : s ≠ (equiv6 hv0 p.1).1 := fun h =>
    Finset.disjoint_left.mp disjoint_S0_O0 hs (h ▸ Finset.mem_of_mem_erase (equiv6 hv0 p.1).2)
  have hne2 : s ≠ (equiv6 hv0 p.2).1 := fun h =>
    Finset.disjoint_left.mp disjoint_S0_O0 hs (h ▸ Finset.mem_of_mem_erase (equiv6 hv0 p.2).2)
  exact hal.2 _ hp_mem
    ⟨sym2_mk_mem_cliqueEdges (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem h1A) hne1,
     sym2_mk_mem_cliqueEdges (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem h2A) hne2⟩

lemma alive_empty_of_subset_O0 {Q : Finset V} (hQ : Q ⊆ O0) :
    alive (cliqueEdges S0) ∅ Q := by
  refine ⟨?_, by simp⟩
  intro e he heS
  exact Finset.disjoint_left.mp disjoint_cliqueEdges_S0_O0 heS (cliqueEdges_subset_of_subset hQ he)

lemma cliqueEdges_sdiff_FO {F : Finset E} {Q : Finset V} (hQO : Q ⊆ O0) :
    cliqueEdges Q \ ((F ∩ cliqueEdges O0) \ pairEdges ∅) =
      cliqueEdges Q ∩ ((K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0) := by
  ext e
  simp only [pairEdges, Finset.biUnion_empty, Finset.sdiff_empty, Finset.mem_sdiff,
    Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨heQ, hnot⟩
    have heO : e ∈ cliqueEdges O0 := cliqueEdges_subset_of_subset hQO heQ
    have heK : e ∈ K11 := cliqueEdges_subset_K11 O0 heO
    have heS : e ∉ cliqueEdges S0 := fun h => Finset.disjoint_left.mp disjoint_cliqueEdges_S0_O0 h heO
    have heF : e ∉ F := fun h => hnot ⟨h, heO⟩
    exact ⟨heQ, ⟨heK, fun h => h.elim heF heS⟩, heO⟩
  · rintro ⟨heQ, ⟨_, hnot⟩, _⟩
    exact ⟨heQ, fun h => hnot (Or.inl h.1)⟩

noncomputable def familyK5v0 {v0 : V} (hv0 : v0 ∈ O0) (M : List (Fin 6 × Fin 6)) : Finset (Finset V) :=
  ((Finset.univ : Finset (Fin 6)).powersetCard 4).filter (fun K => m6NoSub3 M K = true)
    |>.image (fun K => insert v0 (K.image (fun i => (equiv6 hv0 i).1)))

lemma surviving_K5_split {v0 : V} (hv0 : v0 ∈ O0) {M : List (Fin 6 × Fin 6)} (hM : M ∈ matchings6) :
    (O0.powersetCard 5).filter (fun Q => alive (cliqueEdges S0) ∅ Q ∧ ∀ A ∈ familyA hv0 M, ¬ A ⊆ Q) =
      (O0.erase v0).powersetCard 5 ∪ familyK5v0 hv0 M := by
  ext Q
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_powersetCard, familyK5v0,
    Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hQO, hQ5⟩, _, hnoA⟩
    by_cases hv0Q : v0 ∈ Q
    · right
      let K : Finset (Fin 6) := Finset.univ.filter (fun i => (equiv6 hv0 i).1 ∈ Q)
      have hK_img : K.image (fun i => (equiv6 hv0 i).1) = Q.erase v0 := by
        ext y
        simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨(Finset.mem_erase.mp (equiv6 hv0 i).2).1, hi⟩
        · rintro ⟨hne, hyQ⟩
          refine ⟨(equiv6 hv0).symm ⟨y, Finset.mem_erase.mpr ⟨hne, hQO hyQ⟩⟩, ?_, ?_⟩
          · simpa using hyQ
          · simp
      have hK4 : K.card = 4 := by
        rw [← Finset.card_image_of_injective K (fun a b h => (equiv6 hv0).injective (Subtype.ext h)),
            hK_img, Finset.card_erase_of_mem hv0Q, hQ5]
      refine ⟨K, ⟨⟨Finset.subset_univ _, hK4⟩, ?_⟩, by rw [hK_img, Finset.insert_erase hv0Q]⟩
      rw [m6NoSub3_iff M hM K (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hK4⟩)]
      intro T hT hTav hTK
      have hA_mem : insert v0 (T.image (fun i => (equiv6 hv0 i).1)) ∈ familyA hv0 M := by
        simp only [familyA, Finset.mem_image, Finset.mem_filter]
        exact ⟨T, ⟨hT, hTav⟩, rfl⟩
      apply hnoA _ hA_mem
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hv0Q
      · rcases Finset.mem_image.mp hy' with ⟨i, hiT, rfl⟩
        exact (Finset.mem_filter.mp (hTK hiT)).2
    · left
      exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hv0Q (h ▸ hx), hQO hx⟩, hQ5⟩
  · rintro (⟨hQe, hQ5⟩ | ⟨K, ⟨⟨_, hK4⟩, hno3⟩, rfl⟩)
    · have hQO : Q ⊆ O0 := hQe.trans (Finset.erase_subset _ _)
      refine ⟨⟨hQO, hQ5⟩, alive_empty_of_subset_O0 hQO, ?_⟩
      intro A hA hAQ
      simp only [familyA, Finset.mem_image, Finset.mem_filter] at hA
      rcases hA with ⟨T, _, rfl⟩
      exact (Finset.mem_erase.mp (hQe (hAQ (Finset.mem_insert_self _ _)))).1 rfl
    · have hnot : v0 ∉ K.image (fun i => (equiv6 hv0 i).1) := by
        intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
        exact (Finset.mem_erase.mp (equiv6 hv0 i).2).1 hi
      have hQO : insert v0 (K.image (fun i => (equiv6 hv0 i).1)) ⊆ O0 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv0
        · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
          exact Finset.mem_of_mem_erase (equiv6 hv0 i).2
      have hQ5 : (insert v0 (K.image (fun i => (equiv6 hv0 i).1))).card = 5 := by
        rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective _ (fun a b h => (equiv6 hv0).injective (Subtype.ext h)), hK4]
      refine ⟨⟨hQO, hQ5⟩, alive_empty_of_subset_O0 hQO, ?_⟩
      intro A hA hAQ
      simp only [familyA, Finset.mem_image, Finset.mem_filter] at hA
      rcases hA with ⟨T, hT, rfl⟩
      have hnotTK : ¬ T ⊆ K :=
        (m6NoSub3_iff M hM K (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hK4⟩)).mp hno3 T hT.1 hT.2
      apply hnotTK
      intro i hiT
      have him : (equiv6 hv0 i).1 ∈ insert v0 (K.image (fun j => (equiv6 hv0 j).1)) :=
        hAQ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiT))
      rcases Finset.mem_insert.mp him with hbad | him'
      · exact absurd hbad (Finset.mem_erase.mp (equiv6 hv0 i).2).1
      · rcases Finset.mem_image.mp him' with ⟨j, hjK, hij⟩
        exact ((equiv6 hv0).injective (Subtype.ext hij)) ▸ hjK

lemma disjoint_K5_split {v0 : V} (hv0 : v0 ∈ O0) {M : List (Fin 6 × Fin 6)} :
    Disjoint ((O0.erase v0).powersetCard 5) (familyK5v0 hv0 M) := by
  rw [Finset.disjoint_left]
  intro Q hQ1 hQ2
  simp only [familyK5v0, Finset.mem_image] at hQ2
  rcases hQ2 with ⟨K, _, rfl⟩
  exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hQ1).1 (Finset.mem_insert_self _ _))).1 rfl

lemma sum_mixedPot_matchings6 {v0 : V} (hv0 : v0 ∈ O0) {F : Finset E} :
    let R_O := (K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0
    ∑ M ∈ matchings6, mixedPot O0 (familyA hv0 M) (F ∩ cliqueEdges O0) (cliqueEdges S0) ∅ =
      15 * (∑ Q ∈ (O0.erase v0).powersetCard 5, 2 ^ (cliqueEdges Q ∩ R_O).card) +
      3 * (∑ Q ∈ (O0.powersetCard 5).filter (fun Q => v0 ∈ Q), 2 ^ (cliqueEdges Q ∩ R_O).card) +
      96 * (∑ A ∈ (O0.powersetCard 4).filter (fun A => v0 ∈ A), 2 ^ (cliqueEdges A ∩ R_O).card) := by
  intro R_O
  let f : Finset (Fin 6) → Finset V := fun T => insert v0 (T.image (fun i => (equiv6 hv0 i).1))
  have hf_inj : Function.Injective f := by
    intro T1 T2 hEq
    have h_er := congrArg (fun S => S.erase v0) hEq
    have hnot : ∀ T : Finset (Fin 6), v0 ∉ T.image (fun i => (equiv6 hv0 i).1) := by
      intro T h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
      exact (Finset.mem_erase.mp (equiv6 hv0 i).2).1 hi
    simp only [f, Finset.erase_insert (hnot T1), Finset.erase_insert (hnot T2)] at h_er
    ext i
    constructor <;> intro hi
    · have : (equiv6 hv0 i).1 ∈ T2.image (fun j => (equiv6 hv0 j).1) := h_er ▸ Finset.mem_image_of_mem _ hi
      rcases Finset.mem_image.mp this with ⟨j, hj, hij⟩
      exact ((equiv6 hv0).injective (Subtype.ext hij)) ▸ hj
    · have : (equiv6 hv0 i).1 ∈ T1.image (fun j => (equiv6 hv0 j).1) := h_er.symm ▸ Finset.mem_image_of_mem _ hi
      rcases Finset.mem_image.mp this with ⟨j, hj, hij⟩
      exact ((equiv6 hv0).injective (Subtype.ext hij)) ▸ hj
  have hf_img : ∀ k : ℕ, ((Finset.univ : Finset (Fin 6)).powersetCard k).image f =
      (O0.powersetCard (k + 1)).filter (fun S => v0 ∈ S) := by
    intro k; ext S
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨T, ⟨_, hTk⟩, rfl⟩
      have hnot : v0 ∉ T.image (fun i => (equiv6 hv0 i).1) := by
        intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
        exact (Finset.mem_erase.mp (equiv6 hv0 i).2).1 hi
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv0
        · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
          exact Finset.mem_of_mem_erase (equiv6 hv0 i).2
      · rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective _ (fun a b h => (equiv6 hv0).injective (Subtype.ext h)), hTk]
    · rintro ⟨⟨hSO, hSk⟩, hv0S⟩
      let T : Finset (Fin 6) := Finset.univ.filter (fun i => (equiv6 hv0 i).1 ∈ S)
      have hT_img : T.image (fun i => (equiv6 hv0 i).1) = S.erase v0 := by
        ext x
        simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨(Finset.mem_erase.mp (equiv6 hv0 i).2).1, hi⟩
        · rintro ⟨hne, hxS⟩
          refine ⟨(equiv6 hv0).symm ⟨x, Finset.mem_erase.mpr ⟨hne, hSO hxS⟩⟩, ?_, ?_⟩
          · simpa using hxS
          · simp
      refine ⟨T, ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [← Finset.card_image_of_injective T (fun a b h => (equiv6 hv0).injective (Subtype.ext h)),
            hT_img, Finset.card_erase_of_mem hv0S, hSk]; omega
      · simp only [f, hT_img, Finset.insert_erase hv0S]
  have h1 : ∀ M ∈ matchings6,
      mixedPot O0 (familyA hv0 M) (F ∩ cliqueEdges O0) (cliqueEdges S0) ∅ =
      (∑ Q ∈ (O0.erase v0).powersetCard 5, 2 ^ (cliqueEdges Q ∩ R_O).card) +
      (∑ Q ∈ familyK5v0 hv0 M, 2 ^ (cliqueEdges Q ∩ R_O).card) +
      16 * (∑ A ∈ familyA hv0 M, 2 ^ (cliqueEdges A ∩ R_O).card) := by
    intro M hM
    unfold mixedPot
    rw [surviving_K5_split hv0 hM, Finset.sum_union (disjoint_K5_split hv0)]
    have hA_filt : (familyA hv0 M).filter (fun A => alive (cliqueEdges S0) ∅ A) = familyA hv0 M := by
      rw [Finset.filter_eq_self]
      intro A hA; exact alive_empty_of_subset_O0 (Finset.mem_powersetCard.mp (familyA_subset hv0 hA)).1
    rw [hA_filt]
    have hK1 : ∑ Q ∈ (O0.erase v0).powersetCard 5, 2 ^ (cliqueEdges Q \ ((F ∩ cliqueEdges O0) \ pairEdges ∅)).card =
        ∑ Q ∈ (O0.erase v0).powersetCard 5, 2 ^ (cliqueEdges Q ∩ R_O).card :=
      Finset.sum_congr rfl (fun Q hQ => by
        rw [cliqueEdges_sdiff_FO ((Finset.mem_powersetCard.mp hQ).1.trans (Finset.erase_subset _ _))])
    have hK2 : ∑ Q ∈ familyK5v0 hv0 M, 2 ^ (cliqueEdges Q \ ((F ∩ cliqueEdges O0) \ pairEdges ∅)).card =
        ∑ Q ∈ familyK5v0 hv0 M, 2 ^ (cliqueEdges Q ∩ R_O).card := by
      refine Finset.sum_congr rfl (fun Q hQ => ?_)
      have hQO : Q ⊆ O0 := by
        have hmem : Q ∈ ((Finset.univ : Finset (Fin 6)).powersetCard 4).image f := by
          simp only [familyK5v0, Finset.mem_image, Finset.mem_filter] at hQ ⊢
          rcases hQ with ⟨K, ⟨hK4, _⟩, rfl⟩; exact ⟨K, hK4, rfl⟩
        rw [hf_img 4] at hmem
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem).1).1
      rw [cliqueEdges_sdiff_FO hQO]
    have hA2 : ∑ A ∈ familyA hv0 M, 2 ^ (cliqueEdges A \ ((F ∩ cliqueEdges O0) \ pairEdges ∅)).card =
        ∑ A ∈ familyA hv0 M, 2 ^ (cliqueEdges A ∩ R_O).card :=
      Finset.sum_congr rfl (fun A hA => by
        rw [cliqueEdges_sdiff_FO (Finset.mem_powersetCard.mp (familyA_subset hv0 hA)).1])
    rw [hK1, hK2, hA2]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, card_matchings6, smul_eq_mul, ← Finset.mul_sum]
  have hswapK : ∑ M ∈ matchings6, ∑ Q ∈ familyK5v0 hv0 M, 2 ^ (cliqueEdges Q ∩ R_O).card =
      3 * ∑ Q ∈ (O0.powersetCard 5).filter (fun Q => v0 ∈ Q), 2 ^ (cliqueEdges Q ∩ R_O).card := by
    rw [← hf_img 4, Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
    have hM : ∀ M ∈ matchings6, ∑ Q ∈ familyK5v0 hv0 M, 2 ^ (cliqueEdges Q ∩ R_O).card =
        ∑ K ∈ ((Finset.univ : Finset (Fin 6)).powersetCard 4).filter (fun K => m6NoSub3 M K = true),
          2 ^ (cliqueEdges (f K) ∩ R_O).card := by
      intro M _; unfold familyK5v0; rw [Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
    rw [Finset.sum_congr rfl hM]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun K hK => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, matchings6_card4_noSub3_count K hK, smul_eq_mul]
  have hswapA : ∑ M ∈ matchings6, ∑ A ∈ familyA hv0 M, 2 ^ (cliqueEdges A ∩ R_O).card =
      6 * ∑ A ∈ (O0.powersetCard 4).filter (fun A => v0 ∈ A), 2 ^ (cliqueEdges A ∩ R_O).card := by
    rw [← hf_img 3, Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
    have hM : ∀ M ∈ matchings6, ∑ A ∈ familyA hv0 M, 2 ^ (cliqueEdges A ∩ R_O).card =
        ∑ T ∈ ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun T => m6Avoids M T = true),
          2 ^ (cliqueEdges (f T) ∩ R_O).card := by
      intro M _; unfold familyA; rw [Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
    rw [Finset.sum_congr rfl hM]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, matchings6_card3_count T hT, smul_eq_mul]
  rw [hswapK, hswapA]
  ring

lemma exists_matching_boardSafe {v0 : V} (hv0 : v0 ∈ O0) {F : Finset E}
    (hcross : ∀ s ∈ S0, ∀ v ∈ O0.erase v0, s(s, v) ∈ F)
    (hbound :
      let R_O := (K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0
      15 * (∑ Q ∈ (O0.erase v0).powersetCard 5, 2 ^ (cliqueEdges Q ∩ R_O).card) +
      3 * (∑ Q ∈ (O0.powersetCard 5).filter (fun Q => v0 ∈ Q), 2 ^ (cliqueEdges Q ∩ R_O).card) +
      96 * (∑ A ∈ (O0.powersetCard 4).filter (fun A => v0 ∈ A), 2 ^ (cliqueEdges A ∩ R_O).card) < 15360) :
    boardSafe S0 false F (cliqueEdges S0) := by
  have hsum : ∑ M ∈ matchings6, mixedPot O0 (familyA hv0 M) (F ∩ cliqueEdges O0) (cliqueEdges S0) ∅ <
      ∑ _M ∈ matchings6, (1024 : ℕ) := by
    rw [sum_mixedPot_matchings6 hv0, Finset.sum_const, card_matchings6, smul_eq_mul]
    exact hbound
  rcases Finset.exists_lt_of_sum_lt hsum with ⟨M, hM, hlt⟩
  refine ⟨Finset.Subset.rfl, ?_⟩
  rw [univ_sdiff_S0]
  exact ⟨liftM6 hv0 M, ∅, familyA hv0 M, familyA_subset hv0, liftM6_validPairing hv0 hcross hM,
    ⟨by simp, by simp⟩, familyA_covers_any_B hv0 hM, hlt, by simp⟩

/-! ### Subset-expansion identity and exact weights -/

def edgeVerts (T : Finset E) : Finset V :=
  O0.filter (fun v => ∃ e ∈ T, v ∈ e)

lemma subset_cliqueEdges_iff_edgeVerts {T : Finset E} (hT : T ⊆ cliqueEdges O0)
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

lemma card_powersetCard_superset_le {U W : Finset V} (hWU : W ⊆ U) (k : ℕ) (hk : W.card ≤ k) :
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

lemma card_powersetCard_superset_gt {U W : Finset V} (k : ℕ) (hk : k < W.card) :
    ((U.powersetCard k).filter (fun Q => W ⊆ Q)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro Q hQ hWQ
  have := Finset.card_le_card hWQ
  rw [(Finset.mem_powersetCard.mp hQ).2] at this
  omega

def wf : Bool → ℕ → ℕ
  | true, 0 => 1965
  | true, 1 => 990
  | true, 2 => 402
  | true, 3 => 105
  | true, 4 => 3
  | true, _ => 0
  | false, 0 => 2055
  | false, 1 => 1065
  | false, 2 => 462
  | false, 3 => 150
  | false, 4 => 33
  | false, 5 => 15
  | false, _ => 0

lemma wf_anti {b : Bool} {k1 k2 : ℕ} (h : k1 ≤ k2) : wf b k2 ≤ wf b k1 := by
  cases b
  · rcases k1 with _ | _ | _ | _ | _ | _ | k1' <;> rcases k2 with _ | _ | _ | _ | _ | _ | k2' <;> simp_all [wf] <;> omega
  · rcases k1 with _ | _ | _ | _ | _ | k1' <;> rcases k2 with _ | _ | _ | _ | _ | k2' <;> simp_all [wf] <;> omega

lemma avg_eq_sum_wf {v0 : V} (hv0 : v0 ∈ O0) {R_O : Finset E} (hRO : R_O ⊆ cliqueEdges O0) :
    15 * (∑ Q ∈ (O0.erase v0).powersetCard 5, 2 ^ (cliqueEdges Q ∩ R_O).card) +
    3 * (∑ Q ∈ (O0.powersetCard 5).filter (fun Q => v0 ∈ Q), 2 ^ (cliqueEdges Q ∩ R_O).card) +
    96 * (∑ A ∈ (O0.powersetCard 4).filter (fun A => v0 ∈ A), 2 ^ (cliqueEdges A ∩ R_O).card) =
    ∑ T ∈ R_O.powerset, wf (decide (v0 ∈ edgeVerts T)) ((edgeVerts T).erase v0).card := by
  have hexp : ∀ (𝒮 : Finset (Finset V)), (∀ Q ∈ 𝒮, Q ⊆ O0) →
      ∑ Q ∈ 𝒮, 2 ^ (cliqueEdges Q ∩ R_O).card =
      ∑ T ∈ R_O.powerset, (𝒮.filter (fun Q => edgeVerts T ⊆ Q)).card := by
    intro 𝒮 h𝒮
    have h1 : ∀ Q ∈ 𝒮, 2 ^ (cliqueEdges Q ∩ R_O).card =
        ∑ T ∈ R_O.powerset, if edgeVerts T ⊆ Q then 1 else 0 := by
      intro Q hQ
      have hfilt : R_O.powerset.filter (fun T => edgeVerts T ⊆ Q) = (cliqueEdges Q ∩ R_O).powerset := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
        exact ⟨fun ⟨hTR, hVQ⟩ => ⟨(subset_cliqueEdges_iff_edgeVerts (hTR.trans hRO) (h𝒮 Q hQ)).mpr hVQ, hTR⟩,
               fun ⟨hTQ, hTR⟩ => ⟨hTR, (subset_cliqueEdges_iff_edgeVerts (hTR.trans hRO) (h𝒮 Q hQ)).mp hTQ⟩⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powerset]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one])
  rw [hexp _ (fun Q hQ => (Finset.mem_powersetCard.mp hQ).1.trans (Finset.erase_subset _ _)),
      hexp _ (fun Q hQ => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).1),
      hexp _ (fun A hA => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  set W := edgeVerts T
  have hWO : W ⊆ O0 := Finset.filter_subset _ _
  have hWeO : W.erase v0 ⊆ O0.erase v0 := Finset.erase_subset_erase _ hWO
  have hcard_O0e : (O0.erase v0).card = 6 := card_O0_erase hv0
  have hWe_le6 : (W.erase v0).card ≤ 6 := (Finset.card_le_card hWeO).trans hcard_O0e.le
  have hfilt_ins : ∀ k, (((O0.powersetCard k).filter (fun S => v0 ∈ S)).filter (fun S => W ⊆ S)).card =
      ((O0.powersetCard k).filter (fun S => insert v0 W ⊆ S)).card := by
    intro k; congr 1; ext S; simp only [Finset.mem_filter, Finset.insert_subset_iff]; tauto
  have hinsO : insert v0 W ⊆ O0 := Finset.insert_subset hv0 hWO
  have hins_eq : insert v0 W = insert v0 (W.erase v0) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_erase]; by_cases hx : x = v0 <;> simp [hx]
  have hins_card : (insert v0 W).card = (W.erase v0).card + 1 := by
    rw [hins_eq, Finset.card_insert_of_notMem (Finset.notMem_erase v0 W)]
  rw [hfilt_ins 5, hfilt_ins 4]
  by_cases hv0W : v0 ∈ W
  · have hK0 : (((O0.erase v0).powersetCard 5).filter (fun Q => W ⊆ Q)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro Q hQ hWQ
      exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hQ).1 (hWQ hv0W))).1 rfl
    rw [hK0, mul_zero, zero_add]
    rw [decide_eq_true_eq.mpr hv0W]
    rcases (by omega : (W.erase v0).card = 0 ∨ (W.erase v0).card = 1 ∨ (W.erase v0).card = 2 ∨
        (W.erase v0).card = 3 ∨ (W.erase v0).card = 4 ∨ (W.erase v0).card = 5 ∨
        (W.erase v0).card = 6) with h | h | h | h | h | h | h
    · rw [h, card_powersetCard_superset_le hinsO 5 (by omega), card_powersetCard_superset_le hinsO 4 (by omega),
          card_O0, hins_card, h]; decide
    · rw [h, card_powersetCard_superset_le hinsO 5 (by omega), card_powersetCard_superset_le hinsO 4 (by omega),
          card_O0, hins_card, h]; decide
    · rw [h, card_powersetCard_superset_le hinsO 5 (by omega), card_powersetCard_superset_le hinsO 4 (by omega),
          card_O0, hins_card, h]; decide
    · rw [h, card_powersetCard_superset_le hinsO 5 (by omega), card_powersetCard_superset_le hinsO 4 (by omega),
          card_O0, hins_card, h]; decide
    · rw [h, card_powersetCard_superset_le hinsO 5 (by omega), card_powersetCard_superset_gt 4 (by omega),
          card_O0, hins_card, h]; decide
    · rw [h, card_powersetCard_superset_gt 5 (by omega), card_powersetCard_superset_gt 4 (by omega)]; decide
    · rw [h, card_powersetCard_superset_gt 5 (by omega), card_powersetCard_superset_gt 4 (by omega)]; decide
  · have hWeq : W.erase v0 = W := Finset.erase_eq_of_notMem hv0W
    have hWcard : W.card = (W.erase v0).card := congrArg Finset.card hWeq.symm
    have hWOe : W ⊆ O0.erase v0 := hWeq ▸ hWeO
    rw [decide_eq_false hv0W]
    rcases (by omega : (W.erase v0).card = 0 ∨ (W.erase v0).card = 1 ∨ (W.erase v0).card = 2 ∨
        (W.erase v0).card = 3 ∨ (W.erase v0).card = 4 ∨ (W.erase v0).card = 5 ∨
        (W.erase v0).card = 6) with h | h | h | h | h | h | h
    · rw [card_powersetCard_superset_le hWOe 5 (by omega), card_powersetCard_superset_le hinsO 5 (by omega),
          card_powersetCard_superset_le hinsO 4 (by omega), hcard_O0e, card_O0, hins_card, hWcard, h]; decide
    · rw [card_powersetCard_superset_le hWOe 5 (by omega), card_powersetCard_superset_le hinsO 5 (by omega),
          card_powersetCard_superset_le hinsO 4 (by omega), hcard_O0e, card_O0, hins_card, hWcard, h]; decide
    · rw [card_powersetCard_superset_le hWOe 5 (by omega), card_powersetCard_superset_le hinsO 5 (by omega),
          card_powersetCard_superset_le hinsO 4 (by omega), hcard_O0e, card_O0, hins_card, hWcard, h]; decide
    · rw [card_powersetCard_superset_le hWOe 5 (by omega), card_powersetCard_superset_le hinsO 5 (by omega),
          card_powersetCard_superset_le hinsO 4 (by omega), hcard_O0e, card_O0, hins_card, hWcard, h]; decide
    · rw [card_powersetCard_superset_le hWOe 5 (by omega), card_powersetCard_superset_le hinsO 5 (by omega),
          card_powersetCard_superset_gt 4 (by omega), hcard_O0e, card_O0, hins_card, hWcard, h]; decide
    · rw [card_powersetCard_superset_le hWOe 5 (by omega), card_powersetCard_superset_gt 5 (by omega),
          card_powersetCard_superset_gt 4 (by omega), hcard_O0e, hWcard, h]; decide
    · rw [card_powersetCard_superset_gt 5 (by omega), card_powersetCard_superset_gt 5 (by omega),
          card_powersetCard_superset_gt 4 (by omega), h]; decide

/-! ### Exact inner-sum formula over `N0.powerset` -/

def innerSum (d0 w m : ℕ) : ℕ :=
  wf false w +
  ∑ s ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (d0 - m + 1),
    if s + t = 0 then 0 else m.choose s * (d0 - m).choose t * wf true (w + t)

lemma innerSum_mono_m_fin : ∀ d0 w m1 m2 : Fin 7, m1.1 ≤ m2.1 → m2.1 ≤ d0.1 → m2.1 ≤ w.1 →
    innerSum d0.1 w.1 m1.1 ≤ innerSum d0.1 w.1 m2.1 := by
  decide

lemma innerSum_mono_m : ∀ d0 ≤ 6, ∀ w ≤ 6, ∀ m1 ≤ 6, ∀ m2 ≤ 6, m1 ≤ m2 → m2 ≤ d0 → m2 ≤ w →
    innerSum d0 w m1 ≤ innerSum d0 w m2 := by
  intro d0 hd0 w hw m1 hm1 m2 hm2 h12 h2d h2w
  exact innerSum_mono_m_fin ⟨d0, by omega⟩ ⟨w, by omega⟩ ⟨m1, by omega⟩ ⟨m2, by omega⟩ h12 h2d h2w

lemma innerSum_anti_w_fin : ∀ d0 w1 w2 : Fin 7, w1.1 ≤ w2.1 →
    innerSum d0.1 w2.1 (min d0.1 w2.1) ≤ innerSum d0.1 w1.1 (min d0.1 w1.1) := by
  decide

lemma innerSum_anti_w : ∀ d0 ≤ 6, ∀ w1 ≤ 6, ∀ w2 ≤ 6, w1 ≤ w2 →
    innerSum d0 w2 (min d0 w2) ≤ innerSum d0 w1 (min d0 w1) := by
  intro d0 hd0 w1 hw1 w2 hw2 h12
  exact innerSum_anti_w_fin ⟨d0, by omega⟩ ⟨w1, by omega⟩ ⟨w2, by omega⟩ h12

lemma sum_N0_powerset_eq_innerSum (N0 W1 : Finset V) :
    ∑ X ∈ N0.powerset, wf (decide X.Nonempty) (X ∪ W1).card =
      innerSum N0.card W1.card (N0 ∩ W1).card := by
  set M := N0 ∩ W1
  set D := N0 \ W1
  have hdisj : Disjoint M D := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
  have hunion : M ∪ D = N0 := by ext x; simp only [M, D, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hD_card : D.card = N0.card - M.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]; omega
  have hpow : N0.powerset = (M.powerset ×ˢ D.powerset).image (fun p => p.1 ∪ p.2) := by
    ext X
    simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hX
      refine ⟨X ∩ M, X ∩ D, ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
      rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hX]
    · rintro ⟨A, B, ⟨hA, hB⟩, rfl⟩
      exact Finset.union_subset (hA.trans Finset.inter_subset_left) (hB.trans Finset.sdiff_subset)
  have hinj : ∀ p1 ∈ M.powerset ×ˢ D.powerset, ∀ p2 ∈ M.powerset ×ˢ D.powerset,
      p1.1 ∪ p1.2 = p2.1 ∪ p2.2 → p1 = p2 := by
    rintro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 hEq
    simp only [Finset.mem_product, Finset.mem_powerset] at h1 h2
    have hA : A1 = A2 := by
      have := congrArg (fun S => S ∩ M) hEq
      have hd1 : Disjoint B1 M := Disjoint.mono_left h1.2 hdisj.symm
      have hd2 : Disjoint B2 M := Disjoint.mono_left h2.2 hdisj.symm
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1.1,
             Finset.inter_eq_left.mpr h2.1, Finset.disjoint_iff_inter_eq_empty.mp hd1, Finset.disjoint_iff_inter_eq_empty.mp hd2] using this
    have hB : B1 = B2 := by
      have := congrArg (fun S => S ∩ D) hEq
      have hd1 : Disjoint A1 D := Disjoint.mono_left h1.1 hdisj
      have hd2 : Disjoint A2 D := Disjoint.mono_left h2.1 hdisj
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1.2,
             Finset.inter_eq_left.mpr h2.2, Finset.disjoint_iff_inter_eq_empty.mp hd1, Finset.disjoint_iff_inter_eq_empty.mp hd2] using this
    exact Prod.ext hA hB
  rw [hpow, Finset.sum_image hinj, Finset.sum_product]
  -- Group A ∈ M.powerset by A.card = s and B ∈ D.powerset by B.card = t
  have hgroup : ∀ (U : Finset V) (g : ℕ → ℕ),
      ∑ X ∈ U.powerset, g X.card = ∑ k ∈ Finset.range (U.card + 1), U.card.choose k * g k := by
    intro U g
    rw [Finset.sum_powerset]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_const_nat (fun X hX => by rw [(Finset.mem_powersetCard.mp hX).2]),
        Finset.card_powersetCard]
  -- Rewrite each term in terms of A.card and B.card
  have hterm : ∀ A ∈ M.powerset, ∀ B ∈ D.powerset,
      wf (decide (A ∪ B).Nonempty) (A ∪ B ∪ W1).card =
        (if A.card + B.card = 0 then wf false W1.card else wf true (W1.card + B.card)) := by
    intro A hA B hB
    rw [Finset.mem_powerset] at hA hB
    have hAW : A ⊆ W1 := hA.trans Finset.inter_subset_right
    have hBW : Disjoint B W1 := Disjoint.mono_left hB Finset.sdiff_disjoint
    have hU : A ∪ B ∪ W1 = W1 ∪ B := by
      ext x; simp only [Finset.mem_union]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl (hAW h); exact Or.inr h; exact Or.inl h,
             fun h => by rcases h with h | h; exact Or.inr h; exact Or.inl (Or.inr h)⟩
    have hcardU : (A ∪ B ∪ W1).card = W1.card + B.card := by
      rw [hU, Finset.card_union_of_disjoint hBW.symm]
    rw [hcardU]
    by_cases h0 : A.card + B.card = 0
    · simp only [h0, ↓reduceIte]
      have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
      have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hA0 hB0; simp
    · simp only [h0, ↓reduceIte]
      have hne : (A ∪ B).Nonempty := by
        rw [← Finset.card_pos]
        have hdAB : Disjoint A B := Disjoint.mono hA hB hdisj
        rw [Finset.card_union_of_disjoint hdAB]; omega
      rw [decide_eq_true hne]
  trans (∑ A ∈ M.powerset, ∑ B ∈ D.powerset,
      if A.card + B.card = 0 then wf false W1.card else wf true (W1.card + B.card))
  · refine Finset.sum_congr rfl (fun A hA => Finset.sum_congr rfl (fun B hB => hterm A hA B hB))
  rw [hgroup M (fun s => ∑ B ∈ D.powerset, if s + B.card = 0 then wf false W1.card else wf true (W1.card + B.card))]
  have hinner_rw : ∑ s ∈ Finset.range (M.card + 1), M.card.choose s * ∑ B ∈ D.powerset, (if s + B.card = 0 then wf false W1.card else wf true (W1.card + B.card)) =
      ∑ s ∈ Finset.range (M.card + 1), M.card.choose s * ∑ t ∈ Finset.range (D.card + 1), D.card.choose t * (if s + t = 0 then wf false W1.card else wf true (W1.card + t)) :=
    Finset.sum_congr rfl (fun s _ => congrArg (M.card.choose s * ·) (hgroup D (fun t => if s + t = 0 then wf false W1.card else wf true (W1.card + t))))
  rw [hinner_rw]
  unfold innerSum
  rw [← hD_card]
  -- Split off the (s=0, t=0) term!
  have hsplit : ∀ s ∈ Finset.range (M.card + 1),
      M.card.choose s * (∑ t ∈ Finset.range (D.card + 1),
        D.card.choose t * if s + t = 0 then wf false W1.card else wf true (W1.card + t)) =
      (if s = 0 then wf false W1.card else 0) +
      ∑ t ∈ Finset.range (D.card + 1),
        if s + t = 0 then 0 else M.card.choose s * D.card.choose t * wf true (W1.card + t) := by
    intro s _
    rw [Finset.mul_sum]
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp [Nat.choose_zero_right, add_comm]
    · simp only [hs, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have hst : s + t ≠ 0 := by omega
      simp only [hst, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have h0term : ∑ s ∈ Finset.range (M.card + 1), (if s = 0 then wf false W1.card else 0) = wf false W1.card := by
    rw [Finset.sum_ite_eq' (Finset.range (M.card + 1)) 0 (fun _ => wf false W1.card)]
    simp
  rw [h0term, hD_card]

/-! ### Edge-vertex cardinality helper lemmas and triangle bound -/

lemma card_cliqueEdges_le (S : Finset V) : (cliqueEdges S).card ≤ S.card.choose 2 := by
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

lemma edgeVerts_union (T0 T1 : Finset E) : edgeVerts (T0 ∪ T1) = edgeVerts T0 ∪ edgeVerts T1 := by
  ext v
  simp only [edgeVerts, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hv, e, he | he, hve⟩
    · exact Or.inl ⟨hv, e, he, hve⟩
    · exact Or.inr ⟨hv, e, he, hve⟩
  · rintro (⟨hv, e, he, hve⟩ | ⟨hv, e, he, hve⟩)
    · exact ⟨hv, e, Or.inl he, hve⟩
    · exact ⟨hv, e, Or.inr he, hve⟩

lemma card_edgeVerts_ge_of_card {T : Finset E} (hT : T ⊆ cliqueEdges O0) :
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

lemma card_triangles_le_four {R1 : Finset E} (hR1 : R1 ⊆ cliqueEdges O0) (hcard : R1.card ≤ 7) :
    ((R1.powersetCard 3).filter (fun T => (edgeVerts T).card ≤ 3)).card ≤ 4 := by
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
    have hsub1 : edgeVerts (T1 ∩ T2) ⊆ edgeVerts T1 := by
      intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvO, e, he, hve⟩
      exact Finset.mem_filter.mpr ⟨hvO, e, (Finset.mem_inter.mp he).1, hve⟩
    have hsub2 : edgeVerts (T1 ∩ T2) ⊆ edgeVerts T2 := by
      intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvO, e, he, hve⟩
      exact Finset.mem_filter.mpr ⟨hvO, e, (Finset.mem_inter.mp he).2, hve⟩
    have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [(hT_eq T1 h1).1]; exact hge3)
    have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [(hT_eq T2 h2).1]; exact hge3)
    exact hne ((hT_eq T1 h1).2.trans (by rw [← heq1, heq2, ← (hT_eq T2 h2).2]))
  by_contra hgt4; push Not at hgt4
  rcases Finset.exists_subset_card_eq hgt4 with ⟨𝒯5, h𝒯5sub, h𝒯5card⟩
  have hinc : ∑ e ∈ R1, (𝒯5.filter (fun T => e ∈ T)).card = 15 := by
    have : ∑ e ∈ R1, (𝒯5.filter (fun T => e ∈ T)).card = ∑ T ∈ 𝒯5, T.card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun T hT => ?_)
      have hTR : T ⊆ R1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (h𝒯5sub hT)).1).1
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTR,
          Finset.sum_const, smul_eq_mul, mul_one]
    rw [this]
    have h3 : ∀ T ∈ 𝒯5, T.card = 3 := fun T hT =>
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (h𝒯5sub hT)).1).2
    rw [Finset.sum_congr rfl h3, Finset.sum_const, h𝒯5card, smul_eq_mul]
  have hex3 : ∃ e0 ∈ R1, 3 ≤ (𝒯5.filter (fun T => e0 ∈ T)).card := by
    by_contra hall; push Not at hall
    have hle : ∑ e ∈ R1, (𝒯5.filter (fun T => e ∈ T)).card ≤ ∑ _e ∈ R1, 2 :=
      Finset.sum_le_sum (fun e he => Nat.le_of_lt_succ (hall e he))
    rw [hinc, Finset.sum_const, smul_eq_mul] at hle
    omega
  rcases hex3 with ⟨e0, he0R, hge3⟩
  rcases Finset.exists_subset_card_eq hge3 with ⟨𝒯3, h𝒯3sub, h𝒯3card⟩
  have hU_sub : 𝒯3.biUnion id ⊆ R1 := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨T, hT, heT⟩
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (h𝒯5sub (Finset.mem_filter.mp (h𝒯3sub hT)).1)).1).1 heT
  have hdisj_er : (𝒯3 : Set (Finset E)).PairwiseDisjoint (fun T => T.erase e0) := by
    intro T1 h1 T2 h2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hT1 := h𝒯5sub (Finset.mem_filter.mp (h𝒯3sub h1)).1
    have hT2 := h𝒯5sub (Finset.mem_filter.mp (h𝒯3sub h2)).1
    have he0_1 := (Finset.mem_filter.mp (h𝒯3sub h1)).2
    have he0_2 := (Finset.mem_filter.mp (h𝒯3sub h2)).2
    have hpair : ({e0, e} : Finset E) ⊆ T1 ∩ T2 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨he0_1, he0_2⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase he1, Finset.mem_of_mem_erase he2⟩
    have h2le : 2 ≤ (T1 ∩ T2).card := by
      rw [← Finset.card_pair (Finset.mem_erase.mp he1).1.symm]
      exact Finset.card_le_card hpair
    have := hinter_le1 T1 hT1 T2 hT2 hne
    omega
  have hU_card : (𝒯3.biUnion id).card = 7 := by
    have hU_eq : 𝒯3.biUnion id = insert e0 (𝒯3.biUnion (fun T => T.erase e0)) := by
      ext e
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨T, hT, heT⟩
        by_cases h : e = e0
        · exact Or.inl h
        · exact Or.inr ⟨T, hT, h, heT⟩
      · rintro (rfl | ⟨T, hT, _, heT⟩)
        · rcases Finset.card_pos.mp (by omega : 0 < 𝒯3.card) with ⟨T, hT⟩
          exact ⟨T, hT, (Finset.mem_filter.mp (h𝒯3sub hT)).2⟩
        · exact ⟨T, hT, heT⟩
    rw [hU_eq, Finset.card_insert_of_notMem (by simp [Finset.mem_biUnion]),
        Finset.card_biUnion hdisj_er]
    have h2 : ∀ T ∈ 𝒯3, (T.erase e0).card = 2 := by
      intro T hT
      have hT3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (h𝒯5sub (Finset.mem_filter.mp (h𝒯3sub hT)).1)).1).2
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp (h𝒯3sub hT)).2, hT3]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, h𝒯3card, smul_eq_mul]
  have hR1_eq : R1 = 𝒯3.biUnion id := (Finset.eq_of_subset_of_card_le hU_sub (by omega)).symm
  have hex4 : ∃ T4 ∈ 𝒯5, T4 ∉ 𝒯3 := by
    by_contra hall; push Not at hall
    have : 𝒯5.card ≤ 𝒯3.card := Finset.card_le_card hall
    omega
  rcases hex4 with ⟨T4, hT4_5, hT4_not3⟩
  rcases mem_cliqueEdges_iff.mp (hR1 he0R) with ⟨u, huO, v, hvO, huv, he0_eq⟩
  have he0_not_T4 : e0 ∉ T4 := by
    intro he04
    have hT4c := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (h𝒯5sub hT4_5)).1).2
    have hpos : 0 < (T4.erase e0).card := by rw [Finset.card_erase_of_mem he04, hT4c]; omega
    rcases Finset.card_pos.mp hpos with ⟨e1, he1⟩
    have he1R : e1 ∈ 𝒯3.biUnion id := hR1_eq ▸ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (h𝒯5sub hT4_5)).1).1 (Finset.mem_of_mem_erase he1)
    rcases Finset.mem_biUnion.mp he1R with ⟨T, hT3, he1T⟩
    have hne : T4 ≠ T := fun h => hT4_not3 (h ▸ hT3)
    have hpair : ({e0, e1} : Finset E) ⊆ T4 ∩ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨he04, (Finset.mem_filter.mp (h𝒯3sub hT3)).2⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase he1, he1T⟩
    have h2le : 2 ≤ (T4 ∩ T).card := by
      rw [← Finset.card_pair (Finset.mem_erase.mp he1).1.symm]
      exact Finset.card_le_card hpair
    have := hinter_le1 T4 (h𝒯5sub hT4_5) T (h𝒯5sub (Finset.mem_filter.mp (h𝒯3sub hT3)).1) hne
    omega
  have hT4_card_ge4 : 4 ≤ (edgeVerts T4).card := by
    have hhit : ∀ T ∈ 𝒯3, ∃ e ∈ T4, e ∈ T.erase e0 := by
      have hle1 : ∀ T ∈ 𝒯3, (T4 ∩ T.erase e0).card ≤ 1 := by
        intro T hT3
        have hne : T4 ≠ T := fun h => hT4_not3 (h ▸ hT3)
        exact (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl (Finset.erase_subset _ _))).trans
          (hinter_le1 T4 (h𝒯5sub hT4_5) T (h𝒯5sub (Finset.mem_filter.mp (h𝒯3sub hT3)).1) hne)
      have hsum3 : ∑ T ∈ 𝒯3, (T4 ∩ T.erase e0).card = 3 := by
        rw [← Finset.card_biUnion]
        · have heq : 𝒯3.biUnion (fun T => T4 ∩ T.erase e0) = T4 := by
            ext e
            simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_erase]
            constructor
            · rintro ⟨_, _, he4, _, _⟩; exact he4
            · intro he4
              have heR : e ∈ 𝒯3.biUnion id := hR1_eq ▸ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (h𝒯5sub hT4_5)).1).1 he4
              rcases Finset.mem_biUnion.mp heR with ⟨T, hT3, heT⟩
              exact ⟨T, hT3, he4, fun h => he0_not_T4 (h ▸ he4), heT⟩
          rw [heq]
          exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (h𝒯5sub hT4_5)).1).2
        · intro T1 h1 T2 h2 hne
          exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj_er h1 h2 hne)
      intro T hT3
      have hpos : 0 < (T4 ∩ T.erase e0).card := by
        by_contra h0; push Not at h0
        have h0' : (T4 ∩ T.erase e0).card = 0 := Nat.eq_zero_of_le_zero h0
        have hrest : ∑ T' ∈ 𝒯3.erase T, (T4 ∩ T'.erase e0).card ≤ 2 := by
          calc ∑ T' ∈ 𝒯3.erase T, (T4 ∩ T'.erase e0).card
              ≤ ∑ _T' ∈ 𝒯3.erase T, 1 := Finset.sum_le_sum (fun T' hT' => hle1 T' (Finset.mem_of_mem_erase hT'))
            _ = (𝒯3.erase T).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ = 2 := by rw [Finset.card_erase_of_mem hT3, h𝒯3card]
        have := Finset.add_sum_erase 𝒯3 (fun T' => (T4 ∩ T'.erase e0).card) hT3
        omega
      rcases Finset.card_pos.mp hpos with ⟨e, he⟩
      exact ⟨e, (Finset.mem_inter.mp he).1, (Finset.mem_inter.mp he).2⟩
    have hT_verts : ∀ T ∈ 𝒯3, ∃ x ∈ edgeVerts T4, x ∉ ({u, v} : Finset V) ∧ edgeVerts T = {u, v, x} := by
      intro T hT3
      rcases hhit T hT3 with ⟨e, he4, heT⟩
      have hT_in := h𝒯5sub (Finset.mem_filter.mp (h𝒯3sub hT3)).1
      have heT_mem : e ∈ T := Finset.mem_of_mem_erase heT
      have hTeq := hT_eq T hT_in
      have hu_in : u ∈ edgeVerts T := Finset.mem_filter.mpr ⟨huO, e0, (Finset.mem_filter.mp (h𝒯3sub hT3)).2, he0_eq ▸ Sym2.mem_mk_left u v⟩
      have hv_in : v ∈ edgeVerts T := Finset.mem_filter.mpr ⟨hvO, e0, (Finset.mem_filter.mp (h𝒯3sub hT3)).2, he0_eq ▸ Sym2.mem_mk_right u v⟩
      rcases mem_cliqueEdges_iff.mp (hR1 ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT_in).1).1 heT_mem))
        with ⟨a, haO, b, hbO, hab, rfl⟩
      have haT : a ∈ edgeVerts T := Finset.mem_filter.mpr ⟨haO, s(a, b), heT_mem, Sym2.mem_mk_left a b⟩
      have hbT : b ∈ edgeVerts T := Finset.mem_filter.mpr ⟨hbO, s(a, b), heT_mem, Sym2.mem_mk_right a b⟩
      have hne_e0 : s(a, b) ≠ s(u, v) := he0_eq ▸ (Finset.mem_erase.mp heT).1
      have hnot_both : ¬ (a ∈ ({u, v} : Finset V) ∧ b ∈ ({u, v} : Finset V)) := by
        rintro ⟨ha, hb⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact hne_e0 rfl
        · exact hne_e0 Sym2.eq_swap
        · exact hab rfl
      have hex_out : ∃ x ∈ edgeVerts T4, x ∉ ({u, v} : Finset V) ∧ x ∈ edgeVerts T := by
        by_cases ha : a ∈ ({u, v} : Finset V)
        · exact ⟨b, Finset.mem_filter.mpr ⟨hbO, s(a, b), he4, Sym2.mem_mk_right a b⟩, fun hb => hnot_both ⟨ha, hb⟩, hbT⟩
        · exact ⟨a, Finset.mem_filter.mpr ⟨haO, s(a, b), he4, Sym2.mem_mk_left a b⟩, ha, haT⟩
      rcases hex_out with ⟨x, hx4, hxnot, hxT⟩
      have hsub : ({u, v, x} : Finset V) ⊆ edgeVerts T := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have hcard3 : ({u, v, x} : Finset V).card = 3 := by
        have hux : u ≠ x := fun h => hxnot (by simp [h])
        have hvx : v ≠ x := fun h => hxnot (by simp [h])
        rw [Finset.card_insert_of_notMem (by simp [huv, hux]), Finset.card_pair hvx]
      exact ⟨x, hx4, hxnot, (Finset.eq_of_subset_of_card_le hsub (by rw [hTeq.1, hcard3])).symm⟩
    have h_uv_in : ((edgeVerts T4) ∩ {u, v}).Nonempty := by
      rcases Finset.card_pos.mp (by omega : 0 < 𝒯3.card) with ⟨T, hT3⟩
      rcases hhit T hT3 with ⟨e, he4, heT⟩
      rcases hT_verts T hT3 with ⟨x, _, _, hTv⟩
      have hT_in := h𝒯5sub (Finset.mem_filter.mp (h𝒯3sub hT3)).1
      rcases mem_cliqueEdges_iff.mp (hR1 ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT_in).1).1 (Finset.mem_of_mem_erase heT)))
        with ⟨a, haO, b, hbO, hab, rfl⟩
      have haT : a ∈ ({u, v, x} : Finset V) := hTv ▸ Finset.mem_filter.mpr ⟨haO, s(a, b), Finset.mem_of_mem_erase heT, Sym2.mem_mk_left a b⟩
      have hbT : b ∈ ({u, v, x} : Finset V) := hTv ▸ Finset.mem_filter.mpr ⟨hbO, s(a, b), Finset.mem_of_mem_erase heT, Sym2.mem_mk_right a b⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at haT hbT
      rcases haT with rfl | rfl | rfl
      · exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨haO, s(a, b), he4, Sym2.mem_mk_left a b⟩, by simp⟩⟩
      · exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨haO, s(a, b), he4, Sym2.mem_mk_left a b⟩, by simp⟩⟩
      · rcases hbT with rfl | rfl | rfl
        · exact ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hbO, s(a, b), he4, Sym2.mem_mk_right a b⟩, by simp⟩⟩
        · exact ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hbO, s(a, b), he4, Sym2.mem_mk_right a b⟩, by simp⟩⟩
        · exact absurd rfl hab
    have h_out_ge3 : 3 ≤ ((edgeVerts T4) \ {u, v}).card := by
      classical
      choose f hf using hT_verts
      let g : Finset E → V := fun T => if h : T ∈ 𝒯3 then f T h else u
      have hsub : 𝒯3.image g ⊆ (edgeVerts T4) \ {u, v} := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨T, hT3, rfl⟩
        simp only [g, hT3, ↓reduceDIte]
        exact Finset.mem_sdiff.mpr ⟨(hf T hT3).1, (hf T hT3).2.1⟩
      have hinj : Set.InjOn g 𝒯3 := by
        intro T1 h1 T2 h2 hEq
        have hEq' : f T1 (Finset.mem_coe.mp h1) = f T2 (Finset.mem_coe.mp h2) := by
          simpa [g, Finset.mem_coe.mp h1, Finset.mem_coe.mp h2] using hEq
        have hVeq : edgeVerts T1 = edgeVerts T2 := by
          rw [(hf T1 (Finset.mem_coe.mp h1)).2.2, (hf T2 (Finset.mem_coe.mp h2)).2.2, hEq']
        have h1' := hT_eq T1 (h𝒯5sub (Finset.mem_filter.mp (h𝒯3sub h1)).1)
        have h2' := hT_eq T2 (h𝒯5sub (Finset.mem_filter.mp (h𝒯3sub h2)).1)
        rw [h1'.2, h2'.2, hVeq]
      calc 3 = 𝒯3.card := h𝒯3card.symm
        _ = (𝒯3.image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((edgeVerts T4) \ {u, v}).card := Finset.card_le_card hsub
    have hsplit : (edgeVerts T4).card = ((edgeVerts T4) \ {u, v}).card + ((edgeVerts T4) ∩ {u, v}).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter (edgeVerts T4) {u, v}), Finset.sdiff_union_inter]
    have hpos_uv : 1 ≤ ((edgeVerts T4) ∩ {u, v}).card := Finset.card_pos.mpr h_uv_in
    omega
  have hle3_T4 := (Finset.mem_filter.mp (h𝒯5sub hT4_5)).2
  omega

lemma card_triangles_le_two {R1 : Finset E} (hR1 : R1 ⊆ cliqueEdges O0) (hcard : R1.card ≤ 5) :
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
    have hsub1 : edgeVerts (T1 ∩ T2) ⊆ edgeVerts T1 := by
      intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvO, e, he, hve⟩
      exact Finset.mem_filter.mpr ⟨hvO, e, (Finset.mem_inter.mp he).1, hve⟩
    have hsub2 : edgeVerts (T1 ∩ T2) ⊆ edgeVerts T2 := by
      intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvO, e, he, hve⟩
      exact Finset.mem_filter.mpr ⟨hvO, e, (Finset.mem_inter.mp he).2, hve⟩
    have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [(hT_eq T1 h1).1]; exact hge3)
    have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [(hT_eq T2 h2).1]; exact hge3)
    exact hne ((hT_eq T1 h1).2.trans (by rw [← heq1, heq2, ← (hT_eq T2 h2).2]))
  by_contra hgt2; push Not at hgt2
  rcases Finset.exists_subset_card_eq hgt2 with ⟨𝒯3, h𝒯3sub, h𝒯3card⟩
  -- Pick 3 distinct triangles T1, T2, T3; |T1 ∪ T2 ∪ T3| ≥ 3 + 2 + 1 = 6 > 5!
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

/-! ### Main algebraic bound via `innerSum` -/

lemma avg_bound_by_innerSum {v0 : V} (hv0 : v0 ∈ O0) {R_O : Finset E} (hRO : R_O ⊆ cliqueEdges O0)
    (hcases :
      (R_O.card = 6 ∧ (R_O.filter (fun e => v0 ∈ e)).card ≤ 5 ∧
        ((R_O.filter (fun e => v0 ∈ e)).card = 3 →
          ¬ (R_O.filter (fun e => v0 ∉ e) ⊆ cliqueEdges ((edgeVerts (R_O.filter (fun e => v0 ∈ e))).erase v0)))) ∨
      (R_O.card = 7 ∧ (R_O.filter (fun e => v0 ∈ e)).card ≤ 1)) :
    15 * (∑ Q ∈ (O0.erase v0).powersetCard 5, 2 ^ (cliqueEdges Q ∩ R_O).card) +
    3 * (∑ Q ∈ (O0.powersetCard 5).filter (fun Q => v0 ∈ Q), 2 ^ (cliqueEdges Q ∩ R_O).card) +
    96 * (∑ A ∈ (O0.powersetCard 4).filter (fun A => v0 ∈ A), 2 ^ (cliqueEdges A ∩ R_O).card) < 15360 := by
  rw [avg_eq_sum_wf hv0 hRO]
  set R0 := R_O.filter (fun e => v0 ∈ e)
  set R1 := R_O.filter (fun e => v0 ∉ e)
  have hdisj : Disjoint R0 R1 :=
    Finset.disjoint_left.mpr (fun e h0 h1 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2)
  have hunion : R0 ∪ R1 = R_O := Finset.filter_union_filter_not_eq _ _
  have hcard_sum : R0.card + R1.card = R_O.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  set N0 := (edgeVerts R0).erase v0
  have hN0_sub : N0 ⊆ O0.erase v0 := Finset.erase_subset_erase _ (Finset.filter_subset _ _)
  have hR0_bij : R0 = N0.image (fun u => s(v0, u)) := by
    ext e
    simp only [Finset.mem_image, N0, Finset.mem_erase, edgeVerts, Finset.mem_filter]
    constructor
    · intro he0
      have heO : e ∈ cliqueEdges O0 := hRO (Finset.mem_filter.mp he0).1
      have hv0e : v0 ∈ e := (Finset.mem_filter.mp he0).2
      rcases mem_cliqueEdges_iff.mp heO with ⟨a, ha, b, hb, hab, rfl⟩
      rcases Sym2.mem_iff.mp hv0e with rfl | rfl
      · exact ⟨b, ⟨hab.symm, hb, s(v0, b), he0, Sym2.mem_mk_right v0 b⟩, rfl⟩
      · exact ⟨a, ⟨hab, ha, s(a, v0), he0, Sym2.mem_mk_left a v0⟩, Sym2.eq_swap⟩
    · rintro ⟨u, ⟨hne, _, e', he'0, hue'⟩, rfl⟩
      have hv0e' := (Finset.mem_filter.mp he'0).2
      have hEq : e' = s(v0, u) := by
        induction e' using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hv0e' with rfl | rfl <;> rcases Sym2.mem_iff.mp hue' with rfl | rfl
          · exact absurd rfl hne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne
      exact hEq ▸ he'0
  have hN0_card : N0.card = R0.card := by
    conv_rhs => rw [hR0_bij]
    rw [Finset.card_image_of_injOn]
    intro u1 _ u2 _ hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hd0_le6 : N0.card ≤ 6 := (Finset.card_le_card hN0_sub).trans (card_O0_erase hv0).le
  -- Biject R_O.powerset with R1.powerset ×ˢ N0.powerset via (T1, X) ↦ X.image (s(v0, ·)) ∪ T1
  have hsum_eq : ∑ T ∈ R_O.powerset, wf (decide (v0 ∈ edgeVerts T)) ((edgeVerts T).erase v0).card =
      ∑ T1 ∈ R1.powerset, innerSum N0.card (edgeVerts T1).card (N0 ∩ edgeVerts T1).card := by
    have hpow_eq : R_O.powerset = (R1.powerset ×ˢ R0.powerset).image (fun p => p.2 ∪ p.1) := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · intro hT
        refine ⟨T ∩ R1, T ∩ R0, ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
        rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hT]
      · rintro ⟨T1, T0, ⟨h1, h0⟩, rfl⟩
        exact Finset.union_subset (h0.trans (Finset.filter_subset _ _)) (h1.trans (Finset.filter_subset _ _))
    have hinj : ∀ p1 ∈ R1.powerset ×ˢ R0.powerset, ∀ p2 ∈ R1.powerset ×ˢ R0.powerset,
        p1.2 ∪ p1.1 = p2.2 ∪ p2.1 → p1 = p2 := by
      rintro ⟨A1, A0⟩ hA ⟨B1, B0⟩ hB hEq
      simp only [Finset.mem_product, Finset.mem_powerset] at hA hB
      have h0 : A0 = B0 := by
        have := congrArg (fun S => S ∩ R0) hEq
        have hdA : Disjoint A1 R0 := Disjoint.mono_left hA.1 hdisj.symm
        have hdB : Disjoint B1 R0 := Disjoint.mono_left hB.1 hdisj.symm
        simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA.2,
               Finset.inter_eq_left.mpr hB.2, Finset.disjoint_iff_inter_eq_empty.mp hdA, Finset.disjoint_iff_inter_eq_empty.mp hdB] using this
      have h1 : A1 = B1 := by
        have := congrArg (fun S => S ∩ R1) hEq
        have hdA : Disjoint A0 R1 := Disjoint.mono_left hA.2 hdisj
        have hdB : Disjoint B0 R1 := Disjoint.mono_left hB.2 hdisj
        simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA.1,
               Finset.inter_eq_left.mpr hB.1, Finset.disjoint_iff_inter_eq_empty.mp hdA, Finset.disjoint_iff_inter_eq_empty.mp hdB] using this
      exact Prod.ext h1 h0
    rw [hpow_eq, Finset.sum_image hinj, Finset.sum_product]
    refine Finset.sum_congr rfl (fun T1 hT1 => ?_)
    rw [← sum_N0_powerset_eq_innerSum N0 (edgeVerts T1)]
    -- Biject R0.powerset with N0.powerset via X ↦ X.image (s(v0, ·))
    have hR0p : R0.powerset = N0.powerset.image (fun X => X.image (fun u => s(v0, u))) := by
      rw [hR0_bij]
      ext T0
      simp only [Finset.mem_powerset, Finset.mem_image]
      constructor
      · intro hT0
        refine ⟨N0.filter (fun u => s(v0, u) ∈ T0), Finset.filter_subset _ _, ?_⟩
        ext e
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨_, hu⟩, rfl⟩; exact hu
        · intro he
          rcases Finset.mem_image.mp (hT0 he) with ⟨u, huN, rfl⟩
          exact ⟨u, ⟨huN, he⟩, rfl⟩
      · rintro ⟨X, hX, rfl⟩
        exact Finset.image_subset_image hX
    have hinjX : Set.InjOn (fun X : Finset V => X.image (fun u => s(v0, u))) N0.powerset := by
      intro X1 _ X2 _ hEq
      ext u
      have hiff : ∀ X : Finset V, u ∈ X ↔ s(v0, u) ∈ X.image (fun y => s(v0, y)) := by
        intro X
        simp only [Finset.mem_image]
        constructor
        · intro hu; exact ⟨u, hu, rfl⟩
        · rintro ⟨y, hy, hyEq⟩
          rw [Sym2.eq_iff] at hyEq
          rcases hyEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hy
      simp only [hiff, hEq]
    rw [hR0p, Finset.sum_image hinjX]
    refine Finset.sum_congr rfl (fun X hX => ?_)
    have hX_sub : X ⊆ N0 := Finset.mem_powerset.mp hX
    have hv0_not_T1 : v0 ∉ edgeVerts T1 := by
      intro h; rcases Finset.mem_filter.mp h with ⟨_, e, he1, hv0e⟩
      exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hT1 he1)).2 hv0e
    have hv0_in : v0 ∈ edgeVerts (X.image (fun u => s(v0, u)) ∪ T1) ↔ X.Nonempty := by
      rw [edgeVerts_union, Finset.mem_union]
      constructor
      · intro h
        rcases h with h0 | h1
        · rcases Finset.mem_filter.mp h0 with ⟨_, e, he, _⟩
          rcases Finset.mem_image.mp he with ⟨u, huX, _⟩
          exact ⟨u, huX⟩
        · exact absurd h1 hv0_not_T1
      · rintro ⟨u, huX⟩
        exact Or.inl (Finset.mem_filter.mpr ⟨hv0, s(v0, u), Finset.mem_image_of_mem _ huX, Sym2.mem_mk_left v0 u⟩)
    have her : (edgeVerts (X.image (fun u => s(v0, u)) ∪ T1)).erase v0 = X ∪ edgeVerts T1 := by
      rw [edgeVerts_union, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hv0_not_T1]
      congr 1
      ext y
      simp only [Finset.mem_erase, edgeVerts, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hne, _, e, ⟨u, huX, rfl⟩, hy⟩
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact absurd rfl hne
        · exact huX
      · intro hyX
        have hyO := hN0_sub (hX_sub hyX)
        exact ⟨(Finset.mem_erase.mp hyO).1, Finset.mem_of_mem_erase hyO, s(v0, y),
               ⟨y, hyX, rfl⟩, Sym2.mem_mk_right v0 y⟩
    simp only [hv0_in, her]
  rw [hsum_eq]
  -- Bound each T1 ∈ R1.powerset by its cardinality (and triangle/edge property)!
  have hR1O : R1 ⊆ cliqueEdges O0 := (Finset.filter_subset _ _).trans hRO
  have hinner_bound : ∀ T1 ∈ R1.powerset, ∀ w0 ≤ 6, w0 ≤ (edgeVerts T1).card →
      innerSum N0.card (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤ innerSum N0.card w0 (min N0.card w0) := by
    intro T1 hT1 w0 hw0 hle
    have hV_sub : edgeVerts T1 ⊆ O0.erase v0 := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hx).1⟩
      rintro rfl
      rcases Finset.mem_filter.mp hx with ⟨_, e, he1, hv0e⟩
      exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hT1 he1)).2 hv0e
    have hV_le6 : (edgeVerts T1).card ≤ 6 := (Finset.card_le_card hV_sub).trans (card_O0_erase hv0).le
    have hm_le : (N0 ∩ edgeVerts T1).card ≤ min N0.card (edgeVerts T1).card :=
      le_min (Finset.card_le_card Finset.inter_subset_left) (Finset.card_le_card Finset.inter_subset_right)
    exact (innerSum_mono_m N0.card hd0_le6 (edgeVerts T1).card hV_le6 _ (by omega) _ (by omega) hm_le (min_le_left _ _) (min_le_right _ _)).trans
      (innerSum_anti_w N0.card hd0_le6 w0 (by omega) (edgeVerts T1).card hV_le6 hle)
  -- Split R1.powerset by cardinality c ∈ Finset.range (R1.card + 1)
  rw [Finset.sum_powerset]
  -- Helper to bound each layer c = 0, 1, 2, 3, ≥ 4:
  have hlayer0 : ∑ T1 ∈ R1.powersetCard 0, innerSum N0.card (edgeVerts T1).card (N0 ∩ edgeVerts T1).card =
      innerSum N0.card 0 0 := by
    rw [Finset.powersetCard_zero, Finset.sum_singleton]
    have : edgeVerts ∅ = ∅ := by simp [edgeVerts]
    simp [this]
  have hlayer_gen : ∀ c w0, w0 ≤ 6 → (∀ T1 ∈ R1.powersetCard c, w0 ≤ (edgeVerts T1).card) →
      ∑ T1 ∈ R1.powersetCard c, innerSum N0.card (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
        R1.card.choose c * innerSum N0.card w0 (min N0.card w0) := by
    intro c w0 hw0 hge
    calc ∑ T1 ∈ R1.powersetCard c, innerSum N0.card (edgeVerts T1).card (N0 ∩ edgeVerts T1).card
        ≤ ∑ _T1 ∈ R1.powersetCard c, innerSum N0.card w0 (min N0.card w0) :=
          Finset.sum_le_sum (fun T1 hT1 => hinner_bound T1 (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT1).1) w0 hw0 (hge T1 hT1))
      _ = R1.card.choose c * innerSum N0.card w0 (min N0.card w0) := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  have hlayer3 : ∀ mt, ((R1.powersetCard 3).filter (fun T => (edgeVerts T).card ≤ 3)).card ≤ mt →
      mt ≤ R1.card.choose 3 →
      ∑ T1 ∈ R1.powersetCard 3, innerSum N0.card (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
        mt * innerSum N0.card 3 (min N0.card 3) + (R1.card.choose 3 - mt) * innerSum N0.card 4 (min N0.card 4) := by
    intro mt hmt hmt_le
    set 𝒯 := (R1.powersetCard 3).filter (fun T => (edgeVerts T).card ≤ 3)
    set 𝒩 := (R1.powersetCard 3).filter (fun T => ¬ (edgeVerts T).card ≤ 3)
    have hpart : ∑ T1 ∈ R1.powersetCard 3, innerSum N0.card (edgeVerts T1).card (N0 ∩ edgeVerts T1).card =
        (∑ T1 ∈ 𝒯, innerSum N0.card (edgeVerts T1).card (N0 ∩ edgeVerts T1).card) +
        (∑ T1 ∈ 𝒩, innerSum N0.card (edgeVerts T1).card (N0 ∩ edgeVerts T1).card) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h𝒯_le : ∑ T1 ∈ 𝒯, innerSum N0.card (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
        𝒯.card * innerSum N0.card 3 (min N0.card 3) := by
      calc _ ≤ ∑ _T1 ∈ 𝒯, innerSum N0.card 3 (min N0.card 3) :=
            Finset.sum_le_sum (fun T1 hT1 => hinner_bound T1
              (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1) 3 (by omega)
              ((card_edgeVerts_ge_of_card ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1.trans hR1O)).2.1
                (by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).2]; omega)))
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have h𝒩_le : ∑ T1 ∈ 𝒩, innerSum N0.card (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
        𝒩.card * innerSum N0.card 4 (min N0.card 4) := by
      calc _ ≤ ∑ _T1 ∈ 𝒩, innerSum N0.card 4 (min N0.card 4) :=
            Finset.sum_le_sum (fun T1 hT1 => hinner_bound T1
              (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1) 4 (by omega)
              (by have := (Finset.mem_filter.mp hT1).2; omega))
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have hsum_c : 𝒯.card + 𝒩.card = R1.card.choose 3 := by
      have h1 := Finset.sum_filter_add_sum_filter_not (R1.powersetCard 3) (fun T => (edgeVerts T).card ≤ 3) (fun _ => (1 : ℕ))
      simpa [𝒯, 𝒩, Finset.card_powersetCard] using h1
    have hanti : innerSum N0.card 4 (min N0.card 4) ≤ innerSum N0.card 3 (min N0.card 3) :=
      innerSum_anti_w N0.card hd0_le6 3 (by omega) 4 (by omega) (by omega)
    rw [hpart]
    have hdiff : 𝒩.card = (R1.card.choose 3 - mt) + (mt - 𝒯.card) := by omega
    have hstep1 : (mt - 𝒯.card) * innerSum N0.card 4 (min N0.card 4) ≤ (mt - 𝒯.card) * innerSum N0.card 3 (min N0.card 3) :=
      Nat.mul_le_mul_left _ hanti
    have hstep2 : 𝒯.card * innerSum N0.card 3 (min N0.card 3) + (mt - 𝒯.card) * innerSum N0.card 3 (min N0.card 3) =
        mt * innerSum N0.card 3 (min N0.card 3) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hmt]
    have hstep3 : 𝒩.card * innerSum N0.card 4 (min N0.card 4) =
        (R1.card.choose 3 - mt) * innerSum N0.card 4 (min N0.card 4) + (mt - 𝒯.card) * innerSum N0.card 4 (min N0.card 4) := by
      rw [hdiff, Nat.add_mul]
    omega
  have h1ge : ∀ T1 ∈ R1.powersetCard 1, 2 ≤ (edgeVerts T1).card := fun T1 hT1 =>
    (card_edgeVerts_ge_of_card ((Finset.mem_powersetCard.mp hT1).1.trans hR1O)).1 (by rw [(Finset.mem_powersetCard.mp hT1).2])
  have h2ge : ∀ T1 ∈ R1.powersetCard 2, 3 ≤ (edgeVerts T1).card := fun T1 hT1 =>
    (card_edgeVerts_ge_of_card ((Finset.mem_powersetCard.mp hT1).1.trans hR1O)).2.1 (by rw [(Finset.mem_powersetCard.mp hT1).2])
  have h4ge : ∀ c ≥ 4, ∀ T1 ∈ R1.powersetCard c, 4 ≤ (edgeVerts T1).card := fun c hc T1 hT1 =>
    (card_edgeVerts_ge_of_card ((Finset.mem_powersetCard.mp hT1).1.trans hR1O)).2.2 (by rw [(Finset.mem_powersetCard.mp hT1).2]; exact hc)
  rcases hcases with ⟨hR6, hd0_le5, hnotK4⟩ | ⟨hR7, hd0_le1⟩
  · -- r = 6, d0 ∈ {0,1,2,3,4,5}
    interval_cases hd0 : R0.card
    · -- d0 = 0, d1 = 6
      have hd1 : R1.card = 6 := by omega
      have hN : N0.card = 0 := by omega
      rw [hd1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := hlayer0
      have h1 := hlayer_gen 1 2 (by omega) h1ge
      have h2 := hlayer_gen 2 3 (by omega) h2ge
      have h3 := hlayer3 4 (card_triangles_le_four hR1O (by omega)) (by rw [hd1]; decide)
      have h4 := hlayer_gen 4 4 (by omega) (h4ge 4 (by omega))
      have h5 := hlayer_gen 5 4 (by omega) (h4ge 5 (by omega))
      have h6 := hlayer_gen 6 4 (by omega) (h4ge 6 (by omega))
      rw [hN] at h0 ⊢; rw [hd1, hN] at h1 h2 h3 h4 h5 h6
      have hnum : innerSum 0 0 0 + (6).choose 1 * innerSum 0 2 (min 0 2) + (6).choose 2 * innerSum 0 3 (min 0 3) + (4 * innerSum 0 3 (min 0 3) + ((6).choose 3 - 4) * innerSum 0 4 (min 0 4)) + (6).choose 4 * innerSum 0 4 (min 0 4) + (6).choose 5 * innerSum 0 4 (min 0 4) + (6).choose 6 * innerSum 0 4 (min 0 4) < 15360 := by decide
      linarith
    · -- d0 = 1, d1 = 5
      have hd1 : R1.card = 5 := by omega
      have hN : N0.card = 1 := by omega
      rw [hd1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := hlayer0
      have h1 := hlayer_gen 1 2 (by omega) h1ge
      have h2 := hlayer_gen 2 3 (by omega) h2ge
      have h3 := hlayer3 2 (card_triangles_le_two hR1O (by omega)) (by rw [hd1]; decide)
      have h4 := hlayer_gen 4 4 (by omega) (h4ge 4 (by omega))
      have h5 := hlayer_gen 5 4 (by omega) (h4ge 5 (by omega))
      rw [hN] at h0 ⊢; rw [hd1, hN] at h1 h2 h3 h4 h5
      have hnum : innerSum 1 0 0 + (5).choose 1 * innerSum 1 2 (min 1 2) + (5).choose 2 * innerSum 1 3 (min 1 3) + (2 * innerSum 1 3 (min 1 3) + ((5).choose 3 - 2) * innerSum 1 4 (min 1 4)) + (5).choose 4 * innerSum 1 4 (min 1 4) + (5).choose 5 * innerSum 1 4 (min 1 4) < 15360 := by decide
      linarith
    · -- d0 = 2, d1 = 4
      have hd1 : R1.card = 4 := by omega
      have hN : N0.card = 2 := by omega
      rw [hd1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := hlayer0
      have h1 := hlayer_gen 1 2 (by omega) h1ge
      have h2 := hlayer_gen 2 3 (by omega) h2ge
      have h3 := hlayer3 2 (card_triangles_le_two hR1O (by omega)) (by rw [hd1]; decide)
      have h4 := hlayer_gen 4 4 (by omega) (h4ge 4 (by omega))
      rw [hN] at h0 ⊢; rw [hd1, hN] at h1 h2 h3 h4
      have hnum : innerSum 2 0 0 + (4).choose 1 * innerSum 2 2 (min 2 2) + (4).choose 2 * innerSum 2 3 (min 2 3) + (2 * innerSum 2 3 (min 2 3) + ((4).choose 3 - 2) * innerSum 2 4 (min 2 4)) + (4).choose 4 * innerSum 2 4 (min 2 4) < 15360 := by decide
      linarith
    · -- d0 = 3, d1 = 3, and ¬ (R1 ⊆ cliqueEdges N0)!
      have hd1 : R1.card = 3 := by omega
      have hN : N0.card = 3 := by omega
      have hnot_sub := hnotK4 rfl
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨e1, he1R1, he1not⟩
      -- For {e1} ∈ R1.powersetCard 1, (N0 ∩ edgeVerts {e1}).card ≤ 1!
      have he1_m_le1 : (N0 ∩ edgeVerts {e1}).card ≤ 1 := by
        by_contra hge2; push Not at hge2
        have hV2 : (edgeVerts {e1}).card ≤ 2 := by
          rcases mem_cliqueEdges_iff.mp (hR1O he1R1) with ⟨a, haO, b, hbO, _, rfl⟩
          have hsub : edgeVerts {s(a, b)} ⊆ {a, b} := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨_, e, he, hxe⟩
            rw [Finset.mem_singleton.mp he] at hxe
            rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> simp
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
        have hsubN : edgeVerts {e1} ⊆ N0 := by
          have := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega : (edgeVerts {e1}).card ≤ (N0 ∩ edgeVerts {e1}).card)
          rw [← this]; exact Finset.inter_subset_left
        have hce : {e1} ⊆ cliqueEdges N0 :=
          (subset_cliqueEdges_iff_edgeVerts (Finset.singleton_subset_iff.mpr (hR1O he1R1))
            (hN0_sub.trans (Finset.erase_subset _ _))).mpr hsubN
        exact he1not (hce (Finset.mem_singleton_self e1))
      have he1_val : innerSum N0.card (edgeVerts {e1}).card (N0 ∩ edgeVerts {e1}).card ≤ innerSum 3 2 1 := by
        have hV2 : (edgeVerts {e1}).card = 2 := by
          have hge := h1ge {e1} (Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr he1R1, Finset.card_singleton _⟩)
          rcases mem_cliqueEdges_iff.mp (hR1O he1R1) with ⟨a, _, b, _, _, rfl⟩
          have hsub : edgeVerts {s(a, b)} ⊆ {a, b} := by
            intro x hx; rcases Finset.mem_filter.mp hx with ⟨_, e, he, hxe⟩
            rw [Finset.mem_singleton.mp he] at hxe
            rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> simp
          have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
          omega
        rw [hN, hV2]
        exact innerSum_mono_m 3 (by omega) 2 (by omega) _ (by omega) 1 (by omega) he1_m_le1 (by omega) (by omega)
      have hlayer1_tight : ∑ T1 ∈ R1.powersetCard 1, innerSum N0.card (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
          innerSum 3 2 1 + 2 * innerSum 3 2 2 := by
        have hmem1 : ({e1} : Finset E) ∈ R1.powersetCard 1 :=
          Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr he1R1, Finset.card_singleton _⟩
        rw [← Finset.add_sum_erase _ _ hmem1]
        have hrest : ∑ T1 ∈ (R1.powersetCard 1).erase {e1}, innerSum N0.card (edgeVerts T1).card (N0 ∩ edgeVerts T1).card ≤
            2 * innerSum 3 2 2 := by
          calc _ ≤ ∑ _T1 ∈ (R1.powersetCard 1).erase {e1}, innerSum 3 2 2 := by
                refine Finset.sum_le_sum (fun T1 hT1 => ?_)
                have h := hinner_bound T1 (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp (Finset.mem_of_mem_erase hT1)).1) 2 (by omega)
                  (h1ge T1 (Finset.mem_of_mem_erase hT1))
                simpa [hN] using h
            _ = ((R1.powersetCard 1).erase {e1}).card * innerSum 3 2 2 := by rw [Finset.sum_const, smul_eq_mul]
            _ = 2 * innerSum 3 2 2 := by rw [Finset.card_erase_of_mem hmem1, Finset.card_powersetCard, hd1]; rfl
        omega
      rw [hd1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := hlayer0
      have h2 := hlayer_gen 2 3 (by omega) h2ge
      have h3 := hlayer_gen 3 3 (by omega) (fun T1 hT1 =>
        (card_edgeVerts_ge_of_card ((Finset.mem_powersetCard.mp hT1).1.trans hR1O)).2.1 (by rw [(Finset.mem_powersetCard.mp hT1).2]; omega))
      rw [hN] at h0 hlayer1_tight ⊢; rw [hd1, hN] at h2 h3
      have hnum : innerSum 3 0 0 + (innerSum 3 2 1 + 2 * innerSum 3 2 2) + (3).choose 2 * innerSum 3 3 (min 3 3) + (3).choose 3 * innerSum 3 3 (min 3 3) < 15360 := by decide
      linarith
    · -- d0 = 4, d1 = 2
      have hd1 : R1.card = 2 := by omega
      have hN : N0.card = 4 := by omega
      rw [hd1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := hlayer0
      have h1 := hlayer_gen 1 2 (by omega) h1ge
      have h2 := hlayer_gen 2 3 (by omega) h2ge
      rw [hN] at h0 ⊢; rw [hd1, hN] at h1 h2
      have hnum : innerSum 4 0 0 + (2).choose 1 * innerSum 4 2 (min 4 2) + (2).choose 2 * innerSum 4 3 (min 4 3) < 15360 := by decide
      linarith
    · -- d0 = 5, d1 = 1
      have hd1 : R1.card = 1 := by omega
      have hN : N0.card = 5 := by omega
      rw [hd1, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := hlayer0
      have h1 := hlayer_gen 1 2 (by omega) h1ge
      rw [hN] at h0 ⊢; rw [hd1, hN] at h1
      have hnum : innerSum 5 0 0 + (1).choose 1 * innerSum 5 2 (min 5 2) < 15360 := by decide
      linarith
  · -- r = 7, d0 ∈ {0, 1}
    interval_cases hd0 : R0.card
    · -- d0 = 0, d1 = 7
      have hd1 : R1.card = 7 := by omega
      have hN : N0.card = 0 := by omega
      rw [hd1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := hlayer0
      have h1 := hlayer_gen 1 2 (by omega) h1ge
      have h2 := hlayer_gen 2 3 (by omega) h2ge
      have h3 := hlayer3 4 (card_triangles_le_four hR1O (by omega)) (by rw [hd1]; decide)
      have h4 := hlayer_gen 4 4 (by omega) (h4ge 4 (by omega))
      have h5 := hlayer_gen 5 4 (by omega) (h4ge 5 (by omega))
      have h6 := hlayer_gen 6 4 (by omega) (h4ge 6 (by omega))
      have h7 := hlayer_gen 7 4 (by omega) (h4ge 7 (by omega))
      rw [hN] at h0 ⊢; rw [hd1, hN] at h1 h2 h3 h4 h5 h6 h7
      have hnum : innerSum 0 0 0 + (7).choose 1 * innerSum 0 2 (min 0 2) + (7).choose 2 * innerSum 0 3 (min 0 3) + (4 * innerSum 0 3 (min 0 3) + ((7).choose 3 - 4) * innerSum 0 4 (min 0 4)) + (7).choose 4 * innerSum 0 4 (min 0 4) + (7).choose 5 * innerSum 0 4 (min 0 4) + (7).choose 6 * innerSum 0 4 (min 0 4) + (7).choose 7 * innerSum 0 4 (min 0 4) < 15360 := by decide
      linarith
    · -- d0 = 1, d1 = 6
      have hd1 : R1.card = 6 := by omega
      have hN : N0.card = 1 := by omega
      rw [hd1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := hlayer0
      have h1 := hlayer_gen 1 2 (by omega) h1ge
      have h2 := hlayer_gen 2 3 (by omega) h2ge
      have h3 := hlayer3 4 (card_triangles_le_four hR1O (by omega)) (by rw [hd1]; decide)
      have h4 := hlayer_gen 4 4 (by omega) (h4ge 4 (by omega))
      have h5 := hlayer_gen 5 4 (by omega) (h4ge 5 (by omega))
      have h6 := hlayer_gen 6 4 (by omega) (h4ge 6 (by omega))
      rw [hN] at h0 ⊢; rw [hd1, hN] at h1 h2 h3 h4 h5 h6
      have hnum : innerSum 1 0 0 + (6).choose 1 * innerSum 1 2 (min 1 2) + (6).choose 2 * innerSum 1 3 (min 1 3) + (4 * innerSum 1 3 (min 1 3) + ((6).choose 3 - 4) * innerSum 1 4 (min 1 4)) + (6).choose 4 * innerSum 1 4 (min 1 4) + (6).choose 5 * innerSum 1 4 (min 1 4) + (6).choose 6 * innerSum 1 4 (min 1 4) < 15360 := by decide
      linarith

/-! ### Explicit `K_4` case for `rO = 6, d0 = 3` -/

lemma k4_r6_boardSafe {v0 : V} (hv0 : v0 ∈ O0) {F : Finset E}
    (hcross : ∀ s ∈ S0, ∀ v ∈ O0.erase v0, s(s, v) ∈ F)
    (hRO_card : ((K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).card = 6)
    (hR0_card : (((K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).filter (fun e => v0 ∈ e)).card = 3)
    (hR1_sub : ((K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).filter (fun e => v0 ∉ e) ⊆
      cliqueEdges ((edgeVerts (((K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).filter (fun e => v0 ∈ e))).erase v0)) :
    boardSafe S0 false F (cliqueEdges S0) := by
  -- R_O = cliqueEdges (insert v0 N0), where N0 ⊆ O0.erase v0 has card 3!
  set R_O := (K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0
  set R0 := R_O.filter (fun e => v0 ∈ e)
  set R1 := R_O.filter (fun e => v0 ∉ e)
  set N0 := (edgeVerts R0).erase v0
  have hRO_sub : R_O ⊆ cliqueEdges O0 := Finset.inter_subset_right
  -- Pull back N0 to Fin 6 via equiv6 hv0: N6 has card 3!
  let N6 : Finset (Fin 6) := Finset.univ.filter (fun i => (equiv6 hv0 i).1 ∈ N0)
  have hN0_sub : N0 ⊆ O0.erase v0 := Finset.erase_subset_erase _ (Finset.filter_subset _ _)
  have hN6_img : N6.image (fun i => (equiv6 hv0 i).1) = N0 := by
    ext x
    simp only [N6, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨(equiv6 hv0).symm ⟨x, hN0_sub hx⟩, by simpa using hx, by simp⟩
  have hN0_card : N0.card = 3 := by
    -- Same bijection R0 = N0.image (s(v0, ·))
    have hR0_bij : R0 = N0.image (fun u => s(v0, u)) := by
      ext e
      simp only [Finset.mem_image, N0, Finset.mem_erase, edgeVerts, Finset.mem_filter]
      constructor
      · intro he0
        have heO : e ∈ cliqueEdges O0 := hRO_sub (Finset.mem_filter.mp he0).1
        have hv0e : v0 ∈ e := (Finset.mem_filter.mp he0).2
        rcases mem_cliqueEdges_iff.mp heO with ⟨a, ha, b, hb, hab, rfl⟩
        rcases Sym2.mem_iff.mp hv0e with rfl | rfl
        · exact ⟨b, ⟨hab.symm, hb, s(v0, b), he0, Sym2.mem_mk_right v0 b⟩, rfl⟩
        · exact ⟨a, ⟨hab, ha, s(a, v0), he0, Sym2.mem_mk_left a v0⟩, Sym2.eq_swap⟩
      · rintro ⟨u, ⟨hne, _, e', he'0, hue'⟩, rfl⟩
        have hv0e' := (Finset.mem_filter.mp he'0).2
        have hEq : e' = s(v0, u) := by
          induction e' using Sym2.ind with
          | _ a b =>
            rcases Sym2.mem_iff.mp hv0e' with rfl | rfl <;> rcases Sym2.mem_iff.mp hue' with rfl | rfl
            · exact absurd rfl hne
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hne
        exact hEq ▸ he'0
    have hinj : Set.InjOn (fun u => s(v0, u)) N0 := by
      intro u1 _ u2 _ hEq; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    rw [← Finset.card_image_of_injOn hinj, ← hR0_bij, hR0_card]
  have hN6_card : N6.card = 3 := by
    rw [← Finset.card_image_of_injective N6 (fun a b h => (equiv6 hv0).injective (Subtype.ext h)), hN6_img, hN0_card]
  -- Pick a matching M ∈ matchings6 that pairs two elements of N6!
  have hexM : ∃ M ∈ matchings6, ∃ p ∈ M, p.1 ∈ N6 ∧ p.2 ∈ N6 := by
    have hdec : ∀ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
        ∃ M ∈ matchings6, ∃ p ∈ M, p.1 ∈ S ∧ p.2 ∈ S := by decide
    exact hdec N6 (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hN6_card⟩)
  rcases hexM with ⟨M, hM, p0, hp0M, hp01, hp02⟩
  -- Show R_O ⊆ cliqueEdges (insert v0 N0)!
  have hRO_sub_K4 : R_O ⊆ cliqueEdges (insert v0 N0) := by
    intro e he
    by_cases hv0e : v0 ∈ e
    · have he0 : e ∈ R0 := Finset.mem_filter.mpr ⟨he, hv0e⟩
      rcases mem_cliqueEdges_iff.mp (hRO_sub he) with ⟨a, ha, b, hb, hab, rfl⟩
      rcases Sym2.mem_iff.mp hv0e with rfl | rfl
      · exact sym2_mk_mem_cliqueEdges (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_filter.mpr ⟨hb, s(v0, b), he0, Sym2.mem_mk_right v0 b⟩⟩)) hab
      · exact sym2_mk_mem_cliqueEdges
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_filter.mpr ⟨ha, s(a, v0), he0, Sym2.mem_mk_left a v0⟩⟩))
          (Finset.mem_insert_self _ _) hab
    · exact cliqueEdges_subset_of_subset (Finset.subset_insert v0 N0) (hR1_sub (Finset.mem_filter.mpr ⟨he, hv0e⟩))
  -- Now bound mixedPot O0 (familyA hv0 M) (F ∩ cliqueEdges O0) (cliqueEdges S0) ∅ < 1024!
  -- Every A ∈ familyA hv0 M avoids p0 = (p0.1, p0.2) ⊆ N6, so |A ∩ N0| ≤ 2!
  -- Hence |cliqueEdges A ∩ R_O| ≤ |cliqueEdges (insert v0 (A ∩ N0))| ≤ C(3, 2) = 3!
  -- Since (familyA hv0 M).card = 8, 16 * ∑ A ∈ familyA hv0 M, 2^|E(A)∩R_O| ≤ 16 * 8 * 8 = 1024...
  -- Even sharper: ONLY 2 of the 8 sets A ∈ familyA hv0 M have |A ∩ N0| = 2 (each has ≤ 3 edges → 8),
  -- 4 have |A ∩ N0| = 1 (each has ≤ 1 edge → 2), and 2 have |A ∩ N0| = 0 (0 edges → 1)?
  -- Wait: N6 has 3 vertices; p0 covers 2 of them, the 3rd vertex z is in another pair of M!
  -- So in every A ∈ familyA hv0 M: A picks 1 from p0 (ALWAYS in N0!), 0 or 1 from z's pair (4 sets have z, 4 don't!), and 1 from the 3rd pair (NEVER in N0!)!
  -- Thus: 4 sets A have |A ∩ N0| = 2 (≤ 3 edges → 2^3 = 8), and 4 sets A have |A ∩ N0| = 1 (≤ 1 edge → 2^1 = 2)!
  -- So 16 * ∑ A = 16 * (4 * 8 + 4 * 2) = 16 * 40 = 640!!
  -- And for K5: 6 sets in (O0.erase v0).powersetCard 5 (each has ≤ 3 edges of R1 → 2^3 = 8, total ≤ 48),
  -- plus 3 sets in familyK5v0 (each has ≤ 6 edges → 2^6 = 64, total ≤ 192)!
  -- TOTAL ≤ 48 + 192 + 640 = 880 < 1024!!
  refine ⟨Finset.Subset.rfl, ?_⟩
  rw [univ_sdiff_S0]
  refine ⟨liftM6 hv0 M, ∅, familyA hv0 M, familyA_subset hv0, liftM6_validPairing hv0 hcross hM,
    ⟨by simp, by simp⟩, familyA_covers_any_B hv0 hM, ?_, by simp⟩
  unfold mixedPot
  rw [surviving_K5_split hv0 hM, Finset.sum_union (disjoint_K5_split hv0)]
  have hA_filt : (familyA hv0 M).filter (fun A => alive (cliqueEdges S0) ∅ A) = familyA hv0 M := by
    rw [Finset.filter_eq_self]
    intro A hA; exact alive_empty_of_subset_O0 (Finset.mem_powersetCard.mp (familyA_subset hv0 hA)).1
  rw [hA_filt]
  -- Bound part 1: (O0.erase v0).powersetCard 5 (card 6, each term ≤ 8 → ≤ 48)
  have hpart1 : ∑ Q ∈ (O0.erase v0).powersetCard 5, 2 ^ (cliqueEdges Q \ ((F ∩ cliqueEdges O0) \ pairEdges ∅)).card ≤ 48 := by
    calc _ ≤ ∑ _Q ∈ (O0.erase v0).powersetCard 5, 8 := by
          refine Finset.sum_le_sum (fun Q hQ => ?_)
          have hQO : Q ⊆ O0 := (Finset.mem_powersetCard.mp hQ).1.trans (Finset.erase_subset _ _)
          rw [cliqueEdges_sdiff_FO hQO]
          have hsub : cliqueEdges Q ∩ R_O ⊆ cliqueEdges N0 := by
            intro e he
            have heQ := (Finset.mem_inter.mp he).1
            have heR := (Finset.mem_inter.mp he).2
            have hv0not : v0 ∉ e := by
              rcases mem_cliqueEdges_iff.mp heQ with ⟨a, ha, b, hb, _, rfl⟩
              intro h; rcases Sym2.mem_iff.mp h with rfl | rfl
              · exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hQ).1 ha)).1 rfl
              · exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hQ).1 hb)).1 rfl
            exact hR1_sub (Finset.mem_filter.mpr ⟨heR, hv0not⟩)
          have hle3 : (cliqueEdges Q ∩ R_O).card ≤ 3 := by
            have := (Finset.card_le_card hsub).trans (card_cliqueEdges_le N0)
            rw [hN0_card] at this; simpa using this
          exact Nat.pow_le_pow_right (by omega) hle3
      _ = 48 := by rw [Finset.sum_const, Finset.card_powersetCard, card_O0_erase hv0]; decide
  -- Bound part 2: familyK5v0 hv0 M (card 3, each term ≤ 64 → ≤ 192)
  have hpart2 : ∑ Q ∈ familyK5v0 hv0 M, 2 ^ (cliqueEdges Q \ ((F ∩ cliqueEdges O0) \ pairEdges ∅)).card ≤ 192 := by
    have hcard_K5 : (familyK5v0 hv0 M).card ≤ 3 := by
      unfold familyK5v0
      refine (Finset.card_image_le).trans ?_
      have hdec : ∀ M' ∈ matchings6, (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter (fun K => m6NoSub3 M' K = true)).card = 3 := by decide
      rw [hdec M hM]
    calc _ ≤ ∑ _Q ∈ familyK5v0 hv0 M, 64 := by
          refine Finset.sum_le_sum (fun Q hQ => ?_)
          have hQO : Q ⊆ O0 := by
            simp only [familyK5v0, Finset.mem_image, Finset.mem_filter] at hQ
            rcases hQ with ⟨K, _, rfl⟩
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hv0
            · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩; exact Finset.mem_of_mem_erase (equiv6 hv0 i).2
          rw [cliqueEdges_sdiff_FO hQO]
          have hle6 : (cliqueEdges Q ∩ R_O).card ≤ 6 := (Finset.card_le_card Finset.inter_subset_right).trans hRO_card.le
          exact Nat.pow_le_pow_right (by omega) hle6
      _ = (familyK5v0 hv0 M).card * 64 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 192 := by omega
  -- Bound part 3: familyA hv0 M (4 sets with |A ∩ N0| ≤ 2 → ≤ 8, 4 sets with |A ∩ N0| ≤ 1 → ≤ 2; total ≤ 40!)
  have hpart3 : ∑ A ∈ familyA hv0 M, 2 ^ (cliqueEdges A \ ((F ∩ cliqueEdges O0) \ pairEdges ∅)).card ≤ 40 := by
    unfold familyA
    let f : Finset (Fin 6) → Finset V := fun T => insert v0 (T.image (fun i => (equiv6 hv0 i).1))
    have hf_inj : Function.Injective f := by
      intro T1 T2 hEq
      have h_er := congrArg (fun S => S.erase v0) hEq
      have hnot : ∀ T : Finset (Fin 6), v0 ∉ T.image (fun i => (equiv6 hv0 i).1) := by
        intro T h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
        exact (Finset.mem_erase.mp (equiv6 hv0 i).2).1 hi
      simp only [f, Finset.erase_insert (hnot T1), Finset.erase_insert (hnot T2)] at h_er
      ext i
      constructor <;> intro hi
      · have : (equiv6 hv0 i).1 ∈ T2.image (fun j => (equiv6 hv0 j).1) := h_er ▸ Finset.mem_image_of_mem _ hi
        rcases Finset.mem_image.mp this with ⟨j, hj, hij⟩; exact ((equiv6 hv0).injective (Subtype.ext hij)) ▸ hj
      · have : (equiv6 hv0 i).1 ∈ T1.image (fun j => (equiv6 hv0 j).1) := h_er.symm ▸ Finset.mem_image_of_mem _ hi
        rcases Finset.mem_image.mp this with ⟨j, hj, hij⟩; exact ((equiv6 hv0).injective (Subtype.ext hij)) ▸ hj
    rw [Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
    have hT_le : ∀ T ∈ ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun T => m6Avoids M T = true),
        2 ^ (cliqueEdges (f T) \ ((F ∩ cliqueEdges O0) \ pairEdges ∅)).card ≤ 2 ^ ((T ∩ N6).card + 1).choose 2 := by
      intro T hT
      have hAO : f T ⊆ O0 := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv0
        · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩; exact Finset.mem_of_mem_erase (equiv6 hv0 i).2
      rw [cliqueEdges_sdiff_FO hAO]
      have hsub : cliqueEdges (f T) ∩ R_O ⊆ cliqueEdges (f (T ∩ N6)) := by
        intro e he
        have heA := (Finset.mem_inter.mp he).1
        have heK4 := hRO_sub_K4 (Finset.mem_inter.mp he).2
        rcases mem_cliqueEdges_iff.mp heA with ⟨a, haA, b, hbA, hab, rfl⟩
        have hmem_in : ∀ x, x ∈ f T → x ∈ insert v0 N0 → x ∈ f (T ∩ N6) := by
          intro x hxA hxK4
          rcases Finset.mem_insert.mp hxK4 with rfl | hxN0
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp hxA with rfl | hxT
            · exact Finset.mem_insert_self _ _
            · rcases Finset.mem_image.mp hxT with ⟨i, hiT, rfl⟩
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hiT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxN0⟩⟩))
        rcases mem_cliqueEdges_iff.mp heK4 with ⟨c, hc, d, hd, _, hEq⟩
        rw [Sym2.eq_iff] at hEq
        have haK4 : a ∈ insert v0 N0 := by rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hc; exact h2 ▸ hd
        have hbK4 : b ∈ insert v0 N0 := by rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hd; exact h1 ▸ hc
        exact sym2_mk_mem_cliqueEdges (hmem_in a haA haK4) (hmem_in b hbA hbK4) hab
      have hcard_f : (f (T ∩ N6)).card = (T ∩ N6).card + 1 := by
        have hnot : v0 ∉ (T ∩ N6).image (fun i => (equiv6 hv0 i).1) := by
          intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
          exact (Finset.mem_erase.mp (equiv6 hv0 i).2).1 hi
        rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective _ (fun a b h => (equiv6 hv0).injective (Subtype.ext h))]
      exact Nat.pow_le_pow_right (by omega) ((Finset.card_le_card hsub).trans (hcard_f ▸ card_cliqueEdges_le _))
    calc _ ≤ ∑ T ∈ ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun T => m6Avoids M T = true),
              2 ^ ((T ∩ N6).card + 1).choose 2 := Finset.sum_le_sum hT_le
      _ ≤ 40 := by
          have hdec : ∀ M' ∈ matchings6, ∀ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
              (∃ p ∈ M', p.1 ∈ S ∧ p.2 ∈ S) →
              ∑ T ∈ ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun T => m6Avoids M' T = true),
                2 ^ ((T ∩ S).card + 1).choose 2 ≤ 40 := by decide
          exact hdec M hM N6 (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hN6_card⟩) ⟨p0, hp0M, hp01, hp02⟩
  omega

/-! ### 2-regular case for `rO = 7` (convexity proof!) -/

lemma avg_bound_r7_2regular {v0 : V} (hv0 : v0 ∈ O0) {R_O : Finset E} (hRO : R_O ⊆ cliqueEdges O0)
    (hRO_card : R_O.card = 7) (h2reg : ∀ v ∈ O0, (R_O.filter (fun e => v ∈ e)).card = 2) :
    15 * (∑ Q ∈ (O0.erase v0).powersetCard 5, 2 ^ (cliqueEdges Q ∩ R_O).card) +
    3 * (∑ Q ∈ (O0.powersetCard 5).filter (fun Q => v0 ∈ Q), 2 ^ (cliqueEdges Q ∩ R_O).card) +
    96 * (∑ A ∈ (O0.powersetCard 4).filter (fun A => v0 ∈ A), 2 ^ (cliqueEdges A ∩ R_O).card) < 15360 := by
  -- 1) For every Q ∈ (O0.erase v0).powersetCard 5, (cliqueEdges Q ∩ R_O).card ≤ 4 (since Q misses v0 and one w, touching ≥ 3 edges!).
  have hK_no0 : ∑ Q ∈ (O0.erase v0).powersetCard 5, 2 ^ (cliqueEdges Q ∩ R_O).card ≤ 96 := by
    calc _ ≤ ∑ _Q ∈ (O0.erase v0).powersetCard 5, 16 := by
          refine Finset.sum_le_sum (fun Q hQ => ?_)
          have hQe := (Finset.mem_powersetCard.mp hQ).1
          have hQ5 := (Finset.mem_powersetCard.mp hQ).2
          have hdiff_pos : 0 < ((O0.erase v0) \ Q).card := by
            rw [Finset.card_sdiff_of_subset hQe, card_O0_erase hv0, hQ5]; omega
          rcases Finset.card_pos.mp hdiff_pos with ⟨w, hw⟩
          have hwO : w ∈ O0 := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hw).1
          have hwne : w ≠ v0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
          have hwnotQ : w ∉ Q := (Finset.mem_sdiff.mp hw).2
          have hv0notQ : v0 ∉ Q := fun h => (Finset.mem_erase.mp (hQe h)).1 rfl
          set Iv0 := R_O.filter (fun e => v0 ∈ e)
          set Iw := R_O.filter (fun e => w ∈ e)
          have hI_inter_le1 : (Iv0 ∩ Iw).card ≤ 1 := by
            have hsub : Iv0 ∩ Iw ⊆ {s(v0, w)} := by
              intro e he
              have hv0e := (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2
              have hwe := (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2
              rw [Finset.mem_singleton]
              induction e using Sym2.ind with
              | _ a b =>
                rcases Sym2.mem_iff.mp hv0e with rfl | rfl <;> rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact absurd rfl hwne.symm
                · rfl
                · exact Sym2.eq_swap
                · exact absurd rfl hwne.symm
            exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
          have hI_union : 3 ≤ (Iv0 ∪ Iw).card := by
            have := Finset.card_union_add_card_inter Iv0 Iw
            rw [h2reg v0 hv0, h2reg w hwO] at this; omega
          have hdisj : Disjoint (cliqueEdges Q ∩ R_O) (Iv0 ∪ Iw) := by
            rw [Finset.disjoint_left]
            intro e he1 he2
            rcases mem_cliqueEdges_iff.mp (Finset.mem_inter.mp he1).1 with ⟨a, haQ, b, hbQ, _, rfl⟩
            rcases Finset.mem_union.mp he2 with h1 | h2
            · rcases Sym2.mem_iff.mp (Finset.mem_filter.mp h1).2 with rfl | rfl
              · exact hv0notQ haQ
              · exact hv0notQ hbQ
            · rcases Sym2.mem_iff.mp (Finset.mem_filter.mp h2).2 with rfl | rfl
              · exact hwnotQ haQ
              · exact hwnotQ hbQ
          have hsubR : (cliqueEdges Q ∩ R_O) ∪ (Iv0 ∪ Iw) ⊆ R_O :=
            Finset.union_subset Finset.inter_subset_right (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          have hle4 : (cliqueEdges Q ∩ R_O).card ≤ 4 := by
            have := Finset.card_le_card hsubR
            rw [Finset.card_union_of_disjoint hdisj, hRO_card] at this; omega
          exact Nat.pow_le_pow_right (by omega) hle4
      _ = 96 := by rw [Finset.sum_const, Finset.card_powersetCard, card_O0_erase hv0]; decide
  -- 2) For every Q ∈ (O0.powersetCard 5).filter (v0 ∈ ·), Q misses 2 vertices u, w ∈ O0.erase v0, touching ≥ 3 edges, so ≤ 4 edges!
  have hK_has0 : ∑ Q ∈ (O0.powersetCard 5).filter (fun Q => v0 ∈ Q), 2 ^ (cliqueEdges Q ∩ R_O).card ≤ 240 := by
    calc _ ≤ ∑ _Q ∈ (O0.powersetCard 5).filter (fun Q => v0 ∈ Q), 16 := by
          refine Finset.sum_le_sum (fun Q hQ => ?_)
          have hQO := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).1
          have hQ5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2
          have hdiff2 : (O0 \ Q).card = 2 := by rw [Finset.card_sdiff_of_subset hQO, card_O0, hQ5]
          rcases Finset.card_eq_two.mp hdiff2 with ⟨u, w, huw, hdiff_eq⟩
          have huO : u ∈ O0 := (Finset.mem_sdiff.mp (hdiff_eq ▸ Finset.mem_insert_self u {w})).1
          have hwO : w ∈ O0 := (Finset.mem_sdiff.mp (hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).1
          have hunotQ : u ∉ Q := (Finset.mem_sdiff.mp (hdiff_eq ▸ Finset.mem_insert_self u {w})).2
          have hwnotQ : w ∉ Q := (Finset.mem_sdiff.mp (hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).2
          set Iu := R_O.filter (fun e => u ∈ e)
          set Iw := R_O.filter (fun e => w ∈ e)
          have hI_inter_le1 : (Iu ∩ Iw).card ≤ 1 := by
            have hsub : Iu ∩ Iw ⊆ {s(u, w)} := by
              intro e he
              have hue := (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2
              have hwe := (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2
              rw [Finset.mem_singleton]
              induction e using Sym2.ind with
              | _ a b =>
                rcases Sym2.mem_iff.mp hue with rfl | rfl <;> rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact absurd rfl huw
                · rfl
                · exact Sym2.eq_swap
                · exact absurd rfl huw
            exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
          have hI_union : 3 ≤ (Iu ∪ Iw).card := by
            have := Finset.card_union_add_card_inter Iu Iw
            rw [h2reg u huO, h2reg w hwO] at this; omega
          have hdisj : Disjoint (cliqueEdges Q ∩ R_O) (Iu ∪ Iw) := by
            rw [Finset.disjoint_left]
            intro e he1 he2
            rcases mem_cliqueEdges_iff.mp (Finset.mem_inter.mp he1).1 with ⟨a, haQ, b, hbQ, _, rfl⟩
            rcases Finset.mem_union.mp he2 with h1 | h2
            · rcases Sym2.mem_iff.mp (Finset.mem_filter.mp h1).2 with rfl | rfl
              · exact hunotQ haQ
              · exact hunotQ hbQ
            · rcases Sym2.mem_iff.mp (Finset.mem_filter.mp h2).2 with rfl | rfl
              · exact hwnotQ haQ
              · exact hwnotQ hbQ
          have hsubR : (cliqueEdges Q ∩ R_O) ∪ (Iu ∪ Iw) ⊆ R_O :=
            Finset.union_subset Finset.inter_subset_right (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          have hle4 : (cliqueEdges Q ∩ R_O).card ≤ 4 := by
            have := Finset.card_le_card hsubR
            rw [Finset.card_union_of_disjoint hdisj, hRO_card] at this; omega
          exact Nat.pow_le_pow_right (by omega) hle4
      _ = ((O0.powersetCard 5).filter (fun Q => v0 ∈ Q)).card * 16 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 240 := by
          have hc : ((O0.powersetCard 5).filter (fun Q => v0 ∈ Q)).card = 15 := by
            have h1 : (O0.powersetCard 5).filter (fun Q => v0 ∈ Q) =
                (O0.powersetCard 5).filter (fun Q => ({v0} : Finset V) ⊆ Q) := by
              congr 1; ext Q; simp
            rw [h1, card_powersetCard_superset_le (Finset.singleton_subset_iff.mpr hv0) 5 (by simp), card_O0, Finset.card_singleton]
            decide
          rw [hc]
  -- 3) Convexity bound on A ∈ (O0.powersetCard 4).filter (v0 ∈ ·):
  -- Every A has |cliqueEdges A ∩ R_O| ≤ 4, and at most ONE A has |cliqueEdges A ∩ R_O| = 4!
  set 𝒜0 := (O0.powersetCard 4).filter (fun A => v0 ∈ A)
  have h𝒜0_card : 𝒜0.card = 20 := by
    have h1 : 𝒜0 = (O0.powersetCard 4).filter (fun A => ({v0} : Finset V) ⊆ A) := by
      ext A; simp [𝒜0]
    rw [h1, card_powersetCard_superset_le (Finset.singleton_subset_iff.mpr hv0) 4 (by simp), card_O0, Finset.card_singleton]
    decide
  -- Handshaking inside any A ∈ 𝒜0: 2 * |E(A) ∩ R_O| ≤ ∑_{v ∈ A} deg(v) = 8, so |E(A) ∩ R_O| ≤ 4;
  -- Equality = 4 implies NO edge of R_O leaves A!
  have hA_le4_and_closed : ∀ A ∈ 𝒜0, (cliqueEdges A ∩ R_O).card ≤ 4 ∧
      ((cliqueEdges A ∩ R_O).card = 4 → ∀ e ∈ R_O, ∀ v ∈ A, v ∈ e → e ∈ cliqueEdges A) := by
    intro A hA
    have hAO := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
    have hA4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    have hdeg_sum : ∑ v ∈ A, (R_O.filter (fun e => v ∈ e)).card = 8 := by
      rw [Finset.sum_congr rfl (fun v hv => h2reg v (hAO hv)), Finset.sum_const, hA4, smul_eq_mul]
    have hdouble : ∑ v ∈ A, (R_O.filter (fun e => v ∈ e)).card =
        ∑ e ∈ R_O, (A.filter (fun v => v ∈ e)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    have he_in_A : ∀ e ∈ R_O, (A.filter (fun v => v ∈ e)).card = 2 ↔ e ∈ cliqueEdges A := by
      intro e he
      rcases mem_cliqueEdges_iff.mp (hRO he) with ⟨a, _, b, _, hab, rfl⟩
      have hfilt : A.filter (fun v => v ∈ s(a, b)) = A ∩ {a, b} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_inter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      rw [hfilt]
      constructor
      · intro hc2
        have hsub : ({a, b} : Finset V) ⊆ A := by
          have := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_pair hab, hc2])
          rw [← this]; exact Finset.inter_subset_left
        exact sym2_mk_mem_cliqueEdges (hsub (by simp)) (hsub (by simp)) hab
      · intro heA
        rcases mem_cliqueEdges_iff.mp heA with ⟨c, hcA, d, hdA, _, hEq⟩
        rw [Sym2.eq_iff] at hEq
        have haA : a ∈ A := by rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hcA; exact h2 ▸ hdA
        have hbA : b ∈ A := by rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hdA; exact h1 ▸ hcA
        rw [Finset.inter_eq_right.mpr (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'; exact haA; rw [Finset.mem_singleton.mp hx']; exact hbA),
            Finset.card_pair hab]
    have hsplit_sum : 2 * (cliqueEdges A ∩ R_O).card +
        ∑ e ∈ R_O \ cliqueEdges A, (A.filter (fun v => v ∈ e)).card = 8 := by
      rw [← hdeg_sum, hdouble]
      have hpart := (Finset.sum_filter_add_sum_filter_not R_O (fun e => e ∈ cliqueEdges A)
        (fun e => (A.filter (fun v => v ∈ e)).card)).symm
      rw [hpart]
      have h1 : R_O.filter (fun e => e ∈ cliqueEdges A) = cliqueEdges A ∩ R_O := by
        ext e; simp [and_comm]
      have h2 : R_O.filter (fun e => e ∉ cliqueEdges A) = R_O \ cliqueEdges A := by
        ext e; simp
      rw [h1, h2]
      congr 1
      symm
      calc ∑ e ∈ cliqueEdges A ∩ R_O, (A.filter (fun v => v ∈ e)).card
          = ∑ _e ∈ cliqueEdges A ∩ R_O, 2 :=
            Finset.sum_congr rfl (fun e he => (he_in_A e (Finset.mem_inter.mp he).2).mpr (Finset.mem_inter.mp he).1)
        _ = 2 * (cliqueEdges A ∩ R_O).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    refine ⟨by omega, fun h4 e heR v hvA hve => ?_⟩
    by_contra hnotA
    have hge1 : 1 ≤ (A.filter (fun u => u ∈ e)).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvA, hve⟩⟩
    have hsum_pos : 1 ≤ ∑ e' ∈ R_O \ cliqueEdges A, (A.filter (fun u => u ∈ e')).card :=
      hge1.trans (Finset.single_le_sum (f := fun e' => (A.filter (fun u => u ∈ e')).card) (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨heR, hnotA⟩))
    omega
  -- At most ONE A ∈ 𝒜0 has (cliqueEdges A ∩ R_O).card = 4!
  -- Proof: if A1 ≠ A2 both have card = 4, then A1 ∩ A2 is nonempty (contains v0), closed under R_O-neighbors,
  -- and has card ≤ 3. Since every vertex in A1 ∩ A2 has deg = 2 and all its R_O-edges stay in A1 ∩ A2,
  -- (A1 ∩ A2).card = 3 (triangle, 3 edges) and A1 \ (A1 ∩ A2) has 1 vertex with deg = 2 all inside A1 \ (A1 ∩ A2), impossible!
  have hat_most_one4 : (𝒜0.filter (fun A => (cliqueEdges A ∩ R_O).card = 4)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro A1 h1 A2 h2
    have hA1 := (Finset.mem_filter.mp h1).1
    have hA2 := (Finset.mem_filter.mp h2).1
    have hc1 := (Finset.mem_filter.mp h1).2
    have hc2 := (Finset.mem_filter.mp h2).2
    have hcl1 := (hA_le4_and_closed A1 hA1).2 hc1
    have hcl2 := (hA_le4_and_closed A2 hA2).2 hc2
    -- Any vertex in A1 \ A2 has deg 2, and all its R_O-edges stay in A1 AND stay outside A2 (else an endpoint in A2 pulls it into A2!).
    -- So A1 \ A2 is closed under R_O-edges, hence has card = 0 or card ≥ 3!
    -- Since v0 ∈ A1 ∩ A2, (A1 \ A2).card ≤ 3. If (A1 \ A2).card = 3, then A1 ∩ A2 = {v0} is closed under R_O-edges, impossible (deg v0 = 2)!
    -- Thus (A1 \ A2).card = 0, so A1 ⊆ A2, hence A1 = A2!
    have hsub : A1 ⊆ A2 := by
      by_contra hnsub
      have hpos : 0 < (A1 \ A2).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hnsub)
      have hle3 : (A1 \ A2).card ≤ 3 := by
        have hv01 : v0 ∈ A1 := (Finset.mem_filter.mp hA1).2
        have hv02 : v0 ∈ A2 := (Finset.mem_filter.mp hA2).2
        have hsub_er : A1 \ A2 ⊆ A1.erase v0 := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hv02), (Finset.mem_sdiff.mp hx).1⟩
        have := Finset.card_le_card hsub_er
        rw [Finset.card_erase_of_mem hv01, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA1).1).2] at this
        exact this
      -- Every vertex in A1 \ A2 has both its R_O-neighbors inside A1 \ A2 -> (A1 \ A2).card ≥ 3!
      have hge3 : 3 ≤ (A1 \ A2).card := by
        rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
        have hx1 : x ∈ A1 := (Finset.mem_sdiff.mp hx).1
        have hxO : x ∈ O0 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA1).1).1 hx1
        have hdegx : (R_O.filter (fun e => x ∈ e)).card = 2 := h2reg x hxO
        rcases Finset.card_eq_two.mp hdegx with ⟨e1, e2, he12, hfeq⟩
        have hmem1 : e1 ∈ R_O ∧ x ∈ e1 := Finset.mem_filter.mp (hfeq ▸ Finset.mem_insert_self e1 {e2})
        have hmem2 : e2 ∈ R_O ∧ x ∈ e2 := Finset.mem_filter.mp (hfeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e2))
        -- Extract the other endpoints y1, y2 of e1, e2; both are in A1 \ A2 and distinct from x and each other!
        have he1A1 : e1 ∈ cliqueEdges A1 := hcl1 e1 hmem1.1 x hx1 hmem1.2
        have he2A1 : e2 ∈ cliqueEdges A1 := hcl1 e2 hmem2.1 x hx1 hmem2.2
        have hget : ∀ e, e ∈ R_O → x ∈ e → e ∈ cliqueEdges A1 → ∃ y ∈ A1 \ A2, y ≠ x ∧ e = s(x, y) := by
          intro e heR hxe heA1
          rcases mem_cliqueEdges_iff.mp heA1 with ⟨a, ha1, b, hb1, hab, rfl⟩
          have hnotA2 : ∀ y, y ∈ s(a, b) → y ∉ A2 := by
            intro y hy hy2
            have heA2 := hcl2 s(a, b) heR y hy2 hy
            rcases mem_cliqueEdges_iff.mp heA2 with ⟨c, hc2, d, hd2, _, hEq⟩
            rw [Sym2.eq_iff] at hEq
            rcases Sym2.mem_iff.mp hxe with rfl | rfl
            · have hx2 : x ∈ A2 := by rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hc2; exact h2 ▸ hd2
              exact (Finset.mem_sdiff.mp hx).2 hx2
            · have hx2 : x ∈ A2 := by rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hd2; exact h1 ▸ hc2
              exact (Finset.mem_sdiff.mp hx).2 hx2
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact ⟨b, Finset.mem_sdiff.mpr ⟨hb1, hnotA2 b (Sym2.mem_mk_right x b)⟩, hab.symm, rfl⟩
          · exact ⟨a, Finset.mem_sdiff.mpr ⟨ha1, hnotA2 a (Sym2.mem_mk_left a x)⟩, hab, Sym2.eq_swap⟩
        rcases hget e1 hmem1.1 hmem1.2 he1A1 with ⟨y1, hy1, hy1x, he1_eq⟩
        rcases hget e2 hmem2.1 hmem2.2 he2A1 with ⟨y2, hy2, hy2x, he2_eq⟩
        have hy12 : y1 ≠ y2 := fun h => he12 (by rw [he1_eq, he2_eq, h])
        have hsub3 : ({x, y1, y2} : Finset V) ⊆ A1 \ A2 := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hc3 : ({x, y1, y2} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hy1x.symm, hy2x.symm]), Finset.card_pair hy12]
        exact hc3 ▸ Finset.card_le_card hsub3
      -- So (A1 \ A2).card = 3, meaning A1 ∩ A2 = {v0}!
      have hcard_inter : (A1 ∩ A2).card = 1 := by
        have := Finset.card_sdiff_add_card_inter A1 A2
        rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA1).1).2] at this; omega
      -- But v0 has 2 R_O-edges, so at least 1 neighbor y ≠ v0 lies in A1 ∩ A2 (since both A1, A2 are closed)!
      have hdeg0 : (R_O.filter (fun e => v0 ∈ e)).card = 2 := h2reg v0 hv0
      rcases Finset.card_pos.mp (by omega : 0 < (R_O.filter (fun e => v0 ∈ e)).card) with ⟨e0, he0⟩
      have he0R := (Finset.mem_filter.mp he0).1
      have hv0e0 := (Finset.mem_filter.mp he0).2
      have he0A1 := hcl1 e0 he0R v0 (Finset.mem_filter.mp hA1).2 hv0e0
      have he0A2 := hcl2 e0 he0R v0 (Finset.mem_filter.mp hA2).2 hv0e0
      rcases mem_cliqueEdges_iff.mp he0A1 with ⟨a, ha1, b, hb1, hab, rfl⟩
      rcases mem_cliqueEdges_iff.mp he0A2 with ⟨c, hc2, d, hd2, _, hEq⟩
      rw [Sym2.eq_iff] at hEq
      have ha2 : a ∈ A2 := by rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hc2; exact h2 ▸ hd2
      have hb2 : b ∈ A2 := by rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hd2; exact h1 ▸ hc2
      have h2le : 2 ≤ (A1 ∩ A2).card := by
        rw [← Finset.card_pair hab]
        exact Finset.card_le_card (by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_inter.mpr ⟨ha1, ha2⟩
          · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hb1, hb2⟩)
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by
      rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA1).1).2,
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA2).1).2])
  -- Compute ∑ A ∈ 𝒜0, (cliqueEdges A ∩ R_O).card = 40!
  have hsum_edges : ∑ A ∈ 𝒜0, (cliqueEdges A ∩ R_O).card = 40 := by
    have hswap : ∑ A ∈ 𝒜0, (cliqueEdges A ∩ R_O).card =
        ∑ e ∈ R_O, (𝒜0.filter (fun A => e ∈ cliqueEdges A)).card := by
      have : ∀ A ∈ 𝒜0, (cliqueEdges A ∩ R_O).card = ∑ e ∈ R_O, if e ∈ cliqueEdges A then 1 else 0 := by
        intro A _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext e; simp [and_comm]
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one])
    rw [hswap]
    have he_cnt : ∀ e ∈ R_O, (𝒜0.filter (fun A => e ∈ cliqueEdges A)).card = if v0 ∈ e then 10 else 4 := by
      intro e he
      rcases mem_cliqueEdges_iff.mp (hRO he) with ⟨a, haO, b, hbO, hab, rfl⟩
      have hfilt : 𝒜0.filter (fun A => s(a, b) ∈ cliqueEdges A) =
          (O0.powersetCard 4).filter (fun A => ({v0, a, b} : Finset V) ⊆ A) := by
        ext A
        simp only [𝒜0, Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        constructor
        · rintro ⟨⟨hA4, hv0A⟩, heA⟩
          rcases mem_cliqueEdges_iff.mp heA with ⟨c, hc, d, hd, _, hEq⟩
          rw [Sym2.eq_iff] at hEq
          have haA : a ∈ A := by rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hc; exact h2 ▸ hd
          have hbA : b ∈ A := by rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hd; exact h1 ▸ hc
          exact ⟨hA4, hv0A, haA, hbA⟩
        · rintro ⟨hA4, hv0A, haA, hbA⟩
          exact ⟨⟨hA4, hv0A⟩, sym2_mk_mem_cliqueEdges haA hbA hab⟩
      rw [hfilt]
      have hsubO : ({v0, a, b} : Finset V) ⊆ O0 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      by_cases hv0e : v0 ∈ s(a, b)
      · simp only [hv0e, ↓reduceIte]
        have hc2 : ({v0, a, b} : Finset V).card = 2 := by
          rcases Sym2.mem_iff.mp hv0e with rfl | rfl
          · rw [Finset.insert_eq_of_mem (by simp), Finset.card_pair hab]
          · rw [Finset.insert_eq_of_mem (by simp), Finset.card_pair hab]
        rw [card_powersetCard_superset_le hsubO 4 (by omega), card_O0, hc2]; decide
      · simp only [hv0e, ↓reduceIte]
        have hva : v0 ≠ a := fun h => hv0e (h ▸ Sym2.mem_mk_left a b)
        have hvb : v0 ≠ b := fun h => hv0e (h ▸ Sym2.mem_mk_right a b)
        have hc3 : ({v0, a, b} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hva, hvb]), Finset.card_pair hab]
        rw [card_powersetCard_superset_le hsubO 4 (by omega), card_O0, hc3]; decide
    rw [Finset.sum_congr rfl he_cnt, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, h2reg v0 hv0]
    have hnot : (R_O.filter (fun e => v0 ∉ e)).card = 5 := by
      have h1 := Finset.sum_filter_add_sum_filter_not R_O (fun e => v0 ∈ e) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, h2reg v0 hv0, hRO_card] at h1; omega
    rw [hnot]
  -- Apply convexity: 3 * 2^k ≤ 3 + 7*k + (if k = 4 then 17 else 0) for k ≤ 4!
  have hconv : 3 * ∑ A ∈ 𝒜0, 2 ^ (cliqueEdges A ∩ R_O).card ≤ 357 := by
    rw [Finset.mul_sum]
    calc ∑ A ∈ 𝒜0, 3 * 2 ^ (cliqueEdges A ∩ R_O).card
        ≤ ∑ A ∈ 𝒜0, (3 + 7 * (cliqueEdges A ∩ R_O).card + if (cliqueEdges A ∩ R_O).card = 4 then 17 else 0) := by
          refine Finset.sum_le_sum (fun A hA => ?_)
          have hle4 := (hA_le4_and_closed A hA).1
          interval_cases h : (cliqueEdges A ∩ R_O).card <;> decide
      _ = ∑ _A ∈ 𝒜0, 3 + 7 * ∑ A ∈ 𝒜0, (cliqueEdges A ∩ R_O).card +
            ∑ A ∈ 𝒜0, (if (cliqueEdges A ∩ R_O).card = 4 then 17 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 𝒜0.card * 3 + 7 * 40 + (𝒜0.filter (fun A => (cliqueEdges A ∩ R_O).card = 4)).card * 17 := by
          rw [Finset.sum_const, smul_eq_mul, hsum_edges, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ ≤ 357 := by rw [h𝒜0_card]; omega
  omega

/-! ### Star `K_{1,6}` case for `rO = 6, d0 = 6` (1-step `guarded`) -/

lemma star_r6_guarded {v0 : V} (hv0 : v0 ∈ O0) {s0 : V} (hs0 : s0 ∈ S0) {F : Finset E}
    (hFK : F ⊆ K11) (hdisj : Disjoint F (cliqueEdges S0))
    (hR_eq : K11 \ (F ∪ cliqueEdges S0) = insert s(s0, v0) ((O0.erase v0).image (fun u => s(v0, u)))) :
    guarded S0 F.card false F (cliqueEdges S0) := by
  -- F.card = 55 - 6 - 7 = 42 ≥ 2, so we can unfold `guarded` twice!
  have hR_card : (K11 \ (F ∪ cliqueEdges S0)).card = 7 := by
    rw [hR_eq]
    have hnot : s(s0, v0) ∉ (O0.erase v0).image (fun u => s(v0, u)) := by
      intro h; rcases Finset.mem_image.mp h with ⟨u, hu, hEq⟩
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨hs, _⟩ | ⟨_, hs⟩
      · exact Finset.disjoint_left.mp disjoint_S0_O0 hs0 (hs ▸ hv0)
      · exact Finset.disjoint_left.mp disjoint_S0_O0 hs0 (hs.symm ▸ Finset.mem_of_mem_erase hu)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn, card_O0_erase hv0]
    intro u1 _ u2 _ hEq; rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hF_card : F.card = 42 := by
    have hsub : F ∪ cliqueEdges S0 ⊆ K11 := Finset.union_subset hFK (cliqueEdges_subset_K11 S0)
    have hsdiff := Finset.card_sdiff_of_subset hsub
    rw [Finset.card_union_of_disjoint hdisj, card_K11, card_cliqueEdges_S0] at hsdiff
    omega
  -- Blue plays e12 = s(equiv6 hv0 0, equiv6 hv0 1) ∈ F!
  set u0 := (equiv6 hv0 0).1
  set u1 := (equiv6 hv0 1).1
  have hu0 : u0 ∈ O0.erase v0 := (equiv6 hv0 0).2
  have hu1 : u1 ∈ O0.erase v0 := (equiv6 hv0 1).2
  have hu01 : u0 ≠ u1 := fun h => by
    have : (0 : Fin 6) = 1 := (equiv6 hv0).injective (Subtype.ext h)
    exact absurd this (by decide)
  set e12 : E := s(u0, u1)
  have he12_K : e12 ∈ K11 := sym2_mk_mem_K11 hu01
  have he12_notS : e12 ∉ cliqueEdges S0 := fun h =>
    Finset.disjoint_left.mp disjoint_cliqueEdges_S0_O0 h
      (sym2_mk_mem_cliqueEdges (Finset.mem_of_mem_erase hu0) (Finset.mem_of_mem_erase hu1) hu01)
  have he12_notR : e12 ∉ K11 \ (F ∪ cliqueEdges S0) := by
    rw [hR_eq]
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact Finset.disjoint_left.mp disjoint_S0_O0 hs0 (ha ▸ Finset.mem_of_mem_erase hu0)
      · exact Finset.disjoint_left.mp disjoint_S0_O0 hs0 (hb.symm ▸ Finset.mem_of_mem_erase hu1)
    · rcases Finset.mem_image.mp h2 with ⟨u, _, hEq⟩
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (Finset.mem_erase.mp hu0).1 h1.symm
      · exact (Finset.mem_erase.mp hu1).1 h1.symm
  have he12_F : e12 ∈ F := by
    by_contra hnot
    exact he12_notR (Finset.mem_sdiff.mpr ⟨he12_K, fun h => (Finset.mem_union.mp h).elim hnot he12_notS⟩)
  -- Unfold guarded twice: F.card = 42 = 40 + 1 + 1
  rw [hF_card]
  refine guarded_two_step (n := 40) he12_F (fun eRed heRed => ?_)
  set F1 := (F.erase e12).erase eRed
  set B1 := insert e12 (cliqueEdges S0)
  have hB1_sub : cliqueEdges S0 ⊆ B1 := Finset.subset_insert _ _
  have heRed_F : eRed ∈ F := Finset.mem_of_mem_erase heRed
  have heRed_ne : eRed ≠ e12 := (Finset.mem_erase.mp heRed).1
  have heRed_notS : eRed ∉ cliqueEdges S0 := Finset.disjoint_left.mp hdisj heRed_F
  -- Helper: any cross edge (s, v) with v ∈ O0.erase v0 is in F
  have hcross_F : ∀ s ∈ S0, ∀ v ∈ O0.erase v0, s(s, v) ∈ F := by
    intro s hs v hv
    by_contra hnot
    have hmem : s(s, v) ∈ K11 \ (F ∪ cliqueEdges S0) :=
      Finset.mem_sdiff.mpr ⟨cross_edge_mem_K11 hs (Finset.mem_of_mem_erase hv),
        fun h => (Finset.mem_union.mp h).elim hnot (cross_edge_not_mem_cliqueEdges_S0 (Finset.mem_of_mem_erase hv))⟩
    rw [hR_eq] at hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨_, hvEq⟩ | ⟨hbad, _⟩
      · exact (Finset.mem_erase.mp hv).1 hvEq
      · exact Finset.disjoint_left.mp disjoint_S0_O0 hs (hbad ▸ hv0)
    · rcases Finset.mem_image.mp h2 with ⟨u, hu, hEq⟩
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp disjoint_S0_O0 hs (h1 ▸ hv0)
      · exact Finset.disjoint_left.mp disjoint_S0_O0 hs (h2 ▸ Finset.mem_of_mem_erase hu)
  -- Split on whether eRed ∈ cliqueEdges O0 or eRed is a cross edge!
  rcases edge_K11_trichotomy (hFK heRed_F) with hS | hO | ⟨sR, hsR, vR, hvR, heRed_eq⟩
  · exact absurd hS heRed_notS
  · -- Case 1: eRed ∈ cliqueEdges O0!
    -- Since all edges touching v0 are in R, eRed ∈ cliqueEdges (O0.erase v0), so eRed = s(equiv6 a, equiv6 b)!
    right -- boardSafe S0 false F1 B1
    have hv0_not_eRed : v0 ∉ eRed := by
      intro hv0e
      rcases mem_cliqueEdges_iff.mp hO with ⟨a, haO, b, hbO, hab, rfl⟩
      have hmemR : s(a, b) ∈ K11 \ (F ∪ cliqueEdges S0) := by
        rw [hR_eq]
        rcases Sym2.mem_iff.mp hv0e with rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hab.symm, hbO⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hab, haO⟩, Sym2.eq_swap⟩)
      exact (Finset.mem_sdiff.mp hmemR).2 (Finset.mem_union.mpr (Or.inl heRed_F))
    rcases mem_cliqueEdges_iff.mp hO with ⟨a, haO, b, hbO, hab, heRed_ab⟩
    have ha_er : a ∈ O0.erase v0 := Finset.mem_erase.mpr ⟨fun h => hv0_not_eRed (heRed_ab ▸ h ▸ Sym2.mem_mk_left a b), haO⟩
    have hb_er : b ∈ O0.erase v0 := Finset.mem_erase.mpr ⟨fun h => hv0_not_eRed (heRed_ab ▸ h ▸ Sym2.mem_mk_right a b), hbO⟩
    set ia : Fin 6 := (equiv6 hv0).symm ⟨a, ha_er⟩
    set ib : Fin 6 := (equiv6 hv0).symm ⟨b, hb_er⟩
    have hiab : ia ≠ ib := fun h => hab (congrArg Subtype.val ((equiv6 hv0).symm.injective h))
    have hne01 : s(ia, ib) ≠ s((0 : Fin 6), 1) := by
      intro hEq
      apply heRed_ne
      rw [← heRed_ab]
      have hae : (equiv6 hv0 ia).1 = a := by simp [ia]
      have hbe : (equiv6 hv0 ib).1 = b := by simp [ib]
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hae, ← hbe, h1, h2]
      · rw [← hae, ← hbe, h1, h2, Sym2.eq_swap]
    rcases matchings6_exists_pair_not01 ia ib hiab hne01 with ⟨M, hM, ⟨pR, hpRM, hpReq⟩, hM_no01⟩
    have hcross_F1 : ∀ s ∈ S0, ∀ v ∈ O0.erase v0, s(s, v) ∈ F1 := by
      intro s hs v hv
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hcross_F s hs v hv⟩⟩
      · intro hEq; exact cross_edge_not_mem_cliqueEdges_O0 hs (hEq ▸ hO)
      · intro hEq
        have he12_O : e12 ∈ cliqueEdges O0 :=
          sym2_mk_mem_cliqueEdges (Finset.mem_of_mem_erase hu0) (Finset.mem_of_mem_erase hu1) hu01
        exact cross_edge_not_mem_cliqueEdges_O0 hs (hEq ▸ he12_O)
    refine ⟨hB1_sub, ?_⟩
    rw [univ_sdiff_S0]
    refine ⟨liftM6 hv0 M, ∅, familyA hv0 M, familyA_subset hv0, liftM6_validPairing hv0 hcross_F1 hM,
      ⟨by simp, by simp⟩, familyA_covers_any_B hv0 hM, ?_, by simp⟩
    -- Compute mixedPot O0 (familyA hv0 M) (F1 ∩ cliqueEdges O0) B1 ∅ ≤ 784 < 1024!
    -- Wait: K_alive has 6 sets in (O0.erase v0) (of which 2 avoid e12, each has ≤ 1 edge eRed → ≤ 2)
    -- plus 2 sets in familyK5v0 avoiding e12 (each has ≤ 4 + 1 = 5 edges → ≤ 32? Wait: 4 star edges + eRed = 5 → 32, 2*32 = 64!),
    -- and A_alive has 6 sets avoiding e12, NONE of which contain eRed (because M pairs ia, ib!!), so each has 3 star edges → 2^3 = 8!
    -- TOTAL ≤ 4 + 64 + 16 * (6 * 8) = 68 + 768 = 836 < 1024!!
    have hFO1_diff : ∀ Q : Finset V, Q ⊆ O0 → e12 ∉ cliqueEdges Q →
        cliqueEdges Q \ ((F1 ∩ cliqueEdges O0) \ pairEdges ∅) ⊆
          insert eRed ((O0.erase v0).image (fun u => s(v0, u))) ∩ cliqueEdges Q := by
      intro Q hQO he12not e he
      simp only [pairEdges, Finset.biUnion_empty, Finset.sdiff_empty, Finset.mem_sdiff,
        Finset.mem_inter] at he
      rcases he with ⟨heQ, hnotF1⟩
      refine Finset.mem_inter.mpr ⟨?_, heQ⟩
      by_cases hEqR : e = eRed
      · exact hEqR ▸ Finset.mem_insert_self _ _
      · have heO : e ∈ cliqueEdges O0 := cliqueEdges_subset_of_subset hQO heQ
        have hene12 : e ≠ e12 := fun h => he12not (h ▸ heQ)
        have henotF : e ∉ F := fun hF =>
          hnotF1 ⟨Finset.mem_erase.mpr ⟨hEqR, Finset.mem_erase.mpr ⟨hene12, hF⟩⟩, heO⟩
        have heR : e ∈ K11 \ (F ∪ cliqueEdges S0) :=
          Finset.mem_sdiff.mpr ⟨cliqueEdges_subset_K11 O0 heO,
            fun h => (Finset.mem_union.mp h).elim henotF (Finset.disjoint_left.mp disjoint_cliqueEdges_S0_O0.symm heO)⟩
        rw [hR_eq] at heR
        rcases Finset.mem_insert.mp heR with hbad | hstar
        · exact absurd (hbad ▸ heO) (cross_edge_not_mem_cliqueEdges_O0 hs0)
        · exact Finset.mem_insert_of_mem hstar
    unfold mixedPot
    have hK_sub : (O0.powersetCard 5).filter (fun Q => alive B1 ∅ Q ∧ ∀ A ∈ familyA hv0 M, ¬ A ⊆ Q) ⊆
        ((O0.erase v0).powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q) ∪
        (familyK5v0 hv0 M).filter (fun Q => e12 ∉ cliqueEdges Q) := by
      intro Q hQ
      rw [Finset.mem_filter] at hQ
      have halS : alive (cliqueEdges S0) ∅ Q := ⟨fun e he heS => hQ.2.1.1 e he (hB1_sub heS), by simp⟩
      have he12n : e12 ∉ cliqueEdges Q := fun h => hQ.2.1.1 e12 h (Finset.mem_insert_self _ _)
      have hmem : Q ∈ (O0.erase v0).powersetCard 5 ∪ familyK5v0 hv0 M := by
        rw [← surviving_K5_split hv0 hM]
        exact Finset.mem_filter.mpr ⟨hQ.1, halS, hQ.2.2⟩
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, he12n⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, he12n⟩)
    have hK_sum_le : ∑ Q ∈ (O0.powersetCard 5).filter (fun Q => alive B1 ∅ Q ∧ ∀ A ∈ familyA hv0 M, ¬ A ⊆ Q),
        2 ^ (cliqueEdges Q \ ((F1 ∩ cliqueEdges O0) \ pairEdges ∅)).card ≤ 80 := by
      refine (Finset.sum_le_sum_of_subset hK_sub).trans ?_
      rw [Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (disjoint_K5_split hv0))]
      have hp1 : ∑ Q ∈ ((O0.erase v0).powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q),
          2 ^ (cliqueEdges Q \ ((F1 ∩ cliqueEdges O0) \ pairEdges ∅)).card ≤ 16 := by
        calc _ ≤ ∑ _Q ∈ ((O0.erase v0).powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q), 2 := by
              refine Finset.sum_le_sum (fun Q hQ => ?_)
              have hQe := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).1
              have he12n := (Finset.mem_filter.mp hQ).2
              have hsub1 : cliqueEdges Q \ ((F1 ∩ cliqueEdges O0) \ pairEdges ∅) ⊆ {eRed} := by
                intro e he
                have hmem := hFO1_diff Q (hQe.trans (Finset.erase_subset _ _)) he12n he
                rcases Finset.mem_insert.mp (Finset.mem_inter.mp hmem).1 with rfl | hstar
                · exact Finset.mem_singleton_self _
                · rcases Finset.mem_image.mp hstar with ⟨u, _, rfl⟩
                  rcases mem_cliqueEdges_iff.mp (Finset.mem_inter.mp hmem).2 with ⟨x, hxQ, y, hyQ, _, hEq⟩
                  rw [Sym2.eq_iff] at hEq
                  have hv0Q : v0 ∈ Q := by rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hxQ; exact h2 ▸ hyQ
                  exact absurd rfl (Finset.mem_erase.mp (hQe hv0Q)).1
              exact Nat.pow_le_pow_right (by omega) ((Finset.card_le_card hsub1).trans (Finset.card_singleton _).le)
          _ ≤ 6 * 2 := by
              rw [Finset.sum_const, smul_eq_mul]
              have hle6 : (((O0.erase v0).powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q)).card ≤ 6 := by
                refine (Finset.card_filter_le _ _).trans ?_
                rw [Finset.card_powersetCard, card_O0_erase hv0]; decide
              omega
          _ ≤ 16 := by omega
      have hp2 : ∑ Q ∈ (familyK5v0 hv0 M).filter (fun Q => e12 ∉ cliqueEdges Q),
          2 ^ (cliqueEdges Q \ ((F1 ∩ cliqueEdges O0) \ pairEdges ∅)).card ≤ 64 := by
        have hcard2 : ((familyK5v0 hv0 M).filter (fun Q => e12 ∉ cliqueEdges Q)).card ≤ 2 := by
          unfold familyK5v0
          let f : Finset (Fin 6) → Finset V := fun K => insert v0 (K.image (fun i => (equiv6 hv0 i).1))
          have hsub : (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter (fun K => m6NoSub3 M K = true)
              |>.image f).filter (fun Q => e12 ∉ cliqueEdges Q) ⊆
              (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter
                (fun K => m6NoSub3 M K = true ∧ ¬ ((0 : Fin 6) ∈ K ∧ (1 : Fin 6) ∈ K))).image f := by
            intro Q hQ
            simp only [Finset.mem_filter, Finset.mem_image] at hQ ⊢
            rcases hQ with ⟨⟨K, ⟨hK4, hno⟩, rfl⟩, he12n⟩
            refine ⟨K, ⟨hK4, hno, ?_⟩, rfl⟩
            rintro ⟨h0K, h1K⟩
            exact he12n (sym2_mk_mem_cliqueEdges
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h0K))
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h1K)) hu01)
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [(matchings6_star_surv_bounds M hM hM_no01).2]))
        calc _ ≤ ∑ _Q ∈ (familyK5v0 hv0 M).filter (fun Q => e12 ∉ cliqueEdges Q), 32 := by
              refine Finset.sum_le_sum (fun Q hQ => ?_)
              have hQmem := (Finset.mem_filter.mp hQ).1
              have he12n := (Finset.mem_filter.mp hQ).2
              simp only [familyK5v0, Finset.mem_image, Finset.mem_filter] at hQmem
              rcases hQmem with ⟨K, ⟨hK4, _⟩, rfl⟩
              have hQO : insert v0 (K.image (fun i => (equiv6 hv0 i).1)) ⊆ O0 := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hv0
                · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩; exact Finset.mem_of_mem_erase (equiv6 hv0 i).2
              have hsub5 : cliqueEdges (insert v0 (K.image (fun i => (equiv6 hv0 i).1))) \ ((F1 ∩ cliqueEdges O0) \ pairEdges ∅) ⊆
                  insert eRed ((K.image (fun i => (equiv6 hv0 i).1)).image (fun u => s(v0, u))) := by
                intro e he
                have hmem := hFO1_diff _ hQO he12n he
                rcases Finset.mem_insert.mp (Finset.mem_inter.mp hmem).1 with rfl | hstar
                · exact Finset.mem_insert_self _ _
                · rcases Finset.mem_image.mp hstar with ⟨u, huEr, rfl⟩
                  rcases mem_cliqueEdges_iff.mp (Finset.mem_inter.mp hmem).2 with ⟨x, hxQ, y, hyQ, _, hEq⟩
                  rw [Sym2.eq_iff] at hEq
                  have huQ : u ∈ insert v0 (K.image (fun i => (equiv6 hv0 i).1)) := by
                    rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hyQ; exact h1 ▸ hxQ
                  have huK : u ∈ K.image (fun i => (equiv6 hv0 i).1) := by
                    rcases Finset.mem_insert.mp huQ with hbad | hok
                    · exact absurd hbad (Finset.mem_erase.mp huEr).1
                    · exact hok
                  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huK)
              have hle5 : (cliqueEdges (insert v0 (K.image (fun i => (equiv6 hv0 i).1))) \ ((F1 ∩ cliqueEdges O0) \ pairEdges ∅)).card ≤ 5 := by
                refine (Finset.card_le_card hsub5).trans ?_
                refine (Finset.card_insert_le _ _).trans ?_
                have : ((K.image (fun i => (equiv6 hv0 i).1)).image (fun u => s(v0, u))).card ≤ 4 :=
                  Finset.card_image_le.trans (Finset.card_image_le.trans (Finset.mem_powersetCard.mp hK4).2.le)
                omega
              exact Nat.pow_le_pow_right (by omega) hle5
          _ = ((familyK5v0 hv0 M).filter (fun Q => e12 ∉ cliqueEdges Q)).card * 32 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 64 := by omega
      omega
    -- Now bound 16 * ∑ A ∈ (familyA hv0 M).filter (alive B1 ∅), 2^... ≤ 16 * 48 = 768!
    have hA_sum_le : ∑ A ∈ (familyA hv0 M).filter (fun A => alive B1 ∅ A),
        2 ^ (cliqueEdges A \ ((F1 ∩ cliqueEdges O0) \ pairEdges ∅)).card ≤ 48 := by
      have hcard6 : ((familyA hv0 M).filter (fun A => alive B1 ∅ A)).card ≤ 6 := by
        unfold familyA
        let f : Finset (Fin 6) → Finset V := fun T => insert v0 (T.image (fun i => (equiv6 hv0 i).1))
        have hsub : (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun T => m6Avoids M T = true)
            |>.image f).filter (fun A => alive B1 ∅ A) ⊆
            (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter
              (fun T => m6Avoids M T = true ∧ ¬ ((0 : Fin 6) ∈ T ∧ (1 : Fin 6) ∈ T))).image f := by
          intro A hA
          simp only [Finset.mem_filter, Finset.mem_image] at hA ⊢
          rcases hA with ⟨⟨T, ⟨hT3, hav⟩, rfl⟩, hal⟩
          refine ⟨T, ⟨hT3, hav, ?_⟩, rfl⟩
          rintro ⟨h0T, h1T⟩
          exact hal.1 e12 (sym2_mk_mem_cliqueEdges
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h0T))
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h1T)) hu01) (Finset.mem_insert_self _ _)
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [(matchings6_star_surv_bounds M hM hM_no01).1]))
      calc _ ≤ ∑ _A ∈ (familyA hv0 M).filter (fun A => alive B1 ∅ A), 8 := by
            refine Finset.sum_le_sum (fun A hA => ?_)
            have hAmem := (Finset.mem_filter.mp hA).1
            have hal := (Finset.mem_filter.mp hA).2
            have he12n : e12 ∉ cliqueEdges A := fun h => hal.1 e12 h (Finset.mem_insert_self _ _)
            simp only [familyA, Finset.mem_image, Finset.mem_filter] at hAmem
            rcases hAmem with ⟨T, ⟨hT3, hav⟩, rfl⟩
            have hAO : insert v0 (T.image (fun i => (equiv6 hv0 i).1)) ⊆ O0 := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hv0
              · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩; exact Finset.mem_of_mem_erase (equiv6 hv0 i).2
            -- Show eRed ∉ cliqueEdges (f T), because pR ∈ M has s(pR.1, pR.2) = s(ia, ib) and T avoids pR!
            have heRed_not : eRed ∉ cliqueEdges (insert v0 (T.image (fun i => (equiv6 hv0 i).1))) := by
              intro heR_in
              rw [← heRed_ab] at heR_in
              rcases mem_cliqueEdges_iff.mp heR_in with ⟨x, hxA, y, hyA, _, hEq⟩
              rw [Sym2.eq_iff] at hEq
              have haA : a ∈ insert v0 (T.image (fun i => (equiv6 hv0 i).1)) := by
                rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hxA; exact h2 ▸ hyA
              have hbA : b ∈ insert v0 (T.image (fun i => (equiv6 hv0 i).1)) := by
                rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hyA; exact h1 ▸ hxA
              have hiaT : ia ∈ T := by
                rcases Finset.mem_insert.mp haA with hbad | haT
                · exact absurd hbad (Finset.mem_erase.mp ha_er).1
                · rcases Finset.mem_image.mp haT with ⟨i, hiT, hiEq⟩
                  have : i = ia := (equiv6 hv0).injective (Subtype.ext (by simp [ia, hiEq]))
                  exact this ▸ hiT
              have hibT : ib ∈ T := by
                rcases Finset.mem_insert.mp hbA with hbad | hbT
                · exact absurd hbad (Finset.mem_erase.mp hb_er).1
                · rcases Finset.mem_image.mp hbT with ⟨i, hiT, hiEq⟩
                  have : i = ib := (equiv6 hv0).injective (Subtype.ext (by simp [ib, hiEq]))
                  exact this ▸ hiT
              unfold m6Avoids at hav
              rw [List.all_eq_true] at hav
              have hpR_not := hav pR hpRM
              rw [Sym2.eq_iff] at hpReq
              rcases hpReq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2] at hpR_not; simp [hiaT, hibT] at hpR_not
              · rw [h1, h2] at hpR_not; simp [hiaT, hibT] at hpR_not
            have hsub3 : cliqueEdges (insert v0 (T.image (fun i => (equiv6 hv0 i).1))) \ ((F1 ∩ cliqueEdges O0) \ pairEdges ∅) ⊆
                (T.image (fun i => (equiv6 hv0 i).1)).image (fun u => s(v0, u)) := by
              intro e he
              have hmem := hFO1_diff _ hAO he12n he
              rcases Finset.mem_insert.mp (Finset.mem_inter.mp hmem).1 with rfl | hstar
              · exact absurd (Finset.mem_inter.mp hmem).2 heRed_not
              · rcases Finset.mem_image.mp hstar with ⟨u, huEr, rfl⟩
                rcases mem_cliqueEdges_iff.mp (Finset.mem_inter.mp hmem).2 with ⟨x, hxQ, y, hyQ, _, hEq⟩
                rw [Sym2.eq_iff] at hEq
                have huQ : u ∈ insert v0 (T.image (fun i => (equiv6 hv0 i).1)) := by
                  rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hyQ; exact h1 ▸ hxQ
                rcases Finset.mem_insert.mp huQ with hbad | hok
                · exact absurd hbad (Finset.mem_erase.mp huEr).1
                · exact Finset.mem_image_of_mem _ hok
            have hle3 : (cliqueEdges (insert v0 (T.image (fun i => (equiv6 hv0 i).1))) \ ((F1 ∩ cliqueEdges O0) \ pairEdges ∅)).card ≤ 3 :=
              (Finset.card_le_card hsub3).trans (Finset.card_image_le.trans (Finset.card_image_le.trans (Finset.mem_powersetCard.mp hT3).2.le))
            exact Nat.pow_le_pow_right (by omega) hle3
        _ = ((familyA hv0 M).filter (fun A => alive B1 ∅ A)).card * 8 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 48 := by omega
    omega
  · -- Case 2: eRed = s(sR, vR) is a cross edge! Use singleSafe S0 false F1 B1 with P = ∅!
    left
    refine ⟨hB1_sub, ∅, ⟨by simp, by simp⟩, ?_, by simp⟩
    -- Compute pot5 F1 B1 ∅ ≤ 973 < 1024!
    -- Every Q ∈ univ.powersetCard 5 that is alive B1 ∅ has (Q ∩ S0).card ≤ 1 and e12 ∉ cliqueEdges Q.
    -- Split into: Q ⊆ O0 (21 - 5 = 16 sets, avoiding {u0, u1}), and Q = insert s A (s ∈ S0, A ⊆ O0, |A|=4, avoiding {u0, u1}).
    -- Pull back to Fin 6 via equiv6 hv0 and evaluate directly by `decide`!
    unfold pot5
    have hR1_eq : K11 \ (F1 ∪ B1) ⊆ insert eRed (insert s(s0, v0) ((O0.erase v0).image (fun u => s(v0, u)))) := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heK, hnot⟩
      by_cases h1 : e = eRed
      · exact h1 ▸ Finset.mem_insert_self _ _
      · by_cases h2 : e = e12
        · exact absurd (Finset.mem_union.mpr (Or.inr (by rw [h2]; exact Finset.mem_insert_self _ _))) hnot
        · have henotF : e ∉ F := fun hF => hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2, hF⟩⟩)))
          have henotS : e ∉ cliqueEdges S0 := fun hS => hnot (Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem hS)))
          have heR : e ∈ K11 \ (F ∪ cliqueEdges S0) := Finset.mem_sdiff.mpr ⟨heK, fun h => (Finset.mem_union.mp h).elim henotF henotS⟩
          rw [hR_eq] at heR
          exact Finset.mem_insert_of_mem heR
    -- Any alive Q has Q ∩ S0 = ∅ OR Q = insert s A with s ∈ S0, A ∈ O0.powersetCard 4!
    have hsplit_Q : ((Finset.univ : Finset V).powersetCard 5).filter (fun Q => alive B1 ∅ Q) ⊆
        (O0.powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q) ∪
        S0.biUnion (fun s => ((O0.powersetCard 4).filter (fun A => e12 ∉ cliqueEdges A)).image (fun A => insert s A)) := by
      intro Q hQ
      rcases Finset.mem_filter.mp hQ with ⟨hQ5, hal⟩
      have he12n : e12 ∉ cliqueEdges Q := fun h => hal.1 e12 h (Finset.mem_insert_self _ _)
      have hQS_le1 : (Q ∩ S0).card ≤ 1 := by
        by_contra hge2; push Not at hge2
        rcases Finset.one_lt_card.mp hge2 with ⟨s1, hs1, s2, hs2, hne⟩
        exact hal.1 s(s1, s2)
          (sym2_mk_mem_cliqueEdges (Finset.mem_inter.mp hs1).1 (Finset.mem_inter.mp hs2).1 hne)
          (hB1_sub (sym2_mk_mem_cliqueEdges (Finset.mem_inter.mp hs1).2 (Finset.mem_inter.mp hs2).2 hne))
      rcases (by omega : (Q ∩ S0).card = 0 ∨ (Q ∩ S0).card = 1) with h0 | h1
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp hQ5).2⟩, he12n⟩
        intro x hx
        rcases mem_S0_or_O0 x with hxS | hxO
        · have : x ∈ Q ∩ S0 := Finset.mem_inter.mpr ⟨hx, hxS⟩
          rw [Finset.card_eq_zero.mp h0] at this; exact absurd this (Finset.notMem_empty _)
        · exact hxO
      · apply Finset.mem_union_right
        rcases Finset.card_eq_one.mp h1 with ⟨s, hs_eq⟩
        have hsQ : s ∈ Q := (Finset.mem_inter.mp (hs_eq ▸ Finset.mem_singleton_self s)).1
        have hsS : s ∈ S0 := (Finset.mem_inter.mp (hs_eq ▸ Finset.mem_singleton_self s)).2
        refine Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_image.mpr ⟨Q.erase s, ?_, Finset.insert_erase hsQ⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, fun h => he12n (cliqueEdges_subset_of_subset (Finset.erase_subset _ _) h)⟩
        · intro x hx
          rcases mem_S0_or_O0 x with hxS | hxO
          · have : x ∈ Q ∩ S0 := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx, hxS⟩
            rw [hs_eq, Finset.mem_singleton] at this
            exact absurd this (Finset.mem_erase.mp hx).1
          · exact hxO
        · rw [Finset.card_erase_of_mem hsQ, (Finset.mem_powersetCard.mp hQ5).2]
    -- Bound the sum over the union!
    have hdisj_union : Disjoint ((O0.powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q))
        (S0.biUnion (fun s => ((O0.powersetCard 4).filter (fun A => e12 ∉ cliqueEdges A)).image (fun A => insert s A))) := by
      rw [Finset.disjoint_left]
      intro Q h1 h2
      rcases Finset.mem_biUnion.mp h2 with ⟨s, hsS, hA⟩
      rcases Finset.mem_image.mp hA with ⟨A, _, rfl⟩
      have hsO : s ∈ O0 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1 (Finset.mem_insert_self _ _)
      exact Finset.disjoint_left.mp disjoint_S0_O0 hsS hsO
    have hpot_le : ∑ Q ∈ ((Finset.univ : Finset V).powersetCard 5).filter (fun Q => alive B1 ∅ Q),
        2 ^ (cliqueEdges Q \ (F1 \ pairEdges ∅)).card ≤
        (∑ Q ∈ (O0.powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q), 2 ^ (cliqueEdges Q \ F1).card) +
        ∑ s ∈ S0, ∑ A ∈ (O0.powersetCard 4).filter (fun A => e12 ∉ cliqueEdges A),
          2 ^ (cliqueEdges (insert s A) \ F1).card := by
      refine (Finset.sum_le_sum_of_subset hsplit_Q).trans ?_
      rw [Finset.sum_union hdisj_union]
      simp only [pairEdges, Finset.biUnion_empty, Finset.sdiff_empty]
      gcongr
      rw [Finset.sum_biUnion]
      · refine Finset.sum_le_sum (fun s hs => ?_)
        rw [Finset.sum_image]
        intro A1 hA1 A2 hA2 hEq
        have hnot : ∀ A, A ⊆ O0 → s ∉ A := fun A hAO hsA => Finset.disjoint_left.mp disjoint_S0_O0 hs (hAO hsA)
        have := congrArg (fun X => X.erase s) hEq
        simpa [Finset.erase_insert (hnot A1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA1).1).1),
               Finset.erase_insert (hnot A2 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA2).1).1)] using this
      · intro s1 hs1 s2 hs2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro Q hQ1 hQ2
        rcases Finset.mem_image.mp hQ1 with ⟨A1, hA1, rfl⟩
        rcases Finset.mem_image.mp hQ2 with ⟨A2, hA2, hEq⟩
        have hs1_in : s1 ∈ insert s2 A2 := hEq ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hs1_in with hEqs | hs1A2
        · exact hne hEqs
        · exact Finset.disjoint_left.mp disjoint_S0_O0 hs1
            ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA2).1).1 hs1A2)
    -- Now bound each of the two sums cleanly!
    -- Helper: for Q ⊆ O0 with e12 ∉ cliqueEdges Q, (cliqueEdges Q \ F1).card ≤ (if v0 ∈ Q then Q.card - 1 else 0)!
    have hO_term : ∀ Q : Finset V, Q ⊆ O0 → e12 ∉ cliqueEdges Q →
        (cliqueEdges Q \ F1).card ≤ if v0 ∈ Q then Q.card - 1 else 0 := by
      intro Q hQO he12n
      by_cases hv0Q : v0 ∈ Q
      · simp only [hv0Q, ↓reduceIte]
        have hsub : cliqueEdges Q \ F1 ⊆ (Q.erase v0).image (fun u => s(v0, u)) := by
          intro e he
          rcases Finset.mem_sdiff.mp he with ⟨heQ, henotF1⟩
          have henotB1 : e ∉ B1 := by
            intro hB; rcases Finset.mem_insert.mp hB with rfl | hS
            · exact he12n heQ
            · exact Finset.disjoint_left.mp disjoint_cliqueEdges_S0_O0 hS (cliqueEdges_subset_of_subset hQO heQ)
          have heR1 := hR1_eq (Finset.mem_sdiff.mpr ⟨cliqueEdges_subset_K11 Q heQ, fun h => (Finset.mem_union.mp h).elim henotF1 henotB1⟩)
          rcases Finset.mem_insert.mp heR1 with rfl | heR0
          · exact absurd (cliqueEdges_subset_of_subset hQO heQ) (heRed_eq ▸ cross_edge_not_mem_cliqueEdges_O0 hsR)
          · rcases Finset.mem_insert.mp heR0 with rfl | hstar
            · exact absurd (cliqueEdges_subset_of_subset hQO heQ) (cross_edge_not_mem_cliqueEdges_O0 hs0)
            · rcases Finset.mem_image.mp hstar with ⟨u, huEr, rfl⟩
              rcases mem_cliqueEdges_iff.mp heQ with ⟨x, hxQ, y, hyQ, _, hEq⟩
              rw [Sym2.eq_iff] at hEq
              have huQ : u ∈ Q := by rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hyQ; exact h1 ▸ hxQ
              exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huEr).1, huQ⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hv0Q]))
      · simp only [hv0Q, ↓reduceIte]
        have h0 : cliqueEdges Q \ F1 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rcases Finset.mem_sdiff.mp he with ⟨heQ, henotF1⟩
          have henotB1 : e ∉ B1 := by
            intro hB; rcases Finset.mem_insert.mp hB with rfl | hS
            · exact he12n heQ
            · exact Finset.disjoint_left.mp disjoint_cliqueEdges_S0_O0 hS (cliqueEdges_subset_of_subset hQO heQ)
          have heR1 := hR1_eq (Finset.mem_sdiff.mpr ⟨cliqueEdges_subset_K11 Q heQ, fun h => (Finset.mem_union.mp h).elim henotF1 henotB1⟩)
          rcases Finset.mem_insert.mp heR1 with rfl | heR0
          · exact cross_edge_not_mem_cliqueEdges_O0 hsR (heRed_eq ▸ cliqueEdges_subset_of_subset hQO heQ)
          · rcases Finset.mem_insert.mp heR0 with rfl | hstar
            · exact cross_edge_not_mem_cliqueEdges_O0 hs0 (cliqueEdges_subset_of_subset hQO heQ)
            · rcases Finset.mem_image.mp hstar with ⟨u, _, rfl⟩
              rcases mem_cliqueEdges_iff.mp heQ with ⟨x, hxQ, y, hyQ, _, hEq⟩
              rw [Sym2.eq_iff] at hEq
              have : v0 ∈ Q := by rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hxQ; exact h2 ▸ hyQ
              exact hv0Q this
        rw [h0, Finset.card_empty]
    -- Count how many Q ∈ (O0.powersetCard 5).filter (e12 ∉ cliqueEdges Q) have v0 ∈ Q (9) vs v0 ∉ Q (2):
    have hK5_bound : ∑ Q ∈ (O0.powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q), 2 ^ (cliqueEdges Q \ F1).card ≤ 146 := by
      have hcard_in : (((O0.powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q)).filter (fun Q => v0 ∈ Q)).card ≤ 9 := by
        -- Q ∋ v0 of size 5 avoiding {u0, u1}: Q.erase v0 has size 4 in O0.erase v0 (6 vertices) avoiding {u0, u1} → C(6,4) - C(4,2) = 15 - 6 = 9!
        have htot : ((O0.powersetCard 5).filter (fun Q => v0 ∈ Q)).card = 15 := by
          have h1 : (O0.powersetCard 5).filter (fun Q => v0 ∈ Q) = (O0.powersetCard 5).filter (fun Q => ({v0} : Finset V) ⊆ Q) := by
            congr 1; ext Q; simp
          rw [h1, card_powersetCard_superset_le (Finset.singleton_subset_iff.mpr hv0) 5 (by simp), card_O0, Finset.card_singleton]; decide
        have hbad : ((O0.powersetCard 5).filter (fun Q => ({v0, u0, u1} : Finset V) ⊆ Q)).card = 6 := by
          have hsub3 : ({v0, u0, u1} : Finset V) ⊆ O0 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl; exact hv0; exact Finset.mem_of_mem_erase hu0; exact Finset.mem_of_mem_erase hu1
          have hc3 : ({v0, u0, u1} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [(Finset.mem_erase.mp hu0).1.symm, (Finset.mem_erase.mp hu1).1.symm]),
                Finset.card_pair hu01]
          rw [card_powersetCard_superset_le hsub3 5 (by omega), card_O0, hc3]; decide
        have hsub : (((O0.powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q)).filter (fun Q => v0 ∈ Q)) ⊆
            ((O0.powersetCard 5).filter (fun Q => v0 ∈ Q)) \ ((O0.powersetCard 5).filter (fun Q => ({v0, u0, u1} : Finset V) ⊆ Q)) := by
          intro Q hQ
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hQ ⊢
          refine ⟨⟨hQ.1.1, hQ.2⟩, fun ⟨_, _, hu0Q, hu1Q⟩ => hQ.1.2 (sym2_mk_mem_cliqueEdges hu0Q hu1Q hu01)⟩
        have hle := Finset.card_le_card hsub
        have hsub_bad : ((O0.powersetCard 5).filter (fun Q => ({v0, u0, u1} : Finset V) ⊆ Q)) ⊆
            ((O0.powersetCard 5).filter (fun Q => v0 ∈ Q)) := fun Q hQ =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hQ).1, (Finset.mem_filter.mp hQ).2 (by simp)⟩
        rw [Finset.card_sdiff_of_subset hsub_bad, htot, hbad] at hle
        exact hle
      have hcard_out : (((O0.powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q)).filter (fun Q => v0 ∉ Q)).card ≤ 2 := by
        have htot : ((O0.erase v0).powersetCard 5).card = 6 := by rw [Finset.card_powersetCard, card_O0_erase hv0]; decide
        have hbad : (((O0.erase v0).powersetCard 5).filter (fun Q => ({u0, u1} : Finset V) ⊆ Q)).card = 4 := by
          have hsub2 : ({u0, u1} : Finset V) ⊆ O0.erase v0 := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'; exact hu0; rw [Finset.mem_singleton.mp hx']; exact hu1
          rw [card_powersetCard_superset_le hsub2 5 (by rw [Finset.card_pair hu01]; omega), card_O0_erase hv0, Finset.card_pair hu01]; decide
        have hsub : (((O0.powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q)).filter (fun Q => v0 ∉ Q)) ⊆
            ((O0.erase v0).powersetCard 5) \ (((O0.erase v0).powersetCard 5).filter (fun Q => ({u0, u1} : Finset V) ⊆ Q)) := by
          intro Q hQ
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_powersetCard, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hQ ⊢
          refine ⟨⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hQ.2 (h ▸ hx), hQ.1.1.1 hx⟩, hQ.1.1.2⟩,
                  fun ⟨_, hu0Q, hu1Q⟩ => hQ.1.2 (sym2_mk_mem_cliqueEdges hu0Q hu1Q hu01)⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), htot, hbad] at hle
        exact hle
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun Q => v0 ∈ Q)]
      have h1 : ∑ Q ∈ ((O0.powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q)).filter (fun Q => v0 ∈ Q),
          2 ^ (cliqueEdges Q \ F1).card ≤ 9 * 16 := by
        calc _ ≤ ∑ _Q ∈ ((O0.powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q)).filter (fun Q => v0 ∈ Q), 16 := by
              refine Finset.sum_le_sum (fun Q hQ => ?_)
              have hle := hO_term Q (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1).1
                (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2
              simp only [(Finset.mem_filter.mp hQ).2, ↓reduceIte, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1).2] at hle
              exact Nat.pow_le_pow_right (by omega) hle
          _ = _ * 16 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 9 * 16 := Nat.mul_le_mul_right 16 hcard_in
      have h2 : ∑ Q ∈ ((O0.powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q)).filter (fun Q => v0 ∉ Q),
          2 ^ (cliqueEdges Q \ F1).card ≤ 2 * 1 := by
        calc _ ≤ ∑ _Q ∈ ((O0.powersetCard 5).filter (fun Q => e12 ∉ cliqueEdges Q)).filter (fun Q => v0 ∉ Q), 1 := by
              refine Finset.sum_le_sum (fun Q hQ => ?_)
              have hle := hO_term Q (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1).1
                (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2
              simp only [(Finset.mem_filter.mp hQ).2, ↓reduceIte] at hle
              exact Nat.pow_le_pow_right (by omega) hle
          _ = _ * 1 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 * 1 := Nat.mul_le_mul_right 1 hcard_out
      omega
    -- Now bound ∑ s ∈ S0, ∑ A ∈ (O0.powersetCard 4).filter (e12 ∉ cliqueEdges A), 2 ^ (cliqueEdges (insert s A) \ F1).card ≤ 830!
    -- Wait: for A ∈ (O0.powersetCard 4).filter (e12 ∉ cliqueEdges A):
    --   - A with v0 ∈ A (C(6,3) - C(4,1) = 20 - 4 = 16 sets): 2^(cliqueEdges A \ F1) ≤ 8.
    --   - A with v0 ∉ A (C(6,4) - C(4,2) = 15 - 6 = 9 sets): 2^(cliqueEdges A \ F1) ≤ 1.
    --   - For s ∈ S0: missing cross-edges from s to A are at most {s(s0, v0)} (if s = s0 ∧ v0 ∈ A) and {s(sR, vR)} (if s = sR ∧ vR ∈ A)!
    --   - Sum over ALL 4 s ∈ S0 of 2^(missing cross edges of s in A):
    --     * If sR ≠ s0:
    --         - v0 ∈ A: 2 clean s (coeff 2) + s0 (coeff 2) + sR (coeff 2 if vR ∈ A else 1) → 4 + (2 if vR ∈ A else 1)
    --           wait: even simpler! ∑_{s ∈ S0} 2^(#missing of s in A) = 4 + (1 if v0 ∈ A else 0) + (1 if vR ∈ A else 0) (for sR ≠ s0),
    --           OR 4 + (1 if v0 ∈ A else 0) + ((2 if v0 ∈ A else 1) if vR ∈ A else 0) (for sR = s0, note vR ≠ v0 since s(s0,v0) ∉ F!)!
    --         - In BOTH cases:
    --           * if v0 ∈ A: ∑_{s ∈ S0} 2^(missing) ≤ 5 + (2 if vR ∈ A else 0)!
    --             How many of the 16 sets A ∋ v0 (avoiding {u0, u1}) contain vR (vR ≠ v0)?
    --             If vR ∈ {u0, u1}: C(4, 2) = 6 sets! If vR ∉ {u0, u1}: C(5, 2) - C(3, 0) = 10 - 1 = 9 sets!
    --             So ∑_{A ∋ v0} (5 + 2*(vR ∈ A)) * 8 ≤ (16 * 5 + 9 * 2) * 8 = 98 * 8 = 784!
    --           * if v0 ∉ A (9 sets): ∑_{s ∈ S0} 2^(missing) ≤ 4 + (1 if vR ∈ A else 0) ≤ 5!
    --             9 * 5 * 1 = 45!
    --           * Total for S0: 784 + 45 = 829!
    --           * Grand total: 146 + 829 = 975 < 1024!!
    have hS0_bound : ∑ s ∈ S0, ∑ A ∈ (O0.powersetCard 4).filter (fun A => e12 ∉ cliqueEdges A),
        2 ^ (cliqueEdges (insert s A) \ F1).card ≤ 829 := by
      rw [Finset.sum_comm]
      set 𝒜_al := (O0.powersetCard 4).filter (fun A => e12 ∉ cliqueEdges A)
      -- For each A ∈ 𝒜_al and s ∈ S0, bound (cliqueEdges (insert s A) \ F1).card!
      have hterm_sA : ∀ A ∈ 𝒜_al, ∀ s ∈ S0,
          (cliqueEdges (insert s A) \ F1).card ≤
            (cliqueEdges A \ F1).card +
            (if s = s0 ∧ v0 ∈ A then 1 else 0) +
            (if s = sR ∧ vR ∈ A then 1 else 0) := by
        intro A hA s hs
        have hAO := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
        have he12n := (Finset.mem_filter.mp hA).2
        have hsub : cliqueEdges (insert s A) \ F1 ⊆
            (cliqueEdges A \ F1) ∪
            (if s = s0 ∧ v0 ∈ A then {s(s0, v0)} else ∅) ∪
            (if s = sR ∧ vR ∈ A then {s(sR, vR)} else ∅) := by
          intro e he
          rcases Finset.mem_sdiff.mp he with ⟨heQ, henotF1⟩
          by_cases heA : e ∈ cliqueEdges A
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heA, henotF1⟩))
          · -- e must be s(s, v) for some v ∈ A!
            rcases mem_cliqueEdges_iff.mp heQ with ⟨a, ha, b, hb, hab, rfl⟩
            have hcross_e : ∃ v ∈ A, s(a, b) = s(s, v) := by
              rcases Finset.mem_insert.mp ha with rfl | haA <;> rcases Finset.mem_insert.mp hb with rfl | hbA
              · exact absurd rfl hab
              · exact ⟨b, hbA, rfl⟩
              · exact ⟨a, haA, Sym2.eq_swap⟩
              · exact absurd (sym2_mk_mem_cliqueEdges haA hbA hab) heA
            rcases hcross_e with ⟨v, hvA, hEqe⟩
            have hnotB1 : s(s, v) ∉ B1 := by
              intro hB; rcases Finset.mem_insert.mp hB with h12 | hS
              · have he12_O : e12 ∈ cliqueEdges O0 :=
                  sym2_mk_mem_cliqueEdges (Finset.mem_of_mem_erase hu0) (Finset.mem_of_mem_erase hu1) hu01
                exact cross_edge_not_mem_cliqueEdges_O0 hs (h12 ▸ he12_O)
              · exact cross_edge_not_mem_cliqueEdges_S0 (hAO hvA) hS
            have hmemR1 := hR1_eq (Finset.mem_sdiff.mpr ⟨cross_edge_mem_K11 hs (hAO hvA),
              fun h => (Finset.mem_union.mp h).elim (hEqe ▸ henotF1) hnotB1⟩)
            rw [hEqe]
            rcases Finset.mem_insert.mp hmemR1 with hR | h0
            · rw [heRed_eq, Sym2.eq_iff] at hR
              have hEqSR : s = sR ∧ v = vR := by
                rcases hR with ⟨h1, h2⟩ | ⟨h1, _⟩
                · exact ⟨h1, h2⟩
                · exact absurd (h1 ▸ hvR) (Finset.disjoint_left.mp disjoint_S0_O0 hs)
              rw [Finset.mem_union]; right
              have hvRA : vR ∈ A := hEqSR.2 ▸ hvA
              rw [hEqSR.1, hEqSR.2]; simp only [hvRA, and_self, ↓reduceIte]; exact Finset.mem_singleton_self _
            · rcases Finset.mem_insert.mp h0 with h0' | hstar
              · rw [Sym2.eq_iff] at h0'
                have hEqS0 : s = s0 ∧ v = v0 := by
                  rcases h0' with ⟨h1, h2⟩ | ⟨h1, _⟩
                  · exact ⟨h1, h2⟩
                  · exact absurd (h1 ▸ hv0) (Finset.disjoint_left.mp disjoint_S0_O0 hs)
                rw [Finset.mem_union]; left; rw [Finset.mem_union]; right
                have hv0A : v0 ∈ A := hEqS0.2 ▸ hvA
                rw [hEqS0.1, hEqS0.2]; simp only [hv0A, and_self, ↓reduceIte]; exact Finset.mem_singleton_self _
              · rcases Finset.mem_image.mp hstar with ⟨u, huEr, hEqU⟩
                have : s(s, v) ∈ cliqueEdges O0 := hEqU ▸ sym2_mk_mem_cliqueEdges hv0 (Finset.mem_of_mem_erase huEr) (Finset.mem_erase.mp huEr).1.symm
                exact absurd this (cross_edge_not_mem_cliqueEdges_O0 hs)
        have hle := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le ((cliqueEdges A \ F1) ∪ (if s = s0 ∧ v0 ∈ A then {s(s0, v0)} else ∅))
          (if s = sR ∧ vR ∈ A then {s(sR, vR)} else ∅)
        have hu2 := Finset.card_union_le (cliqueEdges A \ F1) (if s = s0 ∧ v0 ∈ A then {s(s0, v0)} else ∅)
        have hc1 : (if s = s0 ∧ v0 ∈ A then ({s(s0, v0)} : Finset E) else ∅).card = if s = s0 ∧ v0 ∈ A then 1 else 0 := by
          split_ifs <;> simp
        have hc2 : (if s = sR ∧ vR ∈ A then ({s(sR, vR)} : Finset E) else ∅).card = if s = sR ∧ vR ∈ A then 1 else 0 := by
          split_ifs <;> simp
        omega
      -- Note: s(sR, vR) ≠ s(s0, v0) since eRed ∈ F and s(s0, v0) ∉ F!
      have hsRvR_ne : s(sR, vR) ≠ s(s0, v0) := by
        intro hEq
        have : s(s0, v0) ∈ K11 \ (F ∪ cliqueEdges S0) := by rw [hR_eq]; exact Finset.mem_insert_self _ _
        exact (Finset.mem_sdiff.mp this).2 (Finset.mem_union.mpr (Or.inl (hEq ▸ heRed_eq ▸ heRed_F)))
      -- Sum over s ∈ S0 for fixed A ∈ 𝒜_al:
      have hsum_s : ∀ A ∈ 𝒜_al,
          ∑ s ∈ S0, 2 ^ (cliqueEdges (insert s A) \ F1).card ≤
            2 ^ (cliqueEdges A \ F1).card *
              (if v0 ∈ A then (if vR = v0 then 6 else if vR ∈ A then 7 else 5) else 5) := by
        intro A hA
        have hstep : ∑ s ∈ S0, 2 ^ (cliqueEdges (insert s A) \ F1).card ≤
            2 ^ (cliqueEdges A \ F1).card *
              ∑ s ∈ S0, 2 ^ ((if s = s0 ∧ v0 ∈ A then 1 else 0) + (if s = sR ∧ vR ∈ A then 1 else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun s hs => ?_)
          rw [← pow_add]
          have := hterm_sA A hA s hs
          exact Nat.pow_le_pow_right (by omega) (by omega)
        refine hstep.trans (Nat.mul_le_mul_left _ ?_)
        by_cases hv0A : v0 ∈ A
        · by_cases hvR_eq : vR = v0
          · have hsne : sR ≠ s0 := fun h => hsRvR_ne (by rw [h, hvR_eq])
            have h1 : ∑ s ∈ S0, 2 ^ ((if s = s0 ∧ v0 ∈ A then 1 else 0) + (if s = sR ∧ vR ∈ A then 1 else 0)) =
                ∑ s ∈ S0, (1 + (if s = s0 then 1 else 0) + (if s = sR then 1 else 0)) :=
              Finset.sum_congr rfl (fun s _ => by by_cases h1 : s = s0 <;> by_cases h2 : s = sR <;> simp_all)
            rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, card_S0, smul_eq_mul,
                Finset.sum_ite_eq' S0 s0 (fun _ => 1), Finset.sum_ite_eq' S0 sR (fun _ => 1)]
            simp only [hv0A, hvR_eq, hs0, hsR, ↓reduceIte]; omega
          · by_cases hvRA : vR ∈ A
            · by_cases hsEq : sR = s0
              · subst hsEq
                have h1 : ∑ s ∈ S0, 2 ^ ((if s = sR ∧ v0 ∈ A then 1 else 0) + (if s = sR ∧ vR ∈ A then 1 else 0)) =
                    ∑ s ∈ S0, (if s = sR then 4 else 1) :=
                  Finset.sum_congr rfl (fun s _ => by by_cases h : s = sR <;> simp [h, hv0A, hvRA])
                rw [h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
                have hfilt1 : (S0.filter (fun s => s = sR)).card = 1 := by
                  rw [Finset.filter_eq']; simp [hsR]
                have hfilt2 : (S0.filter (fun s => ¬ s = sR)).card = 3 := by
                  have hc := Finset.sum_filter_add_sum_filter_not S0 (fun s => s = sR) (fun _ => (1 : ℕ))
                  simp only [Finset.sum_const, smul_eq_mul, mul_one, hfilt1, card_S0] at hc; omega
                rw [hfilt1, hfilt2]; simp only [hv0A, hvR_eq, hvRA, ↓reduceIte]; omega
              · have h1 : ∑ s ∈ S0, 2 ^ ((if s = s0 ∧ v0 ∈ A then 1 else 0) + (if s = sR ∧ vR ∈ A then 1 else 0)) =
                    ∑ s ∈ S0, (1 + (if s = s0 then 1 else 0) + (if s = sR then 1 else 0)) :=
                  Finset.sum_congr rfl (fun s _ => by by_cases h1 : s = s0 <;> by_cases h2 : s = sR <;> simp_all)
                rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, card_S0, smul_eq_mul,
                    Finset.sum_ite_eq' S0 s0 (fun _ => 1), Finset.sum_ite_eq' S0 sR (fun _ => 1)]
                simp only [hv0A, hvR_eq, hvRA, hs0, hsR, ↓reduceIte]; omega
            · have h1 : ∑ s ∈ S0, 2 ^ ((if s = s0 ∧ v0 ∈ A then 1 else 0) + (if s = sR ∧ vR ∈ A then 1 else 0)) =
                  ∑ s ∈ S0, (1 + (if s = s0 then 1 else 0)) :=
                Finset.sum_congr rfl (fun s _ => by by_cases h : s = s0 <;> simp [h, hv0A, hvRA])
              rw [h1, Finset.sum_add_distrib, Finset.sum_const, card_S0, smul_eq_mul,
                  Finset.sum_ite_eq' S0 s0 (fun _ => 1)]
              simp only [hv0A, hvR_eq, hvRA, hs0, ↓reduceIte]; omega
        · have h1 : ∑ s ∈ S0, 2 ^ ((if s = s0 ∧ v0 ∈ A then 1 else 0) + (if s = sR ∧ vR ∈ A then 1 else 0)) ≤
              ∑ s ∈ S0, (1 + (if s = sR then 1 else 0)) :=
            Finset.sum_le_sum (fun s _ => by by_cases h : s = sR <;> by_cases hv : vR ∈ A <;> simp [h, hv0A, hv])
          refine h1.trans ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, card_S0, smul_eq_mul,
              Finset.sum_ite_eq' S0 sR (fun _ => 1)]
          simp only [hv0A, hsR, ↓reduceIte]; omega
      -- Bound 2 ^ (cliqueEdges A \ F1).card: ≤ 8 if v0 ∈ A, ≤ 1 if v0 ∉ A!
      have hA_pow : ∀ A ∈ 𝒜_al, 2 ^ (cliqueEdges A \ F1).card ≤ if v0 ∈ A then 8 else 1 := by
        intro A hA
        have hAO := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
        have hA4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
        have he12n := (Finset.mem_filter.mp hA).2
        have hsub : cliqueEdges A \ F1 ⊆ (A.erase v0).image (fun u => s(v0, u)) := by
          intro e he
          rcases Finset.mem_sdiff.mp he with ⟨heA, henotF1⟩
          have henotB1 : e ∉ B1 := by
            intro hB; rcases Finset.mem_insert.mp hB with rfl | hS
            · exact he12n heA
            · exact Finset.disjoint_left.mp disjoint_cliqueEdges_S0_O0 hS (cliqueEdges_subset_of_subset hAO heA)
          have heR1 := hR1_eq (Finset.mem_sdiff.mpr ⟨cliqueEdges_subset_K11 A heA,
            fun h => (Finset.mem_union.mp h).elim henotF1 henotB1⟩)
          rcases Finset.mem_insert.mp heR1 with hR | h0
          · exact absurd (cliqueEdges_subset_of_subset hAO heA) (hR ▸ heRed_eq ▸ cross_edge_not_mem_cliqueEdges_O0 hsR)
          · rcases Finset.mem_insert.mp h0 with h0' | hstar
            · exact absurd (cliqueEdges_subset_of_subset hAO heA) (h0' ▸ cross_edge_not_mem_cliqueEdges_O0 hs0)
            · rcases Finset.mem_image.mp hstar with ⟨u, huEr, rfl⟩
              rcases mem_cliqueEdges_iff.mp heA with ⟨a, haA, b, hbA, hab, hEq⟩
              rw [Sym2.eq_iff] at hEq
              have huA : u ∈ A := by rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hbA; exact h1 ▸ haA
              exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huEr).1, huA⟩)
        by_cases hv0A : v0 ∈ A
        · simp only [hv0A, ↓reduceIte]
          have hle3 : (cliqueEdges A \ F1).card ≤ 3 := by
            calc (cliqueEdges A \ F1).card
                ≤ ((A.erase v0).image (fun u => s(v0, u))).card := Finset.card_le_card hsub
              _ ≤ (A.erase v0).card := Finset.card_image_le
              _ = 3 := by rw [Finset.card_erase_of_mem hv0A, hA4]
          exact Nat.pow_le_pow_right (by omega) hle3
        · simp only [hv0A, ↓reduceIte]
          have h0 : (cliqueEdges A \ F1).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro e he
            rcases Finset.mem_image.mp (hsub he) with ⟨u, _, rfl⟩
            rcases mem_cliqueEdges_iff.mp (Finset.mem_sdiff.mp he).1 with ⟨a, haA, b, hbA, _, hEq⟩
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hv0A (h1 ▸ haA)
            · exact hv0A (h2 ▸ hbA)
          rw [h0]; norm_num
      -- Split 𝒜_al into 𝒜_v0 (v0 ∈ A, card = 16) and 𝒜_no0 (v0 ∉ A, card = 9)!
      set 𝒜_v0 := 𝒜_al.filter (fun A => v0 ∈ A)
      set 𝒜_no0 := 𝒜_al.filter (fun A => v0 ∉ A)
      have hsplit_al : ∑ A ∈ 𝒜_al, ∑ s ∈ S0, 2 ^ (cliqueEdges (insert s A) \ F1).card =
          (∑ A ∈ 𝒜_v0, ∑ s ∈ S0, 2 ^ (cliqueEdges (insert s A) \ F1).card) +
          (∑ A ∈ 𝒜_no0, ∑ s ∈ S0, 2 ^ (cliqueEdges (insert s A) \ F1).card) :=
        (Finset.sum_filter_add_sum_filter_not 𝒜_al (fun A => v0 ∈ A) _).symm
      rw [hsplit_al]
      -- Count 𝒜_v0 ≤ 16 and 𝒜_no0 ≤ 9 via equiv6 hv0!
      have he12_iff : ∀ A ⊆ O0, e12 ∉ cliqueEdges A ↔ ¬ (u0 ∈ A ∧ u1 ∈ A) := by
        intro A _
        constructor
        · intro h ⟨h0, h1⟩; exact h (sym2_mk_mem_cliqueEdges h0 h1 hu01)
        · intro h he
          rcases mem_cliqueEdges_iff.mp he with ⟨a, ha, b, hb, _, hEq⟩
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h ⟨h1 ▸ ha, h2 ▸ hb⟩
          · exact h ⟨h2 ▸ hb, h1 ▸ ha⟩
      have h𝒜_v0_card : 𝒜_v0.card = 16 := by
        have hbij : 𝒜_v0 = (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter
            (fun T => ¬ ((0 : Fin 6) ∈ T ∧ (1 : Fin 6) ∈ T))).image
            (fun T => insert v0 (T.image (fun i => (equiv6 hv0 i).1))) := by
          ext A; simp only [𝒜_v0, 𝒜_al, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
          constructor
          · rintro ⟨⟨⟨hAO, hA4⟩, he12n⟩, hv0A⟩
            set T := (Finset.univ : Finset (Fin 6)).filter (fun i => (equiv6 hv0 i).1 ∈ A.erase v0)
            have hT_img : T.image (fun i => (equiv6 hv0 i).1) = A.erase v0 := by
              ext x; simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact hi
              · intro hx
                have hxO : x ∈ O0.erase v0 := Finset.erase_subset_erase _ hAO hx
                exact ⟨(equiv6 hv0).symm ⟨x, hxO⟩, by simpa using hx, by simp⟩
            have hT3 : T.card = 3 := by
              rw [← Finset.card_image_of_injective T (fun a b h => (equiv6 hv0).injective (Subtype.ext h)),
                  hT_img, Finset.card_erase_of_mem hv0A, hA4]
            refine ⟨T, ⟨⟨Finset.subset_univ _, hT3⟩, ?_⟩, by rw [hT_img, Finset.insert_erase hv0A]⟩
            rintro ⟨h0T, h1T⟩
            have h0A : u0 ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp h0T).2
            have h1A : u1 ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp h1T).2
            exact (he12_iff A hAO).mp he12n ⟨h0A, h1A⟩
          · rintro ⟨T, ⟨⟨_, hT3⟩, hnot01⟩, rfl⟩
            have hAO : insert v0 (T.image (fun i => (equiv6 hv0 i).1)) ⊆ O0 :=
              Finset.insert_subset hv0 (fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.mem_of_mem_erase (equiv6 hv0 i).2)
            have hv0not : v0 ∉ T.image (fun i => (equiv6 hv0 i).1) := by
              intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
              exact (Finset.mem_erase.mp (equiv6 hv0 i).2).1 hi
            have hA4 : (insert v0 (T.image (fun i => (equiv6 hv0 i).1))).card = 4 := by
              rw [Finset.card_insert_of_notMem hv0not,
                  Finset.card_image_of_injective T (fun a b h => (equiv6 hv0).injective (Subtype.ext h)), hT3]
            refine ⟨⟨⟨hAO, hA4⟩, (he12_iff _ hAO).mpr ?_⟩, Finset.mem_insert_self _ _⟩
            rintro ⟨h0, h1⟩
            have h0T : (0 : Fin 6) ∈ T := by
              rcases Finset.mem_insert.mp h0 with h | h
              · exact absurd h (Finset.mem_erase.mp hu0).1
              · rcases Finset.mem_image.mp h with ⟨i, hiT, hi⟩
                have : i = 0 := (equiv6 hv0).injective (Subtype.ext hi)
                exact this ▸ hiT
            have h1T : (1 : Fin 6) ∈ T := by
              rcases Finset.mem_insert.mp h1 with h | h
              · exact absurd h (Finset.mem_erase.mp hu1).1
              · rcases Finset.mem_image.mp h with ⟨i, hiT, hi⟩
                have : i = 1 := (equiv6 hv0).injective (Subtype.ext hi)
                exact this ▸ hiT
            exact hnot01 ⟨h0T, h1T⟩
        rw [hbij, Finset.card_image_of_injOn]
        · decide
        · intro T1 _ T2 _ hEq
          have h1 : v0 ∉ T1.image (fun i => (equiv6 hv0 i).1) := by
            intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact (Finset.mem_erase.mp (equiv6 hv0 i).2).1 hi
          have h2 : v0 ∉ T2.image (fun i => (equiv6 hv0 i).1) := by
            intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact (Finset.mem_erase.mp (equiv6 hv0 i).2).1 hi
          have hIm : T1.image (fun i => (equiv6 hv0 i).1) = T2.image (fun i => (equiv6 hv0 i).1) := by
            have := congrArg (fun S => S.erase v0) hEq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
          exact Finset.image_injective (fun a b h => (equiv6 hv0).injective (Subtype.ext h)) hIm
      have h𝒜_no0_card : 𝒜_no0.card = 9 := by
        have hbij : 𝒜_no0 = (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter
            (fun T => ¬ ((0 : Fin 6) ∈ T ∧ (1 : Fin 6) ∈ T))).image
            (fun T => T.image (fun i => (equiv6 hv0 i).1)) := by
          ext A; simp only [𝒜_no0, 𝒜_al, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
          constructor
          · rintro ⟨⟨⟨hAO, hA4⟩, he12n⟩, hv0n⟩
            set T := (Finset.univ : Finset (Fin 6)).filter (fun i => (equiv6 hv0 i).1 ∈ A)
            have hT_img : T.image (fun i => (equiv6 hv0 i).1) = A := by
              ext x; simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact hi
              · intro hx
                have hxO : x ∈ O0.erase v0 := Finset.mem_erase.mpr ⟨fun h => hv0n (h ▸ hx), hAO hx⟩
                exact ⟨(equiv6 hv0).symm ⟨x, hxO⟩, by simpa using hx, by simp⟩
            have hT4 : T.card = 4 := by
              rw [← Finset.card_image_of_injective T (fun a b h => (equiv6 hv0).injective (Subtype.ext h)),
                  hT_img, hA4]
            refine ⟨T, ⟨⟨Finset.subset_univ _, hT4⟩, ?_⟩, hT_img⟩
            rintro ⟨h0T, h1T⟩
            exact (he12_iff A hAO).mp he12n ⟨(Finset.mem_filter.mp h0T).2, (Finset.mem_filter.mp h1T).2⟩
          · rintro ⟨T, ⟨⟨_, hT4⟩, hnot01⟩, rfl⟩
            have hAO : T.image (fun i => (equiv6 hv0 i).1) ⊆ O0 := fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.mem_of_mem_erase (equiv6 hv0 i).2
            have hv0n : v0 ∉ T.image (fun i => (equiv6 hv0 i).1) := by
              intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
              exact (Finset.mem_erase.mp (equiv6 hv0 i).2).1 hi
            have hA4 : (T.image (fun i => (equiv6 hv0 i).1)).card = 4 := by
              rw [Finset.card_image_of_injective T (fun a b h => (equiv6 hv0).injective (Subtype.ext h)), hT4]
            refine ⟨⟨⟨hAO, hA4⟩, (he12_iff _ hAO).mpr ?_⟩, hv0n⟩
            rintro ⟨h0, h1⟩
            rcases Finset.mem_image.mp h0 with ⟨i0, hi0, hEq0⟩
            rcases Finset.mem_image.mp h1 with ⟨i1, hi1, hEq1⟩
            have : i0 = 0 := (equiv6 hv0).injective (Subtype.ext hEq0)
            have : i1 = 1 := (equiv6 hv0).injective (Subtype.ext hEq1)
            exact hnot01 ⟨by subst ‹i0 = 0›; exact hi0, by subst ‹i1 = 1›; exact hi1⟩
        rw [hbij, Finset.card_image_of_injOn]
        · decide
        · intro T1 _ T2 _ hEq
          exact Finset.image_injective (fun a b h => (equiv6 hv0).injective (Subtype.ext h)) hEq
      have hno0_bound : ∑ A ∈ 𝒜_no0, ∑ s ∈ S0, 2 ^ (cliqueEdges (insert s A) \ F1).card ≤ 45 := by
        calc ∑ A ∈ 𝒜_no0, ∑ s ∈ S0, 2 ^ (cliqueEdges (insert s A) \ F1).card
            ≤ ∑ _A ∈ 𝒜_no0, 5 := by
              refine Finset.sum_le_sum (fun A hA => ?_)
              have h1 := hsum_s A (Finset.mem_filter.mp hA).1
              have h2 := hA_pow A (Finset.mem_filter.mp hA).1
              have hv0n := (Finset.mem_filter.mp hA).2
              simp only [hv0n, ↓reduceIte] at h1 h2
              nlinarith
          _ = 45 := by rw [Finset.sum_const, h𝒜_no0_card, smul_eq_mul]
      have hv0_bound : ∑ A ∈ 𝒜_v0, ∑ s ∈ S0, 2 ^ (cliqueEdges (insert s A) \ F1).card ≤ 784 := by
        by_cases hvR_eq : vR = v0
        · calc ∑ A ∈ 𝒜_v0, ∑ s ∈ S0, 2 ^ (cliqueEdges (insert s A) \ F1).card
              ≤ ∑ _A ∈ 𝒜_v0, 48 := by
                refine Finset.sum_le_sum (fun A hA => ?_)
                have h1 := hsum_s A (Finset.mem_filter.mp hA).1
                have h2 := hA_pow A (Finset.mem_filter.mp hA).1
                have hv0A := (Finset.mem_filter.mp hA).2
                simp only [hv0A, hvR_eq, ↓reduceIte] at h1 h2
                nlinarith
            _ = 768 := by rw [Finset.sum_const, h𝒜_v0_card, smul_eq_mul]
            _ ≤ 784 := by omega
        · -- vR ∈ O0.erase v0, so at most 9 sets in 𝒜_v0 contain vR!
          have hvR_er : vR ∈ O0.erase v0 := Finset.mem_erase.mpr ⟨hvR_eq, hvR⟩
          set iR : Fin 6 := (equiv6 hv0).symm ⟨vR, hvR_er⟩
          have hiR_val : (equiv6 hv0 iR).1 = vR := by simp [iR]
          have hvR_cnt : (𝒜_v0.filter (fun A => vR ∈ A)).card ≤ 9 := by
            have hsub : 𝒜_v0.filter (fun A => vR ∈ A) ⊆
                (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter
                  (fun T => ¬ ((0 : Fin 6) ∈ T ∧ (1 : Fin 6) ∈ T) ∧ iR ∈ T)).image
                  (fun T => insert v0 (T.image (fun i => (equiv6 hv0 i).1))) := by
              intro A hA
              rcases Finset.mem_filter.mp hA with ⟨hAv0, hvRA⟩
              rcases Finset.mem_filter.mp hAv0 with ⟨hAal, hv0A⟩
              rcases Finset.mem_filter.mp hAal with ⟨hA4p, he12n⟩
              rcases Finset.mem_powersetCard.mp hA4p with ⟨hAO, hA4⟩
              set T := (Finset.univ : Finset (Fin 6)).filter (fun i => (equiv6 hv0 i).1 ∈ A.erase v0)
              have hT_img : T.image (fun i => (equiv6 hv0 i).1) = A.erase v0 := by
                ext x; simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨i, hi, rfl⟩; exact hi
                · intro hx
                  have hxO : x ∈ O0.erase v0 := Finset.erase_subset_erase _ hAO hx
                  exact ⟨(equiv6 hv0).symm ⟨x, hxO⟩, by simpa using hx, by simp⟩
              have hT3 : T.card = 3 := by
                rw [← Finset.card_image_of_injective T (fun a b h => (equiv6 hv0).injective (Subtype.ext h)),
                    hT_img, Finset.card_erase_of_mem hv0A, hA4]
              rw [Finset.mem_image]
              refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT3⟩, ?_, ?_⟩,
                by rw [hT_img, Finset.insert_erase hv0A]⟩
              · rintro ⟨h0T, h1T⟩
                exact (he12_iff A hAO).mp he12n
                  ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp h0T).2,
                   Finset.mem_of_mem_erase (Finset.mem_filter.mp h1T).2⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨by rw [hiR_val]; exact hvR_eq, by rw [hiR_val]; exact hvRA⟩⟩
            refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
            have hdec : ∀ j : Fin 6, (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter
                (fun T => ¬ ((0 : Fin 6) ∈ T ∧ (1 : Fin 6) ∈ T) ∧ j ∈ T)).card ≤ 9 := by decide
            exact hdec iR
          calc ∑ A ∈ 𝒜_v0, ∑ s ∈ S0, 2 ^ (cliqueEdges (insert s A) \ F1).card
              ≤ ∑ A ∈ 𝒜_v0, (40 + if vR ∈ A then 16 else 0) := by
                refine Finset.sum_le_sum (fun A hA => ?_)
                have h1 := hsum_s A (Finset.mem_filter.mp hA).1
                have h2 := hA_pow A (Finset.mem_filter.mp hA).1
                have hv0A := (Finset.mem_filter.mp hA).2
                simp only [hv0A, hvR_eq, ↓reduceIte] at h1 h2
                split_ifs at h1 ⊢ <;> nlinarith
            _ = 𝒜_v0.card * 40 + (𝒜_v0.filter (fun A => vR ∈ A)).card * 16 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
                    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            _ ≤ 16 * 40 + 9 * 16 := by rw [h𝒜_v0_card]; omega
            _ = 784 := by norm_num
      omega
    omega

/-! ### Main theorem for `rO ≥ 6` -/

lemma main_rO_ge_6 (F : Finset E) (hFK : F ⊆ K11) (hdisj : Disjoint F (cliqueEdges S0))
    (hR7 : (K11 \ (F ∪ cliqueEdges S0)).card = 7)
    (hRO6 : 6 ≤ ((K11 \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).card) :
    guarded S0 F.card false F (cliqueEdges S0) := by
  set R := K11 \ (F ∪ cliqueEdges S0)
  set R_O := R ∩ cliqueEdges O0
  have hRO_sub : R_O ⊆ cliqueEdges O0 := Finset.inter_subset_right
  have hRO_le7 : R_O.card ≤ 7 := (Finset.card_le_card Finset.inter_subset_left).trans hR7.le
  rcases (by omega : R_O.card = 6 ∨ R_O.card = 7) with h6 | h7
  · -- R_O.card = 6, so R \ R_O has card 1: a single missing cross edge s(s0, v0)!
    have hdiff1 : (R \ R_O).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter R (cliqueEdges O0)
      change (R \ cliqueEdges O0).card + R_O.card = R.card at h
      have hEq : R \ R_O = R \ cliqueEdges O0 := by ext e; simp [R_O]
      rw [hEq]; omega
    rcases Finset.card_eq_one.mp hdiff1 with ⟨e_c, he_c_eq⟩
    have he_c_mem : e_c ∈ R \ R_O := he_c_eq ▸ Finset.mem_singleton_self e_c
    have he_c_R : e_c ∈ R := (Finset.mem_sdiff.mp he_c_mem).1
    have he_c_notO : e_c ∉ cliqueEdges O0 := fun hO => (Finset.mem_sdiff.mp he_c_mem).2 (Finset.mem_inter.mpr ⟨he_c_R, hO⟩)
    have he_c_notS : e_c ∉ cliqueEdges S0 := fun hS => (Finset.mem_sdiff.mp he_c_R).2 (Finset.mem_union.mpr (Or.inr hS))
    have he_c_cross : ∃ s0 ∈ S0, ∃ v0 ∈ O0, e_c = s(s0, v0) := by
      rcases edge_K11_trichotomy (Finset.mem_sdiff.mp he_c_R).1 with hS | hO | hC
      · exact absurd hS he_c_notS
      · exact absurd hO he_c_notO
      · exact hC
    rcases he_c_cross with ⟨s0, hs0, v0, hv0, he_c_sv⟩
    have hcross : ∀ s ∈ S0, ∀ v ∈ O0.erase v0, s(s, v) ∈ F := by
      intro s hs v hv
      by_contra hnotF
      have hmemR : s(s, v) ∈ R := Finset.mem_sdiff.mpr ⟨cross_edge_mem_K11 hs (Finset.mem_of_mem_erase hv),
        fun h => (Finset.mem_union.mp h).elim hnotF (cross_edge_not_mem_cliqueEdges_S0 (Finset.mem_of_mem_erase hv))⟩
      have hmemD : s(s, v) ∈ R \ R_O := Finset.mem_sdiff.mpr ⟨hmemR, fun h => cross_edge_not_mem_cliqueEdges_O0 hs (Finset.mem_inter.mp h).2⟩
      rw [he_c_eq, Finset.mem_singleton, he_c_sv, Sym2.eq_iff] at hmemD
      rcases hmemD with ⟨_, hvEq⟩ | ⟨hbad, _⟩
      · exact (Finset.mem_erase.mp hv).1 hvEq
      · exact Finset.disjoint_left.mp disjoint_S0_O0 hs (hbad ▸ hv0)
    by_cases hd6 : (R_O.filter (fun e => v0 ∈ e)).card = 6
    · -- Star K_{1,6} centered at v0!
      have hR_eq : R = insert s(s0, v0) ((O0.erase v0).image (fun u => s(v0, u))) := by
        have hstar_sub : R_O ⊆ (O0.erase v0).image (fun u => s(v0, u)) := by
          have hfilt_eq : R_O.filter (fun e => v0 ∈ e) = R_O :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          intro e he
          have hv0e : v0 ∈ e := (Finset.mem_filter.mp (hfilt_eq.symm ▸ he : e ∈ R_O.filter (fun e => v0 ∈ e))).2
          rcases mem_cliqueEdges_iff.mp (hRO_sub he) with ⟨a, haO, b, hbO, hab, rfl⟩
          rcases Sym2.mem_iff.mp hv0e with rfl | rfl
          · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hab.symm, hbO⟩)
          · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hab, haO⟩, Sym2.eq_swap⟩
        have hstar_card : ((O0.erase v0).image (fun u => s(v0, u))).card = 6 := by
          rw [Finset.card_image_of_injOn, card_O0_erase hv0]
          intro u1 _ u2 _ hEq; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩; exact h; exact h2.trans h1
        have hRO_eq : R_O = (O0.erase v0).image (fun u => s(v0, u)) :=
          Finset.eq_of_subset_of_card_le hstar_sub (by omega)
        have hR_un : R = (R \ R_O) ∪ R_O := (Finset.sdiff_union_of_subset Finset.inter_subset_left).symm
        rw [hR_un, he_c_eq, he_c_sv, hRO_eq, Finset.singleton_union]
      exact star_r6_guarded hv0 hs0 hFK hdisj hR_eq
    · -- d0 ≤ 5!
      have hd0_le5 : (R_O.filter (fun e => v0 ∈ e)).card ≤ 5 := by
        have hle := Finset.card_filter_le R_O (fun e => v0 ∈ e)
        omega
      by_cases hK4 : (R_O.filter (fun e => v0 ∈ e)).card = 3 ∧
          R_O.filter (fun e => v0 ∉ e) ⊆ cliqueEdges ((edgeVerts (R_O.filter (fun e => v0 ∈ e))).erase v0)
      · exact safe_implies_guarded (Or.inr (k4_r6_boardSafe hv0 hcross h6 hK4.1 hK4.2))
      · refine safe_implies_guarded (Or.inr (exists_matching_boardSafe hv0 hcross ?_))
        exact avg_bound_by_innerSum hv0 hRO_sub (Or.inl ⟨h6, hd0_le5, fun h3 hsub => hK4 ⟨h3, hsub⟩⟩)
  · -- R_O.card = 7, so ALL 28 cross edges are in F!
    have hR_eq_RO : R = R_O := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h7, hR7])).symm
    have hcross_all : ∀ s ∈ S0, ∀ v ∈ O0, s(s, v) ∈ F := by
      intro s hs v hv
      by_contra hnotF
      have hmemR : s(s, v) ∈ R := Finset.mem_sdiff.mpr ⟨cross_edge_mem_K11 hs hv,
        fun h => (Finset.mem_union.mp h).elim hnotF (cross_edge_not_mem_cliqueEdges_S0 hv)⟩
      rw [hR_eq_RO] at hmemR
      exact cross_edge_not_mem_cliqueEdges_O0 hs (Finset.mem_inter.mp hmemR).2
    -- Handshaking: ∑ v ∈ O0, deg_{R_O}(v) = 2 * 7 = 14!
    have hshake : ∑ v ∈ O0, (R_O.filter (fun e => v ∈ e)).card = 14 := by
      have hswap : ∑ v ∈ O0, (R_O.filter (fun e => v ∈ e)).card =
          ∑ e ∈ R_O, (O0.filter (fun v => v ∈ e)).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
      rw [hswap]
      have h2 : ∀ e ∈ R_O, (O0.filter (fun v => v ∈ e)).card = 2 := by
        intro e he
        rcases mem_cliqueEdges_iff.mp (hRO_sub he) with ⟨a, haO, b, hbO, hab, rfl⟩
        have hfilt : O0.filter (fun v => v ∈ s(a, b)) = {a, b} := by
          ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [hfilt, Finset.card_pair hab]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, h7, smul_eq_mul]
    by_cases hex1 : ∃ v0 ∈ O0, (R_O.filter (fun e => v0 ∈ e)).card ≤ 1
    · rcases hex1 with ⟨v0, hv0, hd1⟩
      refine safe_implies_guarded (Or.inr (exists_matching_boardSafe hv0 (fun s hs v hv => hcross_all s hs v (Finset.mem_of_mem_erase hv)) ?_))
      exact avg_bound_by_innerSum hv0 hRO_sub (Or.inr ⟨h7, hd1⟩)
    · -- Every v ∈ O0 has deg ≥ 2, and ∑ deg = 14 = 7 * 2, so EVERY v ∈ O0 has deg = 2!
      push Not at hex1
      have h2reg : ∀ v ∈ O0, (R_O.filter (fun e => v ∈ e)).card = 2 := by
        intro v hv
        have hge2 : 2 ≤ (R_O.filter (fun e => v ∈ e)).card := hex1 v hv
        have hrest : 12 ≤ ∑ u ∈ O0.erase v, (R_O.filter (fun e => u ∈ e)).card := by
          calc 12 = (O0.erase v).card * 2 := by rw [card_O0_erase hv]
            _ = ∑ _u ∈ O0.erase v, 2 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ O0.erase v, (R_O.filter (fun e => u ∈ e)).card :=
                Finset.sum_le_sum (fun u hu => hex1 u (Finset.mem_of_mem_erase hu))
        have hsplit := Finset.add_sum_erase O0 (fun u => (R_O.filter (fun e => u ∈ e)).card) hv
        omega
      have hv0 : (0 : V) ∈ O0 := by decide
      refine safe_implies_guarded (Or.inr (exists_matching_boardSafe hv0 (fun s hs v hv => hcross_all s hs v (Finset.mem_of_mem_erase hv)) ?_))
      exact avg_bound_r7_2regular hv0 hRO_sub h7 h2reg

end P778RO6

section
namespace ProofMesh.Node_p778_eleven_budget7_rO_ge_6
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
    (K \ (F ∪ cliqueEdges S0)).card = 7 →
    6 ≤ ((K \ (F ∪ cliqueEdges S0)) ∩ cliqueEdges O0).card →
    guarded S0 F.card false F (cliqueEdges S0)
) :=
  by
    exact P778RO6.main_rO_ge_6
end ProofMesh.Node_p778_eleven_budget7_rO_ge_6
end
