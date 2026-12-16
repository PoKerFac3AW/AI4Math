import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.OffDiag
import Mathlib.Tactic.NormNum.Basic

section
namespace ProofMesh.Node_p778_eleven_ge7_k5_blocking_game

namespace P778Helper

abbrev Edge := Sym2 (Fin 11)

def K11 : Finset Edge := (⊤ : SimpleGraph (Fin 11)).edgeFinset

def isClique (G : Finset Edge) (S : Finset (Fin 11)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Sym2.mk a b ∈ G

def cliqueEdges (S : Finset (Fin 11)) : Finset Edge :=
  S.offDiag.image (fun p => Sym2.mk p.1 p.2)

def W (p : Finset Edge → Prop) (k : ℕ) :=
  Nat.rec (motive := fun _ => Bool → Finset Edge → Finset Edge → Prop)
    (fun _ _ B => p B)
    (fun _ prev red F B =>
      if red then ∀ e ∈ F, prev false (F.erase e) B
      else ∃ e ∈ F, prev true (F.erase e) (insert e B)) k

def S0 : Finset (Fin 11) := {0, 1, 2, 3}

def boardE : Finset Edge := K11 \ cliqueEdges S0

def blueWinPred (S : Finset (Fin 11)) (B : Finset Edge) : Prop :=
  cliqueEdges S ⊆ B ∧ ∀ U : Finset (Fin 11), U.card = 5 → ¬ isClique (K11 \ B) U

def K5Family : Finset (Finset Edge) :=
  (Finset.univ.filter (fun U : Finset (Fin 11) => U.card = 5)).image cliqueEdges

/-! ### 1. Permutation Equivariance -/

def mapEdge (π : Equiv.Perm (Fin 11)) : Edge ≃ Edge where
  toFun := Sym2.map π
  invFun := Sym2.map π.symm
  left_inv x := by simp [Sym2.map_map]
  right_inv x := by simp [Sym2.map_map]

def mapEdges (π : Equiv.Perm (Fin 11)) (G : Finset Edge) : Finset Edge :=
  G.map (mapEdge π).toEmbedding

lemma mapEdge_mk (π : Equiv.Perm (Fin 11)) (a b : Fin 11) :
    mapEdge π (Sym2.mk a b) = Sym2.mk (π a) (π b) := rfl

lemma mem_mapEdges_iff (π : Equiv.Perm (Fin 11)) (G : Finset Edge) (e : Edge) :
    mapEdge π e ∈ mapEdges π G ↔ e ∈ G := by
  simp [mapEdges]

lemma mapEdges_card (π : Equiv.Perm (Fin 11)) (G : Finset Edge) :
    (mapEdges π G).card = G.card :=
  Finset.card_map _

lemma mapEdges_insert (π : Equiv.Perm (Fin 11)) (e : Edge) (G : Finset Edge) :
    mapEdges π (insert e G) = insert (mapEdge π e) (mapEdges π G) := by
  ext x
  simp [mapEdges]

lemma mapEdges_erase (π : Equiv.Perm (Fin 11)) (G : Finset Edge) (e : Edge) :
    mapEdges π (G.erase e) = (mapEdges π G).erase (mapEdge π e) := by
  ext x
  simp only [mapEdges, Finset.mem_map, Finset.mem_erase, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
    exact ⟨fun h => hne ((mapEdge π).injective h), y, hy, rfl⟩
  · rintro ⟨hne, y, hy, rfl⟩
    exact ⟨y, ⟨fun h => hne (by rw [h]), hy⟩, rfl⟩

lemma mapEdges_sdiff (π : Equiv.Perm (Fin 11)) (A B : Finset Edge) :
    mapEdges π (A \ B) = mapEdges π A \ mapEdges π B := by
  ext x
  simp only [mapEdges, Finset.mem_map, Finset.mem_sdiff, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
    refine ⟨⟨y, hyA, rfl⟩, ?_⟩
    rintro ⟨z, hzB, hzy⟩
    exact hyB ((mapEdge π).injective hzy ▸ hzB)
  · rintro ⟨⟨y, hyA, rfl⟩, hnot⟩
    refine ⟨y, ⟨hyA, fun hyB => hnot ⟨y, hyB, rfl⟩⟩, rfl⟩

lemma mapEdges_union (π : Equiv.Perm (Fin 11)) (A B : Finset Edge) :
    mapEdges π (A ∪ B) = mapEdges π A ∪ mapEdges π B := by
  ext x
  simp [mapEdges, or_and_right, exists_or]

lemma mapEdges_subset (π : Equiv.Perm (Fin 11)) {A B : Finset Edge} (h : A ⊆ B) :
    mapEdges π A ⊆ mapEdges π B := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
  exact Finset.mem_map.mpr ⟨y, h hy, rfl⟩

lemma mapEdges_disjoint (π : Equiv.Perm (Fin 11)) {A B : Finset Edge} (h : Disjoint A B) :
    Disjoint (mapEdges π A) (mapEdges π B) := by
  rw [Finset.disjoint_left] at h ⊢
  intro x hxA hxB
  rcases Finset.mem_map.mp hxA with ⟨y, hyA, rfl⟩
  rcases Finset.mem_map.mp hxB with ⟨z, hzB, hzy⟩
  exact h hyA ((mapEdge π).injective hzy ▸ hzB)

lemma mem_K11_iff (e : Edge) : e ∈ K11 ↔ ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ a b =>
    simp [K11, SimpleGraph.mem_edgeFinset, Sym2.isDiag_iff_proj_eq]

lemma mapEdges_K11 (π : Equiv.Perm (Fin 11)) : mapEdges π K11 = K11 := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_map.mp he with ⟨x, hx, rfl⟩
    rw [mem_K11_iff] at hx ⊢
    induction x using Sym2.ind with
    | _ a b =>
      simpa [mapEdge_mk, Sym2.isDiag_iff_proj_eq] using hx
  · intro he
    refine Finset.mem_map.mpr ⟨(mapEdge π).symm e, ?_, (mapEdge π).apply_symm_apply e⟩
    rw [mem_K11_iff] at he ⊢
    induction e using Sym2.ind with
    | _ a b =>
      simpa [mapEdge, Sym2.isDiag_iff_proj_eq] using he

lemma mapEdges_cliqueEdges (π : Equiv.Perm (Fin 11)) (S : Finset (Fin 11)) :
    mapEdges π (cliqueEdges S) = cliqueEdges (S.map π.toEmbedding) := by
  ext e
  simp only [mapEdges, cliqueEdges, Finset.mem_map, Finset.mem_image, Finset.mem_offDiag,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩, rfl⟩
    exact ⟨(π a, π b), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun h => hab (π.injective h)⟩, rfl⟩
  · rintro ⟨⟨a', b'⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hab⟩, rfl⟩
    exact ⟨Sym2.mk a b, ⟨(a, b), ⟨ha, hb, fun h => hab (by rw [h])⟩, rfl⟩, rfl⟩

lemma isClique_mapEdges (π : Equiv.Perm (Fin 11)) (G : Finset Edge) (U : Finset (Fin 11)) :
    isClique (mapEdges π G) (U.map π.toEmbedding) ↔ isClique G U := by
  constructor
  · intro h a ha b hb hab
    have hmem := h (π a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩) (π b)
      (Finset.mem_map.mpr ⟨b, hb, rfl⟩) (fun h' => hab (π.injective h'))
    exact (mem_mapEdges_iff π G (Sym2.mk a b)).mp hmem
  · intro h a' ha' b' hb' hab'
    rcases Finset.mem_map.mp ha' with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hb' with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h' => hab' (by rw [h'])
    exact (mem_mapEdges_iff π G (Sym2.mk a b)).mpr (h a ha b hb hab)

lemma blueWinPred_mapEdges (π : Equiv.Perm (Fin 11)) (S : Finset (Fin 11)) (B : Finset Edge) :
    blueWinPred (S.map π.toEmbedding) (mapEdges π B) ↔ blueWinPred S B := by
  constructor
  · rintro ⟨hsub, hno⟩
    refine ⟨?_, ?_⟩
    · intro e he
      have h1 : mapEdge π e ∈ cliqueEdges (S.map π.toEmbedding) := by
        rw [← mapEdges_cliqueEdges]
        exact Finset.mem_map.mpr ⟨e, he, rfl⟩
      exact (mem_mapEdges_iff π B e).mp (hsub h1)
    · intro U hU hcl
      apply hno (U.map π.toEmbedding) (by simpa using hU)
      rw [← mapEdges_K11 π, ← mapEdges_sdiff π K11 B]
      exact (isClique_mapEdges π (K11 \ B) U).mpr hcl
  · rintro ⟨hsub, hno⟩
    refine ⟨?_, ?_⟩
    · rw [← mapEdges_cliqueEdges]
      exact mapEdges_subset π hsub
    · intro U' hU' hcl
      let U : Finset (Fin 11) := U'.map π.symm.toEmbedding
      have hUmap : U.map π.toEmbedding = U' := by
        ext x
        simp [U]
      have hUcard : U.card = 5 := by simpa [U] using hU'
      rw [← hUmap, ← mapEdges_K11 π, ← mapEdges_sdiff π K11 B] at hcl
      exact hno U hUcard ((isClique_mapEdges π (K11 \ B) U).mp hcl)

lemma W_mapEdges (π : Equiv.Perm (Fin 11)) (p : Finset Edge → Prop) :
    ∀ (k : ℕ) (red : Bool) (F B : Finset Edge),
      W p k red (mapEdges π F) (mapEdges π B) →
      W (fun B' => p (mapEdges π B')) k red F B := by
  intro k
  induction k with
  | zero =>
    intro red F B h
    exact h
  | succ k ih =>
    intro red F B h
    cases red with
    | true =>
      change ∀ e ∈ F, W (fun B' => p (mapEdges π B')) k false (F.erase e) B
      change ∀ e' ∈ mapEdges π F, W p k false ((mapEdges π F).erase e') (mapEdges π B) at h
      intro e he
      have h1 := h (mapEdge π e) ((mem_mapEdges_iff π F e).mpr he)
      rw [← mapEdges_erase] at h1
      exact ih false (F.erase e) B h1
    | false =>
      change ∃ e ∈ F, W (fun B' => p (mapEdges π B')) k true (F.erase e) (insert e B)
      change ∃ e' ∈ mapEdges π F, W p k true ((mapEdges π F).erase e') (insert e' (mapEdges π B)) at h
      rcases h with ⟨e', he', h1⟩
      rcases Finset.mem_map.mp he' with ⟨e, he, rfl⟩
      rw [← mapEdges_erase, ← mapEdges_insert] at h1
      exact ⟨e, he, ih true (F.erase e) (insert e B) h1⟩

lemma W_mono_pred {p q : Finset Edge → Prop} (hpq : ∀ B, p B → q B) :
    ∀ (k : ℕ) (red : Bool) (F B : Finset Edge), W p k red F B → W q k red F B := by
  intro k
  induction k with
  | zero =>
    intro _ _ B h
    exact hpq B h
  | succ k ih =>
    intro red F B h
    cases red with
    | true =>
      intro e he
      exact ih false (F.erase e) B (h e he)
    | false =>
      rcases h with ⟨e, he, h1⟩
      exact ⟨e, he, ih true (F.erase e) (insert e B) h1⟩

lemma exists_perm_map_S0 (S : Finset (Fin 11)) (hS : S.card = 4) :
    ∃ π : Equiv.Perm (Fin 11), S.map π.toEmbedding = S0 := by
  have hS0 : S0.card = 4 := by decide
  have hSc : Sᶜ.card = S0ᶜ.card := by
    simp [Finset.card_compl, hS, hS0]
  let e1 : {x : Fin 11 // x ∈ S} ≃ {y : Fin 11 // y ∈ S0} :=
    Fintype.equivOfCardEq (by simp [hS, hS0])
  let e2 : {x : Fin 11 // x ∈ Sᶜ} ≃ {y : Fin 11 // y ∈ S0ᶜ} :=
    Fintype.equivOfCardEq (by simp [hSc])
  let f : Fin 11 → Fin 11 := fun x =>
    if hx : x ∈ S then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, Finset.mem_compl.mpr hx⟩).1
  let g : Fin 11 → Fin 11 := fun y =>
    if hy : y ∈ S0 then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
  have hfg : Function.LeftInverse g f := by
    intro x
    by_cases hx : x ∈ S
    · have h1 : f x ∈ S0 := by simp [f, hx, (e1 ⟨x, hx⟩).2]
      simp [f, g, hx, h1]
    · have h1 : f x ∉ S0 := by
        have hm := (e2 ⟨x, Finset.mem_compl.mpr hx⟩).2
        simp [f, hx, Finset.mem_compl.mp hm]
      simp [f, g, hx, h1]
  have hgf : Function.RightInverse g f := by
    intro y
    by_cases hy : y ∈ S0
    · have h1 : g y ∈ S := by simp [g, hy, (e1.symm ⟨y, hy⟩).2]
      simp [f, g, hy, h1]
    · have h1 : g y ∉ S := by
        have hm := (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
        simp [g, hy, Finset.mem_compl.mp hm]
      simp [f, g, hy, h1]
  refine ⟨⟨f, g, hfg, hgf⟩, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [f, hx, (e1 ⟨x, hx⟩).2]
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
    simp [f, (e1.symm ⟨y, hy⟩).2]

/-! ### 2. Erdős–Selfridge Potential Theorem (Pure ℕ Arithmetic) -/

lemma cliqueEdges_card_le_ten {U : Finset (Fin 11)} (hU : U.card = 5) :
    (cliqueEdges U).card ≤ 10 := by
  have hoff : U.offDiag.card = 20 := by
    rw [Finset.offDiag_card, hU]
  have hfib : 2 * (cliqueEdges U).card ≤ U.offDiag.card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter (s := U.offDiag) (t := cliqueEdges U)
      (g := fun p => Sym2.mk p.1 p.2)]
    have hfilt : (U.offDiag.filter (fun p => Sym2.mk p.1 p.2 ∈ cliqueEdges U)).card = U.offDiag.card := by
      congr 1
      apply Finset.filter_true_of_mem
      intro p hp
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    rw [← hfilt]
    calc
      2 * (cliqueEdges U).card = ∑ _e ∈ cliqueEdges U, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ cliqueEdges U, (U.offDiag.filter (fun p => Sym2.mk p.1 p.2 = e)).card := by
        apply Finset.sum_le_sum
        intro e he
        rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
        rw [Finset.mem_offDiag] at hab
        have h1 : (a, b) ∈ U.offDiag.filter (fun p => Sym2.mk p.1 p.2 = Sym2.mk a b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr hab, rfl⟩
        have h2 : (b, a) ∈ U.offDiag.filter (fun p => Sym2.mk p.1 p.2 = Sym2.mk a b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hab.2.1, hab.1, hab.2.2.symm⟩, Sym2.eq_swap⟩
        have hne : (a, b) ≠ (b, a) := fun h => hab.2.2 (congrArg Prod.fst h)
        have hpair : ({(a, b), (b, a)} : Finset (Fin 11 × Fin 11)) ⊆
            U.offDiag.filter (fun p => Sym2.mk p.1 p.2 = Sym2.mk a b) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact h1
          · rw [Finset.mem_singleton.mp hx2]; exact h2
        calc
          2 = ({(a, b), (b, a)} : Finset (Fin 11 × Fin 11)).card := (Finset.card_pair hne).symm
          _ ≤ (U.offDiag.filter (fun p => Sym2.mk p.1 p.2 = Sym2.mk a b)).card :=
            Finset.card_le_card hpair
  omega

lemma cliqueEdges_subset_K11 (U : Finset (Fin 11)) : cliqueEdges U ⊆ K11 := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
  rw [Finset.mem_offDiag] at hab
  rw [mem_K11_iff]
  simpa [Sym2.isDiag_iff_proj_eq] using hab.2.2

lemma isClique_iff_cliqueEdges_subset (G : Finset Edge) (U : Finset (Fin 11)) :
    isClique G U ↔ cliqueEdges U ⊆ G := by
  constructor
  · intro h e he
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_offDiag] at hab
    exact h a hab.1 b hab.2.1 hab.2.2
  · intro h a ha b hb hab
    exact h (Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩)

def esPot (H : Finset (Finset Edge)) (F B : Finset Edge) : ℕ :=
  ∑ A ∈ H, if Disjoint A B then 2 ^ (10 - (A ∩ F).card) else 0

def esWeight (H : Finset (Finset Edge)) (F B : Finset Edge) (e : Edge) : ℕ :=
  ∑ A ∈ H, if Disjoint A B ∧ e ∈ A then 2 ^ (10 - (A ∩ F).card) else 0

lemma esPot_blue_step (H : Finset (Finset Edge)) (F B : Finset Edge) (e : Edge) :
    esPot H (F.erase e) (insert e B) + esWeight H F B e = esPot H F B := by
  unfold esPot esWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hAB : Disjoint A B
  · by_cases heA : e ∈ A
    · have hnot : ¬ Disjoint A (insert e B) := by
        rw [Finset.disjoint_insert_right]
        exact fun h => h.1 heA
      simp [hAB, heA, hnot]
    · have hdisj : Disjoint A (insert e B) := Finset.disjoint_insert_right.mpr ⟨heA, hAB⟩
      have hinter : A ∩ F.erase e = A ∩ F := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨hxA, _, hxF⟩ => ⟨hxA, hxF⟩,
          fun ⟨hxA, hxF⟩ => ⟨hxA, fun h => heA (h ▸ hxA), hxF⟩⟩
      simp [hAB, heA, hdisj, hinter]
  · have hnot : ¬ Disjoint A (insert e B) := fun h => hAB (Finset.disjoint_insert_right.mp h).2
    simp [hAB, hnot]

lemma esPot_red_step (H : Finset (Finset Edge))
    (hHcard : ∀ A ∈ H, A.card ≤ 10)
    (F B : Finset Edge) (e f : Edge) (hfe : f ≠ e) (hfF : f ∈ F) :
    esPot H ((F.erase e).erase f) (insert e B) ≤
      esPot H (F.erase e) (insert e B) + esWeight H F B f := by
  unfold esPot esWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A hA
  by_cases hAB1 : Disjoint A (insert e B)
  · have hAB : Disjoint A B := (Finset.disjoint_insert_right.mp hAB1).2
    have heA : e ∉ A := (Finset.disjoint_insert_right.mp hAB1).1
    have hinter1 : A ∩ F.erase e = A ∩ F := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hxA, _, hxF⟩ => ⟨hxA, hxF⟩,
        fun ⟨hxA, hxF⟩ => ⟨hxA, fun h => heA (h ▸ hxA), hxF⟩⟩
    by_cases hfA : f ∈ A
    · have hfInter : f ∈ A ∩ F := Finset.mem_inter.mpr ⟨hfA, hfF⟩
      have hinter2 : A ∩ (F.erase e).erase f = (A ∩ F).erase f := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hxA, hxf, _, hxF⟩
          exact ⟨hxf, hxA, hxF⟩
        · rintro ⟨hxf, hxA, hxF⟩
          exact ⟨hxA, hxf, fun h => heA (h ▸ hxA), hxF⟩
      have hcard_le : (A ∩ F).card ≤ 10 :=
        le_trans (Finset.card_le_card Finset.inter_subset_left) (hHcard A hA)
      have hcard_pos : 1 ≤ (A ∩ F).card := Finset.one_le_card.mpr ⟨f, hfInter⟩
      have hcard_er : (A ∩ (F.erase e).erase f).card = (A ∩ F).card - 1 := by
        rw [hinter2, Finset.card_erase_of_mem hfInter]
      have hexp : 10 - (A ∩ (F.erase e).erase f).card = (10 - (A ∩ F).card) + 1 := by omega
      simp only [hAB1, hAB, hfA, and_self, ↓reduceIte, hinter1, hexp, pow_succ, mul_two]
      exact le_rfl
    · have hinter2 : A ∩ (F.erase e).erase f = A ∩ F := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨hxA, _, _, hxF⟩ => ⟨hxA, hxF⟩,
          fun ⟨hxA, hxF⟩ => ⟨hxA, fun h => hfA (h ▸ hxA), fun h => heA (h ▸ hxA), hxF⟩⟩
      simp [hAB1, hAB, hfA, hinter1, hinter2]
  · simp [hAB1]

lemma blue_wins_of_esPot_lt (H : Finset (Finset Edge))
    (hHcard : ∀ A ∈ H, A.card ≤ 10) :
    ∀ (k : ℕ) (F B : Finset Edge), F.card = k → esPot H F B < 1024 →
      W (fun B' => B ⊆ B' ∧ ∀ A ∈ H, ¬ Disjoint A B') k false F B := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro F B hFk hpot
    cases k with
    | zero =>
      have hFempty : F = ∅ := Finset.card_eq_zero.mp hFk
      subst hFempty
      refine ⟨subset_rfl, ?_⟩
      intro A hA hdisj
      have hle : 1024 ≤ esPot H ∅ B := by
        have hmem : (if Disjoint A B then 2 ^ (10 - (A ∩ ∅).card) else 0) ≤ esPot H ∅ B :=
          Finset.single_le_sum (f := fun X => if Disjoint X B then 2 ^ (10 - (X ∩ ∅).card) else 0)
            (fun _ _ => Nat.zero_le _) hA
        simpa [hdisj] using hmem
      omega
    | succ k' =>
      have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, heF, hemax⟩ := Finset.exists_max_image F (esWeight H F B) hFne
      change ∃ e' ∈ F, W (fun B' => B ⊆ B' ∧ ∀ A ∈ H, ¬ Disjoint A B') k' true (F.erase e') (insert e' B)
      refine ⟨e, heF, ?_⟩
      cases k' with
      | zero =>
        have hF1 : F.erase e = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem heF, hFk])
        have hpot1 : esPot H ∅ (insert e B) < 1024 := by
          have hstep := esPot_blue_step H F B e
          rw [hF1] at hstep
          omega
        refine ⟨Finset.subset_insert e B, ?_⟩
        intro A hA hdisj
        have hle : 1024 ≤ esPot H ∅ (insert e B) := by
          have hmem : (if Disjoint A (insert e B) then 2 ^ (10 - (A ∩ ∅).card) else 0) ≤
              esPot H ∅ (insert e B) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hA
          simpa [hdisj] using hmem
        omega
      | succ k'' =>
        change ∀ f ∈ F.erase e,
          W (fun B' => B ⊆ B' ∧ ∀ A ∈ H, ¬ Disjoint A B') k'' false ((F.erase e).erase f) (insert e B)
        intro f hf
        have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
        have hfF : f ∈ F := (Finset.mem_erase.mp hf).2
        have hstepB := esPot_blue_step H F B e
        have hstepR := esPot_red_step H hHcard F B e f hfe hfF
        have hwf : esWeight H F B f ≤ esWeight H F B e := hemax f hfF
        have hpot2 : esPot H ((F.erase e).erase f) (insert e B) < 1024 := by omega
        have hcard2 : ((F.erase e).erase f).card = k'' := by
          rw [Finset.card_erase_of_mem hf, Finset.card_erase_of_mem heF, hFk]
          omega
        have hwin := ih k'' (by omega) ((F.erase e).erase f) (insert e B) hcard2 hpot2
        exact W_mono_pred (fun B' ⟨hsub, hno⟩ => ⟨subset_trans (Finset.subset_insert e B) hsub, hno⟩)
          k'' false ((F.erase e).erase f) (insert e B) hwin

/-! ### 3. Pairing Strategy Theorem (Pure Finset Induction) -/

def ValidPairing (H : Finset (Finset Edge)) (F B : Finset Edge) (P : Finset (Edge × Edge)) : Prop :=
  (∀ p ∈ P, p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
  (∀ A ∈ H, Disjoint A B → ∃ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A)

lemma blue_wins_of_pairing (H : Finset (Finset Edge)) :
    ∀ (k : ℕ) (red : Bool) (F B : Finset Edge) (P : Finset (Edge × Edge)),
      F.card = k → ValidPairing H F B P →
      W (fun B' => B ⊆ B' ∧ ∀ A ∈ H, ¬ Disjoint A B') k red F B := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro red F B P hFk ⟨hPmem, hPdisj, hPcov⟩
    cases k with
    | zero =>
      have hFempty : F = ∅ := Finset.card_eq_zero.mp hFk
      subst hFempty
      refine ⟨subset_rfl, ?_⟩
      intro A hA hdisj
      obtain ⟨p, hpP, _⟩ := hPcov A hA hdisj
      exact absurd (hPmem p hpP).1 (Finset.notMem_empty _)
    | succ k' =>
      cases red with
      | false =>
        have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨e, heF⟩ := hFne
        change ∃ e' ∈ F, W (fun B' => B ⊆ B' ∧ ∀ A ∈ H, ¬ Disjoint A B') k' true (F.erase e') (insert e' B)
        refine ⟨e, heF, ?_⟩
        let P' := P.filter (fun p => p.1 ≠ e ∧ p.2 ≠ e)
        have hVP' : ValidPairing H (F.erase e) (insert e B) P' := by
          refine ⟨?_, ?_, ?_⟩
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpP, h1, h2⟩
            rcases hPmem p hpP with ⟨h1F, h2F, hne⟩
            exact ⟨Finset.mem_erase.mpr ⟨h1, h1F⟩, Finset.mem_erase.mpr ⟨h2, h2F⟩, hne⟩
          · intro p hp q hq hpq
            exact hPdisj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
          · intro A hA hdisj
            have heA : e ∉ A := (Finset.disjoint_insert_right.mp hdisj).1
            have hAB : Disjoint A B := (Finset.disjoint_insert_right.mp hdisj).2
            obtain ⟨p, hpP, hp1, hp2⟩ := hPcov A hA hAB
            refine ⟨p, Finset.mem_filter.mpr ⟨hpP, fun h => heA (h ▸ hp1), fun h => heA (h ▸ hp2)⟩, hp1, hp2⟩
        have hcard' : (F.erase e).card = k' := by rw [Finset.card_erase_of_mem heF, hFk]; omega
        exact W_mono_pred (fun B' ⟨hsub, hno⟩ => ⟨subset_trans (Finset.subset_insert e B) hsub, hno⟩)
          k' true (F.erase e) (insert e B) (ih k' (by omega) true (F.erase e) (insert e B) P' hcard' hVP')
      | true =>
        change ∀ e ∈ F, W (fun B' => B ⊆ B' ∧ ∀ A ∈ H, ¬ Disjoint A B') k' false (F.erase e) B
        intro e heF
        cases k' with
        | zero =>
          have hF1 : F.erase e = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem heF, hFk])
          refine ⟨subset_rfl, ?_⟩
          intro A hA hdisj
          obtain ⟨p, hpP, _⟩ := hPcov A hA hdisj
          rcases hPmem p hpP with ⟨h1F, h2F, hne⟩
          have h1eq : p.1 = e := by
            by_contra h1ne
            exact Finset.notMem_empty p.1 (hF1 ▸ Finset.mem_erase.mpr ⟨h1ne, h1F⟩)
          have h2eq : p.2 = e := by
            by_contra h2ne
            exact Finset.notMem_empty p.2 (hF1 ▸ Finset.mem_erase.mpr ⟨h2ne, h2F⟩)
          exact hne (h1eq.trans h2eq.symm)
        | succ k'' =>
          have hFe_ne : (F.erase e).Nonempty :=
            Finset.card_pos.mp (by rw [Finset.card_erase_of_mem heF, hFk]; omega)
          change ∃ f ∈ F.erase e,
            W (fun B' => B ⊆ B' ∧ ∀ A ∈ H, ¬ Disjoint A B') k'' true ((F.erase e).erase f) (insert f B)
          by_cases hhit : ∃ p ∈ P, p.1 = e ∨ p.2 = e
          · obtain ⟨p0, hp0P, hp0e⟩ := hhit
            let f : Edge := if p0.1 = e then p0.2 else p0.1
            have hf_ne_e : f ≠ e := by
              rcases hPmem p0 hp0P with ⟨_, _, hne⟩
              rcases hp0e with h1 | h2
              · simp [f, h1, hne.symm]
              · by_cases h1 : p0.1 = e
                · exact absurd (h1.trans h2.symm) hne
                · simp [f, h1]
            have hf_mem : f ∈ F.erase e := by
              rcases hPmem p0 hp0P with ⟨h1F, h2F, _⟩
              refine Finset.mem_erase.mpr ⟨hf_ne_e, ?_⟩
              by_cases h1 : p0.1 = e <;> simp [f, h1, h1F, h2F]
            refine ⟨f, hf_mem, ?_⟩
            let P' := P.erase p0
            have hVP' : ValidPairing H ((F.erase e).erase f) (insert f B) P' := by
              refine ⟨?_, ?_, ?_⟩
              · intro q hq
                have hqne : q ≠ p0 := (Finset.mem_erase.mp hq).1
                have hqP : q ∈ P := (Finset.mem_erase.mp hq).2
                rcases hPmem q hqP with ⟨h1F, h2F, hq12⟩
                rcases hPdisj q hqP p0 hp0P hqne with ⟨d11, d12, d21, d22⟩
                have hq1e : q.1 ≠ e := by rcases hp0e with rfl | rfl <;> assumption
                have hq2e : q.2 ≠ e := by rcases hp0e with rfl | rfl <;> assumption
                have hq1f : q.1 ≠ f := by by_cases h1 : p0.1 = e <;> simp [f, h1, d11, d12]
                have hq2f : q.2 ≠ f := by by_cases h1 : p0.1 = e <;> simp [f, h1, d21, d22]
                exact ⟨Finset.mem_erase.mpr ⟨hq1f, Finset.mem_erase.mpr ⟨hq1e, h1F⟩⟩,
                  Finset.mem_erase.mpr ⟨hq2f, Finset.mem_erase.mpr ⟨hq2e, h2F⟩⟩, hq12⟩
              · intro p hp q hq hpq
                exact hPdisj p (Finset.mem_erase.mp hp).2 q (Finset.mem_erase.mp hq).2 hpq
              · intro A hA hdisj
                have hfA : f ∉ A := (Finset.disjoint_insert_right.mp hdisj).1
                have hAB : Disjoint A B := (Finset.disjoint_insert_right.mp hdisj).2
                obtain ⟨q, hqP, hq1, hq2⟩ := hPcov A hA hAB
                have hqne : q ≠ p0 := by
                  intro hqp
                  subst hqp
                  by_cases h1 : p0.1 = e
                  · exact hfA (by simp [f, h1, hq2])
                  · exact hfA (by simp [f, h1, hq1])
                exact ⟨q, Finset.mem_erase.mpr ⟨hqne, hqP⟩, hq1, hq2⟩
            have hcard'' : ((F.erase e).erase f).card = k'' := by
              rw [Finset.card_erase_of_mem hf_mem, Finset.card_erase_of_mem heF, hFk]; omega
            exact W_mono_pred (fun B' ⟨hsub, hno⟩ => ⟨subset_trans (Finset.subset_insert f B) hsub, hno⟩)
              k'' true ((F.erase e).erase f) (insert f B)
              (ih k'' (by omega) true ((F.erase e).erase f) (insert f B) P' hcard'' hVP')
          · push_neg at hhit
            obtain ⟨f, hf_mem⟩ := hFe_ne
            refine ⟨f, hf_mem, ?_⟩
            let P' := P.filter (fun p => p.1 ≠ f ∧ p.2 ≠ f)
            have hVP' : ValidPairing H ((F.erase e).erase f) (insert f B) P' := by
              refine ⟨?_, ?_, ?_⟩
              · intro p hp
                rcases Finset.mem_filter.mp hp with ⟨hpP, h1f, h2f⟩
                rcases hPmem p hpP with ⟨h1F, h2F, hne⟩
                rcases hhit p hpP with ⟨h1e, h2e⟩
                exact ⟨Finset.mem_erase.mpr ⟨h1f, Finset.mem_erase.mpr ⟨h1e, h1F⟩⟩,
                  Finset.mem_erase.mpr ⟨h2f, Finset.mem_erase.mpr ⟨h2e, h2F⟩⟩, hne⟩
              · intro p hp q hq hpq
                exact hPdisj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
              · intro A hA hdisj
                have hfA : f ∉ A := (Finset.disjoint_insert_right.mp hdisj).1
                have hAB : Disjoint A B := (Finset.disjoint_insert_right.mp hdisj).2
                obtain ⟨p, hpP, hp1, hp2⟩ := hPcov A hA hAB
                refine ⟨p, Finset.mem_filter.mpr ⟨hpP, fun h => hfA (h ▸ hp1), fun h => hfA (h ▸ hp2)⟩, hp1, hp2⟩
            have hcard'' : ((F.erase e).erase f).card = k'' := by
              rw [Finset.card_erase_of_mem hf_mem, Finset.card_erase_of_mem heF, hFk]; omega
            exact W_mono_pred (fun B' ⟨hsub, hno⟩ => ⟨subset_trans (Finset.subset_insert f B) hsub, hno⟩)
              k'' true ((F.erase e).erase f) (insert f B)
              (ih k'' (by omega) true ((F.erase e).erase f) (insert f B) P' hcard'' hVP')

/-! ### 4. Reduction to Fixed S0, Blue-to-Move, |R| ≤ 9, and Dense Potential ≥ 1024 -/

lemma K5Family_card_le : ∀ A ∈ K5Family, A.card ≤ 10 := by
  intro A hA
  rcases Finset.mem_image.mp hA with ⟨U, hU, rfl⟩
  exact cliqueEdges_card_le_ten (Finset.mem_filter.mp hU).2

lemma blueWinPred_of_no_disjoint_K5 (S : Finset (Fin 11)) {B : Finset Edge}
    (hsub : cliqueEdges S ⊆ B) (hno : ∀ A ∈ K5Family, ¬ Disjoint A B) :
    blueWinPred S B := by
  refine ⟨hsub, ?_⟩
  intro U hU hcl
  have hmem : cliqueEdges U ∈ K5Family :=
    Finset.mem_image.mpr ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩, rfl⟩
  apply hno (cliqueEdges U) hmem
  rw [Finset.disjoint_left]
  intro e heU heB
  have hsubU : cliqueEdges U ⊆ K11 \ B := (isClique_iff_cliqueEdges_subset (K11 \ B) U).mp hcl
  exact (Finset.mem_sdiff.mp (hsubU heU)).2 heB

lemma blue_wins_of_one_move_pairing
    (F : Finset Edge) (S : Finset (Fin 11)) (e : Edge) (heF : e ∈ F)
    (P : Finset (Edge × Edge))
    (hVP : ValidPairing K5Family (F.erase e) (insert e (cliqueEdges S)) P) :
    W (blueWinPred S) F.card false F (cliqueEdges S) := by
  have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨e, heF⟩
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hFpos)
  rw [hk']
  change ∃ e' ∈ F, W (blueWinPred S) k' true (F.erase e') (insert e' (cliqueEdges S))
  refine ⟨e, heF, ?_⟩
  have hcard' : (F.erase e).card = k' := by
    rw [Finset.card_erase_of_mem heF, hk']
    omega
  have hwin := blue_wins_of_pairing K5Family k' true (F.erase e) (insert e (cliqueEdges S)) P hcard' hVP
  exact W_mono_pred
    (fun B' ⟨hsub, hno⟩ =>
      blueWinPred_of_no_disjoint_K5 S (subset_trans (Finset.subset_insert e (cliqueEdges S)) hsub) hno)
    k' true (F.erase e) (insert e (cliqueEdges S)) hwin

/-- Closed purely static sub-proposition (no game tree `W`): for every dense 9-edge Red
    position on `boardE` whose Erdős–Selfridge potential is at least 1024, there exists one
    Blue opening move `e ∈ boardE \ R` followed by an explicit edge-disjoint pairing `P`
    covering all surviving `K5`s. (All positions with `esPot < 1024` are closed unconditionally
    by `blue_wins_of_esPot_lt`.) -/
def DenseNineEdgeOneMovePairing : Prop :=
  ∀ (R : Finset Edge), R ⊆ boardE → R.card ≤ 9 →
    1024 ≤ esPot K5Family (boardE \ R) (cliqueEdges S0) →
    ∃ e ∈ boardE \ R, ∃ P : Finset (Edge × Edge),
      ValidPairing K5Family ((boardE \ R).erase e) (insert e (cliqueEdges S0)) P

lemma blue_wins_le9_of_dense (hDense : DenseNineEdgeOneMovePairing)
    (R : Finset Edge) (hR : R ⊆ boardE) (hRcard : R.card ≤ 9) :
    W (blueWinPred S0) (boardE \ R).card false (boardE \ R) (cliqueEdges S0) := by
  by_cases hpot : esPot K5Family (boardE \ R) (cliqueEdges S0) < 1024
  · have hwin := blue_wins_of_esPot_lt K5Family K5Family_card_le
      (boardE \ R).card (boardE \ R) (cliqueEdges S0) rfl hpot
    exact W_mono_pred (fun B' ⟨hsub, hno⟩ => blueWinPred_of_no_disjoint_K5 S0 hsub hno)
      (boardE \ R).card false (boardE \ R) (cliqueEdges S0) hwin
  · obtain ⟨e, heF, P, hVP⟩ := hDense R hR hRcard (Nat.le_of_not_lt hpot)
    exact blue_wins_of_one_move_pairing (boardE \ R) S0 e heF P hVP

lemma boardE_card : boardE.card = 49 := by decide

lemma goal_of_dense (hDense : DenseNineEdgeOneMovePairing)
    (F : Finset Edge) (S : Finset (Fin 11)) (turn : Bool)
    (hS : S.card = 4) (hFK : F ⊆ K11) (hdisj : Disjoint F (cliqueEdges S))
    (hRle : (K11 \ (F ∪ cliqueEdges S)).card ≤ 8) :
    W (blueWinPred S) F.card turn F (cliqueEdges S) := by
  obtain ⟨π, hπ⟩ := exists_perm_map_S0 S hS
  let F' : Finset Edge := mapEdges π F
  have hF'K : F' ⊆ K11 := by
    rw [← mapEdges_K11 π]
    exact mapEdges_subset π hFK
  have hF'disj : Disjoint F' (cliqueEdges S0) := by
    rw [← hπ, ← mapEdges_cliqueEdges]
    exact mapEdges_disjoint π hdisj
  have hF'sub : F' ⊆ boardE := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨hF'K he, Finset.disjoint_left.mp hF'disj he⟩
  let R : Finset Edge := boardE \ F'
  have hRsub : R ⊆ boardE := Finset.sdiff_subset
  have hF'eq : boardE \ R = F' := by
    ext e
    simp only [R, Finset.mem_sdiff]
    constructor
    · rintro ⟨heE, hnot⟩
      by_contra hnotF
      exact hnot ⟨heE, hnotF⟩
    · intro heF
      exact ⟨hF'sub heF, fun h => h.2 heF⟩
  have hReq : R = mapEdges π (K11 \ (F ∪ cliqueEdges S)) := by
    rw [mapEdges_sdiff, mapEdges_K11, mapEdges_union, mapEdges_cliqueEdges, hπ]
    ext e
    simp only [R, boardE, F', Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hRcard : R.card ≤ 8 := by
    rw [hReq, mapEdges_card]
    exact hRle
  have hW' : W (blueWinPred S0) F'.card turn F' (cliqueEdges S0) := by
    cases turn with
    | false =>
      rw [← hF'eq]
      exact blue_wins_le9_of_dense hDense R hRsub (by omega)
    | true =>
      have hF'pos : 0 < F'.card := by
        have hsum : F'.card + R.card = boardE.card := by
          rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff]
          have : F' ∪ R = boardE := Finset.union_sdiff_of_subset hF'sub
          rw [this]
        have h49 := boardE_card
        omega
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hF'pos)
      rw [hk']
      change ∀ e ∈ F', W (blueWinPred S0) k' false (F'.erase e) (cliqueEdges S0)
      intro e heF'
      let R' : Finset Edge := insert e R
      have hR'sub : R' ⊆ boardE := Finset.insert_subset_iff.mpr ⟨hF'sub heF', hRsub⟩
      have hR'card : R'.card ≤ 9 := by
        have := Finset.card_insert_le e R
        omega
      have hF'er : boardE \ R' = F'.erase e := by
        rw [← hF'eq]
        ext x
        simp only [R', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hk'eq : k' = (boardE \ R').card := by
        rw [hF'er, Finset.card_erase_of_mem heF', hk']
        omega
      rw [hk'eq, ← hF'er]
      exact blue_wins_le9_of_dense hDense R' hR'sub hR'card
  have hcardF : F'.card = F.card := mapEdges_card π F
  rw [hcardF, ← hπ, ← mapEdges_cliqueEdges] at hW'
  have hWpull := W_mapEdges π (blueWinPred (S.map π.toEmbedding)) F.card turn F (cliqueEdges S) hW'
  exact W_mono_pred (fun B' h => (blueWinPred_mapEdges π S B').mp h) F.card turn F (cliqueEdges S) hWpull

end P778Helper

theorem goal : P778Helper.DenseNineEdgeOneMovePairing → (
  let K := (⊤ : SimpleGraph (Fin 11)).edgeFinset;
  let clique (G : Finset (Sym2 (Fin 11))) (S : Finset (Fin 11)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Sym2.mk a b ∈ G;
  let W (p : Finset (Sym2 (Fin 11)) → Prop) (k : ℕ) :=
    Nat.rec (motive := fun _ => Bool → Finset (Sym2 (Fin 11)) → Finset (Sym2 (Fin 11)) → Prop)
      (fun _ _ B => p B)
      (fun _ prev red F B => if red then ∀ e ∈ F, prev false (F.erase e) B
        else ∃ e ∈ F, prev true (F.erase e) (insert e B)) k;
  let cliqueEdges (S : Finset (Fin 11)) : Finset (Sym2 (Fin 11)) :=
    S.offDiag.image (fun p => Sym2.mk p.1 p.2);
  ∀ (F : Finset (Sym2 (Fin 11))) (S : Finset (Fin 11)) (turn : Bool),
    S.card = 4 → F ⊆ K → Disjoint F (cliqueEdges S) →
    (K \ (F ∪ cliqueEdges S)).card ≤ 8 →
    7 ≤ (K \ (F ∪ cliqueEdges S)).card + (if turn then 1 else 0) →
    W (fun B => cliqueEdges S ⊆ B ∧
      ∀ U : Finset (Fin 11), U.card = 5 → ¬ clique (K \ B) U)
      F.card turn F (cliqueEdges S)
) :=
  by
    intro hDense K clique W cliqueEdges F S turn hS hFK hdisj hRle _
    exact P778Helper.goal_of_dense hDense F S turn hS hFK hdisj hRle

#print axioms goal
end ProofMesh.Node_p778_eleven_ge7_k5_blocking_game
end
