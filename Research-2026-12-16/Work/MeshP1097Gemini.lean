import Mathlib.Data.Nat.NthRoot.Defs
/-
Task ID: L-erdos-p1097
Node ID: p1097_high_row_sum_link_excess
Allowed Imports: ["Mathlib"]
Source Check:
  - 检索 google-deepmind/formal-papers、anthropics/formal-math、openai/math、
    CGandGameEngineLearner/goldbach-proofs 及红蓝队成果库，未见可直接接入的现成
    Erdős 1097 高链接碰撞能量上界引理。
  - 复用本机 Codex 已严格核验的 5 条引理：
    relay_p1097_collision_edges_distinct、relay_p1097_link_pool_card、
    relay_p1097_choose_split、relay_p1097_link_le_available、relay_p1097_group_link_sum。
Proof Summary:
  1. 证明精确子集计数双射 relay_p1097_card_powersetCard_inter：
     对任意满足 P ⊆ G、L ⊆ G \ P、|P| = 4、4 ≤ f、i ≤ f - 4 的集合，
     含 P 且与 L 交为 i 元的 f 元子集数恰为 C(|L|, i) * C(|G| - 4 - |L|, f - 4 - i)。
  2. 证明无条件阈值求和恒等式 relay_p1097_above_eq_card_subsets（涵盖 f < 4 边界）：
     互补二项式和恰等于 |{F ∈ G.powersetCard f | P ⊆ F ∧ T - 1 ≤ |F ∩ L|}|。
  3. 证明全局双计数精确恒等式 relay_p1097_excess_double_count：
     |U| * mass = (∑ w ∈ U.image link, |{q ∈ U | link q = w}| * below w)
       + ∑ F ∈ G.powersetCard f, |{q ∈ U | prescribed q ⊆ F ∧ T - 1 ≤ |F ∩ linkEdges q|}|。
  4. 给出通向冻结目标不等式的精确归约 relay_p1097_goal_of_subset_excess_bound 与
     逐子集充分条件 relay_p1097_goal_of_pointwise_subset_bound。
  5. 剩余卡点（对各 f 元子集 F 的高链接碰撞数局部行对能量上界）见同目录 .gap.md。
-/
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
set_option warningAsError true
open scoped BigOperators

section
namespace ProofMesh.Node_p1097_high_row_sum_link_excess

theorem relay_p1097_collision_edges_distinct
    (B G : Finset (ℤ × ℤ)) (hGB : G ⊆ B)
    (a b c a' b' : ℤ) (hsum : a + b = a' + b')
    (hab : (a, b) ∈ G) (hac : (a, c) ∈ G)
    (ha'b' : (a', b') ∈ G) (ha'c : (a', c) ∈ G)
    (hcross : b' - a ∉ B.image (fun p => p.2 - p.1)) :
    ({(a, b), (a, c), (a', b'), (a', c)} : Finset (ℤ × ℤ)).card = 4 := by
  have haa' : a ≠ a' := by
    intro e
    subst a'
    exact hcross (Finset.mem_image.mpr ⟨(a, b'), hGB ha'b', rfl⟩)
  have hbc : b ≠ c := by
    intro e
    subst b
    apply hcross
    exact Finset.mem_image.mpr ⟨(a', c), hGB ha'c, by dsimp; omega⟩
  have hb'c : b' ≠ c := by
    intro e
    subst b'
    exact hcross (Finset.mem_image.mpr ⟨(a, c), hGB hac, rfl⟩)
  have hpair (x y : ℤ) : (a, x) ≠ (a', y) := by
    intro h
    exact haa' (congrArg Prod.fst h)
  have hpair1 : (a, b) ≠ (a, c) := by
    intro h
    exact hbc (congrArg Prod.snd h)
  have hpair2 : (a', b') ≠ (a', c) := by
    intro h
    exact hb'c (congrArg Prod.snd h)
  have h1 : (a, b) ∉ ({(a, c), (a', b'), (a', c)} : Finset (ℤ × ℤ)) := by
    simp [hpair, hpair1]
  have h2 : (a, c) ∉ ({(a', b'), (a', c)} : Finset (ℤ × ℤ)) := by
    simp [hpair]
  have h3 : (a', b') ∉ ({(a', c)} : Finset (ℤ × ℤ)) := by
    exact fun h => hpair2 (Finset.mem_singleton.mp h)
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

theorem relay_p1097_link_pool_card
    (A : Finset ℤ) (G : Finset (ℤ × ℤ))
    (a b c a' b' : ℤ) (hsum : a + b = a' + b') (haa' : a ≠ a')
    (hb : b ∈ A) (hb' : b' ∈ A) (ha : a ∈ A) (ha' : a' ∈ A)
    (hac : (a, c) ∈ G) (ha'c : (a', c) ∈ G) :
    let P := A.filter (fun x => (x, c) ∈ G ∧ x + (b' - a) ∈ A)
    (P \ {a, a'}).card = P.card - 2 := by
  dsimp only
  let P := A.filter (fun x => (x, c) ∈ G ∧ x + (b' - a) ∈ A)
  have hA : a ∈ P := Finset.mem_filter.mpr ⟨ha, hac, by
    have e : a + (b' - a) = b' := by omega
    simpa only [e] using hb'⟩
  have hA' : a' ∈ P := Finset.mem_filter.mpr ⟨ha', ha'c, by
    have e : a' + (b' - a) = b := by omega
    simpa only [e] using hb⟩
  have hs : ({a, a'} : Finset ℤ) ⊆ P := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hA
    · rw [Finset.mem_singleton.mp hx]
      exact hA'
  rw [Finset.card_sdiff_of_subset hs]
  simp [P, haa']

theorem relay_p1097_choose_split (g f w T : ℕ) (hw : w ≤ g - 4) :
    (if 4 ≤ f then (g - 4).choose (f - 4) else 0) =
    (if 4 ≤ f then
      ∑ i ∈ Finset.range (min (T - 1) (f - 4 + 1)),
        w.choose i * (g - 4 - w).choose (f - 4 - i)
    else 0) +
    (if 4 ≤ f then
      ∑ i ∈ Finset.Ico (min (T - 1) (f - 4 + 1)) (f - 4 + 1),
        w.choose i * (g - 4 - w).choose (f - 4 - i)
    else 0) := by
  by_cases hf : 4 ≤ f
  · simp only [ite_eq_left hf]
    let k := f - 4
    let cut := min (T - 1) (k + 1)
    let weight := fun i => w.choose i * (g - 4 - w).choose (k - i)
    change (g - 4).choose k = (∑ i ∈ Finset.range cut, weight i) +
      ∑ i ∈ Finset.Ico cut (k + 1), weight i
    have hv := Nat.add_choose_eq w (g - 4 - w) k
    rw [Nat.add_sub_of_le hw,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => w.choose i * (g - 4 - w).choose j) k] at hv
    rw [hv]
    exact (Finset.sum_range_add_sum_Ico weight (min_le_right _ _)).symm
  · simp [hf]

theorem relay_p1097_link_le_available
    (A : Finset ℤ) (B G : Finset (ℤ × ℤ)) (hGB : G ⊆ B)
    (a b c a' b' : ℤ) (hsum : a + b = a' + b')
    (ha : a ∈ A) (hb : b ∈ A) (ha' : a' ∈ A) (hb' : b' ∈ A)
    (hab : (a, b) ∈ G) (hac : (a, c) ∈ G)
    (ha'b' : (a', b') ∈ G) (ha'c : (a', c) ∈ G)
    (hcross : b' - a ∉ B.image (fun p => p.2 - p.1)) :
    let P := A.filter (fun x => (x, c) ∈ G ∧ x + (b' - a) ∈ A)
    P.card - 2 ≤ G.card - 4 := by
  dsimp only
  let P := A.filter (fun x => (x, c) ∈ G ∧ x + (b' - a) ∈ A)
  let prescribed : Finset (ℤ × ℤ) := {(a, b), (a, c), (a', b'), (a', c)}
  let remaining := (P \ {a, a'}).image (fun x => (x, c))
  have hpres : prescribed ⊆ G := by
    intro p hp
    simp only [prescribed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hab
    · exact hac
    · exact ha'b'
    · exact ha'c
  have hsub : remaining ⊆ G \ prescribed := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    have hx' := (Finset.mem_sdiff.mp hx).2
    have hne : x ≠ a ∧ x ≠ a' := by simpa using hx'
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.1, ?_⟩
    simp [prescribed, Prod.ext_iff, hne.1, hne.2]
  have hdist := relay_p1097_collision_edges_distinct B G hGB a b c a' b'
    hsum hab hac ha'b' ha'c hcross
  have haa' : a ≠ a' := by
    intro e
    subst a'
    exact hcross (Finset.mem_image.mpr ⟨(a, b'), hGB ha'b', rfl⟩)
  have hpcard := relay_p1097_link_pool_card A G a b c a' b' hsum haa' hb hb' ha ha' hac ha'c
  have hcard : remaining.card = P.card - 2 := by
    unfold remaining
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    exact hpcard
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_sdiff_of_subset hpres, hdist] at hle
  exact hle

theorem relay_p1097_group_link_sum {Q : Type*}
    (U : Finset Q) (link : Q → ℕ) (below : ℕ → ℕ) :
    (∑ w ∈ U.image link, (U.filter (fun q => link q = w)).card * below w) =
      ∑ q ∈ U, below (link q) := by
  classical
  calc
    _ = ∑ w ∈ U.image link, ∑ _q ∈ U.filter (fun q => link q = w), below w := by
      simp
    _ = _ := Finset.sum_fiberwise_of_maps_to' (fun _ => Finset.mem_image_of_mem link) below

/-- 精确子集双射：含 4 元指定集 P 且与不相交池 L 交为 i 元的 f 元子集数。 -/
theorem relay_p1097_card_powersetCard_inter {α : Type*} [DecidableEq α]
    (G P L : Finset α) (hPG : P ⊆ G) (hLG : L ⊆ G \ P)
    (hP : P.card = 4) (f i : ℕ) (hf : 4 ≤ f) (hi : i ≤ f - 4) :
    ((G.powersetCard f).filter (fun F => P ⊆ F ∧ (F ∩ L).card = i)).card =
      L.card.choose i * (G.card - 4 - L.card).choose (f - 4 - i) := by
  let R : Finset α := (G \ P) \ L
  have hRcard : R.card = G.card - 4 - L.card := by
    rw [Finset.card_sdiff_of_subset hLG, Finset.card_sdiff_of_subset hPG, hP]
  have hLG' : L ⊆ G := Finset.Subset.trans hLG Finset.sdiff_subset
  have hRG : R ⊆ G := Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset
  have hdisjPL : Disjoint P L := by
    rw [Finset.disjoint_left]
    intro x hxP hxL
    exact (Finset.mem_sdiff.mp (hLG hxL)).2 hxP
  have hdisjPR : Disjoint P R := by
    rw [Finset.disjoint_left]
    intro x hxP hxR
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxR).1).2 hxP
  have hdisjLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    exact (Finset.mem_sdiff.mp hxR).2 hxL
  have hdecomp : ∀ F : Finset α, F ⊆ G → P ⊆ F → F = P ∪ ((F ∩ L) ∪ (F ∩ R)) := by
    intro F hFG hPF
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, R]
    constructor
    · intro hxF
      by_cases hxP : x ∈ P
      · exact Or.inl hxP
      · by_cases hxL : x ∈ L
        · exact Or.inr (Or.inl ⟨hxF, hxL⟩)
        · exact Or.inr (Or.inr ⟨hxF, ⟨hFG hxF, hxP⟩, hxL⟩)
    · rintro (hxP | ⟨hxF, _⟩ | ⟨hxF, _⟩)
      · exact hPF hxP
      · exact hxF
      · exact hxF
  have hbij :
      ((G.powersetCard f).filter (fun F => P ⊆ F ∧ (F ∩ L).card = i)).card =
        (L.powersetCard i ×ˢ R.powersetCard (f - 4 - i)).card := by
    refine Finset.card_bij (fun F _ => (F ∩ L, F ∩ R)) ?_ ?_ ?_
    · intro F hF
      rcases Finset.mem_filter.mp hF with ⟨hFpow, hPF, hFL⟩
      rcases Finset.mem_powersetCard.mp hFpow with ⟨hFG, hFcard⟩
      have hdisj_FL_FR : Disjoint (F ∩ L) (F ∩ R) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjLR
      have hdisj_P_rest : Disjoint P ((F ∩ L) ∪ (F ∩ R)) :=
        Finset.disjoint_union_right.mpr
          ⟨Disjoint.mono_right Finset.inter_subset_right hdisjPL,
           Disjoint.mono_right Finset.inter_subset_right hdisjPR⟩
      have hcard_eq : F.card = P.card + ((F ∩ L).card + (F ∩ R).card) := by
        conv_lhs => rw [hdecomp F hFG hPF]
        rw [Finset.card_union_of_disjoint hdisj_P_rest,
          Finset.card_union_of_disjoint hdisj_FL_FR]
      have hFR : (F ∩ R).card = f - 4 - i := by omega
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hFL⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hFR⟩⟩
    · intro F₁ hF₁ F₂ hF₂ hEq
      rcases Finset.mem_filter.mp hF₁ with ⟨hF₁pow, hPF₁, _⟩
      rcases Finset.mem_filter.mp hF₂ with ⟨hF₂pow, hPF₂, _⟩
      have hFG₁ := (Finset.mem_powersetCard.mp hF₁pow).1
      have hFG₂ := (Finset.mem_powersetCard.mp hF₂pow).1
      have hL : F₁ ∩ L = F₂ ∩ L := congrArg Prod.fst hEq
      have hR : F₁ ∩ R = F₂ ∩ R := congrArg Prod.snd hEq
      rw [hdecomp F₁ hFG₁ hPF₁, hdecomp F₂ hFG₂ hPF₂, hL, hR]
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hX, hY⟩
      rcases Finset.mem_powersetCard.mp hX with ⟨hXL, hXcard⟩
      rcases Finset.mem_powersetCard.mp hY with ⟨hYR, hYcard⟩
      refine ⟨P ∪ (p.1 ∪ p.2), ?_, ?_⟩
      · have hdisjXY : Disjoint p.1 p.2 := Disjoint.mono hXL hYR hdisjLR
        have hdisjPXY : Disjoint P (p.1 ∪ p.2) :=
          Finset.disjoint_union_right.mpr
            ⟨Disjoint.mono_right hXL hdisjPL, Disjoint.mono_right hYR hdisjPR⟩
        have hsubG : P ∪ (p.1 ∪ p.2) ⊆ G :=
          Finset.union_subset hPG (Finset.union_subset (Finset.Subset.trans hXL hLG')
            (Finset.Subset.trans hYR hRG))
        have hcardF : (P ∪ (p.1 ∪ p.2)).card = f := by
          rw [Finset.card_union_of_disjoint hdisjPXY,
            Finset.card_union_of_disjoint hdisjXY, hP, hXcard, hYcard]
          omega
        have hinterL : (P ∪ (p.1 ∪ p.2)) ∩ L = p.1 := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxP | hx1 | hx2, hxL⟩
            · exact (Finset.disjoint_left.mp hdisjPL hxP hxL).elim
            · exact hx1
            · exact (Finset.disjoint_left.mp hdisjLR hxL (hYR hx2)).elim
          · intro hx1
            exact ⟨Or.inr (Or.inl hx1), hXL hx1⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsubG, hcardF⟩,
          Finset.subset_union_left, ?_⟩
        rw [hinterL, hXcard]
      · apply Prod.ext
        · ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxP | hx1 | hx2, hxL⟩
            · exact (Finset.disjoint_left.mp hdisjPL hxP hxL).elim
            · exact hx1
            · exact (Finset.disjoint_left.mp hdisjLR hxL (hYR hx2)).elim
          · intro hx1
            exact ⟨Or.inr (Or.inl hx1), hXL hx1⟩
        · ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxP | hx1 | hx2, hxR⟩
            · exact (Finset.disjoint_left.mp hdisjPR hxP hxR).elim
            · exact (Finset.disjoint_left.mp hdisjLR (hXL hx1) hxR).elim
            · exact hx2
          · intro hx2
            exact ⟨Or.inr (Or.inr hx2), hYR hx2⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hRcard]

/-- 互补区间二项式和恰等于满足阈值 T - 1 ≤ |F ∩ L| 的含 P 子集个数（对全部 f 成立）。 -/
theorem relay_p1097_above_eq_card_subsets {α : Type*} [DecidableEq α]
    (G P L : Finset α) (hPG : P ⊆ G) (hLG : L ⊆ G \ P)
    (hP : P.card = 4) (f T : ℕ) :
    (if 4 ≤ f then
      ∑ i ∈ Finset.Ico (min (T - 1) (f - 4 + 1)) (f - 4 + 1),
        L.card.choose i * (G.card - 4 - L.card).choose (f - 4 - i)
    else 0) =
    ((G.powersetCard f).filter (fun F => P ⊆ F ∧ T - 1 ≤ (F ∩ L).card)).card := by
  by_cases hf : 4 ≤ f
  · rw [ite_eq_left hf]
    let S := (G.powersetCard f).filter (fun F => P ⊆ F ∧ T - 1 ≤ (F ∩ L).card)
    have hdisjPL : Disjoint P L := by
      rw [Finset.disjoint_left]
      intro x hxP hxL
      exact (Finset.mem_sdiff.mp (hLG hxL)).2 hxP
    have hmaps : ∀ F ∈ S, (F ∩ L).card ∈ Finset.Ico (min (T - 1) (f - 4 + 1)) (f - 4 + 1) := by
      intro F hF
      rcases Finset.mem_filter.mp hF with ⟨hFpow, hPF, hge⟩
      have hFcard : F.card = f := (Finset.mem_powersetCard.mp hFpow).2
      have hdisj_P_FL : Disjoint P (F ∩ L) :=
        Disjoint.mono_right Finset.inter_subset_right hdisjPL
      have hsub : P ∪ (F ∩ L) ⊆ F := Finset.union_subset hPF Finset.inter_subset_left
      have hle : 4 + (F ∩ L).card ≤ f := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_P_FL, hP, hFcard] at hc
        exact hc
      exact Finset.mem_Ico.mpr ⟨le_trans (min_le_left _ _) hge, by omega⟩
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hfib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rcases Finset.mem_Ico.mp hi with ⟨himin, hilt⟩
    have hi_le : i ≤ f - 4 := by omega
    have hge_i : T - 1 ≤ i := by omega
    rw [← relay_p1097_card_powersetCard_inter G P L hPG hLG hP f i hf hi_le]
    congr 1
    ext F
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨hFpow, hPF, hcard⟩
      exact ⟨⟨hFpow, hPF, hcard ▸ hge_i⟩, hcard⟩
    · rintro ⟨⟨hFpow, hPF, _⟩, hcard⟩
      exact ⟨hFpow, hPF, hcard⟩
  · rw [ite_eq_right hf]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro F hFpow hcond
    have hFcard : F.card = f := (Finset.mem_powersetCard.mp hFpow).2
    have hle : 4 ≤ f := by
      have hc := Finset.card_le_card hcond.1
      rw [hP, hFcard] at hc
      exact hc
    exact hf hle

def relayP1097Prescribed (q : (((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ))) : Finset (ℤ × ℤ) :=
  {(q.1.1.1, q.1.1.2), (q.1.1.1, q.1.2), (q.2.1.1, q.2.1.2), (q.2.1.1, q.1.2)}

def relayP1097LinkEdges (A : Finset ℤ) (G : Finset (ℤ × ℤ))
    (q : (((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ))) : Finset (ℤ × ℤ) :=
  ((A.filter (fun x => (x, q.1.2) ∈ G ∧ x + (q.2.1.2 - q.1.1.1) ∈ A)) \
    {q.1.1.1, q.2.1.1}).image (fun x => (x, q.1.2))

/-- 全局双计数精确恒等式：将 |U| * mass 精确拆成 below 分组和与对 f 元子集 F 的高链接计数和。 -/
theorem relay_p1097_excess_double_count
    (A : Finset ℤ) (B G : Finset (ℤ × ℤ)) (hGB : G ⊆ B)
    (U : Finset ((((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ)))) (f T : ℕ)
    (hU : ∀ q ∈ U,
      q.1.1.1 ∈ A ∧ q.1.1.2 ∈ A ∧ q.1.2 ∈ A ∧
      q.2.1.1 ∈ A ∧ q.2.1.2 ∈ A ∧
      q.1.1.1 + q.1.1.2 = q.2.1.1 + q.2.1.2 ∧
      (q.1.1.1, q.1.1.2) ∈ G ∧ (q.1.1.1, q.1.2) ∈ G ∧
      (q.2.1.1, q.2.1.2) ∈ G ∧ (q.2.1.1, q.1.2) ∈ G ∧
      q.2.1.2 - q.1.1.1 ∉ B.image (fun p => p.2 - p.1)) :
    let link := fun q : (((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ)) =>
      (A.filter (fun x => (x, q.1.2) ∈ G ∧ x + (q.2.1.2 - q.1.1.1) ∈ A)).card - 2
    let below := fun w : ℕ => if 4 ≤ f then
      ∑ i ∈ Finset.range (min (T - 1) (f - 4 + 1)),
        w.choose i * (G.card - 4 - w).choose (f - 4 - i) else 0
    let mass := if 4 ≤ f then (G.card - 4).choose (f - 4) else 0
    U.card * mass =
      (∑ w ∈ U.image link, (U.filter (fun q => link q = w)).card * below w) +
      ∑ F ∈ G.powersetCard f,
        (U.filter (fun q => relayP1097Prescribed q ⊆ F ∧
          T - 1 ≤ (F ∩ relayP1097LinkEdges A G q).card)).card := by
  classical
  dsimp only
  let link := fun q : (((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ)) =>
    (A.filter (fun x => (x, q.1.2) ∈ G ∧ x + (q.2.1.2 - q.1.1.1) ∈ A)).card - 2
  let below := fun w : ℕ => if 4 ≤ f then
    ∑ i ∈ Finset.range (min (T - 1) (f - 4 + 1)),
      w.choose i * (G.card - 4 - w).choose (f - 4 - i) else 0
  let above := fun w : ℕ => if 4 ≤ f then
    ∑ i ∈ Finset.Ico (min (T - 1) (f - 4 + 1)) (f - 4 + 1),
      w.choose i * (G.card - 4 - w).choose (f - 4 - i) else 0
  let mass := if 4 ≤ f then (G.card - 4).choose (f - 4) else 0
  have hstep1 : U.card * mass = ∑ q ∈ U, below (link q) + ∑ q ∈ U, above (link q) := by
    rw [← Finset.sum_add_distrib]
    calc
      U.card * mass = ∑ _q ∈ U, mass := by simp
      _ = ∑ q ∈ U, (below (link q) + above (link q)) := by
        refine Finset.sum_congr rfl ?_
        intro q hq
        obtain ⟨ha, hb, _hc, ha', hb', hsum, hab, hac, ha'b', ha'c, hcross⟩ := hU q hq
        have hw := relay_p1097_link_le_available A B G hGB
          q.1.1.1 q.1.1.2 q.1.2 q.2.1.1 q.2.1.2 hsum ha hb ha' hb' hab hac ha'b' ha'c hcross
        exact relay_p1097_choose_split G.card f (link q) T hw
  have hstep2 : ∑ q ∈ U, above (link q) =
      ∑ F ∈ G.powersetCard f,
        (U.filter (fun q => relayP1097Prescribed q ⊆ F ∧
          T - 1 ≤ (F ∩ relayP1097LinkEdges A G q).card)).card := by
    have hq_eq : ∀ q ∈ U,
        above (link q) =
          ((G.powersetCard f).filter (fun F => relayP1097Prescribed q ⊆ F ∧
            T - 1 ≤ (F ∩ relayP1097LinkEdges A G q).card)).card := by
      intro q hq
      obtain ⟨ha, hb, _hc, ha', hb', hsum, hab, hac, ha'b', ha'c, hcross⟩ := hU q hq
      have hPG : relayP1097Prescribed q ⊆ G := by
        intro p hp
        simp only [relayP1097Prescribed, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact hab
        · exact hac
        · exact ha'b'
        · exact ha'c
      have hLG : relayP1097LinkEdges A G q ⊆ G \ relayP1097Prescribed q := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        have hx' := (Finset.mem_sdiff.mp hx).2
        have hne : x ≠ q.1.1.1 ∧ x ≠ q.2.1.1 := by simpa using hx'
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.1, ?_⟩
        simp [relayP1097Prescribed, Prod.ext_iff, hne.1, hne.2]
      have hPcard : (relayP1097Prescribed q).card = 4 :=
        relay_p1097_collision_edges_distinct B G hGB
          q.1.1.1 q.1.1.2 q.1.2 q.2.1.1 q.2.1.2 hsum hab hac ha'b' ha'c hcross
      have haa' : q.1.1.1 ≠ q.2.1.1 := by
        intro e
        apply hcross
        refine Finset.mem_image.mpr ⟨(q.2.1.1, q.2.1.2), hGB ha'b', ?_⟩
        dsimp only
        omega
      have hLcard : (relayP1097LinkEdges A G q).card = link q := by
        unfold relayP1097LinkEdges
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
        exact relay_p1097_link_pool_card A G
          q.1.1.1 q.1.1.2 q.1.2 q.2.1.1 q.2.1.2 hsum haa' hb hb' ha ha' hac ha'c
      have habove := relay_p1097_above_eq_card_subsets G (relayP1097Prescribed q)
        (relayP1097LinkEdges A G q) hPG hLG hPcard f T
      simpa only [above, hLcard] using habove
    calc
      ∑ q ∈ U, above (link q)
          = ∑ q ∈ U, ((G.powersetCard f).filter (fun F => relayP1097Prescribed q ⊆ F ∧
              T - 1 ≤ (F ∩ relayP1097LinkEdges A G q).card)).card :=
        Finset.sum_congr rfl hq_eq
      _ = ∑ q ∈ U, ∑ F ∈ G.powersetCard f,
            (if relayP1097Prescribed q ⊆ F ∧
              T - 1 ≤ (F ∩ relayP1097LinkEdges A G q).card then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro q _
        rw [Finset.card_filter]
      _ = ∑ F ∈ G.powersetCard f, ∑ q ∈ U,
            (if relayP1097Prescribed q ⊆ F ∧
              T - 1 ≤ (F ∩ relayP1097LinkEdges A G q).card then 1 else 0) :=
        Finset.sum_comm
      _ = ∑ F ∈ G.powersetCard f,
            (U.filter (fun q => relayP1097Prescribed q ⊆ F ∧
              T - 1 ≤ (F ∩ relayP1097LinkEdges A G q).card)).card := by
        refine Finset.sum_congr rfl ?_
        intro F _
        rw [Finset.card_filter]
  rw [hstep1, ← relay_p1097_group_link_sum U link below, hstep2]

/-- 由子集总高链接碰撞上界直接闭合冻结目标不等式。 -/
theorem relay_p1097_goal_of_subset_excess_bound
    (A : Finset ℤ) (B G : Finset (ℤ × ℤ)) (hGB : G ⊆ B)
    (U : Finset ((((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ)))) (f T h n : ℕ)
    (hU : ∀ q ∈ U,
      q.1.1.1 ∈ A ∧ q.1.1.2 ∈ A ∧ q.1.2 ∈ A ∧
      q.2.1.1 ∈ A ∧ q.2.1.2 ∈ A ∧
      q.1.1.1 + q.1.1.2 = q.2.1.1 + q.2.1.2 ∧
      (q.1.1.1, q.1.1.2) ∈ G ∧ (q.1.1.1, q.1.2) ∈ G ∧
      (q.2.1.1, q.2.1.2) ∈ G ∧ (q.2.1.1, q.1.2) ∈ G ∧
      q.2.1.2 - q.1.1.1 ∉ B.image (fun p => p.2 - p.1))
    (hbound :
      (∑ F ∈ G.powersetCard f,
        (U.filter (fun q => relayP1097Prescribed q ⊆ F ∧
          T - 1 ≤ (F ∩ relayP1097LinkEdges A G q).card)).card) +
        G.card.choose f * h ≤
      G.card.choose f * Nat.nthRoot 5 (n ^ 16)) :
    let link := fun q : (((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ)) =>
      (A.filter (fun x => (x, q.1.2) ∈ G ∧ x + (q.2.1.2 - q.1.1.1) ∈ A)).card - 2
    let below := fun w : ℕ => if 4 ≤ f then
      ∑ i ∈ Finset.range (min (T - 1) (f - 4 + 1)),
        w.choose i * (G.card - 4 - w).choose (f - 4 - i) else 0
    let mass := if 4 ≤ f then (G.card - 4).choose (f - 4) else 0
    U.card * mass + G.card.choose f * h ≤
      G.card.choose f * Nat.nthRoot 5 (n ^ 16) +
      ∑ w ∈ U.image link, (U.filter (fun q => link q = w)).card * below w := by
  dsimp only
  have heq := relay_p1097_excess_double_count A B G hGB U f T hU
  dsimp only at heq
  rw [heq]
  omega

/-- 逐子集充分条件：若每个 f 元子集 F 满足高链接碰撞数 + h ≤ ⌊n^(16/5)⌋，则冻结目标成立。 -/
theorem relay_p1097_goal_of_pointwise_subset_bound
    (A : Finset ℤ) (B G : Finset (ℤ × ℤ)) (hGB : G ⊆ B)
    (U : Finset ((((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ)))) (f T h n : ℕ)
    (hU : ∀ q ∈ U,
      q.1.1.1 ∈ A ∧ q.1.1.2 ∈ A ∧ q.1.2 ∈ A ∧
      q.2.1.1 ∈ A ∧ q.2.1.2 ∈ A ∧
      q.1.1.1 + q.1.1.2 = q.2.1.1 + q.2.1.2 ∧
      (q.1.1.1, q.1.1.2) ∈ G ∧ (q.1.1.1, q.1.2) ∈ G ∧
      (q.2.1.1, q.2.1.2) ∈ G ∧ (q.2.1.1, q.1.2) ∈ G ∧
      q.2.1.2 - q.1.1.1 ∉ B.image (fun p => p.2 - p.1))
    (hpt : ∀ F ∈ G.powersetCard f,
      (U.filter (fun q => relayP1097Prescribed q ⊆ F ∧
        T - 1 ≤ (F ∩ relayP1097LinkEdges A G q).card)).card + h ≤
        Nat.nthRoot 5 (n ^ 16)) :
    let link := fun q : (((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ)) =>
      (A.filter (fun x => (x, q.1.2) ∈ G ∧ x + (q.2.1.2 - q.1.1.1) ∈ A)).card - 2
    let below := fun w : ℕ => if 4 ≤ f then
      ∑ i ∈ Finset.range (min (T - 1) (f - 4 + 1)),
        w.choose i * (G.card - 4 - w).choose (f - 4 - i) else 0
    let mass := if 4 ≤ f then (G.card - 4).choose (f - 4) else 0
    U.card * mass + G.card.choose f * h ≤
      G.card.choose f * Nat.nthRoot 5 (n ^ 16) +
      ∑ w ∈ U.image link, (U.filter (fun q => link q = w)).card * below w := by
  apply relay_p1097_goal_of_subset_excess_bound A B G hGB U f T h n hU
  have hsum :
      (∑ F ∈ G.powersetCard f,
        ((U.filter (fun q => relayP1097Prescribed q ⊆ F ∧
          T - 1 ≤ (F ∩ relayP1097LinkEdges A G q).card)).card + h)) ≤
      ∑ _F ∈ G.powersetCard f, Nat.nthRoot 5 (n ^ 16) :=
    Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_powersetCard, smul_eq_mul, smul_eq_mul] at hsum
  exact hsum

end ProofMesh.Node_p1097_high_row_sum_link_excess
end

#print axioms ProofMesh.Node_p1097_high_row_sum_link_excess.relay_p1097_goal_of_pointwise_subset_bound
