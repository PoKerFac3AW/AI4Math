import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

set_option warningAsError true

theorem relay_p1097_collision_edges_distinct
    (B G : Finset (ℤ × ℤ)) (hGB : G ⊆ B)
    (a b c a' b' : ℤ) (hsum : a + b = a' + b')
    (hab : (a,b) ∈ G) (hac : (a,c) ∈ G)
    (ha'b' : (a',b') ∈ G) (ha'c : (a',c) ∈ G)
    (hcross : b' - a ∉ B.image (fun p => p.2 - p.1)) :
    ({(a,b), (a,c), (a',b'), (a',c)} : Finset (ℤ × ℤ)).card = 4 := by
  have haa' : a ≠ a' := by
    intro e
    subst a'
    exact hcross (Finset.mem_image.mpr ⟨(a,b'), hGB ha'b', rfl⟩)
  have hbc : b ≠ c := by
    intro e
    subst b
    apply hcross
    exact Finset.mem_image.mpr ⟨(a',c), hGB ha'c, by dsimp; omega⟩
  have hb'c : b' ≠ c := by
    intro e
    subst b'
    exact hcross (Finset.mem_image.mpr ⟨(a,c), hGB hac, rfl⟩)
  have hpair (x y : ℤ) : (a,x) ≠ (a',y) := by
    intro h
    exact haa' (congrArg Prod.fst h)
  have hpair1 : (a,b) ≠ (a,c) := by
    intro h
    exact hbc (congrArg Prod.snd h)
  have hpair2 : (a',b') ≠ (a',c) := by
    intro h
    exact hb'c (congrArg Prod.snd h)
  have h1 : (a,b) ∉ ({(a,c),(a',b'),(a',c)} : Finset (ℤ × ℤ)) := by
    simp [hpair, hpair1]
  have h2 : (a,c) ∉ ({(a',b'),(a',c)} : Finset (ℤ × ℤ)) := by
    simp [hpair]
  have h3 : (a',b') ∉ ({(a',c)} : Finset (ℤ × ℤ)) := by
    exact fun h => hpair2 (Finset.mem_singleton.mp h)
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

#print axioms relay_p1097_collision_edges_distinct
theorem relay_p1097_link_pool_card
    (A : Finset ℤ) (G : Finset (ℤ × ℤ))
    (a b c a' b' : ℤ) (hsum : a + b = a' + b') (haa' : a ≠ a')
    (hb : b ∈ A) (hb' : b' ∈ A) (ha : a ∈ A) (ha' : a' ∈ A)
    (hac : (a,c) ∈ G) (ha'c : (a',c) ∈ G) :
    let P := A.filter (fun x => (x,c) ∈ G ∧ x + (b'-a) ∈ A)
    (P \ {a,a'}).card = P.card - 2 := by
  dsimp only
  let P := A.filter (fun x => (x,c) ∈ G ∧ x + (b'-a) ∈ A)
  have hA : a ∈ P := Finset.mem_filter.mpr ⟨ha, hac, by
    have e : a + (b'-a) = b' := by omega
    simpa only [e] using hb'⟩
  have hA' : a' ∈ P := Finset.mem_filter.mpr ⟨ha', ha'c, by
    have e : a' + (b'-a) = b := by omega
    simpa only [e] using hb⟩
  have hs : ({a,a'} : Finset ℤ) ⊆ P := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hA
    · rw [Finset.mem_singleton.mp hx]
      exact hA'
  rw [Finset.card_sdiff_of_subset hs]
  simp [P, haa']

#print axioms relay_p1097_link_pool_card


open scoped BigOperators in
theorem relay_p1097_choose_split (g f w T : ℕ) (hw : w ≤ g - 4) :
    (if 4 ≤ f then (g-4).choose (f-4) else 0) =
    (if 4 ≤ f then
        ∑ i ∈ Finset.range (min (T-1) (f-4+1)),
          w.choose i * (g-4-w).choose (f-4-i)
      else 0) +
    (if 4 ≤ f then
        ∑ i ∈ Finset.Ico (min (T-1) (f-4+1)) (f-4+1),
          w.choose i * (g-4-w).choose (f-4-i)
      else 0) := by
  by_cases hf : 4 ≤ f
  · simp only [ite_eq_left hf]
    let k := f - 4
    let cut := min (T-1) (k+1)
    let weight := fun i => w.choose i * (g-4-w).choose (k-i)
    change (g-4).choose k = (∑ i ∈ Finset.range cut, weight i) +
      ∑ i ∈ Finset.Ico cut (k+1), weight i
    have hv := Nat.add_choose_eq w (g-4-w) k
    rw [Nat.add_sub_of_le hw, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => w.choose i * (g-4-w).choose j) k] at hv
    rw [hv]
    exact (Finset.sum_range_add_sum_Ico weight (min_le_right _ _)).symm
  · simp [hf]

#print axioms relay_p1097_choose_split
theorem relay_p1097_link_le_available
    (A : Finset ℤ) (B G : Finset (ℤ × ℤ)) (hGB : G ⊆ B)
    (a b c a' b' : ℤ) (hsum : a+b = a'+b')
    (ha : a ∈ A) (hb : b ∈ A) (ha' : a' ∈ A) (hb' : b' ∈ A)
    (hab : (a,b) ∈ G) (hac : (a,c) ∈ G)
    (ha'b' : (a',b') ∈ G) (ha'c : (a',c) ∈ G)
    (hcross : b' - a ∉ B.image (fun p => p.2-p.1)) :
    let P := A.filter (fun x => (x,c) ∈ G ∧ x+(b'-a) ∈ A)
    P.card - 2 ≤ G.card - 4 := by
  dsimp only
  let P := A.filter (fun x => (x,c) ∈ G ∧ x+(b'-a) ∈ A)
  let prescribed : Finset (ℤ × ℤ) := {(a,b),(a,c),(a',b'),(a',c)}
  let remaining := (P \ {a,a'}).image (fun x => (x,c))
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
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have hx' := (Finset.mem_sdiff.mp hx).2
    have hne : x ≠ a ∧ x ≠ a' := by simpa using hx'
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.1, ?_⟩
    simp [prescribed, Prod.ext_iff, hne.1, hne.2]
  have hdist := relay_p1097_collision_edges_distinct B G hGB a b c a' b'
    hsum hab hac ha'b' ha'c hcross
  have haa' : a ≠ a' := by
    intro e
    subst a'
    exact hcross (Finset.mem_image.mpr ⟨(a,b'), hGB ha'b', rfl⟩)
  have hpcard := relay_p1097_link_pool_card A G a b c a' b' hsum haa' hb hb' ha ha' hac ha'c
  have hcard : remaining.card = P.card - 2 := by
    unfold remaining
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    exact hpcard
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_sdiff_of_subset hpres, hdist] at hle
  exact hle

#print axioms relay_p1097_link_le_available

open scoped BigOperators in
theorem relay_p1097_group_link_sum {Q : Type*}
    (U : Finset Q) (link : Q → ℕ) (below : ℕ → ℕ) :
    (∑ w ∈ U.image link, (U.filter (fun q => link q = w)).card * below w) =
      ∑ q ∈ U, below (link q) := by
  classical
  calc
    _ = ∑ w ∈ U.image link, ∑ _q ∈ U.filter (fun q => link q = w), below w := by
      simp
    _ = _ := Finset.sum_fiberwise_of_maps_to' (fun _ => Finset.mem_image_of_mem link) below

#print axioms relay_p1097_group_link_sum

open scoped BigOperators in
theorem relay_p1097_tail_goal_iff {Q : Type*}
    (U : Finset Q) (link : Q → ℕ) (below tail : ℕ → ℕ)
    (mass offset bound : ℕ)
    (hsplit : ∀ q ∈ U, mass = below (link q) + tail (link q)) :
    U.card * mass + offset ≤
        bound + ∑ w ∈ U.image link, (U.filter (fun q => link q = w)).card * below w ↔
      (∑ q ∈ U, tail (link q)) + offset ≤ bound := by
  classical
  have htotal : U.card * mass = (∑ q ∈ U, below (link q)) + ∑ q ∈ U, tail (link q) := by
    calc
      _ = ∑ _q ∈ U, mass := by simp
      _ = ∑ q ∈ U, (below (link q) + tail (link q)) := Finset.sum_congr rfl hsplit
      _ = _ := Finset.sum_add_distrib
  rw [htotal, relay_p1097_group_link_sum]
  omega

#print axioms relay_p1097_tail_goal_iff
