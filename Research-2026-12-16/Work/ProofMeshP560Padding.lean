import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open SimpleGraph

namespace ProofMeshP560Padding

private def HasBiclique {V : Type*} (n : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ A B : Finset V, A.card = n ∧ B.card = n ∧ Disjoint A B ∧
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

private def RamseyBiclique {V : Type*} (n : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ R : SimpleGraph V, R ≤ G → HasBiclique n R ∨ HasBiclique n (G \ R)

private theorem biclique_map {V W : Type*} {n : ℕ} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : V ↪ W)
    (hAdj : ∀ {a b : V}, G.Adj a b → H.Adj (e a) (e b))
    (h : HasBiclique n G) : HasBiclique n H := by
  obtain ⟨A, B, hA, hB, hDisj, hAB⟩ := h
  refine ⟨A.map e, B.map e, by simpa, by simpa, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hxA hxB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxA
    obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hxB
    exact Finset.disjoint_left.mp hDisj ha (e.injective hba ▸ hb)
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hAdj (hAB a ha b hb)

private theorem ramsey_of_induced_embedding {V W : Type*} {n : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ↪g H)
    (hG : RamseyBiclique n G) : RamseyBiclique n H := by
  intro R hRH
  let red := R.comap e
  have hRG : red ≤ G := fun a b hab => e.map_adj_iff.mp (hRH hab)
  rcases hG red hRG with hRed | hBlue
  · exact Or.inl (biclique_map e.toEmbedding (fun hab => hab) hRed)
  · exact Or.inr (biclique_map (G := G \ red) (H := H \ R) e.toEmbedding
        (fun hab => ⟨e.map_adj_iff.mpr hab.1, hab.2⟩) hBlue)

private theorem sum_degree_inl {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel (G ⊕g H).Adj] (v : V) :
    (G ⊕g H).degree (Sum.inl v) = G.degree v := by
  apply (Embedding.degree_eq_of_neighborSet_subset_range
    (f := Embedding.sumInl) (v := v))
  rintro (u | w) hu
  · exact ⟨u, rfl⟩
  · have hbad : (G ⊕g H).Adj (Sum.inl v) (Sum.inr w) := hu
    simp [SimpleGraph.sum_adj] at hbad

private theorem sum_degree_inr {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (w : W) :
    (G ⊕g H).degree (Sum.inr w) = H.degree w := by
  apply (Embedding.degree_eq_of_neighborSet_subset_range
    (f := Embedding.sumInr) (v := w))
  rintro (v | u) hu
  · have hbad : (G ⊕g H).Adj (Sum.inr w) (Sum.inl v) := hu
    simp [SimpleGraph.sum_adj] at hbad
  · exact ⟨u, rfl⟩

private theorem sum_edge_count {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] :
    (G ⊕g H).edgeFinset.card = G.edgeFinset.card + H.edgeFinset.card := by
  have h := (G ⊕g H).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h
  simp_rw [sum_degree_inl G H, sum_degree_inr G H] at h
  rw [G.sum_degrees_eq_twice_card_edges, H.sum_degrees_eq_twice_card_edges] at h
  omega

theorem padFiniteRamseyGraph (p k n : ℕ) (F : SimpleGraph (Fin p))
    [DecidableRel F.Adj]
    (hmin : ∀ v : Fin p, 2 * n - 1 ≤ F.degree v)
    (hRamsey : RamseyBiclique n F)
    (hkmin : 2 * n - 1 ≤ k - 1) (hkbig : n ^ 2 < k - 1) :
    ∃ G : SimpleGraph (Fin (p + k)), ∃ _ : DecidableRel G.Adj,
      (∀ v, 2 * n - 1 ≤ G.degree v) ∧
      (∃ v, n ^ 2 < G.degree v) ∧
      RamseyBiclique n G ∧
      G.edgeFinset.card = F.edgeFinset.card + k.choose 2 := by
  classical
  let K : SimpleGraph (Fin k) := ⊤
  let pad := F ⊕g K
  let iso := Iso.map finSumFinEquiv pad
  have hTop (v : Fin k) : K.degree v = k - 1 := by
    have h : K.IsUniversal v := by
      intro w hw
      exact (SimpleGraph.top_adj _ _).mpr hw
    simpa using (K.degree_eq_card_sub_one v).mpr h
  have hEmb : F ↪g pad.map finSumFinEquiv := iso.toEmbedding.comp Embedding.sumInl
  let d : DecidableRel (pad.map finSumFinEquiv).Adj := Classical.decRel _
  refine ⟨pad.map finSumFinEquiv, d, ?_, ?_, ramsey_of_induced_embedding hEmb hRamsey, ?_⟩
  · intro v
    obtain ⟨u, rfl⟩ := iso.surjective v
    rw [iso.degree_eq]
    dsimp only [pad]
    rcases u with a | b
    · have h := sum_degree_inl F K a
      simp only [← SimpleGraph.ncard_neighborSet] at h ⊢
      rw [h, SimpleGraph.ncard_neighborSet]
      exact hmin a
    · have h := (sum_degree_inr F K b).trans (hTop b)
      simp only [← SimpleGraph.ncard_neighborSet] at h ⊢
      exact h ▸ hkmin
  · have hk : 0 < k := by omega
    let v : Fin k := ⟨0, hk⟩
    refine ⟨iso (.inr v), ?_⟩
    rw [iso.degree_eq]
    dsimp only [pad]
    have h := (sum_degree_inr F K v).trans (hTop v)
    simp only [← SimpleGraph.ncard_neighborSet] at h ⊢
    exact h ▸ hkbig
  · rw [← iso.card_edgeFinset_eq, sum_edge_count F K]
    have hK : K.edgeFinset.card = k.choose 2 := by
      simpa only [Fintype.card_fin] using
        (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin k))
    exact congrArg (fun m => F.edgeFinset.card + m) hK

private def CubicRamseyBound (highDegree : Bool) : Prop :=
  ∃ C N₀ : ℕ, 0 < C ∧ 1 ≤ N₀ ∧ ∀ n ≥ N₀,
    ∀ (p : ℕ) (G : SimpleGraph (Fin p)) [DecidableRel G.Adj],
      (∀ v, 2 * n - 1 ≤ G.degree v) →
      (highDegree = true → ∃ v, n ^ 2 < G.degree v) →
      RamseyBiclique n G → n ^ 3 * 2 ^ n ≤ C * G.edgeFinset.card

private theorem square_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
      nlinarith [Nat.mul_le_mul_left n (show 3 ≤ n by omega)]
    rw [pow_succ]
    exact hstep.trans (by omega)

theorem cubicRamseyBound_highDegree_iff : CubicRamseyBound true ↔ CubicRamseyBound false := by
  constructor
  · rintro ⟨C, N₀, hC, hN₀, hBound⟩
    refine ⟨2 * C, max N₀ (max 4 (8 * C)), by omega, by omega, ?_⟩
    intro n hn p F inst hmin _ hRamsey
    have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn₁ := le_trans (le_max_right N₀ (max 4 (8 * C))) hn
    have hn₄ : 4 ≤ n := (le_max_left 4 (8 * C)).trans hn₁
    have hnC : 8 * C ≤ n := (le_max_right 4 (8 * C)).trans hn₁
    let k := n ^ 2 + 2
    have hnn : 2 * n ≤ n ^ 2 := by
      simpa [pow_two, Nat.mul_comm] using Nat.mul_le_mul_left n (show 2 ≤ n by omega)
    obtain ⟨G, instG, hGmin, hGmax, hGRamsey, hEdges⟩ :=
      padFiniteRamseyGraph p k n F hmin hRamsey (by dsimp [k]; omega) (by dsimp [k]; omega)
    have h := @hBound n hn₀ (p + k) G instG hGmin (fun _ => hGmax) hGRamsey
    rw [hEdges, Nat.mul_add] at h
    have hk : k ≤ 2 * n ^ 2 := by dsimp [k]; omega
    have hCost : k.choose 2 ≤ 4 * n ^ 4 :=
      (Nat.choose_le_pow k 2).trans ((Nat.pow_le_pow_left hk 2).trans_eq (by ring))
    have hAbsorb : 2 * (C * k.choose 2) ≤ n ^ 3 * 2 ^ n := by
      calc
        _ ≤ 2 * (C * (4 * n ^ 4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hCost)
        _ = (8 * C) * n ^ 4 := by ring
        _ ≤ n * n ^ 4 := Nat.mul_le_mul_right _ hnC
        _ = n ^ 3 * n ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (square_le_two_pow n hn₄)
    rw [Nat.mul_assoc]
    omega
  · rintro ⟨C, N₀, hC, hN₀, hBound⟩
    refine ⟨C, N₀, hC, hN₀, ?_⟩
    intro n hn p G inst hmin _ hRamsey
    exact hBound n hn p G hmin (by simp) hRamsey

end ProofMeshP560Padding

#print axioms ProofMeshP560Padding.padFiniteRamseyGraph
#print axioms ProofMeshP560Padding.cubicRamseyBound_highDegree_iff
