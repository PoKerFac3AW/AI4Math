import Mathlib

-- Draft only. Not verified. Parent split blocked by pending counterexample #2070.
theorem p187_sparse_window_transfer :
∀ (m : ℕ → ℕ) (D : ℕ), (∀ K : ℕ, ∃ (T M : ℕ) (w : Fin (M+1) → Bool) (B : Finset ℕ),
    (K+1) * B.card < T ∧
    ∀ a d : ℕ, a < T+K → a ∉ B → D ≤ d → d ≤ K →
      let c : ℕ → Bool := fun x => w ⟨x % (M+1), Nat.mod_lt _ (Nat.succ_pos M)⟩
      ∃ i < m d, ∃ j < m d, c (a + i*d) ≠ c (a + j*d)) →
  ∃ c : ℕ → Bool, ∀ a d : ℕ, D ≤ d →
    ∃ i < m d, ∃ j < m d, c (a + i*d) ≠ c (a + j*d) := by
  classical
  intro m D h
  have localGood : ∀ K : ℕ, ∃ v : ℕ → Bool, ∀ a d : ℕ, a ≤ K → D ≤ d → d ≤ K →
      ∃ i < m d, ∃ j < m d, v (a+i*d) ≠ v (a+j*d) := by
    intro K
    obtain ⟨T, M, w, B, hb, hw⟩ := h K
    let bad := ((Finset.range (K+1)).product B).image (fun z => z.2 - z.1)
    have hlt : bad.card < T := by
      refine lt_of_le_of_lt Finset.card_image_le ?_
      rw [Finset.card_product, Finset.card_range]
      exact hb
    have hex : ∃ t ∈ Finset.range T, t ∉ bad := by
      by_contra! hsub
      have hle : (Finset.range T).card ≤ bad.card := Finset.card_le_card (by
        intro x hx
        exact hsub x hx)
      rw [Finset.card_range] at hle
      exact (not_lt_of_ge hle) hlt
    obtain ⟨t, ht, hg⟩ := hex
    have ht' := Finset.mem_range.mp ht
    let c : ℕ → Bool := fun x => w ⟨x % (M+1), Nat.mod_lt _ (Nat.succ_pos M)⟩
    refine ⟨fun n => c (t+n), ?_⟩
    intro a d ha hD hd
    have hnot : t+a ∉ B := by
      intro hmem
      apply hg
      exact Finset.mem_image.mpr ⟨(a,t+a), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), hmem⟩, Nat.add_sub_cancel t a⟩
    obtain ⟨i, hi, j, hj, hn⟩ := hw (t+a) d (by omega) hnot hD hd
    refine ⟨i, hi, j, hj, ?_⟩
    change c (t+(a+i*d)) ≠ c (t+(a+j*d))
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact hn
  choose v hv using localGood
  obtain ⟨c, f, hf, hc⟩ := CompactSpace.tendsto_subseq v
  refine ⟨c, ?_⟩
  intro a d hD
  have hs : ∀ᶠ k in Filter.atTop, ∀ i : Fin (m d),
      v (f k) (a+i.val*d) = c (a+i.val*d) := by
    rw [Filter.eventually_all]
    intro i
    have ht : Filter.Tendsto (fun k => v (f k) (a+i.val*d)) Filter.atTop
        (nhds (c (a+i.val*d))) := tendsto_pi_nhds.mp hc _
    have hu : {c (a+i.val*d)} ∈ nhds (c (a+i.val*d)) :=
      (isOpen_discrete _).mem_nhds (Set.mem_singleton _)
    exact ht hu
  obtain ⟨k, hk, he⟩ := ((Filter.eventually_ge_atTop (max a d)).and hs).exists
  have hfk := le_trans hk (hf.id_le k)
  obtain ⟨i, hi, j, hj, hn⟩ := hv (f k) a d (le_trans (le_max_left _ _) hfk)
    hD (le_trans (le_max_right _ _) hfk)
  refine ⟨i, hi, j, hj, ?_⟩
  intro hEq
  exact hn ((he ⟨i, hi⟩).trans (hEq.trans (he ⟨j, hj⟩).symm))
