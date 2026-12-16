import Mathlib

namespace MeshRelayP1085

abbrev RealComplement (p : Polynomial ℝ) : Type :=
  {t : ℝ // p.eval t ≠ 0}

abbrev ComponentSet1D (p : Polynomial ℝ) : Type :=
  Set.range (connectedComponent : RealComplement p → Set (RealComplement p))

lemma isPreconnected_univ_subtype {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsPreconnected s) : IsPreconnected (Set.univ : Set {x : α // x ∈ s}) := by
  have : PreconnectedSpace {x : α // x ∈ s} := isPreconnected_iff_preconnectedSpace.mp hs
  exact isPreconnected_univ

lemma polynomial_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

lemma polynomial_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff ℝ n) f s

lemma component_card_1D_le (p : Polynomial ℝ) (hp : p ≠ 0) :
    Finite (ComponentSet1D p) ∧ Nat.card (ComponentSet1D p) ≤ p.natDegree + 1 := by
  classical
  let roots : Finset ℝ := p.roots.toFinset
  have hroots_le : roots.card ≤ p.natDegree :=
    le_trans (Multiset.toFinset_card_le p.roots) (Polynomial.card_roots' p)
  let rank : RealComplement p → Fin (roots.card + 1) := fun t =>
    ⟨(roots.filter (fun r => r < t.1)).card,
      Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))⟩
  have hrank_comp : ∀ t₁ t₂ : RealComplement p,
      rank t₁ = rank t₂ → connectedComponent t₁ = connectedComponent t₂ := by
    intro t₁ t₂ hEq
    have hcard : (roots.filter (fun r => r < t₁.1)).card = (roots.filter (fun r => r < t₂.1)).card :=
      congrArg Fin.val hEq
    have hconn : ∀ a b : RealComplement p, a.1 ≤ b.1 →
        (roots.filter (fun r => r < a.1)).card = (roots.filter (fun r => r < b.1)).card →
        connectedComponent a = connectedComponent b := by
      intro a b hab hce
      have hsub : roots.filter (fun r => r < a.1) ⊆ roots.filter (fun r => r < b.1) := by
        intro r hr
        rw [Finset.mem_filter] at hr ⊢
        exact ⟨hr.1, lt_of_lt_of_le hr.2 hab⟩
      have hfeq : roots.filter (fun r => r < a.1) = roots.filter (fun r => r < b.1) :=
        Finset.eq_of_subset_of_card_le hsub (le_of_eq hce.symm)
      have hne_Icc : ∀ s ∈ Set.Icc a.1 b.1, p.eval s ≠ 0 := by
        intro s hs h0
        have hs_mem : s ∈ roots := by
          simp only [roots, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
          exact h0
        have hsa : a.1 < s := lt_of_le_of_ne hs.1 (fun h => a.2 (h ▸ h0))
        have hsb : s < b.1 := lt_of_le_of_ne hs.2 (fun h => b.2 (h.symm ▸ h0))
        have hmem_b : s ∈ roots.filter (fun r => r < b.1) :=
          Finset.mem_filter.mpr ⟨hs_mem, hsb⟩
        rw [← hfeq, Finset.mem_filter] at hmem_b
        linarith
      let γ : Set.Icc a.1 b.1 → RealComplement p := fun s => ⟨s.1, hne_Icc s.1 s.2⟩
      have hγ_cont : Continuous γ := continuous_subtype_val.subtype_mk _
      let S_sub : Set (RealComplement p) := Subtype.val ⁻¹' Set.Icc a.1 b.1
      have hS_pre : IsPreconnected S_sub := by
        have hIcc_img : S_sub = γ '' Set.univ := by
          ext z
          simp only [S_sub, Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and]
          constructor
          · intro hz; exact ⟨⟨z.1, hz⟩, Subtype.ext rfl⟩
          · rintro ⟨⟨s, hs⟩, rfl⟩; exact hs
        have hpre_dom : IsPreconnected (Set.univ : Set {s : ℝ // s ∈ Set.Icc a.1 b.1}) :=
          isPreconnected_univ_subtype isPreconnected_Icc
        rw [hIcc_img]
        exact hpre_dom.image γ hγ_cont.continuousOn
      have ha_mem : a ∈ S_sub := ⟨le_refl a.1, hab⟩
      have hb_mem : b ∈ S_sub := ⟨hab, le_refl b.1⟩
      exact connectedComponent_eq (hS_pre.subset_connectedComponent ha_mem hb_mem)
    rcases le_total t₁.1 t₂.1 with hle | hle
    · exact hconn t₁ t₂ hle hcard
    · exact (hconn t₂ t₁ hle hcard.symm).symm
  let Φ : ComponentSet1D p → Fin (roots.card + 1) := fun c => rank (Classical.choose c.2)
  have hΦ_inj : Function.Injective Φ := by
    intro c₁ c₂ hEq
    have hcomp := hrank_comp (Classical.choose c₁.2) (Classical.choose c₂.2) hEq
    apply Subtype.ext
    rw [← Classical.choose_spec c₁.2, ← Classical.choose_spec c₂.2]
    exact hcomp
  have hFin : Finite (ComponentSet1D p) := Finite.of_injective Φ hΦ_inj
  have : Finite (ComponentSet1D p) := hFin
  let _ : Fintype (ComponentSet1D p) := Fintype.ofFinite (ComponentSet1D p)
  refine ⟨hFin, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact le_trans (Fintype.card_le_of_injective Φ hΦ_inj) (by simp; omega)

lemma component_card_le_of_three_cover {X X₀ X₁ X₂ : Type}
    [TopologicalSpace X] [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace X₂]
    (ι₀ : X₀ → X) (ι₁ : X₁ → X) (ι₂ : X₂ → X)
    (hι₀ : Continuous ι₀) (hι₁ : Continuous ι₁) (hι₂ : Continuous ι₂)
    (hcov : ∀ x : X, (∃ y, ι₀ y = x) ∨ (∃ y, ι₁ y = x) ∨ (∃ y, ι₂ y = x))
    (hF₀ : Finite (Set.range (connectedComponent : X₀ → Set X₀)))
    (hF₁ : Finite (Set.range (connectedComponent : X₁ → Set X₁)))
    (hF₂ : Finite (Set.range (connectedComponent : X₂ → Set X₂))) :
    Finite (Set.range (connectedComponent : X → Set X)) ∧
      Nat.card (Set.range (connectedComponent : X → Set X)) ≤
        Nat.card (Set.range (connectedComponent : X₀ → Set X₀)) +
        Nat.card (Set.range (connectedComponent : X₁ → Set X₁)) +
        Nat.card (Set.range (connectedComponent : X₂ → Set X₂)) := by
  classical
  let C := Set.range (connectedComponent : X → Set X)
  let C₀ := Set.range (connectedComponent : X₀ → Set X₀)
  let C₁ := Set.range (connectedComponent : X₁ → Set X₁)
  let C₂ := Set.range (connectedComponent : X₂ → Set X₂)
  have hmap : ∀ {Y : Type} [TopologicalSpace Y] (ι : Y → X) (_hι : Continuous ι) (y₁ y₂ : Y),
      connectedComponent y₁ = connectedComponent y₂ →
      connectedComponent (ι y₁) = connectedComponent (ι y₂) := by
    intro Y _ ι hι y₁ y₂ hEq
    have hy₂ : y₂ ∈ connectedComponent y₁ := by rw [hEq]; exact mem_connectedComponent
    have hpre : IsPreconnected (ι '' connectedComponent y₁) :=
      isPreconnected_connectedComponent.image ι hι.continuousOn
    have hsub : ι '' connectedComponent y₁ ⊆ connectedComponent (ι y₁) :=
      hpre.subset_connectedComponent ⟨y₁, mem_connectedComponent, rfl⟩
    exact connectedComponent_eq (hsub ⟨y₂, hy₂, rfl⟩)
  let Φ : (C₀ ⊕ C₁) ⊕ C₂ → C := fun s =>
    match s with
    | Sum.inl (Sum.inl c) => ⟨connectedComponent (ι₀ (Classical.choose c.2)), ⟨ι₀ (Classical.choose c.2), rfl⟩⟩
    | Sum.inl (Sum.inr c) => ⟨connectedComponent (ι₁ (Classical.choose c.2)), ⟨ι₁ (Classical.choose c.2), rfl⟩⟩
    | Sum.inr c => ⟨connectedComponent (ι₂ (Classical.choose c.2)), ⟨ι₂ (Classical.choose c.2), rfl⟩⟩
  have hΦ_surj : Function.Surjective Φ := by
    intro ⟨s, ⟨x, hxs⟩⟩
    rcases hcov x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
    · refine ⟨Sum.inl (Sum.inl ⟨connectedComponent y, ⟨y, rfl⟩⟩), ?_⟩
      apply Subtype.ext
      dsimp only [Φ]
      rw [← hxs]
      exact hmap ι₀ hι₀ _ y (Classical.choose_spec (⟨y, rfl⟩ : ∃ z, connectedComponent z = connectedComponent y))
    · refine ⟨Sum.inl (Sum.inr ⟨connectedComponent y, ⟨y, rfl⟩⟩), ?_⟩
      apply Subtype.ext
      dsimp only [Φ]
      rw [← hxs]
      exact hmap ι₁ hι₁ _ y (Classical.choose_spec (⟨y, rfl⟩ : ∃ z, connectedComponent z = connectedComponent y))
    · refine ⟨Sum.inr ⟨connectedComponent y, ⟨y, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      dsimp only [Φ]
      rw [← hxs]
      exact hmap ι₂ hι₂ _ y (Classical.choose_spec (⟨y, rfl⟩ : ∃ z, connectedComponent z = connectedComponent y))
  have : Finite C₀ := hF₀
  have : Finite C₁ := hF₁
  have : Finite C₂ := hF₂
  have hFdom : Finite ((C₀ ⊕ C₁) ⊕ C₂) := inferInstance
  have hFC : Finite C := Finite.of_surjective Φ hΦ_surj
  have : Finite C := hFC
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype C₀ := Fintype.ofFinite C₀
  let _ : Fintype C₁ := Fintype.ofFinite C₁
  let _ : Fintype C₂ := Fintype.ofFinite C₂
  refine ⟨hFC, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle : Fintype.card C ≤ Fintype.card ((C₀ ⊕ C₁) ⊕ C₂) := Fintype.card_le_of_surjective Φ hΦ_surj
  simpa [Fintype.card_sum] using hle

lemma exists_mem_Ioo_not_mem_finset {a b : ℝ} (hab : a < b) (s : Finset ℝ) :
    ∃ x ∈ Set.Ioo a b, x ∉ s := by
  by_contra h
  push Not at h
  have hsub : Set.Ioo a b ⊆ (s : Set ℝ) := fun x hx => h x hx
  exact (Set.Ioo_infinite hab) (s.finite_toSet.subset hsub)

lemma exists_eval_ne_zero_in_ball {q : MvPolynomial (Fin 2) ℝ} (hq : q ≠ 0)
    (u₀ : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ Metric.ball u₀ ε, MvPolynomial.eval u q ≠ 0 := by
  classical
  let m : ℕ := q.totalDegree
  let c : ℕ → Polynomial ℝ := fun j =>
    ∑ d ∈ q.support, if d 1 = j then Polynomial.C (q.coeff d) * Polynomial.X ^ (d 0) else 0
  have hq_eval : ∀ u : Fin 2 → ℝ,
      MvPolynomial.eval u q = ∑ j ∈ Finset.range (m + 1), (c j).eval (u 0) * (u 1) ^ j := by
    intro u
    conv_lhs => rw [q.as_sum, map_sum]
    have hsplit : ∀ d ∈ q.support,
        MvPolynomial.eval u (MvPolynomial.monomial d (q.coeff d)) =
          ∑ j ∈ Finset.range (m + 1),
            (if d 1 = j then Polynomial.C (q.coeff d) * Polynomial.X ^ (d 0) else 0).eval (u 0) * (u 1) ^ j := by
      intro d hd
      have hd1_le : d 1 ≤ m := by
        have hle : d.sum (fun _ e => e) ≤ m :=
          Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hd
        have hsum : d.sum (fun _ e => e) = d 0 + d 1 := by
          rw [Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]
        omega
      have hmem_range : d 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (d 1)]
      · simp only [ite_true, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype d (fun i e => (u i) ^ e) (fun _ => pow_zero _),
          Fin.prod_univ_two, mul_assoc]
      · intro j _ hne
        rw [ite_eq_right (Ne.symm hne), Polynomial.eval_zero, zero_mul]
      · intro hnot
        exact absurd hmem_range hnot
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [c, polynomial_eval_finset_sum, Finset.sum_mul]
  have hsupp_ne : q.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hq
    ext d
    by_contra hne
    have hmem : d ∈ q.support := MvPolynomial.mem_support_iff.mpr hne
    rw [hempty] at hmem
    simp at hmem
  obtain ⟨d₀, hd₀⟩ := hsupp_ne
  have hd₀_coeff : q.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀
  let j₀ : ℕ := d₀ 1
  have hj₀_le : j₀ ≤ m := by
    have hle : d₀.sum (fun _ e => e) ≤ m :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hd₀
    have hsum : d₀.sum (fun _ e => e) = d₀ 0 + d₀ 1 := by
      rw [Finsupp.sum_fintype d₀ (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]
    omega
  have hcj₀_ne : c j₀ ≠ 0 := by
    intro h0
    have hcoeff0 : (c j₀).coeff (d₀ 0) = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcoeff_eq : (c j₀).coeff (d₀ 0) = q.coeff d₀ := by
      simp only [c, polynomial_finset_sum_coeff]
      rw [Finset.sum_eq_single d₀]
      · simp [j₀, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro d _ hne
        by_cases hd1 : d 1 = j₀
        · rw [ite_eq_left hd1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have hd0ne : d 0 ≠ d₀ 0 := by
            intro heq
            apply hne
            ext i
            fin_cases i
            · exact heq
            · exact hd1
          rw [ite_eq_right hd0ne.symm, mul_zero]
        · rw [ite_eq_right hd1, Polynomial.coeff_zero]
      · intro hnot
        exact absurd hd₀ hnot
    exact hd₀_coeff (hcoeff_eq.symm.trans hcoeff0)
  obtain ⟨t, ht_Ioo, ht_not_root⟩ :=
    exists_mem_Ioo_not_mem_finset (by linarith : u₀ 0 - ε < u₀ 0 + ε) (c j₀).roots.toFinset
  have hct_ne : (c j₀).eval t ≠ 0 := by
    intro h0
    apply ht_not_root
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hcj₀_ne, Polynomial.IsRoot.def]
    exact h0
  let pt : Polynomial ℝ :=
    ∑ j ∈ Finset.range (m + 1), Polynomial.C ((c j).eval t) * Polynomial.X ^ j
  have hpt_ne : pt ≠ 0 := by
    intro h0
    have hcoeff0 : pt.coeff j₀ = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcoeff_eq : pt.coeff j₀ = (c j₀).eval t := by
      simp only [pt, polynomial_finset_sum_coeff]
      rw [Finset.sum_eq_single j₀]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro j _ hne
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega : j₀ < m + 1)) hnot
    exact hct_ne (hcoeff_eq.symm.trans hcoeff0)
  obtain ⟨s, hs_Ioo, hs_not_root⟩ :=
    exists_mem_Ioo_not_mem_finset (by linarith : u₀ 1 - ε < u₀ 1 + ε) pt.roots.toFinset
  have hpts_ne : pt.eval s ≠ 0 := by
    intro h0
    apply hs_not_root
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hpt_ne, Polynomial.IsRoot.def]
    exact h0
  let u : Fin 2 → ℝ := fun i => if i = 0 then t else s
  refine ⟨u, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    fin_cases i
    · change dist t (u₀ 0) < ε
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
    · change dist s (u₀ 1) < ε
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.2]⟩
  · rw [hq_eval u]
    have hu0 : u 0 = t := rfl
    have hu1 : u 1 = s := rfl
    rw [hu0, hu1]
    have hpt_eval : pt.eval s = ∑ j ∈ Finset.range (m + 1), (c j).eval t * s ^ j := by
      simp [pt, polynomial_eval_finset_sum]
    rw [← hpt_eval]
    exact hpts_ne

#print axioms exists_eval_ne_zero_in_ball

end MeshRelayP1085
