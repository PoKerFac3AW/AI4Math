import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PM188

variable {α : Type*}

private def survivors (bad : α → α → Prop) [DecidableRel bad] (T : Finset α)
    (chosen : List α) : Finset α :=
  T.filter fun b => ∀ a ∈ chosen, ¬ bad a b

private theorem card_le_survivors_add
    (bad : α → α → Prop) [DecidableRel bad] (T : Finset α)
    (choices : List (α × ℕ))
    (budget : ∀ p ∈ choices, (T.filter (bad p.1)).card ≤ p.2) :
    T.card ≤ (survivors bad T (choices.map Prod.fst)).card +
      (choices.map Prod.snd).sum := by
  induction choices with
  | nil => simp [survivors]
  | cons p ps ih =>
    let U := survivors bad T (ps.map Prod.fst)
    have hsplit : (U.filter (bad p.1)).card + (U.filter fun v => ¬ bad p.1 v).card =
        U.card := Finset.card_filter_add_card_filter_not (bad p.1)
    have hsub : U ⊆ T := Finset.filter_subset _ _
    have hcost : (U.filter (bad p.1)).card ≤ p.2 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans
        (budget p (List.mem_cons_self))
    have hremain : T.card ≤ U.card + (ps.map Prod.snd).sum :=
      ih (fun q hq => budget q (List.mem_cons_of_mem _ hq))
    have hfilter : survivors bad T ((p :: ps).map Prod.fst) = U.filter (fun v => ¬ bad p.1 v) := by
      ext v
      simp only [survivors, U, List.map_cons, Finset.mem_filter, List.mem_cons,
        forall_eq_or_imp]
      tauto
    rw [hfilter, List.map_cons, List.sum_cons]
    omega

/-- Two compatible seeds each block at most one candidate in either terminal set.
Two further choices can be made greedily. The terminal sets retain two candidates
each, and the absence of a fully incompatible two-by-two configuration completes
the selection. -/
theorem selectAfterTwoSeeds
    (bad : α → α → Prop) [DecidableRel bad] (C D E F : Finset α) (x y : α)
    (hxy : ¬ bad x y)
    (hC : 8 ≤ C.card) (hD : 8 ≤ D.card) (hE : 8 ≤ E.card) (hF : 8 ≤ F.card)
    (hBlock : ∀ v, (C.filter (bad v)).card ≤ 2 ∧ (D.filter (bad v)).card ≤ 2 ∧
      (E.filter (bad v)).card ≤ 2 ∧ (F.filter (bad v)).card ≤ 2)
    (hSeedX : (E.filter (bad x)).card ≤ 1 ∧ (F.filter (bad x)).card ≤ 1)
    (hSeedY : (E.filter (bad y)).card ≤ 1 ∧ (F.filter (bad y)).card ≤ 1)
    (hCross : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ∀ f₁ ∈ F, ∀ f₂ ∈ F, e₁ ≠ e₂ → f₁ ≠ f₂ →
      ¬ (bad e₁ f₁ ∧ bad e₁ f₂ ∧ bad e₂ f₁ ∧ bad e₂ f₂)) :
    ∃ c ∈ C, ∃ d ∈ D, ∃ e ∈ E, ∃ f ∈ F,
      [x, y, c, d, e, f].Pairwise (fun a b => ¬ bad a b) := by
  have hcCard : C.card ≤ (survivors bad C [x, y]).card + 4 := by
    refine card_le_survivors_add bad C [(x, 2), (y, 2)] ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    exacts [(hBlock x).1, (hBlock y).1]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (survivors bad C [x, y]).card by omega)
  have hdCard : D.card ≤ (survivors bad D [x, y, c]).card + 6 := by
    refine card_le_survivors_add bad D [(x, 2), (y, 2), (c, 2)] ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    exacts [(hBlock x).2.1, (hBlock y).2.1, (hBlock c).2.1]
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < (survivors bad D [x, y, c]).card by omega)
  have heCard : E.card ≤ (survivors bad E [x, y, c, d]).card + 6 := by
    refine card_le_survivors_add bad E [(x, 1), (y, 1), (c, 2), (d, 2)] ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl)
    exacts [hSeedX.1, hSeedY.1, (hBlock c).2.2.1, (hBlock d).2.2.1]
  have hfCard : F.card ≤ (survivors bad F [x, y, c, d]).card + 6 := by
    refine card_le_survivors_add bad F [(x, 1), (y, 1), (c, 2), (d, 2)] ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl)
    exacts [hSeedX.2, hSeedY.2, (hBlock c).2.2.2, (hBlock d).2.2.2]
  obtain ⟨e₁, he₁, e₂, he₂, heNe⟩ :=
    Finset.one_lt_card.mp (show 1 < (survivors bad E [x, y, c, d]).card by omega)
  obtain ⟨f₁, hf₁, f₂, hf₂, hfNe⟩ :=
    Finset.one_lt_card.mp (show 1 < (survivors bad F [x, y, c, d]).card by omega)
  have hcross := hCross e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1
    f₁ (Finset.mem_filter.mp hf₁).1 f₂ (Finset.mem_filter.mp hf₂).1 heNe hfNe
  have hpair : ∃ e ∈ survivors bad E [x, y, c, d],
      ∃ f ∈ survivors bad F [x, y, c, d], ¬ bad e f := by
    by_contra hnone
    push Not at hnone
    exact hcross ⟨hnone e₁ he₁ f₁ hf₁, hnone e₁ he₁ f₂ hf₂,
      hnone e₂ he₂ f₁ hf₁, hnone e₂ he₂ f₂ hf₂⟩
  obtain ⟨e, he, f, hf, hef⟩ := hpair
  simp only [survivors, Finset.mem_filter, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp, false_implies] at hc hd he hf
  have hnil : ([] : List α).Pairwise (fun a b => ¬ bad a b) := List.Pairwise.nil
  exact ⟨c, hc.1, d, hd.1, e, he.1, f, hf.1, by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, false_implies, hnil, and_true]
    tauto⟩

end PM188

#print axioms PM188.selectAfterTwoSeeds

namespace PM188

private noncomputable def straightened (z d p : ℂ) : ℂ := (p - z) / d

private theorem straightened_dist (z d p q : ℂ) (hd : ‖d‖ = 1) :
    ‖straightened z d p - straightened z d q‖ = dist p q := by
  rw [straightened, straightened, ← sub_div, norm_div, hd, div_one, dist_eq_norm]
  congr 1
  ring

private theorem straightened_term (z d : ℂ) (hd : d ≠ 0) (i : ℕ) :
    straightened z d (z + (i : ℂ) * d) = i := by
  unfold straightened
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hd]

private theorem squared_dist (p q : ℂ) :
    ‖p - q‖ ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
  have h := Complex.sq_norm_sub_sq_re (p - q)
  rw [Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

private theorem squared_unit_distance {z d p : ℂ} (hd : ‖d‖ = 1) (i : ℕ)
    (h : dist p (z + (i : ℂ) * d) = 1) :
    ((straightened z d p).re - i) ^ 2 + (straightened z d p).im ^ 2 = 1 := by
  have hd0 : d ≠ 0 := by
    intro heq
    simp [heq] at hd
  have hu := (straightened_dist z d p (z + (i : ℂ) * d) hd).trans h
  rw [straightened_term z d hd0 i] at hu
  have hs := squared_dist (straightened z d p) (i : ℂ)
  simpa [hu] using hs.symm

private theorem midpoint_re {r s : ℝ} {i j : ℕ} (hij : i ≠ j)
    (hi : (r - i) ^ 2 + s ^ 2 = 1) (hj : (r - j) ^ 2 + s ^ 2 = 1) :
    2 * r = (i : ℝ) + j := by
  have hcast : (i : ℝ) ≠ j := by exact_mod_cast hij
  have hprod : ((j : ℝ) - i) * (2 * r - i - j) = 0 := by
    linear_combination hi - hj
  have heq := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hcast.symm)
  linarith only [heq]

/-- A point has unit distance from at most two distinct terms on a straight
progression with a unit step. -/
theorem noThreeUnitNeighbors (z d p : ℂ) (hd : ‖d‖ = 1) (i j k : ℕ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : dist p (z + (i : ℂ) * d) = 1)
    (hj : dist p (z + (j : ℂ) * d) = 1)
    (hk : dist p (z + (k : ℂ) * d) = 1) : False := by
  have h₁ := midpoint_re hij (squared_unit_distance hd i hi) (squared_unit_distance hd j hj)
  have h₂ := midpoint_re hik (squared_unit_distance hd i hi) (squared_unit_distance hd k hk)
  have hcast : (j : ℝ) = k := by linarith only [h₁, h₂]
  exact hjk (by exact_mod_cast hcast)

/-- A complete bipartite unit-distance pattern cannot span two pairs of
distinct terms in two straight progressions with unit steps. -/
theorem noCrossUnitFour (z u w v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (i j k l : ℕ) (hij : i ≠ j) (hkl : k ≠ l)
    (hik : dist (z + (i : ℂ) * u) (w + (k : ℂ) * v) = 1)
    (hil : dist (z + (i : ℂ) * u) (w + (l : ℂ) * v) = 1)
    (hjk : dist (z + (j : ℂ) * u) (w + (k : ℂ) * v) = 1)
    (hjl : dist (z + (j : ℂ) * u) (w + (l : ℂ) * v) = 1) : False := by
  let p := straightened z u (w + (k : ℂ) * v)
  let q := straightened z u (w + (l : ℂ) * v)
  have h₁ : (p.re - i) ^ 2 + p.im ^ 2 = 1 :=
    squared_unit_distance hu i ((dist_comm _ _).trans hik)
  have h₂ : (p.re - j) ^ 2 + p.im ^ 2 = 1 :=
    squared_unit_distance hu j ((dist_comm _ _).trans hjk)
  have h₃ : (q.re - i) ^ 2 + q.im ^ 2 = 1 :=
    squared_unit_distance hu i ((dist_comm _ _).trans hil)
  have h₄ : (q.re - j) ^ 2 + q.im ^ 2 = 1 :=
    squared_unit_distance hu j ((dist_comm _ _).trans hjl)
  have hp := midpoint_re hij h₁ h₂
  have hq := midpoint_re hij h₃ h₄
  have hRe : p.re = q.re := by linarith only [hp, hq]
  have hImSq : (p.im - q.im) * (p.im + q.im) = 0 := by
    rw [← hRe] at h₃
    linear_combination h₁ - h₃
  have hnorm : ‖p - q‖ = |(k : ℝ) - l| := by
    rw [show ‖p - q‖ = dist (w + (k : ℂ) * v) (w + (l : ℂ) * v) from
      straightened_dist z u _ _ hu, dist_eq_norm]
    rw [show w + (k : ℂ) * v - (w + (l : ℂ) * v) = ((k : ℂ) - l) * v by ring,
      norm_mul, hv, mul_one]
    simpa only [Complex.ofReal_sub, Complex.ofReal_natCast, Real.norm_eq_abs] using
      (Complex.norm_real ((k : ℝ) - l))
  have hKdiff : (k : ℝ) ≠ l := by exact_mod_cast hkl
  have hKpos : 0 < |(k : ℝ) - l| := abs_pos.mpr (sub_ne_zero.mpr hKdiff)
  have hIm : p.im + q.im = 0 := by
    refine (mul_eq_zero.mp hImSq).resolve_left ?_
    intro him
    have hs := squared_dist p q
    rw [hRe, sub_self, him, hnorm] at hs
    nlinarith only [hs, sq_pos_of_pos hKpos]
  have hsum : ((i : ℝ) - j) ^ 2 + ((k : ℝ) - l) ^ 2 = 4 := by
    have hs := squared_dist p q
    rw [hRe, sub_self, hnorm, sq_abs] at hs
    have hi : p.re - i = ((j : ℝ) - i) / 2 := by linarith only [hp]
    have hc : p.im - q.im = 2 * p.im := by linarith only [hIm]
    rw [hi] at h₁
    rw [hc] at hs
    linear_combination 4 * h₁ + hs
  have hgZ : ((i : ℤ) - j) ^ 2 + ((k : ℤ) - l) ^ 2 = 4 := by exact_mod_cast hsum
  have hposA : 0 < ((i : ℤ) - j).natAbs := by
    have : (i : ℤ) ≠ j := by exact_mod_cast hij
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr this)
  have hposB : 0 < ((k : ℤ) - l).natAbs := by
    have : (k : ℤ) ≠ l := by exact_mod_cast hkl
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr this)
  have hsumNat := congrArg Int.natAbs hgZ
  have ha : 0 < ((i : ℤ) - j) ^ 2 := sq_pos_of_ne_zero (by omega)
  have hb : 0 < ((k : ℤ) - l) ^ 2 := sq_pos_of_ne_zero (by omega)
  have hsa : ((i : ℤ) - j).natAbs ^ 2 + ((k : ℤ) - l).natAbs ^ 2 = 4 := by
    norm_num [Int.natAbs_add_of_nonneg ha.le hb.le, Int.natAbs_pow] at hsumNat
    exact hsumNat
  have hA : ((i : ℤ) - j).natAbs ≤ 1 := by nlinarith
  have hB : ((k : ℤ) - l).natAbs ≤ 1 := by nlinarith
  have eA : ((i : ℤ) - j).natAbs = 1 := by omega
  have eB : ((k : ℤ) - l).natAbs = 1 := by omega
  norm_num [eA, eB] at hsa

end PM188

#print axioms PM188.noThreeUnitNeighbors
#print axioms PM188.noCrossUnitFour

namespace PM188

noncomputable def progression (z d : ℂ) : Finset ℂ := by
  classical
  exact (Finset.range 8).image (fun i : ℕ => z + (i : ℂ) * d)

theorem mem_progression (z d p : ℂ) :
    p ∈ progression z d ↔ ∃ i : ℕ, i < 8 ∧ z + (i : ℂ) * d = p := by
  classical
  simp only [progression, Finset.mem_image, Finset.mem_range]

private theorem progression_card (z d : ℂ) (hd : ‖d‖ = 1) :
    (progression z d).card = 8 := by
  classical
  have hd0 : d ≠ 0 := by
    intro heq
    simp [heq] at hd
  rw [progression, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  have h' := congrArg (straightened z d) h
  rw [straightened_term z d hd0 i, straightened_term z d hd0 j] at h'
  exact_mod_cast h'

open scoped Classical in
theorem progression_blocks (z d p : ℂ) (hd : ‖d‖ = 1) :
    ((progression z d).filter fun q => dist p q = 1).card ≤ 2 := by
  let T := (progression z d).filter (fun q => dist p q = 1)
  change T.card ≤ 2
  by_contra hnot
  have hT : 2 < T.card := Nat.lt_of_not_ge hnot
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  have hb' : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hthird : 0 < ((T.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp hthird
  obtain ⟨hcb, hc'⟩ := Finset.mem_erase.mp hc'
  obtain ⟨hca, hc⟩ := Finset.mem_erase.mp hc'
  obtain ⟨ha, hpa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, hpb⟩ := Finset.mem_filter.mp hb
  obtain ⟨hc, hpc⟩ := Finset.mem_filter.mp hc
  obtain ⟨i, _, rfl⟩ := (mem_progression z d a).mp ha
  obtain ⟨j, _, rfl⟩ := (mem_progression z d b).mp hb
  obtain ⟨k, _, rfl⟩ := (mem_progression z d c).mp hc
  exact noThreeUnitNeighbors z d p hd i j k
    (fun heq => hab (congrArg (fun n : ℕ => z + (n : ℂ) * d) heq))
    (fun heq => hca.symm (congrArg (fun n : ℕ => z + (n : ℂ) * d) heq))
    (fun heq => hcb.symm (congrArg (fun n : ℕ => z + (n : ℂ) * d) heq)) hpa hpb hpc

private theorem pairwise_dist_of_mem_list
    {L : List ℂ} (hL : L.Pairwise (fun a b => dist a b ≠ 1)) :
    ∀ a ∈ L, ∀ b ∈ L, dist a b ≠ 1 := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.pairwise_cons.mp hL
    intro a ha b hb
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      rcases List.mem_cons.mp hb with hb | hb
      · subst b
        simp
      · exact hp b hb
    · rcases List.mem_cons.mp hb with hb | hb
      · subst b
        rw [dist_comm]
        exact hp a ha
      · exact ih hps a ha b hb

open scoped Classical in
/-- Two compatible seeds with the stated one-neighbor constraints suffice to
hit all six progressions with a set containing no unit-distance pair. -/
theorem hitSixAfterSeeds (z d : Fin 6 → ℂ) (hd : ∀ i, ‖d i‖ = 1)
    (x y : ℂ) (hx : x ∈ progression (z 0) (d 0)) (hy : y ∈ progression (z 1) (d 1))
    (hxy : dist x y ≠ 1)
    (hseed : ∀ p : ℂ, p = x ∨ p = y →
      ((progression (z 4) (d 4)).filter (fun q => dist p q = 1)).card ≤ 1 ∧
      ((progression (z 5) (d 5)).filter (fun q => dist p q = 1)).card ≤ 1) :
    ∃ R : Finset ℂ, R ⊆ Finset.univ.biUnion (fun i => progression (z i) (d i)) ∧
      (R : Set ℂ).Pairwise (fun a b => dist a b ≠ 1) ∧
      ∀ i : Fin 6, ∃ p ∈ R, p ∈ progression (z i) (d i) := by
  let G (i : Fin 6) := progression (z i) (d i)
  have hCross : ∀ e₁ ∈ G 4, ∀ e₂ ∈ G 4, ∀ f₁ ∈ G 5, ∀ f₂ ∈ G 5,
      e₁ ≠ e₂ → f₁ ≠ f₂ →
      ¬ (dist e₁ f₁ = 1 ∧ dist e₁ f₂ = 1 ∧ dist e₂ f₁ = 1 ∧ dist e₂ f₂ = 1) := by
    intro e₁ he₁ e₂ he₂ f₁ hf₁ f₂ hf₂ he hf ⟨h₁, h₂, h₃, h₄⟩
    obtain ⟨i, _, rfl⟩ := (mem_progression (z 4) (d 4) e₁).mp he₁
    obtain ⟨j, _, rfl⟩ := (mem_progression (z 4) (d 4) e₂).mp he₂
    obtain ⟨k, _, rfl⟩ := (mem_progression (z 5) (d 5) f₁).mp hf₁
    obtain ⟨l, _, rfl⟩ := (mem_progression (z 5) (d 5) f₂).mp hf₂
    exact noCrossUnitFour (z 4) (d 4) (z 5) (d 5) (hd 4) (hd 5) i j k l
      (fun h => he (congrArg (fun n : ℕ => z 4 + (n : ℂ) * d 4) h))
      (fun h => hf (congrArg (fun n : ℕ => z 5 + (n : ℂ) * d 5) h)) h₁ h₂ h₃ h₄
  have hcard (i : Fin 6) : 8 ≤ (G i).card := (progression_card (z i) (d i) (hd i)).ge
  have hblock (v : ℂ) (i : Fin 6) : ((G i).filter (fun q => dist v q = 1)).card ≤ 2 :=
    progression_blocks (z i) (d i) v (hd i)
  obtain ⟨c, hc, e, he, a, ha, b, hb, hlist⟩ :=
    selectAfterTwoSeeds (fun p q : ℂ => dist p q = 1) (G 2) (G 3) (G 4) (G 5) x y hxy
      (hcard 2) (hcard 3) (hcard 4) (hcard 5)
      (fun v => ⟨hblock v 2, hblock v 3, hblock v 4, hblock v 5⟩)
      (hseed x (Or.inl rfl)) (hseed y (Or.inr rfl)) hCross
  let L : List ℂ := [x, y, c, e, a, b]
  have hHit (i : Fin 6) : ∃ p ∈ L, p ∈ G i := by
    fin_cases i
    · exact ⟨x, by simp [L], hx⟩
    · exact ⟨y, by simp [L], hy⟩
    · exact ⟨c, by simp [L], hc⟩
    · exact ⟨e, by simp [L], he⟩
    · exact ⟨a, by simp [L], ha⟩
    · exact ⟨b, by simp [L], hb⟩
  refine ⟨L.toFinset, ?_, ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ L := List.mem_toFinset.mp hp
    have hunion (p : ℂ) (i : Fin 6) (h : p ∈ G i) :
        p ∈ Finset.univ.biUnion G := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hunion _ 0 hx, hunion _ 1 hy, hunion _ 2 hc, hunion _ 3 he,
      hunion _ 4 ha, hunion _ 5 hb]
  · intro p hp q hq _
    exact pairwise_dist_of_mem_list hlist p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq)
  · intro i
    obtain ⟨p, hp, hG⟩ := hHit i
    exact ⟨p, List.mem_toFinset.mpr hp, hG⟩

end PM188

#print axioms PM188.hitSixAfterSeeds

namespace PM188

/-- In coordinates of a unit-step progression, any point that blocks two
different terms lies on its axis or on one of two parallel lines. -/
theorem twoUnitNeighborHeights (z d p : ℂ) (hd : ‖d‖ = 1)
    (i j : ℕ) (hij : i ≠ j)
    (hi : dist p (z + (i : ℂ) * d) = 1)
    (hj : dist p (z + (j : ℂ) * d) = 1) :
    ((p - z) / d).im = 0 ∨ ((p - z) / d).im ^ 2 = 3 / 4 := by
  let r := (straightened z d p).re
  let s := (straightened z d p).im
  have hri : (r - i) ^ 2 + s ^ 2 = 1 := squared_unit_distance hd i hi
  have hrj : (r - j) ^ 2 + s ^ 2 = 1 := squared_unit_distance hd j hj
  have hmid := midpoint_re hij hri hrj
  have hdiff : r - i = ((j : ℝ) - i) / 2 := by linarith only [hmid]
  rw [hdiff] at hri
  have hN : ((j : ℝ) - i) ^ 2 ≤ 4 := by nlinarith only [hri, sq_nonneg s]
  have habs : |(j : ℝ) - i| ≤ 2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
    rwa [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hZ : |(j : ℤ) - i| ≤ 2 := by exact_mod_cast habs
  have hbounds := abs_le.mp hZ
  have hne : (j : ℤ) - i ≠ 0 := by omega
  have hcases : (j : ℤ) - i = -2 ∨ (j : ℤ) - i = -1 ∨ (j : ℤ) - i = 1 ∨
      (j : ℤ) - i = 2 := by omega
  have hsquare : ((j : ℝ) - i) ^ 2 = 4 ∨ ((j : ℝ) - i) ^ 2 = 1 := by
    rcases hcases with heq | heq | heq | heq
    · have heq' : (j : ℝ) - i = -2 := by exact_mod_cast heq
      left
      norm_num [heq']
    · have heq' : (j : ℝ) - i = -1 := by exact_mod_cast heq
      right
      norm_num [heq']
    · have heq' : (j : ℝ) - i = 1 := by exact_mod_cast heq
      right
      norm_num [heq']
    · have heq' : (j : ℝ) - i = 2 := by exact_mod_cast heq
      left
      norm_num [heq']
  change s = 0 ∨ s ^ 2 = 3 / 4
  rcases hsquare with h | h
  · left
    have hzero : s ^ 2 = 0 := by nlinarith only [h, hri]
    exact (mul_eq_zero.mp (by simpa only [pow_two] using hzero)).elim id id
  · right
    nlinarith only [h, hri]

open scoped Classical in
theorem hitCoveredProgressions (P : Finset ℂ) (z d : Fin 6 → ℂ) (hd : ∀ i, ‖d i‖ = 1)
    (hInside : ∀ i, progression (z i) (d i) ⊆ P)
    (hCover : ∀ a u : ℂ, ‖u‖ = 1 → (∀ i : ℕ, i < 8 → a + (i : ℂ) * u ∈ P) →
      ∃ i : Fin 6, progression a u = progression (z i) (d i))
    (x y : ℂ) (hx : x ∈ progression (z 0) (d 0)) (hy : y ∈ progression (z 1) (d 1))
    (hxy : dist x y ≠ 1)
    (hseed : ∀ p : ℂ, p = x ∨ p = y →
      ((progression (z 4) (d 4)).filter (fun q => dist p q = 1)).card ≤ 1 ∧
      ((progression (z 5) (d 5)).filter (fun q => dist p q = 1)).card ≤ 1) :
    ∃ R : Set ℂ, R ⊆ (P : Set ℂ) ∧ R.Pairwise (fun p q => dist p q ≠ 1) ∧
      ∀ a u : ℂ, ‖u‖ = 1 → (∀ i : ℕ, i < 8 → a + (i : ℂ) * u ∈ P) →
        ∃ i : ℕ, i < 8 ∧ a + (i : ℂ) * u ∈ R := by
  obtain ⟨R, hR, hPair, hHit⟩ := hitSixAfterSeeds z d hd x y hx hy hxy hseed
  refine ⟨R, ?_, hPair, ?_⟩
  · intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hR hp)
    exact hInside i hi
  · intro a u hu hProgression
    obtain ⟨i, hi⟩ := hCover a u hu hProgression
    obtain ⟨p, hp, hpi⟩ := hHit i
    rw [← hi] at hpi
    obtain ⟨j, hj, rfl⟩ := (mem_progression a u p).mp hpi
    exact ⟨j, hj, hp⟩

end PM188

#print axioms PM188.twoUnitNeighborHeights
#print axioms PM188.hitCoveredProgressions

namespace PM188

private theorem height_on_progression (z d w v : ℂ) (i : ℕ) :
    ((w + (i : ℂ) * v - z) / d).im = ((w - z) / d).im + (i : ℝ) * (v / d).im := by
  have h : (w + (i : ℂ) * v - z) / d = (w - z) / d + (i : ℂ) * (v / d) := by
    simp only [div_eq_mul_inv]
    ring
  rw [h, Complex.add_im, Complex.mul_im]
  simp

open scoped Classical in
/-- A transverse seed progression has at most three points that are unit
neighbors to two or more terms of the terminal progression. -/
theorem transverseBadSeeds_card (z d w v : ℂ) (hd : ‖d‖ = 1)
    (htrans : (v / d).im ≠ 0) :
    ((progression w v).filter
      (fun p => 1 < ((progression z d).filter (fun q => dist p q = 1)).card)).card ≤ 3 := by
  let T := (progression w v).filter
    (fun p => 1 < ((progression z d).filter (fun q => dist p q = 1)).card)
  let r : ℝ := √3 / 2
  let H : Finset ℝ := {0, r, -r}
  let height (p : ℂ) := ((p - z) / d).im
  have hH : H.card ≤ 3 := by
    have hpair := Finset.card_insert_le r ({-r} : Finset ℝ)
    have hfull := Finset.card_insert_le (0 : ℝ) ({r, -r} : Finset ℝ)
    simp only [Finset.card_singleton] at hpair
    change ({0, r, -r} : Finset ℝ).card ≤ 3
    omega
  have hMaps : Set.MapsTo height (T : Set ℂ) (H : Set ℝ) := by
    intro p hp
    have hp' : p ∈ T := hp
    obtain ⟨_, htwo⟩ := Finset.mem_filter.mp hp'
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
    obtain ⟨ha, hpa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hpb⟩ := Finset.mem_filter.mp hb
    obtain ⟨i, _, rfl⟩ := (mem_progression z d a).mp ha
    obtain ⟨j, _, rfl⟩ := (mem_progression z d b).mp hb
    have h : i ≠ j := fun heq => hab (congrArg (fun k : ℕ => z + (k : ℂ) * d) heq)
    have hg : height p = 0 ∨ height p ^ 2 = 3 / 4 := twoUnitNeighborHeights z d p hd i j h hpa hpb
    change height p ∈ H
    rcases hg with hzero | hsq
    · simp [H, hzero]
    · have hr : r ^ 2 = 3 / 4 := by
        dsimp [r]
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      have hf : (height p - r) * (height p + r) = 0 := by linear_combination hsq - hr
      rcases mul_eq_zero.mp hf with hpos | hneg
      · have heq : height p = r := sub_eq_zero.mp hpos
        simp [H, heq]
      · have heq : height p = -r := eq_neg_of_add_eq_zero_left hneg
        simp [H, heq]
  have hInj : (T : Set ℂ).InjOn height := by
    intro p hp q hq heq
    have hp' : p ∈ T := hp
    have hq' : q ∈ T := hq
    obtain ⟨i, _, rfl⟩ := (mem_progression w v p).mp (Finset.mem_filter.mp hp').1
    obtain ⟨j, _, rfl⟩ := (mem_progression w v q).mp (Finset.mem_filter.mp hq').1
    change ((w + (i : ℂ) * v - z) / d).im = ((w + (j : ℂ) * v - z) / d).im at heq
    rw [height_on_progression, height_on_progression] at heq
    have hprod : ((i : ℝ) - j) * (v / d).im = 0 := by linarith only [heq]
    have hij : (i : ℝ) = j :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right htrans)
    have hij' : i = j := by exact_mod_cast hij
    rw [hij']
  exact (Finset.card_le_card_of_injOn height hMaps hInj).trans hH

end PM188

#print axioms PM188.transverseBadSeeds_card

namespace PM188

private theorem nonunit_between_subsets (z u w v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (S T : Finset ℂ) (hS : S ⊆ progression z u) (hT : T ⊆ progression w v)
    (hs : 2 ≤ S.card) (ht : 2 ≤ T.card) :
    ∃ a ∈ S, ∃ b ∈ T, dist a b ≠ 1 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨a₁, ha₁, a₂, ha₂, hA⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨b₁, hb₁, b₂, hb₂, hB⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨i, _, rfl⟩ := (mem_progression z u a₁).mp (hS ha₁)
  obtain ⟨j, _, rfl⟩ := (mem_progression z u a₂).mp (hS ha₂)
  obtain ⟨k, _, rfl⟩ := (mem_progression w v b₁).mp (hT hb₁)
  obtain ⟨l, _, rfl⟩ := (mem_progression w v b₂).mp (hT hb₂)
  exact noCrossUnitFour z u w v hu hv i j k l
    (fun heq => hA (congrArg (fun n : ℕ => z + (n : ℂ) * u) heq))
    (fun heq => hB (congrArg (fun n : ℕ => w + (n : ℂ) * v) heq))
    (hnone _ ha₁ _ hb₁) (hnone _ ha₁ _ hb₂) (hnone _ ha₂ _ hb₁) (hnone _ ha₂ _ hb₂)

open scoped Classical in
/-- Two seed progressions transverse to both terminal progressions supply
compatible seeds with the one-neighbor property. -/
theorem existsSeedsWhenTransverse (z d : Fin 6 → ℂ) (hd : ∀ i, ‖d i‖ = 1)
    (htrans : ∀ i j, (i = 0 ∨ i = 1) → (j = 4 ∨ j = 5) → (d i / d j).im ≠ 0) :
    ∃ x y : ℂ, x ∈ progression (z 0) (d 0) ∧ y ∈ progression (z 1) (d 1) ∧
      dist x y ≠ 1 ∧ ∀ p : ℂ, p = x ∨ p = y →
        ((progression (z 4) (d 4)).filter (fun q => dist p q = 1)).card ≤ 1 ∧
        ((progression (z 5) (d 5)).filter (fun q => dist p q = 1)).card ≤ 1 := by
  let G (i : Fin 6) := progression (z i) (d i)
  let many (j : Fin 6) (p : ℂ) := 1 < ((G j).filter (fun q => dist p q = 1)).card
  let good (i : Fin 6) := (G i).filter (fun p => ¬ (many 4 p ∨ many 5 p))
  have hGoodCard (i : Fin 6) (hi : i = 0 ∨ i = 1) : 2 ≤ (good i).card := by
    have hleft := transverseBadSeeds_card (z 4) (d 4) (z i) (d i) (hd 4)
      (htrans i 4 hi (Or.inl rfl))
    have hright := transverseBadSeeds_card (z 5) (d 5) (z i) (d i) (hd 5)
      (htrans i 5 hi (Or.inr rfl))
    change ((G i).filter (many 4)).card ≤ 3 at hleft
    change ((G i).filter (many 5)).card ≤ 3 at hright
    have hUnion : ((G i).filter (fun p => many 4 p ∨ many 5 p)).card ≤ 6 := by
      rw [Finset.filter_or]
      have h := Finset.card_union_le ((G i).filter (many 4)) ((G i).filter (many 5))
      omega
    have hEq : ((G i).filter (fun p => many 4 p ∨ many 5 p)).card +
        (good i).card = (G i).card :=
      Finset.card_filter_add_card_filter_not (fun p => many 4 p ∨ many 5 p)
    have hSize : (G i).card = 8 := progression_card (z i) (d i) (hd i)
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    nonunit_between_subsets (z 0) (d 0) (z 1) (d 1) (hd 0) (hd 1) (good 0) (good 1)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (hGoodCard 0 (Or.inl rfl)) (hGoodCard 1 (Or.inr rfl))
  have hDecoded (i : Fin 6) (p : ℂ) (hp : p ∈ good i) :
      ((G 4).filter (fun q => dist p q = 1)).card ≤ 1 ∧
      ((G 5).filter (fun q => dist p q = 1)).card ≤ 1 := by
    have h := (Finset.mem_filter.mp hp).2
    exact ⟨Nat.le_of_not_gt (fun hl => h (Or.inl hl)), Nat.le_of_not_gt (fun hr => h (Or.inr hr))⟩
  refine ⟨x, y, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hy).1, hxy, ?_⟩
  intro p hp
  rcases hp with hp | hp
  · subst p
    exact hDecoded 0 x hx
  · subst p
    exact hDecoded 1 y hy

end PM188

#print axioms PM188.existsSeedsWhenTransverse

namespace PM188

noncomputable def triangularPoint (a b : ℤ) : ℂ :=
  ⟨(a : ℝ) + (b : ℝ) / 2, (b : ℝ) * Real.sqrt 3 / 2⟩

theorem triangularPoint_add (a b c e : ℤ) :
    triangularPoint (a + c) (b + e) = triangularPoint a b + triangularPoint c e := by
  apply Complex.ext <;> simp [triangularPoint] <;> ring

theorem triangularPoint_norm_sq (a b c e : ℤ) :
    ‖triangularPoint a b - triangularPoint c e‖ ^ 2 =
      (((a - c) ^ 2 + (a - c) * (b - e) + (b - e) ^ 2 : ℤ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [triangularPoint, Complex.sub_re, Complex.sub_im]
  push_cast
  have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith only [hs]

private theorem triangular_color_excludes_unit (a b : ℤ)
    (hcolor : (a + 2 * b) % 3 = 0) (hnorm : a ^ 2 + a * b + b ^ 2 = 1) : False := by
  let q := (a + 2 * b) / 3
  have hq : a + 2 * b = 3 * q := by dsimp [q]; omega
  have hs := congrArg (fun t : ℤ => t ^ 2) hq
  have heq : 1 = 3 * (3 * q ^ 2 - a * b - b ^ 2) := by
    nlinarith only [hs, hnorm]
  omega

/-- A color class in any translated and rotated triangular lattice has no
unit-distance pair. -/
theorem triangularColor_independent (base d : ℂ) (hd : ‖d‖ = 1)
    (a b c e : ℤ) (hab : (a + 2 * b) % 3 = 0) (hce : (c + 2 * e) % 3 = 0) :
    dist (base + triangularPoint a b * d) (base + triangularPoint c e * d) ≠ 1 := by
  intro hunit
  have hn : ‖triangularPoint a b - triangularPoint c e‖ = 1 := by
    rw [dist_eq_norm,
      show base + triangularPoint a b * d - (base + triangularPoint c e * d) =
        (triangularPoint a b - triangularPoint c e) * d by ring,
      norm_mul, hd, mul_one] at hunit
    exact hunit
  have heq := triangularPoint_norm_sq a b c e
  rw [hn] at heq
  have heqZ : (a - c) ^ 2 + (a - c) * (b - e) + (b - e) ^ 2 = 1 := by
    exact_mod_cast heq.symm
  exact triangular_color_excludes_unit (a - c) (b - e) (by omega) heqZ

end PM188

#print axioms PM188.triangularColor_independent

namespace PM188

def triangularColor (base d : ℂ) : Set ℂ :=
  {x | ∃ a b : ℤ, (a + 2 * b) % 3 = 0 ∧ base + triangularPoint a b * d = x}

theorem triangularColor_pairwise (base d : ℂ) (hd : ‖d‖ = 1) :
    (triangularColor base d).Pairwise (fun x y => dist x y ≠ 1) := by
  rintro x ⟨a, b, hab, rfl⟩ y ⟨c, e, hce, rfl⟩ _
  exact triangularColor_independent base d hd a b c e hab hce

private theorem triangularPoint_shift (a b : ℤ) (i : ℕ) :
    triangularPoint (a + i) b = triangularPoint a b + (i : ℂ) := by
  apply Complex.ext <;> simp [triangularPoint]
  ring

/-- Every eight-term progression in the fixed lattice direction has two
points of the chosen color three units apart. One avoids any prescribed seed. -/
theorem latticeProgression_avoidsSeed (base d p : ℂ) (hd : ‖d‖ = 1) (a b : ℤ) :
    ∃ i : ℕ, i < 8 ∧
      base + triangularPoint a b * d + (i : ℂ) * d ∈ triangularColor base d ∧
      dist p (base + triangularPoint a b * d + (i : ℂ) * d) ≠ 1 := by
  let r : ℤ := (-(a + 2 * b)) % 3
  let i := r.toNat
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
  have hr3 : r < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have hi : (i : ℤ) = r := Int.toNat_of_nonneg hr0
  have hi3 : i < 3 := by omega
  have hcolor : (a + (i : ℤ) + 2 * b) % 3 = 0 := by
    dsimp [r] at hi
    omega
  let q (j : ℕ) := base + triangularPoint a b * d + (j : ℂ) * d
  have hmem (j : ℕ) (hj : (a + (j : ℤ) + 2 * b) % 3 = 0) :
      q j ∈ triangularColor base d := by
    refine ⟨a + j, b, hj, ?_⟩
    rw [triangularPoint_shift]
    dsimp [q]
    ring
  have hfar : dist (q i) (q (i + 3)) = 3 := by
    rw [dist_eq_norm]
    have heq : q i - q (i + 3) = -(3 : ℂ) * d := by
      dsimp [q]
      push_cast
      ring
    rw [heq, norm_mul, hd, mul_one]
    norm_num
  by_cases hp : dist p (q i) = 1
  · refine ⟨i + 3, by omega, hmem _ (by omega), ?_⟩
    intro hother
    have htri := dist_triangle (q i) p (q (i + 3))
    rw [hfar, dist_comm (q i) p, hp, hother] at htri
    norm_num at htri
  · exact ⟨i, by omega, hmem i hcolor, hp⟩

/-- Arbitrarily many progressions in one triangular-lattice direction can be
hit by an independent set, together with all progressions containing the seed. -/
theorem hitLatticeProgressionsAndSeed (P : Finset ℂ) (base d p : ℂ)
    (hd : ‖d‖ = 1) (hp : p ∈ P)
    (hCover : ∀ z u : ℂ, ‖u‖ = 1 →
      (∀ i : ℕ, i < 8 → z + (i : ℂ) * u ∈ P) →
      (∃ a b : ℤ, progression z u = progression (base + triangularPoint a b * d) d) ∨
        p ∈ progression z u) :
    ∃ R : Set ℂ, R ⊆ (P : Set ℂ) ∧ R.Pairwise (fun x y => dist x y ≠ 1) ∧
      ∀ z u : ℂ, ‖u‖ = 1 → (∀ i : ℕ, i < 8 → z + (i : ℂ) * u ∈ P) →
        ∃ i : ℕ, i < 8 ∧ z + (i : ℂ) * u ∈ R := by
  let R : Set ℂ := {x | x = p ∨ x ∈ P ∧ x ∈ triangularColor base d ∧ dist p x ≠ 1}
  refine ⟨R, ?_, ?_, ?_⟩
  · rintro x (rfl | ⟨hx, _⟩)
    · exact hp
    · exact hx
  · rintro x (rfl | ⟨_, hx, hpx⟩) y (rfl | ⟨_, hy, hpy⟩) hne
    · exact (hne rfl).elim
    · exact hpy
    · simpa only [dist_comm] using hpx
    · exact triangularColor_pairwise base d hd hx hy hne
  · intro z u hu hinside
    rcases hCover z u hu hinside with ⟨a, b, heq⟩ | hseed
    · obtain ⟨i, hi, hcolor, havoid⟩ := latticeProgression_avoidsSeed base d p hd a b
      have hterm : base + triangularPoint a b * d + (i : ℂ) * d ∈ progression z u := by
        rw [heq]
        exact (mem_progression _ _ _).mpr ⟨i, hi, rfl⟩
      obtain ⟨j, hj, hjq⟩ := (mem_progression z u _).mp hterm
      refine ⟨j, hj, Or.inr ⟨hinside j hj, ?_, ?_⟩⟩
      · rwa [hjq]
      · rwa [hjq]
    · obtain ⟨i, hi, heq⟩ := (mem_progression z u p).mp hseed
      exact ⟨i, hi, Or.inl heq⟩

end PM188

#print axioms PM188.latticeProgression_avoidsSeed
#print axioms PM188.hitLatticeProgressionsAndSeed

namespace PM188

private theorem triangularPoint_linearity (a b c e : ℤ) (i : ℕ) :
    triangularPoint (a + i * c) (b + i * e) =
      triangularPoint a b + (i : ℂ) * triangularPoint c e := by
  apply Complex.ext <;> simp [triangularPoint] <;> ring

private theorem exists_color_index (a b c e : ℤ) (hstep : (c + 2 * e) % 3 ≠ 0) :
    ∃ i : ℕ, i < 3 ∧ (a + (i : ℤ) * c + 2 * (b + (i : ℤ) * e)) % 3 = 0 := by
  by_cases h0 : (a + 2 * b) % 3 = 0
  · exact ⟨0, by omega, by simpa using h0⟩
  by_cases h1 : (a + c + 2 * (b + e)) % 3 = 0
  · exact ⟨1, by omega, by simpa using h1⟩
  have hres : (a + 2 * b) % 3 = 1 ∨ (a + 2 * b) % 3 = 2 := by omega
  have hdir : (c + 2 * e) % 3 = 1 ∨ (c + 2 * e) % 3 = 2 := by omega
  refine ⟨2, by omega, ?_⟩
  norm_num
  rcases hres with hres | hres <;> rcases hdir with hdir | hdir <;> omega

/-- The seed-avoidance construction also works for every unit lattice direction. -/
theorem unitLatticeProgression_avoidsSeed (base d p : ℂ) (hd : ‖d‖ = 1)
    (a b c e : ℤ) (hu : ‖triangularPoint c e * d‖ = 1) :
    ∃ i : ℕ, i < 8 ∧
      base + triangularPoint a b * d + (i : ℂ) * (triangularPoint c e * d) ∈
        triangularColor base d ∧
      dist p (base + triangularPoint a b * d + (i : ℂ) * (triangularPoint c e * d)) ≠ 1 := by
  have hzero : triangularPoint 0 0 = 0 := by apply Complex.ext <;> simp [triangularPoint]
  have hstep : (c + 2 * e) % 3 ≠ 0 := by
    intro hcol
    have h := triangularColor_independent 0 d hd c e 0 0 hcol (by norm_num)
    apply h
    simpa only [hzero, zero_mul, add_zero, zero_add, dist_zero_right] using hu
  obtain ⟨i, hi, hcolor⟩ := exists_color_index a b c e hstep
  let q (j : ℕ) :=
    base + triangularPoint a b * d + (j : ℂ) * (triangularPoint c e * d)
  have hmem (j : ℕ) (hj : (a + (j : ℤ) * c + 2 * (b + (j : ℤ) * e)) % 3 = 0) :
      q j ∈ triangularColor base d := by
    refine ⟨a + j * c, b + j * e, hj, ?_⟩
    rw [triangularPoint_linearity]
    dsimp [q]
    ring
  have hfar : dist (q i) (q (i + 3)) = 3 := by
    rw [dist_eq_norm]
    have heq : q i - q (i + 3) = -(3 : ℂ) * (triangularPoint c e * d) := by
      dsimp [q]
      push_cast
      ring
    rw [heq, norm_mul, hu, mul_one]
    norm_num
  by_cases hp : dist p (q i) = 1
  · refine ⟨i + 3, by omega, hmem _ ?_, ?_⟩
    · have hshift : a + ((i + 3 : ℕ) : ℤ) * c + 2 * (b + ((i + 3 : ℕ) : ℤ) * e) =
          (a + (i : ℤ) * c + 2 * (b + (i : ℤ) * e)) + 3 * (c + 2 * e) := by
        push_cast
        ring
      rw [hshift, Int.add_emod]
      simp [hcolor]
    · intro hother
      have htri := dist_triangle (q i) p (q (i + 3))
      rw [hfar, dist_comm (q i) p, hp, hother] at htri
      norm_num at htri
  · exact ⟨i, by omega, hmem i hcolor, hp⟩

theorem hitUnitLatticeProgressionsAndSeed (P : Finset ℂ) (base d p : ℂ)
    (hd : ‖d‖ = 1) (hp : p ∈ P)
    (hCover : ∀ z u : ℂ, ‖u‖ = 1 →
      (∀ i : ℕ, i < 8 → z + (i : ℂ) * u ∈ P) →
      (∃ a b c e : ℤ, ‖triangularPoint c e * d‖ = 1 ∧ progression z u =
        progression (base + triangularPoint a b * d) (triangularPoint c e * d)) ∨
        p ∈ progression z u) :
    ∃ R : Set ℂ, R ⊆ (P : Set ℂ) ∧ R.Pairwise (fun x y => dist x y ≠ 1) ∧
      ∀ z u : ℂ, ‖u‖ = 1 → (∀ i : ℕ, i < 8 → z + (i : ℂ) * u ∈ P) →
        ∃ i : ℕ, i < 8 ∧ z + (i : ℂ) * u ∈ R := by
  let R : Set ℂ := {x | x = p ∨ x ∈ P ∧ x ∈ triangularColor base d ∧ dist p x ≠ 1}
  refine ⟨R, ?_, ?_, ?_⟩
  · rintro x (rfl | ⟨hx, _⟩)
    · exact hp
    · exact hx
  · rintro x (rfl | ⟨_, hx, hpx⟩) y (rfl | ⟨_, hy, hpy⟩) hne
    · exact (hne rfl).elim
    · exact hpy
    · simpa only [dist_comm] using hpx
    · exact triangularColor_pairwise base d hd hx hy hne
  · intro z u hu hinside
    rcases hCover z u hu hinside with ⟨a, b, c, e, hv, heq⟩ | hseed
    · obtain ⟨i, hi, hcolor, havoid⟩ := unitLatticeProgression_avoidsSeed base d p hd a b c e hv
      have hterm : base + triangularPoint a b * d + (i : ℂ) * (triangularPoint c e * d) ∈
          progression z u := by
        rw [heq]
        exact (mem_progression _ _ _).mpr ⟨i, hi, rfl⟩
      obtain ⟨j, hj, hjq⟩ := (mem_progression z u _).mp hterm
      refine ⟨j, hj, Or.inr ⟨hinside j hj, ?_, ?_⟩⟩
      · rwa [hjq]
      · rwa [hjq]
    · obtain ⟨i, hi, heq⟩ := (mem_progression z u p).mp hseed
      exact ⟨i, hi, Or.inl heq⟩

end PM188

#print axioms PM188.unitLatticeProgression_avoidsSeed
#print axioms PM188.hitUnitLatticeProgressionsAndSeed

namespace PM188

/-- Every finite subset of a triangular lattice with one additional point
admits the required independent transversal of its eight-term progressions. -/
theorem hitLatticeWithOneOutlier (P : Finset ℂ) (base d p : ℂ)
    (hd : ‖d‖ = 1) (hp : p ∈ P)
    (hP : ∀ x ∈ P, x = p ∨ ∃ a b : ℤ, base + triangularPoint a b * d = x) :
    ∃ R : Set ℂ, R ⊆ (P : Set ℂ) ∧ R.Pairwise (fun x y => dist x y ≠ 1) ∧
      ∀ z u : ℂ, ‖u‖ = 1 → (∀ i : ℕ, i < 8 → z + (i : ℂ) * u ∈ P) →
        ∃ i : ℕ, i < 8 ∧ z + (i : ℂ) * u ∈ R := by
  apply hitUnitLatticeProgressionsAndSeed P base d p hd hp
  intro z u hu hinside
  by_cases hseed : p ∈ progression z u
  · exact Or.inr hseed
  have hzP : z ∈ P := by simpa using hinside 0 (by norm_num)
  have hzuP : z + u ∈ P := by simpa using hinside 1 (by norm_num)
  have hzNe : z ≠ p := by
    intro heq
    apply hseed
    exact (mem_progression z u p).mpr ⟨0, by norm_num, by simpa using heq⟩
  have hzuNe : z + u ≠ p := by
    intro heq
    apply hseed
    exact (mem_progression z u p).mpr ⟨1, by norm_num, by simpa using heq⟩
  obtain ⟨a, b, hz⟩ := (hP z hzP).resolve_left hzNe
  obtain ⟨c, e, hzu⟩ := (hP (z + u) hzuP).resolve_left hzuNe
  have hdiff : triangularPoint (c - a) (e - b) =
      triangularPoint c e - triangularPoint a b := by
    apply Complex.ext <;> simp [triangularPoint] <;> ring
  have hdir : u = triangularPoint (c - a) (e - b) * d := by
    calc
      u = (z + u) - z := by ring
      _ = (base + triangularPoint c e * d) - (base + triangularPoint a b * d) := by
        rw [hz, hzu]
      _ = triangularPoint (c - a) (e - b) * d := by rw [hdiff]; ring
  refine Or.inl ⟨a, b, c - a, e - b, ?_, ?_⟩
  · rwa [← hdir]
  · rw [hz, ← hdir]

end PM188

#print axioms PM188.hitLatticeWithOneOutlier
