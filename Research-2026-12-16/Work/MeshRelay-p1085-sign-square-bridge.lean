import Mathlib

section
namespace ProofMesh.Node_p1085_quadric_sign_cells_bound

namespace P1085Helper

lemma continuous_mvEval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x P) := by
  refine MvPolynomial.induction_on
    (motive := fun Q : MvPolynomial (Fin n) ℝ => Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x Q))
    P ?_ ?_ ?_
  · intro a
    have h : (fun x : Fin n → ℝ => MvPolynomial.eval x (MvPolynomial.C a)) = fun _ => a := by
      funext x
      simp
    rw [h]
    exact continuous_const
  · intro p q hp hq
    have h : (fun x : Fin n → ℝ => MvPolynomial.eval x (p + q)) =
        fun x => MvPolynomial.eval x p + MvPolynomial.eval x q := by
      funext x
      exact map_add (MvPolynomial.eval x) p q
    rw [h]
    exact hp.add hq
  · intro p i hp
    have h : (fun x : Fin n → ℝ => MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x => MvPolynomial.eval x p * x i := by
      funext x
      rw [map_mul, MvPolynomial.eval_X]
    rw [h]
    exact hp.mul (continuous_apply i)

lemma totalDegree_prod_le {ι τ : Type*} (s : Finset ι) (f : ι → MvPolynomial τ ℝ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

lemma totalDegree_pow_le {τ : Type*} (p : MvPolynomial τ ℝ) (n : ℕ) :
    (p ^ n).totalDegree ≤ n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      (p ^ n * p).totalDegree ≤ (p ^ n).totalDegree + p.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ n * p.totalDegree + p.totalDegree := Nat.add_le_add_right ih _
      _ = (n + 1) * p.totalDegree := by ring

lemma totalDegree_sum_le {ι τ : Type*} (s : Finset ι) (h : ι → MvPolynomial τ ℝ) (m : ℕ)
    (hm : ∀ i ∈ s, (h i).totalDegree ≤ m) :
    (∑ i ∈ s, h i).totalDegree ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hm a (Finset.mem_insert_self a s))
        (ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))))

lemma totalDegree_aeval_le_of_deg_le_one {τ : Type*}
    (f : Fin 3 → MvPolynomial τ ℝ) (hf : ∀ i : Fin 3, (f i).totalDegree ≤ 1)
    (p : MvPolynomial (Fin 3) ℝ) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_sum_le p.support _ p.totalDegree ?_
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have hprod : d.prod (fun i e => (f i) ^ e) = ∏ i : Fin 3, (f i) ^ (d i) :=
    Finsupp.prod_fintype d (fun i e => (f i) ^ e) (fun _ => pow_zero _)
  rw [hprod]
  have h1 : (MvPolynomial.C (p.coeff d) * ∏ i : Fin 3, (f i) ^ (d i)).totalDegree ≤
      (MvPolynomial.C (p.coeff d)).totalDegree + (∏ i : Fin 3, (f i) ^ (d i)).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have h2 : (∏ i : Fin 3, (f i) ^ (d i)).totalDegree ≤ ∑ i : Fin 3, ((f i) ^ (d i)).totalDegree :=
    totalDegree_prod_le Finset.univ (fun i => (f i) ^ (d i))
  have h3 : ∑ i : Fin 3, ((f i) ^ (d i)).totalDegree ≤ ∑ i : Fin 3, d i := by
    refine Finset.sum_le_sum ?_
    intro i _
    calc
      ((f i) ^ (d i)).totalDegree ≤ d i * (f i).totalDegree := totalDegree_pow_le (f i) (d i)
      _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hf i)
      _ = d i := Nat.mul_one (d i)
  have h4 : ∑ i : Fin 3, d i = d.sum (fun _ e => e) :=
    (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
  have h5 : d.sum (fun _ e => e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum (fun _ e => e)) hd
  rw [MvPolynomial.totalDegree_C, zero_add] at h1
  change (MvPolynomial.C (p.coeff d) * ∏ i : Fin 3, (f i) ^ (d i)).totalDegree ≤ p.totalDegree
  calc
    (MvPolynomial.C (p.coeff d) * ∏ i : Fin 3, (f i) ^ (d i)).totalDegree
      ≤ (∏ i : Fin 3, (f i) ^ (d i)).totalDegree := h1
    _ ≤ ∑ i : Fin 3, ((f i) ^ (d i)).totalDegree := h2
    _ ≤ ∑ i : Fin 3, d i := h3
    _ = d.sum (fun _ e => e) := h4
    _ ≤ p.totalDegree := h5

lemma eval_aeval_eq {τ : Type*} (f : Fin 3 → MvPolynomial τ ℝ)
    (u : τ → ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.eval u (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval u (f i)) p := by
  refine MvPolynomial.induction_on
    (motive := fun Q : MvPolynomial (Fin 3) ℝ =>
      MvPolynomial.eval u (MvPolynomial.aeval f Q) =
        MvPolynomial.eval (fun i => MvPolynomial.eval u (f i)) Q)
    p ?_ ?_ ?_
  · intro a
    simp
  · intro p q hp hq
    rw [map_add, map_add, map_add, hp, hq]
  · intro p i hp
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

lemma eval_ne_zero_of_totalDegree_zero {g : MvPolynomial (Fin 3) ℝ}
    (hg : g ≠ 0) (hdeg : g.totalDegree = 0) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x g ≠ 0 := by
  have hgC : g = MvPolynomial.C (g.coeff 0) := by
    ext d
    by_cases hd : d = 0
    · subst hd
      simp
    · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hd)]
      by_contra hne
      have hmem : d ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : d.sum (fun _ e => e) ≤ g.totalDegree :=
        Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum (fun _ e => e)) hmem
      rw [hdeg] at hle
      have hsum0 : d.sum (fun _ e => e) = 0 := Nat.eq_zero_of_le_zero hle
      apply hd
      ext i
      by_contra hi
      have hpos : 0 < d i := Nat.pos_of_ne_zero hi
      have hi_mem : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
      have hle_i : d i ≤ d.sum (fun _ e => e) :=
        Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hi_mem
      omega
  have hc0 : g.coeff 0 ≠ 0 := by
    intro h0
    apply hg
    rw [hgC, h0, map_zero]
  rw [hgC, MvPolynomial.eval_C]
  exact hc0

abbrev QuadricComplement (g Q : MvPolynomial (Fin 3) ℝ) : Type :=
  {x : Fin 3 → ℝ // MvPolynomial.eval x g = 0 ∧ MvPolynomial.eval x Q ≠ 0}

abbrev ComponentSet (g Q : MvPolynomial (Fin 3) ℝ) : Type :=
  Set.range (connectedComponent : QuadricComplement g Q → Set (QuadricComplement g Q))

abbrev PlanarComplement (q : MvPolynomial (Fin 2) ℝ) : Type :=
  {u : Fin 2 → ℝ // MvPolynomial.eval u q ≠ 0}

abbrev ComponentSet2D (q : MvPolynomial (Fin 2) ℝ) : Type :=
  Set.range (connectedComponent : PlanarComplement q → Set (PlanarComplement q))

lemma component_card_le_of_continuous_retract {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X → Y) (ψ : Y → X)
    (_hφ : Continuous φ) (hψ : Continuous ψ)
    (hinv : ∀ x : X, ψ (φ x) = x)
    (hFinY : Finite (Set.range (connectedComponent : Y → Set Y))) :
    Finite (Set.range (connectedComponent : X → Set X)) ∧
      Nat.card (Set.range (connectedComponent : X → Set X)) ≤
        Nat.card (Set.range (connectedComponent : Y → Set Y)) := by
  classical
  let CX := Set.range (connectedComponent : X → Set X)
  let CY := Set.range (connectedComponent : Y → Set Y)
  have hcomp_inj : ∀ x₁ x₂ : X,
      connectedComponent (φ x₁) = connectedComponent (φ x₂) →
      connectedComponent x₁ = connectedComponent x₂ := by
    intro x₁ x₂ hEq
    have hx₂_mem : φ x₂ ∈ connectedComponent (φ x₁) := by
      rw [hEq]
      exact mem_connectedComponent
    have hpre : IsPreconnected (ψ '' connectedComponent (φ x₁)) :=
      isPreconnected_connectedComponent.image ψ hψ.continuousOn
    have hx₁_im : x₁ ∈ ψ '' connectedComponent (φ x₁) :=
      ⟨φ x₁, mem_connectedComponent, hinv x₁⟩
    have hx₂_im : x₂ ∈ ψ '' connectedComponent (φ x₁) :=
      ⟨φ x₂, hx₂_mem, hinv x₂⟩
    have hsub : ψ '' connectedComponent (φ x₁) ⊆ connectedComponent x₁ :=
      hpre.subset_connectedComponent hx₁_im
    exact connectedComponent_eq (hsub hx₂_im)
  let f : CX → CY := fun c =>
    ⟨connectedComponent (φ (Classical.choose c.2)), ⟨φ (Classical.choose c.2), rfl⟩⟩
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ hEq
    have hφeq : connectedComponent (φ (Classical.choose c₁.2)) =
        connectedComponent (φ (Classical.choose c₂.2)) := congrArg Subtype.val hEq
    have hxeq := hcomp_inj _ _ hφeq
    apply Subtype.ext
    rw [← Classical.choose_spec c₁.2, ← Classical.choose_spec c₂.2]
    exact hxeq
  have hFinX : Finite CX := Finite.of_injective f hf_inj
  have : Finite CX := hFinX
  have : Finite CY := hFinY
  let _ : Fintype CX := Fintype.ofFinite CX
  let _ : Fintype CY := Fintype.ofFinite CY
  refine ⟨hFinX, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf_inj

lemma fin3_finsupp_sum (d : Fin 3 →₀ ℕ) :
    d.sum (fun _ e => e) = d 0 + d 1 + d 2 := by
  rw [Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)]
  simp [Fin.sum_univ_three]

lemma eq_linear_form_of_totalDegree_le_one {g : MvPolynomial (Fin 3) ℝ}
    (hdeg : g.totalDegree ≤ 1) :
    g = MvPolynomial.C (g.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
        MvPolynomial.C (g.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 +
        MvPolynomial.C (g.coeff (Finsupp.single 2 1)) * MvPolynomial.X 2 +
        MvPolynomial.C (g.coeff 0) := by
  ext d
  have hsum := fin3_finsupp_sum d
  by_cases h0 : d 0 + d 1 + d 2 = 0
  · have hd : d = 0 := by
      ext i
      fin_cases i <;> simp <;> omega
    subst hd
    simp [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  · by_cases h1 : d 0 + d 1 + d 2 = 1
    · have hcases : d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 ∨ d = Finsupp.single 2 1 := by
        by_cases ha : d 0 = 1
        · left; ext i; fin_cases i <;> simp  <;> omega
        · by_cases hb : d 1 = 1
          · right; left; ext i; fin_cases i <;> simp  <;> omega
          · right; right; ext i; fin_cases i <;> simp  <;> omega
      have h01 : (Finsupp.single (0 : Fin 3) 1) ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f => f 0) h; simp at this
      have h02 : (Finsupp.single (0 : Fin 3) 1) ≠ Finsupp.single 2 1 := by
        intro h; have := congrArg (fun f => f 0) h; simp at this
      have h12 : (Finsupp.single (1 : Fin 3) 1) ≠ Finsupp.single 2 1 := by
        intro h; have := congrArg (fun f => f 1) h; simp at this
      have h0z : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun f => f 0) h; simp at this
      have h1z : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f => f 1) h; simp at this
      have h2z : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := by
        intro h; have := congrArg (fun f => f 2) h; simp at this
      rcases hcases with rfl | rfl | rfl
      · simp [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          h01.symm, h02.symm, h0z]
      · simp [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          h01, h12.symm, h1z]
      · simp [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          h02, h12, h2z]
    · have hge2 : 2 ≤ d.sum (fun _ e => e) := by omega
      have hg0 : g.coeff d = 0 := by
        by_contra hne
        have hmem : d ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : d.sum (fun _ e => e) ≤ g.totalDegree :=
          Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum (fun _ e => e)) hmem
        omega
      have hd0 : d ≠ 0 := by intro h; subst h; simp at h0
      have hd_s0 : d ≠ Finsupp.single 0 1 := by intro h; subst h; simp at h1
      have hd_s1 : d ≠ Finsupp.single 1 1 := by intro h; subst h; simp at h1
      have hd_s2 : d ≠ Finsupp.single 2 1 := by intro h; subst h; simp at h1
      rw [hg0]
      simp [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        Ne.symm hd0, Ne.symm hd_s0, Ne.symm hd_s1, Ne.symm hd_s2]

lemma exists_linear_coeff_ne_zero {g : MvPolynomial (Fin 3) ℝ} (hdeg : g.totalDegree = 1) :
    ∃ i : Fin 3, g.coeff (Finsupp.single i 1) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hlin := eq_linear_form_of_totalDegree_le_one (le_of_eq hdeg)
  rw [hall 0, hall 1, hall 2] at hlin
  simp only [map_zero, zero_mul, zero_add] at hlin
  have h0 : g.totalDegree = 0 := by
    rw [hlin, MvPolynomial.totalDegree_C]
  omega

/-- Closed sub-proposition 1 (2D planar polynomial complement bound):
    for any nonzero `q ∈ ℝ[u₀, u₁]` with `deg q ≤ D` (`1 ≤ D`),
    `ℝ² \ {q = 0}` has finitely many connected components, at most `C * D^2`. -/
def PlanarComplementComponentsBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : ℕ), 1 ≤ D →
      ∀ (q : MvPolynomial (Fin 2) ℝ),
        q ≠ 0 → q.totalDegree ≤ D →
        Finite (ComponentSet2D q) ∧
        (Nat.card (ComponentSet2D q) : ℝ) ≤ C * (D : ℝ) ^ 2

/-- Closed sub-proposition 2 (proper degree-2 quadric complement bound in `ℝ³`):
    for any nonzero `g ∈ ℝ[x,y,z]` with `deg g = 2` and any nonzero `Q ∈ ℝ[x,y,z]`
    with `deg Q ≤ D` (`1 ≤ D`), `{g = 0 ∧ Q ≠ 0}` has finitely many connected
    components, at most `C * D^2`. -/
def ProperQuadricComplementComponentsBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : ℕ), 1 ≤ D →
      ∀ (Q g : MvPolynomial (Fin 3) ℝ),
        Q ≠ 0 → Q.totalDegree ≤ D →
        g ≠ 0 → g.totalDegree = 2 →
        Finite (ComponentSet g Q) ∧
        (Nat.card (ComponentSet g Q) : ℝ) ≤ C * (D : ℝ) ^ 2

lemma linear_bound_of_degree_two
    {C : ℝ}
    (hQuad : ∀ (D : ℕ), 1 ≤ D →
      ∀ (Q g : MvPolynomial (Fin 3) ℝ),
        Q ≠ 0 → Q.totalDegree ≤ D → g ≠ 0 → g.totalDegree = 2 →
        Finite (ComponentSet g Q) ∧ (Nat.card (ComponentSet g Q) : ℝ) ≤ C * (D : ℝ) ^ 2)
    {D : ℕ} (hD : 1 ≤ D) {Q g : MvPolynomial (Fin 3) ℝ}
    (hQne : Q ≠ 0) (hQdeg : Q.totalDegree ≤ D)
    (hgne : g ≠ 0) (hgdeg : g.totalDegree = 1) :
    Finite (ComponentSet g Q) ∧ (Nat.card (ComponentSet g Q) : ℝ) ≤ C * (D : ℝ) ^ 2 := by
  have hg2deg : (g * g).totalDegree = 2 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain hgne hgne, hgdeg]
  have ⟨hFin, hCard⟩ := hQuad D hD Q (g * g) hQne hQdeg (mul_ne_zero hgne hgne) hg2deg
  let toSquare : QuadricComplement g Q → QuadricComplement (g * g) Q :=
    fun x => ⟨x.1, by rw [map_mul, x.2.1, zero_mul], x.2.2⟩
  let fromSquare : QuadricComplement (g * g) Q → QuadricComplement g Q :=
    fun x => ⟨x.1, by
      have h := x.2.1
      rw [map_mul] at h
      exact (mul_eq_zero.mp h).elim id id, x.2.2⟩
  have ⟨hFinLinear, hle⟩ := component_card_le_of_continuous_retract toSquare fromSquare
    (continuous_subtype_val.subtype_mk _) (continuous_subtype_val.subtype_mk _)
    (fun _ => rfl) hFin
  exact ⟨hFinLinear, (Nat.cast_le.mpr hle).trans hCard⟩

lemma linear_plane_components_bound
    {C : ℝ} (hCpos : 0 < C)
    (hPlanar : ∀ (D : ℕ), 1 ≤ D → ∀ (q : MvPolynomial (Fin 2) ℝ),
      q ≠ 0 → q.totalDegree ≤ D →
      Finite (ComponentSet2D q) ∧ (Nat.card (ComponentSet2D q) : ℝ) ≤ C * (D : ℝ) ^ 2)
    {D : ℕ} (hD : 1 ≤ D)
    {Q g : MvPolynomial (Fin 3) ℝ} (hQdeg : Q.totalDegree ≤ D)
    (hgdeg : g.totalDegree = 1) :
    Finite (ComponentSet g Q) ∧ (Nat.card (ComponentSet g Q) : ℝ) ≤ C * (D : ℝ) ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := exists_linear_coeff_ne_zero hgdeg
  let π : Equiv.Perm (Fin 3) := Equiv.swap i₀ 2
  let fπ : Fin 3 → MvPolynomial (Fin 3) ℝ := fun i => MvPolynomial.X (π i)
  have hfπ_deg : ∀ i : Fin 3, (fπ i).totalDegree ≤ 1 := by
    intro i
    simp [fπ, MvPolynomial.totalDegree_X]
  let g₁ : MvPolynomial (Fin 3) ℝ := MvPolynomial.aeval fπ g
  let Q₁ : MvPolynomial (Fin 3) ℝ := MvPolynomial.aeval fπ Q
  have hg₁_eval : ∀ x : Fin 3 → ℝ, MvPolynomial.eval x g₁ = MvPolynomial.eval (fun i => x (π i)) g := by
    intro x
    simpa [g₁, fπ] using eval_aeval_eq fπ x g
  have hQ₁_eval : ∀ x : Fin 3 → ℝ, MvPolynomial.eval x Q₁ = MvPolynomial.eval (fun i => x (π i)) Q := by
    intro x
    simpa [Q₁, fπ] using eval_aeval_eq fπ x Q
  have hg₁_deg : g₁.totalDegree ≤ 1 :=
    le_trans (totalDegree_aeval_le_of_deg_le_one fπ hfπ_deg g) (le_of_eq hgdeg)
  have hQ₁_deg : Q₁.totalDegree ≤ D :=
    le_trans (totalDegree_aeval_le_of_deg_le_one fπ hfπ_deg Q) hQdeg
  have hlin₁ := eq_linear_form_of_totalDegree_le_one hg₁_deg
  let a₀ : ℝ := g₁.coeff (Finsupp.single 0 1)
  let a₁ : ℝ := g₁.coeff (Finsupp.single 1 1)
  let a₂ : ℝ := g₁.coeff (Finsupp.single 2 1)
  let c : ℝ := g₁.coeff 0
  have ha₂_ne : a₂ ≠ 0 := by
    have hlin0 := eq_linear_form_of_totalDegree_le_one (le_of_eq hgdeg)
    have hval : MvPolynomial.eval (fun j => if j = (2 : Fin 3) then (1 : ℝ) else 0) g₁ -
        MvPolynomial.eval (fun _ => (0 : ℝ)) g₁ = a₂ := by
      have h1 : ∀ x : Fin 3 → ℝ, MvPolynomial.eval x g₁ = a₀ * x 0 + a₁ * x 1 + a₂ * x 2 + c := by
        intro x
        conv_lhs => rw [hlin₁]
        simp [a₀, a₁, a₂, c]
      rw [h1, h1]
      simp
    have hval0 : MvPolynomial.eval (fun j => if j = (2 : Fin 3) then (1 : ℝ) else 0) g₁ -
        MvPolynomial.eval (fun _ => (0 : ℝ)) g₁ = g.coeff (Finsupp.single i₀ 1) := by
      rw [hg₁_eval, hg₁_eval]
      have h2 : ∀ x : Fin 3 → ℝ, MvPolynomial.eval x g =
          g.coeff (Finsupp.single 0 1) * x 0 + g.coeff (Finsupp.single 1 1) * x 1 +
          g.coeff (Finsupp.single 2 1) * x 2 + g.coeff 0 := by
        intro x
        conv_lhs => rw [hlin0]
        simp
      rw [h2, h2]
      fin_cases i₀ <;> simp [π, Equiv.swap_apply_def]
    rw [← hval, hval0]
    exact hi₀
  let L : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (-a₀ / a₂) * MvPolynomial.X 0 +
    MvPolynomial.C (-a₁ / a₂) * MvPolynomial.X 1 +
    MvPolynomial.C (-c / a₂)
  have hL_deg : L.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
  let fL : Fin 3 → MvPolynomial (Fin 2) ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => MvPolynomial.X 0
    | ⟨1, _⟩ => MvPolynomial.X 1
    | ⟨2, _⟩ => L
  have hfL_deg : ∀ i : Fin 3, (fL i).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · simp [fL, MvPolynomial.totalDegree_X]
    · simp [fL, MvPolynomial.totalDegree_X]
    · exact hL_deg
  let q : MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval fL Q₁
  have hq_deg : q.totalDegree ≤ D :=
    le_trans (totalDegree_aeval_le_of_deg_le_one fL hfL_deg Q₁) hQ₁_deg
  have hL_eval : ∀ u : Fin 2 → ℝ, MvPolynomial.eval u L = -(a₀ * u 0 + a₁ * u 1 + c) / a₂ := by
    intro u
    simp only [L, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  have hg₁_formula : ∀ x : Fin 3 → ℝ, MvPolynomial.eval x g₁ = a₀ * x 0 + a₁ * x 1 + a₂ * x 2 + c := by
    intro x
    conv_lhs => rw [hlin₁]
    simp [a₀, a₁, a₂, c]
  have hq_eval : ∀ u : Fin 2 → ℝ,
      MvPolynomial.eval u q =
        MvPolynomial.eval (fun i : Fin 3 =>
          match i with
          | ⟨0, _⟩ => u 0
          | ⟨1, _⟩ => u 1
          | ⟨2, _⟩ => -(a₀ * u 0 + a₁ * u 1 + c) / a₂) Q₁ := by
    intro u
    rw [show MvPolynomial.eval u q = MvPolynomial.eval (fun i => MvPolynomial.eval u (fL i)) Q₁ from
      eval_aeval_eq fL u Q₁]
    apply congrArg (fun x : Fin 3 → ℝ => MvPolynomial.eval x Q₁)
    funext i
    fin_cases i
    · simp [fL]
    · simp [fL]
    · exact hL_eval u
  by_cases hq0 : q = 0
  · have hempty : IsEmpty (QuadricComplement g Q) := by
      refine ⟨fun ⟨x, hxg, hxQ⟩ => ?_⟩
      let y : Fin 3 → ℝ := fun i => x (π i)
      have hy_g₁ : MvPolynomial.eval y g₁ = 0 := by
        rw [hg₁_eval]
        have hcomp : (fun i => y (π i)) = x := by
          funext i
          simp [y, π]
        rw [hcomp]
        exact hxg
      have hy_Q₁ : MvPolynomial.eval y Q₁ ≠ 0 := by
        rw [hQ₁_eval]
        have hcomp : (fun i => y (π i)) = x := by
          funext i
          simp [y, π]
        rw [hcomp]
        exact hxQ
      let u : Fin 2 → ℝ := fun j => if j = 0 then y 0 else y 1
      have hy2 : y 2 = -(a₀ * u 0 + a₁ * u 1 + c) / a₂ := by
        have h0 := hy_g₁
        rw [hg₁_formula] at h0
        have hu0 : u 0 = y 0 := rfl
        have hu1 : u 1 = y 1 := rfl
        rw [hu0, hu1]
        field_simp [ha₂_ne]
        linarith
      have hyeq : y = (fun i : Fin 3 =>
          match i with
          | ⟨0, _⟩ => u 0
          | ⟨1, _⟩ => u 1
          | ⟨2, _⟩ => -(a₀ * u 0 + a₁ * u 1 + c) / a₂) := by
        funext i
        fin_cases i
        · rfl
        · rfl
        · exact hy2
      have hq_u : MvPolynomial.eval u q = 0 := by rw [hq0, map_zero]
      rw [hq_eval, ← hyeq] at hq_u
      exact hy_Q₁ hq_u
    have : IsEmpty (ComponentSet g Q) :=
      ⟨fun ⟨_, ⟨x, _⟩⟩ => hempty.false x⟩
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact mul_nonneg (le_of_lt hCpos) (sq_nonneg (D : ℝ))
  · obtain ⟨hFin2D, hCard2D⟩ := hPlanar D hD q hq0 hq_deg
    let φ : QuadricComplement g Q → PlanarComplement q := fun ⟨x, hxg, hxQ⟩ =>
      ⟨fun j => if j = 0 then x (π 0) else x (π 1), by
        let y : Fin 3 → ℝ := fun i => x (π i)
        have hy_g₁ : MvPolynomial.eval y g₁ = 0 := by
          rw [hg₁_eval]
          have hcomp : (fun i => y (π i)) = x := by funext i; simp [y, π]
          rw [hcomp]; exact hxg
        have hy_Q₁ : MvPolynomial.eval y Q₁ ≠ 0 := by
          rw [hQ₁_eval]
          have hcomp : (fun i => y (π i)) = x := by funext i; simp [y, π]
          rw [hcomp]; exact hxQ
        rw [hq_eval]
        have hy2 : y 2 = -(a₀ * y 0 + a₁ * y 1 + c) / a₂ := by
          have h0 := hy_g₁
          rw [hg₁_formula] at h0
          field_simp [ha₂_ne]
          linarith
        have hyeq : (fun i : Fin 3 =>
            match i with
            | ⟨0, _⟩ => (if (0 : Fin 2) = 0 then x (π 0) else x (π 1))
            | ⟨1, _⟩ => (if (1 : Fin 2) = 0 then x (π 0) else x (π 1))
            | ⟨2, _⟩ => -(a₀ * (if (0 : Fin 2) = 0 then x (π 0) else x (π 1)) +
                          a₁ * (if (1 : Fin 2) = 0 then x (π 0) else x (π 1)) + c) / a₂) = y := by
          funext i
          fin_cases i
          · rfl
          · rfl
          · exact hy2.symm
        rw [hyeq]
        exact hy_Q₁⟩
    let liftY : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun u i =>
      match i with
      | ⟨0, _⟩ => u 0
      | ⟨1, _⟩ => u 1
      | ⟨2, _⟩ => -(a₀ * u 0 + a₁ * u 1 + c) / a₂
    let ψ : PlanarComplement q → QuadricComplement g Q := fun ⟨u, huq⟩ =>
      ⟨fun i => liftY u (π i), by
        have hcomp : (fun i => liftY u (π (π i))) = liftY u := by funext i; simp [π]
        constructor
        · have hg1 : MvPolynomial.eval (liftY u) g₁ = 0 := by
            rw [hg₁_formula]
            simp only [liftY]
            field_simp [ha₂_ne]
            ring
          rw [hg₁_eval] at hg1
          exact hg1
        · have hQ1 : MvPolynomial.eval (liftY u) Q₁ ≠ 0 := by
            rw [← hq_eval]
            exact huq
          rw [hQ₁_eval] at hQ1
          exact hQ1⟩
    have hφ_cont : Continuous φ := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi ?_
      intro j
      fin_cases j
      · exact (continuous_apply (π 0)).comp continuous_subtype_val
      · exact (continuous_apply (π 1)).comp continuous_subtype_val
    have hψ_cont : Continuous ψ := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi ?_
      intro i
      have hlift_cont : Continuous liftY := by
        refine continuous_pi ?_
        intro k
        fin_cases k
        · exact continuous_apply 0
        · exact continuous_apply 1
        · change Continuous (fun u : Fin 2 → ℝ => -(a₀ * u 0 + a₁ * u 1 + c) / a₂)
          fun_prop
      exact ((continuous_apply (π i)).comp hlift_cont).comp continuous_subtype_val
    have hinv : ∀ x : QuadricComplement g Q, ψ (φ x) = x := by
      intro ⟨x, hxg, hxQ⟩
      apply Subtype.ext
      funext i
      let y : Fin 3 → ℝ := fun k => x (π k)
      have hy_g₁ : MvPolynomial.eval y g₁ = 0 := by
        rw [hg₁_eval]
        have hcomp : (fun k => y (π k)) = x := by funext k; simp [y, π]
        rw [hcomp]; exact hxg
      have hy2 : y 2 = -(a₀ * y 0 + a₁ * y 1 + c) / a₂ := by
        have h0 := hy_g₁
        rw [hg₁_formula] at h0
        field_simp [ha₂_ne]
        linarith
      have hlift_eq : ∀ k : Fin 3, liftY (φ ⟨x, hxg, hxQ⟩).1 k = y k := by
        intro k
        fin_cases k
        · rfl
        · rfl
        · exact hy2.symm
      change liftY (φ ⟨x, hxg, hxQ⟩).1 (π i) = x i
      rw [hlift_eq (π i)]
      simp [y, π]
    obtain ⟨hFin, hLe⟩ := component_card_le_of_continuous_retract φ ψ hφ_cont hψ_cont hinv hFin2D
    exact ⟨hFin, le_trans (Nat.cast_le.mpr hLe) hCard2D⟩

lemma eval_pos_iff_of_same_component
    {k : ℕ} (Ps : Fin k → MvPolynomial (Fin 3) ℝ) (g : MvPolynomial (Fin 3) ℝ)
    (x y : QuadricComplement g (∏ j : Fin k, Ps j))
    (hcomp : connectedComponent x = connectedComponent y) (j : Fin k) :
    0 < MvPolynomial.eval x.1 (Ps j) ↔ 0 < MvPolynomial.eval y.1 (Ps j) := by
  let Q := ∏ i : Fin k, Ps i
  let f : QuadricComplement g Q → ℝ := fun z => MvPolynomial.eval z.1 (Ps j)
  have hf_cont : Continuous f := (continuous_mvEval (Ps j)).comp continuous_subtype_val
  have hf_ne : ∀ z : QuadricComplement g Q, f z ≠ 0 := by
    intro z h0
    have hprod : MvPolynomial.eval z.1 Q = ∏ i : Fin k, MvPolynomial.eval z.1 (Ps i) := by
      simp [Q, map_prod]
    have hQ0 : MvPolynomial.eval z.1 Q = 0 := by
      rw [hprod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) h0
    exact z.2.2 hQ0
  have hy_mem : y ∈ connectedComponent x := by
    rw [hcomp]
    exact mem_connectedComponent
  have hx_mem : x ∈ connectedComponent x := mem_connectedComponent
  have himg_pre : IsPreconnected (f '' connectedComponent x) :=
    isPreconnected_connectedComponent.image f hf_cont.continuousOn
  have hno_opp : ∀ a b : QuadricComplement g Q,
      a ∈ connectedComponent x → b ∈ connectedComponent x →
      0 < f a → ¬ f b < 0 := by
    intro a b ha hb hpos hneg
    have h0_mem : (0 : ℝ) ∈ f '' connectedComponent x :=
      himg_pre.Icc_subset ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩ ⟨le_of_lt hneg, le_of_lt hpos⟩
    rcases h0_mem with ⟨z, _, hz0⟩
    exact hf_ne z hz0
  constructor
  · intro hxpos
    rcases lt_trichotomy (f y) 0 with hyneg | hy0 | hypos
    · exact absurd hyneg (hno_opp x y hx_mem hy_mem hxpos)
    · exact absurd hy0 (hf_ne y)
    · exact hypos
  · intro hypos
    rcases lt_trichotomy (f x) 0 with hxneg | hx0 | hxpos
    · exact absurd hxneg (hno_opp y x hy_mem hx_mem hypos)
    · exact absurd hx0 (hf_ne x)
    · exact hxpos

theorem goal_of_degree_two
    (hQuad : ProperQuadricComplementComponentsBound) :
    (by
      classical
      exact ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (D : ℕ), 1 ≤ D →
        ∀ (k : ℕ) (Ps : Fin k → MvPolynomial (Fin 3) ℝ),
          (∀ j : Fin k, Ps j ≠ 0) →
          (∑ j : Fin k, (Ps j).totalDegree) ≤ D →
          ∀ (g : MvPolynomial (Fin 3) ℝ), g ≠ 0 → g.totalDegree ≤ 2 →
            ((Finset.univ.filter (fun σ : Fin k → Bool =>
              ∃ x : Fin 3 → ℝ, MvPolynomial.eval x g = 0 ∧
                ∀ j : Fin k, if σ j then 0 < MvPolynomial.eval x (Ps j)
                             else MvPolynomial.eval x (Ps j) < 0)).card : ℝ) ≤
              C₂ * (D : ℝ) ^ 2) := by
  classical
  rcases hQuad with ⟨C₂, hC₂pos, hC₂⟩
  let C : ℝ := C₂
  have hCpos : 0 < C := hC₂pos
  refine ⟨C, hCpos, ?_⟩
  intro D hD k Ps hPs_ne hdeg_sum g hg_ne hg_deg
  let S : Finset (Fin k → Bool) := Finset.univ.filter (fun σ : Fin k → Bool =>
    ∃ x : Fin 3 → ℝ, MvPolynomial.eval x g = 0 ∧
      ∀ j : Fin k, if σ j then 0 < MvPolynomial.eval x (Ps j)
                   else MvPolynomial.eval x (Ps j) < 0)
  change (S.card : ℝ) ≤ C * (D : ℝ) ^ 2
  by_cases hg0 : g.totalDegree = 0
  · have hSempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      rcases (Finset.mem_filter.mp hσ).2 with ⟨x, hxg, _⟩
      exact eval_ne_zero_of_totalDegree_zero hg_ne hg0 x hxg
    rw [hSempty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (le_of_lt hCpos) (sq_nonneg (D : ℝ))
  · let Q : MvPolynomial (Fin 3) ℝ := ∏ j : Fin k, Ps j
    have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hPs_ne j)
    have hQ_deg : Q.totalDegree ≤ D := le_trans (totalDegree_prod_le Finset.univ Ps) hdeg_sum
    have hComp : Finite (ComponentSet g Q) ∧ (Nat.card (ComponentSet g Q) : ℝ) ≤ C * (D : ℝ) ^ 2 := by
      by_cases hg1 : g.totalDegree = 1
      · exact linear_bound_of_degree_two hC₂ hD hQ_ne hQ_deg hg_ne hg1
      · have hg2 : g.totalDegree = 2 := by omega
        exact hC₂ D hD Q g hQ_ne hQ_deg hg_ne hg2
    obtain ⟨hFin, hCard⟩ := hComp
    have : Finite (ComponentSet g Q) := hFin
    let _ : Fintype (ComponentSet g Q) := Fintype.ofFinite (ComponentSet g Q)
    have hex : ∀ σ : {σ : Fin k → Bool // σ ∈ S},
        ∃ x : QuadricComplement g Q,
          ∀ j : Fin k, if σ.1 j then 0 < MvPolynomial.eval x.1 (Ps j)
                       else MvPolynomial.eval x.1 (Ps j) < 0 := by
      intro ⟨σ, hσ⟩
      rcases (Finset.mem_filter.mp hσ).2 with ⟨x, hxg, hxsign⟩
      have hxQ : MvPolynomial.eval x Q ≠ 0 := by
        rw [show MvPolynomial.eval x Q = ∏ j : Fin k, MvPolynomial.eval x (Ps j) by simp [Q, map_prod]]
        rw [Finset.prod_ne_zero_iff]
        intro j _
        have hj := hxsign j
        cases hσj : σ j
        · simp [hσj] at hj
          exact ne_of_lt hj
        · simp [hσj] at hj
          exact ne_of_gt hj
      exact ⟨⟨x, hxg, hxQ⟩, hxsign⟩
    let φ : {σ : Fin k → Bool // σ ∈ S} → ComponentSet g Q :=
      fun σ => ⟨connectedComponent (Classical.choose (hex σ)), ⟨Classical.choose (hex σ), rfl⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro σ₁ σ₂ hEq
      have hcomp : connectedComponent (Classical.choose (hex σ₁)) =
          connectedComponent (Classical.choose (hex σ₂)) := congrArg Subtype.val hEq
      apply Subtype.ext
      funext j
      have h1 := Classical.choose_spec (hex σ₁) j
      have h2 := Classical.choose_spec (hex σ₂) j
      have hiff := eval_pos_iff_of_same_component Ps g
        (Classical.choose (hex σ₁)) (Classical.choose (hex σ₂)) hcomp j
      cases hσ1 : σ₁.1 j <;> cases hσ2 : σ₂.1 j
      · rfl
      · simp [hσ1] at h1; simp [hσ2] at h2
        have hpos := hiff.mpr h2
        linarith
      · simp [hσ1] at h1; simp [hσ2] at h2
        have hpos := hiff.mp h1
        linarith
      · rfl
    have hle_nat : S.card ≤ Nat.card (ComponentSet g Q) := by
      rw [← Fintype.card_coe S, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective φ hφ_inj
    exact le_trans (Nat.cast_le.mpr hle_nat) hCard

end P1085Helper

theorem goal_conditional (hQuad : P1085Helper.ProperQuadricComplementComponentsBound) : (
  (by
    classical
    exact ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (D : ℕ), 1 ≤ D →
        ∀ (k : ℕ) (Ps : Fin k → MvPolynomial (Fin 3) ℝ),
          (∀ j : Fin k, Ps j ≠ 0) →
          (∑ j : Fin k, (Ps j).totalDegree) ≤ D →
          ∀ (g : MvPolynomial (Fin 3) ℝ), g ≠ 0 → g.totalDegree ≤ 2 →
            ((Finset.univ.filter (fun σ : Fin k → Bool =>
              ∃ x : Fin 3 → ℝ, MvPolynomial.eval x g = 0 ∧
                ∀ j : Fin k, if σ j then 0 < MvPolynomial.eval x (Ps j)
                             else MvPolynomial.eval x (Ps j) < 0)).card : ℝ) ≤
              C₂ * (D : ℝ) ^ 2)
) :=
  by
    exact P1085Helper.goal_of_degree_two hQuad

#print axioms goal_conditional
end ProofMesh.Node_p1085_quadric_sign_cells_bound
end
