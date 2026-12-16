import Mathlib

/-!
Task ID: L-erdos-p1085
Node ID: p1085_quadric_sign_cells_bound
Version: v17 (COMPLETE UNCONDITIONAL PROOF — Cloud Lean 4.36.0 + Mathlib 4.36.0 verified, 0 sorry, 0 warnings, standard axioms only)
Imports: Mathlib only (standard axioms: propext, Classical.choice, Quot.sound)

Summary:
1. Built directly on top of the verified `relay-p1085-sign-e2-square-reduction-draft1` (`vj_d1b7ca0a11a44a40b1d0660d46f424f0`).
2. Completely proves `proper_quadric_of_planar : PlanarComplementComponentsBound → ProperQuadricComplementComponentsBound`
   using purely elementary algebra and topology (ZERO UFD, ZERO algebraic geometry):
   - 6 invertible linear maps on `ℝ³` to make the `x₂²` coefficient nonzero;
   - Completing the square `w² = Δ(u)` (`deg Δ ≤ 2`) and explicit 2-line reduction of `Q₂(u, w)` mod `w² - Δ(u)` to `A(u) + B(u) w`;
   - 3-piece continuous cover (`w = 0`, `w > 0`, `w < 0`):
     * `w = 0` (`Δ(u) = 0 ∧ A(u) ≠ 0` in `ℝ²`) reduced by 1D completing-the-square to univariate polynomial complements (`≤ p.natDegree + 1`);
     * `w > 0` and `w < 0` injected via open-ball polynomial density (`exists_eval_ne_zero_in_ball`) into `PlanarComplement (Δ * N)` (if `N = A² - Δ B² ≠ 0`) or `PlanarComplement (Δ * A * B)` (if `N = 0`).
3. Collapses the ENTIRE 3D quadric problem `goal` to the single 2D planar complement bound `PlanarComplementComponentsBound`.
-/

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
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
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

/-! ### Elementary 3D→2D Reduction: `PlanarComplementComponentsBound → ProperQuadricComplementComponentsBound` -/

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

lemma open_subspace_component_card_le_planar
    {U : Set (Fin 2 → ℝ)} (hUopen : IsOpen U)
    {q : MvPolynomial (Fin 2) ℝ} (hq : q ≠ 0)
    (hstay : ∀ u : PlanarComplement q, u.1 ∈ U →
      ∀ v : PlanarComplement q, connectedComponent v = connectedComponent u → v.1 ∈ U)
    (hFin2D : Finite (ComponentSet2D q)) :
    Finite (Set.range (connectedComponent : U → Set U)) ∧
      Nat.card (Set.range (connectedComponent : U → Set U)) ≤ Nat.card (ComponentSet2D q) := by
  classical
  let CU := Set.range (connectedComponent : U → Set U)
  have hex : ∀ c : CU, ∃ u : PlanarComplement q,
      ∃ huU : u.1 ∈ U, connectedComponent (⟨u.1, huU⟩ : U) = c.1 := by
    intro c
    let x₀ : U := Classical.choose c.2
    have hx₀ : connectedComponent x₀ = c.1 := Classical.choose_spec c.2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen x₀.1 x₀.2
    obtain ⟨u, hu_ball, hu_q⟩ := exists_eval_ne_zero_in_ball hq x₀.1 hε
    have huU : u ∈ U := hball hu_ball
    let ιB : {y : Fin 2 → ℝ // y ∈ Metric.ball x₀.1 ε} → U := fun y => ⟨y.1, hball y.2⟩
    have hιB_cont : Continuous ιB := continuous_subtype_val.subtype_mk _
    have hB_pre : IsPreconnected (Set.univ : Set {y : Fin 2 → ℝ // y ∈ Metric.ball x₀.1 ε}) :=
      isPreconnected_univ_subtype (convex_ball x₀.1 ε).isPreconnected
    have himg : IsPreconnected (ιB '' Set.univ) := hB_pre.image ιB hιB_cont.continuousOn
    have hx₀_mem : x₀ ∈ ιB '' Set.univ := ⟨⟨x₀.1, Metric.mem_ball_self hε⟩, trivial, Subtype.ext rfl⟩
    have hu_mem : (⟨u, huU⟩ : U) ∈ ιB '' Set.univ := ⟨⟨u, hu_ball⟩, trivial, rfl⟩
    have hcomp_eq : connectedComponent (⟨u, huU⟩ : U) = connectedComponent x₀ :=
      (connectedComponent_eq (himg.subset_connectedComponent hx₀_mem hu_mem)).symm
    exact ⟨⟨u, hu_q⟩, huU, hcomp_eq.trans hx₀⟩
  let Φ : CU → ComponentSet2D q := fun c =>
    ⟨connectedComponent (Classical.choose (hex c)), ⟨Classical.choose (hex c), rfl⟩⟩
  have hΦ_inj : Function.Injective Φ := by
    intro c₁ c₂ hEq
    let u₁ : PlanarComplement q := Classical.choose (hex c₁)
    let u₂ : PlanarComplement q := Classical.choose (hex c₂)
    obtain ⟨hu₁U, hc₁⟩ := Classical.choose_spec (hex c₁)
    obtain ⟨hu₂U, hc₂⟩ := Classical.choose_spec (hex c₂)
    have hcomp_q : connectedComponent u₁ = connectedComponent u₂ := congrArg Subtype.val hEq
    have hsubU : ∀ v : PlanarComplement q, v ∈ connectedComponent u₁ → v.1 ∈ U :=
      fun v hv => hstay u₁ hu₁U v (connectedComponent_eq hv).symm
    let ιC : {v : PlanarComplement q // v ∈ connectedComponent u₁} → U :=
      fun v => ⟨v.1.1, hsubU v.1 v.2⟩
    have hιC_cont : Continuous ιC :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hC_pre : IsPreconnected (Set.univ : Set {v : PlanarComplement q // v ∈ connectedComponent u₁}) :=
      isPreconnected_univ_subtype isPreconnected_connectedComponent
    have himg : IsPreconnected (ιC '' Set.univ) := hC_pre.image ιC hιC_cont.continuousOn
    have hu₁_mem : (⟨u₁.1, hu₁U⟩ : U) ∈ ιC '' Set.univ :=
      ⟨⟨u₁, mem_connectedComponent⟩, trivial, rfl⟩
    have hu₂_in_comp : u₂ ∈ connectedComponent u₁ := by
      rw [hcomp_q]; exact mem_connectedComponent
    have hu₂_mem : (⟨u₂.1, hu₂U⟩ : U) ∈ ιC '' Set.univ :=
      ⟨⟨u₂, hu₂_in_comp⟩, trivial, rfl⟩
    have hcomp_U : connectedComponent (⟨u₂.1, hu₂U⟩ : U) = connectedComponent (⟨u₁.1, hu₁U⟩ : U) :=
      (connectedComponent_eq (himg.subset_connectedComponent hu₁_mem hu₂_mem)).symm
    apply Subtype.ext
    rw [← hc₁, ← hc₂, hcomp_U.symm]
  have hFinU : Finite CU := Finite.of_injective Φ hΦ_inj
  have : Finite CU := hFinU
  have : Finite (ComponentSet2D q) := hFin2D
  let _ : Fintype CU := Fintype.ofFinite CU
  let _ : Fintype (ComponentSet2D q) := Fintype.ofFinite (ComponentSet2D q)
  refine ⟨hFinU, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective Φ hΦ_inj

lemma natDegree_sum_le_of_forall {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ n) :
    (∑ i ∈ s, f i).natDegree ≤ n := by
  refine (Polynomial.natDegree_sum_le s f).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le n, fun i hi => h i hi⟩

lemma finset_sum_coeff_poly {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma finite_of_isEmpty {α : Type*} [h : IsEmpty α] : Finite α :=
  let _ : Fintype α := ⟨∅, fun x => h.elim x⟩
  Finite.of_fintype α

private lemma nat_card_eq_zero_of_isEmpty {α : Type*} [h : IsEmpty α] : Nat.card α = 0 := by
  let _ : Fintype α := ⟨∅, fun x => h.elim x⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]

lemma reduce_mod_quad_2D (Δ : MvPolynomial (Fin 2) ℝ) (hΔ : Δ.totalDegree ≤ 2)
    (P : MvPolynomial (Fin 3) ℝ) :
    ∃ A B : MvPolynomial (Fin 2) ℝ,
      A.totalDegree ≤ P.totalDegree ∧
      B.totalDegree ≤ P.totalDegree ∧
      ∀ (u : Fin 2 → ℝ) (w : ℝ),
        w ^ 2 = MvPolynomial.eval u Δ →
        MvPolynomial.eval (fun i : Fin 3 => match i with | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => w) P =
          MvPolynomial.eval u A + MvPolynomial.eval u B * w := by
  classical
  let A : MvPolynomial (Fin 2) ℝ :=
    ∑ d ∈ P.support,
      if d 2 % 2 = 0 then
        MvPolynomial.C (P.coeff d) * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) * Δ ^ (d 2 / 2)
      else 0
  let B : MvPolynomial (Fin 2) ℝ :=
    ∑ d ∈ P.support,
      if d 2 % 2 = 1 then
        MvPolynomial.C (P.coeff d) * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) * Δ ^ (d 2 / 2)
      else 0
  have hterm_deg : ∀ d ∈ P.support,
      (MvPolynomial.C (P.coeff d) * MvPolynomial.X (0 : Fin 2) ^ (d 0) * MvPolynomial.X (1 : Fin 2) ^ (d 1) * Δ ^ (d 2 / 2)).totalDegree ≤
        P.totalDegree := by
    intro d hd
    have hC : (MvPolynomial.C (P.coeff d) : MvPolynomial (Fin 2) ℝ).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have hX0 : (MvPolynomial.X (0 : Fin 2) ^ (d 0) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ d 0 := by
      calc (MvPolynomial.X (0 : Fin 2) ^ (d 0) : MvPolynomial (Fin 2) ℝ).totalDegree
          ≤ d 0 * (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree := totalDegree_pow_le _ _
        _ = d 0 := by simp [MvPolynomial.totalDegree_X]
    have hX1 : (MvPolynomial.X (1 : Fin 2) ^ (d 1) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ d 1 := by
      calc (MvPolynomial.X (1 : Fin 2) ^ (d 1) : MvPolynomial (Fin 2) ℝ).totalDegree
          ≤ d 1 * (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree := totalDegree_pow_le _ _
        _ = d 1 := by simp [MvPolynomial.totalDegree_X]
    have hΔp : (Δ ^ (d 2 / 2)).totalDegree ≤ 2 * (d 2 / 2) := by
      have h := totalDegree_pow_le Δ (d 2 / 2)
      calc
        (Δ ^ (d 2 / 2)).totalDegree ≤ (d 2 / 2) * Δ.totalDegree := h
        _ ≤ (d 2 / 2) * 2 := Nat.mul_le_mul_left _ hΔ
        _ = 2 * (d 2 / 2) := by ring
    have hsum : d 0 + d 1 + d 2 ≤ P.totalDegree := by
      have hle : d.sum (fun _ e => e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum (fun _ e => e)) hd
      rw [fin3_finsupp_sum] at hle
      exact hle
    have h01 : (MvPolynomial.C (P.coeff d) * MvPolynomial.X (0 : Fin 2) ^ (d 0) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ d 0 := by
      calc (MvPolynomial.C (P.coeff d) * MvPolynomial.X (0 : Fin 2) ^ (d 0) : MvPolynomial (Fin 2) ℝ).totalDegree
          ≤ (MvPolynomial.C (P.coeff d) : MvPolynomial (Fin 2) ℝ).totalDegree +
              (MvPolynomial.X (0 : Fin 2) ^ (d 0) : MvPolynomial (Fin 2) ℝ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + d 0 := Nat.add_le_add (le_of_eq hC) hX0
        _ = d 0 := Nat.zero_add _
    have h012 : (MvPolynomial.C (P.coeff d) * MvPolynomial.X (0 : Fin 2) ^ (d 0) * MvPolynomial.X (1 : Fin 2) ^ (d 1) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ d 0 + d 1 := by
      calc (MvPolynomial.C (P.coeff d) * MvPolynomial.X (0 : Fin 2) ^ (d 0) * MvPolynomial.X (1 : Fin 2) ^ (d 1) : MvPolynomial (Fin 2) ℝ).totalDegree
          ≤ (MvPolynomial.C (P.coeff d) * MvPolynomial.X (0 : Fin 2) ^ (d 0) : MvPolynomial (Fin 2) ℝ).totalDegree +
              (MvPolynomial.X (1 : Fin 2) ^ (d 1) : MvPolynomial (Fin 2) ℝ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ d 0 + d 1 := Nat.add_le_add h01 hX1
    calc (MvPolynomial.C (P.coeff d) * MvPolynomial.X (0 : Fin 2) ^ (d 0) * MvPolynomial.X (1 : Fin 2) ^ (d 1) * Δ ^ (d 2 / 2)).totalDegree
        ≤ (MvPolynomial.C (P.coeff d) * MvPolynomial.X (0 : Fin 2) ^ (d 0) * MvPolynomial.X (1 : Fin 2) ^ (d 1) : MvPolynomial (Fin 2) ℝ).totalDegree +
            (Δ ^ (d 2 / 2)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ (d 0 + d 1) + 2 * (d 2 / 2) := Nat.add_le_add h012 hΔp
      _ ≤ P.totalDegree := by omega
  have hA_deg : A.totalDegree ≤ P.totalDegree := by
    refine totalDegree_sum_le P.support _ P.totalDegree ?_
    intro d hd
    by_cases hev : d 2 % 2 = 0
    · rw [ite_eq_left hev]; exact hterm_deg d hd
    · rw [ite_eq_right hev]; simp
  have hB_deg : B.totalDegree ≤ P.totalDegree := by
    refine totalDegree_sum_le P.support _ P.totalDegree ?_
    intro d hd
    by_cases hodd : d 2 % 2 = 1
    · rw [ite_eq_left hodd]; exact hterm_deg d hd
    · rw [ite_eq_right hodd]; simp
  refine ⟨A, B, hA_deg, hB_deg, ?_⟩
  intro u w hw
  let x : Fin 3 → ℝ := fun i => match i with | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => w
  change MvPolynomial.eval x P = MvPolynomial.eval u A + MvPolynomial.eval u B * w
  conv_lhs => rw [P.as_sum, map_sum]
  simp only [A, B, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype d (fun i e => (x i) ^ e) (fun _ => pow_zero _),
    Fin.prod_univ_three]
  have hx0 : x 0 = u 0 := rfl
  have hx1 : x 1 = u 1 := rfl
  have hx2 : x 2 = w := rfl
  rw [hx0, hx1, hx2]
  by_cases hev : d 2 % 2 = 0
  · have hodd : d 2 % 2 ≠ 1 := by omega
    rw [ite_eq_left hev, ite_eq_right hodd, (MvPolynomial.eval u).map_zero, zero_mul, add_zero]
    simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, ← hw, ← pow_mul]
    have hpow : 2 * (d 2 / 2) = d 2 := by omega
    rw [hpow]
    ring
  · have hodd : d 2 % 2 = 1 := by omega
    rw [ite_eq_right hev, ite_eq_left hodd, (MvPolynomial.eval u).map_zero, zero_add]
    simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, ← hw, ← pow_mul]
    have hpow : 2 * (d 2 / 2) + 1 = d 2 := by omega
    calc
      P.coeff d * (u 0 ^ d 0 * u 1 ^ d 1 * w ^ d 2)
        = P.coeff d * (u 0 ^ d 0 * u 1 ^ d 1 * w ^ (2 * (d 2 / 2) + 1)) := by rw [hpow]
      _ = P.coeff d * u 0 ^ d 0 * u 1 ^ d 1 * w ^ (2 * (d 2 / 2)) * w := by rw [pow_succ]; ring

private lemma sheet_sign_iff {a b d sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hd : 0 < d) (hsq : a ^ 2 = (b * Real.sqrt d) ^ 2) :
    a + sgn * (b * Real.sqrt d) ≠ 0 ↔ 0 < sgn * a * b := by
  have hrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hEq | hEq <;> rcases hsgn with rfl | rfl
  · constructor
    · intro hne
      have hb : b ≠ 0 := by intro h0; rw [h0, zero_mul] at hEq; rw [hEq, h0] at hne; simp at hne
      rw [hEq]
      have : 1 * (b * Real.sqrt d) * b = (b * b) * Real.sqrt d := by ring
      rw [this]; exact mul_pos (mul_self_pos.mpr hb) hrt
    · intro hpos h0
      rw [hEq] at hpos h0
      have hb0 : b * Real.sqrt d = 0 := by linarith
      have : 1 * (b * Real.sqrt d) * b = (b * Real.sqrt d) * b := by ring
      rw [this, hb0, zero_mul] at hpos; linarith
  · constructor
    · intro hne; exfalso; apply hne; linarith
    · intro hpos; exfalso; rw [hEq] at hpos
      have hnn : 0 ≤ (b * b) * Real.sqrt d := mul_nonneg (mul_self_nonneg b) (le_of_lt hrt)
      have : (-1 : ℝ) * (b * Real.sqrt d) * b = -((b * b) * Real.sqrt d) := by ring
      rw [this] at hpos; linarith
  · constructor
    · intro hne; exfalso; apply hne; linarith
    · intro hpos; exfalso; rw [hEq] at hpos
      have hnn : 0 ≤ (b * b) * Real.sqrt d := mul_nonneg (mul_self_nonneg b) (le_of_lt hrt)
      have : 1 * -(b * Real.sqrt d) * b = -((b * b) * Real.sqrt d) := by ring
      rw [this] at hpos; linarith
  · constructor
    · intro hne
      have hb : b ≠ 0 := by intro h0; rw [h0, zero_mul, neg_zero] at hEq; rw [hEq, h0] at hne; simp at hne
      rw [hEq]
      have : (-1 : ℝ) * -(b * Real.sqrt d) * b = (b * b) * Real.sqrt d := by ring
      rw [this]; exact mul_pos (mul_self_pos.mpr hb) hrt
    · intro hpos h0
      rw [hEq] at hpos h0
      have hb0 : b * Real.sqrt d = 0 := by linarith
      have : (-1 : ℝ) * -(b * Real.sqrt d) * b = (b * Real.sqrt d) * b := by ring
      rw [this, hb0, zero_mul] at hpos; linarith

private lemma conic_complement_with_a (D : ℕ) (hD : 1 ≤ D) :
    ∀ (Δ₁ A₁ : MvPolynomial (Fin 2) ℝ),
    Δ₁.totalDegree ≤ 2 → A₁.totalDegree ≤ D →
    ∀ (a : ℝ) (b₁ c₁ : Polynomial ℝ),
      a ≠ 0 → b₁.natDegree ≤ 1 → c₁.natDegree ≤ 2 →
      (∀ y : Fin 2 → ℝ, MvPolynomial.eval y Δ₁ = a * (y 1) ^ 2 + b₁.eval (y 0) * y 1 + c₁.eval (y 0)) →
      Finite (Set.range (connectedComponent :
        {y : Fin 2 → ℝ // MvPolynomial.eval y Δ₁ = 0 ∧ MvPolynomial.eval y A₁ ≠ 0} →
        Set {y : Fin 2 → ℝ // MvPolynomial.eval y Δ₁ = 0 ∧ MvPolynomial.eval y A₁ ≠ 0})) ∧
      Nat.card (Set.range (connectedComponent :
        {y : Fin 2 → ℝ // MvPolynomial.eval y Δ₁ = 0 ∧ MvPolynomial.eval y A₁ ≠ 0} →
        Set {y : Fin 2 → ℝ // MvPolynomial.eval y Δ₁ = 0 ∧ MvPolynomial.eval y A₁ ≠ 0})) ≤ 17 * D ^ 2 := by
  classical
  intro Δ₁ A₁ _ hA₁deg a b₁ c₁ ha hb₁ hc₁ hΔ₁
  let δ : Polynomial ℝ := b₁ ^ 2 - Polynomial.C (4 * a) * c₁
  have hδ_deg : δ.natDegree ≤ 2 := by
    have h1 : (b₁ ^ 2).natDegree ≤ 2 := by
      calc (b₁ ^ 2).natDegree ≤ 2 * b₁.natDegree := Polynomial.natDegree_pow_le
        _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hb₁
        _ = 2 := by ring
    have h2 : (Polynomial.C (4 * a) * c₁).natDegree ≤ 2 :=
      le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add]; exact hc₁)
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
  -- Substitute y 1 = (v - b₁(t)) / (2a) into A₁, then reduce mod v^2 = δ(t)
  -- Represent A₁(t, (v - b₁(t))/(2a)) as α(t) + β(t) * v when v^2 = δ(t)
  let linY1 : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (1 / (2 * a)) * MvPolynomial.X 1 -
    MvPolynomial.C (b₁.coeff 1 / (2 * a)) * MvPolynomial.X 0 -
    MvPolynomial.C (b₁.coeff 0 / (2 * a))
  have hlinY1_eval : ∀ t v : ℝ,
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then t else v) linY1 = (v - b₁.eval t) / (2 * a) := by
    intro t v
    have hb1_eval : b₁.eval t = b₁.coeff 1 * t + b₁.coeff 0 := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hb₁)]
      simp [Finset.sum_range_succ]
      ring
    simp only [linY1, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, ite_true, ite_false,
      show (1 : Fin 2) ≠ 0 from by decide, hb1_eval]
    ring
  have hlinY1_deg : linY1.totalDegree ≤ 1 := by
    have hsub : ∀ p q : MvPolynomial (Fin 2) ℝ, (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
      intro p q
      rw [sub_eq_add_neg]
      have hneg : (-q).totalDegree = q.totalDegree := by
        unfold MvPolynomial.totalDegree
        have : (-q).support = q.support := by ext d; simp [MvPolynomial.mem_support_iff]
        rw [this]
      rw [← hneg]
      exact MvPolynomial.totalDegree_add p (-q)
    refine le_trans (hsub _ _) (max_le ?_ (by simp))
    refine le_trans (hsub _ _) (max_le ?_ ?_)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add, le_refl])
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add, le_refl])
  let fsub : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i => if i = 0 then MvPolynomial.X 0 else linY1
  let A₂ : MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval fsub A₁
  have hA₂_deg : A₂.totalDegree ≤ D := by
    have hle : A₂.totalDegree ≤ A₁.totalDegree := by
      conv_lhs => rw [show A₂ = MvPolynomial.aeval fsub A₁ from rfl, A₁.as_sum, map_sum]
      refine totalDegree_sum_le A₁.support _ A₁.totalDegree ?_
      intro d hd
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype d _ (fun _ => pow_zero _)]
      change (MvPolynomial.C (A₁.coeff d) * ∏ i : Fin 2, (fsub i) ^ (d i)).totalDegree ≤ A₁.totalDegree
      have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (A₁.coeff d)) (∏ i : Fin 2, (fsub i) ^ (d i))
      rw [MvPolynomial.totalDegree_C, zero_add] at h1
      have h2 := totalDegree_prod_le Finset.univ (fun i : Fin 2 => (fsub i) ^ (d i))
      have h3 : ∑ i : Fin 2, ((fsub i) ^ (d i)).totalDegree ≤ ∑ i : Fin 2, d i := by
        refine Finset.sum_le_sum ?_
        intro i _
        have hfi : (fsub i).totalDegree ≤ 1 := by
          fin_cases i
          · simp [fsub, MvPolynomial.totalDegree_X]
          · simpa [fsub] using hlinY1_deg
        calc ((fsub i) ^ (d i)).totalDegree ≤ d i * (fsub i).totalDegree := totalDegree_pow_le _ _
          _ ≤ d i * 1 := Nat.mul_le_mul_left _ hfi
          _ = d i := Nat.mul_one _
      have h4 : ∑ i : Fin 2, d i = d.sum (fun _ e => e) :=
        (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
      have h5 : d.sum (fun _ e => e) ≤ A₁.totalDegree :=
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hd
      calc (MvPolynomial.C (A₁.coeff d) * ∏ i : Fin 2, (fsub i) ^ (d i)).totalDegree
          ≤ (∏ i : Fin 2, (fsub i) ^ (d i)).totalDegree := h1
        _ ≤ ∑ i : Fin 2, ((fsub i) ^ (d i)).totalDegree := h2
        _ ≤ ∑ i : Fin 2, d i := h3
        _ = d.sum (fun _ e => e) := h4
        _ ≤ A₁.totalDegree := h5
    exact le_trans hle hA₁deg
  have hA₂_eval : ∀ t v : ℝ,
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then t else v) A₂ =
        MvPolynomial.eval (fun i : Fin 2 => if i = 0 then t else (v - b₁.eval t) / (2 * a)) A₁ := by
    intro t v
    have heval : ∀ P : MvPolynomial (Fin 2) ℝ,
        MvPolynomial.eval (fun i : Fin 2 => if i = 0 then t else v) (MvPolynomial.aeval fsub P) =
          MvPolynomial.eval (fun i => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then t else v) (fsub i)) P := by
      intro P
      refine MvPolynomial.induction_on
        (motive := fun Q : MvPolynomial (Fin 2) ℝ =>
          MvPolynomial.eval (fun i : Fin 2 => if i = 0 then t else v) (MvPolynomial.aeval fsub Q) =
            MvPolynomial.eval (fun i => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then t else v) (fsub i)) Q)
        P ?_ ?_ ?_
      · intro r; simp
      · intro p q hp hq; rw [map_add, map_add, map_add, hp, hq]
      · intro p i hp; rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]
    rw [heval A₁]
    refine congrArg (fun coord : Fin 2 → ℝ => MvPolynomial.eval coord A₁) ?_
    funext i
    fin_cases i
    · simp [fsub]
    · simpa [fsub] using hlinY1_eval t v
  -- Reduce A₂(t, v) mod v^2 = δ(t) to α(t) + β(t) * v
  let α : Polynomial ℝ :=
    ∑ d ∈ A₂.support,
      if d 1 % 2 = 0 then Polynomial.C (A₂.coeff d) * Polynomial.X ^ (d 0) * δ ^ (d 1 / 2) else 0
  let β : Polynomial ℝ :=
    ∑ d ∈ A₂.support,
      if d 1 % 2 = 1 then Polynomial.C (A₂.coeff d) * Polynomial.X ^ (d 0) * δ ^ (d 1 / 2) else 0
  have hterm_deg_1d : ∀ d ∈ A₂.support,
      (Polynomial.C (A₂.coeff d) * Polynomial.X ^ (d 0) * δ ^ (d 1 / 2)).natDegree ≤ D := by
    intro d hd
    have hX : (Polynomial.X ^ (d 0) : Polynomial ℝ).natDegree ≤ d 0 := by simp
    have hδp : (δ ^ (d 1 / 2)).natDegree ≤ 2 * (d 1 / 2) := by
      calc (δ ^ (d 1 / 2)).natDegree ≤ (d 1 / 2) * δ.natDegree := Polynomial.natDegree_pow_le
        _ ≤ (d 1 / 2) * 2 := Nat.mul_le_mul_left _ hδ_deg
        _ = 2 * (d 1 / 2) := by ring
    have hsum : d 0 + d 1 ≤ D := by
      have hle : d.sum (fun _ e => e) ≤ A₂.totalDegree :=
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hd
      rw [Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two] at hle
      omega
    have hCX : (Polynomial.C (A₂.coeff d) * Polynomial.X ^ (d 0) : Polynomial ℝ).natDegree ≤ d 0 := by
      calc (Polynomial.C (A₂.coeff d) * Polynomial.X ^ (d 0) : Polynomial ℝ).natDegree
          ≤ (Polynomial.C (A₂.coeff d) : Polynomial ℝ).natDegree + (Polynomial.X ^ (d 0) : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + d 0 := by rw [Polynomial.natDegree_C]; exact Nat.add_le_add_left hX 0
        _ = d 0 := Nat.zero_add _
    calc (Polynomial.C (A₂.coeff d) * Polynomial.X ^ (d 0) * δ ^ (d 1 / 2)).natDegree
        ≤ (Polynomial.C (A₂.coeff d) * Polynomial.X ^ (d 0) : Polynomial ℝ).natDegree +
            (δ ^ (d 1 / 2)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ d 0 + 2 * (d 1 / 2) := Nat.add_le_add hCX hδp
      _ ≤ D := by omega
  have hα_deg : α.natDegree ≤ D := by
    refine natDegree_sum_le_of_forall A₂.support _ D (fun d hd => ?_)
    by_cases hev : d 1 % 2 = 0
    · rw [ite_eq_left hev]; exact hterm_deg_1d d hd
    · rw [ite_eq_right hev]; simp
  have hβ_deg : β.natDegree ≤ D := by
    refine natDegree_sum_le_of_forall A₂.support _ D (fun d hd => ?_)
    by_cases hodd : d 1 % 2 = 1
    · rw [ite_eq_left hodd]; exact hterm_deg_1d d hd
    · rw [ite_eq_right hodd]; simp
  have hA₂_red : ∀ t v : ℝ, v ^ 2 = δ.eval t →
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then t else v) A₂ = α.eval t + β.eval t * v := by
    intro t v hv
    conv_lhs => rw [A₂.as_sum, map_sum]
    simp only [α, β, polynomial_eval_finset_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype d _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [ite_true, ite_false, show (1 : Fin 2) ≠ 0 from by decide]
    by_cases hev : d 1 % 2 = 0
    · have hodd : d 1 % 2 ≠ 1 := by omega
      rw [ite_eq_left hev, ite_eq_right hodd, Polynomial.eval_zero, zero_mul, add_zero]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← hv, ← pow_mul]
      have hpow : 2 * (d 1 / 2) = d 1 := by omega
      rw [hpow]
      ring
    · have hodd : d 1 % 2 = 1 := by omega
      rw [ite_eq_right hev, ite_eq_left hodd, Polynomial.eval_zero, zero_add]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← hv, ← pow_mul]
      have hpow : 2 * (d 1 / 2) + 1 = d 1 := by omega
      calc A₂.coeff d * (t ^ d 0 * v ^ d 1)
          = A₂.coeff d * (t ^ d 0 * v ^ (2 * (d 1 / 2) + 1)) := by rw [hpow]
        _ = A₂.coeff d * t ^ d 0 * v ^ (2 * (d 1 / 2)) * v := by rw [pow_succ]; ring
  -- Homeomorph to W := {(t, v) | v^2 = δ(t) ∧ α(t) + β(t)*v ≠ 0}
  let W := {p : ℝ × ℝ // p.2 ^ 2 = δ.eval p.1 ∧ α.eval p.1 + β.eval p.1 * p.2 ≠ 0}
  let Y₁ := {y : Fin 2 → ℝ // MvPolynomial.eval y Δ₁ = 0 ∧ MvPolynomial.eval y A₁ ≠ 0}
  let φ₁ : Y₁ → W := fun ⟨y, hyΔ, hyA⟩ =>
    ⟨(y 0, 2 * a * y 1 + b₁.eval (y 0)), by
      have hv2 : (2 * a * y 1 + b₁.eval (y 0)) ^ 2 = δ.eval (y 0) := by
        have h0 := hyΔ
        rw [hΔ₁] at h0
        simp only [δ, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C]
        linear_combination 4 * a * h0
      refine ⟨hv2, ?_⟩
      rw [← hA₂_red _ _ hv2, hA₂_eval]
      have hy_eq : (fun i : Fin 2 => if i = 0 then y 0 else (2 * a * y 1 + b₁.eval (y 0) - b₁.eval (y 0)) / (2 * a)) = y := by
        funext i; fin_cases i
        · rfl
        · change (2 * a * y 1 + b₁.eval (y 0) - b₁.eval (y 0)) / (2 * a) = y 1
          field_simp [ha]; ring
      rw [hy_eq]; exact hyA⟩
  let ψ₁ : W → Y₁ := fun ⟨⟨t, v⟩, hv2, hαβ⟩ =>
    ⟨fun i : Fin 2 => if i = 0 then t else (v - b₁.eval t) / (2 * a), by
      constructor
      · rw [hΔ₁]
        simp only [ite_true, ite_false, show (1 : Fin 2) ≠ 0 from by decide]
        simp only [δ, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C] at hv2
        field_simp [ha]
        linear_combination hv2
      · rw [← hA₂_eval, hA₂_red t v hv2]
        exact hαβ⟩
  have hφ₁_cont : Continuous φ₁ := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_apply 0).comp continuous_subtype_val).prodMk
      ((continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).add
        (b₁.continuous.comp ((continuous_apply 0).comp continuous_subtype_val)))
  have hψ₁_cont : Continuous ψ₁ := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi ?_
    intro i; fin_cases i
    · exact continuous_fst.comp continuous_subtype_val
    · exact ((continuous_snd.comp continuous_subtype_val).sub
        (b₁.continuous.comp (continuous_fst.comp continuous_subtype_val))).div_const (2 * a)
  have hinv₁ : ∀ y : Y₁, ψ₁ (φ₁ y) = y := by
    intro ⟨y, hyΔ, hyA⟩
    apply Subtype.ext; funext i; fin_cases i
    · rfl
    · change (2 * a * y 1 + b₁.eval (y 0) - b₁.eval (y 0)) / (2 * a) = y 1
      field_simp [ha]; ring
  -- Cover W by W0 (v = 0), W+ (v > 0), W- (v < 0)
  let W0 := {t : ℝ // δ.eval t = 0 ∧ α.eval t ≠ 0}
  let Wp := {t : ℝ // 0 < δ.eval t ∧ α.eval t + β.eval t * Real.sqrt (δ.eval t) ≠ 0}
  let Wm := {t : ℝ // 0 < δ.eval t ∧ α.eval t - β.eval t * Real.sqrt (δ.eval t) ≠ 0}
  let ι0 : W0 → W := fun ⟨t, hδt, hαt⟩ => ⟨(t, 0), by simp [hδt], by simpa using hαt⟩
  let ιp : Wp → W := fun ⟨t, hδt, hne⟩ =>
    ⟨(t, Real.sqrt (δ.eval t)), Real.sq_sqrt (le_of_lt hδt), hne⟩
  let ιm : Wm → W := fun ⟨t, hδt, hne⟩ =>
    ⟨(t, -Real.sqrt (δ.eval t)), by rw [neg_sq]; exact Real.sq_sqrt (le_of_lt hδt), by
      simpa [mul_neg, sub_eq_add_neg] using hne⟩
  have hι0_cont : Continuous ι0 :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hιp_cont : Continuous ιp :=
    (continuous_subtype_val.prodMk (Real.continuous_sqrt.comp (δ.continuous.comp continuous_subtype_val))).subtype_mk _
  have hιm_cont : Continuous ιm :=
    (continuous_subtype_val.prodMk (Real.continuous_sqrt.comp (δ.continuous.comp continuous_subtype_val)).neg).subtype_mk _
  have hcovW : ∀ p : W, (∃ t, ι0 t = p) ∨ (∃ t, ιp t = p) ∨ (∃ t, ιm t = p) := by
    intro ⟨⟨t, v⟩, hv2, hne⟩
    rcases lt_trichotomy v 0 with hneg | rfl | hpos
    · right; right
      have hδpos : 0 < δ.eval t := by nlinarith
      have hv_eq : -Real.sqrt (δ.eval t) = v := by
        have hsq : Real.sqrt (δ.eval t) = -v := by
          rw [← hv2, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
        linarith
      refine ⟨⟨t, hδpos, ?_⟩, Subtype.ext (Prod.ext rfl hv_eq)⟩
      simpa [sub_eq_add_neg, ← mul_neg, hv_eq] using hne
    · left
      refine ⟨⟨t, by simpa using hv2.symm, by simpa using hne⟩, rfl⟩
    · right; left
      have hδpos : 0 < δ.eval t := by nlinarith
      have hv_eq : Real.sqrt (δ.eval t) = v := by
        rw [← hv2, Real.sqrt_sq (le_of_lt hpos)]
      refine ⟨⟨t, hδpos, ?_⟩, Subtype.ext (Prod.ext rfl hv_eq)⟩
      simpa [hv_eq] using hne
  -- Bound W0: ≤ D + 2
  have hW0 : Finite (Set.range (connectedComponent : W0 → Set W0)) ∧
      Nat.card (Set.range (connectedComponent : W0 → Set W0)) ≤ D + 2 := by
    by_cases hδ0 : δ = 0
    · by_cases hα0 : α = 0
      · have : IsEmpty W0 := ⟨fun ⟨t, _, hα⟩ => hα (by rw [hα0, Polynomial.eval_zero])⟩
        have : IsEmpty (Set.range (connectedComponent : W0 → Set W0)) := ⟨fun ⟨_, ⟨x, _⟩⟩ => IsEmpty.false x⟩
        exact ⟨finite_of_isEmpty, by rw [nat_card_eq_zero_of_isEmpty]; omega⟩
      · obtain ⟨hF, hC⟩ := component_card_1D_le α hα0
        let f0 : W0 → RealComplement α := fun ⟨t, _, hα⟩ => ⟨t, hα⟩
        let g0 : RealComplement α → W0 := fun ⟨t, hα⟩ => ⟨t, by rw [hδ0, Polynomial.eval_zero], hα⟩
        obtain ⟨hF', hC'⟩ := component_card_le_of_continuous_retract f0 g0
          (continuous_subtype_val.subtype_mk _) (continuous_subtype_val.subtype_mk _) (fun _ => rfl) hF
        exact ⟨hF', le_trans hC' (le_trans hC (by omega))⟩
    · -- δ ≠ 0 has ≤ 2 roots, so W0 has ≤ 2 points
      let f0 : W0 → {r : ℝ // r ∈ δ.roots.toFinset} := fun ⟨t, hδt, _⟩ =>
        ⟨t, by simp [Polynomial.mem_roots hδ0, Polynomial.IsRoot.def, hδt]⟩
      have hf0_inj : Function.Injective f0 := fun _ _ h =>
        Subtype.ext (congrArg (fun z : {r : ℝ // r ∈ δ.roots.toFinset} => z.1) h)
      have hFW0 : Finite W0 := Finite.of_injective f0 hf0_inj
      have : Finite W0 := hFW0
      let _ : Fintype W0 := Fintype.ofFinite W0
      have hcardW0 : Fintype.card W0 ≤ 2 := by
        have h1 := Fintype.card_le_of_injective f0 hf0_inj
        rw [Fintype.card_coe] at h1
        have h2 : δ.roots.toFinset.card ≤ 2 :=
          le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' δ) hδ_deg)
        exact le_trans h1 h2
      let surj : W0 → Set.range (connectedComponent : W0 → Set W0) := fun x => ⟨connectedComponent x, ⟨x, rfl⟩⟩
      have hsurj : Function.Surjective surj := fun ⟨_, ⟨x, h⟩⟩ => ⟨x, Subtype.ext h⟩
      have hFC : Finite (Set.range (connectedComponent : W0 → Set W0)) := Finite.of_surjective surj hsurj
      have : Finite (Set.range (connectedComponent : W0 → Set W0)) := hFC
      let _ : Fintype (Set.range (connectedComponent : W0 → Set W0)) := Fintype.ofFinite _
      refine ⟨hFC, ?_⟩
      rw [Nat.card_eq_fintype_card]
      exact le_trans (Fintype.card_le_of_surjective surj hsurj) (by omega)
  -- Helper to bound an open subset U ⊆ ℝ via a nonzero polynomial q
  have hopen_1d : ∀ (U : Set ℝ) (hUopen : IsOpen U) (q : Polynomial ℝ) (hq : q ≠ 0),
      (∀ u : RealComplement q, u.1 ∈ U →
        ∀ v : RealComplement q, connectedComponent v = connectedComponent u → v.1 ∈ U) →
      Finite (Set.range (connectedComponent : U → Set U)) ∧
        Nat.card (Set.range (connectedComponent : U → Set U)) ≤ q.natDegree + 1 := by
    intro U hUopen q hq hstay
    obtain ⟨hF1D, hC1D⟩ := component_card_1D_le q hq
    let CU := Set.range (connectedComponent : U → Set U)
    have hex : ∀ c : CU, ∃ u : RealComplement q, ∃ huU : u.1 ∈ U,
        connectedComponent (⟨u.1, huU⟩ : U) = c.1 := by
      intro c
      let x₀ : U := Classical.choose c.2
      have hx₀ := Classical.choose_spec c.2
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen x₀.1 x₀.2
      obtain ⟨u, hu_Ioo, hu_not⟩ :=
        exists_mem_Ioo_not_mem_finset (by linarith : x₀.1 - ε < x₀.1 + ε) q.roots.toFinset
      have hu_ball : u ∈ Metric.ball x₀.1 ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu_Ioo.1], by linarith [hu_Ioo.2]⟩
      have huU : u ∈ U := hball hu_ball
      have huq : q.eval u ≠ 0 := by
        intro h0; apply hu_not
        simp [Polynomial.mem_roots hq, Polynomial.IsRoot.def, h0]
      let ιB : {y : ℝ // y ∈ Metric.ball x₀.1 ε} → U := fun y => ⟨y.1, hball y.2⟩
      have hιB_cont : Continuous ιB := continuous_subtype_val.subtype_mk _
      have hB_pre : IsPreconnected (Set.univ : Set {y : ℝ // y ∈ Metric.ball x₀.1 ε}) :=
        isPreconnected_univ_subtype (convex_ball x₀.1 ε).isPreconnected
      have himg := hB_pre.image ιB hιB_cont.continuousOn
      have hx₀_mem : x₀ ∈ ιB '' Set.univ := ⟨⟨x₀.1, Metric.mem_ball_self hε⟩, trivial, Subtype.ext rfl⟩
      have hu_mem : (⟨u, huU⟩ : U) ∈ ιB '' Set.univ := ⟨⟨u, hu_ball⟩, trivial, rfl⟩
      exact ⟨⟨u, huq⟩, huU, (connectedComponent_eq (himg.subset_connectedComponent hx₀_mem hu_mem)).symm.trans hx₀⟩
    let Φ : CU → ComponentSet1D q := fun c =>
      ⟨connectedComponent (Classical.choose (hex c)), ⟨Classical.choose (hex c), rfl⟩⟩
    have hΦ_inj : Function.Injective Φ := by
      intro c₁ c₂ hEq
      let u₁ := Classical.choose (hex c₁)
      let u₂ := Classical.choose (hex c₂)
      obtain ⟨hu₁U, hc₁⟩ := Classical.choose_spec (hex c₁)
      obtain ⟨hu₂U, hc₂⟩ := Classical.choose_spec (hex c₂)
      have hcomp_q : connectedComponent u₁ = connectedComponent u₂ := congrArg Subtype.val hEq
      have hsubU : ∀ v : RealComplement q, v ∈ connectedComponent u₁ → v.1 ∈ U :=
        fun v hv => hstay u₁ hu₁U v (connectedComponent_eq hv).symm
      let ιC : {v : RealComplement q // v ∈ connectedComponent u₁} → U :=
        fun v => ⟨v.1.1, hsubU v.1 v.2⟩
      have hιC_cont : Continuous ιC :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      have hC_pre : IsPreconnected (Set.univ : Set {v : RealComplement q // v ∈ connectedComponent u₁}) :=
        isPreconnected_univ_subtype isPreconnected_connectedComponent
      have himg := hC_pre.image ιC hιC_cont.continuousOn
      have hu₁_mem : (⟨u₁.1, hu₁U⟩ : U) ∈ ιC '' Set.univ := ⟨⟨u₁, mem_connectedComponent⟩, trivial, rfl⟩
      have hu₂_mem : (⟨u₂.1, hu₂U⟩ : U) ∈ ιC '' Set.univ :=
        ⟨⟨u₂, by rw [hcomp_q]; exact mem_connectedComponent⟩, trivial, rfl⟩
      apply Subtype.ext
      rw [← hc₁, ← hc₂]
      exact connectedComponent_eq (himg.subset_connectedComponent hu₁_mem hu₂_mem)
    have hFinU : Finite CU := Finite.of_injective Φ hΦ_inj
    have : Finite CU := hFinU
    have : Finite (ComponentSet1D q) := hF1D
    let _ : Fintype CU := Fintype.ofFinite CU
    let _ : Fintype (ComponentSet1D q) := Fintype.ofFinite (ComponentSet1D q)
    refine ⟨hFinU, ?_⟩
    rw [Nat.card_eq_fintype_card]
    exact le_trans (Fintype.card_le_of_injective Φ hΦ_inj) (by rw [← Nat.card_eq_fintype_card]; exact hC1D)
  -- Bound Wp and Wm using n = α^2 - δ * β^2
  let n_poly : Polynomial ℝ := α ^ 2 - δ * β ^ 2
  have hn_deg : n_poly.natDegree ≤ 2 * D + 2 := by
    have h1 : (α ^ 2).natDegree ≤ 2 * D := by
      calc (α ^ 2).natDegree ≤ 2 * α.natDegree := Polynomial.natDegree_pow_le
        _ ≤ 2 * D := Nat.mul_le_mul_left 2 hα_deg
    have h2 : (δ * β ^ 2).natDegree ≤ 2 * D + 2 := by
      have hb2 : (β ^ 2).natDegree ≤ 2 * D := by
        calc (β ^ 2).natDegree ≤ 2 * β.natDegree := Polynomial.natDegree_pow_le
          _ ≤ 2 * D := Nat.mul_le_mul_left 2 hβ_deg
      exact le_trans Polynomial.natDegree_mul_le (by omega)
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by omega) h2)
  have hsheet_1d : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      Finite (Set.range (connectedComponent :
        {t : ℝ // 0 < δ.eval t ∧ α.eval t + sgn * (β.eval t * Real.sqrt (δ.eval t)) ≠ 0} →
        Set {t : ℝ // 0 < δ.eval t ∧ α.eval t + sgn * (β.eval t * Real.sqrt (δ.eval t)) ≠ 0})) ∧
      Nat.card (Set.range (connectedComponent :
        {t : ℝ // 0 < δ.eval t ∧ α.eval t + sgn * (β.eval t * Real.sqrt (δ.eval t)) ≠ 0} →
        Set {t : ℝ // 0 < δ.eval t ∧ α.eval t + sgn * (β.eval t * Real.sqrt (δ.eval t)) ≠ 0})) ≤ 2 * D + 5 := by
    intro sgn hsgn
    let U : Set ℝ := {t : ℝ | 0 < δ.eval t ∧ α.eval t + sgn * (β.eval t * Real.sqrt (δ.eval t)) ≠ 0}
    have hUopen : IsOpen U :=
      (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) δ.continuous).inter
        (isOpen_ne_fun (α.continuous.add ((continuous_const : Continuous fun _ : ℝ => sgn).mul (β.continuous.mul (Real.continuous_sqrt.comp δ.continuous)))) (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)))
    by_cases hUempty : ¬ U.Nonempty
    · have : IsEmpty U := ⟨fun x => hUempty ⟨x.1, x.2⟩⟩
      have : IsEmpty (Set.range (connectedComponent : U → Set U)) := ⟨fun ⟨_, ⟨x, _⟩⟩ => IsEmpty.false x⟩
      exact ⟨finite_of_isEmpty, by rw [nat_card_eq_zero_of_isEmpty]; omega⟩
    · push Not at hUempty
      obtain ⟨t₀, ht₀⟩ := hUempty
      have hδ_ne : δ ≠ 0 := fun h0 => by have := ht₀.1; rw [h0, Polynomial.eval_zero] at this; linarith
      by_cases hn0 : n_poly = 0
      · -- α^2 = δ * β^2 identically, so on δ > 0: α + sgn*β*√δ ≠ 0 ↔ sgn * α * β > 0
        have hαβ_pos_iff : ∀ t : ℝ, 0 < δ.eval t →
            (α.eval t + sgn * (β.eval t * Real.sqrt (δ.eval t)) ≠ 0 ↔ 0 < sgn * α.eval t * β.eval t) := by
          intro t hδt
          have hsq : (α.eval t) ^ 2 = (β.eval t * Real.sqrt (δ.eval t)) ^ 2 := by
            have h0 : n_poly.eval t = 0 := by rw [hn0, Polynomial.eval_zero]
            simp only [n_poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul] at h0
            rw [mul_pow, Real.sq_sqrt (le_of_lt hδt)]
            linarith
          exact sheet_sign_iff hsgn hδt hsq
        have hq_ne : δ * α * β ≠ 0 := by
          intro h0
          have ht0_pos := (hαβ_pos_iff t₀ ht₀.1).mp ht₀.2
          have heval0 : (δ * α * β).eval t₀ = 0 := by rw [h0, Polynomial.eval_zero]
          simp only [Polynomial.eval_mul] at heval0
          have hδ0 : δ.eval t₀ ≠ 0 := ne_of_gt ht₀.1
          have hαβ0 : α.eval t₀ * β.eval t₀ = 0 := by
            rcases mul_eq_zero.mp heval0 with h | h
            · rcases mul_eq_zero.mp h with h' | h'
              · exact absurd h' hδ0
              · rw [h', zero_mul]
            · rw [h, mul_zero]
          have : sgn * α.eval t₀ * β.eval t₀ = sgn * (α.eval t₀ * β.eval t₀) := by ring
          rw [this, hαβ0, mul_zero] at ht0_pos
          linarith
        have hq_deg : (δ * α * β).natDegree ≤ 2 * D + 2 :=
          le_trans Polynomial.natDegree_mul_le (by
            have h1 := Polynomial.natDegree_mul_le (p := δ) (q := α)
            omega)
        obtain ⟨hF, hC⟩ := hopen_1d U hUopen (δ * α * β) hq_ne (by
          intro u huU v hcomp
          have hpos_stay : ∀ (f : Polynomial ℝ), (∀ z : RealComplement (δ * α * β), f.eval z.1 ≠ 0) →
              0 < f.eval u.1 → 0 < f.eval v.1 := by
            intro f hfne hfpos
            have hf_cont : Continuous (fun z : RealComplement (δ * α * β) => f.eval z.1) :=
              f.continuous.comp continuous_subtype_val
            have hv_mem : v ∈ connectedComponent u := by rw [← hcomp]; exact mem_connectedComponent
            have himg := (isPreconnected_connectedComponent (x := u)).image _ hf_cont.continuousOn
            rcases lt_trichotomy (f.eval v.1) 0 with hneg | h0 | hpos
            · exfalso
              have h0_mem : (0 : ℝ) ∈ (fun z : RealComplement (δ * α * β) => f.eval z.1) '' connectedComponent u :=
                himg.Icc_subset ⟨v, hv_mem, rfl⟩ ⟨u, mem_connectedComponent, rfl⟩ ⟨le_of_lt hneg, le_of_lt hfpos⟩
              rcases h0_mem with ⟨z, _, hz0⟩
              exact hfne z hz0
            · exact absurd h0 (hfne v)
            · exact hpos
          have hδv : 0 < δ.eval v.1 := hpos_stay δ (fun z h0 => z.2 (by simp [h0])) huU.1
          have hsgn_f : 0 < (Polynomial.C sgn * α * β).eval v.1 := by
            refine hpos_stay (Polynomial.C sgn * α * β) ?_ ?_
            · intro z h0
              apply z.2
              simp only [Polynomial.eval_mul, Polynomial.eval_C] at h0 ⊢
              have hsgn0 : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
              rcases mul_eq_zero.mp h0 with h | h
              · rcases mul_eq_zero.mp h with h' | h'
                · exact absurd h' hsgn0
                · simp [h']
              · simp [h]
            · simp only [Polynomial.eval_mul, Polynomial.eval_C]
              exact (hαβ_pos_iff u.1 huU.1).mp huU.2
          refine ⟨hδv, (hαβ_pos_iff v.1 hδv).mpr ?_⟩
          simpa [Polynomial.eval_mul, Polynomial.eval_C] using hsgn_f)
        exact ⟨hF, by omega⟩
      · -- n_poly ≠ 0: use q = δ * n_poly
        have hq_ne : δ * n_poly ≠ 0 := mul_ne_zero hδ_ne hn0
        have hq_deg : (δ * n_poly).natDegree ≤ 2 * D + 4 :=
          le_trans Polynomial.natDegree_mul_le (by omega)
        obtain ⟨hF, hC⟩ := hopen_1d U hUopen (δ * n_poly) hq_ne (by
          intro u huU v hcomp
          have hδ_stay : ∀ z : RealComplement (δ * n_poly), z ∈ connectedComponent u → 0 < δ.eval z.1 := by
            intro z hz
            have hf_cont : Continuous (fun w : RealComplement (δ * n_poly) => δ.eval w.1) :=
              δ.continuous.comp continuous_subtype_val
            have himg := (isPreconnected_connectedComponent (x := u)).image _ hf_cont.continuousOn
            have hne : ∀ w : RealComplement (δ * n_poly), δ.eval w.1 ≠ 0 :=
              fun w h0 => w.2 (by simp [h0])
            rcases lt_trichotomy (δ.eval z.1) 0 with hneg | h0 | hpos
            · exfalso
              rcases himg.Icc_subset ⟨z, hz, rfl⟩ ⟨u, mem_connectedComponent, rfl⟩ ⟨le_of_lt hneg, le_of_lt huU.1⟩ with ⟨w, _, hw0⟩
              exact hne w hw0
            · exact absurd h0 (hne z)
            · exact hpos
          have hv_mem : v ∈ connectedComponent u := by rw [← hcomp]; exact mem_connectedComponent
          have hδv : 0 < δ.eval v.1 := hδ_stay v hv_mem
          refine ⟨hδv, ?_⟩
          intro h0
          apply v.2
          simp only [Polynomial.eval_mul, n_poly, Polynomial.eval_sub, Polynomial.eval_pow]
          have hsq : (α.eval v.1) ^ 2 - δ.eval v.1 * (β.eval v.1) ^ 2 = 0 := by
            have hα_eq : α.eval v.1 = -(sgn * (β.eval v.1 * Real.sqrt (δ.eval v.1))) := by linarith
            rw [hα_eq, neg_sq, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hδv)]
            rcases hsgn with rfl | rfl <;> ring
          rw [hsq, mul_zero])
        exact ⟨hF, by omega⟩
  obtain ⟨hFWp', hCWp'⟩ := hsheet_1d 1 (Or.inl rfl)
  obtain ⟨hFWm', hCWm'⟩ := hsheet_1d (-1) (Or.inr rfl)
  obtain ⟨hFWp, hCWp0⟩ := component_card_le_of_continuous_retract
    (fun (x : Wp) => (⟨x.1, x.2.1, by simpa [one_mul] using x.2.2⟩ : {t : ℝ // 0 < δ.eval t ∧ α.eval t + 1 * (β.eval t * Real.sqrt (δ.eval t)) ≠ 0}))
    (fun x => (⟨x.1, x.2.1, by simpa [one_mul] using x.2.2⟩ : Wp))
    (continuous_subtype_val.subtype_mk _) (continuous_subtype_val.subtype_mk _) (fun _ => rfl) hFWp'
  have hCWp : Nat.card (Set.range (connectedComponent : Wp → Set Wp)) ≤ 2 * D + 5 := le_trans hCWp0 hCWp'
  obtain ⟨hFWm, hCWm0⟩ := component_card_le_of_continuous_retract
    (fun (x : Wm) => (⟨x.1, x.2.1, by simpa [neg_one_mul, sub_eq_add_neg] using x.2.2⟩ : {t : ℝ // 0 < δ.eval t ∧ α.eval t + (-1) * (β.eval t * Real.sqrt (δ.eval t)) ≠ 0}))
    (fun x => (⟨x.1, x.2.1, by simpa [neg_one_mul, sub_eq_add_neg] using x.2.2⟩ : Wm))
    (continuous_subtype_val.subtype_mk _) (continuous_subtype_val.subtype_mk _) (fun _ => rfl) hFWm'
  have hCWm : Nat.card (Set.range (connectedComponent : Wm → Set Wm)) ≤ 2 * D + 5 := le_trans hCWm0 hCWm'
  obtain ⟨hFW, hCW⟩ := component_card_le_of_three_cover ι0 ιp ιm hι0_cont hιp_cont hιm_cont hcovW hW0.1 hFWp hFWm
  obtain ⟨hFY, hCY⟩ := component_card_le_of_continuous_retract φ₁ ψ₁ hφ₁_cont hψ₁_cont hinv₁ hFW
  refine ⟨hFY, ?_⟩
  have hDsq : D ≤ D ^ 2 := by nlinarith
  omega

lemma planar_conic_complement_bound
    {C₁ : ℝ} (hC₁pos : 0 < C₁)
    (hPlanar : ∀ (D : ℕ), 1 ≤ D → ∀ (q : MvPolynomial (Fin 2) ℝ),
      q ≠ 0 → q.totalDegree ≤ D →
      Finite (ComponentSet2D q) ∧ (Nat.card (ComponentSet2D q) : ℝ) ≤ C₁ * (D : ℝ) ^ 2)
    {D : ℕ} (hD : 1 ≤ D)
    (Δ A : MvPolynomial (Fin 2) ℝ) (hΔdeg : Δ.totalDegree ≤ 2) (hAdeg : A.totalDegree ≤ D) :
    Finite (Set.range (connectedComponent :
      {u : Fin 2 → ℝ // MvPolynomial.eval u Δ = 0 ∧ MvPolynomial.eval u A ≠ 0} →
      Set {u : Fin 2 → ℝ // MvPolynomial.eval u Δ = 0 ∧ MvPolynomial.eval u A ≠ 0})) ∧
    (Nat.card (Set.range (connectedComponent :
      {u : Fin 2 → ℝ // MvPolynomial.eval u Δ = 0 ∧ MvPolynomial.eval u A ≠ 0} →
      Set {u : Fin 2 → ℝ // MvPolynomial.eval u Δ = 0 ∧ MvPolynomial.eval u A ≠ 0})) : ℝ) ≤
      (C₁ + 20) * (D : ℝ) ^ 2 := by
  classical
  let S := {u : Fin 2 → ℝ // MvPolynomial.eval u Δ = 0 ∧ MvPolynomial.eval u A ≠ 0}
  by_cases hA0 : A = 0
  · have : IsEmpty S := ⟨fun ⟨u, _, hA⟩ => hA (by rw [hA0, map_zero])⟩
    have : IsEmpty (Set.range (connectedComponent : S → Set S)) :=
      ⟨fun ⟨_, ⟨x, _⟩⟩ => IsEmpty.false x⟩
    refine ⟨finite_of_isEmpty, ?_⟩
    rw [nat_card_eq_zero_of_isEmpty, Nat.cast_zero]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  · by_cases hΔ0 : Δ = 0
    · let φ : S → PlanarComplement A := fun ⟨u, _, huA⟩ => ⟨u, huA⟩
      let ψ : PlanarComplement A → S := fun ⟨u, huA⟩ => ⟨u, by rw [hΔ0, map_zero], huA⟩
      have hφ : Continuous φ := continuous_subtype_val.subtype_mk _
      have hψ : Continuous ψ := continuous_subtype_val.subtype_mk _
      obtain ⟨hFin2D, hCard2D⟩ := hPlanar D hD A hA0 hAdeg
      obtain ⟨hFin, hLe⟩ := component_card_le_of_continuous_retract φ ψ hφ hψ (fun _ => rfl) hFin2D
      refine ⟨hFin, le_trans (Nat.cast_le.mpr hLe) (le_trans hCard2D ?_)⟩
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    · -- Δ ≠ 0 and deg Δ ≤ 2: lift to a 2D conic or line or empty
      -- Write Δ explicitly over the 6 monomials of degree ≤ 2 in Fin 2
      let s0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
      let s1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
      let s00 : Fin 2 →₀ ℕ := Finsupp.single 0 2
      let s01 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
      let s11 : Fin 2 →₀ ℕ := Finsupp.single 1 2
      let M2 : Finset (Fin 2 →₀ ℕ) := {0, s0, s1, s00, s01, s11}
      have hsupp_sub : Δ.support ⊆ M2 := by
        intro d hd
        have hle : d.sum (fun _ e => e) ≤ 2 :=
          le_trans (Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hd) hΔdeg
        have hsum : d.sum (fun _ e => e) = d 0 + d 1 := by
          rw [Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]
        have h2 : d 0 + d 1 ≤ 2 := by omega
        have hcases : d = 0 ∨ d = s0 ∨ d = s1 ∨ d = s00 ∨ d = s01 ∨ d = s11 := by
          have hd0 : d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 := by omega
          have hd1 : d 1 = 0 ∨ d 1 = 1 ∨ d 1 = 2 := by omega
          rcases hd0 with h0 | h0 | h0 <;> rcases hd1 with h1 | h1 | h1
          · left; ext i; fin_cases i <;> simp [h0, h1]
          · right; right; left; ext i; fin_cases i <;> simp [s1, h0, h1]
          · right; right; right; right; right; ext i; fin_cases i <;> simp [s11, h0, h1]
          · right; left; ext i; fin_cases i <;> simp [s0, h0, h1]
          · right; right; right; right; left; ext i; fin_cases i <;> simp [s01, h0, h1]
          · omega
          · right; right; right; left; ext i; fin_cases i <;> simp [s00, h0, h1]
          · omega
          · omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [M2]
      have hΔ_eval : ∀ u : Fin 2 → ℝ,
          MvPolynomial.eval u Δ =
            Δ.coeff s11 * (u 1) ^ 2 +
            (Δ.coeff s01 * u 0 + Δ.coeff s1) * u 1 +
            (Δ.coeff s00 * (u 0) ^ 2 + Δ.coeff s0 * u 0 + Δ.coeff 0) := by
        intro u
        have hsum : Δ = ∑ d ∈ M2, MvPolynomial.monomial d (Δ.coeff d) := by
          conv_lhs => rw [Δ.as_sum]
          refine Finset.sum_subset hsupp_sub ?_
          intro d _ hnot
          have h0 : Δ.coeff d = 0 := by
            by_contra hne
            exact hnot (MvPolynomial.mem_support_iff.mpr hne)
          rw [h0, map_zero]
        conv_lhs => rw [hsum, map_sum]
        have hdistinct : ({0, s0, s1, s00, s01, s11} : Finset (Fin 2 →₀ ℕ)).sum
            (fun d => MvPolynomial.eval u (MvPolynomial.monomial d (Δ.coeff d))) =
            Δ.coeff 0 + Δ.coeff s0 * u 0 + Δ.coeff s1 * u 1 +
            Δ.coeff s00 * (u 0) ^ 2 + Δ.coeff s01 * (u 0 * u 1) + Δ.coeff s11 * (u 1) ^ 2 := by
          have hne_0_s0 : (0 : Fin 2 →₀ ℕ) ≠ s0 := by intro h; have := congrArg (fun f => f 0) h; simp [s0] at this
          have hne_0_s1 : (0 : Fin 2 →₀ ℕ) ≠ s1 := by intro h; have := congrArg (fun f => f 1) h; simp [s1] at this
          have hne_0_s00 : (0 : Fin 2 →₀ ℕ) ≠ s00 := by intro h; have := congrArg (fun f => f 0) h; simp [s00] at this
          have hne_0_s01 : (0 : Fin 2 →₀ ℕ) ≠ s01 := by intro h; have := congrArg (fun f => f 0) h; simp [s01] at this
          have hne_0_s11 : (0 : Fin 2 →₀ ℕ) ≠ s11 := by intro h; have := congrArg (fun f => f 1) h; simp [s11] at this
          have hne_s0_s1 : s0 ≠ s1 := by intro h; have := congrArg (fun f => f 0) h; simp [s0, s1] at this
          have hne_s0_s00 : s0 ≠ s00 := by intro h; have := congrArg (fun f => f 0) h; simp [s0, s00] at this
          have hne_s0_s01 : s0 ≠ s01 := by intro h; have := congrArg (fun f => f 1) h; simp [s0, s01] at this
          have hne_s0_s11 : s0 ≠ s11 := by intro h; have := congrArg (fun f => f 0) h; simp [s0, s11] at this
          have hne_s1_s00 : s1 ≠ s00 := by intro h; have := congrArg (fun f => f 0) h; simp [s1, s00] at this
          have hne_s1_s01 : s1 ≠ s01 := by intro h; have := congrArg (fun f => f 0) h; simp [s1, s01] at this
          have hne_s1_s11 : s1 ≠ s11 := by intro h; have := congrArg (fun f => f 1) h; simp [s1, s11] at this
          have hne_s00_s01 : s00 ≠ s01 := by intro h; have := congrArg (fun f => f 0) h; simp [s00, s01] at this
          have hne_s00_s11 : s00 ≠ s11 := by intro h; have := congrArg (fun f => f 0) h; simp [s00, s11] at this
          have hne_s01_s11 : s01 ≠ s11 := by intro h; have := congrArg (fun f => f 0) h; simp [s01, s11] at this
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
            hne_0_s0, hne_0_s1, hne_0_s00, hne_0_s01, hne_0_s11,
            hne_s0_s1, hne_s0_s00, hne_s0_s01, hne_s0_s11,
            hne_s1_s00, hne_s1_s01, hne_s1_s11,
            hne_s00_s01, hne_s00_s11, hne_s01_s11, or_self, not_false_eq_true]
          simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_two, s0, s1, s00, s01, s11, Finsupp.coe_zero, Pi.zero_apply,
            Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
          norm_num
          ring
        change ({0, s0, s1, s00, s01, s11} : Finset (Fin 2 →₀ ℕ)).sum
          (fun d => MvPolynomial.eval u (MvPolynomial.monomial d (Δ.coeff d))) = _
        rw [hdistinct]
        ring
      have hquad_with_a := conic_complement_with_a D hD
      -- Now case split on coefficients of Δ
      by_cases hc11 : Δ.coeff s11 ≠ 0
      · let b₁ : Polynomial ℝ := Polynomial.C (Δ.coeff s01) * Polynomial.X + Polynomial.C (Δ.coeff s1)
        let c₁ : Polynomial ℝ := Polynomial.C (Δ.coeff s00) * Polynomial.X ^ 2 + Polynomial.C (Δ.coeff s0) * Polynomial.X + Polynomial.C (Δ.coeff 0)
        have hb₁ : b₁.natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
        have hc₁ : c₁.natDegree ≤ 2 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · exact le_trans Polynomial.natDegree_mul_le (by simp)
          · exact le_trans Polynomial.natDegree_mul_le (by simp)
        obtain ⟨hF, hC⟩ := hquad_with_a Δ A hΔdeg hAdeg (Δ.coeff s11) b₁ c₁ hc11 hb₁ hc₁ (fun y => by
          rw [hΔ_eval y]; simp [b₁, c₁])
        refine ⟨hF, le_trans (Nat.cast_le.mpr hC) ?_⟩
        push_cast; nlinarith [sq_nonneg (D : ℝ)]
      · push Not at hc11
        by_cases hc00 : Δ.coeff s00 ≠ 0
        · -- Swap coordinates 0 and 1
          let fsw : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i => if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 0
          let Δ₁ := MvPolynomial.aeval fsw Δ
          let A₁ := MvPolynomial.aeval fsw A
          have hdeg_sw : ∀ P : MvPolynomial (Fin 2) ℝ, (MvPolynomial.aeval fsw P).totalDegree ≤ P.totalDegree := by
            intro P
            conv_lhs => rw [P.as_sum, map_sum]
            refine totalDegree_sum_le P.support _ P.totalDegree ?_
            intro d hd
            rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype d _ (fun _ => pow_zero _)]
            change (MvPolynomial.C (P.coeff d) * ∏ i : Fin 2, (fsw i) ^ (d i)).totalDegree ≤ P.totalDegree
            have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff d)) (∏ i : Fin 2, (fsw i) ^ (d i))
            rw [MvPolynomial.totalDegree_C, zero_add] at h1
            have h2 := totalDegree_prod_le Finset.univ (fun i : Fin 2 => (fsw i) ^ (d i))
            have h3 : ∑ i : Fin 2, ((fsw i) ^ (d i)).totalDegree ≤ ∑ i : Fin 2, d i := by
              refine Finset.sum_le_sum ?_; intro i _
              have hfi : (fsw i).totalDegree ≤ 1 := by fin_cases i <;> simp [fsw, MvPolynomial.totalDegree_X]
              calc ((fsw i) ^ (d i)).totalDegree ≤ d i * (fsw i).totalDegree := totalDegree_pow_le _ _
                _ ≤ d i * 1 := Nat.mul_le_mul_left _ hfi
                _ = d i := Nat.mul_one _
            have h4 : ∑ i : Fin 2, d i = d.sum (fun _ e => e) :=
              (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
            have h5 : d.sum (fun _ e => e) ≤ P.totalDegree :=
              Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hd
            omega
          have heval_sw : ∀ (P : MvPolynomial (Fin 2) ℝ) (y : Fin 2 → ℝ),
              MvPolynomial.eval y (MvPolynomial.aeval fsw P) =
                MvPolynomial.eval (fun i : Fin 2 => if i = 0 then y 1 else y 0) P := by
            intro P y
            refine MvPolynomial.induction_on
              (motive := fun Q => MvPolynomial.eval y (MvPolynomial.aeval fsw Q) =
                MvPolynomial.eval (fun i : Fin 2 => if i = 0 then y 1 else y 0) Q) P ?_ ?_ ?_
            · intro r; simp
            · intro p q hp hq; rw [map_add, map_add, map_add, hp, hq]
            · intro p i hp
              rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]
              fin_cases i <;> simp [fsw]
          let b₁ : Polynomial ℝ := Polynomial.C (Δ.coeff s01) * Polynomial.X + Polynomial.C (Δ.coeff s0)
          let c₁ : Polynomial ℝ := Polynomial.C (Δ.coeff s1) * Polynomial.X + Polynomial.C (Δ.coeff 0)
          have hb₁ : b₁.natDegree ≤ 1 :=
            le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
          have hc₁ : c₁.natDegree ≤ 2 :=
            le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
          obtain ⟨hF1, hC1⟩ := hquad_with_a Δ₁ A₁ (le_trans (hdeg_sw Δ) hΔdeg) (le_trans (hdeg_sw A) hAdeg)
            (Δ.coeff s00) b₁ c₁ hc00 hb₁ hc₁ (fun y => by
              rw [heval_sw, hΔ_eval]; simp [b₁, c₁, hc11]; ring)
          let sw : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u i => if i = 0 then u 1 else u 0
          have hsw_inv : ∀ u, sw (sw u) = u := fun u => by funext i; fin_cases i <;> rfl
          let φ : S → {y : Fin 2 → ℝ // MvPolynomial.eval y Δ₁ = 0 ∧ MvPolynomial.eval y A₁ ≠ 0} :=
            fun ⟨u, huΔ, huA⟩ => ⟨sw u,
              by rw [heval_sw, show (fun i => if i = 0 then sw u 1 else sw u 0) = u from hsw_inv u]; exact huΔ,
              by rw [heval_sw, show (fun i => if i = 0 then sw u 1 else sw u 0) = u from hsw_inv u]; exact huA⟩
          let ψ : {y : Fin 2 → ℝ // MvPolynomial.eval y Δ₁ = 0 ∧ MvPolynomial.eval y A₁ ≠ 0} → S :=
            fun ⟨y, hyΔ, hyA⟩ => ⟨sw y, by rw [← heval_sw]; exact hyΔ, by rw [← heval_sw]; exact hyA⟩
          have hsw_cont : Continuous sw := continuous_pi (fun i => by fin_cases i <;> exact continuous_apply _)
          obtain ⟨hF, hC⟩ := component_card_le_of_continuous_retract φ ψ
            ((hsw_cont.comp continuous_subtype_val).subtype_mk _)
            ((hsw_cont.comp continuous_subtype_val).subtype_mk _)
            (fun ⟨u, _, _⟩ => Subtype.ext (hsw_inv u)) hF1
          refine ⟨hF, le_trans (Nat.cast_le.mpr (le_trans hC hC1)) ?_⟩
          push_cast; nlinarith [sq_nonneg (D : ℝ)]
        · push Not at hc00
          by_cases hc01 : Δ.coeff s01 ≠ 0
          · -- Shear: u 0 = y 0 + y 1, u 1 = y 1 (inverse: y 0 = u 0 - u 1, y 1 = u 1)
            let fsh : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
              if i = 0 then MvPolynomial.X 0 + MvPolynomial.X 1 else MvPolynomial.X 1
            let Δ₁ := MvPolynomial.aeval fsh Δ
            let A₁ := MvPolynomial.aeval fsh A
            have hdeg_sh : ∀ P : MvPolynomial (Fin 2) ℝ, (MvPolynomial.aeval fsh P).totalDegree ≤ P.totalDegree := by
              intro P
              conv_lhs => rw [P.as_sum, map_sum]
              refine totalDegree_sum_le P.support _ P.totalDegree ?_
              intro d hd
              rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype d _ (fun _ => pow_zero _)]
              change (MvPolynomial.C (P.coeff d) * ∏ i : Fin 2, (fsh i) ^ (d i)).totalDegree ≤ P.totalDegree
              have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff d)) (∏ i : Fin 2, (fsh i) ^ (d i))
              rw [MvPolynomial.totalDegree_C, zero_add] at h1
              have h2 := totalDegree_prod_le Finset.univ (fun i : Fin 2 => (fsh i) ^ (d i))
              have h3 : ∑ i : Fin 2, ((fsh i) ^ (d i)).totalDegree ≤ ∑ i : Fin 2, d i := by
                refine Finset.sum_le_sum ?_; intro i _
                have hfi : (fsh i).totalDegree ≤ 1 := by
                  fin_cases i
                  · exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_X]))
                  · simp [fsh, MvPolynomial.totalDegree_X]
                calc ((fsh i) ^ (d i)).totalDegree ≤ d i * (fsh i).totalDegree := totalDegree_pow_le _ _
                  _ ≤ d i * 1 := Nat.mul_le_mul_left _ hfi
                  _ = d i := Nat.mul_one _
              have h4 : ∑ i : Fin 2, d i = d.sum (fun _ e => e) :=
                (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
              have h5 : d.sum (fun _ e => e) ≤ P.totalDegree :=
                Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hd
              omega
            have heval_sh : ∀ (P : MvPolynomial (Fin 2) ℝ) (y : Fin 2 → ℝ),
                MvPolynomial.eval y (MvPolynomial.aeval fsh P) =
                  MvPolynomial.eval (fun i : Fin 2 => if i = 0 then y 0 + y 1 else y 1) P := by
              intro P y
              refine MvPolynomial.induction_on
                (motive := fun Q => MvPolynomial.eval y (MvPolynomial.aeval fsh Q) =
                  MvPolynomial.eval (fun i : Fin 2 => if i = 0 then y 0 + y 1 else y 1) Q) P ?_ ?_ ?_
              · intro r; simp
              · intro p q hp hq; rw [map_add, map_add, map_add, hp, hq]
              · intro p i hp
                rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]
                fin_cases i <;> simp [fsh]
            let b₁ : Polynomial ℝ := Polynomial.C (Δ.coeff s01) * Polynomial.X + Polynomial.C (Δ.coeff s0 + Δ.coeff s1)
            let c₁ : Polynomial ℝ := Polynomial.C (Δ.coeff s0) * Polynomial.X + Polynomial.C (Δ.coeff 0)
            have hb₁ : b₁.natDegree ≤ 1 :=
              le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
            have hc₁ : c₁.natDegree ≤ 2 :=
              le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
            obtain ⟨hF1, hC1⟩ := hquad_with_a Δ₁ A₁ (le_trans (hdeg_sh Δ) hΔdeg) (le_trans (hdeg_sh A) hAdeg)
              (Δ.coeff s01) b₁ c₁ hc01 hb₁ hc₁ (fun y => by
                rw [heval_sh, hΔ_eval]; simp [b₁, c₁, hc11, hc00]; ring)
            let sh : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y i => if i = 0 then y 0 + y 1 else y 1
            let shInv : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u i => if i = 0 then u 0 - u 1 else u 1
            have hsh_inv : ∀ u, sh (shInv u) = u := fun u => by funext i; fin_cases i <;> simp [sh, shInv]
            let φ : S → {y : Fin 2 → ℝ // MvPolynomial.eval y Δ₁ = 0 ∧ MvPolynomial.eval y A₁ ≠ 0} :=
              fun ⟨u, huΔ, huA⟩ => ⟨shInv u, by rw [heval_sh, show (fun i => if i = 0 then shInv u 0 + shInv u 1 else shInv u 1) = u from hsh_inv u]; exact huΔ,
                by rw [heval_sh, show (fun i => if i = 0 then shInv u 0 + shInv u 1 else shInv u 1) = u from hsh_inv u]; exact huA⟩
            let ψ : {y : Fin 2 → ℝ // MvPolynomial.eval y Δ₁ = 0 ∧ MvPolynomial.eval y A₁ ≠ 0} → S :=
              fun ⟨y, hyΔ, hyA⟩ => ⟨sh y, by rw [← heval_sh]; exact hyΔ, by rw [← heval_sh]; exact hyA⟩
            have hsh_cont : Continuous sh := continuous_pi (fun i => by
              fin_cases i
              · exact (continuous_apply 0).add (continuous_apply 1)
              · exact continuous_apply 1)
            have hshInv_cont : Continuous shInv := continuous_pi (fun i => by
              fin_cases i
              · exact (continuous_apply 0).sub (continuous_apply 1)
              · exact continuous_apply 1)
            obtain ⟨hF, hC⟩ := component_card_le_of_continuous_retract φ ψ
              ((hshInv_cont.comp continuous_subtype_val).subtype_mk _)
              ((hsh_cont.comp continuous_subtype_val).subtype_mk _)
              (fun ⟨u, _, _⟩ => Subtype.ext (hsh_inv u)) hF1
            refine ⟨hF, le_trans (Nat.cast_le.mpr (le_trans hC hC1)) ?_⟩
            push_cast; nlinarith [sq_nonneg (D : ℝ)]
          · push Not at hc01
            -- Δ is linear or constant! Δ(u) = c0 * u 0 + c1 * u 1 + c
            have hΔ_lin : ∀ u : Fin 2 → ℝ, MvPolynomial.eval u Δ = Δ.coeff s0 * u 0 + Δ.coeff s1 * u 1 + Δ.coeff 0 := by
              intro u; rw [hΔ_eval, hc11, hc00, hc01]; ring
            by_cases hc1 : Δ.coeff s1 ≠ 0
            · -- u 1 = -(c0 * t + c) / c1
              let p1 : Polynomial ℝ :=
                MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 =>
                  if i = 0 then Polynomial.X
                  else Polynomial.C (-Δ.coeff s0 / Δ.coeff s1) * Polynomial.X + Polynomial.C (-Δ.coeff 0 / Δ.coeff s1)) A
              have hp1_eval : ∀ t : ℝ, p1.eval t =
                  MvPolynomial.eval (fun i : Fin 2 => if i = 0 then t else -(Δ.coeff s0 * t + Δ.coeff 0) / Δ.coeff s1) A := by
                intro t
                have h : ∀ P : MvPolynomial (Fin 2) ℝ,
                    (MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 =>
                      if i = 0 then Polynomial.X
                      else Polynomial.C (-Δ.coeff s0 / Δ.coeff s1) * Polynomial.X + Polynomial.C (-Δ.coeff 0 / Δ.coeff s1)) P).eval t =
                    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then t else -(Δ.coeff s0 * t + Δ.coeff 0) / Δ.coeff s1) P := by
                  intro P
                  refine MvPolynomial.induction_on
                    (motive := fun Q => (MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 =>
                      if i = 0 then Polynomial.X
                      else Polynomial.C (-Δ.coeff s0 / Δ.coeff s1) * Polynomial.X + Polynomial.C (-Δ.coeff 0 / Δ.coeff s1)) Q).eval t =
                      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then t else -(Δ.coeff s0 * t + Δ.coeff 0) / Δ.coeff s1) Q) P ?_ ?_ ?_
                  · intro r; simp
                  · intro p q hp hq; simp [hp, hq]
                  · intro p i hp
                    rw [MvPolynomial.eval₂_mul, Polynomial.eval_mul, map_mul, hp, MvPolynomial.eval₂_X, MvPolynomial.eval_X]
                    fin_cases i
                    · simp
                    · congr 1
                      change (Polynomial.C (-Δ.coeff s0 / Δ.coeff s1) * Polynomial.X + Polynomial.C (-Δ.coeff 0 / Δ.coeff s1)).eval t =
                        -(Δ.coeff s0 * t + Δ.coeff 0) / Δ.coeff s1
                      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
                      ring
                exact h A
              have hp1_deg : p1.natDegree ≤ D := by
                have h : ∀ P : MvPolynomial (Fin 2) ℝ,
                    (MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 =>
                      if i = 0 then Polynomial.X
                      else Polynomial.C (-Δ.coeff s0 / Δ.coeff s1) * Polynomial.X + Polynomial.C (-Δ.coeff 0 / Δ.coeff s1)) P).natDegree ≤ P.totalDegree := by
                  intro P
                  conv_lhs => rw [P.as_sum, MvPolynomial.eval₂_sum]
                  refine natDegree_sum_le_of_forall P.support _ P.totalDegree (fun d hd => ?_)
                  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype d _ (fun _ => pow_zero _), Fin.prod_univ_two]
                  have hlin : (Polynomial.C (-Δ.coeff s0 / Δ.coeff s1) * Polynomial.X + Polynomial.C (-Δ.coeff 0 / Δ.coeff s1)).natDegree ≤ 1 :=
                    le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
                  have hX : ((Polynomial.X : Polynomial ℝ) ^ (d 0)).natDegree ≤ d 0 := by simp
                  have hL : ((Polynomial.C (-Δ.coeff s0 / Δ.coeff s1) * Polynomial.X + Polynomial.C (-Δ.coeff 0 / Δ.coeff s1)) ^ (d 1)).natDegree ≤ d 1 := by
                    calc _ ≤ d 1 * _ := Polynomial.natDegree_pow_le
                      _ ≤ d 1 * 1 := Nat.mul_le_mul_left _ hlin
                      _ = d 1 := Nat.mul_one _
                  have hsum : d 0 + d 1 ≤ P.totalDegree := by
                    have hle : d.sum (fun _ e => e) ≤ P.totalDegree :=
                      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hd
                    rw [Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two] at hle
                    exact hle
                  simp only [ite_true, ite_false, show (1 : Fin 2) ≠ 0 from by decide]
                  have hmul : (Polynomial.C (P.coeff d) * ((Polynomial.X : Polynomial ℝ) ^ d 0 * (Polynomial.C (-Δ.coeff s0 / Δ.coeff s1) * Polynomial.X + Polynomial.C (-Δ.coeff 0 / Δ.coeff s1)) ^ d 1)).natDegree ≤ d 0 + d 1 := by
                    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hX hL))
                  omega
                exact le_trans (h A) hAdeg
              by_cases hp10 : p1 = 0
              · have : IsEmpty S := ⟨fun ⟨u, huΔ, huA⟩ => by
                  have hu1 : u 1 = -(Δ.coeff s0 * u 0 + Δ.coeff 0) / Δ.coeff s1 := by
                    rw [hΔ_lin] at huΔ; field_simp [hc1]; linarith
                  have hueq : (fun i : Fin 2 => if i = 0 then u 0 else -(Δ.coeff s0 * u 0 + Δ.coeff 0) / Δ.coeff s1) = u := by
                    funext i; fin_cases i
                    · rfl
                    · exact hu1.symm
                  have h0 : p1.eval (u 0) = 0 := by rw [hp10, Polynomial.eval_zero]
                  rw [hp1_eval, hueq] at h0
                  exact huA h0⟩
                have : IsEmpty (Set.range (connectedComponent : S → Set S)) := ⟨fun ⟨_, ⟨x, _⟩⟩ => IsEmpty.false x⟩
                exact ⟨finite_of_isEmpty, by rw [nat_card_eq_zero_of_isEmpty, Nat.cast_zero]; exact mul_nonneg (by linarith) (sq_nonneg _)⟩
              · obtain ⟨hF1, hC1⟩ := component_card_1D_le p1 hp10
                let φ : S → RealComplement p1 := fun ⟨u, huΔ, huA⟩ =>
                  ⟨u 0, by
                    rw [hp1_eval]
                    have hu1 : u 1 = -(Δ.coeff s0 * u 0 + Δ.coeff 0) / Δ.coeff s1 := by
                      rw [hΔ_lin] at huΔ; field_simp [hc1]; linarith
                    have hueq : (fun i : Fin 2 => if i = 0 then u 0 else -(Δ.coeff s0 * u 0 + Δ.coeff 0) / Δ.coeff s1) = u := by
                      funext i; fin_cases i
                      · rfl
                      · exact hu1.symm
                    rw [hueq]; exact huA⟩
                let ψ : RealComplement p1 → S := fun ⟨t, ht⟩ =>
                  ⟨fun i : Fin 2 => if i = 0 then t else -(Δ.coeff s0 * t + Δ.coeff 0) / Δ.coeff s1, by
                    constructor
                    · rw [hΔ_lin]; simp only [ite_true, ite_false, show (1 : Fin 2) ≠ 0 from by decide]; field_simp [hc1]; ring
                    · rw [← hp1_eval]; exact ht⟩
                have hφ : Continuous φ := ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
                have hψ : Continuous ψ := (continuous_pi (fun i => by
                  fin_cases i
                  · exact continuous_subtype_val
                  · exact ((continuous_const.mul continuous_subtype_val).add continuous_const).neg.div_const _)).subtype_mk _
                have hinv : ∀ u : S, ψ (φ u) = u := fun ⟨u, huΔ, _⟩ => by
                  apply Subtype.ext; funext i; fin_cases i
                  · rfl
                  · change -(Δ.coeff s0 * u 0 + Δ.coeff 0) / Δ.coeff s1 = u 1
                    rw [hΔ_lin] at huΔ; field_simp [hc1]; linarith
                obtain ⟨hF, hC⟩ := component_card_le_of_continuous_retract φ ψ hφ hψ hinv hF1
                refine ⟨hF, le_trans (Nat.cast_le.mpr (le_trans hC (le_trans hC1 (by omega : p1.natDegree + 1 ≤ D + 1)))) ?_⟩
                have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
                push_cast; nlinarith
            · push Not at hc1
              by_cases hc0 : Δ.coeff s0 ≠ 0
              · -- u 0 = -c / c0, u 1 = t
                let p1 : Polynomial ℝ :=
                  MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 =>
                    if i = 0 then Polynomial.C (-Δ.coeff 0 / Δ.coeff s0) else Polynomial.X) A
                have hp1_eval : ∀ t : ℝ, p1.eval t =
                    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then -Δ.coeff 0 / Δ.coeff s0 else t) A := by
                  intro t
                  have h : ∀ P : MvPolynomial (Fin 2) ℝ,
                      (MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 =>
                        if i = 0 then Polynomial.C (-Δ.coeff 0 / Δ.coeff s0) else Polynomial.X) P).eval t =
                      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then -Δ.coeff 0 / Δ.coeff s0 else t) P := by
                    intro P
                    refine MvPolynomial.induction_on
                      (motive := fun Q => (MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 =>
                        if i = 0 then Polynomial.C (-Δ.coeff 0 / Δ.coeff s0) else Polynomial.X) Q).eval t =
                        MvPolynomial.eval (fun i : Fin 2 => if i = 0 then -Δ.coeff 0 / Δ.coeff s0 else t) Q) P ?_ ?_ ?_
                    · intro r; simp
                    · intro p q hp hq; simp [hp, hq]
                    · intro p i hp
                      rw [MvPolynomial.eval₂_mul, Polynomial.eval_mul, map_mul, hp, MvPolynomial.eval₂_X, MvPolynomial.eval_X]
                      fin_cases i <;> simp
                  exact h A
                have hp1_deg : p1.natDegree ≤ D := by
                  have h : ∀ P : MvPolynomial (Fin 2) ℝ,
                      (MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 =>
                        if i = 0 then Polynomial.C (-Δ.coeff 0 / Δ.coeff s0) else Polynomial.X) P).natDegree ≤ P.totalDegree := by
                    intro P
                    conv_lhs => rw [P.as_sum, MvPolynomial.eval₂_sum]
                    refine natDegree_sum_le_of_forall P.support _ P.totalDegree (fun d hd => ?_)
                    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype d _ (fun _ => pow_zero _), Fin.prod_univ_two]
                    simp only [ite_true, ite_false, show (1 : Fin 2) ≠ 0 from by decide, ← map_pow]
                    have hX : ((Polynomial.X : Polynomial ℝ) ^ (d 1)).natDegree ≤ d 1 := by simp
                    have hsum : d 0 + d 1 ≤ P.totalDegree := by
                      have hle : d.sum (fun _ e => e) ≤ P.totalDegree :=
                        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hd
                      rw [Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two] at hle
                      exact hle
                    have hmul : (Polynomial.C (P.coeff d) * (Polynomial.C ((-Δ.coeff 0 / Δ.coeff s0) ^ d 0) * (Polynomial.X : Polynomial ℝ) ^ d 1)).natDegree ≤ d 1 := by
                      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_C_mul_le _ _) hX)
                    omega
                  exact le_trans (h A) hAdeg
                by_cases hp10 : p1 = 0
                · have : IsEmpty S := ⟨fun ⟨u, huΔ, huA⟩ => by
                    have hu0 : u 0 = -Δ.coeff 0 / Δ.coeff s0 := by
                      rw [hΔ_lin, hc1, zero_mul, add_zero] at huΔ; field_simp [hc0]; linarith
                    have hueq : (fun i : Fin 2 => if i = 0 then -Δ.coeff 0 / Δ.coeff s0 else u 1) = u := by
                      funext i; fin_cases i
                      · exact hu0.symm
                      · rfl
                    have h0 : p1.eval (u 1) = 0 := by rw [hp10, Polynomial.eval_zero]
                    rw [hp1_eval, hueq] at h0
                    exact huA h0⟩
                  have : IsEmpty (Set.range (connectedComponent : S → Set S)) := ⟨fun ⟨_, ⟨x, _⟩⟩ => IsEmpty.false x⟩
                  exact ⟨finite_of_isEmpty, by rw [nat_card_eq_zero_of_isEmpty, Nat.cast_zero]; exact mul_nonneg (by linarith) (sq_nonneg _)⟩
                · obtain ⟨hF1, hC1⟩ := component_card_1D_le p1 hp10
                  let φ : S → RealComplement p1 := fun ⟨u, huΔ, huA⟩ =>
                    ⟨u 1, by
                      rw [hp1_eval]
                      have hu0 : u 0 = -Δ.coeff 0 / Δ.coeff s0 := by
                        rw [hΔ_lin, hc1, zero_mul, add_zero] at huΔ; field_simp [hc0]; linarith
                      have hueq : (fun i : Fin 2 => if i = 0 then -Δ.coeff 0 / Δ.coeff s0 else u 1) = u := by
                        funext i; fin_cases i
                        · exact hu0.symm
                        · rfl
                      rw [hueq]; exact huA⟩
                  let ψ : RealComplement p1 → S := fun ⟨t, ht⟩ =>
                    ⟨fun i : Fin 2 => if i = 0 then -Δ.coeff 0 / Δ.coeff s0 else t, by
                      constructor
                      · rw [hΔ_lin, hc1]
                        change Δ.coeff s0 * (-Δ.coeff 0 / Δ.coeff s0) + 0 * t + Δ.coeff 0 = 0
                        field_simp [hc0]; ring
                      · rw [← hp1_eval]; exact ht⟩
                  have hφ : Continuous φ := ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _
                  have hψ : Continuous ψ := (continuous_pi (fun i => by
                    fin_cases i
                    · exact continuous_const
                    · exact continuous_subtype_val)).subtype_mk _
                  have hinv : ∀ u : S, ψ (φ u) = u := fun ⟨u, huΔ, _⟩ => by
                    apply Subtype.ext; funext i; fin_cases i
                    · change -Δ.coeff 0 / Δ.coeff s0 = u 0
                      rw [hΔ_lin, hc1, zero_mul, add_zero] at huΔ; field_simp [hc0]; linarith
                    · rfl
                  obtain ⟨hF, hC⟩ := component_card_le_of_continuous_retract φ ψ hφ hψ hinv hF1
                  refine ⟨hF, le_trans (Nat.cast_le.mpr (le_trans hC (le_trans hC1 (by omega : p1.natDegree + 1 ≤ D + 1)))) ?_⟩
                  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
                  push_cast; nlinarith
              · push Not at hc0
                -- Δ is a nonzero constant
                have hconst_ne : Δ.coeff 0 ≠ 0 := by
                  intro h0; apply hΔ0
                  have hsum : Δ = ∑ d ∈ M2, MvPolynomial.monomial d (Δ.coeff d) := by
                    conv_lhs => rw [Δ.as_sum]
                    refine Finset.sum_subset hsupp_sub ?_
                    intro d _ hnot; have : Δ.coeff d = 0 := by by_contra hne; exact hnot (MvPolynomial.mem_support_iff.mpr hne)
                    rw [this, map_zero]
                  rw [hsum]
                  refine Finset.sum_eq_zero ?_
                  intro d hd
                  simp only [M2, Finset.mem_insert, Finset.mem_singleton] at hd
                  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0, hc0, hc1, hc00, hc01, hc11]
                have : IsEmpty S := ⟨fun ⟨u, huΔ, _⟩ => by
                  rw [hΔ_lin, hc0, hc1] at huΔ; simp at huΔ; exact hconst_ne huΔ⟩
                have : IsEmpty (Set.range (connectedComponent : S → Set S)) := ⟨fun ⟨_, ⟨x, _⟩⟩ => IsEmpty.false x⟩
                exact ⟨finite_of_isEmpty, by rw [nat_card_eq_zero_of_isEmpty, Nat.cast_zero]; exact mul_nonneg (by linarith) (sq_nonneg _)⟩

private lemma proper_quadric_core (C₁ : ℝ) (hC₁pos : 0 < C₁)
    (hC₁ : ∀ (D : ℕ), 1 ≤ D → ∀ (q : MvPolynomial (Fin 2) ℝ),
      q ≠ 0 → q.totalDegree ≤ D →
      Finite (ComponentSet2D q) ∧ (Nat.card (ComponentSet2D q) : ℝ) ≤ C₁ * (D : ℝ) ^ 2)
    (D : ℕ) (hD : 1 ≤ D) :
    ∀ (g₁ Q₁ : MvPolynomial (Fin 3) ℝ),
    Q₁.totalDegree ≤ D →
    ∀ (a : ℝ) (b c : MvPolynomial (Fin 2) ℝ),
      a ≠ 0 → b.totalDegree ≤ 1 → c.totalDegree ≤ 2 →
      (∀ x : Fin 3 → ℝ, MvPolynomial.eval x g₁ =
        a * (x 2) ^ 2 + MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x 0 else x 1) b * x 2 +
        MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x 0 else x 1) c) →
      Finite (ComponentSet g₁ Q₁) ∧ (Nat.card (ComponentSet g₁ Q₁) : ℝ) ≤ (73 * C₁ + 20) * (D : ℝ) ^ 2 := by
  classical
  intro g₁ Q₁ hQ₁deg a b c ha hb hc hg₁
  let Δ : MvPolynomial (Fin 2) ℝ := b ^ 2 - MvPolynomial.C (4 * a) * c
  have hΔ_deg : Δ.totalDegree ≤ 2 := by
    have h1 : (b ^ 2).totalDegree ≤ 2 := by
      calc (b ^ 2).totalDegree ≤ 2 * b.totalDegree := totalDegree_pow_le b 2
        _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hb
        _ = 2 := by ring
    have h2 : (MvPolynomial.C (4 * a) * c).totalDegree ≤ 2 := by
      have h := MvPolynomial.totalDegree_mul (MvPolynomial.C (4 * a)) c
      rw [MvPolynomial.totalDegree_C, zero_add] at h
      omega
    rw [show Δ = b ^ 2 + -(MvPolynomial.C (4 * a) * c) from sub_eq_add_neg _ _]
    have hneg : (-(MvPolynomial.C (4 * a) * c)).totalDegree = (MvPolynomial.C (4 * a) * c).totalDegree := by
      unfold MvPolynomial.totalDegree
      have : (-(MvPolynomial.C (4 * a) * c)).support = (MvPolynomial.C (4 * a) * c).support := by
        ext d; simp [MvPolynomial.mem_support_iff]
      rw [this]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1 (by omega))
  -- Substitute z = (w - b(u)) / (2a) into Q₁
  let b3 : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C (b.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
    MvPolynomial.C (b.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 +
    MvPolynomial.C (b.coeff 0)
  have hb3_eval : ∀ (u : Fin 2 → ℝ) (w : ℝ),
      MvPolynomial.eval (fun i : Fin 3 => match i with | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => w) b3 =
        MvPolynomial.eval u b := by
    intro u w
    have hb_supp : b.support ⊆ ({0, Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)) := by
      intro d hd
      have hle : d.sum (fun _ e => e) ≤ 1 :=
        le_trans (Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hd) hb
      rw [Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two] at hle
      have hcases : d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
        by_cases h0 : d 0 = 1
        · right; left; ext i; fin_cases i <;> simp <;> omega
        · by_cases h1 : d 1 = 1
          · right; right; ext i; fin_cases i <;> simp <;> omega
          · left; ext i; fin_cases i <;> simp <;> omega
      rcases hcases with rfl | rfl | rfl <;> simp
    have hsum : b = ∑ d ∈ ({0, Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)),
        MvPolynomial.monomial d (b.coeff d) := by
      conv_lhs => rw [b.as_sum]
      refine Finset.sum_subset hb_supp ?_
      intro d _ hnot; have : b.coeff d = 0 := by by_contra hne; exact hnot (MvPolynomial.mem_support_iff.mpr hne)
      rw [this, map_zero]
    have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by intro h; have := congrArg (fun f => f 0) h; simp at this
    have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by intro h; have := congrArg (fun f => f 1) h; simp at this
    have h12 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by intro h; have := congrArg (fun f => f 0) h; simp at this
    conv_rhs => rw [hsum, map_sum]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      h01, h02, h12, or_self, not_false_eq_true, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.single_apply, b3, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    norm_num
    ring
  let zSub : MvPolynomial (Fin 3) ℝ := MvPolynomial.C (1 / (2 * a)) * (MvPolynomial.X 2 - b3)
  have hzSub_deg : zSub.totalDegree ≤ 1 := by
    have hb3_deg : b3.totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    have hdiff : (MvPolynomial.X 2 - b3).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      have hneg : (-b3).totalDegree = b3.totalDegree := by
        unfold MvPolynomial.totalDegree
        have : (-b3).support = b3.support := by ext d; simp [MvPolynomial.mem_support_iff]
        rw [this]
      exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp [MvPolynomial.totalDegree_X]) (by omega))
    have h := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / (2 * a))) (MvPolynomial.X 2 - b3)
    rw [MvPolynomial.totalDegree_C, zero_add] at h
    exact le_trans h hdiff
  let fZ : Fin 3 → MvPolynomial (Fin 3) ℝ := fun i =>
    match i with | ⟨0, _⟩ => MvPolynomial.X 0 | ⟨1, _⟩ => MvPolynomial.X 1 | ⟨2, _⟩ => zSub
  have hfZ_deg : ∀ i : Fin 3, (fZ i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [fZ, MvPolynomial.totalDegree_X]
    · simp [fZ, MvPolynomial.totalDegree_X]
    · exact hzSub_deg
  let Q₂ : MvPolynomial (Fin 3) ℝ := MvPolynomial.aeval fZ Q₁
  have hQ₂_deg : Q₂.totalDegree ≤ D := le_trans (totalDegree_aeval_le_of_deg_le_one fZ hfZ_deg Q₁) hQ₁deg
  obtain ⟨A, B, hA_deg, hB_deg, hQ₂_red⟩ := reduce_mod_quad_2D Δ hΔ_deg Q₂
  have hA_degD : A.totalDegree ≤ D := le_trans hA_deg hQ₂_deg
  have hB_degD : B.totalDegree ≤ D := le_trans hB_deg hQ₂_deg
  have hQ₂_eval : ∀ (u : Fin 2 → ℝ) (w : ℝ),
      MvPolynomial.eval (fun i : Fin 3 => match i with | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => w) Q₂ =
        MvPolynomial.eval (fun i : Fin 3 => match i with | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => (w - MvPolynomial.eval u b) / (2 * a)) Q₁ := by
    intro u w
    rw [show MvPolynomial.eval _ Q₂ = MvPolynomial.eval (fun i => MvPolynomial.eval _ (fZ i)) Q₁ from eval_aeval_eq fZ _ Q₁]
    refine congrArg (fun v => MvPolynomial.eval v Q₁) ?_
    funext i; fin_cases i
    · simp [fZ]
    · simp [fZ]
    · simp only [fZ, zSub, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [hb3_eval u w]; ring
  -- Homeomorphism QuadricComplement g₁ Q₁ ≃ₜ W
  let W := {p : (Fin 2 → ℝ) × ℝ // p.2 ^ 2 = MvPolynomial.eval p.1 Δ ∧ MvPolynomial.eval p.1 A + MvPolynomial.eval p.1 B * p.2 ≠ 0}
  let φ : QuadricComplement g₁ Q₁ → W := fun ⟨x, hxg, hxQ⟩ =>
    ⟨(fun j : Fin 2 => if j = 0 then x 0 else x 1, 2 * a * x 2 + MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x 0 else x 1) b), by
      let u : Fin 2 → ℝ := fun j => if j = 0 then x 0 else x 1
      have hw2 : (2 * a * x 2 + MvPolynomial.eval u b) ^ 2 = MvPolynomial.eval u Δ := by
        have h0 := hxg
        rw [hg₁] at h0
        simp only [Δ, map_sub, map_pow, map_mul, MvPolynomial.eval_C]
        linear_combination 4 * a * h0
      refine ⟨hw2, ?_⟩
      rw [← hQ₂_red u _ hw2, hQ₂_eval]
      have hx_eq : (fun i : Fin 3 => match i with | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => (2 * a * x 2 + MvPolynomial.eval u b - MvPolynomial.eval u b) / (2 * a)) = x := by
        funext i; fin_cases i
        · rfl
        · rfl
        · change (2 * a * x 2 + MvPolynomial.eval u b - MvPolynomial.eval u b) / (2 * a) = x 2
          field_simp [ha]; ring
      rw [hx_eq]; exact hxQ⟩
  let ψ : W → QuadricComplement g₁ Q₁ := fun ⟨⟨u, w⟩, hw2, hAB⟩ =>
    ⟨fun i : Fin 3 => match i with | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => (w - MvPolynomial.eval u b) / (2 * a), by
      constructor
      · rw [hg₁]
        have hu_eq : (fun j : Fin 2 => if j = 0 then u 0 else u 1) = u := by funext j; fin_cases j <;> rfl
        change a * ((w - MvPolynomial.eval u b) / (2 * a)) ^ 2 + MvPolynomial.eval (fun j : Fin 2 => if j = 0 then u 0 else u 1) b * ((w - MvPolynomial.eval u b) / (2 * a)) + MvPolynomial.eval (fun j : Fin 2 => if j = 0 then u 0 else u 1) c = 0
        rw [hu_eq]
        simp only [Δ, map_sub, map_pow, map_mul, MvPolynomial.eval_C] at hw2
        field_simp [ha]
        linear_combination hw2
      · rw [← hQ₂_eval, hQ₂_red u w hw2]
        exact hAB⟩
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    have hproj : Continuous (fun z : QuadricComplement g₁ Q₁ => (fun j : Fin 2 => if j = 0 then z.1 0 else z.1 1)) :=
      continuous_pi (fun j => by
        fin_cases j
        · exact (continuous_apply 0).comp continuous_subtype_val
        · exact (continuous_apply 1).comp continuous_subtype_val)
    exact hproj.prodMk ((continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val)).add ((continuous_mvEval b).comp hproj))
  have hψ_cont : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi ?_
    intro i; fin_cases i
    · exact (continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)
    · exact (continuous_apply 1).comp (continuous_fst.comp continuous_subtype_val)
    · exact ((continuous_snd.comp continuous_subtype_val).sub ((continuous_mvEval b).comp (continuous_fst.comp continuous_subtype_val))).div_const (2 * a)
  have hinv : ∀ x : QuadricComplement g₁ Q₁, ψ (φ x) = x := by
    intro ⟨x, hxg, hxQ⟩
    apply Subtype.ext; funext i; fin_cases i
    · rfl
    · rfl
    · change (2 * a * x 2 + MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x 0 else x 1) b -
          MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x 0 else x 1) b) / (2 * a) = x 2
      field_simp [ha]; ring
  -- Cover W by W0 (w = 0), W+ (w > 0), W- (w < 0)
  let W0 := {u : Fin 2 → ℝ // MvPolynomial.eval u Δ = 0 ∧ MvPolynomial.eval u A ≠ 0}
  let Wp := {u : Fin 2 → ℝ // 0 < MvPolynomial.eval u Δ ∧ MvPolynomial.eval u A + MvPolynomial.eval u B * Real.sqrt (MvPolynomial.eval u Δ) ≠ 0}
  let Wm := {u : Fin 2 → ℝ // 0 < MvPolynomial.eval u Δ ∧ MvPolynomial.eval u A - MvPolynomial.eval u B * Real.sqrt (MvPolynomial.eval u Δ) ≠ 0}
  let ι0 : W0 → W := fun ⟨u, hΔu, hAu⟩ => ⟨(u, 0), by simp [hΔu], by simpa using hAu⟩
  let ιp : Wp → W := fun ⟨u, hΔu, hne⟩ =>
    ⟨(u, Real.sqrt (MvPolynomial.eval u Δ)), Real.sq_sqrt (le_of_lt hΔu), hne⟩
  let ιm : Wm → W := fun ⟨u, hΔu, hne⟩ =>
    ⟨(u, -Real.sqrt (MvPolynomial.eval u Δ)), by rw [neg_sq]; exact Real.sq_sqrt (le_of_lt hΔu), by
      simpa [mul_neg, sub_eq_add_neg] using hne⟩
  have hι0_cont : Continuous ι0 := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hιp_cont : Continuous ιp := (continuous_subtype_val.prodMk (Real.continuous_sqrt.comp ((continuous_mvEval Δ).comp continuous_subtype_val))).subtype_mk _
  have hιm_cont : Continuous ιm := (continuous_subtype_val.prodMk (Real.continuous_sqrt.comp ((continuous_mvEval Δ).comp continuous_subtype_val)).neg).subtype_mk _
  have hcovW : ∀ p : W, (∃ u, ι0 u = p) ∨ (∃ u, ιp u = p) ∨ (∃ u, ιm u = p) := by
    intro ⟨⟨u, w⟩, hw2, hne⟩
    rcases lt_trichotomy w 0 with hneg | rfl | hpos
    · right; right
      have hΔpos : 0 < MvPolynomial.eval u Δ := by nlinarith
      have hw_eq : -Real.sqrt (MvPolynomial.eval u Δ) = w := by
        have hsq : Real.sqrt (MvPolynomial.eval u Δ) = -w := by
          rw [← hw2, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
        linarith
      refine ⟨⟨u, hΔpos, ?_⟩, Subtype.ext (Prod.ext rfl hw_eq)⟩
      simpa [sub_eq_add_neg, ← mul_neg, hw_eq] using hne
    · left
      refine ⟨⟨u, by simpa using hw2.symm, by simpa using hne⟩, rfl⟩
    · right; left
      have hΔpos : 0 < MvPolynomial.eval u Δ := by nlinarith
      have hw_eq : Real.sqrt (MvPolynomial.eval u Δ) = w := by
        rw [← hw2, Real.sqrt_sq (le_of_lt hpos)]
      refine ⟨⟨u, hΔpos, ?_⟩, Subtype.ext (Prod.ext rfl hw_eq)⟩
      simpa [hw_eq] using hne
  -- Piece 1: W0 via planar_conic_complement_bound
  obtain ⟨hFW0, hCW0⟩ := planar_conic_complement_bound hC₁pos hC₁ hD Δ A hΔ_deg hA_degD
  -- Pieces 2 & 3: Wp and Wm via open_subspace_component_card_le_planar
  let N : MvPolynomial (Fin 2) ℝ := A ^ 2 - Δ * B ^ 2
  have hN_deg : N.totalDegree ≤ 2 * D + 2 := by
    have h1 : (A ^ 2).totalDegree ≤ 2 * D := by
      calc (A ^ 2).totalDegree ≤ 2 * A.totalDegree := totalDegree_pow_le A 2
        _ ≤ 2 * D := Nat.mul_le_mul_left 2 hA_degD
    have h2 : (Δ * B ^ 2).totalDegree ≤ 2 * D + 2 := by
      have hB2 : (B ^ 2).totalDegree ≤ 2 * D := by
        calc (B ^ 2).totalDegree ≤ 2 * B.totalDegree := totalDegree_pow_le B 2
          _ ≤ 2 * D := Nat.mul_le_mul_left 2 hB_degD
      exact le_trans (MvPolynomial.totalDegree_mul Δ (B ^ 2)) (by omega)
    rw [show N = A ^ 2 + -(Δ * B ^ 2) from sub_eq_add_neg _ _]
    have hneg : (-(Δ * B ^ 2)).totalDegree = (Δ * B ^ 2).totalDegree := by
      unfold MvPolynomial.totalDegree
      have : (-(Δ * B ^ 2)).support = (Δ * B ^ 2).support := by ext d; simp [MvPolynomial.mem_support_iff]
      rw [this]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by omega) (by omega))
  have hsheet_2d : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      Finite (Set.range (connectedComponent :
        {u : Fin 2 → ℝ // 0 < MvPolynomial.eval u Δ ∧ MvPolynomial.eval u A + sgn * (MvPolynomial.eval u B * Real.sqrt (MvPolynomial.eval u Δ)) ≠ 0} →
        Set {u : Fin 2 → ℝ // 0 < MvPolynomial.eval u Δ ∧ MvPolynomial.eval u A + sgn * (MvPolynomial.eval u B * Real.sqrt (MvPolynomial.eval u Δ)) ≠ 0})) ∧
      (Nat.card (Set.range (connectedComponent :
        {u : Fin 2 → ℝ // 0 < MvPolynomial.eval u Δ ∧ MvPolynomial.eval u A + sgn * (MvPolynomial.eval u B * Real.sqrt (MvPolynomial.eval u Δ)) ≠ 0} →
        Set {u : Fin 2 → ℝ // 0 < MvPolynomial.eval u Δ ∧ MvPolynomial.eval u A + sgn * (MvPolynomial.eval u B * Real.sqrt (MvPolynomial.eval u Δ)) ≠ 0})) : ℝ) ≤
        36 * C₁ * (D : ℝ) ^ 2 := by
    intro sgn hsgn
    let U : Set (Fin 2 → ℝ) := {u | 0 < MvPolynomial.eval u Δ ∧ MvPolynomial.eval u A + sgn * (MvPolynomial.eval u B * Real.sqrt (MvPolynomial.eval u Δ)) ≠ 0}
    have hUopen : IsOpen U :=
      (isOpen_lt (continuous_const : Continuous fun _ : Fin 2 → ℝ => (0 : ℝ)) (continuous_mvEval Δ)).inter
        (isOpen_ne_fun ((continuous_mvEval A).add ((continuous_const : Continuous fun _ : Fin 2 → ℝ => sgn).mul ((continuous_mvEval B).mul (Real.continuous_sqrt.comp (continuous_mvEval Δ))))) (continuous_const : Continuous fun _ : Fin 2 → ℝ => (0 : ℝ)))
    by_cases hUempty : ¬ U.Nonempty
    · have : IsEmpty U := ⟨fun x => hUempty ⟨x.1, x.2⟩⟩
      have : IsEmpty (Set.range (connectedComponent : U → Set U)) := ⟨fun ⟨_, ⟨x, _⟩⟩ => IsEmpty.false x⟩
      exact ⟨finite_of_isEmpty, by rw [nat_card_eq_zero_of_isEmpty, Nat.cast_zero]; exact mul_nonneg (by linarith) (sq_nonneg _)⟩
    · push Not at hUempty
      obtain ⟨u₀, hu₀⟩ := hUempty
      have hΔ_ne : Δ ≠ 0 := fun h0 => by have := hu₀.1; rw [h0, map_zero] at this; linarith
      by_cases hN0 : N = 0
      · have hAB_iff : ∀ u : Fin 2 → ℝ, 0 < MvPolynomial.eval u Δ →
            (MvPolynomial.eval u A + sgn * (MvPolynomial.eval u B * Real.sqrt (MvPolynomial.eval u Δ)) ≠ 0 ↔
              0 < sgn * MvPolynomial.eval u A * MvPolynomial.eval u B) := by
          intro u hΔu
          have hsq : (MvPolynomial.eval u A) ^ 2 = (MvPolynomial.eval u B * Real.sqrt (MvPolynomial.eval u Δ)) ^ 2 := by
            have h0 : MvPolynomial.eval u N = 0 := by rw [hN0, map_zero]
            simp only [N, map_sub, map_pow, map_mul] at h0
            rw [mul_pow, Real.sq_sqrt (le_of_lt hΔu)]
            linarith
          exact sheet_sign_iff hsgn hΔu hsq
        have hq_ne : Δ * A * B ≠ 0 := by
          intro h0
          have hu₀_pos := (hAB_iff u₀ hu₀.1).mp hu₀.2
          have heval0 : MvPolynomial.eval u₀ (Δ * A * B) = 0 := by rw [h0, map_zero]
          simp only [map_mul] at heval0
          have hΔ0 : MvPolynomial.eval u₀ Δ ≠ 0 := ne_of_gt hu₀.1
          have hAB0 : MvPolynomial.eval u₀ A * MvPolynomial.eval u₀ B = 0 := by
            rcases mul_eq_zero.mp heval0 with h | h
            · rcases mul_eq_zero.mp h with h' | h'
              · exact absurd h' hΔ0
              · rw [h', zero_mul]
            · rw [h, mul_zero]
          have : sgn * MvPolynomial.eval u₀ A * MvPolynomial.eval u₀ B = sgn * (MvPolynomial.eval u₀ A * MvPolynomial.eval u₀ B) := by ring
          rw [this, hAB0, mul_zero] at hu₀_pos
          linarith
        have hq_deg : (Δ * A * B).totalDegree ≤ 4 * D := by
          have h1 := MvPolynomial.totalDegree_mul (Δ * A) B
          have h2 := MvPolynomial.totalDegree_mul Δ A
          omega
        obtain ⟨hF2D, hC2D⟩ := hC₁ (4 * D) (by omega) (Δ * A * B) hq_ne hq_deg
        obtain ⟨hF, hC⟩ := open_subspace_component_card_le_planar hUopen hq_ne (by
          intro u huU v hcomp
          have hpos_stay : ∀ (f : MvPolynomial (Fin 2) ℝ),
              (∀ z : PlanarComplement (Δ * A * B), MvPolynomial.eval z.1 f ≠ 0) →
              0 < MvPolynomial.eval u.1 f → 0 < MvPolynomial.eval v.1 f := by
            intro f hfne hfpos
            have hf_cont : Continuous (fun z : PlanarComplement (Δ * A * B) => MvPolynomial.eval z.1 f) :=
              (continuous_mvEval f).comp continuous_subtype_val
            have hv_mem : v ∈ connectedComponent u := by rw [← hcomp]; exact mem_connectedComponent
            have himg := (isPreconnected_connectedComponent (x := u)).image _ hf_cont.continuousOn
            rcases lt_trichotomy (MvPolynomial.eval v.1 f) 0 with hneg | h0 | hpos
            · exfalso
              rcases himg.Icc_subset ⟨v, hv_mem, rfl⟩ ⟨u, mem_connectedComponent, rfl⟩ ⟨le_of_lt hneg, le_of_lt hfpos⟩ with ⟨z, _, hz0⟩
              exact hfne z hz0
            · exact absurd h0 (hfne v)
            · exact hpos
          have hΔv : 0 < MvPolynomial.eval v.1 Δ := hpos_stay Δ (fun z h0 => z.2 (by simp [h0])) huU.1
          have hsgn_v : 0 < MvPolynomial.eval v.1 (MvPolynomial.C sgn * A * B) := by
            refine hpos_stay (MvPolynomial.C sgn * A * B) ?_ ?_
            · intro z h0
              apply z.2
              simp only [map_mul, MvPolynomial.eval_C] at h0 ⊢
              have hsgn0 : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
              rcases mul_eq_zero.mp h0 with h | h
              · rcases mul_eq_zero.mp h with h' | h'
                · exact absurd h' hsgn0
                · simp [h']
              · simp [h]
            · simp only [map_mul, MvPolynomial.eval_C]
              exact (hAB_iff u.1 huU.1).mp huU.2
          refine ⟨hΔv, (hAB_iff v.1 hΔv).mpr ?_⟩
          simpa [map_mul, MvPolynomial.eval_C] using hsgn_v) hF2D
        refine ⟨hF, le_trans (Nat.cast_le.mpr hC) (le_trans hC2D ?_)⟩
        push_cast; nlinarith [sq_nonneg (D : ℝ)]
      · have hq_ne : Δ * N ≠ 0 := mul_ne_zero hΔ_ne hN0
        have hq_deg : (Δ * N).totalDegree ≤ 6 * D := by
          have h1 := MvPolynomial.totalDegree_mul Δ N
          omega
        obtain ⟨hF2D, hC2D⟩ := hC₁ (6 * D) (by omega) (Δ * N) hq_ne hq_deg
        obtain ⟨hF, hC⟩ := open_subspace_component_card_le_planar hUopen hq_ne (by
          intro u huU v hcomp
          have hΔ_stay : ∀ z : PlanarComplement (Δ * N), z ∈ connectedComponent u → 0 < MvPolynomial.eval z.1 Δ := by
            intro z hz
            have hf_cont : Continuous (fun w : PlanarComplement (Δ * N) => MvPolynomial.eval w.1 Δ) :=
              (continuous_mvEval Δ).comp continuous_subtype_val
            have himg := (isPreconnected_connectedComponent (x := u)).image _ hf_cont.continuousOn
            have hne : ∀ w : PlanarComplement (Δ * N), MvPolynomial.eval w.1 Δ ≠ 0 :=
              fun w h0 => w.2 (by simp [h0])
            rcases lt_trichotomy (MvPolynomial.eval z.1 Δ) 0 with hneg | h0 | hpos
            · exfalso
              rcases himg.Icc_subset ⟨z, hz, rfl⟩ ⟨u, mem_connectedComponent, rfl⟩ ⟨le_of_lt hneg, le_of_lt huU.1⟩ with ⟨w, _, hw0⟩
              exact hne w hw0
            · exact absurd h0 (hne z)
            · exact hpos
          have hv_mem : v ∈ connectedComponent u := by rw [← hcomp]; exact mem_connectedComponent
          have hΔv : 0 < MvPolynomial.eval v.1 Δ := hΔ_stay v hv_mem
          refine ⟨hΔv, ?_⟩
          intro h0
          apply v.2
          simp only [map_mul, N, map_sub, map_pow]
          have hsq : (MvPolynomial.eval v.1 A) ^ 2 - MvPolynomial.eval v.1 Δ * (MvPolynomial.eval v.1 B) ^ 2 = 0 := by
            have hA_eq : MvPolynomial.eval v.1 A = -(sgn * (MvPolynomial.eval v.1 B * Real.sqrt (MvPolynomial.eval v.1 Δ))) := by linarith
            rw [hA_eq, neg_sq, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hΔv)]
            rcases hsgn with rfl | rfl <;> ring
          rw [hsq, mul_zero]) hF2D
        refine ⟨hF, le_trans (Nat.cast_le.mpr hC) (le_trans hC2D ?_)⟩
        push_cast; nlinarith [sq_nonneg (D : ℝ)]
  obtain ⟨hFWp', hCWp'⟩ := hsheet_2d 1 (Or.inl rfl)
  obtain ⟨hFWm', hCWm'⟩ := hsheet_2d (-1) (Or.inr rfl)
  obtain ⟨hFWp, hCWp0⟩ := component_card_le_of_continuous_retract
    (fun (x : Wp) => (⟨x.1, x.2.1, by simpa [one_mul] using x.2.2⟩ : {u : Fin 2 → ℝ // 0 < MvPolynomial.eval u Δ ∧ MvPolynomial.eval u A + 1 * (MvPolynomial.eval u B * Real.sqrt (MvPolynomial.eval u Δ)) ≠ 0}))
    (fun x => (⟨x.1, x.2.1, by simpa [one_mul] using x.2.2⟩ : Wp))
    (continuous_subtype_val.subtype_mk _) (continuous_subtype_val.subtype_mk _) (fun _ => rfl) hFWp'
  have hCWp : (Nat.card (Set.range (connectedComponent : Wp → Set Wp)) : ℝ) ≤ 36 * C₁ * (D : ℝ) ^ 2 :=
    le_trans (Nat.cast_le.mpr hCWp0) hCWp'
  obtain ⟨hFWm, hCWm0⟩ := component_card_le_of_continuous_retract
    (fun (x : Wm) => (⟨x.1, x.2.1, by simpa [neg_one_mul, sub_eq_add_neg] using x.2.2⟩ : {u : Fin 2 → ℝ // 0 < MvPolynomial.eval u Δ ∧ MvPolynomial.eval u A + (-1) * (MvPolynomial.eval u B * Real.sqrt (MvPolynomial.eval u Δ)) ≠ 0}))
    (fun x => (⟨x.1, x.2.1, by simpa [neg_one_mul, sub_eq_add_neg] using x.2.2⟩ : Wm))
    (continuous_subtype_val.subtype_mk _) (continuous_subtype_val.subtype_mk _) (fun _ => rfl) hFWm'
  have hCWm : (Nat.card (Set.range (connectedComponent : Wm → Set Wm)) : ℝ) ≤ 36 * C₁ * (D : ℝ) ^ 2 :=
    le_trans (Nat.cast_le.mpr hCWm0) hCWm'
  obtain ⟨hFW, hCW⟩ := component_card_le_of_three_cover ι0 ιp ιm hι0_cont hιp_cont hιm_cont hcovW hFW0 hFWp hFWm
  obtain ⟨hFg, hCg⟩ := component_card_le_of_continuous_retract φ ψ hφ_cont hψ_cont hinv hFW
  refine ⟨hFg, ?_⟩
  have hcast : (Nat.card (ComponentSet g₁ Q₁) : ℝ) ≤
      (Nat.card (Set.range (connectedComponent : W0 → Set W0)) : ℝ) +
      (Nat.card (Set.range (connectedComponent : Wp → Set Wp)) : ℝ) +
      (Nat.card (Set.range (connectedComponent : Wm → Set Wm)) : ℝ) := by
    exact_mod_cast le_trans hCg hCW
  linarith

theorem proper_quadric_of_planar
    (hPlanar : PlanarComplementComponentsBound) :
    ProperQuadricComplementComponentsBound := by
  classical
  rcases hPlanar with ⟨C₁, hC₁pos, hC₁⟩
  refine ⟨73 * C₁ + 20, by linarith, ?_⟩
  intro D hD Q g _hQ_ne hQ_deg _hg_ne hg_deg
  -- Step 1: Write g explicitly over the 10 degree ≤ 2 monomials in Fin 3
  let s0 : Fin 3 →₀ ℕ := Finsupp.single 0 1
  let s1 : Fin 3 →₀ ℕ := Finsupp.single 1 1
  let s2 : Fin 3 →₀ ℕ := Finsupp.single 2 1
  let s00 : Fin 3 →₀ ℕ := Finsupp.single 0 2
  let s01 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let s02 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  let s11 : Fin 3 →₀ ℕ := Finsupp.single 1 2
  let s12 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
  let s22 : Fin 3 →₀ ℕ := Finsupp.single 2 2
  let M3 : Finset (Fin 3 →₀ ℕ) := {0, s0, s1, s2, s00, s01, s02, s11, s12, s22}
  have hsupp_sub : g.support ⊆ M3 := by
    intro d hd
    have hle : d.sum (fun _ e => e) ≤ 2 :=
      le_trans (Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum (fun _ e => e)) hd) (le_of_eq hg_deg)
    rw [fin3_finsupp_sum] at hle
    have hcases : d = 0 ∨ d = s0 ∨ d = s1 ∨ d = s2 ∨ d = s00 ∨ d = s01 ∨ d = s02 ∨ d = s11 ∨ d = s12 ∨ d = s22 := by
      have h0 : d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 := by omega
      have h1 : d 1 = 0 ∨ d 1 = 1 ∨ d 1 = 2 := by omega
      have h2 : d 2 = 0 ∨ d 2 = 1 ∨ d 2 = 2 := by omega
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · left; ext i; fin_cases i <;> simp [h0, h1, h2]
      · right; right; right; left; ext i; fin_cases i <;> simp [s2, h0, h1, h2]
      · right; right; right; right; right; right; right; right; right; ext i; fin_cases i <;> simp [s22, h0, h1, h2]
      · right; right; left; ext i; fin_cases i <;> simp [s1, h0, h1, h2]
      · right; right; right; right; right; right; right; right; left; ext i; fin_cases i <;> simp [s12, h0, h1, h2]
      · omega
      · right; right; right; right; right; right; right; left; ext i; fin_cases i <;> simp [s11, h0, h1, h2]
      · omega
      · omega
      · right; left; ext i; fin_cases i <;> simp [s0, h0, h1, h2]
      · right; right; right; right; right; right; left; ext i; fin_cases i <;> simp [s02, h0, h1, h2]
      · omega
      · right; right; right; right; right; left; ext i; fin_cases i <;> simp [s01, h0, h1, h2]
      · omega
      · omega
      · omega
      · omega
      · omega
      · right; right; right; right; left; ext i; fin_cases i <;> simp [s00, h0, h1, h2]
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [M3]
  have hg_eval : ∀ x : Fin 3 → ℝ,
      MvPolynomial.eval x g =
        g.coeff s22 * (x 2) ^ 2 +
        (g.coeff s02 * x 0 + g.coeff s12 * x 1 + g.coeff s2) * x 2 +
        (g.coeff s00 * (x 0) ^ 2 + g.coeff s01 * x 0 * x 1 + g.coeff s11 * (x 1) ^ 2 +
          g.coeff s0 * x 0 + g.coeff s1 * x 1 + g.coeff 0) := by
    intro x
    have hsum : g = ∑ d ∈ M3, MvPolynomial.monomial d (g.coeff d) := by
      conv_lhs => rw [g.as_sum]
      refine Finset.sum_subset hsupp_sub ?_
      intro d _ hnot
      have h0 : g.coeff d = 0 := by by_contra hne; exact hnot (MvPolynomial.mem_support_iff.mpr hne)
      rw [h0, map_zero]
    conv_lhs => rw [hsum, map_sum]
    have hpw : ∀ d ∈ M3, MvPolynomial.eval x (MvPolynomial.monomial d (g.coeff d)) =
        g.coeff d * ((x 0) ^ (d 0) * (x 1) ^ (d 1) * (x 2) ^ (d 2)) := by
      intro d _
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype d _ (fun _ => pow_zero _), Fin.prod_univ_three]
    rw [Finset.sum_congr rfl hpw]
    -- All 10 elements of M3 are pairwise distinct (checked by evaluating at Fin 3)
    have hcard_eq : M3.sum (fun d => g.coeff d * (x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2)) =
        g.coeff 0 + g.coeff s0 * x 0 + g.coeff s1 * x 1 + g.coeff s2 * x 2 +
        g.coeff s00 * (x 0) ^ 2 + g.coeff s01 * (x 0 * x 1) + g.coeff s02 * (x 0 * x 2) +
        g.coeff s11 * (x 1) ^ 2 + g.coeff s12 * (x 1 * x 2) + g.coeff s22 * (x 2) ^ 2 := by
      have hne : ∀ a b : Fin 3 →₀ ℕ, (a 0 ≠ b 0 ∨ a 1 ≠ b 1 ∨ a 2 ≠ b 2) → a ≠ b := by
        intro a b h hEq; subst hEq; rcases h with h | h | h <;> exact h rfl
      have h0_1 : (0 : Fin 3 →₀ ℕ) ≠ s0 := hne _ _ (Or.inl (by simp [s0]))
      have h0_2 : (0 : Fin 3 →₀ ℕ) ≠ s1 := hne _ _ (Or.inr (Or.inl (by simp [s1])))
      have h0_3 : (0 : Fin 3 →₀ ℕ) ≠ s2 := hne _ _ (Or.inr (Or.inr (by simp [s2])))
      have h0_4 : (0 : Fin 3 →₀ ℕ) ≠ s00 := hne _ _ (Or.inl (by simp [s00]))
      have h0_5 : (0 : Fin 3 →₀ ℕ) ≠ s01 := hne _ _ (Or.inl (by simp [s01]))
      have h0_6 : (0 : Fin 3 →₀ ℕ) ≠ s02 := hne _ _ (Or.inl (by simp [s02]))
      have h0_7 : (0 : Fin 3 →₀ ℕ) ≠ s11 := hne _ _ (Or.inr (Or.inl (by simp [s11])))
      have h0_8 : (0 : Fin 3 →₀ ℕ) ≠ s12 := hne _ _ (Or.inr (Or.inl (by simp [s12])))
      have h0_9 : (0 : Fin 3 →₀ ℕ) ≠ s22 := hne _ _ (Or.inr (Or.inr (by simp [s22])))
      have h1_2 : s0 ≠ s1 := hne _ _ (Or.inl (by simp [s0, s1]))
      have h1_3 : s0 ≠ s2 := hne _ _ (Or.inl (by simp [s0, s2]))
      have h1_4 : s0 ≠ s00 := hne _ _ (Or.inl (by simp [s0, s00]))
      have h1_5 : s0 ≠ s01 := hne _ _ (Or.inr (Or.inl (by simp [s0, s01])))
      have h1_6 : s0 ≠ s02 := hne _ _ (Or.inr (Or.inr (by simp [s0, s02])))
      have h1_7 : s0 ≠ s11 := hne _ _ (Or.inl (by simp [s0, s11]))
      have h1_8 : s0 ≠ s12 := hne _ _ (Or.inl (by simp [s0, s12]))
      have h1_9 : s0 ≠ s22 := hne _ _ (Or.inl (by simp [s0, s22]))
      have h2_3 : s1 ≠ s2 := hne _ _ (Or.inr (Or.inl (by simp [s1, s2])))
      have h2_4 : s1 ≠ s00 := hne _ _ (Or.inl (by simp [s1, s00]))
      have h2_5 : s1 ≠ s01 := hne _ _ (Or.inl (by simp [s1, s01]))
      have h2_6 : s1 ≠ s02 := hne _ _ (Or.inl (by simp [s1, s02]))
      have h2_7 : s1 ≠ s11 := hne _ _ (Or.inr (Or.inl (by simp [s1, s11])))
      have h2_8 : s1 ≠ s12 := hne _ _ (Or.inr (Or.inr (by simp [s1, s12])))
      have h2_9 : s1 ≠ s22 := hne _ _ (Or.inr (Or.inl (by simp [s1, s22])))
      have h3_4 : s2 ≠ s00 := hne _ _ (Or.inl (by simp [s2, s00]))
      have h3_5 : s2 ≠ s01 := hne _ _ (Or.inl (by simp [s2, s01]))
      have h3_6 : s2 ≠ s02 := hne _ _ (Or.inl (by simp [s2, s02]))
      have h3_7 : s2 ≠ s11 := hne _ _ (Or.inr (Or.inl (by simp [s2, s11])))
      have h3_8 : s2 ≠ s12 := hne _ _ (Or.inr (Or.inl (by simp [s2, s12])))
      have h3_9 : s2 ≠ s22 := hne _ _ (Or.inr (Or.inr (by simp [s2, s22])))
      have h4_5 : s00 ≠ s01 := hne _ _ (Or.inl (by simp [s00, s01]))
      have h4_6 : s00 ≠ s02 := hne _ _ (Or.inl (by simp [s00, s02]))
      have h4_7 : s00 ≠ s11 := hne _ _ (Or.inl (by simp [s00, s11]))
      have h4_8 : s00 ≠ s12 := hne _ _ (Or.inl (by simp [s00, s12]))
      have h4_9 : s00 ≠ s22 := hne _ _ (Or.inl (by simp [s00, s22]))
      have h5_6 : s01 ≠ s02 := hne _ _ (Or.inr (Or.inl (by simp [s01, s02])))
      have h5_7 : s01 ≠ s11 := hne _ _ (Or.inl (by simp [s01, s11]))
      have h5_8 : s01 ≠ s12 := hne _ _ (Or.inl (by simp [s01, s12]))
      have h5_9 : s01 ≠ s22 := hne _ _ (Or.inl (by simp [s01, s22]))
      have h6_7 : s02 ≠ s11 := hne _ _ (Or.inl (by simp [s02, s11]))
      have h6_8 : s02 ≠ s12 := hne _ _ (Or.inl (by simp [s02, s12]))
      have h6_9 : s02 ≠ s22 := hne _ _ (Or.inl (by simp [s02, s22]))
      have h7_8 : s11 ≠ s12 := hne _ _ (Or.inr (Or.inl (by simp [s11, s12])))
      have h7_9 : s11 ≠ s22 := hne _ _ (Or.inr (Or.inl (by simp [s11, s22])))
      have h8_9 : s12 ≠ s22 := hne _ _ (Or.inr (Or.inl (by simp [s12, s22])))
      simp only [M3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9,
        h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9,
        h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h2_9,
        h3_4, h3_5, h3_6, h3_7, h3_8, h3_9,
        h4_5, h4_6, h4_7, h4_8, h4_9,
        h5_6, h5_7, h5_8, h5_9,
        h6_7, h6_8, h6_9, h7_8, h7_9, h8_9, or_self, not_false_eq_true]
      simp only [s0, s1, s2, s00, s01, s02, s11, s12, s22, Finsupp.coe_zero, Pi.zero_apply,
        Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      norm_num
      ring
    rw [hcard_eq]
    ring
  have hcore := proper_quadric_core C₁ hC₁pos hC₁ D hD
  -- Step 3: Choose one of 6 invertible linear maps on Fin 3 so the X 2 ^ 2 coefficient is nonzero
  have hlin_apply : ∀ (T Tinv : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (fT : Fin 3 → MvPolynomial (Fin 3) ℝ),
      Continuous T → Continuous Tinv →
      (∀ x, T (Tinv x) = x) →
      (∀ i : Fin 3, (fT i).totalDegree ≤ 1) →
      (∀ (P : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ),
        MvPolynomial.eval y (MvPolynomial.aeval fT P) = MvPolynomial.eval (T y) P) →
      ∀ (a : ℝ) (b c : MvPolynomial (Fin 2) ℝ),
        a ≠ 0 → b.totalDegree ≤ 1 → c.totalDegree ≤ 2 →
        (∀ y : Fin 3 → ℝ, MvPolynomial.eval (T y) g =
          a * (y 2) ^ 2 + MvPolynomial.eval (fun j : Fin 2 => if j = 0 then y 0 else y 1) b * y 2 +
          MvPolynomial.eval (fun j : Fin 2 => if j = 0 then y 0 else y 1) c) →
        Finite (ComponentSet g Q) ∧ (Nat.card (ComponentSet g Q) : ℝ) ≤ (73 * C₁ + 20) * (D : ℝ) ^ 2 := by
    intro T Tinv fT hT hTinv hinv hfT heval a b c ha hb hc hform
    let g₁ := MvPolynomial.aeval fT g
    let Q₁ := MvPolynomial.aeval fT Q
    have hQ₁deg : Q₁.totalDegree ≤ D := le_trans (totalDegree_aeval_le_of_deg_le_one fT hfT Q) hQ_deg
    obtain ⟨hF1, hC1⟩ := hcore g₁ Q₁ hQ₁deg a b c ha hb hc (fun y => by rw [heval g y]; exact hform y)
    let φ : QuadricComplement g Q → QuadricComplement g₁ Q₁ := fun ⟨x, hxg, hxQ⟩ =>
      ⟨Tinv x, by rw [heval g, hinv]; exact hxg, by rw [heval Q, hinv]; exact hxQ⟩
    let ψ : QuadricComplement g₁ Q₁ → QuadricComplement g Q := fun ⟨y, hyg, hyQ⟩ =>
      ⟨T y, by rw [← heval g]; exact hyg, by rw [← heval Q]; exact hyQ⟩
    obtain ⟨hF, hC⟩ := component_card_le_of_continuous_retract φ ψ
      ((hTinv.comp continuous_subtype_val).subtype_mk _)
      ((hT.comp continuous_subtype_val).subtype_mk _)
      (fun ⟨x, _, _⟩ => Subtype.ext (hinv x)) hF1
    exact ⟨hF, le_trans (Nat.cast_le.mpr hC) hC1⟩
  have hdeg_lin2 : ∀ (r0 r1 r2 : ℝ),
      (MvPolynomial.C r0 * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C r1 * MvPolynomial.X 1 + MvPolynomial.C r2).totalDegree ≤ 1 := by
    intro r0 r1 r2
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  have hdeg_quad2 : ∀ (r00 r01 r11 r0 r1 r : ℝ),
      (MvPolynomial.C r00 * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C r01 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C r11 * MvPolynomial.X 1 ^ 2 + MvPolynomial.C r0 * MvPolynomial.X 0 +
        MvPolynomial.C r1 * MvPolynomial.X 1 + MvPolynomial.C r).totalDegree ≤ 2 := by
    intro r00 r01 r11 r0 r1 r
    have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := MvPolynomial.totalDegree_X _
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := MvPolynomial.totalDegree_X _
    have hX02 : (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      have h := totalDegree_pow_le (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) 2; omega
    have hX12 : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      have h := totalDegree_pow_le (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) 2; omega
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [hX1])))
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [hX0])))
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)))
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by
        have h := MvPolynomial.totalDegree_mul (MvPolynomial.C r01) (MvPolynomial.X (0 : Fin 2))
        rw [MvPolynomial.totalDegree_C, zero_add, hX0] at h; omega)
  by_cases hc22 : g.coeff s22 ≠ 0
  · exact hlin_apply id id (fun i => MvPolynomial.X i) continuous_id continuous_id (fun _ => rfl)
      (fun i => by simp [MvPolynomial.totalDegree_X])
      (fun P y => by simp)
      (g.coeff s22)
      (MvPolynomial.C (g.coeff s02) * MvPolynomial.X 0 + MvPolynomial.C (g.coeff s12) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff s2))
      (MvPolynomial.C (g.coeff s00) * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (g.coeff s01) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (g.coeff s11) * MvPolynomial.X 1 ^ 2 + MvPolynomial.C (g.coeff s0) * MvPolynomial.X 0 +
        MvPolynomial.C (g.coeff s1) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff 0))
      hc22 (hdeg_lin2 _ _ _) (hdeg_quad2 _ _ _ _ _ _)
      (fun y => by rw [hg_eval]; simp)
  · push Not at hc22
    by_cases hc00 : g.coeff s00 ≠ 0
    · let π := Equiv.swap (0 : Fin 3) 2
      exact hlin_apply (fun y i => y (π i)) (fun x i => x (π i)) (fun i => MvPolynomial.X (π i))
        (continuous_pi (fun i => continuous_apply (π i)))
        (continuous_pi (fun i => continuous_apply (π i)))
        (fun x => by funext i; simp [π])
        (fun i => by simp [MvPolynomial.totalDegree_X])
        (fun P y => by simpa using eval_aeval_eq (fun i => MvPolynomial.X (π i)) y P)
        (g.coeff s00)
        (MvPolynomial.C (g.coeff s02) * MvPolynomial.X 0 + MvPolynomial.C (g.coeff s01) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff s0))
        (MvPolynomial.C 0 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (g.coeff s12) * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C (g.coeff s11) * MvPolynomial.X 1 ^ 2 + MvPolynomial.C (g.coeff s2) * MvPolynomial.X 0 +
          MvPolynomial.C (g.coeff s1) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff 0))
        hc00 (hdeg_lin2 _ _ _) (hdeg_quad2 _ _ _ _ _ _)
        (fun y => by
          rw [hg_eval]
          simp [π, hc22, show (Equiv.swap (0 : Fin 3) 2) 1 = 1 from by decide]
          ring)
    · push Not at hc00
      by_cases hc11 : g.coeff s11 ≠ 0
      · let π := Equiv.swap (1 : Fin 3) 2
        exact hlin_apply (fun y i => y (π i)) (fun x i => x (π i)) (fun i => MvPolynomial.X (π i))
          (continuous_pi (fun i => continuous_apply (π i)))
          (continuous_pi (fun i => continuous_apply (π i)))
          (fun x => by funext i; simp [π])
          (fun i => by simp [MvPolynomial.totalDegree_X])
          (fun P y => by simpa using eval_aeval_eq (fun i => MvPolynomial.X (π i)) y P)
          (g.coeff s11)
          (MvPolynomial.C (g.coeff s01) * MvPolynomial.X 0 + MvPolynomial.C (g.coeff s12) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff s1))
          (MvPolynomial.C 0 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (g.coeff s02) * MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.C 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.C (g.coeff s0) * MvPolynomial.X 0 +
            MvPolynomial.C (g.coeff s2) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff 0))
          hc11 (hdeg_lin2 _ _ _) (hdeg_quad2 _ _ _ _ _ _)
          (fun y => by
            rw [hg_eval]
            simp [π, hc22, hc00, show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from by decide]
            ring)
      · push Not at hc11
        by_cases hc02 : g.coeff s02 ≠ 0
        · -- T y = (y 0 + y 2, y 1, y 2), Tinv x = (x 0 - x 2, x 1, x 2)
          let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y i => match i with | ⟨0, _⟩ => y 0 + y 2 | ⟨1, _⟩ => y 1 | ⟨2, _⟩ => y 2
          let Tinv : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i => match i with | ⟨0, _⟩ => x 0 - x 2 | ⟨1, _⟩ => x 1 | ⟨2, _⟩ => x 2
          let fT : Fin 3 → MvPolynomial (Fin 3) ℝ := fun i => match i with | ⟨0, _⟩ => MvPolynomial.X 0 + MvPolynomial.X 2 | ⟨1, _⟩ => MvPolynomial.X 1 | ⟨2, _⟩ => MvPolynomial.X 2
          exact hlin_apply T Tinv fT
            (continuous_pi (fun i => by
              fin_cases i
              · exact (continuous_apply 0).add (continuous_apply 2)
              · exact continuous_apply 1
              · exact continuous_apply 2))
            (continuous_pi (fun i => by
              fin_cases i
              · exact (continuous_apply 0).sub (continuous_apply 2)
              · exact continuous_apply 1
              · exact continuous_apply 2))
            (fun x => by funext i; fin_cases i <;> simp [T, Tinv])
            (fun i => by
              fin_cases i
              · exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_X]))
              · simp [fT, MvPolynomial.totalDegree_X]
              · simp [fT, MvPolynomial.totalDegree_X])
            (fun P y => by rw [eval_aeval_eq]; exact congrArg (fun v => MvPolynomial.eval v P) (by funext i; fin_cases i <;> simp [T, fT]))
            (g.coeff s02)
            (MvPolynomial.C (g.coeff s02) * MvPolynomial.X 0 + MvPolynomial.C (g.coeff s01 + g.coeff s12) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff s0 + g.coeff s2))
            (MvPolynomial.C 0 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (g.coeff s01) * MvPolynomial.X 0 * MvPolynomial.X 1 +
              MvPolynomial.C 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.C (g.coeff s0) * MvPolynomial.X 0 +
              MvPolynomial.C (g.coeff s1) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff 0))
            hc02 (hdeg_lin2 _ _ _) (hdeg_quad2 _ _ _ _ _ _)
            (fun y => by rw [hg_eval]; simp [T, hc22, hc00, hc11]; ring)
        · push Not at hc02
          by_cases hc12 : g.coeff s12 ≠ 0
          · -- T y = (y 0, y 1 + y 2, y 2), Tinv x = (x 0, x 1 - x 2, x 2)
            let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y i => match i with | ⟨0, _⟩ => y 0 | ⟨1, _⟩ => y 1 + y 2 | ⟨2, _⟩ => y 2
            let Tinv : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i => match i with | ⟨0, _⟩ => x 0 | ⟨1, _⟩ => x 1 - x 2 | ⟨2, _⟩ => x 2
            let fT : Fin 3 → MvPolynomial (Fin 3) ℝ := fun i => match i with | ⟨0, _⟩ => MvPolynomial.X 0 | ⟨1, _⟩ => MvPolynomial.X 1 + MvPolynomial.X 2 | ⟨2, _⟩ => MvPolynomial.X 2
            exact hlin_apply T Tinv fT
              (continuous_pi (fun i => by
                fin_cases i
                · exact continuous_apply 0
                · exact (continuous_apply 1).add (continuous_apply 2)
                · exact continuous_apply 2))
              (continuous_pi (fun i => by
                fin_cases i
                · exact continuous_apply 0
                · exact (continuous_apply 1).sub (continuous_apply 2)
                · exact continuous_apply 2))
              (fun x => by funext i; fin_cases i <;> simp [T, Tinv])
              (fun i => by
                fin_cases i
                · simp [fT, MvPolynomial.totalDegree_X]
                · exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_X]))
                · simp [fT, MvPolynomial.totalDegree_X])
              (fun P y => by rw [eval_aeval_eq]; exact congrArg (fun v => MvPolynomial.eval v P) (by funext i; fin_cases i <;> simp [T, fT]))
              (g.coeff s12)
              (MvPolynomial.C (g.coeff s01) * MvPolynomial.X 0 + MvPolynomial.C (g.coeff s12) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff s1 + g.coeff s2))
              (MvPolynomial.C 0 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (g.coeff s01) * MvPolynomial.X 0 * MvPolynomial.X 1 +
                MvPolynomial.C 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.C (g.coeff s0) * MvPolynomial.X 0 +
                MvPolynomial.C (g.coeff s1) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff 0))
              hc12 (hdeg_lin2 _ _ _) (hdeg_quad2 _ _ _ _ _ _)
              (fun y => by rw [hg_eval]; simp [T, hc22, hc00, hc11, hc02]; ring)
          · push Not at hc12
            have hc01 : g.coeff s01 ≠ 0 := by
              intro hc01
              have hdeg_le1 : g.totalDegree ≤ 1 := by
                refine Finset.sup_le ?_
                intro d hd
                have hmem := hsupp_sub hd
                have hne : g.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
                simp only [M3, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · simp
                · rw [fin3_finsupp_sum]; simp [s0]
                · rw [fin3_finsupp_sum]; simp [s1]
                · rw [fin3_finsupp_sum]; simp [s2]
                · exact absurd hc00 hne
                · exact absurd hc01 hne
                · exact absurd hc02 hne
                · exact absurd hc11 hne
                · exact absurd hc12 hne
                · exact absurd hc22 hne
              omega
            -- T y = (y 0 + y 2, y 2, y 1), Tinv x = (x 0 - x 1, x 2, x 1)
            let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y i => match i with | ⟨0, _⟩ => y 0 + y 2 | ⟨1, _⟩ => y 2 | ⟨2, _⟩ => y 1
            let Tinv : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i => match i with | ⟨0, _⟩ => x 0 - x 1 | ⟨1, _⟩ => x 2 | ⟨2, _⟩ => x 1
            let fT : Fin 3 → MvPolynomial (Fin 3) ℝ := fun i => match i with | ⟨0, _⟩ => MvPolynomial.X 0 + MvPolynomial.X 2 | ⟨1, _⟩ => MvPolynomial.X 2 | ⟨2, _⟩ => MvPolynomial.X 1
            exact hlin_apply T Tinv fT
              (continuous_pi (fun i => by
                fin_cases i
                · exact (continuous_apply 0).add (continuous_apply 2)
                · exact continuous_apply 2
                · exact continuous_apply 1))
              (continuous_pi (fun i => by
                fin_cases i
                · exact (continuous_apply 0).sub (continuous_apply 1)
                · exact continuous_apply 2
                · exact continuous_apply 1))
              (fun x => by funext i; fin_cases i <;> simp [T, Tinv])
              (fun i => by
                fin_cases i
                · exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_X]))
                · simp [fT, MvPolynomial.totalDegree_X]
                · simp [fT, MvPolynomial.totalDegree_X])
              (fun P y => by rw [eval_aeval_eq]; exact congrArg (fun v => MvPolynomial.eval v P) (by funext i; fin_cases i <;> simp [T, fT]))
              (g.coeff s01)
              (MvPolynomial.C (g.coeff s01) * MvPolynomial.X 0 + MvPolynomial.C 0 * MvPolynomial.X 1 + MvPolynomial.C (g.coeff s0 + g.coeff s1))
              (MvPolynomial.C 0 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C 0 * MvPolynomial.X 0 * MvPolynomial.X 1 +
                MvPolynomial.C 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.C (g.coeff s0) * MvPolynomial.X 0 +
                MvPolynomial.C (g.coeff s2) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff 0))
              hc01 (hdeg_lin2 _ _ _) (hdeg_quad2 _ _ _ _ _ _)
              (fun y => by rw [hg_eval]; simp [T, hc22, hc00, hc11, hc02, hc12]; ring)

theorem goal_of_planar
    (hPlanar : PlanarComplementComponentsBound) :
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
              C₂ * (D : ℝ) ^ 2) :=
  goal_of_degree_two (proper_quadric_of_planar hPlanar)


namespace P1085Planar

open P1085Helper
open scoped BigOperators

/-! ### 1. Bivariate Polynomial Conversion `MvPolynomial (Fin 2) ℝ ≃ Polynomial (Polynomial ℝ)` -/

private lemma isPreconnected_subtype_preimage {X : Type*} [TopologicalSpace X] {P : X → Prop}
    {S : Set X} (hS : IsPreconnected S) (hsub : ∀ x ∈ S, P x) :
    IsPreconnected ((Subtype.val : {x : X // P x} → X) ⁻¹' S) := by
  intro U V hU hV hUV hneU hneV
  rw [isOpen_induced_iff] at hU hV
  rcases hU with ⟨U', hU'open, rfl⟩
  rcases hV with ⟨V', hV'open, rfl⟩
  have hsub' : S ⊆ U' ∪ V' := fun x hx => hUV (show (⟨x, hsub x hx⟩ : {x : X // P x}) ∈ _ from hx)
  obtain ⟨⟨u, huP⟩, huS, huU⟩ := hneU
  obtain ⟨⟨v, hvP⟩, hvS, hvV⟩ := hneV
  obtain ⟨w, hwS, hwU, hwV⟩ := hS U' V' hU'open hV'open hsub' ⟨u, huS, huU⟩ ⟨v, hvS, hvV⟩
  exact ⟨⟨w, hsub w hwS⟩, hwS, hwU, hwV⟩

private lemma image_connectedComponent_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : e '' connectedComponent x = connectedComponent (e x) := by
  apply Set.Subset.antisymm
  · exact (isPreconnected_connectedComponent.image e e.continuous.continuousOn).subset_connectedComponent
      ⟨x, mem_connectedComponent, rfl⟩
  · intro y hy
    have hpre : e.symm y ∈ connectedComponent x := by
      have h1 := (isPreconnected_connectedComponent.image e.symm e.symm.continuous.continuousOn).subset_connectedComponent
        (show e.symm (e x) ∈ e.symm '' connectedComponent (e x) from ⟨e x, mem_connectedComponent, rfl⟩)
      rw [e.symm_apply_apply] at h1
      exact h1 ⟨y, hy, rfl⟩
    exact ⟨e.symm y, hpre, e.apply_symm_apply y⟩

noncomputable def toPolyXY (q : MvPolynomial (Fin 2) ℝ) : Polynomial (Polynomial ℝ) :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    if i = 0 then Polynomial.C Polynomial.X else Polynomial.X) q

noncomputable def evalXY (F : Polynomial (Polynomial ℝ)) (x y : ℝ) : ℝ :=
  (F.map (Polynomial.evalRingHom x)).eval y

lemma evalXY_toPolyXY (q : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    evalXY (toPolyXY q) x y = MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) q := by
  let φ : Polynomial (Polynomial ℝ) →+* ℝ :=
    (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x))
  have hφ : ∀ F, evalXY F x y = φ F := fun _ => rfl
  rw [hφ]
  unfold toPolyXY
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp [φ, MvPolynomial.eval_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i <;> simp [φ]

lemma evalXY_add (F G : Polynomial (Polynomial ℝ)) (x y : ℝ) :
    evalXY (F + G) x y = evalXY F x y + evalXY G x y := by
  simp [evalXY, Polynomial.map_add, Polynomial.eval_add]

lemma evalXY_mul (F G : Polynomial (Polynomial ℝ)) (x y : ℝ) :
    evalXY (F * G) x y = evalXY F x y * evalXY G x y := by
  simp [evalXY, Polynomial.map_mul, Polynomial.eval_mul]

lemma evalXY_continuous (F : Polynomial (Polynomial ℝ)) :
    Continuous (fun u : Fin 2 → ℝ => evalXY F (u 0) (u 1)) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    have : (fun u : Fin 2 → ℝ => evalXY (p + q) (u 0) (u 1)) =
        (fun u => evalXY p (u 0) (u 1) + evalXY q (u 0) (u 1)) := by
      funext u; exact evalXY_add p q (u 0) (u 1)
    rw [this]; exact hp.add hq
  | monomial n a =>
    have : (fun u : Fin 2 → ℝ => evalXY (Polynomial.monomial n a) (u 0) (u 1)) =
        (fun u => a.eval (u 0) * (u 1) ^ n) := by
      funext u
      simp [evalXY, Polynomial.map_monomial, Polynomial.eval_monomial]
    rw [this]
    exact (a.continuous.comp (continuous_apply 0)).mul ((continuous_apply 1).pow n)

noncomputable def fromPolyXY' (F : Polynomial (Polynomial ℝ)) : MvPolynomial (Fin 2) ℝ :=
  F.sum (fun j p => p.sum (fun i c => MvPolynomial.C c * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j))

lemma eval_fromPolyXY' (F : Polynomial (Polynomial ℝ)) (u : Fin 2 → ℝ) :
    MvPolynomial.eval u (fromPolyXY' F) = evalXY F (u 0) (u 1) := by
  unfold fromPolyXY' evalXY
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.sum_def, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum, Polynomial.sum_def,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- Total degree bound of `F` in `ℝ[X][Y]`: every `coeff j` has `natDegree ≤ d - j`. -/
def HasTotalDegLe (F : Polynomial (Polynomial ℝ)) (d : ℕ) : Prop :=
  F.natDegree ≤ d ∧ ∀ j, (F.coeff j).natDegree ≤ d - j

lemma hasTotalDegLe_toPolyXY (q : MvPolynomial (Fin 2) ℝ) :
    HasTotalDegLe (toPolyXY q) q.totalDegree := by
  classical
  have hmon : ∀ (s : Fin 2 →₀ ℕ) (a : ℝ),
      toPolyXY (MvPolynomial.monomial s a) =
        Polynomial.monomial (s 1) (Polynomial.monomial (s 0) a) := by
    intro s a
    unfold toPolyXY
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, ite_true,
      show (1 : Fin 2) ≠ 0 from by decide, ite_false]
    change Polynomial.C (Polynomial.C a) * (Polynomial.C Polynomial.X ^ s 0 * Polynomial.X ^ s 1) = _
    rw [← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]
  have hsum : toPolyXY q =
      ∑ s ∈ q.support, Polynomial.monomial (s 1) (Polynomial.monomial (s 0) (q.coeff s)) := by
    have h1 : toPolyXY q = ∑ s ∈ q.support, toPolyXY (MvPolynomial.monomial s (q.coeff s)) := by
      unfold toPolyXY
      conv_lhs => rw [q.as_sum]
      rw [map_sum]
    rw [h1]
    exact Finset.sum_congr rfl (fun s _ => hmon s (q.coeff s))
  constructor
  · rw [hsum]
    refine natDegree_sum_le_of_forall q.support _ q.totalDegree (fun s hs => ?_)
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    have hle : s.sum (fun _ e => e) ≤ q.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hs
    have hsum2 : s.sum (fun _ e => e) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]
    omega
  · intro j
    rw [hsum, finset_sum_coeff_poly]
    refine natDegree_sum_le_of_forall q.support _ (q.totalDegree - j) (fun s hs => ?_)
    by_cases hj : s 1 = j
    · simp only [Polynomial.coeff_monomial, hj, Finsupp.single_eq_same]
      refine (Polynomial.natDegree_monomial_le _).trans ?_
      have hle : s.sum (fun _ e => e) ≤ q.totalDegree :=
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hs
      have hsum2 : s.sum (fun _ e => e) = s 0 + s 1 := by
        rw [Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]
      omega
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hj), Polynomial.natDegree_zero]
      exact Nat.zero_le _

lemma hasTotalDegLe_factor_left {F H G : Polynomial (Polynomial ℝ)} {d : ℕ}
    (hF : HasTotalDegLe F d) (hFG : F = H * G)
    (hHmon : H.Monic) (hGmon : G.Monic) (hd : F.natDegree = d) :
    HasTotalDegLe H H.natDegree := by
  have hdeg_add : H.natDegree + G.natDegree = d := by
    rw [← hd, hFG, hHmon.natDegree_mul hGmon]
  refine ⟨le_rfl, ?_⟩
  by_contra hnot
  push Not at hnot
  let wdeg : Polynomial (Polynomial ℝ) → ℕ := fun P =>
    P.support.sup (fun j => j + (P.coeff j).natDegree)
  have hwH : H.natDegree < wdeg H := by
    obtain ⟨j, hj⟩ := hnot
    have hcoeff_ne : H.coeff j ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hj; omega
    have hmem : j ∈ H.support := Polynomial.mem_support_iff.mpr hcoeff_ne
    have hle : j + (H.coeff j).natDegree ≤ wdeg H :=
      Finset.le_sup (f := fun k => k + (H.coeff k).natDegree) hmem
    have hjle : j ≤ H.natDegree := Polynomial.le_natDegree_of_mem_supp j hmem
    omega
  have hwG : G.natDegree ≤ wdeg G := by
    have hmem : G.natDegree ∈ G.support := by
      rw [Polynomial.mem_support_iff, ← Polynomial.leadingCoeff, hGmon.leadingCoeff]; exact one_ne_zero
    have hle : G.natDegree + (G.coeff G.natDegree).natDegree ≤ wdeg G :=
      Finset.le_sup (f := fun k => k + (G.coeff k).natDegree) hmem
    omega
  have hHne : H.support.Nonempty := by
    rw [Polynomial.support_nonempty]; exact hHmon.ne_zero
  have hGne : G.support.Nonempty := by
    rw [Polynomial.support_nonempty]; exact hGmon.ne_zero
  let SH := H.support.filter (fun j => j + (H.coeff j).natDegree = wdeg H)
  let SG := G.support.filter (fun j => j + (G.coeff j).natDegree = wdeg G)
  have hSHne : SH.Nonempty := by
    obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup H.support hHne (fun j => j + (H.coeff j).natDegree)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax.symm⟩⟩
  have hSGne : SG.Nonempty := by
    obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup G.support hGne (fun j => j + (G.coeff j).natDegree)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax.symm⟩⟩
  let jH := SH.max' hSHne
  let jG := SG.max' hSGne
  have hjH_mem : jH ∈ SH := Finset.max'_mem SH hSHne
  have hjG_mem : jG ∈ SG := Finset.max'_mem SG hSGne
  have hjH_supp : jH ∈ H.support := (Finset.mem_filter.mp hjH_mem).1
  have hjG_supp : jG ∈ G.support := (Finset.mem_filter.mp hjG_mem).1
  have hjH_eq : jH + (H.coeff jH).natDegree = wdeg H := (Finset.mem_filter.mp hjH_mem).2
  have hjG_eq : jG + (G.coeff jG).natDegree = wdeg G := (Finset.mem_filter.mp hjG_mem).2
  let m := (H.coeff jH).natDegree + (G.coeff jG).natDegree
  have hcoeff_prod : ((H * G).coeff (jH + jG)).coeff m =
      (H.coeff jH).leadingCoeff * (G.coeff jG).leadingCoeff := by
    rw [Polynomial.coeff_mul, finset_sum_coeff_poly]
    rw [Finset.sum_eq_single (jH, jG)]
    · have hHne0 : H.coeff jH ≠ 0 := Polynomial.mem_support_iff.mp hjH_supp
      have hGne0 : G.coeff jG ≠ 0 := Polynomial.mem_support_iff.mp hjG_supp
      change (H.coeff jH * G.coeff jG).coeff ((H.coeff jH).natDegree + (G.coeff jG).natDegree) = _
      rw [← Polynomial.natDegree_mul hHne0 hGne0, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul]
    · rintro ⟨a, b⟩ hab hne
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      by_cases ha0 : H.coeff a = 0
      · simp [ha0]
      · by_cases hb0 : G.coeff b = 0
        · simp [hb0]
        · have ha_supp : a ∈ H.support := Polynomial.mem_support_iff.mpr ha0
          have hb_supp : b ∈ G.support := Polynomial.mem_support_iff.mpr hb0
          have ha_le : a + (H.coeff a).natDegree ≤ wdeg H :=
            Finset.le_sup (f := fun k => k + (H.coeff k).natDegree) ha_supp
          have hb_le : b + (G.coeff b).natDegree ≤ wdeg G :=
            Finset.le_sup (f := fun k => k + (G.coeff k).natDegree) hb_supp
          have hlt : (H.coeff a * G.coeff b).natDegree < m := by
            refine (Polynomial.natDegree_mul_le).trans_lt ?_
            by_cases ha_eq : a + (H.coeff a).natDegree = wdeg H
            · by_cases hb_eq : b + (G.coeff b).natDegree = wdeg G
              · have ha_max : a ≤ jH := Finset.le_max' SH a (Finset.mem_filter.mpr ⟨ha_supp, ha_eq⟩)
                have hb_max : b ≤ jG := Finset.le_max' SG b (Finset.mem_filter.mpr ⟨hb_supp, hb_eq⟩)
                have : a = jH ∧ b = jG := by omega
                exact absurd (Prod.ext this.1 this.2) hne
              · omega
            · omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    · intro hnotmem
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : jH + jG = jH + jG)) hnotmem
  have hne0 : ((H * G).coeff (jH + jG)).coeff m ≠ 0 := by
    rw [hcoeff_prod]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hjH_supp))
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hjG_supp))
  have hm_le : m ≤ ((H * G).coeff (jH + jG)).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hne0
  have hF_le : (F.coeff (jH + jG)).natDegree ≤ d - (jH + jG) := hF.2 (jH + jG)
  have hjH_le : jH ≤ H.natDegree := Polynomial.le_natDegree_of_mem_supp jH hjH_supp
  have hjG_le : jG ≤ G.natDegree := Polynomial.le_natDegree_of_mem_supp jG hjG_supp
  rw [← hFG] at hm_le
  have hsum_deg : jH + jG + m = wdeg H + wdeg G := by omega
  omega

/-! ### 2. Shear to Monic-in-`Y` -/

lemma exists_shear_monic_y (q : MvPolynomial (Fin 2) ℝ) (hq : q ≠ 0) (_hdpos : 1 ≤ q.totalDegree) :
    ∃ (c : ℝ) (F : Polynomial (Polynomial ℝ)),
      F.Monic ∧ F.natDegree = q.totalDegree ∧ HasTotalDegLe F q.totalDegree ∧
      (∀ u : Fin 2 → ℝ, MvPolynomial.eval u q = 0 ↔
        evalXY F (u 0 - c * u 1) (u 1) = 0) := by
  classical
  let d := q.totalDegree
  let Ptop : Polynomial ℝ :=
    ∑ s ∈ q.support, if s 0 + s 1 = d then Polynomial.C (q.coeff s) * Polynomial.X ^ (s 0) else 0
  have hPtop_ne : Ptop ≠ 0 := by
    have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
    obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup q.support hne
      (fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e))
    have hs₀_sum : s₀ 0 + s₀ 1 = d := by
      have h1 : s₀.sum (fun _ e => e) = s₀ 0 + s₀ 1 := by
        rw [Finsupp.sum_fintype s₀ (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]
      rw [← h1, ← hmax]; rfl
    intro h0
    have hc0 : Ptop.coeff (s₀ 0) = 0 := by rw [h0, Polynomial.coeff_zero]
    have hceq : Ptop.coeff (s₀ 0) = q.coeff s₀ := by
      simp only [Ptop, polynomial_finset_sum_coeff]
      rw [Finset.sum_eq_single s₀]
      · simp [hs₀_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro s _ hne'
        by_cases hs : s 0 + s 1 = d
        · have h0ne : s 0 ≠ s₀ 0 := by
            intro heq
            apply hne'
            ext i; fin_cases i
            · exact heq
            · change s 1 = s₀ 1; omega
          simp [hs, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm h0ne]
        · simp [hs]
      · intro hnot; exact absurd hs₀ hnot
    exact MvPolynomial.mem_support_iff.mp hs₀ (hceq.symm.trans hc0)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Ptop.eval c ≠ 0 := by
    obtain ⟨c, _, hnot⟩ := exists_mem_Ioo_not_mem_finset (by norm_num : (0 : ℝ) < 1) Ptop.roots.toFinset
    refine ⟨c, fun h0 => hnot ?_⟩
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hPtop_ne, Polynomial.IsRoot.def]
    exact h0
  let shear : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval (fun i : Fin 2 =>
      if i = 0 then MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 else MvPolynomial.X 1)
  let q1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (Ptop.eval c)⁻¹ * shear q
  let F : Polynomial (Polynomial ℝ) := toPolyXY q1
  have hshear_eval : ∀ u : Fin 2 → ℝ,
      MvPolynomial.eval u (shear q) =
        MvPolynomial.eval (fun i => if i = 0 then u 0 + c * u 1 else u 1) q := by
    intro u
    suffices ∀ p : MvPolynomial (Fin 2) ℝ,
        MvPolynomial.eval u (shear p) =
          MvPolynomial.eval (fun i => if i = 0 then u 0 + c * u 1 else u 1) p from this q
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [shear]
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | mul_X p i ih =>
      rw [map_mul, map_mul, map_mul, ih]
      congr 1
      fin_cases i <;> simp [shear, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have htoPoly_shear : ∀ s : Fin 2 →₀ ℕ,
      toPolyXY (shear (MvPolynomial.monomial s (q.coeff s))) =
        Polynomial.C (Polynomial.C (q.coeff s)) *
          (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X) ^ (s 0) *
          Polynomial.X ^ (s 1) := by
    intro s
    unfold toPolyXY shear
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, AlgHom.commutes,
      map_add, ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
    change Polynomial.C (Polynomial.C (q.coeff s)) *
      ((Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X) ^ s 0 * Polynomial.X ^ s 1) = _
    rw [← mul_assoc]
  have hF_deg_le : q1.totalDegree ≤ d := by
    have hq1_le : q1.totalDegree ≤ (shear q).totalDegree := by
      unfold q1
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])
    refine hq1_le.trans ?_
    let fsh : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      fun i => if i = 0 then MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 else MvPolynomial.X 1
    have hgen : ∀ i : Fin 2, (fsh i).totalDegree ≤ 1 := by
      intro i; fin_cases i
      · simp only [fsh]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp [MvPolynomial.totalDegree_X]) ?_)
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
      · simp [fsh, MvPolynomial.totalDegree_X]
    have hsh_eq : shear q = ∑ s ∈ q.support, MvPolynomial.aeval fsh (MvPolynomial.monomial s (q.coeff s)) := by
      unfold shear
      conv_lhs => rw [q.as_sum, map_sum]
    rw [hsh_eq]
    refine P1085Helper.totalDegree_sum_le q.support _ d ?_
    intro s hs
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype s _ (fun _ => pow_zero _)]
    change (MvPolynomial.C (q.coeff s) * ∏ i : Fin 2, (fsh i) ^ (s i)).totalDegree ≤ d
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (q.coeff s)) (∏ i : Fin 2, (fsh i) ^ (s i))
    rw [MvPolynomial.totalDegree_C, zero_add] at h1
    have h2 := P1085Helper.totalDegree_prod_le Finset.univ (fun i : Fin 2 => (fsh i) ^ (s i))
    have h3 : ∑ i : Fin 2, ((fsh i) ^ (s i)).totalDegree ≤ ∑ i : Fin 2, s i := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      calc ((fsh i) ^ (s i)).totalDegree ≤ s i * (fsh i).totalDegree := P1085Helper.totalDegree_pow_le _ _
        _ ≤ s i * 1 := Nat.mul_le_mul_left _ (hgen i)
        _ = s i := Nat.mul_one _
    have h4 : ∑ i : Fin 2, s i = s.sum (fun _ e => e) :=
      (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
    have h5 : s.sum (fun _ e => e) ≤ d :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hs
    exact h1.trans (h2.trans (h3.trans (h4 ▸ h5)))
  have hF_coeff_d : F.coeff d = 1 := by
    have hF_eq : F = Polynomial.C (Polynomial.C (Ptop.eval c)⁻¹) *
        ∑ s ∈ q.support,
          Polynomial.C (Polynomial.C (q.coeff s)) *
            (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X) ^ (s 0) *
            Polynomial.X ^ (s 1) := by
      have h1 : F = Polynomial.C (Polynomial.C (Ptop.eval c)⁻¹) * toPolyXY (shear q) := by
        show toPolyXY (MvPolynomial.C (Ptop.eval c)⁻¹ * shear q) = _
        unfold toPolyXY
        rw [map_mul, MvPolynomial.aeval_C]
        rfl
      have h2 : toPolyXY (shear q) = ∑ s ∈ q.support, toPolyXY (shear (MvPolynomial.monomial s (q.coeff s))) := by
        have hqsum : shear q = ∑ s ∈ q.support, shear (MvPolynomial.monomial s (q.coeff s)) := by
          conv_lhs => rw [q.as_sum]
          exact map_sum shear _ _
        rw [hqsum]
        unfold toPolyXY; exact map_sum _ _ _
      rw [h1, h2]
      congr 1
      exact Finset.sum_congr rfl (fun s _ => htoPoly_shear s)
    rw [hF_eq, Polynomial.coeff_C_mul, finset_sum_coeff_poly]
    have hterm : ∀ s ∈ q.support,
        (Polynomial.C (Polynomial.C (q.coeff s)) *
          (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X) ^ (s 0) *
          Polynomial.X ^ (s 1)).coeff d =
        if s 0 + s 1 = d then Polynomial.C (q.coeff s * c ^ (s 0)) else 0 := by
      intro s hs
      have hle : s 0 + s 1 ≤ d := by
        have h1 : s.sum (fun _ e => e) ≤ d :=
          Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hs
        have h2 : s.sum (fun _ e => e) = s 0 + s 1 := by
          rw [Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]
        omega
      rw [Polynomial.coeff_mul_X_pow']
      by_cases h1 : s 1 ≤ d
      · rw [ite_eq_left h1, Polynomial.coeff_C_mul]
        let lin : Polynomial (Polynomial ℝ) :=
          Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X
        have hlin_deg : lin.natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        by_cases heq : s 0 + s 1 = d
        · rw [ite_eq_left heq]
          have hsub : d - s 1 = s 0 := by omega
          rw [hsub]
          have hpow_coeff : (lin ^ (s 0)).coeff (s 0) = Polynomial.C (c ^ (s 0)) := by
            induction (s 0) with
            | zero => simp
            | succ k ih =>
              rw [pow_succ, Polynomial.coeff_mul]
              rw [Finset.sum_eq_single (k, 1)]
              · rw [ih]
                have hlin1 : lin.coeff 1 = Polynomial.C c := by
                  simp [lin, Polynomial.coeff_C]
                rw [hlin1, ← Polynomial.C_mul, pow_succ]
              · rintro ⟨a, b⟩ hab hne
                simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
                by_cases hb : 1 < b
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hlin_deg.trans_lt hb), mul_zero]
                · have hne' : a ≠ k ∨ b ≠ 1 := by
                    by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
                  have ha : k < a := by omega
                  have hpk : (lin ^ k).natDegree ≤ k :=
                    (Polynomial.natDegree_pow_le).trans (by nlinarith)
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hpk.trans_lt ha), zero_mul]
              · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : k + 1 = k + 1)) hnot
          rw [hpow_coeff, ← Polynomial.C_mul]
        · rw [ite_eq_right heq]
          have hlt : (lin ^ (s 0)).natDegree < d - s 1 := by
            have hpk : (lin ^ (s 0)).natDegree ≤ s 0 :=
              (Polynomial.natDegree_pow_le).trans (by nlinarith)
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      · omega
    have hsum_eq : ∑ s ∈ q.support,
        (Polynomial.C (Polynomial.C (q.coeff s)) *
          (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X) ^ (s 0) *
          Polynomial.X ^ (s 1)).coeff d = Polynomial.C (Ptop.eval c) := by
      have h1 : ∀ s ∈ q.support,
          (Polynomial.C (Polynomial.C (q.coeff s)) *
            (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X) ^ (s 0) *
            Polynomial.X ^ (s 1)).coeff d =
          Polynomial.C (if s 0 + s 1 = d then q.coeff s * c ^ (s 0) else 0) := by
        intro s hs
        rw [hterm s hs]
        by_cases h : s 0 + s 1 = d <;> simp [h]
      rw [Finset.sum_congr rfl h1, ← map_sum Polynomial.C]
      congr 1
      simp only [Ptop, polynomial_eval_finset_sum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s 0 + s 1 = d <;> simp [h]
    rw [hsum_eq, ← Polynomial.C_mul, inv_mul_cancel₀ hc, map_one]
  have hF_htd : HasTotalDegLe F d := by
    have h := hasTotalDegLe_toPolyXY q1
    exact ⟨h.1.trans hF_deg_le, fun j => (h.2 j).trans (Nat.sub_le_sub_right hF_deg_le j)⟩
  have hF_deg : F.natDegree = d :=
    le_antisymm hF_htd.1 (Polynomial.le_natDegree_of_ne_zero (by rw [hF_coeff_d]; exact one_ne_zero))
  have hF_mon : F.Monic := by
    unfold Polynomial.Monic Polynomial.leadingCoeff
    rw [hF_deg, hF_coeff_d]
  refine ⟨c, F, hF_mon, hF_deg, hF_htd, ?_⟩
  intro u
  rw [evalXY_toPolyXY]
  have hq1_eval : MvPolynomial.eval (fun i : Fin 2 => if i = 0 then u 0 - c * u 1 else u 1) q1 =
      (Ptop.eval c)⁻¹ * MvPolynomial.eval u q := by
    unfold q1
    rw [map_mul, MvPolynomial.eval_C, hshear_eval]
    congr 1
    congr 1
    congr 1
    funext i; fin_cases i <;> simp [sub_add_cancel]
  rw [hq1_eval, mul_eq_zero]
  simp [inv_eq_zero, hc]

/-! ### 3. Square-Free Monic Reduction in `Polynomial (Polynomial ℝ)` -/

lemma monic_factor_of_dvd_monic {F p : Polynomial (Polynomial ℝ)}
    (hF : F.Monic) (hp : p ∣ F) :
    ∃ a : ℝ, a ≠ 0 ∧ (Polynomial.C (Polynomial.C a) * p).Monic := by
  rcases hp with ⟨q, hq⟩
  have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hq, hF.leadingCoeff]
  have hunit : IsUnit p.leadingCoeff := IsUnit.of_mul_eq_one _ hlc
  obtain ⟨a, ha, hpa⟩ := Polynomial.isUnit_iff.mp hunit
  have ha0 : a ≠ 0 := ha.ne_zero
  refine ⟨a⁻¹, inv_ne_zero ha0, ?_⟩
  unfold Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hpa, ← Polynomial.C_mul,
    inv_mul_cancel₀ ha0, map_one]

lemma exists_sqfree_monic_same_zeros (F : Polynomial (Polynomial ℝ))
    (hFmon : F.Monic) (hdpos : 1 ≤ F.natDegree) (hFtd : HasTotalDegLe F F.natDegree) :
    ∃ G : Polynomial (Polynomial ℝ),
      G.Monic ∧ 1 ≤ G.natDegree ∧ G.natDegree ≤ F.natDegree ∧
      Squarefree G ∧ HasTotalDegLe G G.natDegree ∧
      (∀ x y : ℝ, evalXY F x y = 0 ↔ evalXY G x y = 0) := by
  classical
  suffices h : ∀ n (F : Polynomial (Polynomial ℝ)),
      F.natDegree ≤ n → F.Monic → 1 ≤ F.natDegree → HasTotalDegLe F F.natDegree →
      ∃ G : Polynomial (Polynomial ℝ),
        G.Monic ∧ 1 ≤ G.natDegree ∧ G.natDegree ≤ F.natDegree ∧
        Squarefree G ∧ HasTotalDegLe G G.natDegree ∧
        (∀ x y : ℝ, evalXY F x y = 0 ↔ evalXY G x y = 0) from
    h F.natDegree F le_rfl hFmon hdpos hFtd
  intro n
  induction n with
  | zero =>
    intro F hle _ hdpos _; omega
  | succ n ih =>
    intro F hle hFmon hdpos hFtd
    by_cases hsq : Squarefree F
    · exact ⟨F, hFmon, hdpos, le_rfl, hsq, hFtd, fun _ _ => Iff.rfl⟩
    · unfold Squarefree at hsq
      push Not at hsq
      obtain ⟨p, hpp, hpnu⟩ := hsq
      have hp_dvd : p ∣ F := dvd_trans (dvd_mul_left p p) hpp
      obtain ⟨a, ha0, hpmon⟩ := monic_factor_of_dvd_monic hFmon hp_dvd
      let p1 := Polynomial.C (Polynomial.C a) * p
      have hp1_dvd_F : p1 ∣ F := by
        rcases hp_dvd with ⟨q, hq⟩
        exact ⟨Polynomial.C (Polynomial.C a⁻¹) * q, by
          have hmul : Polynomial.C (Polynomial.C a) * Polynomial.C (Polynomial.C a⁻¹) = (1 : Polynomial (Polynomial ℝ)) := by
            rw [← Polynomial.C_mul, ← Polynomial.C_mul, mul_inv_cancel₀ ha0, map_one, map_one]
          calc F = p * q := hq
            _ = (Polynomial.C (Polynomial.C a) * Polynomial.C (Polynomial.C a⁻¹)) * (p * q) := by rw [hmul, one_mul]
            _ = (Polynomial.C (Polynomial.C a) * p) * (Polynomial.C (Polynomial.C a⁻¹) * q) := by
              rw [mul_assoc, mul_left_comm (Polynomial.C (Polynomial.C a⁻¹)) p, ← mul_assoc]⟩
      have hp1_sq_dvd : p1 * p1 ∣ F := by
        rcases hpp with ⟨q, hq⟩
        exact ⟨Polynomial.C (Polynomial.C (a⁻¹ * a⁻¹)) * q, by
          have hmul : (Polynomial.C (Polynomial.C a) * Polynomial.C (Polynomial.C a)) *
              Polynomial.C (Polynomial.C (a⁻¹ * a⁻¹)) = (1 : Polynomial (Polynomial ℝ)) := by
            rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul]
            have : a * a * (a⁻¹ * a⁻¹) = 1 := by field_simp [ha0]
            rw [this, map_one, map_one]
          calc F = p * p * q := hq
            _ = ((Polynomial.C (Polynomial.C a) * Polynomial.C (Polynomial.C a)) *
                  Polynomial.C (Polynomial.C (a⁻¹ * a⁻¹))) * (p * p * q) := by rw [hmul, one_mul]
            _ = (Polynomial.C (Polynomial.C a) * p) * (Polynomial.C (Polynomial.C a) * p) *
                  (Polynomial.C (Polynomial.C (a⁻¹ * a⁻¹)) * q) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]⟩
      have hp1_deg_pos : 1 ≤ p1.natDegree := by
        by_contra h0
        have hp1_0 : p1.natDegree = 0 := by omega
        have hp1_1 : p1 = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpmon hp1_0
        have hp_unit : IsUnit p := by
          exact IsUnit.of_mul_eq_one (Polynomial.C (Polynomial.C a)) (by rw [mul_comm]; exact hp1_1)
        exact hpnu hp_unit
      rcases hp1_dvd_F with ⟨F1, hF1⟩
      have hF1_mon : F1.Monic := by
        have hlc : p1.leadingCoeff * F1.leadingCoeff = 1 := by
          rw [← Polynomial.leadingCoeff_mul, ← hF1, hFmon.leadingCoeff]
        rw [hpmon.leadingCoeff, one_mul] at hlc
        exact hlc
      have hF1_deg : F1.natDegree + p1.natDegree = F.natDegree := by
        rw [add_comm, ← hpmon.natDegree_mul hF1_mon, ← hF1]
      have hF1_deg_pos : 1 ≤ F1.natDegree := by
        rcases hp1_sq_dvd with ⟨q, hq⟩
        have hp1_dvd_F1 : p1 ∣ F1 := by
          have : p1 * F1 = p1 * (p1 * q) := by rw [← hF1, ← mul_assoc, hq]
          exact ⟨q, mul_left_cancel₀ hpmon.ne_zero this⟩
        exact hp1_deg_pos.trans (Polynomial.natDegree_le_of_dvd hp1_dvd_F1 hF1_mon.ne_zero)
      have hF1_td : HasTotalDegLe F1 F1.natDegree :=
        hasTotalDegLe_factor_left hFtd (by rw [mul_comm]; exact hF1) hF1_mon hpmon rfl
      have hF1_zeros : ∀ x y : ℝ, evalXY F x y = 0 ↔ evalXY F1 x y = 0 := by
        intro x y
        constructor
        · intro h0
          rw [hF1, evalXY_mul, mul_eq_zero] at h0
          rcases h0 with hp0 | hF10
          · rcases hp1_sq_dvd with ⟨q, hq⟩
            have hp1_dvd_F1 : p1 ∣ F1 :=
              ⟨q, mul_left_cancel₀ hpmon.ne_zero (by rw [← hF1, ← mul_assoc, hq])⟩
            rcases hp1_dvd_F1 with ⟨r, rfl⟩
            rw [evalXY_mul, hp0, zero_mul]
          · exact hF10
        · intro h0
          rw [hF1, evalXY_mul, h0, mul_zero]
      obtain ⟨G, hGmon, hGdpos, hGdle, hGsq, hGtd, hGzeros⟩ :=
        ih F1 (by omega) hF1_mon hF1_deg_pos hF1_td
      exact ⟨G, hGmon, hGdpos, hGdle.trans (by omega), hGsq, hGtd,
        fun x y => (hF1_zeros x y).trans (hGzeros x y)⟩

/-! ### 4. Sylvester Matrix Determinant & Multiplicity Bound -/

def sylvesterMatrix {R : Type*} [CommRing R] (d : ℕ)
    (F G : Polynomial R) : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) R :=
  fun i j =>
    if i.1 < d - 1 then
      if i.1 ≤ j.1 then F.coeff (j.1 - i.1) else 0
    else
      let k := i.1 - (d - 1)
      if k ≤ j.1 then G.coeff (j.1 - k) else 0

lemma sylvesterMatrix_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (d : ℕ) (F G : Polynomial R) :
    (sylvesterMatrix d F G).map φ = sylvesterMatrix d (F.map φ) (G.map φ) := by
  ext i j
  simp only [Matrix.map_apply, sylvesterMatrix]
  split_ifs <;> simp [Polynomial.coeff_map]

lemma sylvesterMatrix_vecMul_eq_zero_iff {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (F G : Polynomial R) (hFdeg : F.natDegree ≤ d) (hGdeg : G.natDegree ≤ d - 1)
    (v : Fin (2 * d - 1) → R) :
    Matrix.vecMul v (sylvesterMatrix d F G) = 0 ↔
      (∑ i : Fin (d - 1), Polynomial.C (v ⟨i.1, by omega⟩) * Polynomial.X ^ i.1) * F +
      (∑ k : Fin d, Polynomial.C (v ⟨d - 1 + k.1, by omega⟩) * Polynomial.X ^ k.1) * G = 0 := by
  let A : Polynomial R := ∑ i : Fin (d - 1), Polynomial.C (v ⟨i.1, by omega⟩) * Polynomial.X ^ i.1
  let B : Polynomial R := ∑ k : Fin d, Polynomial.C (v ⟨d - 1 + k.1, by omega⟩) * Polynomial.X ^ k.1
  have hAdeg : A.natDegree ≤ d - 2 := by
    refine natDegree_sum_le_of_forall Finset.univ _ (d - 2) (fun i _ => ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans (by omega))
  have hBdeg : B.natDegree ≤ d - 1 := by
    refine natDegree_sum_le_of_forall Finset.univ _ (d - 1) (fun k _ => ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans (by omega))
  have hcoeff : ∀ j : Fin (2 * d - 1),
      (A * F + B * G).coeff j.1 = Matrix.vecMul v (sylvesterMatrix d F G) j := by
    intro j
    simp only [Polynomial.coeff_add, Matrix.vecMul, dotProduct]
    have hsplit : ∑ i : Fin (2 * d - 1), v i * sylvesterMatrix d F G i j =
        (∑ i : Fin (d - 1), v ⟨i.1, by omega⟩ * (if i.1 ≤ j.1 then F.coeff (j.1 - i.1) else 0)) +
        (∑ k : Fin d, v ⟨d - 1 + k.1, by omega⟩ * (if k.1 ≤ j.1 then G.coeff (j.1 - k.1) else 0)) := by
      have h1 : (Finset.univ : Finset (Fin (2 * d - 1))) =
          (Finset.univ.filter (fun i : Fin (2 * d - 1) => i.1 < d - 1)) ∪
          (Finset.univ.filter (fun i : Fin (2 * d - 1) => ¬ i.1 < d - 1)) := by
        ext i; simp; omega
      rw [h1, Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      congr 1
      · refine Finset.sum_bij (fun (i : Fin (2 * d - 1)) (hi : i ∈ Finset.univ.filter (fun i : Fin (2 * d - 1) => i.1 < d - 1)) =>
            (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (d - 1))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i _; exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
        · intro i hi
          have hlt : i.1 < d - 1 := (Finset.mem_filter.mp hi).2
          simp [sylvesterMatrix, hlt]
      · refine Finset.sum_bij (fun (i : Fin (2 * d - 1)) (hi : i ∈ Finset.univ.filter (fun i : Fin (2 * d - 1) => ¬ i.1 < d - 1)) =>
            (⟨i.1 - (d - 1), by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin d)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb h
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hval : a.1 - (d - 1) = b.1 - (d - 1) := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro k _
          refine ⟨⟨d - 1 + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          apply Fin.ext; dsimp; omega
        · intro i hi
          have hge : ¬ i.1 < d - 1 := (Finset.mem_filter.mp hi).2
          have hadd : d - 1 + (i.1 - (d - 1)) = i.1 := by omega
          simp only [sylvesterMatrix, hge, ↓reduceIte]
          congr 2
          exact Fin.ext hadd.symm
    rw [hsplit]
    congr 1
    · simp only [A, Finset.sum_mul, finset_sum_coeff_poly]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    · simp only [B, Finset.sum_mul, finset_sum_coeff_poly]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  constructor
  · intro hv
    ext m
    rw [Polynomial.coeff_zero]
    by_cases hm : m < 2 * d - 1
    · rw [hcoeff ⟨m, hm⟩, hv]; rfl
    · have hdegAF : (A * F).natDegree < m := by
        by_cases hA0 : A = 0
        · simp [hA0]; omega
        · have hd2 : 2 ≤ d := by
            by_contra hlt
            apply hA0
            simp only [A]
            exact Finset.sum_eq_zero (fun i _ => absurd i.2 (by omega))
          exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
      have hdegBG : (B * G).natDegree < m := by
        by_cases hB0 : B = 0
        · simp [hB0]; omega
        · exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
      rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hdegAF,
        Polynomial.coeff_eq_zero_of_natDegree_lt hdegBG, add_zero]
  · intro h0
    ext j
    rw [← hcoeff j, h0, Polynomial.coeff_zero]; rfl

lemma sylvesterDet_natDegree_le {d : ℕ} (hd : 1 ≤ d) (F : Polynomial (Polynomial ℝ))
    (hFtd : HasTotalDegLe F d) :
    (sylvesterMatrix d F F.derivative).det.natDegree ≤ d * (d - 1) := by
  have hF'td : ∀ j, (F.derivative.coeff j).natDegree ≤ d - 1 - j := by
    intro j
    rw [Polynomial.coeff_derivative]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 := hFtd.2 (j + 1)
    have h2 : ((j : Polynomial ℝ) + 1).natDegree = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, Polynomial.natDegree_natCast]
    omega
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall Finset.univ _ (d * (d - 1)) (fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  by_cases hprod0 : ∏ i : Fin (2 * d - 1), sylvesterMatrix d F F.derivative (σ i) i = 0
  · rw [hprod0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · have hne : ∀ i : Fin (2 * d - 1), sylvesterMatrix d F F.derivative (σ i) i ≠ 0 := by
      intro i h0
      exact hprod0 (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hterm_le : ∀ i : Fin (2 * d - 1),
        (sylvesterMatrix d F F.derivative (σ i) i).natDegree + i.1 ≤
          (σ i).1 + (if (σ i).1 < d - 1 then d else 0) := by
      intro i
      have hi := hne i
      unfold sylvesterMatrix at hi ⊢
      by_cases hlt : (σ i).1 < d - 1
      · simp only [hlt, ↓reduceIte] at hi ⊢
        by_cases hle : (σ i).1 ≤ i.1
        · simp only [hle, ↓reduceIte] at hi ⊢
          have h1 := hFtd.2 (i.1 - (σ i).1)
          have h2 : i.1 - (σ i).1 ≤ d := by
            by_contra hgt
            exact hi (Polynomial.coeff_eq_zero_of_natDegree_lt (hFtd.1.trans_lt (by omega)))
          omega
        · simp only [hle, ↓reduceIte] at hi; exact (hi rfl).elim
      · simp only [hlt, ↓reduceIte] at hi ⊢
        by_cases hle : (σ i).1 - (d - 1) ≤ i.1
        · simp only [hle, ↓reduceIte] at hi ⊢
          have h1 := hF'td (i.1 - ((σ i).1 - (d - 1)))
          have h2 : i.1 - ((σ i).1 - (d - 1)) ≤ d - 1 := by
            by_contra hgt
            have hdeg' : F.derivative.natDegree ≤ d - 1 :=
              (Polynomial.natDegree_derivative_le (p := F)).trans (Nat.sub_le_sub_right hFtd.1 1)
            exact hi (Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg'.trans_lt (by omega)))
          omega
        · simp only [hle, ↓reduceIte] at hi; exact (hi rfl).elim
    have hsum_deg :
        (∏ i : Fin (2 * d - 1), sylvesterMatrix d F F.derivative (σ i) i).natDegree +
          ∑ i : Fin (2 * d - 1), i.1 ≤
        (∑ i : Fin (2 * d - 1), (σ i).1) +
          ∑ i : Fin (2 * d - 1), (if (σ i).1 < d - 1 then d else 0) := by
      calc (∏ i : Fin (2 * d - 1), sylvesterMatrix d F F.derivative (σ i) i).natDegree +
            ∑ i : Fin (2 * d - 1), i.1
          ≤ (∑ i : Fin (2 * d - 1), (sylvesterMatrix d F F.derivative (σ i) i).natDegree) +
            ∑ i : Fin (2 * d - 1), i.1 :=
            Nat.add_le_add_right (Polynomial.natDegree_prod_le _ _) _
        _ = ∑ i : Fin (2 * d - 1), ((sylvesterMatrix d F F.derivative (σ i) i).natDegree + i.1) := by
            rw [Finset.sum_add_distrib]
        _ ≤ ∑ i : Fin (2 * d - 1), ((σ i).1 + (if (σ i).1 < d - 1 then d else 0)) :=
            Finset.sum_le_sum (fun i _ => hterm_le i)
        _ = (∑ i : Fin (2 * d - 1), (σ i).1) +
            ∑ i : Fin (2 * d - 1), (if (σ i).1 < d - 1 then d else 0) :=
            Finset.sum_add_distrib
    have hperm_sum : ∑ i : Fin (2 * d - 1), (σ i).1 = ∑ i : Fin (2 * d - 1), i.1 :=
      Equiv.sum_comp σ (fun i : Fin (2 * d - 1) => i.1)
    have hcnt_sum : ∑ i : Fin (2 * d - 1), (if (σ i).1 < d - 1 then d else 0) = d * (d - 1) := by
      rw [Equiv.sum_comp σ (fun i : Fin (2 * d - 1) => if i.1 < d - 1 then d else 0)]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
      refine (Finset.card_bij (fun (i : Fin (2 * d - 1)) hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (d - 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)).trans
        (Fintype.card_fin (d - 1))
    omega

lemma sylvesterDet_ne_zero_of_squarefree {d : ℕ} (hd : 1 ≤ d)
    (F : Polynomial (Polynomial ℝ)) (hFmon : F.Monic) (hFdeg : F.natDegree = d)
    (hsq : Squarefree F) :
    (sylvesterMatrix d F F.derivative).det ≠ 0 := by
  intro hdet0
  let K := FractionRing (Polynomial ℝ)
  let ι : Polynomial ℝ →+* K := algebraMap (Polynomial ℝ) K
  let MK := (sylvesterMatrix d F F.derivative).map ι
  have hMKdet : MK.det = 0 := by
    show (ι.mapMatrix (sylvesterMatrix d F F.derivative)).det = 0
    rw [← RingHom.map_det ι, hdet0, map_zero]
  have hMKtdet : MK.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hMKdet
  obtain ⟨vK, hvKne, hvK0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMKtdet
  have hvK_vec : Matrix.vecMul vK MK = 0 := by
    ext j
    have := congrFun hvK0 j
    simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using this
  obtain ⟨denom, hdenom⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (Polynomial ℝ))
    (Finset.univ.image vK)
  let v : Fin (2 * d - 1) → Polynomial ℝ := fun i =>
    (hdenom (vK i) (Finset.mem_image_of_mem vK (Finset.mem_univ i))).choose
  have hv_spec : ∀ i, ι (v i) = ι (denom : Polynomial ℝ) * vK i := fun i => by
    have hsp := (hdenom (vK i) (Finset.mem_image_of_mem vK (Finset.mem_univ i))).choose_spec
    simpa [v, ι, Algebra.smul_def] using hsp
  have hvne : v ≠ 0 := by
    intro h0
    apply hvKne
    ext i
    have h1 := hv_spec i
    rw [h0, Pi.zero_apply, map_zero] at h1
    have hdn : ι (denom : Polynomial ℝ) ≠ 0 :=
      (map_ne_zero_iff ι (IsFractionRing.injective (Polynomial ℝ) K)).mpr (nonZeroDivisors.ne_zero denom.2)
    exact (mul_eq_zero.mp h1.symm).resolve_left hdn
  have hv0 : Matrix.vecMul v (sylvesterMatrix d F F.derivative) = 0 := by
    funext j
    apply IsFractionRing.injective (Polynomial ℝ) K
    rw [Pi.zero_apply, map_zero]
    have hmap : ι (Matrix.vecMul v (sylvesterMatrix d F F.derivative) j) =
        ι (denom : Polynomial ℝ) * Matrix.vecMul vK MK j := by
      simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum, hv_spec, MK, Matrix.map_apply]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hmap, hvK_vec, Pi.zero_apply, mul_zero]
  have hF'deg : F.derivative.natDegree ≤ d - 1 :=
    (Polynomial.natDegree_derivative_le (p := F)).trans (by omega)
  have hAB0 := (sylvesterMatrix_vecMul_eq_zero_iff hd F F.derivative (le_of_eq hFdeg) hF'deg v).mp hv0
  let A : Polynomial (Polynomial ℝ) := ∑ i : Fin (d - 1), Polynomial.C (v ⟨i.1, by omega⟩) * Polynomial.X ^ i.1
  let B : Polynomial (Polynomial ℝ) := ∑ k : Fin d, Polynomial.C (v ⟨d - 1 + k.1, by omega⟩) * Polynomial.X ^ k.1
  have hBne : B ≠ 0 := by
    intro hB0
    have hA0 : A = 0 := by
      have hAF : A * F = 0 := by simpa [A, B, hB0] using hAB0
      exact (mul_eq_zero.mp hAF).resolve_right hFmon.ne_zero
    apply hvne
    ext ⟨m, hm⟩
    by_cases hlt : m < d - 1
    · have hcoeffA : A.coeff m = v ⟨m, hm⟩ := by
        simp only [A, finset_sum_coeff_poly]
        rw [Finset.sum_eq_single (⟨m, hlt⟩ : Fin (d - 1))]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro i _ hne
          have : i.1 ≠ m := fun h => hne (Fin.ext h)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm this]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [← hcoeffA, hA0, Polynomial.coeff_zero]; rfl
    · have hcoeffB : B.coeff (m - (d - 1)) = v ⟨m, hm⟩ := by
        simp only [B, finset_sum_coeff_poly]
        rw [Finset.sum_eq_single (⟨m - (d - 1), by omega⟩ : Fin d)]
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
          congr 1; apply Fin.ext; dsimp; omega
        · intro k _ hne
          have : k.1 ≠ m - (d - 1) := fun h => hne (Fin.ext h)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm this]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [← hcoeffB, hB0, Polynomial.coeff_zero]; rfl
  have hBdeg : B.natDegree < d := by
    have hle : B.natDegree ≤ d - 1 :=
      natDegree_sum_le_of_forall Finset.univ _ (d - 1) (fun k _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans (by omega)))
    omega
  have hnotdvd : ¬ (F ∣ B) := fun hdvd =>
    not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hBne) (by omega)
  have hex_irr : ∃ p : Polynomial (Polynomial ℝ), Irreducible p ∧ p ∣ F ∧ ¬ (p ∣ B) := by
    by_contra hall
    push Not at hall
    have hF_dvd_B : F ∣ B := by
      have hfac := UniqueFactorizationMonoid.factors_prod hFmon.ne_zero
      rw [← hfac.dvd_iff_dvd_left]
      have hprod_eq : (UniqueFactorizationMonoid.factors F).toList.prod = (UniqueFactorizationMonoid.factors F).prod := by
        simp
      rw [← hprod_eq]
      have hsq_prod : Squarefree (UniqueFactorizationMonoid.factors F).toList.prod := by
        rw [hprod_eq]
        exact hfac.squarefree_iff.mpr hsq
      have hlist_dvd : ∀ L : List (Polynomial (Polynomial ℝ)),
          (∀ p ∈ L, Prime p) → Squarefree L.prod → (∀ p ∈ L, p ∣ B) → L.prod ∣ B := by
        intro L
        induction L with
        | nil => intro _ _ _; exact one_dvd B
        | cons x xs ihL =>
          intro hpr hsqL hdvd
          rw [List.prod_cons] at hsqL ⊢
          have hxP : Prime x := hpr x List.mem_cons_self
          have hxs_dvd : xs.prod ∣ B :=
            ihL (fun p hp => hpr p (List.mem_cons_of_mem x hp)) hsqL.of_mul_right
              (fun p hp => hdvd p (List.mem_cons_of_mem x hp))
          have hx_dvd : x ∣ B := hdvd x List.mem_cons_self
          rcases hxs_dvd with ⟨c, hc⟩
          have hx_not_xs : ¬ (x ∣ xs.prod) := fun hxd =>
            hxP.irreducible.not_isUnit (hsqL x (mul_dvd_mul_left x hxd))
          have hx_c : x ∣ c := (hxP.dvd_mul.mp (hc ▸ hx_dvd)).resolve_left hx_not_xs
          rcases hx_c with ⟨k, rfl⟩
          exact ⟨k, by rw [hc]; ring⟩
      exact hlist_dvd _
        (fun p hp => UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toList.mp hp)))
        hsq_prod
        (fun p hp => hall p (UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toList.mp hp))
          (dvd_trans (Multiset.dvd_prod (Multiset.mem_toList.mp hp)) hfac.dvd))
    exact hnotdvd hF_dvd_B
  obtain ⟨p, hp_irr, hp_dvd_F, hp_not_B⟩ := hex_irr
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hp_dvd_BF' : p ∣ B * F.derivative := by
    have : B * F.derivative = -(A * F) := eq_neg_of_add_eq_zero_right hAB0
    rw [this]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hp_dvd_F A)
  have hp_dvd_F' : p ∣ F.derivative := (hp_prime.dvd_mul.mp hp_dvd_BF').resolve_left hp_not_B
  rcases hp_dvd_F with ⟨Q, hQ⟩
  have hp_not_Q : ¬ (p ∣ Q) := fun h =>
    hp_irr.not_isUnit (hsq p (by rw [hQ]; exact mul_dvd_mul_left p h))
  have hp_dvd_p'Q : p ∣ p.derivative * Q := by
    have hF'eq : F.derivative = p.derivative * Q + p * Q.derivative := by
      rw [hQ, Polynomial.derivative_mul]
    rw [hF'eq] at hp_dvd_F'
    exact (dvd_add_left (dvd_mul_right p Q.derivative)).mp hp_dvd_F'
  have hp_dvd_p' : p ∣ p.derivative := (hp_prime.dvd_mul.mp hp_dvd_p'Q).resolve_right hp_not_Q
  obtain ⟨a, ha0, hpmon⟩ := monic_factor_of_dvd_monic hFmon ⟨Q, hQ⟩
  have hp_deg_pos : 1 ≤ p.natDegree := by
    by_contra h0
    have hp0 : p.natDegree = 0 := by omega
    have h1 : (Polynomial.C (Polynomial.C a) * p).natDegree = 0 :=
      Nat.le_zero.mp ((Polynomial.natDegree_C_mul_le _ _).trans (by omega))
    have h2 : Polynomial.C (Polynomial.C a) * p = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hpmon h1
    exact hp_irr.not_isUnit (IsUnit.of_mul_eq_one (Polynomial.C (Polynomial.C a)) (by rw [mul_comm]; exact h2))
  have hp'_ne : p.derivative ≠ 0 := by
    intro h0
    have hc : p.derivative.coeff (p.natDegree - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hp_deg_pos] at hc
    have hcast_ne : ((p.natDegree - 1 : ℕ) : Polynomial ℝ) + 1 ≠ 0 := by
      have h1 : ((p.natDegree - 1 : ℕ) : Polynomial ℝ) + 1 = ((p.natDegree : ℕ) : Polynomial ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hp_deg_pos
      rw [h1]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hlc0 : p.leadingCoeff = 0 := (mul_eq_zero.mp hc).resolve_right hcast_ne
    exact hp_irr.ne_zero (Polynomial.leadingCoeff_eq_zero.mp hlc0)
  have hp'_lt : p.derivative.natDegree < p.natDegree :=
    Polynomial.natDegree_derivative_lt (by omega)
  exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hp_dvd_p' hp'_ne) hp'_lt

/-- If a matrix `M(x)` over `ℝ[X]` has `g` linearly independent vectors in `ker(M(x₀)ᵀ)` over `ℝ`,
    then `(X - C x₀)^g ∣ M.det`. -/
lemma pow_X_sub_C_dvd_det_of_ker_dim {n g : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (x₀ : ℝ) (v : Fin g → (Fin n → ℝ))
    (hv_li : LinearIndependent ℝ v)
    (hv_ker : ∀ r : Fin g, Matrix.vecMul (v r) (M.map (Polynomial.evalRingHom x₀)) = 0) :
    (Polynomial.X - Polynomial.C x₀) ^ g ∣ M.det := by
  classical
  have hg_le : g ≤ n := by
    have h1 := hv_li.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at h1
    exact h1
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range v)
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  let bW : Module.Basis (Fin g) ℝ W := Module.Basis.span hv_li
  have hfinU : Module.finrank ℝ U = n - g := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hU
    have hW : Module.finrank ℝ W = g := by
      rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
    have htot : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    omega
  let bU : Module.Basis (Fin (n - g)) ℝ U :=
    (Module.finBasis ℝ U).reindex (Fintype.equivFinOfCardEq (by simp [hfinU]))
  let eIdx : Fin g ⊕ Fin (n - g) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hg_le))
  let bAll : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    ((bW.prod bU).map (Submodule.prodEquivOfIsCompl W U hU)).reindex eIdx
  let P : Matrix (Fin n) (Fin n) ℝ := fun i j => bAll i j
  have hPdet : P.det ≠ 0 := by
    have hli : LinearIndependent ℝ P := bAll.linearIndependent
    intro h0
    have htdet : P.transpose.det = 0 := by rw [Matrix.det_transpose]; exact h0
    obtain ⟨w, hwne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htdet
    have hlin : ∑ i : Fin n, w i • P i = 0 := by
      ext j
      have := congrFun hw0 j
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    exact hwne (funext (Fintype.linearIndependent_iff.mp hli w hlin))
  have hProw : ∀ r : Fin g, P (eIdx (Sum.inl r)) = v r := by
    intro r
    ext j
    have h1 : (bW r : Fin n → ℝ) = v r := congrArg Subtype.val (Module.Basis.span_apply hv_li r)
    simpa [P, bAll] using congrFun h1 j
  let N : Matrix (Fin n) (Fin n) (Polynomial ℝ) := P.map Polynomial.C * M
  have hNdet : N.det = Polynomial.C P.det * M.det := by
    show (Polynomial.C.mapMatrix P * M).det = Polynomial.C P.det * M.det
    rw [Matrix.det_mul, ← RingHom.map_det Polynomial.C]
  have hNdiv : ∀ r : Fin g, ∀ j : Fin n,
      (Polynomial.X - Polynomial.C x₀) ∣ N (eIdx (Sum.inl r)) j := by
    intro r j
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have heval : (N (eIdx (Sum.inl r)) j).eval x₀ =
        Matrix.vecMul (v r) (M.map (Polynomial.evalRingHom x₀)) j := by
      simp only [N, Matrix.mul_apply, Matrix.map_apply, polynomial_eval_finset_sum,
        Polynomial.eval_mul, Polynomial.eval_C, Matrix.vecMul, dotProduct, hProw r]
      rfl
    rw [heval, hv_ker r]; rfl
  have hdivN : (Polynomial.X - Polynomial.C x₀) ^ g ∣ N.det := by
    rw [Matrix.det_apply]
    refine Finset.dvd_sum fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine dvd_mul_of_dvd_right ?_ _
    let S : Finset (Fin n) := Finset.univ.image (fun r : Fin g => eIdx (Sum.inl r))
    have hprod_split : ∏ i : Fin n, N (σ i) i =
        (∏ i ∈ Finset.univ.filter (fun i => σ i ∈ S), N (σ i) i) *
        (∏ i ∈ Finset.univ.filter (fun i => σ i ∉ S), N (σ i) i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => σ i ∈ S)]
    rw [hprod_split]
    refine dvd_mul_of_dvd_left ?_ _
    have hcard : (Finset.univ.filter (fun i : Fin n => σ i ∈ S)).card = g := by
      symm
      refine (Fintype.card_fin g).symm.trans ?_
      refine Finset.card_bij (fun (r : Fin g) _ => σ.symm (eIdx (Sum.inl r)))
        (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩)
        (fun a _ b _ h => Sum.inl.inj (eIdx.injective (σ.symm.injective h)))
        (fun i hi => by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hi).2 with ⟨r, _, hr⟩
          exact ⟨r, Finset.mem_univ _, by rw [hr]; simp⟩)
    have hpow : (Polynomial.X - Polynomial.C x₀) ^ (Finset.univ.filter (fun i : Fin n => σ i ∈ S)).card ∣
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => σ i ∈ S), N (σ i) i := by
      rw [← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi => ?_
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hi).2 with ⟨r, _, hr⟩
      rw [← hr]
      exact hNdiv r i
    rwa [hcard] at hpow
  rw [hNdet] at hdivN
  rcases hdivN with ⟨q, hq⟩
  exact ⟨Polynomial.C (P.det)⁻¹ * q, by
    calc M.det = Polynomial.C (P.det)⁻¹ * (Polynomial.C P.det * M.det) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hPdet, map_one, one_mul]
      _ = Polynomial.C (P.det)⁻¹ * ((Polynomial.X - Polynomial.C x₀) ^ g * q) := by rw [hq]
      _ = (Polynomial.X - Polynomial.C x₀) ^ g * (Polynomial.C (P.det)⁻¹ * q) := by ring⟩

private lemma sylvesterDet_ker_vec_linIndep {d g : ℕ} (hd : 1 ≤ d) (hg_le : g ≤ d - 1)
    (q1 q2 : Polynomial ℝ) (hq1_ne : q1 ≠ 0) (hq1_deg : q1.natDegree = d - g) :
    LinearIndependent ℝ (fun (r : Fin g) (i : Fin (2 * d - 1)) =>
      if i.1 < d - 1 then (Polynomial.X ^ r.1 * q2).coeff i.1
      else -(Polynomial.X ^ r.1 * q1).coeff (i.1 - (d - 1))) := by
  let v : Fin g → (Fin (2 * d - 1) → ℝ) := fun r i =>
    if i.1 < d - 1 then (Polynomial.X ^ r.1 * q2).coeff i.1
    else -(Polynomial.X ^ r.1 * q1).coeff (i.1 - (d - 1))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  push Not at hnot
  let S := Finset.univ.filter (fun r : Fin g => c r ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨r, hr⟩ := hnot; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  let rmax := S.max' hSne
  have hrmax_ne : c rmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  let idx : Fin (2 * d - 1) := ⟨(d - 1) + (rmax.1 + q1.natDegree), by omega⟩
  have hsum0 : (∑ r : Fin g, c r • v r) idx = 0 := by rw [hc]; rfl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum0
  have hval : ∑ r : Fin g, c r * v r idx = -(c rmax * q1.leadingCoeff) := by
    rw [Finset.sum_eq_single rmax]
    · simp only [v, idx, show ¬ ((d - 1) + (rmax.1 + q1.natDegree) < d - 1) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      rw [add_comm rmax.1 q1.natDegree, Polynomial.coeff_X_pow_mul, Polynomial.leadingCoeff]; ring
    · intro r _ hne
      by_cases hcr : c r = 0
      · simp [hcr]
      · have hr_le : r ≤ rmax := Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩)
        have hr_lt : r.1 < rmax.1 := lt_of_le_of_ne hr_le (fun h => hne (Fin.ext h))
        simp only [v, idx, show ¬ ((d - 1) + (rmax.1 + q1.natDegree) < d - 1) by omega, ↓reduceIte,
          Nat.add_sub_cancel_left]
        have hdeg_lt : (Polynomial.X ^ r.1 * q1).natDegree < rmax.1 + q1.natDegree := by
          refine (Polynomial.natDegree_mul_le).trans_lt ?_
          have := Polynomial.natDegree_X_pow_le (R := ℝ) r.1
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, neg_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hval, neg_eq_zero, mul_eq_zero] at hsum0
  exact hrmax_ne (hsum0.resolve_right (Polynomial.leadingCoeff_ne_zero.mpr hq1_ne))

private lemma sylvesterDet_ker_vec_mul {d g : ℕ} (hd : 1 ≤ d) (hg_le : g ≤ d - 1)
    (F : Polynomial (Polynomial ℝ)) (x₀ : ℝ) (h q1 q2 : Polynomial ℝ)
    (hf₀_deg : (F.map (Polynomial.evalRingHom x₀)).natDegree = d)
    (hq1 : F.map (Polynomial.evalRingHom x₀) = h * q1)
    (hq2 : (F.map (Polynomial.evalRingHom x₀)).derivative = h * q2)
    (hq1_deg : q1.natDegree = d - g) (hq2_deg : q2.natDegree ≤ d - 1 - g) :
    ∀ r : Fin g, Matrix.vecMul
      (fun i : Fin (2 * d - 1) =>
        if i.1 < d - 1 then (Polynomial.X ^ r.1 * q2).coeff i.1
        else -(Polynomial.X ^ r.1 * q1).coeff (i.1 - (d - 1)))
      ((sylvesterMatrix d F F.derivative).map (Polynomial.evalRingHom x₀)) = 0 := by
  intro r
  let f₀ := F.map (Polynomial.evalRingHom x₀)
  change f₀.natDegree = d at hf₀_deg
  let v : Fin (2 * d - 1) → ℝ := fun i =>
    if i.1 < d - 1 then (Polynomial.X ^ r.1 * q2).coeff i.1
    else -(Polynomial.X ^ r.1 * q1).coeff (i.1 - (d - 1))
  have hf₀'_eq : F.derivative.map (Polynomial.evalRingHom x₀) = f₀.derivative :=
    (Polynomial.derivative_map F (Polynomial.evalRingHom x₀)).symm
  rw [sylvesterMatrix_map, hf₀'_eq]
  rw [sylvesterMatrix_vecMul_eq_zero_iff hd f₀ f₀.derivative (le_of_eq hf₀_deg)
    ((Polynomial.natDegree_derivative_le (p := f₀)).trans (by omega))]
  have hA : ∑ i : Fin (d - 1), Polynomial.C (v ⟨i.1, by omega⟩) * Polynomial.X ^ i.1 =
      Polynomial.X ^ r.1 * q2 := by
    ext m
    rw [finset_sum_coeff_poly]
    by_cases hm : m < d - 1
    · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (d - 1))]
      · simp [v, hm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro i _ hne
        have : i.1 ≠ m := fun h => hne (Fin.ext h)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm this]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · symm
        by_cases hq20 : q2 = 0
        · simp [hq20]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt
            ((Polynomial.natDegree_mul_le).trans_lt (by have := Polynomial.natDegree_X_pow_le (R := ℝ) r.1; omega))
      · intro i _
        have : i.1 ≠ m := by omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm this]
  have hB : ∑ k : Fin d, Polynomial.C (v ⟨d - 1 + k.1, by omega⟩) * Polynomial.X ^ k.1 =
      -(Polynomial.X ^ r.1 * q1) := by
    ext m
    rw [finset_sum_coeff_poly]
    by_cases hm : m < d
    · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin d)]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_one, v, show ¬ (d - 1 + m < d - 1) by omega, ↓reduceIte,
          Nat.add_sub_cancel_left, Polynomial.coeff_neg]
      · intro k _ hne
        have : k.1 ≠ m := fun h => hne (Fin.ext h)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm this]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · symm
        rw [Polynomial.coeff_neg, neg_eq_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_mul_le).trans_lt (by have := Polynomial.natDegree_X_pow_le (R := ℝ) r.1; omega))
      · intro k _
        have : k.1 ≠ m := by omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm this]
  rw [hA, hB]
  calc Polynomial.X ^ r.1 * q2 * f₀ + -(Polynomial.X ^ r.1 * q1) * f₀.derivative
      = Polynomial.X ^ r.1 * q2 * (h * q1) - Polynomial.X ^ r.1 * q1 * (h * q2) := by
        rw [← hq1, ← hq2]; ring
    _ = 0 := by ring

/-- At any `x₀ ∈ ℝ`, `(X - C x₀)^g ∣ sylvesterDet F F'` where `g = deg(gcd(f₀, f₀'))`. -/
lemma sylvesterDet_dvd_pow_gcd {d : ℕ} (hd : 1 ≤ d) (F : Polynomial (Polynomial ℝ))
    (hFmon : F.Monic) (hFdeg : F.natDegree = d) (x₀ : ℝ) :
    let f₀ := F.map (Polynomial.evalRingHom x₀)
    (Polynomial.X - Polynomial.C x₀) ^ (EuclideanDomain.gcd f₀ f₀.derivative).natDegree ∣
      (sylvesterMatrix d F F.derivative).det := by
  intro f₀
  let h := EuclideanDomain.gcd f₀ f₀.derivative
  let g := h.natDegree
  have hf₀_mon : f₀.Monic := hFmon.map (Polynomial.evalRingHom x₀)
  have hf₀_deg : f₀.natDegree = d := by
    rw [hFmon.natDegree_map, hFdeg]
  have hf₀'_eq : F.derivative.map (Polynomial.evalRingHom x₀) = f₀.derivative :=
    (Polynomial.derivative_map F (Polynomial.evalRingHom x₀)).symm
  have hh_ne : h ≠ 0 := by
    intro h0
    have hdvd : h ∣ f₀ := EuclideanDomain.gcd_dvd_left f₀ f₀.derivative
    rw [h0, zero_dvd_iff] at hdvd
    exact hf₀_mon.ne_zero hdvd
  rcases EuclideanDomain.gcd_dvd_left f₀ f₀.derivative with ⟨q1, hq1⟩
  rcases EuclideanDomain.gcd_dvd_right f₀ f₀.derivative with ⟨q2, hq2⟩
  have hq1_ne : q1 ≠ 0 := fun h0 => hf₀_mon.ne_zero (by rw [hq1, h0, mul_zero])
  have hq1_deg : q1.natDegree = d - g := by
    have := Polynomial.natDegree_mul hh_ne hq1_ne
    rw [← hq1, hf₀_deg] at this; omega
  have hq2_deg : q2.natDegree ≤ d - 1 - g := by
    by_cases hq20 : q2 = 0
    · simp [hq20]
    · have h1 := Polynomial.natDegree_mul hh_ne hq20
      have h2 : f₀.derivative.natDegree ≤ d - 1 :=
        (Polynomial.natDegree_derivative_le (p := f₀)).trans (by omega)
      rw [← hq2] at h1; omega
  have hg_le : g ≤ d - 1 := by
    have hf₀'_ne : f₀.derivative ≠ 0 := by
      intro h0
      have hc : f₀.derivative.coeff (d - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hd, ← hf₀_deg, ← Polynomial.leadingCoeff, hf₀_mon.leadingCoeff, one_mul] at hc
      rw [hf₀_deg] at hc
      have : (((d - 1 : ℕ) : ℝ) + 1) = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
      rw [this] at hc
      exact (Nat.cast_ne_zero.mpr (by omega)) hc
    exact (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right f₀ f₀.derivative) hf₀'_ne).trans
      ((Polynomial.natDegree_derivative_le (p := f₀)).trans (by omega))
  let v : Fin g → (Fin (2 * d - 1) → ℝ) := fun r i =>
    if i.1 < d - 1 then
      (Polynomial.X ^ r.1 * q2).coeff i.1
    else
      -(Polynomial.X ^ r.1 * q1).coeff (i.1 - (d - 1))
  have hv_li : LinearIndependent ℝ v :=
    sylvesterDet_ker_vec_linIndep hd hg_le q1 q2 hq1_ne hq1_deg
  have hv_ker : ∀ r : Fin g, Matrix.vecMul (v r) ((sylvesterMatrix d F F.derivative).map (Polynomial.evalRingHom x₀)) = 0 :=
    sylvesterDet_ker_vec_mul hd hg_le F x₀ h q1 q2 hf₀_deg hq1 hq2 hq1_deg hq2_deg
  exact pow_X_sub_C_dvd_det_of_ker_dim (sylvesterMatrix d F F.derivative) x₀ v hv_li hv_ker

lemma excess_rootMultiplicity_le_gcd_natDegree (f : Polynomial ℝ) (hf : f ≠ 0) :
    ∑ y ∈ f.roots.toFinset, (f.rootMultiplicity y - 1) ≤
      (EuclideanDomain.gcd f f.derivative).natDegree := by
  classical
  let g := EuclideanDomain.gcd f f.derivative
  have hg_ne : g ≠ 0 := by
    intro h0
    have hd := EuclideanDomain.gcd_dvd_left f f.derivative
    change g ∣ f at hd; rw [h0, zero_dvd_iff] at hd; exact hf hd
  have hdvd_each : ∀ y ∈ f.roots.toFinset,
      (Polynomial.X - Polynomial.C y) ^ (f.rootMultiplicity y - 1) ∣ g := by
    intro y _
    apply EuclideanDomain.dvd_gcd
    · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le _ 1)) (Polynomial.pow_rootMultiplicity_dvd f y)
    · by_cases hm : f.rootMultiplicity y ≤ 1
      · have : f.rootMultiplicity y - 1 = 0 := by omega
        rw [this, pow_zero]; exact one_dvd _
      · rcases Polynomial.pow_rootMultiplicity_dvd f y with ⟨q, hq⟩
        have hderiv : f.derivative =
            (Polynomial.X - Polynomial.C y) ^ (f.rootMultiplicity y - 1) *
              (Polynomial.C (f.rootMultiplicity y : ℝ) * q +
                (Polynomial.X - Polynomial.C y) * q.derivative) := by
          have hpow : (Polynomial.X - Polynomial.C y) ^ f.rootMultiplicity y =
              (Polynomial.X - Polynomial.C y) ^ (f.rootMultiplicity y - 1) *
                (Polynomial.X - Polynomial.C y) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          conv_lhs => rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
          simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
            sub_zero, mul_one, Polynomial.C_eq_natCast]
          conv_lhs => rw [hpow]
          ring
        exact ⟨_, hderiv⟩
  have hprod_dvd : ∏ y ∈ f.roots.toFinset, (Polynomial.X - Polynomial.C y) ^ (f.rootMultiplicity y - 1) ∣ g := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd_each
    intro a _ b _ hab
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow
  have hdeg_prod : (∏ y ∈ f.roots.toFinset, (Polynomial.X - Polynomial.C y) ^ (f.rootMultiplicity y - 1)).natDegree =
      ∑ y ∈ f.roots.toFinset, (f.rootMultiplicity y - 1) := by
    rw [Polynomial.natDegree_prod _ _ (fun y _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero y))]
    apply Finset.sum_congr rfl
    intro y _
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rw [← hdeg_prod]
  exact Polynomial.natDegree_le_of_dvd hprod_dvd hg_ne

lemma sum_excess_rootMultiplicity_le {d : ℕ} (hd : 1 ≤ d) (F : Polynomial (Polynomial ℝ))
    (hFmon : F.Monic) (hFdeg : F.natDegree = d) (hFtd : HasTotalDegLe F d)
    (hsq : Squarefree F) :
    let R := (sylvesterMatrix d F F.derivative).det
    ∑ x₀ ∈ R.roots.toFinset,
      ∑ y ∈ (F.map (Polynomial.evalRingHom x₀)).roots.toFinset,
        ((F.map (Polynomial.evalRingHom x₀)).rootMultiplicity y - 1) ≤ d * (d - 1) := by
  classical
  intro R
  have hRne : R ≠ 0 := sylvesterDet_ne_zero_of_squarefree hd F hFmon hFdeg hsq
  have hRdeg : R.natDegree ≤ d * (d - 1) := sylvesterDet_natDegree_le hd F hFtd
  have hle_mult : ∀ x₀ ∈ R.roots.toFinset,
      ∑ y ∈ (F.map (Polynomial.evalRingHom x₀)).roots.toFinset,
        ((F.map (Polynomial.evalRingHom x₀)).rootMultiplicity y - 1) ≤ R.rootMultiplicity x₀ := by
    intro x₀ _
    let f₀ := F.map (Polynomial.evalRingHom x₀)
    have hf₀_ne : f₀ ≠ 0 := (hFmon.map (Polynomial.evalRingHom x₀)).ne_zero
    calc ∑ y ∈ f₀.roots.toFinset, (f₀.rootMultiplicity y - 1)
        ≤ (EuclideanDomain.gcd f₀ f₀.derivative).natDegree :=
          excess_rootMultiplicity_le_gcd_natDegree f₀ hf₀_ne
      _ ≤ R.rootMultiplicity x₀ :=
          (Polynomial.le_rootMultiplicity_iff hRne).mpr
            (sylvesterDet_dvd_pow_gcd hd F hFmon hFdeg x₀)
  calc ∑ x₀ ∈ R.roots.toFinset,
        ∑ y ∈ (F.map (Polynomial.evalRingHom x₀)).roots.toFinset,
          ((F.map (Polynomial.evalRingHom x₀)).rootMultiplicity y - 1)
      ≤ ∑ x₀ ∈ R.roots.toFinset, R.rootMultiplicity x₀ := Finset.sum_le_sum hle_mult
    _ = R.roots.card := by
        have : ∀ x₀, R.rootMultiplicity x₀ = R.roots.count x₀ := fun x₀ => (Polynomial.count_roots R).symm
        simp_rw [this]
        exact Multiset.toFinset_sum_count_eq R.roots
    _ ≤ R.natDegree := Polynomial.card_roots' R
    _ ≤ d * (d - 1) := hRdeg

/-! ### 5. Cauchy Root Bound, Repeated Rolle's Theorem, and Simple Root Continuity -/

lemma cauchy_root_bound_monic (f : Polynomial ℝ) (hf : f.Monic) (y : ℝ) (hy : f.eval y = 0) :
    |y| ≤ 1 + ∑ j ∈ Finset.range f.natDegree, |f.coeff j| := by
  by_cases h1 : |y| ≤ 1
  · linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range f.natDegree) => abs_nonneg (f.coeff j))]
  · push Not at h1
    have hypos : 0 < |y| := by linarith
    have heval : y ^ f.natDegree = - ∑ j ∈ Finset.range f.natDegree, f.coeff j * y ^ j := by
      have hsum := Polynomial.eval_eq_sum_range (p := f) y
      rw [Finset.sum_range_succ, ← Polynomial.leadingCoeff, hf.leadingCoeff, one_mul] at hsum
      linarith
    have habs : |y| ^ f.natDegree ≤ (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) * |y| ^ (f.natDegree - 1) := by
      rw [← abs_pow, heval, abs_neg]
      calc |∑ j ∈ Finset.range f.natDegree, f.coeff j * y ^ j|
          ≤ ∑ j ∈ Finset.range f.natDegree, |f.coeff j * y ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range f.natDegree, |f.coeff j| * |y| ^ j := by
            apply Finset.sum_congr rfl; intro j _; rw [abs_mul, abs_pow]
        _ ≤ ∑ j ∈ Finset.range f.natDegree, |f.coeff j| * |y| ^ (f.natDegree - 1) := by
            apply Finset.sum_le_sum; intro j hj
            have hlt : j < f.natDegree := Finset.mem_range.mp hj
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_of_lt h1) (by omega)) (abs_nonneg _)
        _ = (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) * |y| ^ (f.natDegree - 1) := by
            rw [Finset.sum_mul]
    have hdpos : 1 ≤ f.natDegree := by
      by_contra h0
      have hd0 : f.natDegree = 0 := by omega
      have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hd0
      rw [hf1, Polynomial.eval_one] at hy
      exact one_ne_zero hy
    have hpow_eq : |y| ^ f.natDegree = |y| * |y| ^ (f.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hdpos]
    rw [hpow_eq] at habs
    have hpos_pow : 0 < |y| ^ (f.natDegree - 1) := pow_pos hypos _
    have hle : |y| ≤ ∑ j ∈ Finset.range f.natDegree, |f.coeff j| :=
      le_of_mul_le_mul_right habs hpos_pow
    linarith

lemma uniform_root_bound_on_Icc (F : Polynomial (Polynomial ℝ)) (hFmon : F.Monic) (a b : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Set.Icc a b, ∀ y : ℝ, M ≤ |y| → evalXY F x y ≠ 0 := by
  by_cases hab : a ≤ b
  · let g : ℝ → ℝ := fun x => 1 + ∑ j ∈ Finset.range F.natDegree, |(F.coeff j).eval x|
    have hgc : Continuous g := by
      dsimp only [g]
      fun_prop
    obtain ⟨xM, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hgc.continuousOn
    refine ⟨g xM + 1, ?_, ?_⟩
    · have : 1 ≤ g xM := by
        dsimp [g]; linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range F.natDegree) => abs_nonneg ((F.coeff j).eval xM))]
      linarith
    · intro x hx y hy h0
      let fx := F.map (Polynomial.evalRingHom x)
      have hfx_mon : fx.Monic := hFmon.map (Polynomial.evalRingHom x)
      have hfx_deg : fx.natDegree = F.natDegree := hFmon.natDegree_map _
      have hbd := cauchy_root_bound_monic fx hfx_mon y h0
      rw [hfx_deg] at hbd
      have hgx : 1 + ∑ j ∈ Finset.range F.natDegree, |fx.coeff j| = g x := by
        simp [fx, g, Polynomial.coeff_map]
      rw [hgx] at hbd
      have hle : g x ≤ g xM := hmax hx
      linarith
  · refine ⟨1, zero_lt_one, fun x hx _ _ _ => absurd (le_trans hx.1 hx.2) hab⟩

lemma repeated_rolle_polynomial :
    ∀ c (f : Polynomial ℝ) (u v : ℝ) (r : Fin c → ℝ),
      StrictMono r → (∀ i, r i ∈ Set.Icc u v) → (∀ i, f.eval (r i) = 0) →
      ∀ l < c, ∃ w ∈ Set.Icc u v, (Polynomial.derivative^[l] f).eval w = 0 := by
  intro c
  induction c with
  | zero => intro _ _ _ _ _ _ _ l hl; omega
  | succ c ih =>
    intro f u v r hmono hmem hroot l hl
    cases l with
    | zero =>
      exact ⟨r ⟨0, Nat.zero_lt_succ c⟩, hmem _, hroot _⟩
    | succ l' =>
      have hrolle : ∀ i : Fin c, ∃ w ∈ Set.Ioo (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩),
          f.derivative.eval w = 0 := by
        intro i
        have hlt : r ⟨i.1, by omega⟩ < r ⟨i.1 + 1, by omega⟩ :=
          hmono (show (⟨i.1, by omega⟩ : Fin (c + 1)) < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self i.1)
        obtain ⟨w, hw, hdw⟩ := exists_deriv_eq_zero hlt f.continuous.continuousOn
          ((hroot ⟨i.1, by omega⟩).trans (hroot ⟨i.1 + 1, by omega⟩).symm)
        rw [Polynomial.deriv] at hdw
        exact ⟨w, hw, hdw⟩
      choose r' hr'_Ioo hr'_root using hrolle
      have hr'_mono : StrictMono r' := by
        intro i j hij
        calc r' i < r ⟨i.1 + 1, by omega⟩ := (hr'_Ioo i).2
          _ ≤ r ⟨j.1, by omega⟩ := hmono.monotone (show (⟨i.1 + 1, by omega⟩ : Fin (c + 1)) ≤ ⟨j.1, by omega⟩ from hij)
          _ < r' j := (hr'_Ioo j).1
      have hr'_mem : ∀ i : Fin c, r' i ∈ Set.Icc u v := by
        intro i
        exact ⟨le_trans (hmem ⟨i.1, by omega⟩).1 (le_of_lt (hr'_Ioo i).1),
               le_trans (le_of_lt (hr'_Ioo i).2) (hmem ⟨i.1 + 1, by omega⟩).2⟩
      obtain ⟨w, hw, hdw⟩ := ih f.derivative u v r' hr'_mono hr'_mem hr'_root l' (by omega)
      exact ⟨w, hw, by rwa [Function.iterate_succ_apply]⟩

lemma le_rootMultiplicity_of_iterate_deriv_eq_zero :
    ∀ c (f : Polynomial ℝ) (a : ℝ), f ≠ 0 →
      (∀ l < c, (Polynomial.derivative^[l] f).eval a = 0) →
      c ≤ f.rootMultiplicity a := by
  intro c
  induction c with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ c ih =>
    intro f a hf hder
    have h0 : f.eval a = 0 := hder 0 (Nat.zero_lt_succ c)
    rcases Polynomial.dvd_iff_isRoot.mpr h0 with ⟨q, hq⟩
    have hqne : q ≠ 0 := fun hq0 => hf (by rw [hq, hq0, mul_zero])
    have hleib : ∀ l, (Polynomial.derivative^[l + 1] ((Polynomial.X - Polynomial.C a) * q)).eval a =
        ((l + 1 : ℕ) : ℝ) * (Polynomial.derivative^[l] q).eval a := by
      intro l
      have hpoly : ∀ k (p : Polynomial ℝ),
          Polynomial.derivative^[k + 1] ((Polynomial.X - Polynomial.C a) * p) =
            (Polynomial.X - Polynomial.C a) * (Polynomial.derivative^[k + 1] p) +
            Polynomial.C ((k + 1 : ℕ) : ℝ) * (Polynomial.derivative^[k] p) := by
        intro k
        induction k with
        | zero =>
          intro p
          change Polynomial.derivative ((Polynomial.X - Polynomial.C a) * p) =
            (Polynomial.X - Polynomial.C a) * Polynomial.derivative p + Polynomial.C ((1 : ℕ) : ℝ) * p
          rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C, sub_zero, one_mul, Nat.cast_one, map_one, one_mul, add_comm]
        | succ k ihk =>
          intro p
          rw [Function.iterate_succ_apply', ihk p, Polynomial.derivative_add,
            Polynomial.derivative_mul, Polynomial.derivative_C_mul,
            Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
            sub_zero, one_mul]
          simp only [← Function.iterate_succ_apply' Polynomial.derivative]
          have h1 : (k + 1).succ = k + 2 := rfl
          have h2 : k.succ = k + 1 := rfl
          have h4 : k + 1 + 1 = k + 2 := by omega
          simp only [h1, h2, h4]
          push_cast
          simp only [map_add, map_one, map_ofNat]
          ring
      rw [hpoly l q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, zero_add,
        Polynomial.eval_mul, Polynomial.eval_C]
    have hqder : ∀ l < c, (Polynomial.derivative^[l] q).eval a = 0 := by
      intro l hl
      have h1 := hder (l + 1) (by omega)
      rw [hq, hleib l, mul_eq_zero] at h1
      exact h1.resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l))
    have hc_le : c ≤ q.rootMultiplicity a := ih q a hqne hqder
    have hmult : f.rootMultiplicity a = q.rootMultiplicity a + 1 := by
      rw [hq, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) hqne),
        Polynomial.rootMultiplicity_X_sub_C]
      simp [add_comm]
    omega

lemma evalXY_continuous_prod (F : Polynomial (Polynomial ℝ)) :
    Continuous (fun p : ℝ × ℝ => evalXY F p.1 p.2) := by
  have h1 : Continuous (fun p : ℝ × ℝ => (fun i : Fin 2 => if i = 0 then p.1 else p.2)) :=
    continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd
  exact ((evalXY_continuous F).comp h1).congr fun p => by simp

lemma evalXY_continuous_left (F : Polynomial (Polynomial ℝ)) (y : ℝ) :
    Continuous (fun x : ℝ => evalXY F x y) :=
  ((evalXY_continuous_prod F).comp (continuous_id.prodMk continuous_const)).congr fun _ => by simp only [Function.comp_apply, id_eq]; rfl

lemma near_roots_of_evalXY_zero (F : Polynomial (Polynomial ℝ)) (hFmon : F.Monic)
    (xk δ₀ M : ℝ) (hδ₀pos : 0 < δ₀)
    (ρ : ℝ → ℝ)
    (hroot : ∀ x ∈ Set.Ioo xk (xk + δ₀), evalXY F x (ρ x) = 0)
    (hbd : ∀ x ∈ Set.Ioo xk (xk + δ₀), ρ x ∈ Set.Icc (-M) M) :
    ∀ ε > 0, ∃ γ > 0, γ ≤ δ₀ ∧ ∀ x ∈ Set.Ioo xk (xk + γ),
      ∃ a ∈ (F.map (Polynomial.evalRingHom xk)).roots.toFinset, |ρ x - a| < ε := by
  intro ε hε
  let fxk := F.map (Polynomial.evalRingHom xk)
  have hfxk_ne : fxk ≠ 0 := (hFmon.map _).ne_zero
  let K : Set ℝ := Set.Icc (-M) M \ ⋃ a ∈ fxk.roots.toFinset, Set.Ioo (a - ε) (a + ε)
  have hKc : IsCompact K := isCompact_Icc.diff (isOpen_biUnion fun _ _ => isOpen_Ioo)
  have hFc : Continuous (fun p : ℝ × ℝ => evalXY F p.1 p.2) := evalXY_continuous_prod F
  have hopen : IsOpen {p : ℝ × ℝ | evalXY F p.1 p.2 ≠ 0} := isOpen_ne_fun hFc continuous_const
  have hsub : {xk} ×ˢ K ⊆ {p : ℝ × ℝ | evalXY F p.1 p.2 ≠ 0} := by
    rintro ⟨x, y⟩ ⟨rfl, hy⟩ h0
    have hmem : y ∈ fxk.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfxk_ne).mpr h0)
    exact hy.2 (Set.mem_biUnion hmem ⟨by linarith, by linarith⟩)
  obtain ⟨U, V, hUo, _, hxkU, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hKc hopen hsub
  obtain ⟨γ₁, hγ₁pos, hγ₁⟩ := Metric.isOpen_iff.mp hUo xk (hxkU rfl)
  refine ⟨min γ₁ δ₀, lt_min hγ₁pos hδ₀pos, min_le_right _ _, fun x hx => ?_⟩
  have hxIoo : x ∈ Set.Ioo xk (xk + δ₀) := ⟨hx.1, by linarith [hx.2, min_le_right γ₁ δ₀]⟩
  by_contra hnone
  push Not at hnone
  have hnotU : ρ x ∉ ⋃ a ∈ fxk.roots.toFinset, Set.Ioo (a - ε) (a + ε) := by
    intro hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨a, ha, haIoo⟩
    have hlt : |ρ x - a| < ε := abs_lt.mpr ⟨by linarith [haIoo.1], by linarith [haIoo.2]⟩
    exact not_lt_of_ge (hnone a ha) hlt
  have hxU : x ∈ U := hγ₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, min_le_left γ₁ δ₀])
  exact hUV (Set.mk_mem_prod hxU (hKV ⟨hbd x hxIoo, hnotU⟩)) (hroot x hxIoo)

lemma tube_nonvanishing_prod (f : ℝ × ℝ → ℝ) (hf : Continuous f) (x₀ : ℝ) {K : Set ℝ} (hKc : IsCompact K)
    (hne0 : ∀ y ∈ K, f (x₀, y) ≠ 0) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), ∀ y ∈ K, f (x, y) ≠ 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | f p ≠ 0} := isOpen_ne_fun hf continuous_const
  have hsub : {x₀} ×ˢ K ⊆ {p : ℝ × ℝ | f p ≠ 0} := by
    rintro ⟨x, y⟩ ⟨rfl, hy⟩; exact hne0 y hy
  obtain ⟨U, V, hUo, _, hx₀U, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hKc hopen hsub
  obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.mp hUo x₀ (hx₀U rfl)
  refine ⟨δ, hδpos, fun x hx y hy => ?_⟩
  have hxU : x ∈ U := hδ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  exact hUV (Set.mk_mem_prod hxU (hKV hy))

lemma simple_roots_local_persistence (F : Polynomial (Polynomial ℝ)) (hFmon : F.Monic)
    {I : Set ℝ} (hIopen : IsOpen I)
    (hsimple : ∀ x ∈ I, ∀ y : ℝ, evalXY F x y = 0 →
      (F.map (Polynomial.evalRingHom x)).derivative.eval y ≠ 0)
    (x₀ : ℝ) (hx₀ : x₀ ∈ I) :
    let f₀ := F.map (Polynomial.evalRingHom x₀)
    let rlist := f₀.roots.toFinset.sort (· ≤ ·)
    let s := rlist.length
    ∃ δ > 0, Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ I ∧
      ∃ ρ : Fin s → ℝ → ℝ,
        (∀ i, ContinuousOn (ρ i) (Set.Ioo (x₀ - δ) (x₀ + δ))) ∧
        (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), StrictMono (fun i => ρ i x)) ∧
        (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), ∀ y : ℝ,
          evalXY F x y = 0 ↔ ∃ i : Fin s, y = ρ i x) := by
  classical
  intro f₀ rlist s
  have hr_strict : ∀ i j : Fin s, i < j → rlist.get i < rlist.get j := by
    intro i j hij
    have hnd : rlist.Nodup := Finset.sort_nodup _ _
    have hsorted : rlist.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hle : rlist.get i ≤ rlist.get j := List.pairwise_iff_get.mp hsorted i j hij
    have hne : rlist.get i ≠ rlist.get j := fun h => ne_of_lt hij (List.nodup_iff_injective_get.mp hnd h)
    exact lt_of_le_of_ne hle hne
  have hr_root : ∀ i : Fin s, f₀.eval (rlist.get i) = 0 := by
    intro i
    have hmem : rlist.get i ∈ f₀.roots.toFinset := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem rlist i)
    exact (Polynomial.mem_roots (hFmon.map _).ne_zero).mp (Multiset.mem_toFinset.mp hmem)
  have hmem_iff : ∀ y : ℝ, f₀.eval y = 0 ↔ ∃ i : Fin s, y = rlist.get i := by
    intro y
    constructor
    · intro hy
      have hmem : y ∈ rlist := (Finset.mem_sort (· ≤ ·)).mpr
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hFmon.map _).ne_zero).mpr hy))
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩; exact hr_root i
  obtain ⟨δ₀, hδ₀pos, hδ₀sub⟩ := Metric.isOpen_iff.mp hIopen x₀ hx₀
  let δ₁ := δ₀ / 2
  have hδ₁pos : 0 < δ₁ := half_pos hδ₀pos
  have hIcc_sub : Set.Icc (x₀ - δ₁) (x₀ + δ₁) ⊆ I := by
    intro x hx
    apply hδ₀sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [δ₁] at hx; constructor <;> linarith [hx.1, hx.2]
  obtain ⟨M, hMpos, hMbd⟩ := uniform_root_bound_on_Icc F hFmon (x₀ - δ₁) (x₀ + δ₁)
  have hε_each : ∀ i : Fin s, ∃ ε > 0,
      rlist.get i - ε > -M ∧ rlist.get i + ε < M ∧
      (∀ j : Fin s, j ≠ i → ε < |rlist.get i - rlist.get j| / 2) ∧
      (∀ y ∈ Set.Icc (rlist.get i - ε) (rlist.get i + ε),
        f₀.derivative.eval y * f₀.derivative.eval (rlist.get i) > 0) := by
    intro i
    have hri_bd : |rlist.get i| < M := by
      by_contra hge; push Not at hge
      exact hMbd x₀ ⟨by linarith, by linarith⟩ (rlist.get i) hge (hr_root i)
    have hder_ne : f₀.derivative.eval (rlist.get i) ≠ 0 :=
      hsimple x₀ hx₀ (rlist.get i) (hr_root i)
    have hder_pos : 0 < f₀.derivative.eval (rlist.get i) * f₀.derivative.eval (rlist.get i) :=
      mul_self_pos.mpr hder_ne
    have hcont : Continuous (fun y => f₀.derivative.eval y * f₀.derivative.eval (rlist.get i)) :=
      f₀.derivative.continuous.mul continuous_const
    obtain ⟨ε₁, hε₁pos, hε₁⟩ := Metric.isOpen_iff.mp (isOpen_lt (continuous_const (y := (0 : ℝ))) hcont) (rlist.get i) hder_pos
    let gaps : Finset ℝ := (Finset.univ.erase i).image (fun j => |rlist.get i - rlist.get j| / 2)
    have hε₂_ex : ∃ ε₂ > 0, ∀ j : Fin s, j ≠ i → ε₂ < |rlist.get i - rlist.get j| / 2 := by
      by_cases hemp : gaps.Nonempty
      · refine ⟨gaps.min' hemp / 2, ?_, ?_⟩
        · rcases Finset.mem_image.mp (Finset.min'_mem gaps hemp) with ⟨j, hj, hjeq⟩
          have hne : rlist.get i ≠ rlist.get j := fun h =>
            (Finset.mem_erase.mp hj).1 (List.nodup_iff_injective_get.mp (Finset.sort_nodup _ _) h.symm)
          have hpos : 0 < |rlist.get i - rlist.get j| / 2 :=
            half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
          linarith
        · intro j hj
          have hmem : |rlist.get i - rlist.get j| / 2 ∈ gaps :=
            Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
          have hle := Finset.min'_le gaps _ hmem
          have hmin_pos : 0 < gaps.min' hemp := by
            rcases Finset.mem_image.mp (Finset.min'_mem gaps hemp) with ⟨k, hk, hkeq⟩
            have hnek : rlist.get i ≠ rlist.get k := fun h =>
              (Finset.mem_erase.mp hk).1 (List.nodup_iff_injective_get.mp (Finset.sort_nodup _ _) h.symm)
            rw [← hkeq]; exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hnek))
          linarith
      · refine ⟨1, zero_lt_one, fun j hj => ?_⟩
        exact absurd ⟨_, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)⟩ hemp
    obtain ⟨ε₂, hε₂pos, hε₂⟩ := hε₂_ex
    let ε := min (min (ε₁ / 2) ε₂) ((M - |rlist.get i|) / 2)
    have hεpos : 0 < ε := lt_min (lt_min (half_pos hε₁pos) hε₂pos) (half_pos (by linarith))
    refine ⟨ε, hεpos, ?_, ?_, ?_, ?_⟩
    · have hεM : ε ≤ (M - |rlist.get i|) / 2 := min_le_right _ _
      have habs : -rlist.get i ≤ |rlist.get i| := neg_le_abs _
      rw [abs_lt] at hri_bd; linarith
    · have hεM : ε ≤ (M - |rlist.get i|) / 2 := min_le_right _ _
      have habs : rlist.get i ≤ |rlist.get i| := le_abs_self _
      rw [abs_lt] at hri_bd; linarith
    · intro j hj
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (hε₂ j hj)
    · intro y hy
      apply hε₁
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := le_trans (min_le_left (min (ε₁ / 2) ε₂) ((M - |rlist.get i|) / 2)) (min_le_left _ _)
      constructor <;> linarith [hy.1, hy.2]
  choose εf hεf_pos hεf_lo hεf_hi hεf_gap hεf_der using hε_each
  have hFc : Continuous (fun p : ℝ × ℝ => evalXY F p.1 p.2) :=
    evalXY_continuous_prod F
  have hF'c : Continuous (fun p : ℝ × ℝ => evalXY F.derivative p.1 p.2) :=
    evalXY_continuous_prod F.derivative
  have hsign : ∀ i : Fin s,
      evalXY F x₀ (rlist.get i - εf i) * evalXY F x₀ (rlist.get i + εf i) < 0 := by
    intro i
    have hlt1 : rlist.get i - εf i < rlist.get i := by linarith [hεf_pos i]
    have hlt2 : rlist.get i < rlist.get i + εf i := by linarith [hεf_pos i]
    obtain ⟨c1, hc1, hmv1⟩ := exists_deriv_eq_slope (fun y => f₀.eval y) hlt1
      f₀.continuous.continuousOn f₀.differentiable.differentiableOn
    obtain ⟨c2, hc2, hmv2⟩ := exists_deriv_eq_slope (fun y => f₀.eval y) hlt2
      f₀.continuous.continuousOn f₀.differentiable.differentiableOn
    rw [Polynomial.deriv, hr_root i] at hmv1 hmv2
    have hval1 : f₀.eval (rlist.get i - εf i) = -εf i * f₀.derivative.eval c1 := by
      have := (eq_div_iff (by linarith [hεf_pos i] : rlist.get i - (rlist.get i - εf i) ≠ 0)).mp hmv1
      linarith
    have hval2 : f₀.eval (rlist.get i + εf i) = εf i * f₀.derivative.eval c2 := by
      have := (eq_div_iff (by linarith [hεf_pos i] : rlist.get i + εf i - rlist.get i ≠ 0)).mp hmv2
      linarith
    have hc1_mem : c1 ∈ Set.Icc (rlist.get i - εf i) (rlist.get i + εf i) :=
      ⟨le_of_lt hc1.1, le_trans (le_of_lt hc1.2) (le_of_lt hlt2)⟩
    have hc2_mem : c2 ∈ Set.Icc (rlist.get i - εf i) (rlist.get i + εf i) :=
      ⟨le_trans (le_of_lt hlt1) (le_of_lt hc2.1), le_of_lt hc2.2⟩
    have hp1 := hεf_der i c1 hc1_mem
    have hp2 := hεf_der i c2 hc2_mem
    have hprod_pos : 0 < f₀.derivative.eval c1 * f₀.derivative.eval c2 := by
      have hsq : 0 < (f₀.derivative.eval (rlist.get i)) ^ 2 :=
        sq_pos_of_ne_zero (hsimple x₀ hx₀ (rlist.get i) (hr_root i))
      have hmul : 0 < (f₀.derivative.eval c1 * f₀.derivative.eval (rlist.get i)) *
          (f₀.derivative.eval c2 * f₀.derivative.eval (rlist.get i)) := mul_pos hp1 hp2
      have heq : (f₀.derivative.eval c1 * f₀.derivative.eval (rlist.get i)) *
          (f₀.derivative.eval c2 * f₀.derivative.eval (rlist.get i)) =
          (f₀.derivative.eval c1 * f₀.derivative.eval c2) * (f₀.derivative.eval (rlist.get i)) ^ 2 := by ring
      rw [heq] at hmul
      exact pos_of_mul_pos_left hmul (le_of_lt hsq)
    change f₀.eval (rlist.get i - εf i) * f₀.eval (rlist.get i + εf i) < 0
    rw [hval1, hval2]
    have hεsq : 0 < (εf i) ^ 2 := sq_pos_of_pos (hεf_pos i)
    nlinarith [mul_pos hεsq hprod_pos]
  have hδ_a : ∃ δ > 0, ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), ∀ i : Fin s,
      evalXY F x (rlist.get i - εf i) * evalXY F x (rlist.get i + εf i) < 0 := by
    have h1 : ∀ i : Fin s, ∃ δ > 0, ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
        evalXY F x (rlist.get i - εf i) * evalXY F x (rlist.get i + εf i) < 0 := by
      intro i
      have hc1 : Continuous (fun x : ℝ => evalXY F x (rlist.get i - εf i)) :=
        evalXY_continuous_left F (rlist.get i - εf i)
      have hc2 : Continuous (fun x : ℝ => evalXY F x (rlist.get i + εf i)) :=
        evalXY_continuous_left F (rlist.get i + εf i)
      have hc : Continuous (fun x => evalXY F x (rlist.get i - εf i) * evalXY F x (rlist.get i + εf i)) := hc1.mul hc2
      obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.mp (isOpen_lt hc continuous_const) x₀ (hsign i)
      refine ⟨δ, hδpos, fun x hx => hδ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    choose δi hδi_pos hδi using h1
    by_cases hs0 : s = 0
    · exact ⟨1, zero_lt_one, fun _ _ i => absurd i.2 (by omega)⟩
    · have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hs0⟩, Finset.mem_univ _⟩
      let δ := (Finset.univ.image δi).min' (hne.image _)
      have hδpos : 0 < δ := by
        rcases Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image δi) (hne.image _)) with ⟨i, _, hi⟩
        change 0 < (Finset.univ.image δi).min' (hne.image _); rw [← hi]; exact hδi_pos i
      refine ⟨δ, hδpos, fun x hx i => hδi i x ⟨?_, ?_⟩⟩
      · have := Finset.min'_le (Finset.univ.image δi) (δi i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        linarith [hx.1]
      · have := Finset.min'_le (Finset.univ.image δi) (δi i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        linarith [hx.2]
  have hδ_b : ∃ δ > 0, ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), ∀ i : Fin s,
      ∀ y ∈ Set.Icc (rlist.get i - εf i) (rlist.get i + εf i),
        evalXY F.derivative x y ≠ 0 := by
    let K : Set ℝ := ⋃ i : Fin s, Set.Icc (rlist.get i - εf i) (rlist.get i + εf i)
    have hKc : IsCompact K := isCompact_iUnion (fun _ => isCompact_Icc)
    have hne0 : ∀ y ∈ K, evalXY F.derivative x₀ y ≠ 0 := by
      intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
      have hpos := hεf_der i y hi
      have heq : evalXY F.derivative x₀ y = f₀.derivative.eval y := by
        simp [evalXY, f₀, Polynomial.derivative_map]
      rw [heq]
      intro h0; rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨δ, hδpos, hδ⟩ := tube_nonvanishing_prod (fun p => evalXY F.derivative p.1 p.2) hF'c x₀ hKc hne0
    exact ⟨δ, hδpos, fun x hx i y hy => hδ x hx y (Set.mem_iUnion.mpr ⟨i, hy⟩)⟩
  have hδ_c : ∃ δ > 0, ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), ∀ y ∈ Set.Icc (-M) M,
      (∀ i : Fin s, y ∉ Set.Ioo (rlist.get i - εf i) (rlist.get i + εf i)) →
      evalXY F x y ≠ 0 := by
    let K : Set ℝ := Set.Icc (-M) M \ ⋃ i : Fin s, Set.Ioo (rlist.get i - εf i) (rlist.get i + εf i)
    have hKc : IsCompact K := isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_Ioo)
    have hne0 : ∀ y ∈ K, evalXY F x₀ y ≠ 0 := by
      intro y hy h0
      obtain ⟨i, rfl⟩ := (hmem_iff y).mp h0
      exact hy.2 (Set.mem_iUnion.mpr ⟨i, ⟨by linarith [hεf_pos i], by linarith [hεf_pos i]⟩⟩)
    obtain ⟨δ, hδpos, hδ⟩ := tube_nonvanishing_prod (fun p => evalXY F p.1 p.2) hFc x₀ hKc hne0
    exact ⟨δ, hδpos, fun x hx y hy hnot => hδ x hx y ⟨hy, fun hu => by
      rcases Set.mem_iUnion.mp hu with ⟨i, hi⟩; exact hnot i hi⟩⟩
  obtain ⟨δa, hδapos, hδa⟩ := hδ_a
  obtain ⟨δb, hδbpos, hδb⟩ := hδ_b
  obtain ⟨δc, hδcpos, hδc⟩ := hδ_c
  let δ := min (min δ₁ δa) (min δb δc)
  have hδpos : 0 < δ := lt_min (lt_min hδ₁pos hδapos) (lt_min hδbpos hδcpos)
  have hδ_le_1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le_a : δ ≤ δa := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_le_b : δ ≤ δb := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_c : δ ≤ δc := le_trans (min_le_right _ _) (min_le_right _ _)
  have hex_uniq : ∀ i : Fin s, ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
      ∃! y, y ∈ Set.Ioo (rlist.get i - εf i) (rlist.get i + εf i) ∧ evalXY F x y = 0 := by
    intro i x hx
    have hxa : x ∈ Set.Ioo (x₀ - δa) (x₀ + δa) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxb : x ∈ Set.Ioo (x₀ - δb) (x₀ + δb) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hprod := hδa x hxa i
    let fx := F.map (Polynomial.evalRingHom x)
    have hle : rlist.get i - εf i ≤ rlist.get i + εf i := by linarith [hεf_pos i]
    have hex : ∃ y ∈ Set.Ioo (rlist.get i - εf i) (rlist.get i + εf i), fx.eval y = 0 := by
      have hne_lo : fx.eval (rlist.get i - εf i) ≠ 0 := fun h0 => by
        change fx.eval _ * fx.eval _ < 0 at hprod; rw [h0, zero_mul] at hprod; exact lt_irrefl 0 hprod
      have hne_hi : fx.eval (rlist.get i + εf i) ≠ 0 := fun h0 => by
        change fx.eval _ * fx.eval _ < 0 at hprod; rw [h0, mul_zero] at hprod; exact lt_irrefl 0 hprod
      change fx.eval (rlist.get i - εf i) * fx.eval (rlist.get i + εf i) < 0 at hprod
      by_cases hneg : fx.eval (rlist.get i - εf i) < 0
      · have hpos : 0 < fx.eval (rlist.get i + εf i) := pos_of_mul_neg_right hprod (le_of_lt hneg)
        obtain ⟨y, hyIcc, hy0⟩ := intermediate_value_Icc hle fx.continuous.continuousOn
          ⟨le_of_lt hneg, le_of_lt hpos⟩
        refine ⟨y, ⟨lt_of_le_of_ne hyIcc.1 (fun h => hne_lo (h ▸ hy0)),
                    lt_of_le_of_ne hyIcc.2 (fun h => hne_hi (h.symm ▸ hy0))⟩, hy0⟩
      · have hpos : 0 < fx.eval (rlist.get i - εf i) := lt_of_le_of_ne (not_lt.mp hneg) hne_lo.symm
        have hneg2 : fx.eval (rlist.get i + εf i) < 0 := neg_of_mul_neg_right hprod (le_of_lt hpos)
        obtain ⟨y, hyIcc, hy0⟩ := intermediate_value_Icc' hle fx.continuous.continuousOn
          ⟨le_of_lt hneg2, le_of_lt hpos⟩
        refine ⟨y, ⟨lt_of_le_of_ne hyIcc.1 (fun h => hne_lo (h ▸ hy0)),
                    lt_of_le_of_ne hyIcc.2 (fun h => hne_hi (h.symm ▸ hy0))⟩, hy0⟩
    obtain ⟨y, hyIoo, hy0⟩ := hex
    refine ⟨y, ⟨hyIoo, hy0⟩, ?_⟩
    rintro y' ⟨hy'Ioo, hy'0⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hdw⟩ := exists_deriv_eq_zero hlt fx.continuous.continuousOn (hy'0.trans hy0.symm)
      rw [Polynomial.deriv] at hdw
      have hc_mem : c ∈ Set.Icc (rlist.get i - εf i) (rlist.get i + εf i) :=
        ⟨le_of_lt (lt_trans hy'Ioo.1 hc.1), le_of_lt (lt_trans hc.2 hyIoo.2)⟩
      have heq : evalXY F.derivative x c = fx.derivative.eval c := by
        simp [evalXY, fx, Polynomial.derivative_map]
      exact hδb x hxb i c hc_mem (heq.trans hdw)
    · obtain ⟨c, hc, hdw⟩ := exists_deriv_eq_zero hgt fx.continuous.continuousOn (hy0.trans hy'0.symm)
      rw [Polynomial.deriv] at hdw
      have hc_mem : c ∈ Set.Icc (rlist.get i - εf i) (rlist.get i + εf i) :=
        ⟨le_of_lt (lt_trans hyIoo.1 hc.1), le_of_lt (lt_trans hc.2 hy'Ioo.2)⟩
      have heq : evalXY F.derivative x c = fx.derivative.eval c := by
        simp [evalXY, fx, Polynomial.derivative_map]
      exact hδb x hxb i c hc_mem (heq.trans hdw)
  let ρ : Fin s → ℝ → ℝ := fun i x =>
    if hx : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) then (hex_uniq i x hx).choose else rlist.get i
  have hρ_spec : ∀ i x (hx : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ)),
      ρ i x ∈ Set.Ioo (rlist.get i - εf i) (rlist.get i + εf i) ∧ evalXY F x (ρ i x) = 0 := by
    intro i x hx
    simp only [ρ, hx, ↓reduceDIte]
    exact (hex_uniq i x hx).choose_spec.1
  have hρ_uniq : ∀ i x (hx : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ)) y,
      y ∈ Set.Ioo (rlist.get i - εf i) (rlist.get i + εf i) → evalXY F x y = 0 → y = ρ i x := by
    intro i x hx y hy h0
    simp only [ρ, hx, ↓reduceDIte]
    exact (hex_uniq i x hx).choose_spec.2 y ⟨hy, h0⟩
  refine ⟨δ, hδpos, ?_, ρ, ?_, ?_, ?_⟩
  · intro x hx; exact hIcc_sub ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro i
    rw [Metric.continuousOn_iff]
    intro x hx η hηpos
    have hρx := hρ_spec i x hx
    let a := max (rlist.get i - εf i) (ρ i x - η / 2)
    let b := min (rlist.get i + εf i) (ρ i x + η / 2)
    have ha_lt : a < ρ i x := max_lt hρx.1.1 (by linarith)
    have hb_gt : ρ i x < b := lt_min hρx.1.2 (by linarith)
    have hab_sign : evalXY F x a * evalXY F x b < 0 := by
      let fx := F.map (Polynomial.evalRingHom x)
      have hxb : x ∈ Set.Ioo (x₀ - δb) (x₀ + δb) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨c1, hc1, hmv1⟩ := exists_deriv_eq_slope (fun y => fx.eval y) ha_lt
        fx.continuous.continuousOn fx.differentiable.differentiableOn
      obtain ⟨c2, hc2, hmv2⟩ := exists_deriv_eq_slope (fun y => fx.eval y) hb_gt
        fx.continuous.continuousOn fx.differentiable.differentiableOn
      rw [Polynomial.deriv] at hmv1 hmv2
      have h0 : fx.eval (ρ i x) = 0 := hρx.2
      rw [h0] at hmv1 hmv2
      have hfa : fx.eval a = -(ρ i x - a) * fx.derivative.eval c1 := by
        have := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt ha_lt))).mp hmv1; linarith
      have hfb : fx.eval b = (b - ρ i x) * fx.derivative.eval c2 := by
        have := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hb_gt))).mp hmv2; linarith
      have hsame : 0 < fx.derivative.eval c1 * fx.derivative.eval c2 := by
        by_contra hle
        push Not at hle
        have hc1_mem : c1 ∈ Set.Icc (rlist.get i - εf i) (rlist.get i + εf i) :=
          ⟨le_trans (le_max_left _ _) (le_of_lt hc1.1), le_trans (le_of_lt hc1.2) (le_of_lt hρx.1.2)⟩
        have hc2_mem : c2 ∈ Set.Icc (rlist.get i - εf i) (rlist.get i + εf i) :=
          ⟨le_trans (le_of_lt hρx.1.1) (le_of_lt hc2.1), le_trans (le_of_lt hc2.2) (min_le_left _ _)⟩
        have hc1ne : fx.derivative.eval c1 ≠ 0 := by
          have := hδb x hxb i c1 hc1_mem; simpa [evalXY, fx, Polynomial.derivative_map] using this
        have hc2ne : fx.derivative.eval c2 ≠ 0 := by
          have := hδb x hxb i c2 hc2_mem; simpa [evalXY, fx, Polynomial.derivative_map] using this
        have hlt_c : c1 < c2 := lt_trans hc1.2 hc2.1
        have hzero : ∃ w ∈ Set.Icc c1 c2, fx.derivative.eval w = 0 := by
          by_cases h1 : fx.derivative.eval c1 < 0
          · have h2 : 0 < fx.derivative.eval c2 := lt_of_le_of_ne (nonneg_of_mul_nonpos_right hle h1) hc2ne.symm
            exact intermediate_value_Icc (le_of_lt hlt_c) fx.derivative.continuous.continuousOn ⟨le_of_lt h1, le_of_lt h2⟩
          · have h1' : 0 < fx.derivative.eval c1 := lt_of_le_of_ne (not_lt.mp h1) hc1ne.symm
            have h2 : fx.derivative.eval c2 < 0 := lt_of_le_of_ne (nonpos_of_mul_nonpos_right hle h1') hc2ne
            exact intermediate_value_Icc' (le_of_lt hlt_c) fx.derivative.continuous.continuousOn ⟨le_of_lt h2, le_of_lt h1'⟩
        obtain ⟨w, hw, hw0⟩ := hzero
        have hw_mem : w ∈ Set.Icc (rlist.get i - εf i) (rlist.get i + εf i) :=
          ⟨le_trans hc1_mem.1 hw.1, le_trans hw.2 hc2_mem.2⟩
        exact hδb x hxb i w hw_mem (by simpa [evalXY, fx, Polynomial.derivative_map] using hw0)
      change fx.eval a * fx.eval b < 0
      rw [hfa, hfb]; nlinarith [mul_pos (mul_pos (sub_pos.mpr ha_lt) (sub_pos.mpr hb_gt)) hsame]
    have hc_prod : Continuous (fun t => evalXY F t a * evalXY F t b) :=
      (evalXY_continuous_left F a).mul (evalXY_continuous_left F b)
    obtain ⟨γ, hγpos, hγ⟩ := Metric.isOpen_iff.mp (isOpen_lt hc_prod continuous_const) x hab_sign
    refine ⟨γ, hγpos, fun t ht hdist => ?_⟩
    have hprod_t : evalXY F t a * evalXY F t b < 0 := hγ hdist
    let ft := F.map (Polynomial.evalRingHom t)
    have hne_a : ft.eval a ≠ 0 := fun h0 => by
      change ft.eval a * ft.eval b < 0 at hprod_t; rw [h0, zero_mul] at hprod_t; exact lt_irrefl 0 hprod_t
    have hne_b : ft.eval b ≠ 0 := fun h0 => by
      change ft.eval a * ft.eval b < 0 at hprod_t; rw [h0, mul_zero] at hprod_t; exact lt_irrefl 0 hprod_t
    have hex_t : ∃ y ∈ Set.Ioo a b, ft.eval y = 0 := by
      change ft.eval a * ft.eval b < 0 at hprod_t
      by_cases hneg : ft.eval a < 0
      · have hpos : 0 < ft.eval b := pos_of_mul_neg_right hprod_t (le_of_lt hneg)
        obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc (le_of_lt (lt_trans ha_lt hb_gt)) ft.continuous.continuousOn
          ⟨le_of_lt hneg, le_of_lt hpos⟩
        exact ⟨y, ⟨lt_of_le_of_ne hy.1 (fun h => hne_a (h ▸ hy0)), lt_of_le_of_ne hy.2 (fun h => hne_b (h.symm ▸ hy0))⟩, hy0⟩
      · have hpos : 0 < ft.eval a := lt_of_le_of_ne (not_lt.mp hneg) hne_a.symm
        have hneg2 : ft.eval b < 0 := neg_of_mul_neg_right hprod_t (le_of_lt hpos)
        obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' (le_of_lt (lt_trans ha_lt hb_gt)) ft.continuous.continuousOn
          ⟨le_of_lt hneg2, le_of_lt hpos⟩
        exact ⟨y, ⟨lt_of_le_of_ne hy.1 (fun h => hne_a (h ▸ hy0)), lt_of_le_of_ne hy.2 (fun h => hne_b (h.symm ▸ hy0))⟩, hy0⟩
    obtain ⟨y, hyIoo, hy0⟩ := hex_t
    have hy_in : y ∈ Set.Ioo (rlist.get i - εf i) (rlist.get i + εf i) :=
      ⟨lt_of_le_of_lt (le_max_left _ _) hyIoo.1, lt_of_lt_of_le hyIoo.2 (min_le_left _ _)⟩
    have hy_eq : y = ρ i t := hρ_uniq i t ht y hy_in hy0
    rw [Real.dist_eq, abs_lt, ← hy_eq]
    have h1 : ρ i x - η / 2 < y := lt_of_le_of_lt (le_max_right _ _) hyIoo.1
    have h2 : y < ρ i x + η / 2 := lt_of_lt_of_le hyIoo.2 (min_le_right _ _)
    constructor <;> linarith
  · intro x hx i j hij
    have hlt := hr_strict i j hij
    have hgap1 := hεf_gap i j (ne_of_gt hij)
    have hgap2 := hεf_gap j i (ne_of_lt hij)
    have hri := (hρ_spec i x hx).1
    have hrj := (hρ_spec j x hx).1
    have habs1 : |rlist.get i - rlist.get j| = rlist.get j - rlist.get i := by
      rw [abs_of_neg (by linarith)]; ring
    have habs2 : |rlist.get j - rlist.get i| = rlist.get j - rlist.get i :=
      abs_of_pos (by linarith)
    rw [habs1] at hgap1; rw [habs2] at hgap2
    linarith [hri.2, hrj.1]
  · intro x hx y
    constructor
    · intro hy0
      have hxc : x ∈ Set.Ioo (x₀ - δc) (x₀ + δc) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx1 : x ∈ Set.Icc (x₀ - δ₁) (x₀ + δ₁) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hyM : y ∈ Set.Icc (-M) M := by
        by_contra hnot
        have hge : M ≤ |y| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hMbd x hx1 y hge hy0
      have hex_i : ∃ i : Fin s, y ∈ Set.Ioo (rlist.get i - εf i) (rlist.get i + εf i) := by
        by_contra hnone
        push Not at hnone
        exact hδc x hxc y hyM hnone hy0
      obtain ⟨i, hi⟩ := hex_i
      exact ⟨i, hρ_uniq i x hx y hi hy0⟩
    · rintro ⟨i, rfl⟩
      exact (hρ_spec i x hx).2

/-! ### 6. Path-Connected Open Bands on a Critical-Free Open Interval -/

lemma isPreconnected_open_band {I : Set ℝ} (hIconv : Convex ℝ I)
    {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hfg : ∀ x ∈ I, f x < g x) :
    IsPreconnected {u : Fin 2 → ℝ | u 0 ∈ I ∧ f (u 0) < u 1 ∧ u 1 < g (u 0)} := by
  let B : Set (Fin 2 → ℝ) := {u : Fin 2 → ℝ | u 0 ∈ I ∧ f (u 0) < u 1 ∧ u 1 < g (u 0)}
  by_cases hne : B.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hpath : IsPathConnected B := by
      refine ⟨u₀, hu₀, fun u hu => ?_⟩
      let mid : ℝ → Fin 2 → ℝ := fun x => fun i => if i = 0 then x else (f x + g x) / 2
      have hmid_mem : ∀ x ∈ I, mid x ∈ B := by
        intro x hx
        refine ⟨hx, ?_, ?_⟩ <;> simp [mid] <;> linarith [hfg x hx]
      have hvert : ∀ (x y1 y2 : ℝ), x ∈ I → f x < y1 → y1 < g x → f x < y2 → y2 < g x →
          JoinedIn B (fun i => if i = 0 then x else y1) (fun i => if i = 0 then x else y2) := by
        intro x y1 y2 hx hy1a hy1b hy2a hy2b
        refine ⟨{
          toFun := fun t i => if i = 0 then x else (1 - (t : ℝ)) * y1 + (t : ℝ) * y2
          continuous_toFun := continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                (continuous_subtype_val.mul continuous_const)
          source' := by ext i; fin_cases i <;> simp
          target' := by ext i; fin_cases i <;> simp
        }, fun t => ?_⟩
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        refine ⟨hx, ?_, ?_⟩
        · change f x < (1 - (t : ℝ)) * y1 + (t : ℝ) * y2
          by_cases ht0' : (t : ℝ) = 0
          · rw [ht0']; linarith
          · by_cases ht1' : (t : ℝ) = 1
            · rw [ht1']; linarith
            · nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ht1')) (sub_pos.mpr hy1a), mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht0')) (sub_pos.mpr hy2a)]
        · change (1 - (t : ℝ)) * y1 + (t : ℝ) * y2 < g x
          by_cases ht0' : (t : ℝ) = 0
          · rw [ht0']; linarith
          · by_cases ht1' : (t : ℝ) = 1
            · rw [ht1']; linarith
            · nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ht1')) (sub_pos.mpr hy1b), mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht0')) (sub_pos.mpr hy2b)]
      have hseg : JoinedIn B (mid (u 0)) (mid (u₀ 0)) := by
        let seg : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * u 0 + (t : ℝ) * u₀ 0
        have hseg_I : ∀ t : unitInterval, seg t ∈ I := fun t =>
          hIconv hu.1 hu₀.1 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
        have hseg_c : Continuous seg :=
          ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        refine ⟨{
          toFun := fun t => mid (seg t)
          continuous_toFun := continuous_pi fun i => by
            fin_cases i
            · exact hseg_c
            · exact ((hf.comp_continuous hseg_c hseg_I).add (hg.comp_continuous hseg_c hseg_I)).div_const 2
          source' := by simp [seg]
          target' := by simp [seg]
        }, fun t => hmid_mem (seg t) (hseg_I t)⟩
      have hu_eq : u = (fun i => if i = 0 then u 0 else u 1) := by ext i; fin_cases i <;> rfl
      have hu₀_eq : u₀ = (fun i => if i = 0 then u₀ 0 else u₀ 1) := by ext i; fin_cases i <;> rfl
      have h1 : JoinedIn B u (mid (u 0)) := by
        rw [hu_eq]
        exact hvert (u 0) (u 1) ((f (u 0) + g (u 0)) / 2) hu.1 hu.2.1 hu.2.2
          (by linarith [hfg (u 0) hu.1]) (by linarith [hfg (u 0) hu.1])
      have h2 : JoinedIn B (mid (u₀ 0)) u₀ := by
        rw [hu₀_eq]
        exact hvert (u₀ 0) ((f (u₀ 0) + g (u₀ 0)) / 2) (u₀ 1) hu₀.1
          (by linarith [hfg (u₀ 0) hu₀.1]) (by linarith [hfg (u₀ 0) hu₀.1]) hu₀.2.1 hu₀.2.2
      exact ((h1.trans hseg).trans h2).symm
    exact hpath.isConnected.isPreconnected
  · change IsPreconnected B; rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

lemma isPreconnected_bot_band {I : Set ℝ} (hIconv : Convex ℝ I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    IsPreconnected {u : Fin 2 → ℝ | u 0 ∈ I ∧ u 1 < f (u 0)} := by
  let B : Set (Fin 2 → ℝ) := {u : Fin 2 → ℝ | u 0 ∈ I ∧ u 1 < f (u 0)}
  by_cases hne : B.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hpath : IsPathConnected B := by
      refine ⟨u₀, hu₀, fun u hu => ?_⟩
      let bot : ℝ → Fin 2 → ℝ := fun x => fun i => if i = 0 then x else f x - 1
      have hvert : ∀ (x y1 y2 : ℝ), x ∈ I → y1 < f x → y2 < f x →
          JoinedIn B (fun i => if i = 0 then x else y1) (fun i => if i = 0 then x else y2) := by
        intro x y1 y2 hx hy1 hy2
        refine ⟨{
          toFun := fun t i => if i = 0 then x else (1 - (t : ℝ)) * y1 + (t : ℝ) * y2
          continuous_toFun := continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                (continuous_subtype_val.mul continuous_const)
          source' := by ext i; fin_cases i <;> simp
          target' := by ext i; fin_cases i <;> simp
        }, fun t => ⟨hx, by
          change (1 - (t : ℝ)) * y1 + (t : ℝ) * y2 < f x
          have ht0 : (0 : ℝ) ≤ t := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
          by_cases ht0' : (t : ℝ) = 0
          · rw [ht0']; linarith
          · by_cases ht1' : (t : ℝ) = 1
            · rw [ht1']; linarith
            · nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ht1')) (sub_pos.mpr hy1), mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht0')) (sub_pos.mpr hy2)]⟩⟩
      have hseg : JoinedIn B (bot (u 0)) (bot (u₀ 0)) := by
        let seg : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * u 0 + (t : ℝ) * u₀ 0
        have hseg_I : ∀ t : unitInterval, seg t ∈ I := fun t =>
          hIconv hu.1 hu₀.1 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
        have hseg_c : Continuous seg :=
          ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        refine ⟨{
          toFun := fun t => bot (seg t)
          continuous_toFun := continuous_pi fun i => by
            fin_cases i
            · exact hseg_c
            · exact (hf.comp_continuous hseg_c hseg_I).sub continuous_const
          source' := by simp [seg]
          target' := by simp [seg]
        }, fun t => ⟨hseg_I t, by simp [bot]⟩⟩
      have hu_eq : u = (fun i => if i = 0 then u 0 else u 1) := by ext i; fin_cases i <;> rfl
      have hu₀_eq : u₀ = (fun i => if i = 0 then u₀ 0 else u₀ 1) := by ext i; fin_cases i <;> rfl
      have h1 : JoinedIn B u (bot (u 0)) := by rw [hu_eq]; exact hvert (u 0) (u 1) (f (u 0) - 1) hu.1 hu.2 (by linarith)
      have h2 : JoinedIn B (bot (u₀ 0)) u₀ := by rw [hu₀_eq]; exact hvert (u₀ 0) (f (u₀ 0) - 1) (u₀ 1) hu₀.1 (by linarith) hu₀.2
      exact ((h1.trans hseg).trans h2).symm
    exact hpath.isConnected.isPreconnected
  · change IsPreconnected B; rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isPreconnected_empty

lemma isPreconnected_top_band {I : Set ℝ} (hIconv : Convex ℝ I)
    {g : ℝ → ℝ} (hg : ContinuousOn g I) :
    IsPreconnected {u : Fin 2 → ℝ | u 0 ∈ I ∧ g (u 0) < u 1} := by
  let B : Set (Fin 2 → ℝ) := {u : Fin 2 → ℝ | u 0 ∈ I ∧ g (u 0) < u 1}
  by_cases hne : B.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hpath : IsPathConnected B := by
      refine ⟨u₀, hu₀, fun u hu => ?_⟩
      let top : ℝ → Fin 2 → ℝ := fun x => fun i => if i = 0 then x else g x + 1
      have hvert : ∀ (x y1 y2 : ℝ), x ∈ I → g x < y1 → g x < y2 →
          JoinedIn B (fun i => if i = 0 then x else y1) (fun i => if i = 0 then x else y2) := by
        intro x y1 y2 hx hy1 hy2
        refine ⟨{
          toFun := fun t i => if i = 0 then x else (1 - (t : ℝ)) * y1 + (t : ℝ) * y2
          continuous_toFun := continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                (continuous_subtype_val.mul continuous_const)
          source' := by ext i; fin_cases i <;> simp
          target' := by ext i; fin_cases i <;> simp
        }, fun t => ⟨hx, by
          change g x < (1 - (t : ℝ)) * y1 + (t : ℝ) * y2
          have ht0 : (0 : ℝ) ≤ t := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
          by_cases ht0' : (t : ℝ) = 0
          · rw [ht0']; linarith
          · by_cases ht1' : (t : ℝ) = 1
            · rw [ht1']; linarith
            · nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ht1')) (sub_pos.mpr hy1), mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht0')) (sub_pos.mpr hy2)]⟩⟩
      have hseg : JoinedIn B (top (u 0)) (top (u₀ 0)) := by
        let seg : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * u 0 + (t : ℝ) * u₀ 0
        have hseg_I : ∀ t : unitInterval, seg t ∈ I := fun t =>
          hIconv hu.1 hu₀.1 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
        have hseg_c : Continuous seg :=
          ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        refine ⟨{
          toFun := fun t => top (seg t)
          continuous_toFun := continuous_pi fun i => by
            fin_cases i
            · exact hseg_c
            · exact (hg.comp_continuous hseg_c hseg_I).add continuous_const
          source' := by simp [seg]
          target' := by simp [seg]
        }, fun t => ⟨hseg_I t, by simp [top]⟩⟩
      have hu_eq : u = (fun i => if i = 0 then u 0 else u 1) := by ext i; fin_cases i <;> rfl
      have hu₀_eq : u₀ = (fun i => if i = 0 then u₀ 0 else u₀ 1) := by ext i; fin_cases i <;> rfl
      have h1 : JoinedIn B u (top (u 0)) := by rw [hu_eq]; exact hvert (u 0) (u 1) (g (u 0) + 1) hu.1 hu.2 (by linarith)
      have h2 : JoinedIn B (top (u₀ 0)) u₀ := by rw [hu₀_eq]; exact hvert (u₀ 0) (g (u₀ 0) + 1) (u₀ 1) hu₀.1 (by linarith) hu₀.2
      exact ((h1.trans hseg).trans h2).symm
    exact hpath.isConnected.isPreconnected
  · change IsPreconnected B; rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isPreconnected_empty

lemma global_simple_root_bands (F : Polynomial (Polynomial ℝ)) (hFmon : F.Monic)
    {I : Set ℝ} (hIopen : IsOpen I) (hIconv : Convex ℝ I) (hIne : I.Nonempty)
    (hsimple : ∀ x ∈ I, ∀ y : ℝ, evalXY F x y = 0 →
      (F.map (Polynomial.evalRingHom x)).derivative.eval y ≠ 0) :
    ∃ (s : ℕ) (ρ : Fin s → ℝ → ℝ),
      s ≤ F.natDegree ∧
      (∀ i, ContinuousOn (ρ i) I) ∧
      (∀ x ∈ I, StrictMono (fun i => ρ i x)) ∧
      (∀ x ∈ I, ∀ y : ℝ, evalXY F x y = 0 ↔ ∃ i : Fin s, y = ρ i x) := by
  classical
  let cnt : ℝ → ℕ := fun x => (F.map (Polynomial.evalRingHom x)).roots.toFinset.card
  have hcnt_loc : ∀ x₀ ∈ I, ∃ δ > 0, Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ I ∧
      ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), cnt x = cnt x₀ := by
    intro x₀ hx₀
    obtain ⟨δ, hδpos, hδsub, ρ, _, hmono, hiff⟩ :=
      simple_roots_local_persistence F hFmon hIopen hsimple x₀ hx₀
    refine ⟨δ, hδpos, hδsub, fun x hx => ?_⟩
    let fx := F.map (Polynomial.evalRingHom x)
    have hset : fx.roots.toFinset = Finset.univ.image (fun i => ρ i x) := by
      ext y
      simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
      rw [Polynomial.mem_roots (hFmon.map _).ne_zero, Polynomial.IsRoot.def]
      exact ⟨fun h => let ⟨i, hi⟩ := (hiff x hx y).mp h; ⟨i, hi.symm⟩,
             fun ⟨i, hi⟩ => (hiff x hx y).mpr ⟨i, hi.symm⟩⟩
    change fx.roots.toFinset.card = _
    rw [hset, Finset.card_image_of_injective _ (hmono x hx).injective, Finset.card_univ, Fintype.card_fin]
    exact Finset.length_sort (· ≤ ·)
  obtain ⟨xbase, hxbase⟩ := hIne
  let s := cnt xbase
  have hcnt_const : ∀ x ∈ I, cnt x = s := by
    have hpre : IsPreconnected I := hIconv.isPreconnected
    let A := {x ∈ I | cnt x = s}
    let B := {x ∈ I | cnt x ≠ s}
    have hAo : IsOpen A := by
      rw [Metric.isOpen_iff]
      intro x hx
      obtain ⟨δ, hδpos, hδsub, hδeq⟩ := hcnt_loc x hx.1
      refine ⟨δ, hδpos, fun t ht => ?_⟩
      have htIoo : t ∈ Set.Ioo (x - δ) (x + δ) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; constructor <;> linarith
      exact ⟨hδsub htIoo, (hδeq t htIoo).trans hx.2⟩
    have hBo : IsOpen B := by
      rw [Metric.isOpen_iff]
      intro x hx
      obtain ⟨δ, hδpos, hδsub, hδeq⟩ := hcnt_loc x hx.1
      refine ⟨δ, hδpos, fun t ht => ?_⟩
      have htIoo : t ∈ Set.Ioo (x - δ) (x + δ) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; constructor <;> linarith
      exact ⟨hδsub htIoo, by rw [hδeq t htIoo]; exact hx.2⟩
    intro x hx
    by_contra hne
    have hcov : I ⊆ A ∪ B := fun t ht => by by_cases h : cnt t = s; exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩
    obtain ⟨t, _, htA, htB⟩ := hpre A B hAo hBo hcov ⟨xbase, hxbase, hxbase, rfl⟩ ⟨x, hx, hx, hne⟩
    exact htB.2 htA.2
  let ρ : Fin s → ℝ → ℝ := fun i x =>
    if hx : x ∈ I then
      ((F.map (Polynomial.evalRingHom x)).roots.toFinset.sort (· ≤ ·)).get
        ⟨i.1, by rw [Finset.length_sort]; change i.1 < cnt x; rw [hcnt_const x hx]; exact i.2⟩
    else 0
  have hs_le : s ≤ F.natDegree := by
    calc s = (F.map (Polynomial.evalRingHom xbase)).roots.toFinset.card := rfl
      _ ≤ (F.map (Polynomial.evalRingHom xbase)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (F.map (Polynomial.evalRingHom xbase)).natDegree := Polynomial.card_roots' _
      _ = F.natDegree := hFmon.natDegree_map _
  have hmono_all : ∀ x ∈ I, StrictMono (fun i => ρ i x) := by
    intro x hx i j hij
    simp only [ρ, hx, ↓reduceDIte]
    have hnd := Finset.sort_nodup (F.map (Polynomial.evalRingHom x)).roots.toFinset (· ≤ ·)
    have hpw := Finset.pairwise_sort (F.map (Polynomial.evalRingHom x)).roots.toFinset (· ≤ ·)
    have hle := List.pairwise_iff_get.mp hpw ⟨i.1, by rw [Finset.length_sort]; change i.1 < cnt x; rw [hcnt_const x hx]; exact i.2⟩
      ⟨j.1, by rw [Finset.length_sort]; change j.1 < cnt x; rw [hcnt_const x hx]; exact j.2⟩ hij
    have hne : ((F.map (Polynomial.evalRingHom x)).roots.toFinset.sort (· ≤ ·)).get
        ⟨i.1, by rw [Finset.length_sort]; change i.1 < cnt x; rw [hcnt_const x hx]; exact i.2⟩ ≠
        ((F.map (Polynomial.evalRingHom x)).roots.toFinset.sort (· ≤ ·)).get
        ⟨j.1, by rw [Finset.length_sort]; change j.1 < cnt x; rw [hcnt_const x hx]; exact j.2⟩ := fun h =>
      by have heq := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd h); exact ne_of_lt (Fin.lt_def.mp hij) heq
    exact lt_of_le_of_ne hle hne
  have hiff_all : ∀ x ∈ I, ∀ y : ℝ, evalXY F x y = 0 ↔ ∃ i : Fin s, y = ρ i x := by
    intro x hx y
    let fx := F.map (Polynomial.evalRingHom x)
    let rl := fx.roots.toFinset.sort (· ≤ ·)
    have hlen : rl.length = s := by rw [Finset.length_sort]; exact hcnt_const x hx
    constructor
    · intro hy0
      have hmem : y ∈ rl := (Finset.mem_sort (· ≤ ·)).mpr
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hFmon.map _).ne_zero).mpr hy0))
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
      refine ⟨⟨k.1, hlen ▸ k.2⟩, ?_⟩
      simp only [ρ, hx, ↓reduceDIte]
      exact hk.symm
    · rintro ⟨i, rfl⟩
      simp only [ρ, hx, ↓reduceDIte]
      have hmem : rl.get ⟨i.1, by rw [hlen]; exact i.2⟩ ∈ fx.roots.toFinset :=
        (Finset.mem_sort (· ≤ ·)).mp (List.get_mem rl _)
      exact (Polynomial.mem_roots (hFmon.map _).ne_zero).mp (Multiset.mem_toFinset.mp hmem)
  have hcont_all : ∀ i : Fin s, ContinuousOn (ρ i) I := by
    intro i x₀ hx₀
    obtain ⟨δ, hδpos, hδsub, ρ_loc, hloc_c, hloc_mono, hloc_iff⟩ :=
      simple_roots_local_persistence F hFmon hIopen hsimple x₀ hx₀
    have hlen0 : ((F.map (Polynomial.evalRingHom x₀)).roots.toFinset.sort (· ≤ ·)).length = s := by
      rw [Finset.length_sort]; exact hcnt_const x₀ hx₀
    have heq_on : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
        ρ i x = ρ_loc ⟨i.1, hlen0.symm ▸ i.2⟩ x := by
      intro x hx
      have hsame_img : ∀ (n : ℕ) (f g : Fin n → ℝ), StrictMono f → StrictMono g →
          Set.range f = Set.range g → f = g := by
        intro n f g hf hg hrange
        funext k
        have hcnt_f : (Finset.univ.filter (fun j : Fin n => f j < f k)).card = k.1 := by
          have : Finset.univ.filter (fun j : Fin n => f j < f k) = Finset.univ.filter (fun j : Fin n => j.1 < k.1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf.lt_iff_lt, Fin.lt_def]
          rw [this]
          refine (Finset.card_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k.1))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun m _ => ⟨⟨m.1, lt_trans m.2 k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, rfl⟩)).trans
            (Fintype.card_fin k.1)
        obtain ⟨k', hk'⟩ : ∃ k', g k' = f k := by change f k ∈ Set.range g; rw [← hrange]; exact Set.mem_range_self k
        have hcnt_g : (Finset.univ.filter (fun j : Fin n => g j < g k')).card = k'.1 := by
          have : Finset.univ.filter (fun j : Fin n => g j < g k') = Finset.univ.filter (fun j : Fin n => j.1 < k'.1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg.lt_iff_lt, Fin.lt_def]
          rw [this]
          refine (Finset.card_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k'.1))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun m _ => ⟨⟨m.1, lt_trans m.2 k'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, rfl⟩)).trans
            (Fintype.card_fin k'.1)
        have hcard_eq : (Finset.univ.filter (fun j : Fin n => f j < f k)).card =
            (Finset.univ.filter (fun j : Fin n => g j < g k')).card := by
          have h1 : (Finset.univ.filter (fun j : Fin n => f j < f k)).image f =
              (Finset.univ.filter (fun j : Fin n => g j < g k')).image g := by
            ext y
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hj, rfl⟩
              rcases (hrange ▸ Set.mem_range_self j : f j ∈ Set.range g) with ⟨j', hj'⟩
              exact ⟨j', by rw [hj', hk']; exact hj, hj'⟩
            · rintro ⟨j', hj', rfl⟩
              rcases (hrange.symm ▸ Set.mem_range_self j' : g j' ∈ Set.range f) with ⟨j, hj⟩
              exact ⟨j, by rw [hj, ← hk']; exact hj', hj⟩
          have c1 := Finset.card_image_of_injective (Finset.univ.filter (fun j : Fin n => f j < f k)) hf.injective
          have c2 := Finset.card_image_of_injective (Finset.univ.filter (fun j : Fin n => g j < g k')) hg.injective
          rw [← c1, ← c2, h1]
        have hk_eq : k = k' := Fin.ext (by omega)
        rw [← hk', hk_eq]
      let g_loc : Fin s → ℝ := fun k => ρ_loc ⟨k.1, hlen0.symm ▸ k.2⟩ x
      have hg_mono : StrictMono g_loc := fun a b hab => hloc_mono x hx hab
      have hrange : Set.range (fun k : Fin s => ρ k x) = Set.range g_loc := by
        ext y
        simp only [Set.mem_range]
        constructor
        · rintro ⟨k, rfl⟩
          obtain ⟨j, hj⟩ := (hloc_iff x hx (ρ k x)).mp ((hiff_all x (hδsub hx) (ρ k x)).mpr ⟨k, rfl⟩)
          exact ⟨⟨j.1, hlen0 ▸ j.2⟩, hj.symm⟩
        · rintro ⟨k, rfl⟩
          obtain ⟨j, hj⟩ := (hiff_all x (hδsub hx) (g_loc k)).mp ((hloc_iff x hx (g_loc k)).mpr ⟨⟨k.1, hlen0.symm ▸ k.2⟩, rfl⟩)
          exact ⟨j, hj.symm⟩
      exact congrFun (hsame_img s (fun k => ρ k x) g_loc (hmono_all x (hδsub hx)) hg_mono hrange) i
    have hx₀_mem : x₀ ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
    have hc_at : ContinuousAt (ρ_loc ⟨i.1, hlen0.symm ▸ i.2⟩) x₀ :=
      (hloc_c ⟨i.1, hlen0.symm ▸ i.2⟩ x₀ hx₀_mem).continuousAt (isOpen_Ioo.mem_nhds hx₀_mem)
    have hρ_at : ContinuousAt (ρ i) x₀ := by
      refine hc_at.congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx₀_mem] with x hx
      exact (heq_on x hx).symm
    exact hρ_at.continuousWithinAt
  exact ⟨s, ρ, hs_le, hcont_all, hmono_all, hiff_all⟩

/-! ### 7. Main Gluing Induction & `PlanarComplementComponentsBound` -/

private lemma root_curve_lim_of_bounded (F : Polynomial (Polynomial ℝ)) (hFmon : F.Monic)
    (xk δ₀ M : ℝ) (hδ₀pos : 0 < δ₀)
    (hMbd : ∀ x ∈ Set.Icc (xk - δ₀) (xk + δ₀), ∀ y : ℝ, M ≤ |y| → (F.map (Polynomial.evalRingHom x)).eval y ≠ 0)
    (ρ : ℝ → ℝ) (hρ_cont : ContinuousOn ρ (Set.Ioo xk (xk + δ₀)))
    (hρ_root : ∀ x ∈ Set.Ioo xk (xk + δ₀), (F.map (Polynomial.evalRingHom x)).eval (ρ x) = 0) :
    ∃ a ∈ (F.map (Polynomial.evalRingHom xk)).roots.toFinset,
      ∀ ε > 0, ∃ γ > 0, ∀ x ∈ Set.Ioo xk (xk + γ), |ρ x - a| < ε := by
  let fxk := F.map (Polynomial.evalRingHom xk)
  have hnear_roots : ∀ ε > 0, ∃ γ > 0, γ ≤ δ₀ ∧ ∀ x ∈ Set.Ioo xk (xk + γ),
      ∃ a ∈ fxk.roots.toFinset, |ρ x - a| < ε :=
    near_roots_of_evalXY_zero F hFmon xk δ₀ M hδ₀pos ρ hρ_root
      (fun x hxIoo => by
        by_contra hnot
        have hge : M ≤ |ρ x| := by
          by_contra hlt; push Not at hlt
          exact hnot (abs_le.mp (le_of_lt hlt))
        exact hMbd x ⟨by linarith [hxIoo.1], by linarith [hxIoo.2]⟩ _ hge (hρ_root x hxIoo))
  let rset := fxk.roots.toFinset
  have hε₀_ex : ∃ ε₀ > 0, ∀ a ∈ rset, ∀ b ∈ rset, a ≠ b → 3 * ε₀ < |a - b| := by
    let diffs := (rset.offDiag).image (fun p => |p.1 - p.2| / 4)
    by_cases hne : diffs.Nonempty
    · refine ⟨diffs.min' hne, ?_, ?_⟩
      · rcases Finset.mem_image.mp (Finset.min'_mem diffs hne) with ⟨⟨a, b⟩, hab, heq⟩
        rw [← heq]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hab).2.2)) (by norm_num)
      · intro a ha b hb hab
        have hle := Finset.min'_le diffs (|a - b| / 4)
          (Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩)
        have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
        linarith
    · refine ⟨1, zero_lt_one, fun a ha b hb hab => ?_⟩
      exact absurd ⟨|a - b| / 4, Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩⟩ hne
  obtain ⟨ε₀, hε₀pos, hε₀gap⟩ := hε₀_ex
  obtain ⟨γ₀, hγ₀pos, hγ₀le, hγ₀⟩ := hnear_roots ε₀ hε₀pos
  let x₁ := xk + γ₀ / 2
  have hx₁Ioo : x₁ ∈ Set.Ioo xk (xk + γ₀) := ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
  obtain ⟨a, ha_mem, ha_dist⟩ := hγ₀ x₁ hx₁Ioo
  have hstay : ∀ x ∈ Set.Ioo xk (xk + γ₀), |ρ x - a| < ε₀ := by
    let A := {x ∈ Set.Ioo xk (xk + γ₀) | |ρ x - a| < ε₀}
    let B := {x ∈ Set.Ioo xk (xk + γ₀) | ∃ b ∈ rset, b ≠ a ∧ |ρ x - b| < ε₀}
    have hcont_i : ContinuousOn ρ (Set.Ioo xk (xk + γ₀)) :=
      hρ_cont.mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    have hAo : IsOpen A := by
      have : A = Set.Ioo xk (xk + γ₀) ∩ (fun x => |ρ x - a|) ⁻¹' Set.Iio ε₀ := by ext x; simp [A]
      rw [this]
      exact ((hcont_i.sub continuousOn_const).abs).isOpen_inter_preimage isOpen_Ioo isOpen_Iio
    have hBo : IsOpen B := by
      have : B = ⋃ b ∈ rset.erase a, (Set.Ioo xk (xk + γ₀) ∩ (fun x => |ρ x - b|) ⁻¹' Set.Iio ε₀) := by
        ext x; simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
        exact ⟨fun ⟨hx, b, hb, hba, hd⟩ => ⟨b, ⟨hba, hb⟩, hx, hd⟩,
               fun ⟨b, ⟨hba, hb⟩, hx, hd⟩ => ⟨hx, b, hb, hba, hd⟩⟩
      rw [this]
      exact isOpen_biUnion fun b _ => ((hcont_i.sub continuousOn_const).abs).isOpen_inter_preimage isOpen_Ioo isOpen_Iio
    have hcov : Set.Ioo xk (xk + γ₀) ⊆ A ∪ B := by
      intro x hx
      obtain ⟨b, hb, hdb⟩ := hγ₀ x hx
      by_cases hba : b = a
      · exact Or.inl ⟨hx, hba ▸ hdb⟩
      · exact Or.inr ⟨hx, b, hb, hba, hdb⟩
    intro x hx
    by_contra hnot
    have hxB : x ∈ B := (hcov hx).resolve_left (fun h => hnot h.2)
    obtain ⟨t, _, htA, htB⟩ := isPreconnected_Ioo A B hAo hBo hcov ⟨x₁, hx₁Ioo, hx₁Ioo, ha_dist⟩ ⟨x, hx, hxB⟩
    rcases htB.2 with ⟨b, hb, hba, htb⟩
    have hgap := hε₀gap a ha_mem b hb hba.symm
    have htri : |a - b| ≤ |ρ t - a| + |ρ t - b| := by
      have : a - b = (ρ t - b) - (ρ t - a) := by ring
      rw [this]; linarith [abs_sub (ρ t - b) (ρ t - a)]
    linarith [htA.2, htb]
  refine ⟨a, ha_mem, fun ε hε => ?_⟩
  let ε' := min ε ε₀
  obtain ⟨γ', hγ'pos, _, hγ'⟩ := hnear_roots ε' (lt_min hε hε₀pos)
  refine ⟨min γ' γ₀, lt_min hγ'pos hγ₀pos, fun x hx => ?_⟩
  have hx0 : x ∈ Set.Ioo xk (xk + γ₀) := ⟨hx.1, by linarith [hx.2, min_le_right γ' γ₀]⟩
  have hx' : x ∈ Set.Ioo xk (xk + γ') := ⟨hx.1, by linarith [hx.2, min_le_left γ' γ₀]⟩
  obtain ⟨b, hb, hdb⟩ := hγ' x hx'
  have hba : b = a := by
    by_contra hne
    have hgap := hε₀gap a ha_mem b hb (Ne.symm hne)
    have hda := hstay x hx0
    have htri : |a - b| ≤ |ρ x - a| + |ρ x - b| := by
      have : a - b = (ρ x - b) - (ρ x - a) := by ring
      rw [this]; linarith [abs_sub (ρ x - b) (ρ x - a)]
    linarith [min_le_right ε ε₀]
  rw [← hba]; exact lt_of_lt_of_le hdb (min_le_left ε ε₀)

private lemma root_curve_fiber_card_le_multiplicity (F : Polynomial (Polynomial ℝ)) (hFmon : F.Monic)
    (xk δ₀ : ℝ) (hδ₀pos : 0 < δ₀) (sR : ℕ) (ρR : Fin sR → ℝ → ℝ)
    (hρR_mono : ∀ x ∈ Set.Ioo xk (xk + δ₀), StrictMono (fun i => ρR i x))
    (hρR_root : ∀ x ∈ Set.Ioo xk (xk + δ₀), ∀ i : Fin sR, (F.map (Polynomial.evalRingHom x)).eval (ρR i x) = 0)
    (limR : Fin sR → ℝ)
    (hlimR_tendsto : ∀ i : Fin sR, ∀ ε > 0, ∃ γ > 0, ∀ x ∈ Set.Ioo xk (xk + γ), |ρR i x - limR i| < ε)
    (a : ℝ) :
    (Finset.univ.filter (fun i : Fin sR => limR i = a)).card ≤
      (F.map (Polynomial.evalRingHom xk)).rootMultiplicity a := by
  let fxk := F.map (Polynomial.evalRingHom xk)
  have hfxk_ne : fxk ≠ 0 := (hFmon.map _).ne_zero
  let S := Finset.univ.filter (fun i : Fin sR => limR i = a)
  let c := S.card
  apply le_rootMultiplicity_of_iterate_deriv_eq_zero c fxk a hfxk_ne
  intro l hl
  by_contra hne0
  have hder_c : Continuous (fun p : ℝ × ℝ => evalXY (Polynomial.derivative^[l] F) p.1 p.2) :=
    evalXY_continuous_prod (Polynomial.derivative^[l] F)
  have hder_eq : ∀ x y, evalXY (Polynomial.derivative^[l] F) x y =
      (Polynomial.derivative^[l] (F.map (Polynomial.evalRingHom x))).eval y := by
    intro x y
    unfold evalXY
    congr 1
    clear hl hne0 hder_c
    induction l with
    | zero => rfl
    | succ t iht =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← Polynomial.derivative_map, iht]
  have hopen : IsOpen {p : ℝ × ℝ | evalXY (Polynomial.derivative^[l] F) p.1 p.2 ≠ 0} :=
    isOpen_ne_fun hder_c continuous_const
  have hmem0 : (xk, a) ∈ {p : ℝ × ℝ | evalXY (Polynomial.derivative^[l] F) p.1 p.2 ≠ 0} := by
    change evalXY (Polynomial.derivative^[l] F) xk a ≠ 0
    rw [hder_eq]; exact hne0
  obtain ⟨η, hηpos, hηball⟩ := Metric.isOpen_iff.mp hopen (xk, a) hmem0
  have hγ_ex : ∃ γ > 0, γ ≤ min (η / 2) δ₀ ∧ ∀ i ∈ S, ∀ x ∈ Set.Ioo xk (xk + γ), |ρR i x - a| < η / 2 := by
    have h1 : ∀ i ∈ S, ∃ γ > 0, ∀ x ∈ Set.Ioo xk (xk + γ), |ρR i x - a| < η / 2 := by
      intro i hi
      have heq : limR i = a := (Finset.mem_filter.mp hi).2
      rw [← heq]; exact hlimR_tendsto i (η / 2) (half_pos hηpos)
    by_cases hSne : S.Nonempty
    · choose γi hγi_pos hγi using fun i : S => h1 i.1 i.2
      let γs := Finset.univ.image γi
      have hγsne : γs.Nonempty := (Finset.univ_nonempty_iff.mpr (S.nonempty_coe_sort.mpr hSne)).image γi
      let γ := min (γs.min' hγsne) (min (η / 2) δ₀)
      have hγpos : 0 < γ := by
        refine lt_min ?_ (lt_min (half_pos hηpos) hδ₀pos)
        rcases Finset.mem_image.mp (Finset.min'_mem γs hγsne) with ⟨i, _, hi⟩
        rw [← hi]; exact hγi_pos i
      refine ⟨γ, hγpos, min_le_right _ _, fun i hi x hx => hγi ⟨i, hi⟩ x ⟨hx.1, ?_⟩⟩
      have hle := Finset.min'_le γs (γi ⟨i, hi⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      linarith [hx.2, min_le_left (γs.min' hγsne) (min (η / 2) δ₀)]
    · exact ⟨min (η / 2) δ₀, lt_min (half_pos hηpos) hδ₀pos, le_rfl, fun i hi => absurd ⟨i, hi⟩ hSne⟩
  obtain ⟨γ, hγpos, hγle, hγ⟩ := hγ_ex
  let x := xk + γ / 2
  have hxγ : x ∈ Set.Ioo xk (xk + γ) := ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
  have hxR : x ∈ Set.Ioo xk (xk + δ₀) := ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith [min_le_right (η / 2) δ₀]⟩
  let slist := S.sort (· ≤ ·)
  have hslen : slist.length = c := Finset.length_sort _
  let r : Fin c → ℝ := fun idx => ρR (slist.get ⟨idx.1, by rw [hslen]; exact idx.2⟩) x
  have hr_mono : StrictMono r := by
    intro idx1 idx2 hlt
    apply hρR_mono x hxR
    have hnd := Finset.sort_nodup S (· ≤ ·)
    have hpw := Finset.pairwise_sort S (· ≤ ·)
    have hle := List.pairwise_iff_get.mp hpw ⟨idx1.1, by rw [hslen]; exact idx1.2⟩ ⟨idx2.1, by rw [hslen]; exact idx2.2⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hlt))
    have hne : slist.get ⟨idx1.1, by rw [hslen]; exact idx1.2⟩ ≠ slist.get ⟨idx2.1, by rw [hslen]; exact idx2.2⟩ := fun h => by have heq := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd h); exact ne_of_lt (Fin.lt_def.mp hlt) heq
    exact lt_of_le_of_ne hle hne
  have hr_mem : ∀ idx : Fin c, r idx ∈ Set.Icc (a - η / 2) (a + η / 2) := by
    intro idx
    have hmemS : slist.get ⟨idx.1, by rw [hslen]; exact idx.2⟩ ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem slist _)
    have hd := abs_lt.mp (hγ _ hmemS x hxγ)
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hr_root : ∀ idx : Fin c, (F.map (Polynomial.evalRingHom x)).eval (r idx) = 0 :=
    fun idx => hρR_root x hxR _
  obtain ⟨w, hwIcc, hdw⟩ := repeated_rolle_polynomial c (F.map (Polynomial.evalRingHom x)) (a - η / 2) (a + η / 2)
    r hr_mono hr_mem hr_root l hl
  have hw_ball : (x, w) ∈ Metric.ball (xk, a) η := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by dsimp only [x]; linarith [min_le_left (η / 2) δ₀], by dsimp only [x]; linarith [min_le_left (η / 2) δ₀]⟩,
           ⟨by linarith [hwIcc.1], by linarith [hwIcc.2]⟩⟩
  exact hηball hw_ball (by rw [hder_eq]; exact hdw)

set_option maxHeartbeats 400000 in
lemma component_card_le_of_monic_sqfree {d : ℕ} (hd : 1 ≤ d)
    (F : Polynomial (Polynomial ℝ)) (hFmon : F.Monic) (hFdeg : F.natDegree = d)
    (hFtd : HasTotalDegLe F d) (hsq : Squarefree F) :
    let q := fromPolyXY' F
    Finite (ComponentSet2D q) ∧ Nat.card (ComponentSet2D q) ≤ d ^ 2 + 1 := by
  classical
  intro q
  have hq_eval : ∀ u : Fin 2 → ℝ, MvPolynomial.eval u q = evalXY F (u 0) (u 1) :=
    eval_fromPolyXY' F
  let R := (sylvesterMatrix d F F.derivative).det
  have hRne : R ≠ 0 := sylvesterDet_ne_zero_of_squarefree hd F hFmon hFdeg hsq
  have hsimple_of_R : ∀ x : ℝ, R.eval x ≠ 0 → ∀ y : ℝ, evalXY F x y = 0 →
      (F.map (Polynomial.evalRingHom x)).derivative.eval y ≠ 0 := by
    intro x hRx y hy0 hy'0
    let f₀ := F.map (Polynomial.evalRingHom x)
    have hf₀_ne : f₀ ≠ 0 := (hFmon.map _).ne_zero
    have hge2 : 2 ≤ f₀.rootMultiplicity y := by
      refine le_rootMultiplicity_of_iterate_deriv_eq_zero 2 f₀ y hf₀_ne ?_
      intro l hl
      interval_cases l
      · exact hy0
      · exact hy'0
    have hgcd_pos : 1 ≤ (EuclideanDomain.gcd f₀ f₀.derivative).natDegree := by
      have hmem : y ∈ f₀.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf₀_ne).mpr hy0)
      have h1 := excess_rootMultiplicity_le_gcd_natDegree f₀ hf₀_ne
      have h2 : f₀.rootMultiplicity y - 1 ≤ ∑ z ∈ f₀.roots.toFinset, (f₀.rootMultiplicity z - 1) :=
        Finset.single_le_sum (f := fun z => f₀.rootMultiplicity z - 1) (fun _ _ => Nat.zero_le _) hmem
      omega
    have hdvd : Polynomial.X - Polynomial.C x ∣ R :=
      dvd_trans (dvd_pow_self _ (Nat.one_le_iff_ne_zero.mp hgcd_pos)) (sylvesterDet_dvd_pow_gcd hd F hFmon hFdeg x)
    exact hRx (Polynomial.dvd_iff_isRoot.mp hdvd)
  let rlist := R.roots.toFinset.sort (· ≤ ·)
  let m := rlist.length
  have hr_strict : ∀ i j : Fin m, i < j → rlist.get i < rlist.get j := by
    intro i j hij
    have hnd := Finset.sort_nodup R.roots.toFinset (· ≤ ·)
    have hpw := Finset.pairwise_sort R.roots.toFinset (· ≤ ·)
    exact lt_of_le_of_ne (List.pairwise_iff_get.mp hpw i j hij)
      (fun h => ne_of_lt hij (List.nodup_iff_injective_get.mp hnd h))
  let strip : Fin (m + 1) → Set ℝ := fun k =>
    if hk0 : k.1 = 0 then
      if hm0 : m = 0 then Set.univ else Set.Iio (rlist.get ⟨0, Nat.pos_of_ne_zero hm0⟩)
    else if hkm : k.1 = m then
      Set.Ioi (rlist.get ⟨m - 1, by omega⟩)
    else
      Set.Ioo (rlist.get ⟨k.1 - 1, by omega⟩) (rlist.get ⟨k.1, by omega⟩)
  have hstrip_props : ∀ k : Fin (m + 1),
      IsOpen (strip k) ∧ Convex ℝ (strip k) ∧ (strip k).Nonempty ∧
      (∀ x ∈ strip k, R.eval x ≠ 0) := by
    intro k
    have hnot_root : ∀ x : ℝ, (∀ i : Fin m, x ≠ rlist.get i) → R.eval x ≠ 0 := by
      intro x hx h0
      have hmem : x ∈ rlist := (Finset.mem_sort (· ≤ ·)).mpr
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRne).mpr h0))
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
      exact hx i hi.symm
    dsimp only [strip]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceDIte]
      by_cases hm0 : m = 0
      · simp only [hm0, ↓reduceDIte]
        exact ⟨isOpen_univ, convex_univ, ⟨0, Set.mem_univ 0⟩, fun x _ => hnot_root x (fun i => absurd i.2 (by omega))⟩
      · simp only [hm0, ↓reduceDIte]
        refine ⟨isOpen_Iio, convex_Iio _, ⟨rlist.get ⟨0, Nat.pos_of_ne_zero hm0⟩ - 1, Set.mem_Iio.mpr (by linarith)⟩, fun x hx => hnot_root x fun i => ?_⟩
        have hle : rlist.get ⟨0, Nat.pos_of_ne_zero hm0⟩ ≤ rlist.get i := by
          by_cases hi0 : i.1 = 0
          · have : i = ⟨0, Nat.pos_of_ne_zero hm0⟩ := Fin.ext hi0; rw [this]
          · exact le_of_lt (hr_strict ⟨0, Nat.pos_of_ne_zero hm0⟩ i (Nat.pos_of_ne_zero hi0))
        linarith [Set.mem_Iio.mp hx]
    · simp only [hk0, ↓reduceDIte]
      by_cases hkm : k.1 = m
      · simp only [hkm, ↓reduceDIte]
        refine ⟨isOpen_Ioi, convex_Ioi _, ⟨rlist.get ⟨m - 1, by omega⟩ + 1, Set.mem_Ioi.mpr (by linarith)⟩, fun x hx => hnot_root x fun i => ?_⟩
        have hle : rlist.get i ≤ rlist.get ⟨m - 1, by omega⟩ := by
          by_cases him : i.1 = m - 1
          · have : i = ⟨m - 1, by omega⟩ := Fin.ext him; rw [this]
          · exact le_of_lt (hr_strict i ⟨m - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)))
        linarith [Set.mem_Ioi.mp hx]
      · simp only [hkm, ↓reduceDIte]
        have hlt : rlist.get ⟨k.1 - 1, by omega⟩ < rlist.get ⟨k.1, by omega⟩ :=
          hr_strict ⟨k.1 - 1, by omega⟩ ⟨k.1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
        refine ⟨isOpen_Ioo, convex_Ioo _ _, ⟨(rlist.get ⟨k.1 - 1, by omega⟩ + rlist.get ⟨k.1, by omega⟩) / 2, by constructor <;> linarith⟩,
          fun x hx => hnot_root x fun i => ?_⟩
        by_cases hi : i.1 ≤ k.1 - 1
        · have hle : rlist.get i ≤ rlist.get ⟨k.1 - 1, by omega⟩ := by
            by_cases heq : i.1 = k.1 - 1
            · exact le_of_eq (congrArg rlist.get (Fin.ext heq))
            · exact le_of_lt (hr_strict i ⟨k.1 - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)))
          linarith [hx.1]
        · have hge : rlist.get ⟨k.1, by omega⟩ ≤ rlist.get i := by
            by_cases heq : i.1 = k.1
            · exact le_of_eq (congrArg rlist.get (Fin.ext heq.symm))
            · exact le_of_lt (hr_strict ⟨k.1, by omega⟩ i (Fin.lt_def.mpr (by dsimp; omega)))
          linarith [hx.2]
  have hbands : ∀ k : Fin (m + 1), ∃ (s : ℕ) (ρ : Fin s → ℝ → ℝ),
      s ≤ d ∧ (∀ i, ContinuousOn (ρ i) (strip k)) ∧
      (∀ x ∈ strip k, StrictMono (fun i => ρ i x)) ∧
      (∀ x ∈ strip k, ∀ y : ℝ, evalXY F x y = 0 ↔ ∃ i : Fin s, y = ρ i x) := by
    intro k
    rcases hstrip_props k with ⟨ho, hc, hne, hR⟩
    obtain ⟨s, ρ, hs, hcont, hmono, hiff⟩ :=
      global_simple_root_bands F hFmon ho hc hne (fun x hx => hsimple_of_R x (hR x hx))
    exact ⟨s, ρ, hFdeg ▸ hs, hcont, hmono, hiff⟩
  choose sf ρf hsf_le hρf_cont hρf_mono hρf_iff using hbands
  let bandSet : ∀ (k : Fin (m + 1)), Fin (sf k + 1) → Set (Fin 2 → ℝ) := fun k j =>
    if hs0 : sf k = 0 then
      {u : Fin 2 → ℝ | u 0 ∈ strip k}
    else if hj0 : j.1 = 0 then
      {u : Fin 2 → ℝ | u 0 ∈ strip k ∧ u 1 < ρf k ⟨0, Nat.pos_of_ne_zero hs0⟩ (u 0)}
    else if hjs : j.1 = sf k then
      {u : Fin 2 → ℝ | u 0 ∈ strip k ∧ ρf k ⟨sf k - 1, by omega⟩ (u 0) < u 1}
    else
      {u : Fin 2 → ℝ | u 0 ∈ strip k ∧
        ρf k ⟨j.1 - 1, by omega⟩ (u 0) < u 1 ∧ u 1 < ρf k ⟨j.1, by omega⟩ (u 0)}
  have hband_sub : ∀ k j, ∀ u ∈ bandSet k j, MvPolynomial.eval u q ≠ 0 := by
    intro k j u hu h0
    rw [hq_eval] at h0
    dsimp only [bandSet] at hu
    by_cases hs0 : sf k = 0
    · simp only [hs0, ↓reduceDIte] at hu
      obtain ⟨i, _⟩ := (hρf_iff k (u 0) hu (u 1)).mp h0
      exact absurd i.2 (by omega)
    · simp only [hs0, ↓reduceDIte] at hu
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte] at hu
        obtain ⟨i, hi⟩ := (hρf_iff k (u 0) hu.1 (u 1)).mp h0
        have hle : ρf k ⟨0, Nat.pos_of_ne_zero hs0⟩ (u 0) ≤ ρf k i (u 0) :=
          (hρf_mono k (u 0) hu.1).monotone (Nat.zero_le _)
        linarith [hu.2]
      · simp only [hj0, ↓reduceDIte] at hu
        by_cases hjs : j.1 = sf k
        · simp only [hjs, ↓reduceDIte] at hu
          obtain ⟨i, hi⟩ := (hρf_iff k (u 0) hu.1 (u 1)).mp h0
          have hle : ρf k i (u 0) ≤ ρf k ⟨sf k - 1, by omega⟩ (u 0) :=
            (hρf_mono k (u 0) hu.1).monotone (by change i.1 ≤ sf k - 1; omega)
          linarith [hu.2]
        · simp only [hjs, ↓reduceDIte] at hu
          obtain ⟨i, hi⟩ := (hρf_iff k (u 0) hu.1 (u 1)).mp h0
          by_cases hilt : i.1 ≤ j.1 - 1
          · have hle : ρf k i (u 0) ≤ ρf k ⟨j.1 - 1, by omega⟩ (u 0) :=
              (hρf_mono k (u 0) hu.1).monotone hilt
            linarith [hu.2.1]
          · have hge : ρf k ⟨j.1, by omega⟩ (u 0) ≤ ρf k i (u 0) :=
              (hρf_mono k (u 0) hu.1).monotone (Fin.le_def.mpr (by dsimp; omega))
            linarith [hu.2.2]
  have hband_preconn : ∀ k j, IsPreconnected (bandSet k j) := by
    intro k j
    rcases hstrip_props k with ⟨_, hconv, _, _⟩
    dsimp only [bandSet]
    by_cases hs0 : sf k = 0
    · simp only [hs0, ↓reduceDIte]
      have hhomeo : {u : Fin 2 → ℝ | u 0 ∈ strip k} =
          (fun p : ℝ × ℝ => (fun i : Fin 2 => if i = 0 then p.1 else p.2)) '' (strip k ×ˢ Set.univ) := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true]
        exact ⟨fun h => ⟨(u 0, u 1), h, by ext i; fin_cases i <;> rfl⟩, fun ⟨p, hp, heq⟩ => by rw [← heq]; exact hp⟩
      rw [hhomeo]
      exact (hconv.isPreconnected.prod isPreconnected_univ).image _
        (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd).continuousOn
    · simp only [hs0, ↓reduceDIte]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte]
        exact isPreconnected_bot_band hconv (hρf_cont k ⟨0, Nat.pos_of_ne_zero hs0⟩)
      · simp only [hj0, ↓reduceDIte]
        by_cases hjs : j.1 = sf k
        · simp only [hjs, ↓reduceDIte]
          exact isPreconnected_top_band hconv (hρf_cont k ⟨sf k - 1, by omega⟩)
        · simp only [hjs, ↓reduceDIte]
          exact isPreconnected_open_band hconv (hρf_cont k ⟨j.1 - 1, by omega⟩) (hρf_cont k ⟨j.1, by omega⟩)
            (fun x hx => hρf_mono k x hx (Fin.lt_def.mpr (by dsimp; omega)))
  have hcover_comp : ∀ C ∈ Set.range (connectedComponent : PlanarComplement q → Set (PlanarComplement q)),
      ∃ (k : Fin (m + 1)) (j : Fin (sf k + 1)) (u : PlanarComplement q),
        u.1 ∈ bandSet k j ∧ connectedComponent u = C := by
    intro C hC
    rcases hC with ⟨u₀, rfl⟩
    have hopenU : IsOpen {u : Fin 2 → ℝ | MvPolynomial.eval u q ≠ 0} :=
      isOpen_ne_fun (continuous_mvEval q) continuous_const
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopenU u₀.1 u₀.2
    obtain ⟨x, hxIoo, hxnot⟩ := exists_mem_Ioo_not_mem_finset (by linarith : u₀.1 0 - ε < u₀.1 0 + ε) R.roots.toFinset
    let u1 : Fin 2 → ℝ := fun i => if i = 0 then x else u₀.1 1
    have hu1_ball : u1 ∈ Metric.ball u₀.1 ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hεpos]
      intro i; fin_cases i
      · change dist x (u₀.1 0) < ε; rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hxIoo.1, hxIoo.2]
      · change dist (u₀.1 1) (u₀.1 1) < ε; simpa using hεpos
    have hu1_mem : MvPolynomial.eval u1 q ≠ 0 := hball hu1_ball
    have hsame_comp : connectedComponent (⟨u1, hu1_mem⟩ : PlanarComplement q) = connectedComponent u₀ := by
      have hconn_ball : IsPreconnected ((Subtype.val : PlanarComplement q → Fin 2 → ℝ) ⁻¹' Metric.ball u₀.1 ε) :=
        isPreconnected_subtype_preimage (convex_ball u₀.1 ε).isPreconnected (fun v hv => hball hv)
      have hsub := hconn_ball.subset_connectedComponent (show u₀ ∈ _ from Metric.mem_ball_self hεpos)
      exact (connectedComponent_eq (hsub hu1_ball)).symm
    have hx_strip : ∃ k : Fin (m + 1), x ∈ strip k := by
      by_cases hm0 : m = 0
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [strip, hm0]⟩
      · by_cases hlt0 : x < rlist.get ⟨0, Nat.pos_of_ne_zero hm0⟩
        · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by dsimp only [strip]; simp only [hm0, ↓reduceDIte]; exact hlt0⟩
        · by_cases hgt : rlist.get ⟨m - 1, by omega⟩ < x
          · exact ⟨⟨m, Nat.lt_succ_self m⟩, by dsimp only [strip]; simp only [hm0, ↓reduceDIte]; exact hgt⟩
          · have hne_lt : ∀ i : Fin m, x ≠ rlist.get i := fun i heq =>
              hxnot ((Finset.mem_sort (· ≤ ·)).mp (heq ▸ List.get_mem rlist i))
            have h0lt : rlist.get ⟨0, Nat.pos_of_ne_zero hm0⟩ < x :=
              lt_of_le_of_ne (not_lt.mp hlt0) (hne_lt _).symm
            let S := Finset.univ.filter (fun i : Fin m => rlist.get i < x)
            have hSne : S.Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0lt⟩⟩
            let imax := S.max' hSne
            have himax_lt : rlist.get imax < x := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
            have himax_ne_last : imax.1 < m - 1 := by
              by_contra hge
              have : imax = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := imax.2; omega)
              rw [this] at himax_lt; exact hgt himax_lt
            have hnext_gt : x < rlist.get ⟨imax.1 + 1, by omega⟩ := by
              by_contra hle
              have hlt' : rlist.get ⟨imax.1 + 1, by omega⟩ < x :=
                lt_of_le_of_ne (not_lt.mp hle) (hne_lt _).symm
              have hle_max := Finset.le_max' S ⟨imax.1 + 1, by omega⟩
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
              change imax.1 + 1 ≤ imax.1 at hle_max; omega
            refine ⟨⟨imax.1 + 1, by omega⟩, ?_⟩
            simp only [strip, show ¬ (imax.1 + 1 = 0) by omega, ↓reduceDIte,
              show ¬ (imax.1 + 1 = m) by omega, Nat.add_sub_cancel]
            exact ⟨himax_lt, hnext_gt⟩
    obtain ⟨k, hk⟩ := hx_strip
    have hu1_band : ∃ j : Fin (sf k + 1), u1 ∈ bandSet k j := by
      have hne0 : evalXY F x (u1 1) ≠ 0 := by simpa [u1, hq_eval] using hu1_mem
      by_cases hs0 : sf k = 0
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [bandSet, hs0, u1, hk]⟩
      · by_cases hlt0 : u1 1 < ρf k ⟨0, Nat.pos_of_ne_zero hs0⟩ x
        · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by dsimp only [bandSet]; simp only [hs0, ↓reduceDIte]; exact ⟨by simpa [u1] using hk, by simpa [u1] using hlt0⟩⟩
        · by_cases hgt : ρf k ⟨sf k - 1, by omega⟩ x < u1 1
          · exact ⟨⟨sf k, Nat.lt_succ_self _⟩, by dsimp only [bandSet]; simp only [hs0, ↓reduceDIte]; exact ⟨by simpa [u1] using hk, by simpa [u1] using hgt⟩⟩
          · have hne_root : ∀ i : Fin (sf k), u1 1 ≠ ρf k i x := fun i heq =>
              hne0 ((hρf_iff k x hk (u1 1)).mpr ⟨i, heq⟩)
            have h0lt : ρf k ⟨0, Nat.pos_of_ne_zero hs0⟩ x < u1 1 :=
              lt_of_le_of_ne (not_lt.mp hlt0) (hne_root _).symm
            let S := Finset.univ.filter (fun i : Fin (sf k) => ρf k i x < u1 1)
            have hSne : S.Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hs0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0lt⟩⟩
            let imax := S.max' hSne
            have himax_lt : ρf k imax x < u1 1 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
            have himax_ne_last : imax.1 < sf k - 1 := by
              by_contra hge
              have : imax = ⟨sf k - 1, by omega⟩ := Fin.ext (by dsimp; have := imax.2; omega)
              rw [this] at himax_lt; exact hgt himax_lt
            have hnext_gt : u1 1 < ρf k ⟨imax.1 + 1, by omega⟩ x := by
              by_contra hle
              have hlt' : ρf k ⟨imax.1 + 1, by omega⟩ x < u1 1 :=
                lt_of_le_of_ne (not_lt.mp hle) (hne_root _).symm
              have hle_max := Finset.le_max' S ⟨imax.1 + 1, by omega⟩
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
              change imax.1 + 1 ≤ imax.1 at hle_max; omega
            refine ⟨⟨imax.1 + 1, by omega⟩, ?_⟩
            simp only [bandSet, hs0, ↓reduceDIte, show ¬ (imax.1 + 1 = 0) by omega,
              show ¬ (imax.1 + 1 = sf k) by omega, Nat.add_sub_cancel]
            exact ⟨by simpa [u1] using hk, by simpa [u1] using himax_lt, by simpa [u1] using hnext_gt⟩
    obtain ⟨j, hj⟩ := hu1_band
    exact ⟨k, j, ⟨u1, hu1_mem⟩, hj, hsame_comp⟩
  have hband_ne : ∀ k j, (bandSet k j).Nonempty := by
    intro k j
    obtain ⟨x, hx⟩ := (hstrip_props k).2.2.1
    dsimp only [bandSet]
    by_cases hs0 : sf k = 0
    · simp only [hs0, ↓reduceDIte]; exact ⟨fun i => if i = 0 then x else 0, by simp [hx]⟩
    · simp only [hs0, ↓reduceDIte]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte]
        exact ⟨fun i => if i = 0 then x else ρf k ⟨0, Nat.pos_of_ne_zero hs0⟩ x - 1, by simp [hx]⟩
      · simp only [hj0, ↓reduceDIte]
        by_cases hjs : j.1 = sf k
        · simp only [hjs, ↓reduceDIte]
          exact ⟨fun i => if i = 0 then x else ρf k ⟨sf k - 1, by omega⟩ x + 1, by simp [hx]⟩
        · simp only [hjs, ↓reduceDIte]
          have hlt : ρf k ⟨j.1 - 1, by omega⟩ x < ρf k ⟨j.1, by omega⟩ x :=
            hρf_mono k x hx (show (⟨j.1 - 1, by omega⟩ : Fin (sf k)) < ⟨j.1, by omega⟩ from Fin.lt_def.mpr (by dsimp; omega))
          exact ⟨fun i => if i = 0 then x else (ρf k ⟨j.1 - 1, by omega⟩ x + ρf k ⟨j.1, by omega⟩ x) / 2,
            by simp [hx]; constructor <;> linarith⟩
  let repOf : ∀ (k : Fin (m + 1)), Fin (sf k + 1) → PlanarComplement q := fun k j =>
    ⟨(hband_ne k j).choose, hband_sub k j _ (hband_ne k j).choose_spec⟩
  let compOf : ∀ (k : Fin (m + 1)), Fin (sf k + 1) → Set (PlanarComplement q) := fun k j =>
    connectedComponent (repOf k j)
  have hband_same_comp : ∀ k j (u : PlanarComplement q), u.1 ∈ bandSet k j →
      connectedComponent u = compOf k j := by
    intro k j u hu
    have hpre : IsPreconnected ((Subtype.val : PlanarComplement q → Fin 2 → ℝ) ⁻¹' bandSet k j) :=
      isPreconnected_subtype_preimage (hband_preconn k j) (fun v hv => hband_sub k j v hv)
    have hsub := hpre.subset_connectedComponent (show repOf k j ∈ _ from (hband_ne k j).choose_spec)
    exact (connectedComponent_eq (hsub hu)).symm
  let allComps : Finset (Set (PlanarComplement q)) :=
    Finset.univ.biUnion (fun k : Fin (m + 1) => Finset.univ.image (fun j : Fin (sf k + 1) => compOf k j))
  have hsub_all : Set.range (connectedComponent : PlanarComplement q → Set (PlanarComplement q)) ⊆ (allComps : Set (Set (PlanarComplement q))) := by
    intro C hC
    obtain ⟨k, j, u, hu, hCu⟩ := hcover_comp C hC
    rw [← hCu, hband_same_comp k j u hu]
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  have hfin : Finite (ComponentSet2D q) := Set.Finite.to_subtype (allComps.finite_toSet.subset hsub_all)
  let prefComps : Fin (m + 1) → Finset (Set (PlanarComplement q)) := fun k =>
    (Finset.univ.filter (fun l : Fin (m + 1) => l.1 ≤ k.1)).biUnion
      (fun l => Finset.univ.image (fun j : Fin (sf l + 1) => compOf l j))
  have hall_eq : allComps = prefComps ⟨m, Nat.lt_succ_self m⟩ := by
    ext C; simp only [allComps, prefComps, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨l, hl⟩ => ⟨l, Nat.le_of_lt_succ l.2, hl⟩, fun ⟨l, _, hl⟩ => ⟨l, hl⟩⟩
  have hstep_new : ∀ k : Fin m,
      ((Finset.univ.image (fun j : Fin (sf ⟨k.1 + 1, by omega⟩ + 1) => compOf ⟨k.1 + 1, by omega⟩ j)) \
       (Finset.univ.image (fun j : Fin (sf ⟨k.1, by omega⟩ + 1) => compOf ⟨k.1, by omega⟩ j))).card ≤
      ∑ y ∈ (F.map (Polynomial.evalRingHom (rlist.get k))).roots.toFinset,
        ((F.map (Polynomial.evalRingHom (rlist.get k))).rootMultiplicity y - 1) := by
    intro k
    let xk := rlist.get k
    let fxk := F.map (Polynomial.evalRingHom xk)
    have hfxk_ne : fxk ≠ 0 := (hFmon.map _).ne_zero
    let kL : Fin (m + 1) := ⟨k.1, by omega⟩
    let kR : Fin (m + 1) := ⟨k.1 + 1, by omega⟩
    let sR := sf kR
    have hδ₀_ex : ∃ δ₀ > 0, Set.Ioo (xk - δ₀) xk ⊆ strip kL ∧ Set.Ioo xk (xk + δ₀) ⊆ strip kR := by
      have hL : ∃ δL > 0, Set.Ioo (xk - δL) xk ⊆ strip kL := by
        dsimp only [strip, kL]
        by_cases hk0 : k.1 = 0
        · simp only [hk0, show m ≠ 0 by omega, ↓reduceDIte]
          refine ⟨1, zero_lt_one, fun x hx => ?_⟩
          have : rlist.get ⟨0, by omega⟩ = xk := by congr 1; exact Fin.ext hk0.symm
          rw [this]; exact hx.2
        · simp only [hk0, show ¬ (k.1 = m) by omega, ↓reduceDIte]
          have hlt : rlist.get ⟨k.1 - 1, by omega⟩ < xk := hr_strict ⟨k.1 - 1, by omega⟩ k (Fin.lt_def.mpr (by dsimp; omega))
          refine ⟨xk - rlist.get ⟨k.1 - 1, by omega⟩, sub_pos.mpr hlt, fun x hx => ⟨by linarith [hx.1], hx.2⟩⟩
      have hR : ∃ δR > 0, Set.Ioo xk (xk + δR) ⊆ strip kR := by
        dsimp only [strip, kR]
        simp only [show ¬ (k.1 + 1 = 0) by omega, ↓reduceDIte]
        by_cases hkm : k.1 + 1 = m
        · simp only [hkm, ↓reduceDIte]
          refine ⟨1, zero_lt_one, fun x hx => ?_⟩
          have : rlist.get ⟨m - 1, by omega⟩ = xk := by dsimp only [xk]; congr 1; exact Fin.ext (by dsimp; omega)
          rw [this]; exact hx.1
        · simp only [hkm, ↓reduceDIte]
          have hlt : xk < rlist.get ⟨k.1 + 1, by omega⟩ := hr_strict k ⟨k.1 + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
          have heq : rlist.get ⟨k.1 + 1 - 1, by omega⟩ = xk := by dsimp only [xk]; congr 1
          rw [heq]
          refine ⟨rlist.get ⟨k.1 + 1, by omega⟩ - xk, sub_pos.mpr hlt, fun x hx => ⟨hx.1, by linarith [hx.2]⟩⟩
      obtain ⟨δL, hδL, hsubL⟩ := hL
      obtain ⟨δR, hδR, hsubR⟩ := hR
      exact ⟨min δL δR, lt_min hδL hδR,
        fun x hx => hsubL ⟨by linarith [hx.1, min_le_left δL δR], hx.2⟩,
        fun x hx => hsubR ⟨hx.1, by linarith [hx.2, min_le_right δL δR]⟩⟩
    obtain ⟨δ₀, hδ₀pos, hsubL, hsubR⟩ := hδ₀_ex
    obtain ⟨M, hMpos, hMbd⟩ := uniform_root_bound_on_Icc F hFmon (xk - δ₀) (xk + δ₀)
    have hbridge : ∀ (j : Fin (sR + 1)) (y₀ : ℝ), evalXY F xk y₀ ≠ 0 →
        (∀ γ > 0, ∃ x ∈ Set.Ioo xk (xk + γ), (fun i : Fin 2 => if i = 0 then x else y₀) ∈ bandSet kR j) →
        compOf kR j ∈ Finset.univ.image (fun jL : Fin (sf kL + 1) => compOf kL jL) := by
      intro j y₀ hy₀ hnear
      let u0 : Fin 2 → ℝ := fun i => if i = 0 then xk else y₀
      have hu0_ne : MvPolynomial.eval u0 q ≠ 0 := by rwa [hq_eval]
      have hopenU : IsOpen {u : Fin 2 → ℝ | MvPolynomial.eval u q ≠ 0} :=
        isOpen_ne_fun (continuous_mvEval q) continuous_const
      obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopenU u0 hu0_ne
      let γ := min ε δ₀
      have hγpos : 0 < γ := lt_min hεpos hδ₀pos
      obtain ⟨xR, hxRIoo, hxRband⟩ := hnear γ hγpos
      let xL := xk - γ / 2
      have hxLIoo : xL ∈ Set.Ioo (xk - δ₀) xk := ⟨by dsimp only [xL, γ]; linarith [min_le_right ε δ₀, hγpos], by dsimp only [xL]; linarith⟩
      have hxLstrip : xL ∈ strip kL := hsubL hxLIoo
      let uR : Fin 2 → ℝ := fun i => if i = 0 then xR else y₀
      let uL : Fin 2 → ℝ := fun i => if i = 0 then xL else y₀
      have huR_ball : uR ∈ Metric.ball u0 ε := by
        rw [Metric.mem_ball, dist_pi_lt_iff hεpos]
        intro i; fin_cases i
        · change dist xR xk < ε; rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hxRIoo.1, hxRIoo.2, min_le_left ε δ₀]
        · change dist y₀ y₀ < ε; simpa using hεpos
      have huL_ball : uL ∈ Metric.ball u0 ε := by
        rw [Metric.mem_ball, dist_pi_lt_iff hεpos]
        intro i; fin_cases i
        · change dist xL xk < ε; rw [Real.dist_eq, abs_lt]
          dsimp only [xL, γ]; constructor <;> linarith [min_le_left ε δ₀, hγpos]
        · change dist y₀ y₀ < ε; simpa using hεpos
      have hconn_ball : IsPreconnected ((Subtype.val : PlanarComplement q → Fin 2 → ℝ) ⁻¹' Metric.ball u0 ε) :=
        isPreconnected_subtype_preimage (convex_ball u0 ε).isPreconnected (fun v hv => hball hv)
      have hsameRL : connectedComponent (⟨uR, hball huR_ball⟩ : PlanarComplement q) =
          connectedComponent (⟨uL, hball huL_ball⟩ : PlanarComplement q) := by
        have hsub := hconn_ball.subset_connectedComponent (show (⟨uL, hball huL_ball⟩ : PlanarComplement q) ∈ _ from huL_ball)
        exact (connectedComponent_eq (hsub huR_ball)).symm
      have huL_ne : evalXY F xL y₀ ≠ 0 := by
        simpa [uL, hq_eval] using hball huL_ball
      have huL_band : ∃ jL : Fin (sf kL + 1), uL ∈ bandSet kL jL := by
        by_cases hs0 : sf kL = 0
        · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [bandSet, hs0, uL, hxLstrip]⟩
        · by_cases hlt0 : y₀ < ρf kL ⟨0, Nat.pos_of_ne_zero hs0⟩ xL
          · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [bandSet, hs0, uL, hxLstrip, hlt0]⟩
          · by_cases hgt : ρf kL ⟨sf kL - 1, by omega⟩ xL < y₀
            · exact ⟨⟨sf kL, Nat.lt_succ_self _⟩, by simp [bandSet, hs0, uL, hxLstrip, hgt]⟩
            · have hne_r : ∀ i : Fin (sf kL), y₀ ≠ ρf kL i xL := fun i heq =>
                huL_ne ((hρf_iff kL xL hxLstrip y₀).mpr ⟨i, heq⟩)
              have h0lt : ρf kL ⟨0, Nat.pos_of_ne_zero hs0⟩ xL < y₀ :=
                lt_of_le_of_ne (not_lt.mp hlt0) (hne_r _).symm
              let S := Finset.univ.filter (fun i : Fin (sf kL) => ρf kL i xL < y₀)
              have hSne : S.Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hs0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0lt⟩⟩
              let imax := S.max' hSne
              have himax_lt : ρf kL imax xL < y₀ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
              have himax_ne_last : imax.1 < sf kL - 1 := by
                by_contra hge; have himax_eq : imax = ⟨sf kL - 1, by omega⟩ := Fin.ext (by dsimp; have := imax.2; omega); rw [himax_eq] at himax_lt; exact hgt himax_lt
              have hnext_gt : y₀ < ρf kL ⟨imax.1 + 1, by omega⟩ xL := by
                by_contra hle
                have hlt' : ρf kL ⟨imax.1 + 1, by omega⟩ xL < y₀ := lt_of_le_of_ne (not_lt.mp hle) (hne_r _).symm
                have hle_max := Finset.le_max' S ⟨imax.1 + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
                change imax.1 + 1 ≤ imax.1 at hle_max; omega
              refine ⟨⟨imax.1 + 1, by omega⟩, ?_⟩
              simp only [bandSet, hs0, ↓reduceDIte, show ¬ (imax.1 + 1 = 0) by omega,
                show ¬ (imax.1 + 1 = sf kL) by omega, Nat.add_sub_cancel]
              exact ⟨by simpa [uL] using hxLstrip, by simpa [uL] using himax_lt, by simpa [uL] using hnext_gt⟩
      obtain ⟨jL, hjL⟩ := huL_band
      have hR_eq : compOf kR j = connectedComponent (⟨uR, hball huR_ball⟩ : PlanarComplement q) :=
        (hband_same_comp kR j ⟨uR, hball huR_ball⟩ hxRband).symm
      have hL_eq : compOf kL jL = connectedComponent (⟨uL, hball huL_ball⟩ : PlanarComplement q) :=
        (hband_same_comp kL jL ⟨uL, hball huL_ball⟩ hjL).symm
      rw [hR_eq, hsameRL, ← hL_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ jL)
    by_cases hsR0 : sR = 0
    · have h0 : compOf kR ⟨0, Nat.zero_lt_succ _⟩ ∈ Finset.univ.image (fun jL : Fin (sf kL + 1) => compOf kL jL) := by
        apply hbridge ⟨0, Nat.zero_lt_succ _⟩ M (hMbd xk ⟨by linarith, by linarith⟩ M (by rw [abs_of_pos hMpos]))
        intro γ hγ
        refine ⟨xk + min γ δ₀ / 2, ⟨by linarith [lt_min hγ hδ₀pos], by linarith [min_le_left γ δ₀, lt_min hγ hδ₀pos]⟩, ?_⟩
        dsimp only [bandSet]; have hsR0' : sf kR = 0 := hsR0; simp only [hsR0', ↓reduceDIte]
        have hmin : 0 < min γ δ₀ := lt_min hγ hδ₀pos
        have hle : min γ δ₀ ≤ δ₀ := min_le_right γ δ₀
        show xk + min γ δ₀ / 2 ∈ strip kR
        exact hsubR ⟨by linarith, by linarith⟩
      have hemp : (Finset.univ.image (fun j : Fin (sR + 1) => compOf kR j)) \
          (Finset.univ.image (fun jL : Fin (sf kL + 1) => compOf kL jL)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro C hC
        rw [Finset.mem_sdiff] at hC
        rcases Finset.mem_image.mp hC.1 with ⟨j, _, rfl⟩
        have hj0 : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by omega)
        rw [hj0] at hC; exact hC.2 h0
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    have hj0_bridge : compOf kR ⟨0, Nat.zero_lt_succ _⟩ ∈
        Finset.univ.image (fun jL : Fin (sf kL + 1) => compOf kL jL) := by
      apply hbridge ⟨0, Nat.zero_lt_succ _⟩ (-M)
        (hMbd xk ⟨by linarith, by linarith⟩ (-M) (by rw [abs_neg, abs_of_pos hMpos]))
      intro γ hγ
      let x := xk + min γ δ₀ / 2
      have hxIoo : x ∈ Set.Ioo xk (xk + δ₀) := ⟨by dsimp only [x]; linarith [lt_min hγ hδ₀pos], by dsimp only [x]; linarith [min_le_right γ δ₀, lt_min hγ hδ₀pos]⟩
      have hxγ : x ∈ Set.Ioo xk (xk + γ) := ⟨by dsimp only [x]; linarith [lt_min hγ hδ₀pos], by dsimp only [x]; linarith [min_le_left γ δ₀, lt_min hγ hδ₀pos]⟩
      have hρ_gt : -M < ρf kR ⟨0, Nat.pos_of_ne_zero hsR0⟩ x := by
        by_contra hle; push Not at hle
        have hge : M ≤ |ρf kR ⟨0, Nat.pos_of_ne_zero hsR0⟩ x| := by
          rw [abs_of_neg (by linarith)]; linarith
        exact hMbd x ⟨by linarith [hxIoo.1], by linarith [hxIoo.2]⟩ _ hge
          ((hρf_iff kR x (hsubR hxIoo) _).mpr ⟨_, rfl⟩)
      refine ⟨x, hxγ, ?_⟩
      dsimp only [bandSet]; have hsR0' : sf kR ≠ 0 := hsR0; simp only [hsR0', ↓reduceDIte]
      exact ⟨by simpa using hsubR hxIoo, by simpa using hρ_gt⟩
    have hjs_bridge : compOf kR ⟨sR, Nat.lt_succ_self _⟩ ∈
        Finset.univ.image (fun jL : Fin (sf kL + 1) => compOf kL jL) := by
      apply hbridge ⟨sR, Nat.lt_succ_self _⟩ M
        (hMbd xk ⟨by linarith, by linarith⟩ M (by rw [abs_of_pos hMpos]))
      intro γ hγ
      let x := xk + min γ δ₀ / 2
      have hxIoo : x ∈ Set.Ioo xk (xk + δ₀) := ⟨by dsimp only [x]; linarith [lt_min hγ hδ₀pos], by dsimp only [x]; linarith [min_le_right γ δ₀, lt_min hγ hδ₀pos]⟩
      have hxγ : x ∈ Set.Ioo xk (xk + γ) := ⟨by dsimp only [x]; linarith [lt_min hγ hδ₀pos], by dsimp only [x]; linarith [min_le_left γ δ₀, lt_min hγ hδ₀pos]⟩
      have hρ_lt : ρf kR ⟨sR - 1, by omega⟩ x < M := by
        by_contra hge; push Not at hge
        have hge' : M ≤ |ρf kR ⟨sR - 1, by omega⟩ x| := by
          rw [abs_of_pos (by linarith)]; linarith
        exact hMbd x ⟨by linarith [hxIoo.1], by linarith [hxIoo.2]⟩ _ hge'
          ((hρf_iff kR x (hsubR hxIoo) _).mpr ⟨_, rfl⟩)
      refine ⟨x, hxγ, ?_⟩
      dsimp only [bandSet]; have hsR0' : sf kR ≠ 0 := hsR0; simp only [hsR0', show sR = sf kR from rfl, ↓reduceDIte]
      exact ⟨by simpa using hsubR hxIoo, by simpa using hρ_lt⟩
    have hlim_each : ∀ i : Fin sR, ∃ a ∈ fxk.roots.toFinset,
        ∀ ε > 0, ∃ γ > 0, ∀ x ∈ Set.Ioo xk (xk + γ), |ρf kR i x - a| < ε := fun i =>
      root_curve_lim_of_bounded F hFmon xk δ₀ M hδ₀pos hMbd (ρf kR i)
        ((hρf_cont kR i).mono hsubR)
        (fun x hx => (hρf_iff kR x (hsubR hx) _).mpr ⟨i, rfl⟩)
    choose limR hlimR_mem hlimR_tendsto using hlim_each
    have hlimR_mono : Monotone limR := by
      intro i j hij
      by_contra hgt; push Not at hgt
      let ε := (limR i - limR j) / 3
      have hεpos : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨γ1, hγ1, h1⟩ := hlimR_tendsto i ε hεpos
      obtain ⟨γ2, hγ2, h2⟩ := hlimR_tendsto j ε hεpos
      let γ := min (min γ1 γ2) δ₀
      have hγpos : 0 < γ := lt_min (lt_min hγ1 hγ2) hδ₀pos
      let x := xk + γ / 2
      have hx1 : x ∈ Set.Ioo xk (xk + γ1) := ⟨by dsimp only [x]; linarith, by dsimp only [x, γ]; linarith [min_le_left γ1 γ2, min_le_left (min γ1 γ2) δ₀, hγpos]⟩
      have hx2 : x ∈ Set.Ioo xk (xk + γ2) := ⟨by dsimp only [x]; linarith, by dsimp only [x, γ]; linarith [min_le_right γ1 γ2, min_le_left (min γ1 γ2) δ₀, hγpos]⟩
      have hxR : x ∈ Set.Ioo xk (xk + δ₀) := ⟨by dsimp only [x]; linarith, by dsimp only [x, γ]; linarith [min_le_right (min γ1 γ2) δ₀, hγpos]⟩
      have hle : ρf kR i x ≤ ρf kR j x := (hρf_mono kR x (hsubR hxR)).monotone hij
      have hd1 := abs_lt.mp (h1 x hx1)
      have hd2 := abs_lt.mp (h2 x hx2)
      dsimp only [ε] at hd1 hd2; linarith
    have hint_bridge : ∀ j : Fin (sR + 1), (hj0 : j.1 ≠ 0) → (hjs : j.1 ≠ sR) →
        limR ⟨j.1 - 1, by omega⟩ < limR ⟨j.1, by omega⟩ →
        compOf kR j ∈ Finset.univ.image (fun jL : Fin (sf kL + 1) => compOf kL jL) := by
      intro j hj0 hjs hlt
      let aL := limR ⟨j.1 - 1, by omega⟩
      let aR := limR ⟨j.1, by omega⟩
      obtain ⟨y₀, hy₀Ioo, hy₀not⟩ := exists_mem_Ioo_not_mem_finset hlt fxk.roots.toFinset
      have hy₀ne : evalXY F xk y₀ ≠ 0 := fun h0 =>
        hy₀not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfxk_ne).mpr h0))
      apply hbridge j y₀ hy₀ne
      intro γ hγ
      let ε := min (y₀ - aL) (aR - y₀) / 2
      have hεpos : 0 < ε := half_pos (lt_min (sub_pos.mpr hy₀Ioo.1) (sub_pos.mpr hy₀Ioo.2))
      obtain ⟨γ1, hγ1, h1⟩ := hlimR_tendsto ⟨j.1 - 1, by omega⟩ ε hεpos
      obtain ⟨γ2, hγ2, h2⟩ := hlimR_tendsto ⟨j.1, by omega⟩ ε hεpos
      let γ' := min (min γ1 γ2) (min γ δ₀)
      have hγ'pos : 0 < γ' := lt_min (lt_min hγ1 hγ2) (lt_min hγ hδ₀pos)
      let x := xk + γ' / 2
      have hx1 : x ∈ Set.Ioo xk (xk + γ1) := ⟨by dsimp only [x]; linarith, by dsimp only [x, γ']; linarith [min_le_left γ1 γ2, min_le_left (min γ1 γ2) (min γ δ₀), hγ'pos]⟩
      have hx2 : x ∈ Set.Ioo xk (xk + γ2) := ⟨by dsimp only [x]; linarith, by dsimp only [x, γ']; linarith [min_le_right γ1 γ2, min_le_left (min γ1 γ2) (min γ δ₀), hγ'pos]⟩
      have hxγ : x ∈ Set.Ioo xk (xk + γ) := ⟨by dsimp only [x]; linarith, by dsimp only [x, γ']; linarith [min_le_left γ δ₀, min_le_right (min γ1 γ2) (min γ δ₀), hγ'pos]⟩
      have hxR : x ∈ Set.Ioo xk (xk + δ₀) := ⟨by dsimp only [x]; linarith, by dsimp only [x, γ']; linarith [min_le_right γ δ₀, min_le_right (min γ1 γ2) (min γ δ₀), hγ'pos]⟩
      have hd1 := abs_lt.mp (h1 x hx1)
      have hd2 := abs_lt.mp (h2 x hx2)
      dsimp only [ε, aL, aR] at hd1 hd2
      refine ⟨x, hxγ, ?_⟩
      dsimp only [bandSet]
      have hsR0' : sf kR ≠ 0 := hsR0
      have hjs' : j.1 ≠ sf kR := hjs
      simp only [hsR0', hj0, hjs', ↓reduceDIte]
      refine ⟨by simpa using hsubR hxR, ?_, ?_⟩
      · change ρf kR ⟨j.1 - 1, by omega⟩ x < y₀; linarith [min_le_left (y₀ - aL) (aR - y₀)]
      · change y₀ < ρf kR ⟨j.1, by omega⟩ x; linarith [min_le_right (y₀ - aL) (aR - y₀)]
    have hfiber_le : ∀ a ∈ fxk.roots.toFinset,
        (Finset.univ.filter (fun i : Fin sR => limR i = a)).card ≤ fxk.rootMultiplicity a := fun a _ =>
      root_curve_fiber_card_le_multiplicity F hFmon xk δ₀ hδ₀pos sR (ρf kR)
        (fun x hx => hρf_mono kR x (hsubR hx))
        (fun x hx i => (hρf_iff kR x (hsubR hx) _).mpr ⟨i, rfl⟩)
        limR hlimR_tendsto a
    let unbridged := Finset.univ.filter (fun j : Fin (sR + 1) =>
      ∃ (hj0 : j.1 ≠ 0) (hjs : j.1 ≠ sR), limR ⟨j.1 - 1, by omega⟩ = limR ⟨j.1, by omega⟩)
    have hdiff_sub : (Finset.univ.image (fun j : Fin (sR + 1) => compOf kR j)) \
        (Finset.univ.image (fun jL : Fin (sf kL + 1) => compOf kL jL)) ⊆
        unbridged.image (fun j => compOf kR j) := by
      intro C hC
      rw [Finset.mem_sdiff] at hC
      rcases Finset.mem_image.mp hC.1 with ⟨j, _, rfl⟩
      refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have hj0 : j.1 ≠ 0 := by
        intro h0
        have : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
        rw [this] at hC; exact hC.2 hj0_bridge
      have hjs : j.1 ≠ sR := by
        intro hs
        have : j = ⟨sR, Nat.lt_succ_self _⟩ := Fin.ext hs
        rw [this] at hC; exact hC.2 hjs_bridge
      refine ⟨hj0, hjs, ?_⟩
      have hle : limR ⟨j.1 - 1, by omega⟩ ≤ limR ⟨j.1, by omega⟩ := hlimR_mono (by change j.1 - 1 ≤ j.1; omega)
      exact le_antisymm hle (not_lt.mp (fun hlt => hC.2 (hint_bridge j hj0 hjs hlt)))
    have hunb_card : unbridged.card ≤ ∑ a ∈ fxk.roots.toFinset, (fxk.rootMultiplicity a - 1) := by
      have hpart : unbridged.card = ∑ a ∈ fxk.roots.toFinset,
          (unbridged.filter (fun j => ∃ hjs : j.1 < sR, limR ⟨j.1, hjs⟩ = a)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext j
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hj
            rcases (Finset.mem_filter.mp hj).2 with ⟨hj0, hjs, _⟩
            exact ⟨limR ⟨j.1, by omega⟩, hlimR_mem _, hj, by omega, rfl⟩
          · rintro ⟨_, _, hj, _⟩; exact hj
        · intro a _ b _ hab
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          rintro j hja hjb
          rcases (Finset.mem_filter.mp hja).2 with ⟨_, h1⟩
          rcases (Finset.mem_filter.mp hjb).2 with ⟨_, h2⟩
          exact hab (h1.symm.trans h2)
      rw [hpart]
      refine Finset.sum_le_sum fun a ha => ?_
      let fib := Finset.univ.filter (fun i : Fin sR => limR i = a)
      by_cases hfib : fib.Nonempty
      · let imin := fib.min' hfib
        have hle_er : (unbridged.filter (fun j => ∃ hjs : j.1 < sR, limR ⟨j.1, hjs⟩ = a)).card ≤
            (fib.erase imin).card := by
          refine Finset.card_le_card_of_injOn
            (fun j => if h : j.1 < sR then ⟨j.1, h⟩ else imin) ?_ ?_
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter] at hj ⊢
            rcases (Finset.mem_filter.mp hj.1).2 with ⟨hj0, hjs, heq⟩
            rcases hj.2 with ⟨hlt, hlima⟩
            simp only [hlt, ↓reduceDIte, Finset.mem_erase, fib, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, hlima⟩
            have hprev_in : (⟨j.1 - 1, by omega⟩ : Fin sR) ∈ fib :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hlima⟩
            have hmin_le : imin ≤ ⟨j.1 - 1, by omega⟩ := Finset.min'_le fib _ hprev_in
            intro hcontra
            rw [← hcontra] at hmin_le
            change j.1 ≤ j.1 - 1 at hmin_le; omega
          · intro j1 hj1 j2 hj2 heq
            rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hj1)).2 with ⟨h1, _⟩
            rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hj2)).2 with ⟨h2, _⟩
            simp only [h1, h2, ↓reduceDIte] at heq
            have hval := congrArg Fin.val heq
            exact Fin.ext hval
        have her_card : (fib.erase imin).card = fib.card - 1 :=
          Finset.card_erase_of_mem (Finset.min'_mem fib hfib)
        have hfib_le : fib.card ≤ fxk.rootMultiplicity a := hfiber_le a ha
        omega
      · have hemp : unbridged.filter (fun j => ∃ hjs : j.1 < sR, limR ⟨j.1, hjs⟩ = a) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          rcases (Finset.mem_filter.mp hj).2 with ⟨hjs, hlima⟩
          exact hfib ⟨⟨j.1, hjs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlima⟩⟩
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    exact ((Finset.card_le_card hdiff_sub).trans Finset.card_image_le).trans hunb_card
  have hpref_card : ∀ k : ℕ, (hk : k ≤ m) →
      (prefComps ⟨k, Nat.lt_succ_of_le hk⟩).card ≤
        (d + 1) + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k),
          ∑ y ∈ (F.map (Polynomial.evalRingHom (rlist.get i))).roots.toFinset,
            ((F.map (Polynomial.evalRingHom (rlist.get i))).rootMultiplicity y - 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : prefComps ⟨0, Nat.zero_lt_succ m⟩ =
          Finset.univ.image (fun j : Fin (sf ⟨0, Nat.zero_lt_succ m⟩ + 1) => compOf ⟨0, Nat.zero_lt_succ m⟩ j) := by
        ext C; simp only [prefComps, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero]
        exact ⟨fun ⟨l, hl, hC⟩ => by rw [show l = ⟨0, Nat.zero_lt_succ m⟩ from Fin.ext hl] at hC; exact hC,
               fun hC => ⟨⟨0, Nat.zero_lt_succ m⟩, rfl, hC⟩⟩
      rw [h0]
      have h1 : (Finset.univ.image (fun j : Fin (sf ⟨0, Nat.zero_lt_succ m⟩ + 1) =>
          compOf ⟨0, Nat.zero_lt_succ m⟩ j)).card ≤ sf ⟨0, Nat.zero_lt_succ m⟩ + 1 :=
        Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fin, le_rfl])
      have h2 := hsf_le ⟨0, Nat.zero_lt_succ m⟩
      omega
    | succ k ih =>
      intro hk
      have hsplit : prefComps ⟨k + 1, Nat.lt_succ_of_le hk⟩ ⊆
          prefComps ⟨k, Nat.lt_succ_of_le (by omega)⟩ ∪
          ((Finset.univ.image (fun j : Fin (sf ⟨k + 1, Nat.lt_succ_of_le hk⟩ + 1) =>
              compOf ⟨k + 1, Nat.lt_succ_of_le hk⟩ j)) \
           (Finset.univ.image (fun j : Fin (sf ⟨k, Nat.lt_succ_of_le (by omega)⟩ + 1) =>
              compOf ⟨k, Nat.lt_succ_of_le (by omega)⟩ j))) := by
        intro C hC
        simp only [prefComps, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hC
        rcases hC with ⟨l, hl, hCl⟩
        by_cases hle : l.1 ≤ k
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, hCl⟩)
        · have hleq : l = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext (by dsimp; omega)
          rw [hleq] at hCl
          by_cases hin : C ∈ Finset.univ.image (fun j : Fin (sf ⟨k, Nat.lt_succ_of_le (by omega)⟩ + 1) =>
              compOf ⟨k, Nat.lt_succ_of_le (by omega)⟩ j)
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨⟨k, Nat.lt_succ_of_le (by omega)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hin⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hCl, hin⟩)
      have hcard_u : (prefComps ⟨k + 1, Nat.lt_succ_of_le hk⟩).card ≤
          (prefComps ⟨k, Nat.lt_succ_of_le (by omega)⟩).card +
          ((Finset.univ.image (fun j : Fin (sf ⟨k + 1, Nat.lt_succ_of_le hk⟩ + 1) =>
              compOf ⟨k + 1, Nat.lt_succ_of_le hk⟩ j)) \
           (Finset.univ.image (fun j : Fin (sf ⟨k, Nat.lt_succ_of_le (by omega)⟩ + 1) =>
              compOf ⟨k, Nat.lt_succ_of_le (by omega)⟩ j))).card :=
        (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      have hsum_step : Finset.univ.filter (fun i : Fin m => i.1 < k + 1) =
          insert (⟨k, by omega⟩ : Fin m) (Finset.univ.filter (fun i : Fin m => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hsum_step, Finset.sum_insert (by simp)]
      have h1 := ih (by omega)
      have h2 := hstep_new ⟨k, by omega⟩
      dsimp only at h2; omega
  have hall_card : allComps.card ≤ d ^ 2 + 1 := by
    rw [hall_eq]
    have h1 := hpref_card m le_rfl
    have hfilt_univ : Finset.univ.filter (fun i : Fin m => i.1 < m) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.2
    rw [hfilt_univ] at h1
    have hsum_eq : ∑ i : Fin m,
        ∑ y ∈ (F.map (Polynomial.evalRingHom (rlist.get i))).roots.toFinset,
          ((F.map (Polynomial.evalRingHom (rlist.get i))).rootMultiplicity y - 1) =
        ∑ x₀ ∈ R.roots.toFinset,
          ∑ y ∈ (F.map (Polynomial.evalRingHom x₀)).roots.toFinset,
            ((F.map (Polynomial.evalRingHom x₀)).rootMultiplicity y - 1) := by
      refine Finset.sum_bij (fun (i : Fin m) _ => rlist.get i)
        (fun i _ => (Finset.mem_sort (· ≤ ·)).mp (List.get_mem rlist i))
        (fun a _ b _ h => List.nodup_iff_injective_get.mp (Finset.sort_nodup _ _) h)
        (fun x₀ hx₀ => by
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hx₀)
          exact ⟨i, Finset.mem_univ _, hi⟩)
        (fun _ _ => rfl)
    rw [hsum_eq] at h1
    have h2 := sum_excess_rootMultiplicity_le hd F hFmon hFdeg hFtd hsq
    have h3 : (d + 1) + d * (d - 1) = d ^ 2 + 1 := by
      have : d * (d - 1) + d = d * d := by
        calc d * (d - 1) + d = d * (d - 1 + 1) := by ring
          _ = d * d := by rw [Nat.sub_add_cancel hd]
      nlinarith [sq d]
    dsimp only [R] at h1
    linarith
  refine ⟨hfin, ?_⟩
  have : Finite (ComponentSet2D q) := hfin
  let _ : Fintype (ComponentSet2D q) := Fintype.ofFinite (ComponentSet2D q)
  have hcard_le : Nat.card (ComponentSet2D q) ≤ allComps.card := by
    rw [Nat.card_eq_fintype_card]
    let f : ComponentSet2D q → allComps := fun C => ⟨C.1, hsub_all C.2⟩
    have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : {x // x ∈ allComps} => z.1) h)
    calc Fintype.card (ComponentSet2D q) ≤ Fintype.card allComps := Fintype.card_le_of_injective f hf
      _ = allComps.card := Fintype.card_coe allComps
  exact hcard_le.trans hall_card

/-- Final theorem: `PlanarComplementComponentsBound` holds unconditionally with `C = 2`! -/
theorem planar_complement_components_bound : PlanarComplementComponentsBound := by
  refine ⟨2, by norm_num, fun D hD q hq hdeg => ?_⟩
  by_cases hd0 : q.totalDegree = 0
  · have hne : ∀ u : Fin 2 → ℝ, MvPolynomial.eval u q ≠ 0 := by
      have hqC : q = MvPolynomial.C (q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hc0 : q.coeff 0 ≠ 0 := fun h0 => hq (by rw [hqC, h0, map_zero])
      intro u; rw [hqC, MvPolynomial.eval_C]; exact hc0
    have hpre : IsPreconnected (Set.univ : Set (PlanarComplement q)) := by
      let e : PlanarComplement q ≃ₜ (Fin 2 → ℝ) :=
        { toFun := Subtype.val
          invFun := fun u => ⟨u, hne u⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_subtype_val
          continuous_invFun := continuous_id.subtype_mk _ }
      have h1 : IsPreconnected (e.symm '' (Set.univ : Set (Fin 2 → ℝ))) :=
        isPreconnected_univ.image e.symm e.symm.continuous.continuousOn
      have h2 : e.symm '' (Set.univ : Set (Fin 2 → ℝ)) = Set.univ := Set.image_univ.trans e.symm.range_eq_univ
      rwa [h2] at h1
    have hsub1 : Set.range (connectedComponent : PlanarComplement q → Set (PlanarComplement q)) ⊆ ({Set.univ} : Set (Set (PlanarComplement q))) := by
      rintro C ⟨u, rfl⟩
      rw [Set.mem_singleton_iff]
      exact Set.eq_univ_of_univ_subset (hpre.subset_connectedComponent (Set.mem_univ u))
    have hfin : Finite (ComponentSet2D q) := Set.Finite.to_subtype ((Set.finite_singleton _).subset hsub1)
    refine ⟨hfin, ?_⟩
    have hcard : Nat.card (ComponentSet2D q) ≤ 1 := by
      have h1 := Nat.card_mono (Set.finite_singleton (Set.univ : Set (PlanarComplement q))) hsub1
      simpa using h1
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hle : (Nat.card (ComponentSet2D q) : ℝ) ≤ 1 := by exact_mod_cast hcard
    nlinarith
  · have hdpos : 1 ≤ q.totalDegree := by omega
    obtain ⟨c, F, hFmon, hFdeg, hFtd, hFzeros⟩ := exists_shear_monic_y q hq hdpos
    obtain ⟨G, hGmon, hGdpos, hGdle, hGsq, hGtd, hGzeros⟩ :=
      exists_sqfree_monic_same_zeros F hFmon (hFdeg ▸ hdpos) (hFdeg ▸ hFtd)
    let qG := fromPolyXY' G
    obtain ⟨hfinG, hcardG⟩ := component_card_le_of_monic_sqfree hGdpos G hGmon rfl hGtd hGsq
    have hsame_zero : ∀ u : Fin 2 → ℝ, MvPolynomial.eval u q ≠ 0 ↔
        MvPolynomial.eval (fun i : Fin 2 => if i = 0 then u 0 - c * u 1 else u 1) qG ≠ 0 := by
      intro u
      rw [not_iff_not, eval_fromPolyXY']
      exact (hFzeros u).trans (hGzeros _ _)
    let shearHomeo : PlanarComplement q ≃ₜ PlanarComplement qG :=
      { toFun := fun u => ⟨fun i => if i = 0 then u.1 0 - c * u.1 1 else u.1 1, (hsame_zero u.1).mp u.2⟩
        invFun := fun v => ⟨fun i => if i = 0 then v.1 0 + c * v.1 1 else v.1 1,
          (hsame_zero _).mpr (by
            have : (fun i : Fin 2 => if i = 0 then (v.1 0 + c * v.1 1) - c * v.1 1 else v.1 1) = v.1 := by
              ext i; fin_cases i <;> simp
            have hv2 : MvPolynomial.eval v.1 qG ≠ 0 := v.2
            change MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (v.1 0 + c * v.1 1) - c * v.1 1 else v.1 1) qG ≠ 0
            rwa [this])⟩
        left_inv := fun u => Subtype.ext (by ext i; fin_cases i <;> simp)
        right_inv := fun v => Subtype.ext (by ext i; fin_cases i <;> simp)
        continuous_toFun := (continuous_pi fun i => by
          fin_cases i
          · exact ((continuous_apply 0).comp continuous_subtype_val).sub
              (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))
          · exact (continuous_apply 1).comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_pi fun i => by
          fin_cases i
          · exact ((continuous_apply 0).comp continuous_subtype_val).add
              (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))
          · exact (continuous_apply 1).comp continuous_subtype_val).subtype_mk _ }
    let compEquiv : ComponentSet2D q ≃ ComponentSet2D qG :=
      { toFun := fun C => ⟨shearHomeo '' C.1, by
          rcases C.2 with ⟨u, hu⟩; rw [← hu]
          exact ⟨shearHomeo u, (image_connectedComponent_of_homeomorph shearHomeo u).symm⟩⟩
        invFun := fun C => ⟨shearHomeo.symm '' C.1, by
          rcases C.2 with ⟨v, hv⟩; rw [← hv]
          exact ⟨shearHomeo.symm v, (image_connectedComponent_of_homeomorph shearHomeo.symm v).symm⟩⟩
        left_inv := fun C => Subtype.ext (by simp [Set.image_image])
        right_inv := fun C => Subtype.ext (by simp [Set.image_image]) }
    have hfinQ : Finite (ComponentSet2D q) := Finite.of_equiv (ComponentSet2D qG) compEquiv.symm
    have hcardQ : Nat.card (ComponentSet2D q) = Nat.card (ComponentSet2D qG) :=
      Nat.card_congr compEquiv
    refine ⟨hfinQ, ?_⟩
    rw [hcardQ]
    have hleD : G.natDegree ≤ D := hGdle.trans (hFdeg ▸ hdeg)
    have hle1 : Nat.card (ComponentSet2D qG) ≤ D ^ 2 + 1 :=
      hcardG.trans (Nat.add_le_add_right (Nat.pow_le_pow_left hleD 2) 1)
    have hle2 : Nat.card (ComponentSet2D qG) ≤ 2 * D ^ 2 := by
      have : 1 ≤ D ^ 2 := by nlinarith
      omega
    exact_mod_cast hle2

end P1085Planar

end P1085Helper

theorem goal : (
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
  P1085Helper.goal_of_planar P1085Helper.P1085Planar.planar_complement_components_bound

end ProofMesh.Node_p1085_quadric_sign_cells_bound
end
