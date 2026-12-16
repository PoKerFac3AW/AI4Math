import Mathlib

/-!
Task ID: L-erdos-p1085
Node ID: p1085_quadric_sign_cells_bound
Version: v7 (Complete elementary 3D→2D reduction: `PlanarComplementComponentsBound → ProperQuadricComplementComponentsBound`)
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
      (MvPolynomial.C (P.coeff d) * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) * Δ ^ (d 2 / 2)).totalDegree ≤
        P.totalDegree := by
    intro d hd
    have h1 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (P.coeff d) * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1)) (Δ ^ (d 2 / 2))
    have h2 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (P.coeff d) * MvPolynomial.X 0 ^ (d 0)) (MvPolynomial.X 1 ^ (d 1))
    have h3 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (P.coeff d)) (MvPolynomial.X 0 ^ (d 0))
    have hC : (MvPolynomial.C (P.coeff d) : MvPolynomial (Fin 2) ℝ).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have hX0 : (MvPolynomial.X (0 : Fin 2) ^ (d 0) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ d 0 := by
      have h := totalDegree_pow_le (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) (d 0)
      simpa [MvPolynomial.totalDegree_X] using h
    have hX1 : (MvPolynomial.X (1 : Fin 2) ^ (d 1) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ d 1 := by
      have h := totalDegree_pow_le (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) (d 1)
      simpa [MvPolynomial.totalDegree_X] using h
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
    omega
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
    rw [ite_eq_left hev, ite_eq_right hodd, map_zero, zero_mul, add_zero]
    simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, ← hw, ← pow_mul]
    have hpow : 2 * (d 2 / 2) = d 2 := by omega
    rw [hpow]
    ring
  · have hodd : d 2 % 2 = 1 := by omega
    rw [ite_eq_right hev, ite_eq_left hodd, map_zero, zero_add]
    simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, ← hw, ← pow_mul]
    have hpow : 2 * (d 2 / 2) + 1 = d 2 := by omega
    calc
      P.coeff d * (u 0 ^ d 0 * u 1 ^ d 1 * w ^ d 2)
        = P.coeff d * (u 0 ^ d 0 * u 1 ^ d 1 * w ^ (2 * (d 2 / 2) + 1)) := by rw [hpow]
      _ = P.coeff d * u 0 ^ d 0 * u 1 ^ d 1 * w ^ (2 * (d 2 / 2)) * w := by rw [pow_succ]; ring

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
    refine ⟨Finite.of_isEmpty, ?_⟩
    rw [Nat.card_eq_zero_of_isEmpty, Nat.cast_zero]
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
          rw [Δ.as_sum]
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
      -- Helper: bound S when we have an invertible linear map making y_1^2 coeff nonzero, OR degree 1
      have hquad_with_a : ∀ (Δ₁ A₁ : MvPolynomial (Fin 2) ℝ),
          Δ₁.totalDegree ≤ 2 → A₁.totalDegree ≤ D →
          ∀ (a : ℝ) (b₁ c₁ : Polynomial ℝ),
            a ≠ 0 → b₁.natDegree ≤ 1 → c₁.natDegree ≤ 2 →
            (∀ y : Fin 2 → ℝ, MvPolynomial.eval y Δ₁ = a * (y 1) ^ 2 + b₁.eval (y 0) * y 1 + c₁.eval (y 0)) →
            Finite (Set.range (connectedComponent :
              {y : Fin 2 → ℝ // MvPolynomial.eval y Δ₁ = 0 ∧ MvPolynomial.eval y A₁ ≠ 0} →
              Set {y : Fin 2 → ℝ // MvPolynomial.eval y Δ₁ = 0 ∧ MvPolynomial.eval y A₁ ≠ 0})) ∧
            Nat.card (Set.range (connectedComponent :
              {y : Fin 2 → ℝ // MvPolynomial.eval y Δ₁ = 0 ∧ MvPolynomial.eval y A₁ ≠ 0} →
              Set {y : Fin 2 → ℝ // MvPolynomial.eval y Δ₁ = 0 ∧ MvPolynomial.eval y A₁ ≠ 0})) ≤ 16 * D ^ 2 := by
        intro Δ₁ A₁ _ hA₁deg a b₁ c₁ ha hb₁ hc₁ hΔ₁
        let δ : Polynomial ℝ := b₁ ^ 2 - Polynomial.C (4 * a) * c₁
        have hδ_deg : δ.natDegree ≤ 2 := by
          have h1 : (b₁ ^ 2).natDegree ≤ 2 := by
            calc (b₁ ^ 2).natDegree ≤ 2 * b₁.natDegree := Polynomial.natDegree_pow_le
              _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hb₁
              _ = 2 := by ring
          have h2 : (Polynomial.C (4 * a) * c₁).natDegree ≤ 2 :=
            le_trans Polynomial.natDegree_mul_le (by simpa using hc₁)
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
            Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, hb1_eval]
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
          · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
          · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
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
          congr 1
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
          have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (A₂.coeff d) * Polynomial.X ^ (d 0)) (q := δ ^ (d 1 / 2))
          have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (A₂.coeff d)) (q := Polynomial.X ^ (d 0))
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
          simp only [Polynomial.natDegree_C, zero_add] at h2
          omega
        have hα_deg : α.natDegree ≤ D := by
          refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le D, fun d hd => ?_⟩
          by_cases hev : d 1 % 2 = 0
          · rw [ite_eq_left hev]; exact hterm_deg_1d d hd
          · rw [ite_eq_right hev]; simp
        have hβ_deg : β.natDegree ≤ D := by
          refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le D, fun d hd => ?_⟩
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
          simp only [ite_true, ite_false, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero]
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
              · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ite_true, ite_false]
                field_simp [ha]; ring
            rw [hy_eq]; exact hyA⟩
        let ψ₁ : W → Y₁ := fun ⟨⟨t, v⟩, hv2, hαβ⟩ =>
          ⟨fun i : Fin 2 => if i = 0 then t else (v - b₁.eval t) / (2 * a), by
            constructor
            · rw [hΔ₁]
              simp only [ite_true, ite_false, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero]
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
          ⟨(t, Real.sqrt (δ.eval t)), by rw [Real.sq_sqrt (le_of_lt hδt)], hne⟩
        let ιm : Wm → W := fun ⟨t, hδt, hne⟩ =>
          ⟨(t, -Real.sqrt (δ.eval t)), by rw [neg_sq, Real.sq_sqrt (le_of_lt hδt)], by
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
              exact ⟨Finite.of_isEmpty, by rw [Nat.card_eq_zero_of_isEmpty]; omega⟩
            · obtain ⟨hF, hC⟩ := component_card_1D_le α hα0
              let f0 : W0 → RealComplement α := fun ⟨t, _, hα⟩ => ⟨t, hα⟩
              let g0 : RealComplement α → W0 := fun ⟨t, hα⟩ => ⟨t, by rw [hδ0, Polynomial.eval_zero], hα⟩
              obtain ⟨hF', hC'⟩ := component_card_le_of_continuous_retract f0 g0
                (continuous_subtype_val.subtype_mk _) (continuous_subtype_val.subtype_mk _) (fun _ => rfl) hF
              exact ⟨hF', by omega⟩
          · -- δ ≠ 0 has ≤ 2 roots, so W0 has ≤ 2 points
            let f0 : W0 → {r : ℝ // r ∈ δ.roots.toFinset} := fun ⟨t, hδt, _⟩ =>
              ⟨t, by simp [Polynomial.mem_roots hδ0, Polynomial.IsRoot.def, hδt]⟩
            have hf0_inj : Function.Injective f0 := fun x y h => Subtype.ext (congrArg Subtype.val h)
            have hFW0 : Finite W0 := Finite.of_injective f0 hf0_inj
            have : Finite W0 := hFW0
            let _ : Fintype W0 := Fintype.ofFinite W0
            have hcardW0 : Fintype.card W0 ≤ 2 := by
              have h1 := Fintype.card_le_of_injective f0 hf0_inj
              have h2 : δ.roots.toFinset.card ≤ 2 :=
                le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' δ) hδ_deg)
              simpa using le_trans h1 h2
            let surj : W0 → Set.range (connectedComponent : W0 → Set W0) := fun x => ⟨connectedComponent x, ⟨x, rfl⟩⟩
            have hsurj : Function.Surjective surj := fun ⟨_, ⟨x, h⟩⟩ => ⟨x, Subtype.ext h.symm⟩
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
            (isOpen_lt continuous_const δ.continuous).inter
              (isOpen_ne_fun (α.continuous.add (continuous_const.mul (β.continuous.mul (Real.continuous_sqrt.comp δ.continuous)))) continuous_const)
          by_cases hUempty : ¬ U.Nonempty
          · have : IsEmpty U := ⟨fun x => hUempty ⟨x.1, x.2⟩⟩
            have : IsEmpty (Set.range (connectedComponent : U → Set U)) := ⟨fun ⟨_, ⟨x, _⟩⟩ => IsEmpty.false x⟩
            exact ⟨Finite.of_isEmpty, by rw [Nat.card_eq_zero_of_isEmpty]; omega⟩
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
                have hrt : 0 < Real.sqrt (δ.eval t) := Real.sqrt_pos.mpr hδt
                rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hEq | hEq <;> rcases hsgn with rfl | rfl
                · constructor
                  · intro hne
                    have hβne : β.eval t ≠ 0 := by intro h0; rw [h0, zero_mul] at hEq; rw [hEq, h0] at hne; simp at hne
                    rw [hEq]; nlinarith [mul_self_pos.mpr hβne]
                  · intro hpos; rw [hEq]; intro h0; nlinarith
                · constructor
                  · intro hne; exfalso; apply hne; linarith
                  · intro hpos; exfalso; rw [hEq] at hpos; nlinarith [sq_nonneg (β.eval t)]
                · constructor
                  · intro hne; exfalso; apply hne; linarith
                  · intro hpos; exfalso; rw [hEq] at hpos; nlinarith [sq_nonneg (β.eval t)]
                · constructor
                  · intro hne
                    have hβne : β.eval t ≠ 0 := by intro h0; rw [h0, zero_mul, neg_zero] at hEq; rw [hEq, h0] at hne; simp at hne
                    rw [hEq]; nlinarith [mul_self_pos.mpr hβne]
                  · intro hpos; rw [hEq]; intro h0; nlinarith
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
                  have hv_mem : v ∈ connectedComponent u := by rw [hcomp]; exact mem_connectedComponent
                  have himg := isPreconnected_connectedComponent.image _ hf_cont.continuousOn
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
                    rcases hsgn with rfl | rfl <;>
                      (rcases mul_eq_zero.mp h0 with h | h; · rcases mul_eq_zero.mp h with h' | h'; · linarith; · simp [h']; · simp [h])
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
                  have himg := isPreconnected_connectedComponent.image _ hf_cont.continuousOn
                  have hne : ∀ w : RealComplement (δ * n_poly), δ.eval w.1 ≠ 0 :=
                    fun w h0 => w.2 (by simp [h0])
                  rcases lt_trichotomy (δ.eval z.1) 0 with hneg | h0 | hpos
                  · exfalso
                    rcases himg.Icc_subset ⟨z, hz, rfl⟩ ⟨u, mem_connectedComponent, rfl⟩ ⟨le_of_lt hneg, le_of_lt huU.1⟩ with ⟨w, _, hw0⟩
                    exact hne w hw0
                  · exact absurd h0 (hne z)
                  · exact hpos
                have hv_mem : v ∈ connectedComponent u := by rw [hcomp]; exact mem_connectedComponent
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
        obtain ⟨hFWp, hCWp⟩ := hsheet_1d 1 (Or.inl rfl)
        obtain ⟨hFWm, hCWm⟩ := hsheet_1d (-1) (Or.inr rfl)
        have hWp_eq : Wp = {t : ℝ // 0 < δ.eval t ∧ α.eval t + 1 * (β.eval t * Real.sqrt (δ.eval t)) ≠ 0} := by
          simp only [Wp, one_mul]
        have hWm_eq : Wm = {t : ℝ // 0 < δ.eval t ∧ α.eval t + (-1) * (β.eval t * Real.sqrt (δ.eval t)) ≠ 0} := by
          simp only [Wm, neg_one_mul, sub_eq_add_neg]
        rw [← hWp_eq] at hFWp hCWp
        rw [← hWm_eq] at hFWm hCWm
        obtain ⟨hFW, hCW⟩ := component_card_le_of_three_cover ι0 ιp ιm hι0_cont hιp_cont hιm_cont hcovW hW0.1 hFWp hFWm
        obtain ⟨hFY, hCY⟩ := component_card_le_of_continuous_retract φ₁ ψ₁ hφ₁_cont hψ₁_cont hinv₁ hFW
        refine ⟨hFY, ?_⟩
        have hDsq : D ≤ D ^ 2 := by nlinarith
        omega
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
            fun ⟨u, huΔ, huA⟩ => ⟨sw u, by rw [heval_sw, hsw_inv]; exact huΔ, by rw [heval_sw, hsw_inv]; exact huA⟩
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
            have hsh_cont : Continuous sh := continuous_pi (fun i => by fin_cases i; · exact (continuous_apply 0).add (continuous_apply 1); · exact continuous_apply 1)
            have hshInv_cont : Continuous shInv := continuous_pi (fun i => by fin_cases i; · exact (continuous_apply 0).sub (continuous_apply 1); · exact continuous_apply 1)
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
                    rw [map_mul, Polynomial.eval_mul, map_mul, hp, MvPolynomial.eval₂_X, MvPolynomial.eval_X]
                    fin_cases i
                    · simp
                    · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ite_true, ite_false,
                        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
                      ring
                exact h A
              have hp1_deg : p1.natDegree ≤ D := by
                have h : ∀ P : MvPolynomial (Fin 2) ℝ,
                    (MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 =>
                      if i = 0 then Polynomial.X
                      else Polynomial.C (-Δ.coeff s0 / Δ.coeff s1) * Polynomial.X + Polynomial.C (-Δ.coeff 0 / Δ.coeff s1)) P).natDegree ≤ P.totalDegree := by
                  intro P
                  conv_lhs => rw [P.as_sum, map_sum]
                  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
                  rw [Finset.fold_max_le]
                  refine ⟨Nat.zero_le _, fun d hd => ?_⟩
                  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype d _ (fun _ => pow_zero _), Fin.prod_univ_two]
                  have hlin : (Polynomial.C (-Δ.coeff s0 / Δ.coeff s1) * Polynomial.X + Polynomial.C (-Δ.coeff 0 / Δ.coeff s1)).natDegree ≤ 1 :=
                    le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
                  have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (P.coeff d))
                  have h2 := Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial ℝ) ^ (d 0))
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
                  simp only [ite_true, ite_false, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero]
                  have hmul := le_trans (h1 _) (by simp only [Polynomial.natDegree_C, zero_add]; exact le_trans (h2 _) (Nat.add_le_add hX hL))
                  omega
                exact le_trans (h A) hAdeg
              by_cases hp10 : p1 = 0
              · have : IsEmpty S := ⟨fun ⟨u, huΔ, huA⟩ => by
                  have hu1 : u 1 = -(Δ.coeff s0 * u 0 + Δ.coeff 0) / Δ.coeff s1 := by
                    rw [hΔ_lin] at huΔ; field_simp [hc1]; linarith
                  have hueq : (fun i : Fin 2 => if i = 0 then u 0 else -(Δ.coeff s0 * u 0 + Δ.coeff 0) / Δ.coeff s1) = u := by
                    funext i; fin_cases i; · rfl; · exact hu1.symm
                  have h0 : p1.eval (u 0) = 0 := by rw [hp10, Polynomial.eval_zero]
                  rw [hp1_eval, hueq] at h0
                  exact huA h0⟩
                have : IsEmpty (Set.range (connectedComponent : S → Set S)) := ⟨fun ⟨_, ⟨x, _⟩⟩ => IsEmpty.false x⟩
                exact ⟨Finite.of_isEmpty, by rw [Nat.card_eq_zero_of_isEmpty, Nat.cast_zero]; exact mul_nonneg (by linarith) (sq_nonneg _)⟩
              · obtain ⟨hF1, hC1⟩ := component_card_1D_le p1 hp10
                let φ : S → RealComplement p1 := fun ⟨u, huΔ, huA⟩ =>
                  ⟨u 0, by
                    rw [hp1_eval]
                    have hu1 : u 1 = -(Δ.coeff s0 * u 0 + Δ.coeff 0) / Δ.coeff s1 := by
                      rw [hΔ_lin] at huΔ; field_simp [hc1]; linarith
                    have hueq : (fun i : Fin 2 => if i = 0 then u 0 else -(Δ.coeff s0 * u 0 + Δ.coeff 0) / Δ.coeff s1) = u := by
                      funext i; fin_cases i; · rfl; · exact hu1.symm
                    rw [hueq]; exact huA⟩
                let ψ : RealComplement p1 → S := fun ⟨t, ht⟩ =>
                  ⟨fun i : Fin 2 => if i = 0 then t else -(Δ.coeff s0 * t + Δ.coeff 0) / Δ.coeff s1, by
                    constructor
                    · rw [hΔ_lin]; simp only [ite_true, ite_false, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero]; field_simp [hc1]; ring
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
                push_cast; nlinarith [sq_nonneg (D : ℝ)]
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
                      rw [map_mul, Polynomial.eval_mul, map_mul, hp, MvPolynomial.eval₂_X, MvPolynomial.eval_X]
                      fin_cases i <;> simp
                  exact h A
                have hp1_deg : p1.natDegree ≤ D := by
                  have h : ∀ P : MvPolynomial (Fin 2) ℝ,
                      (MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 =>
                        if i = 0 then Polynomial.C (-Δ.coeff 0 / Δ.coeff s0) else Polynomial.X) P).natDegree ≤ P.totalDegree := by
                    intro P
                    conv_lhs => rw [P.as_sum, map_sum]
                    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
                    rw [Finset.fold_max_le]
                    refine ⟨Nat.zero_le _, fun d hd => ?_⟩
                    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype d _ (fun _ => pow_zero _), Fin.prod_univ_two]
                    simp only [ite_true, ite_false, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ← map_pow]
                    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (P.coeff d))
                    have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C ((-Δ.coeff 0 / Δ.coeff s0) ^ d 0))
                    have hX : ((Polynomial.X : Polynomial ℝ) ^ (d 1)).natDegree ≤ d 1 := by simp
                    have hsum : d 0 + d 1 ≤ P.totalDegree := by
                      have hle : d.sum (fun _ e => e) ≤ P.totalDegree :=
                        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hd
                      rw [Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two] at hle
                      exact hle
                    have hmul := le_trans (h1 _) (by simp only [Polynomial.natDegree_C, zero_add]; exact le_trans (h2 _) (by simp only [Polynomial.natDegree_C, zero_add]; exact hX))
                    omega
                  exact le_trans (h A) hAdeg
                by_cases hp10 : p1 = 0
                · have : IsEmpty S := ⟨fun ⟨u, huΔ, huA⟩ => by
                    have hu0 : u 0 = -Δ.coeff 0 / Δ.coeff s0 := by
                      rw [hΔ_lin, hc1, zero_mul, add_zero] at huΔ; field_simp [hc0]; linarith
                    have hueq : (fun i : Fin 2 => if i = 0 then -Δ.coeff 0 / Δ.coeff s0 else u 1) = u := by
                      funext i; fin_cases i; · exact hu0.symm; · rfl
                    have h0 : p1.eval (u 1) = 0 := by rw [hp10, Polynomial.eval_zero]
                    rw [hp1_eval, hueq] at h0
                    exact huA h0⟩
                  have : IsEmpty (Set.range (connectedComponent : S → Set S)) := ⟨fun ⟨_, ⟨x, _⟩⟩ => IsEmpty.false x⟩
                  exact ⟨Finite.of_isEmpty, by rw [Nat.card_eq_zero_of_isEmpty, Nat.cast_zero]; exact mul_nonneg (by linarith) (sq_nonneg _)⟩
                · obtain ⟨hF1, hC1⟩ := component_card_1D_le p1 hp10
                  let φ : S → RealComplement p1 := fun ⟨u, huΔ, huA⟩ =>
                    ⟨u 1, by
                      rw [hp1_eval]
                      have hu0 : u 0 = -Δ.coeff 0 / Δ.coeff s0 := by
                        rw [hΔ_lin, hc1, zero_mul, add_zero] at huΔ; field_simp [hc0]; linarith
                      have hueq : (fun i : Fin 2 => if i = 0 then -Δ.coeff 0 / Δ.coeff s0 else u 1) = u := by
                        funext i; fin_cases i; · exact hu0.symm; · rfl
                      rw [hueq]; exact huA⟩
                  let ψ : RealComplement p1 → S := fun ⟨t, ht⟩ =>
                    ⟨fun i : Fin 2 => if i = 0 then -Δ.coeff 0 / Δ.coeff s0 else t, by
                      constructor
                      · rw [hΔ_lin, hc1]; simp only [ite_true, ite_false, zero_mul, add_zero]; field_simp [hc0]; ring
                      · rw [← hp1_eval]; exact ht⟩
                  have hφ : Continuous φ := ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _
                  have hψ : Continuous ψ := (continuous_pi (fun i => by fin_cases i; · exact continuous_const; · exact continuous_subtype_val)).subtype_mk _
                  have hinv : ∀ u : S, ψ (φ u) = u := fun ⟨u, huΔ, _⟩ => by
                    apply Subtype.ext; funext i; fin_cases i
                    · change -Δ.coeff 0 / Δ.coeff s0 = u 0
                      rw [hΔ_lin, hc1, zero_mul, add_zero] at huΔ; field_simp [hc0]; linarith
                    · rfl
                  obtain ⟨hF, hC⟩ := component_card_le_of_continuous_retract φ ψ hφ hψ hinv hF1
                  refine ⟨hF, le_trans (Nat.cast_le.mpr (le_trans hC (le_trans hC1 (by omega : p1.natDegree + 1 ≤ D + 1)))) ?_⟩
                  push_cast; nlinarith [sq_nonneg (D : ℝ)]
              · push Not at hc0
                -- Δ is a nonzero constant
                have hconst_ne : Δ.coeff 0 ≠ 0 := by
                  intro h0; apply hΔ0
                  have hsum : Δ = ∑ d ∈ M2, MvPolynomial.monomial d (Δ.coeff d) := by
                    rw [Δ.as_sum]; refine Finset.sum_subset hsupp_sub ?_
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
                exact ⟨Finite.of_isEmpty, by rw [Nat.card_eq_zero_of_isEmpty, Nat.cast_zero]; exact mul_nonneg (by linarith) (sq_nonneg _)⟩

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
    have hle : d.sum (fun _ e => e) ≤ 2 := by
      have h := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum (fun _ e => e)) hd
      omega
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
      rw [g.as_sum]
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
  -- Step 2: Core theorem when g₁(u, z) = a * z^2 + b(u) * z + c(u) with a ≠ 0
  have hcore : ∀ (g₁ Q₁ : MvPolynomial (Fin 3) ℝ),
      Q₁.totalDegree ≤ D →
      ∀ (a : ℝ) (b c : MvPolynomial (Fin 2) ℝ),
        a ≠ 0 → b.totalDegree ≤ 1 → c.totalDegree ≤ 2 →
        (∀ x : Fin 3 → ℝ, MvPolynomial.eval x g₁ =
          a * (x 2) ^ 2 + MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x 0 else x 1) b * x 2 +
          MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x 0 else x 1) c) →
        Finite (ComponentSet g₁ Q₁) ∧ (Nat.card (ComponentSet g₁ Q₁) : ℝ) ≤ (73 * C₁ + 20) * (D : ℝ) ^ 2 := by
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
          · right; left; ext i; fin_cases i <;> simp [Finsupp.single_apply] <;> omega
          · by_cases h1 : d 1 = 1
            · right; right; ext i; fin_cases i <;> simp [Finsupp.single_apply] <;> omega
            · left; ext i; fin_cases i <;> simp <;> omega
        rcases hcases with rfl | rfl | rfl <;> simp
      have hsum : b = ∑ d ∈ ({0, Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)),
          MvPolynomial.monomial d (b.coeff d) := by
        rw [b.as_sum]; refine Finset.sum_subset hb_supp ?_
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
        · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
        · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
      have hdiff : (MvPolynomial.X 2 - b3).totalDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        have hneg : (-b3).totalDegree = b3.totalDegree := by
          unfold MvPolynomial.totalDegree
          have : (-b3).support = b3.support := by ext d; simp [MvPolynomial.mem_support_iff]
          rw [this]
        exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp [MvPolynomial.totalDegree_X]) (by omega))
      have h := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / (2 * a))) (MvPolynomial.X 2 - b3)
      rw [MvPolynomial.totalDegree_C, zero_add] at h
      omega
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
      congr 1; funext i; fin_cases i
      · rfl
      · rfl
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
        continuous_pi (fun j => by fin_cases j; · exact (continuous_apply 0).comp continuous_subtype_val; · exact (continuous_apply 1).comp continuous_subtype_val)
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
      ⟨(u, Real.sqrt (MvPolynomial.eval u Δ)), by rw [Real.sq_sqrt (le_of_lt hΔu)], hne⟩
    let ιm : Wm → W := fun ⟨u, hΔu, hne⟩ =>
      ⟨(u, -Real.sqrt (MvPolynomial.eval u Δ)), by rw [neg_sq, Real.sq_sqrt (le_of_lt hΔu)], by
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
        (isOpen_lt continuous_const (continuous_mvEval Δ)).inter
          (isOpen_ne_fun ((continuous_mvEval A).add (continuous_const.mul ((continuous_mvEval B).mul (Real.continuous_sqrt.comp (continuous_mvEval Δ))))) continuous_const)
      by_cases hUempty : ¬ U.Nonempty
      · have : IsEmpty U := ⟨fun x => hUempty ⟨x.1, x.2⟩⟩
        have : IsEmpty (Set.range (connectedComponent : U → Set U)) := ⟨fun ⟨_, ⟨x, _⟩⟩ => IsEmpty.false x⟩
        exact ⟨Finite.of_isEmpty, by rw [Nat.card_eq_zero_of_isEmpty, Nat.cast_zero]; exact mul_nonneg (by linarith) (sq_nonneg _)⟩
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
            have hrt : 0 < Real.sqrt (MvPolynomial.eval u Δ) := Real.sqrt_pos.mpr hΔu
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hEq | hEq <;> rcases hsgn with rfl | rfl
            · constructor
              · intro hne
                have hBne : MvPolynomial.eval u B ≠ 0 := by intro h0; rw [h0, zero_mul] at hEq; rw [hEq, h0] at hne; simp at hne
                rw [hEq]; nlinarith [mul_self_pos.mpr hBne]
              · intro hpos; rw [hEq]; intro h0; nlinarith
            · constructor
              · intro hne; exfalso; apply hne; linarith
              · intro hpos; exfalso; rw [hEq] at hpos; nlinarith [sq_nonneg (MvPolynomial.eval u B)]
            · constructor
              · intro hne; exfalso; apply hne; linarith
              · intro hpos; exfalso; rw [hEq] at hpos; nlinarith [sq_nonneg (MvPolynomial.eval u B)]
            · constructor
              · intro hne
                have hBne : MvPolynomial.eval u B ≠ 0 := by intro h0; rw [h0, zero_mul, neg_zero] at hEq; rw [hEq, h0] at hne; simp at hne
                rw [hEq]; nlinarith [mul_self_pos.mpr hBne]
              · intro hpos; rw [hEq]; intro h0; nlinarith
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
              have hv_mem : v ∈ connectedComponent u := by rw [hcomp]; exact mem_connectedComponent
              have himg := isPreconnected_connectedComponent.image _ hf_cont.continuousOn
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
                rcases hsgn with rfl | rfl <;>
                  (rcases mul_eq_zero.mp h0 with h | h; · rcases mul_eq_zero.mp h with h' | h'; · linarith; · simp [h']; · simp [h])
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
              have himg := isPreconnected_connectedComponent.image _ hf_cont.continuousOn
              have hne : ∀ w : PlanarComplement (Δ * N), MvPolynomial.eval w.1 Δ ≠ 0 :=
                fun w h0 => w.2 (by simp [h0])
              rcases lt_trichotomy (MvPolynomial.eval z.1 Δ) 0 with hneg | h0 | hpos
              · exfalso
                rcases himg.Icc_subset ⟨z, hz, rfl⟩ ⟨u, mem_connectedComponent, rfl⟩ ⟨le_of_lt hneg, le_of_lt huU.1⟩ with ⟨w, _, hw0⟩
                exact hne w hw0
              · exact absurd h0 (hne z)
              · exact hpos
            have hv_mem : v ∈ connectedComponent u := by rw [hcomp]; exact mem_connectedComponent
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
    obtain ⟨hFWp, hCWp⟩ := hsheet_2d 1 (Or.inl rfl)
    obtain ⟨hFWm, hCWm⟩ := hsheet_2d (-1) (Or.inr rfl)
    have hWp_eq : Wp = {u : Fin 2 → ℝ // 0 < MvPolynomial.eval u Δ ∧ MvPolynomial.eval u A + 1 * (MvPolynomial.eval u B * Real.sqrt (MvPolynomial.eval u Δ)) ≠ 0} := by
      simp only [Wp, one_mul]
    have hWm_eq : Wm = {u : Fin 2 → ℝ // 0 < MvPolynomial.eval u Δ ∧ MvPolynomial.eval u A + (-1) * (MvPolynomial.eval u B * Real.sqrt (MvPolynomial.eval u Δ)) ≠ 0} := by
      simp only [Wm, neg_one_mul, sub_eq_add_neg]
    rw [← hWp_eq] at hFWp hCWp
    rw [← hWm_eq] at hFWm hCWm
    obtain ⟨hFW, hCW⟩ := component_card_le_of_three_cover ι0 ιp ιm hι0_cont hιp_cont hιm_cont hcovW hFW0 hFWp hFWm
    obtain ⟨hFg, hCg⟩ := component_card_le_of_continuous_retract φ ψ hφ_cont hψ_cont hinv hFW
    refine ⟨hFg, ?_⟩
    have hcast : (Nat.card (ComponentSet g₁ Q₁) : ℝ) ≤
        (Nat.card (Set.range (connectedComponent : W0 → Set W0)) : ℝ) +
        (Nat.card (Set.range (connectedComponent : Wp → Set Wp)) : ℝ) +
        (Nat.card (Set.range (connectedComponent : Wm → Set Wm)) : ℝ) := by
      exact_mod_cast le_trans hCg hCW
    linarith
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
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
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
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (le_trans (MvPolynomial.totalDegree_mul _ _) (by simp; omega)))
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp; omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by
        have h := MvPolynomial.totalDegree_mul (MvPolynomial.C r01) (MvPolynomial.X (0 : Fin 2))
        rw [MvPolynomial.totalDegree_C, zero_add, hX0] at h; omega)
  by_cases hc22 : g.coeff s22 ≠ 0
  · exact hlin_apply id id (fun i => MvPolynomial.X i) continuous_id continuous_id (fun _ => rfl)
      (fun i => by simp [MvPolynomial.totalDegree_X])
      (fun P y => by simpa using eval_aeval_eq (fun i => MvPolynomial.X i) y P)
      (g.coeff s22)
      (MvPolynomial.C (g.coeff s02) * MvPolynomial.X 0 + MvPolynomial.C (g.coeff s12) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff s2))
      (MvPolynomial.C (g.coeff s00) * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (g.coeff s01) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (g.coeff s11) * MvPolynomial.X 1 ^ 2 + MvPolynomial.C (g.coeff s0) * MvPolynomial.X 0 +
        MvPolynomial.C (g.coeff s1) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff 0))
      hc22 (hdeg_lin2 _ _ _) (hdeg_quad2 _ _ _ _ _ _)
      (fun y => by rw [hg_eval]; simp; ring)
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
        (fun y => by rw [hg_eval]; simp [π, hc22]; ring)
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
          (fun y => by rw [hg_eval]; simp [π, hc22, hc00]; ring)
      · push Not at hc11
        by_cases hc02 : g.coeff s02 ≠ 0
        · -- T y = (y 0 + y 2, y 1, y 2), Tinv x = (x 0 - x 2, x 1, x 2)
          let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y i => match i with | ⟨0, _⟩ => y 0 + y 2 | ⟨1, _⟩ => y 1 | ⟨2, _⟩ => y 2
          let Tinv : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i => match i with | ⟨0, _⟩ => x 0 - x 2 | ⟨1, _⟩ => x 1 | ⟨2, _⟩ => x 2
          let fT : Fin 3 → MvPolynomial (Fin 3) ℝ := fun i => match i with | ⟨0, _⟩ => MvPolynomial.X 0 + MvPolynomial.X 2 | ⟨1, _⟩ => MvPolynomial.X 1 | ⟨2, _⟩ => MvPolynomial.X 2
          exact hlin_apply T Tinv fT
            (continuous_pi (fun i => by fin_cases i; · exact (continuous_apply 0).add (continuous_apply 2); · exact continuous_apply 1; · exact continuous_apply 2))
            (continuous_pi (fun i => by fin_cases i; · exact (continuous_apply 0).sub (continuous_apply 2); · exact continuous_apply 1; · exact continuous_apply 2))
            (fun x => by funext i; fin_cases i <;> simp [T, Tinv])
            (fun i => by fin_cases i; · exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_X])); · simp [fT, MvPolynomial.totalDegree_X]; · simp [fT, MvPolynomial.totalDegree_X])
            (fun P y => by rw [eval_aeval_eq]; congr 1; funext i; fin_cases i <;> simp [T, fT])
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
              (continuous_pi (fun i => by fin_cases i; · exact continuous_apply 0; · exact (continuous_apply 1).add (continuous_apply 2); · exact continuous_apply 2))
              (continuous_pi (fun i => by fin_cases i; · exact continuous_apply 0; · exact (continuous_apply 1).sub (continuous_apply 2); · exact continuous_apply 2))
              (fun x => by funext i; fin_cases i <;> simp [T, Tinv])
              (fun i => by fin_cases i; · simp [fT, MvPolynomial.totalDegree_X]; · exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_X])); · simp [fT, MvPolynomial.totalDegree_X])
              (fun P y => by rw [eval_aeval_eq]; congr 1; funext i; fin_cases i <;> simp [T, fT])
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
              (continuous_pi (fun i => by fin_cases i; · exact (continuous_apply 0).add (continuous_apply 2); · exact continuous_apply 2; · exact continuous_apply 1))
              (continuous_pi (fun i => by fin_cases i; · exact (continuous_apply 0).sub (continuous_apply 1); · exact continuous_apply 2; · exact continuous_apply 1))
              (fun x => by funext i; fin_cases i <;> simp [T, Tinv])
              (fun i => by fin_cases i; · exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_X])); · simp [fT, MvPolynomial.totalDegree_X]; · simp [fT, MvPolynomial.totalDegree_X])
              (fun P y => by rw [eval_aeval_eq]; congr 1; funext i; fin_cases i <;> simp [T, fT])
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
  by
    have hPlanar : P1085Helper.PlanarComplementComponentsBound := by
      sorry
    exact P1085Helper.goal_of_planar hPlanar

end ProofMesh.Node_p1085_quadric_sign_cells_bound
end
