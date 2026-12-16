import Mathlib

section
namespace ProofMesh.Node_p1085_quadric_sign_cells_bound

namespace P1085Helper

lemma continuous_mvEval (P : MvPolynomial (Fin 3) ℝ) :
    Continuous (fun x : Fin 3 → ℝ => MvPolynomial.eval x P) := by
  refine MvPolynomial.induction_on
    (motive := fun Q : MvPolynomial (Fin 3) ℝ => Continuous (fun x : Fin 3 → ℝ => MvPolynomial.eval x Q))
    P ?_ ?_ ?_
  · intro a
    have h : (fun x : Fin 3 → ℝ => MvPolynomial.eval x (MvPolynomial.C a)) = fun _ => a := by
      funext x
      simp
    rw [h]
    exact continuous_const
  · intro p q hp hq
    have h : (fun x : Fin 3 → ℝ => MvPolynomial.eval x (p + q)) =
        fun x => MvPolynomial.eval x p + MvPolynomial.eval x q := by
      funext x
      exact map_add (MvPolynomial.eval x) p q
    rw [h]
    exact hp.add hq
  · intro p i hp
    have h : (fun x : Fin 3 → ℝ => MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x => MvPolynomial.eval x p * x i := by
      funext x
      rw [map_mul, MvPolynomial.eval_X]
    rw [h]
    exact hp.mul (continuous_apply i)

lemma totalDegree_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 3) ℝ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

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

/-- Closed sub-proposition (real algebraic geometry / Milnor–Thom–Warren on a quadric):
    for any nonzero `g ∈ ℝ[x,y,z]` with `1 ≤ deg g ≤ 2` and any nonzero `Q ∈ ℝ[x,y,z]`
    with `deg Q ≤ D` (`1 ≤ D`), the complement `{g = 0 ∧ Q ≠ 0}` has finitely many
    connected components, at most `C₂ * D^2`. -/
def QuadricComplementComponentsBound : Prop :=
  ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (D : ℕ), 1 ≤ D →
      ∀ (Q g : MvPolynomial (Fin 3) ℝ),
        Q ≠ 0 → Q.totalDegree ≤ D →
        g ≠ 0 → 1 ≤ g.totalDegree → g.totalDegree ≤ 2 →
        Finite (ComponentSet g Q) ∧
        (Nat.card (ComponentSet g Q) : ℝ) ≤ C₂ * (D : ℝ) ^ 2

theorem goal_of_components_bound (hBound : QuadricComplementComponentsBound) :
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
  rcases hBound with ⟨C₂, hC₂pos, hC₂⟩
  refine ⟨C₂, hC₂pos, ?_⟩
  intro D hD k Ps hPs_ne hdeg_sum g hg_ne hg_deg
  let S : Finset (Fin k → Bool) := Finset.univ.filter (fun σ : Fin k → Bool =>
    ∃ x : Fin 3 → ℝ, MvPolynomial.eval x g = 0 ∧
      ∀ j : Fin k, if σ j then 0 < MvPolynomial.eval x (Ps j)
                   else MvPolynomial.eval x (Ps j) < 0)
  change (S.card : ℝ) ≤ C₂ * (D : ℝ) ^ 2
  by_cases hg0 : g.totalDegree = 0
  · have hSempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      rcases (Finset.mem_filter.mp hσ).2 with ⟨x, hxg, _⟩
      exact eval_ne_zero_of_totalDegree_zero hg_ne hg0 x hxg
    rw [hSempty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (le_of_lt hC₂pos) (sq_nonneg (D : ℝ))
  · have hg1 : 1 ≤ g.totalDegree := Nat.pos_of_ne_zero hg0
    let Q : MvPolynomial (Fin 3) ℝ := ∏ j : Fin k, Ps j
    have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hPs_ne j)
    have hQ_deg : Q.totalDegree ≤ D := le_trans (totalDegree_prod_le Finset.univ Ps) hdeg_sum
    obtain ⟨hFin, hCard⟩ := hC₂ D hD Q g hQ_ne hQ_deg hg_ne hg1 hg_deg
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



theorem goal_conditional (hBound : P1085Helper.QuadricComplementComponentsBound) : (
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
    exact P1085Helper.goal_of_components_bound hBound


#print axioms goal_conditional

end ProofMesh.Node_p1085_quadric_sign_cells_bound
end
