import Mathlib

section
namespace ProofMesh.Node_p1085_zero_set_quadratic_incidence_bound

namespace P1085ZeroSetHelper

lemma support_neg_eq {σ : Type*} (f : MvPolynomial σ ℝ) : (-f).support = f.support := by
  ext d
  simp [MvPolynomial.mem_support_iff]

lemma totalDegree_neg_eq {σ : Type*} (f : MvPolynomial σ ℝ) : (-f).totalDegree = f.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [support_neg_eq]

noncomputable def pairInequalities (f : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) :
    Fin 2 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
  fun i => if i = 0 then f else -f

lemma pairInequalities_totalDegree_le (f : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ)
    (hf : f.totalDegree ≤ 2) (i : Fin 2) :
    (pairInequalities f i).totalDegree ≤ 2 := by
  fin_cases i
  · simpa [pairInequalities] using hf
  · simpa [pairInequalities, totalDegree_neg_eq] using hf

lemma eval_eq_zero_iff_pairInequalities (f : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ)
    (a b : Fin 3 → ℝ) :
    MvPolynomial.eval (Sum.elim a b) f = 0 ↔
      ∀ i : Fin 2, MvPolynomial.eval (Sum.elim a b) (pairInequalities f i) ≤ 0 := by
  constructor
  · intro h0 i
    fin_cases i
    · simp [pairInequalities, h0]
    · simp [pairInequalities, map_neg, h0]
  · intro hle
    have h0 : MvPolynomial.eval (Sum.elim a b) f ≤ 0 := by
      simpa [pairInequalities] using hle 0
    have h1 : -MvPolynomial.eval (Sum.elim a b) f ≤ 0 := by
      simpa [pairInequalities, map_neg] using hle 1
    linarith

/-- Closed sub-proposition (Fox–Pach–Sheffer–Suk–Zahl, Theorem 1.1, JEMS 2017):
    for a semialgebraic bipartite relation on `ℝ³ × ℝ³` defined by 2 weak polynomial
    inequalities of total degree `≤ 2` that contains no `K_{3,3}`, and for any `ε > 0`,
    there exists a constant `C > 0` such that the number of incidences between finite
    sets `X₀, Y ⊆ ℝ³` is at most
    `C * (|X₀|^(3/4 + ε) * |Y|^(3/4 + ε) + |X₀| + |Y|)`. -/
def SemialgebraicZarankiewicz3x3 : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (gs : Fin 2 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ),
        (∀ i : Fin 2, (gs i).totalDegree ≤ 2) →
        ∀ (X₀ Y : Finset (Fin 3 → ℝ)),
          X₀.Nonempty → Y.Nonempty →
          (∀ X' ⊆ X₀, ∀ Y' ⊆ Y, X'.card = 3 → Y'.card = 3 →
            ∃ a ∈ X', ∃ b ∈ Y', ¬ (∀ i : Fin 2, MvPolynomial.eval (Sum.elim a b) (gs i) ≤ 0)) →
          (((X₀ ×ˢ Y).filter (fun e =>
              ∀ i : Fin 2, MvPolynomial.eval (Sum.elim e.1 e.2) (gs i) ≤ 0)).card : ℝ) ≤
            C * ((X₀.card : ℝ) ^ ((3 / 4 : ℝ) + ε) * (Y.card : ℝ) ^ ((3 / 4 : ℝ) + ε) +
              (X₀.card : ℝ) + (Y.card : ℝ))

theorem goal_of_zarankiewicz (hZar : SemialgebraicZarankiewicz3x3) :
    ∀ (f : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ), f.totalDegree ≤ 2 →
      ∀ (D : ℕ), 1 ≤ D →
        ∃ C₀ : ℝ, 0 < C₀ ∧
          ∀ (P : MvPolynomial (Fin 3) ℝ), P ≠ 0 → P.totalDegree ≤ D →
            ∀ (X₀ Y : Finset (Fin 3 → ℝ)),
              (∀ x ∈ X₀, MvPolynomial.eval x P = 0) →
              (∀ X' ⊆ X₀, ∀ Y' ⊆ Y, 3 ≤ X'.card →
                (∀ a ∈ X', ∀ b ∈ Y', MvPolynomial.eval (Sum.elim a b) f = 0) → Y'.card ≤ 2) →
              (((X₀ ×ˢ Y).filter (fun e => MvPolynomial.eval (Sum.elim e.1 e.2) f = 0)).card : ℝ) ≤
                C₀ * (((X₀.card : ℝ) * (Y.card : ℝ)) ^ (73 / 96 : ℝ) + (X₀.card : ℝ) + (Y.card : ℝ)) := by
  classical
  intro f hf D _hD
  rcases hZar (1 / 96 : ℝ) (by norm_num) with ⟨C₀, hC₀pos, hC₀⟩
  refine ⟨C₀, hC₀pos, ?_⟩
  intro P _hPne _hPdeg X₀ Y _hX₀P hNoK33
  by_cases hXempty : X₀ = ∅
  · subst hXempty
    simp only [Finset.empty_product, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
      zero_mul, add_zero]
    rw [Real.zero_rpow (by norm_num), zero_add]
    exact mul_nonneg (le_of_lt hC₀pos) (Nat.cast_nonneg _)
  · by_cases hYempty : Y = ∅
    · subst hYempty
      simp only [Finset.product_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
        mul_zero, add_zero]
      rw [Real.zero_rpow (by norm_num), zero_add]
      exact mul_nonneg (le_of_lt hC₀pos) (Nat.cast_nonneg _)
    · have hXne : X₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXempty
      have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hYempty
      have hgs_deg : ∀ i : Fin 2, (pairInequalities f i).totalDegree ≤ 2 :=
        pairInequalities_totalDegree_le f hf
      have hK33' : ∀ X' ⊆ X₀, ∀ Y' ⊆ Y, X'.card = 3 → Y'.card = 3 →
          ∃ a ∈ X', ∃ b ∈ Y',
            ¬ (∀ i : Fin 2, MvPolynomial.eval (Sum.elim a b) (pairInequalities f i) ≤ 0) := by
        intro X' hX' Y' hY' hX'card hY'card
        by_contra hAll
        push Not at hAll
        have hEqZero : ∀ a ∈ X', ∀ b ∈ Y', MvPolynomial.eval (Sum.elim a b) f = 0 := by
          intro a ha b hb
          exact (eval_eq_zero_iff_pairInequalities f a b).mpr (hAll a ha b hb)
        have hYle2 : Y'.card ≤ 2 := hNoK33 X' hX' Y' hY' (by omega) hEqZero
        omega
      have hBound := hC₀ (pairInequalities f) hgs_deg X₀ Y hXne hYne hK33'
      have hFilterEq :
          (X₀ ×ˢ Y).filter (fun e => MvPolynomial.eval (Sum.elim e.1 e.2) f = 0) =
          (X₀ ×ˢ Y).filter (fun e =>
            ∀ i : Fin 2, MvPolynomial.eval (Sum.elim e.1 e.2) (pairInequalities f i) ≤ 0) := by
        ext e
        simp only [Finset.mem_filter, eval_eq_zero_iff_pairInequalities]
      rw [hFilterEq]
      have hExp : (3 / 4 : ℝ) + (1 / 96 : ℝ) = (73 / 96 : ℝ) := by norm_num
      rw [hExp, ← Real.mul_rpow (Nat.cast_nonneg X₀.card) (Nat.cast_nonneg Y.card)] at hBound
      exact hBound

end P1085ZeroSetHelper



theorem goal_conditional (hZar : P1085ZeroSetHelper.SemialgebraicZarankiewicz3x3) : (
  (by
    classical
    exact ∀ (f : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ), f.totalDegree ≤ 2 →
      ∀ (D : ℕ), 1 ≤ D →
        ∃ C₀ : ℝ, 0 < C₀ ∧
          ∀ (P : MvPolynomial (Fin 3) ℝ), P ≠ 0 → P.totalDegree ≤ D →
            ∀ (X₀ Y : Finset (Fin 3 → ℝ)),
              (∀ x ∈ X₀, MvPolynomial.eval x P = 0) →
              (∀ X' ⊆ X₀, ∀ Y' ⊆ Y, 3 ≤ X'.card →
                (∀ a ∈ X', ∀ b ∈ Y', MvPolynomial.eval (Sum.elim a b) f = 0) → Y'.card ≤ 2) →
              (((X₀ ×ˢ Y).filter (fun e => MvPolynomial.eval (Sum.elim e.1 e.2) f = 0)).card : ℝ) ≤
                C₀ * (((X₀.card : ℝ) * (Y.card : ℝ)) ^ (73 / 96 : ℝ) + (X₀.card : ℝ) + (Y.card : ℝ)))
) :=
  by
    exact P1085ZeroSetHelper.goal_of_zarankiewicz hZar


#print axioms goal_conditional

end ProofMesh.Node_p1085_zero_set_quadratic_incidence_bound
end
