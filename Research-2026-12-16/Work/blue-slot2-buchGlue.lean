import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Complex.ExponentialBounds
theorem finalRosser (rosser_even_first_failure : ∀ n D : ℕ, 1 ≤ D →
    let G : ℕ → ℕ → Prop := Nat.rec (motive := fun _ => ℕ → Prop) (fun d => d = 1)
      (fun j prev d => 2 ≤ d ∧ d.minFac ^ 4 < n ∧
      (d/d.minFac = 1 ∨ d.minFac < (d/d.minFac).minFac) ∧
      (Even (j+1) → d * d.minFac ^ 2 < D) ∧ prev (d/d.minFac))
    let P := @Finset.filter ℕ (fun d : ℕ => ∃ j : ℕ, Even j ∧ G j d) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D)
    let M := @Finset.filter ℕ (fun d : ℕ => ∃ j : ℕ, Odd j ∧ G j d) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D)
    let S := (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p^4 < n)
    let C := fun d : ℕ => S.filter (fun p => d = 1 ∨ p < d.minFac)
    let V := fun d : ℕ => ∏ p ∈ C d, (1 - 1/(p:ℝ))
    (∑ d ∈ P, 1/(d:ℝ)) - ∑ d ∈ M, 1/(d:ℝ) =
      V 1 - ∑ d ∈ M, ∑ p ∈ (C d).filter (fun p => D ≤ d*p^3), V p / (d*p:ℕ)) (rosser_positive_remainder_budget : ∃ N : ℕ, ∀ n ≥ N,
    let D := ⌊(1/16:ℝ)*(n:ℝ)/Real.log n⌋₊
    let G : ℕ → ℕ → Prop := Nat.rec (motive := fun _ => ℕ → Prop) (fun d => d = 1)
      (fun j prev d => 2 ≤ d ∧ d.minFac ^ 4 < n ∧
      (d/d.minFac = 1 ∨ d.minFac < (d/d.minFac).minFac) ∧
      (Even (j+1) → d * d.minFac ^ 2 < D) ∧ prev (d/d.minFac))
    let M := @Finset.filter ℕ (fun d : ℕ => ∃ j : ℕ, Odd j ∧ G j d) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D)
    let S := (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p^4 < n)
    let C := fun d : ℕ => S.filter (fun p => d = 1 ∨ p < d.minFac)
    let V := fun d : ℕ => ∏ p ∈ C d, (1 - 1/(p:ℝ))
    1 ≤ D ∧ (56/25:ℝ) ≤ Real.log n * V 1 ∧
    Real.log n * (∑ d ∈ M, ∑ p ∈ (C d).filter (fun p => D ≤ d*p^3), V p / (d*p:ℕ)) ≤ (2/25:ℝ)) : ∃ N : ℕ, ∀ n ≥ N,
    let D := ⌊(1/16:ℝ)*(n:ℝ)/Real.log n⌋₊
    let G : ℕ → ℕ → Prop := Nat.rec (motive := fun _ => ℕ → Prop) (fun d => d = 1)
      (fun j prev d => 2 ≤ d ∧ d.minFac ^ 4 < n ∧
      (d/d.minFac = 1 ∨ d.minFac < (d/d.minFac).minFac) ∧
      (Even (j+1) → d * d.minFac ^ 2 < D) ∧ prev (d/d.minFac))
    let P := @Finset.filter ℕ (fun d : ℕ => ∃ j : ℕ, Even j ∧ G j d) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D)
    let M := @Finset.filter ℕ (fun d : ℕ => ∃ j : ℕ, Odd j ∧ G j d) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D)
    2 * Real.log 3 - 1/25 ≤ Real.log n * ((∑ d ∈ P, 1/(d:ℝ)) - ∑ d ∈ M, 1/(d:ℝ)) := by
  obtain ⟨N,hN⟩ := rosser_positive_remainder_budget
  refine ⟨N,?_⟩
  intro n hn D G P M
  obtain ⟨hD,hm,he⟩ := hN n hn
  have h := rosser_even_first_failure n D hD
  rw [h]
  rw [mul_sub]
  linarith only [hm,he,Real.log_three_lt_d9]
#print axioms finalRosser

