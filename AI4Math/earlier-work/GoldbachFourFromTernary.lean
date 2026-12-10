import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

namespace GoldbachFourFromTernary

private def primePair (n : ℕ) : List ℕ :=
  match (List.range (n + 1)).find? (fun p => decide (p.Prime ∧ (n - p).Prime)) with
  | some p => [p, n - p]
  | none => []

private def smallRepresentation (n : ℕ) : List ℕ :=
  if n.Prime then [n]
  else if n % 2 = 0 then primePair n
  else 3 :: primePair (n - 3)

theorem atMostFourThrough128 (n : ℕ) (h₂ : 2 ≤ n) (h₁₂₈ : n ≤ 128) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  have checked : ∀ i : Fin 129, 2 ≤ (i : ℕ) →
      let l := smallRepresentation i
      l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = i := by
    decide
  exact ⟨smallRepresentation n, checked ⟨n, by omega⟩ h₂⟩

theorem atMostFourOfTernaryAbove125
    (ternary : ∀ n : ℕ, Odd n → 125 < n →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n) :
    ∀ n : ℕ, 2 ≤ n →
      ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  intro n hn
  by_cases hsmall : n ≤ 128
  · exact atMostFourThrough128 n hn hsmall
  · by_cases hodd : Odd n
    · obtain ⟨p, q, r, hp, hq, hr, hsum⟩ := ternary n hodd (by omega)
      refine ⟨[p, q, r], by simp, ?_, ?_⟩
      · simp [hp, hq, hr]
      · simpa [Nat.add_assoc] using hsum
    · have heven : Even n := (Nat.even_or_odd n).resolve_right hodd
      obtain ⟨k, hk⟩ := heven
      have hsucc : Odd (n - 3) := ⟨k - 2, by omega⟩
      obtain ⟨p, q, r, hp, hq, hr, hsum⟩ := ternary (n - 3) hsucc (by omega)
      refine ⟨[3, p, q, r], by simp, ?_, ?_⟩
      · simp [hp, hq, hr, Nat.prime_three]
      · simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
        omega

theorem atMostFour
    (ternary : ∀ n : ℕ, Odd n → 5 < n →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n) :
    ∀ n : ℕ, 2 ≤ n →
      ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n :=
  atMostFourOfTernaryAbove125 (fun n hodd hn => ternary n hodd (by omega))

end GoldbachFourFromTernary

#print axioms GoldbachFourFromTernary.atMostFour
#print axioms GoldbachFourFromTernary.atMostFourThrough128
