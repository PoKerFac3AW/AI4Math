import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem blue_small_powers : ∀ n q k a b : ℕ, 0 < q → 2 ≤ k → a < b → n ^ 2 / q < a ^ k → (n ^ 2 + 2 * n) / q < b ^ k := by
  intro n q k a b hq hk hab ha
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  rw [hj] at ha ⊢
  have hn := (Nat.div_lt_iff_lt_mul hq).mp ha
  have apos : 0 < a := by
    by_contra! h
    have h0 : a = 0 := by omega
    simp [h0, zero_pow] at hn
  let x := a * a ^ j * q
  have hax : a ≤ x := by
    dsimp [x]
    exact (Nat.le_mul_of_pos_right a (pow_pos apos j)).trans (Nat.le_mul_of_pos_right _ hq)
  have hn' : n < x := by
    by_contra! h
    have aux : a ^ (2 + j) * q ≤ n ^ 2 := by
      calc
        a ^ (2 + j) * q = a * x := by dsimp [x]; rw [pow_add]; ring
        _ ≤ n * n := Nat.mul_le_mul (hax.trans h) h
        _ = n ^ 2 := by ring
    omega
  apply (Nat.div_lt_iff_lt_mul hq).mpr
  calc
    n ^ 2 + 2 * n < a ^ (2 + j) * q + 2 * x := by omega
    _ ≤ (a + 1) ^ 2 * a ^ j * q := by
      dsimp [x]
      rw [pow_add]
      nlinarith [Nat.zero_le (a ^ j * q)]
    _ ≤ (a + 1) ^ (2 + j) * q := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ ≤ b ^ (2 + j) * q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab _)
#print axioms blue_small_powers

theorem blue_weighted_glue
    (richert_q_power_spacing_2 : ∀ n q k a b : ℕ, 0 < q → 2 ≤ k → a < b → n ^ 2 / q < a ^ k → (n ^ 2 + 2 * n) / q < b ^ k)
    (richert_q_high_power_tail_2 : (∀ n q k a b : ℕ, 0 < q → 2 ≤ k → a < b → n ^ 2 / q < a ^ k → (n ^ 2 + 2 * n) / q < b ^ k) → ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (∑ q ∈ (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ q ^ 2 ≤ n), ArithmeticFunction.vonMangoldt q * ((∑ p ∈ Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ))) - (∑ q ∈ (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ q ^ 2 ≤ n), ArithmeticFunction.vonMangoldt q * ((∑ p ∈ (Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime, ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ))) ≤ (1 / 64 : ℝ) * (n : ℝ) * Real.log (n : ℝ))
    (richert_q_prime_inner_avg_2 : ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∑ q ∈ (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ q ^ 2 ≤ n), ArithmeticFunction.vonMangoldt q * ((∑ p ∈ (Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime, ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ)) ≤ (1 / 64 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∑ q ∈ (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ q ^ 2 ≤ n), ArithmeticFunction.vonMangoldt q * ((∑ p ∈ Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ)) ≤ (1 / 32 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨N, hN, h⟩ := richert_q_high_power_tail_2 richert_q_power_spacing_2
  obtain ⟨M, _, g⟩ := richert_q_prime_inner_avg_2
  refine ⟨max N M, hN.trans (le_max_left _ _), ?_⟩
  intro n hn
  have ht := h n ((le_max_left N M).trans hn)
  have hp := g n ((le_max_right N M).trans hn)
  linarith only [ht, hp]
#print axioms blue_weighted_glue

