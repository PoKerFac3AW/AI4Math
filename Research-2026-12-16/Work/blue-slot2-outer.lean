import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open ArithmeticFunction Filter
theorem blue_outer (inner : ∀ n q : ℕ, 3 ≤ n → 0 < q → (∑ p ∈ Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), ArithmeticFunction.vonMangoldt p) - (∑ p ∈ (Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime, ArithmeticFunction.vonMangoldt p) ≤ (3 * Real.log (n : ℝ) / Real.log 2) * (3 * Real.log (n : ℝ))) : ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (∑ q ∈ (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ q ^ 2 ≤ n), ArithmeticFunction.vonMangoldt q * ((∑ p ∈ Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ))) - (∑ q ∈ (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ q ^ 2 ≤ n), ArithmeticFunction.vonMangoldt q * ((∑ p ∈ (Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime, ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ))) ≤ (1 / 64 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/2 by norm_num)).bound
    (show (0:ℝ) < Real.log 2 / 576 by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlim)
  refine ⟨max 3 N, le_max_left _ _, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hnlog := Real.log_natCast_nonneg n
  have hsmall : Real.log (n:ℝ) ^ 2 ≤ Real.log 2 / 576 * Real.sqrt n := by
    have h := hN n ((le_max_right _ _).trans hn)
    rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at h
    exact h
  have hbound : (3 * Real.log (n : ℝ) / Real.log 2) * (3 * Real.log (n : ℝ)) ≤
      Real.sqrt n / 64 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h2]
    linarith only [hsmall]
  let Q := (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ q ^ 2 ≤ n)
  have hcard : (Q.card : ℝ) ≤ Real.sqrt n := by
    have hsub : Q ⊆ Finset.Icc 1 n.sqrt := by
      intro q hq
      obtain ⟨hq', _, hs⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hq').1,
        Nat.le_sqrt.mpr (by simpa only [sq] using hs)⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast (Nat.mul_self_le_mul_self hle).trans (Nat.sqrt_le n)
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_card_nsmul Q _ (Real.log n * (Real.sqrt n / 64)) ?_) ?_
  · intro q hq
    obtain ⟨hq2, hqn⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hq0 : 0 < q := by omega
    rw [← mul_sub, sub_sub_sub_cancel_right]
    exact (mul_le_mul_of_nonneg_left ((inner n q hn3 hq0).trans hbound)
      ArithmeticFunction.vonMangoldt_nonneg).trans
      (mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by positivity) (by exact_mod_cast hqn))) (by positivity))
  · rw [nsmul_eq_mul]
    calc
      _ ≤ Real.sqrt n * (Real.log n * (Real.sqrt n / 64)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1/64 * (n:ℝ) * Real.log n := by
        rw [show Real.sqrt n * (Real.log n * (Real.sqrt n / 64)) =
          1/64 * (Real.sqrt n)^2 * Real.log n by ring, Real.sq_sqrt (by positivity)]

#print axioms blue_outer
