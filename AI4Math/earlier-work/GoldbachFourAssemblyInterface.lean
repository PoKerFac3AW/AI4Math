import GoldbachFourCounting
import GoldbachFourPrimeCounting

namespace GoldbachFourAssembly

theorem atMostFour_from_exception_estimate
    (hfinite : ∀ n : ℕ, 2 ≤ n → n ≤ 4095 →
      ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n)
    (estimate : ∀ n : ℕ, 4096 ≤ n →
      2 * (GoldbachFourCounting.exceptionalEven n).card + 1 <
        (n : ℝ) * Real.log 2 / Real.log n) :
    ∀ n : ℕ, 2 ≤ n →
      ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  intro n hn
  by_cases hbase : n ≤ 4095
  · exact hfinite n hn hbase
  · have hlarge : 4096 ≤ n := by omega
    have h₄ : 4 ≤ n := by omega
    have hestimate := estimate n hlarge
    have hlower := GoldbachFourPrimeCounting.oddPrimeCount_lower n h₄
    apply GoldbachFourCounting.atMostFour_of_twice_exception_lt_odd_primes
    exact_mod_cast (lt_of_lt_of_le (lt_sub_iff_add_lt.mpr hestimate) hlower)

end GoldbachFourAssembly

#print axioms GoldbachFourAssembly.atMostFour_from_exception_estimate
