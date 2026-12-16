import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
theorem sieve_glue (richert_sieve_divisor_discrepancy : ∀ a h d : ℕ, 0 < d →
    |((((Finset.Ioc a (a+h)).filter (fun m => d ∣ m)).card:ℕ):ℝ) - (h:ℝ)/d| ≤ 1)
    (richert_sieve_signed_weight_transfer : (∀ a h d : ℕ, 0 < d →
    |((((Finset.Ioc a (a+h)).filter (fun m => d ∣ m)).card:ℕ):ℝ) - (h:ℝ)/d| ≤ 1) → ∀ n : ℕ, 2 ≤ n → ∀ (D : Finset ℕ) (w : ℕ → ℝ),
    ((∀ d ∈ D, 0 < d) ∧
    (∀ m : ℕ, 2 ≤ m → (∑ d ∈ D, if d ∣ m then w d else 0) ≤
      if n ≤ m.minFac ^ 4 then (1:ℝ) else 0)) →
    2 * (n:ℝ) * (∑ d ∈ D, w d / (d:ℝ)) - (∑ d ∈ D, |w d|) ≤
      (((Finset.Ioc (n^2) (n^2+2*n)).filter (fun m => n ≤ m.minFac ^ 4)).card:ℝ))
    (richert_sieve_quartic_minorant : ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∃ (D : Finset ℕ) (w : ℕ → ℝ),
    ((∀ d ∈ D, 0 < d) ∧
    (∀ m : ℕ, 2 ≤ m → (∑ d ∈ D, if d ∣ m then w d else 0) ≤
      if n ≤ m.minFac ^ 4 then (1:ℝ) else 0)) ∧
    (69/32:ℝ) / Real.log (n:ℝ) ≤ (∑ d ∈ D, w d / (d:ℝ)) ∧
    (∑ d ∈ D, |w d|) ≤ (1/16:ℝ) * (n:ℝ) / Real.log (n:ℝ)) : (by
  classical
  exact
    let M (n : ℕ) : ℕ := n ^ 2 + 2 * n
    let y (n : ℕ) := Real.sqrt (M n : ℝ)
    let S (n : ℕ) : Finset ℕ := (Finset.Ioc (n ^ 2) (M n)).filter (fun m => n ≤ m.minFac ^ 4)
    ∃ A : ℕ, ∀ n ≥ A, (17/4:ℝ)*n/Real.log n ≤ (S n).card) := by
  obtain ⟨N, hN, h⟩ := richert_sieve_quartic_minorant
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨D,w,hw,hm,he⟩ := h n hn
  have hmul := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * (n:ℝ))
  refine le_trans ?_ (richert_sieve_signed_weight_transfer richert_sieve_divisor_discrepancy n
    (hN.trans hn) D w hw)
  calc
    (17/4:ℝ)*n/Real.log n =
        2 * (n:ℝ) * ((69/32:ℝ) / Real.log n) - (1/16:ℝ) * n / Real.log n := by ring
    _ ≤ _ := sub_le_sub hmul he
#print axioms sieve_glue
