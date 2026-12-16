import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
theorem sieve_weight : (∀ a h d : ℕ, 0 < d →
    |((((Finset.Ioc a (a+h)).filter (fun m => d ∣ m)).card:ℕ):ℝ) - (h:ℝ)/d| ≤ 1) → ∀ n : ℕ, 2 ≤ n → ∀ (D : Finset ℕ) (w : ℕ → ℝ),
    ((∀ d ∈ D, 0 < d) ∧
    (∀ m : ℕ, 2 ≤ m → (∑ d ∈ D, if d ∣ m then w d else 0) ≤
      if n ≤ m.minFac ^ 4 then (1:ℝ) else 0)) →
    2 * (n:ℝ) * (∑ d ∈ D, w d / (d:ℝ)) - (∑ d ∈ D, |w d|) ≤
      (((Finset.Ioc (n^2) (n^2+2*n)).filter (fun m => n ≤ m.minFac ^ 4)).card:ℝ) := by
  intro count n hn D w hw
  let I := Finset.Ioc (n^2) (n^2+2*n)
  let T (d : ℕ) := I.filter (fun m => d ∣ m)
  have row (d : ℕ) (hd : d ∈ D) :
      2 * (n:ℝ) * (w d / (d:ℝ)) - |w d| ≤
        ∑ m ∈ I, if d ∣ m then w d else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h : |((T d).card:ℝ) - 2*(n:ℝ)/d| ≤ 1 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using count (n^2) (2*n) d (hw.1 d hd)
    have h' : -|w d| ≤ (((T d).card:ℝ) - 2*(n:ℝ)/d) * w d := by
      apply (abs_le.mp _).1
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg (w d))
    change _ ≤ ((T d).card:ℝ) * w d
    rw [sub_mul] at h'
    rw [show 2 * (n:ℝ) * (w d / (d:ℝ)) = 2*(n:ℝ)/d*w d by ring]
    linarith
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum row).trans ?_
  rw [Finset.sum_comm]
  have hh := Finset.sum_le_sum (s:=I) (fun m hm =>
    hw.2 m (by have := (Finset.mem_Ioc.mp hm).1; nlinarith))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  exact hh
#print axioms sieve_weight
