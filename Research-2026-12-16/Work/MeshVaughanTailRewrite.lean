import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring

open scoped BigOperators

set_option warningAsError true

theorem relay_log_sub_short_mangoldt (k U : ℕ) :
    Real.log (k : ℝ) -
        (∑ s ∈ k.divisors, if s ≤ U then ArithmeticFunction.vonMangoldt s else 0) =
      ∑ s ∈ k.divisors, if U < s then ArithmeticFunction.vonMangoldt s else 0 := by
  rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s ≤ U
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

theorem relay_vaughan_tail_rewrite (m U : ℕ) :
    (if U < m then ArithmeticFunction.vonMangoldt m else 0) -
      (∑ d ∈ m.divisors, if d ≤ U then
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((m / d : ℕ) : ℝ) else 0) +
      (∑ d ∈ m.divisors, if d ≤ U then
        (ArithmeticFunction.moebius d : ℝ) * (∑ s ∈ (m / d).divisors,
          if s ≤ U then ArithmeticFunction.vonMangoldt s else 0) else 0) =
    (if U < m then ArithmeticFunction.vonMangoldt m else 0) -
      (∑ d ∈ m.divisors, if d ≤ U then
        (ArithmeticFunction.moebius d : ℝ) * (∑ s ∈ (m / d).divisors,
          if U < s then ArithmeticFunction.vonMangoldt s else 0) else 0) := by
  have regroup (a b c : ℝ) : a - b + c = a - (b - c) := by ring
  rw [regroup, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ≤ U
  · simp only [ite_eq_left hd]
    rw [← mul_sub, relay_log_sub_short_mangoldt]
  · simp [hd]

#print axioms relay_vaughan_tail_rewrite

theorem relay_moebius_long_mangoldt (m U : ℕ) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (∑ s ∈ (m / d).divisors, if U < s then ArithmeticFunction.vonMangoldt s else 0)) =
      if U < m then ArithmeticFunction.vonMangoldt m else 0 := by
  let M : ArithmeticFunction ℝ := ArithmeticFunction.moebius
  let Z : ArithmeticFunction ℝ := ArithmeticFunction.zeta
  let F : ArithmeticFunction ℝ :=
    ⟨fun s => if U < s then ArithmeticFunction.vonMangoldt s else 0, by simp⟩
  have hmz : M * Z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have h : M * (Z * F) = F := by rw [← mul_assoc, hmz, one_mul]
  have hv := congrArg (fun g : ArithmeticFunction ℝ => g m) h
  change (M * (Z * F)) m = F m at hv
  have hz (k : ℕ) : (Z * F) k =
      ∑ s ∈ k.divisors, if U < s then ArithmeticFunction.vonMangoldt s else 0 := by
    change ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * F) k = _
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    rfl
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d s => M d * (Z * F) s)] at hv
  simpa only [hz, M, F, ArithmeticFunction.intCoe_apply, ArithmeticFunction.coe_mk] using hv

theorem relay_vaughan_tail_long_only (m U : ℕ) :
    (if U < m then ArithmeticFunction.vonMangoldt m else 0) -
      (∑ d ∈ m.divisors, if d ≤ U then
        (ArithmeticFunction.moebius d : ℝ) * (∑ s ∈ (m / d).divisors,
          if U < s then ArithmeticFunction.vonMangoldt s else 0) else 0) =
    (∑ d ∈ m.divisors, if U < d then
      (ArithmeticFunction.moebius d : ℝ) * (∑ s ∈ (m / d).divisors,
        if U < s then ArithmeticFunction.vonMangoldt s else 0) else 0) := by
  rw [← relay_moebius_long_mangoldt m U, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ≤ U
  · simp [hd, not_lt.mpr hd]
  · simp [hd, lt_of_not_ge hd]

theorem relay_vaughan_long_only_zero (m U : ℕ) (hm : m ≤ (U + 1)^2 - 1) :
    (∑ d ∈ m.divisors, if U < d then
      (ArithmeticFunction.moebius d : ℝ) * (∑ s ∈ (m / d).divisors,
        if U < s then ArithmeticFunction.vonMangoldt s else 0) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  by_cases hU : U < d
  · simp only [ite_eq_left hU]
    have hinner :
        (∑ s ∈ (m / d).divisors, if U < s then ArithmeticFunction.vonMangoldt s else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have hds : d * s ∣ m := by
        obtain ⟨q, hq⟩ := (Nat.mem_divisors.mp hs).1
        refine ⟨q, ?_⟩
        simpa only [hq, Nat.mul_assoc] using (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm
      have hns : ¬ U < s := by
        intro hus
        have hprod : (U + 1) * (U + 1) ≤ d * s :=
          Nat.mul_le_mul (by omega) (by omega)
        have hle := hprod.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) hds)
        rw [pow_two] at hm
        have hp : 0 < (U + 1) * (U + 1) := Nat.mul_pos (by omega) (by omega)
        omega
      simp [hns]
    rw [hinner, mul_zero]
  · simp [hU]

#print axioms relay_vaughan_long_only_zero