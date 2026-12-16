/-
Task ID: L-twin-primes-red-b-signed-tail-from-five-factors
Node ID: tp5_vaughan_rewritten_lower
Allowed Imports: Mathlib
Source & Verification Notes:
- Reuses the 5 local-Lean-verified pointwise lemmas from inbox.md (epoch 26).
- Proves the complete global zero-contribution drop (`m a < (U + 1)^2`) and the exact
  signed Type-II bilinear rearrangement over `(d, s)` with `d > U`, `s > U`, `d * s ∣ m a`,
  preserving the Möbius sign `μ(d)` and von Mangoldt weight `Λ(s)`.
- See companion `L-twin-primes-red-b-signed-tail-from-five-factors__tp5_vaughan_rewritten_lower.gap.md`
  for the remaining analytic lower bound gap.
-/
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
set_option warningAsError true

open scoped BigOperators

section
namespace ProofMesh.Node_tp5_vaughan_rewritten_lower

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

theorem relay_vaughan_long_only_zero (m U : ℕ) (hm : m ≤ (U + 1) ^ 2 - 1) :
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

/-! ### New Global Zero-Contribution Filtering & Bilinear Rearrangement (Cloud Gemini Relay) -/

/-- Exact global drop of all `a ∈ B` with `m a < (U + 1)^2` and rewrite to the long convolution. -/
theorem relay_tp5_global_long_filter (B : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ)
    (m : ℕ × ℕ → ℕ) (U : ℕ) :
    (∑ a ∈ B, w a *
      ((if U < m a then ArithmeticFunction.vonMangoldt (m a) else 0) -
        (∑ d ∈ (m a).divisors, if d ≤ U then
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((m a / d : ℕ) : ℝ) else 0) +
        (∑ d ∈ (m a).divisors, if d ≤ U then
          (ArithmeticFunction.moebius d : ℝ) * (∑ s ∈ (m a / d).divisors,
            if s ≤ U then ArithmeticFunction.vonMangoldt s else 0) else 0))) =
    ∑ a ∈ B.filter (fun a => (U + 1) ^ 2 ≤ m a), w a *
      (∑ d ∈ (m a).divisors, if U < d then
        (ArithmeticFunction.moebius d : ℝ) * (∑ s ∈ (m a / d).divisors,
          if U < s then ArithmeticFunction.vonMangoldt s else 0) else 0) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  rw [relay_vaughan_tail_rewrite, relay_vaughan_tail_long_only]
  by_cases hm : (U + 1) ^ 2 ≤ m a
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have hlt : m a ≤ (U + 1) ^ 2 - 1 := by
      have hp : 1 ≤ (U + 1) ^ 2 := by nlinarith
      omega
    rw [relay_vaughan_long_only_zero (m a) U hlt, mul_zero]

/-- Pointwise rewrite of the long divisor sum into a fixed box `(d, s)` with `d * s ∣ m`. -/
theorem relay_tp5_pointwise_ds_box (m U M : ℕ) (hm_lo : (U + 1) ^ 2 ≤ m) (hm_hi : m ≤ M) :
    (∑ d ∈ m.divisors, if U < d then
      (ArithmeticFunction.moebius d : ℝ) * (∑ s ∈ (m / d).divisors,
        if U < s then ArithmeticFunction.vonMangoldt s else 0) else 0) =
    ∑ d ∈ Finset.Ioc U (M / (U + 1)),
      (ArithmeticFunction.moebius d : ℝ) *
      ∑ s ∈ Finset.Ioc U (M / d),
        if d * s ∣ m then ArithmeticFunction.vonMangoldt s else 0 := by
  have hm_pos : 0 < m := (pow_pos (Nat.succ_pos U) 2).trans_le hm_lo
  have hinner_eq (d : ℕ) (hd_gt : U < d) (hd_div : d ∣ m) :
      (∑ s ∈ (m / d).divisors, if U < s then ArithmeticFunction.vonMangoldt s else 0) =
      ∑ s ∈ Finset.Ioc U (M / d), if d * s ∣ m then ArithmeticFunction.vonMangoldt s else 0 := by
    have hsub : ((m / d).divisors.filter (fun s => U < s)) =
        (Finset.Ioc U (M / d)).filter (fun s => d * s ∣ m) := by
      ext s
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hs_div, _⟩, hs_gt⟩
        have hds : d * s ∣ m := by
          obtain ⟨q, hq⟩ := hs_div
          refine ⟨q, ?_⟩
          simpa only [hq, Nat.mul_assoc] using (Nat.mul_div_cancel' hd_div).symm
        have hs_le : s ≤ M / d := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
          rw [Nat.mul_comm]
          exact (Nat.le_of_dvd hm_pos hds).trans hm_hi
        exact ⟨⟨hs_gt, hs_le⟩, hds⟩
      · rintro ⟨⟨hs_gt, _⟩, hds⟩
        have hs_div : s ∣ m / d := by
          obtain ⟨q, hq⟩ := hds
          refine ⟨q, ?_⟩
          have hd_pos : 0 < d := by omega
          calc
            m / d = (d * (s * q)) / d := by rw [hq, Nat.mul_assoc]
            _ = s * q := Nat.mul_div_right _ hd_pos
        have hmd_ne : m / d ≠ 0 := by
          have hd_le : d ≤ m := Nat.le_of_dvd hm_pos hd_div
          exact (Nat.div_pos hd_le (by omega)).ne'
        exact ⟨⟨hs_div, hmd_ne⟩, hs_gt⟩
    rw [← Finset.sum_filter, hsub, Finset.sum_filter]
  have hzero_not_div (d : ℕ) (hd_gt : U < d) (hd_ndiv : ¬ d ∣ m) :
      (∑ s ∈ Finset.Ioc U (M / d), if d * s ∣ m then ArithmeticFunction.vonMangoldt s else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    have hnds : ¬ d * s ∣ m := fun h => hd_ndiv (dvd_of_mul_right_dvd h)
    simp [hnds]
  have hzero_large_d (d : ℕ) (hd_gt : U < d) (hd_big : M / (U + 1) < d) (hd_div : d ∣ m) :
      (∑ s ∈ (m / d).divisors, if U < s then ArithmeticFunction.vonMangoldt s else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have hns : ¬ U < s := by
      intro hs_gt
      have hds : d * s ∣ m := by
        obtain ⟨q, hq⟩ := (Nat.mem_divisors.mp hs).1
        refine ⟨q, ?_⟩
        simpa only [hq, Nat.mul_assoc] using (Nat.mul_div_cancel' hd_div).symm
      have hle : d * (U + 1) ≤ M :=
        (Nat.mul_le_mul_left d hs_gt).trans ((Nat.le_of_dvd hm_pos hds).trans hm_hi)
      have hle_div : d ≤ M / (U + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hle
      omega
    simp [hns]
  calc
    (∑ d ∈ m.divisors, if U < d then
        (ArithmeticFunction.moebius d : ℝ) * (∑ s ∈ (m / d).divisors,
          if U < s then ArithmeticFunction.vonMangoldt s else 0) else 0)
        = ∑ d ∈ m.divisors.filter (fun d => U < d ∧ d ≤ M / (U + 1)),
            (ArithmeticFunction.moebius d : ℝ) * (∑ s ∈ (m / d).divisors,
              if U < s then ArithmeticFunction.vonMangoldt s else 0) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro d hd
          by_cases h1 : U < d
          · by_cases h2 : d ≤ M / (U + 1)
            · simp [h1, h2]
            · simp only [h1, h2, and_false, ↓reduceIte]
              rw [hzero_large_d d h1 (by omega) (Nat.mem_divisors.mp hd).1, mul_zero]
          · simp [h1]
    _ = ∑ d ∈ (Finset.Ioc U (M / (U + 1))).filter (fun d => d ∣ m),
          (ArithmeticFunction.moebius d : ℝ) *
          ∑ s ∈ Finset.Ioc U (M / d),
            if d * s ∣ m then ArithmeticFunction.vonMangoldt s else 0 := by
          have hdom : m.divisors.filter (fun d => U < d ∧ d ≤ M / (U + 1)) =
              (Finset.Ioc U (M / (U + 1))).filter (fun d => d ∣ m) := by
            ext d
            simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
            constructor
            · rintro ⟨⟨hd_div, _⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, hd_div⟩
            · rintro ⟨⟨h1, h2⟩, hd_div⟩; exact ⟨⟨hd_div, hm_pos.ne'⟩, h1, h2⟩
          rw [hdom]
          apply Finset.sum_congr rfl
          intro d hd
          obtain ⟨hd_ioc, hd_div⟩ := Finset.mem_filter.mp hd
          rw [hinner_eq d (Finset.mem_Ioc.mp hd_ioc).1 hd_div]
    _ = ∑ d ∈ Finset.Ioc U (M / (U + 1)),
          (ArithmeticFunction.moebius d : ℝ) *
          ∑ s ∈ Finset.Ioc U (M / d),
            if d * s ∣ m then ArithmeticFunction.vonMangoldt s else 0 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro d hd
          by_cases hd_div : d ∣ m
          · simp [hd_div]
          · simp only [hd_div, ↓reduceIte]
            rw [hzero_not_div d (Finset.mem_Ioc.mp hd).1 hd_div, mul_zero]

/-- Exact global Type-II signed bilinear rearrangement over `(d, s)` with `d * s ∣ m a`. -/
theorem relay_tp5_global_ds_bilinear (B : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ)
    (m : ℕ × ℕ → ℕ) (U M : ℕ) (hM : ∀ a ∈ B, m a ≤ M) :
    (∑ a ∈ B, w a *
      ((if U < m a then ArithmeticFunction.vonMangoldt (m a) else 0) -
        (∑ d ∈ (m a).divisors, if d ≤ U then
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((m a / d : ℕ) : ℝ) else 0) +
        (∑ d ∈ (m a).divisors, if d ≤ U then
          (ArithmeticFunction.moebius d : ℝ) * (∑ s ∈ (m a / d).divisors,
            if s ≤ U then ArithmeticFunction.vonMangoldt s else 0) else 0))) =
    ∑ d ∈ Finset.Ioc U (M / (U + 1)),
      (ArithmeticFunction.moebius d : ℝ) *
      ∑ s ∈ Finset.Ioc U (M / d),
        ArithmeticFunction.vonMangoldt s *
        ∑ a ∈ (B.filter (fun a => (U + 1) ^ 2 ≤ m a)).filter (fun a => d * s ∣ m a), w a := by
  let B_long := B.filter (fun a => (U + 1) ^ 2 ≤ m a)
  rw [relay_tp5_global_long_filter]
  have h1 :
      (∑ a ∈ B_long, w a *
        (∑ d ∈ (m a).divisors, if U < d then
          (ArithmeticFunction.moebius d : ℝ) * (∑ s ∈ (m a / d).divisors,
            if U < s then ArithmeticFunction.vonMangoldt s else 0) else 0)) =
      ∑ a ∈ B_long, ∑ d ∈ Finset.Ioc U (M / (U + 1)),
        (ArithmeticFunction.moebius d : ℝ) *
        ∑ s ∈ Finset.Ioc U (M / d),
          (if d * s ∣ m a then ArithmeticFunction.vonMangoldt s * w a else 0) := by
    apply Finset.sum_congr rfl
    intro a ha
    have haB : a ∈ B := (Finset.mem_filter.mp ha).1
    have hlo : (U + 1) ^ 2 ≤ m a := (Finset.mem_filter.mp ha).2
    rw [relay_tp5_pointwise_ds_box (m a) U M hlo (hM a haB), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> ring
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  exact (Finset.sum_filter (s := B_long) (fun a => d * s ∣ m a)
    (fun a => ArithmeticFunction.vonMangoldt s * w a)).symm

end ProofMesh.Node_tp5_vaughan_rewritten_lower
end

#print axioms ProofMesh.Node_tp5_vaughan_rewritten_lower.relay_tp5_global_ds_bilinear
