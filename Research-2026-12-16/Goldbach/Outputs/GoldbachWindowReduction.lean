import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

open scoped BigOperators

namespace GoldbachWindow

noncomputable def psi (q a n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
    ArithmeticFunction.vonMangoldt k

noncomputable def margin (n : ℕ) : ℝ := 4 * Real.sqrt (n : ℝ) + Real.log (n : ℝ)

theorem psi_monotone (q a : ℕ) : Monotone (psi q a) := by
  intro l r hlr
  unfold psi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hlr))
  · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

private theorem even_mangoldt_sum_le_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ (Finset.range (n + 1)).filter Even, ArithmeticFunction.vonMangoldt k) ≤
      Real.log (n : ℝ) := by
  let S := (Finset.range (n + 1)).filter Even
  let T := S.filter IsPrimePow
  let exponents := Finset.Icc 1 (Nat.log 2 n)
  have repr {k : ℕ} (hk : k ∈ T) : ∃ e ∈ exponents, (2 : ℕ) ^ e = k := by
    obtain ⟨hkS, hkPow⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkRange, hkEven⟩ := Finset.mem_filter.mp hkS
    obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff k).mp hkPow
    have hp2 : 2 = p :=
      (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp hkEven))
    subst p
    exact ⟨e, Finset.mem_Icc.mpr
      ⟨he, Nat.le_log_of_pow_le (by decide) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkRange))⟩,
      rfl⟩
  have hsub : T ⊆ exponents.image (fun e => (2 : ℕ) ^ e) := by
    intro k hk
    obtain ⟨e, he, hEq⟩ := repr hk
    exact Finset.mem_image.mpr ⟨e, he, hEq⟩
  have hcard : T.card ≤ Nat.log 2 n := by
    have h := (Finset.card_le_card hsub).trans Finset.card_image_le
    simpa [exponents, Nat.card_Icc] using h
  change (∑ k ∈ S, ArithmeticFunction.vonMangoldt k) ≤ _
  calc
    _ = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hnot =>
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun hp =>
          hnot (Finset.mem_filter.mpr ⟨hk, hp⟩)))
    _ = ∑ _k ∈ T, Real.log 2 := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      obtain ⟨e, he, rfl⟩ := repr hk
      rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.ne_of_gt (Finset.mem_Icc.mp he).1),
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      norm_num
    _ ≤ (Nat.log 2 n : ℝ) * Real.log 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by norm_num))
    _ = Real.log ((2 : ℝ) ^ Nat.log 2 n) := (Real.log_pow _ _).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (pow_pos (by norm_num) _)
      (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hn))

theorem double_odd_modulus_bound {q a n : ℕ} (hq : Odd q) (ha : Odd a) (hn : 1 ≤ n)
    (bound : |psi q a n - (n : ℝ) / q.totient| ≤ 4 * Real.sqrt n) :
    |psi (2 * q) a n - (n : ℝ) / (2 * q).totient| ≤ margin n := by
  let S := (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q)
  let T := S.filter Even
  have hoddFilter : (Finset.range (n + 1)).filter
      (fun k => Nat.mod k (2 * q) = Nat.mod a (2 * q)) = S.filter (fun k => ¬Even k) := by
    ext k
    have hParity : Nat.ModEq 2 k a ↔ ¬ Even k := by
      change k % 2 = a % 2 ↔ ¬ Even k
      rw [Nat.odd_iff.mp ha, Nat.not_even_iff]
    simp only [S, Finset.mem_filter]
    change (k ∈ Finset.range (n + 1) ∧ Nat.ModEq (2 * q) k a) ↔
      ((k ∈ Finset.range (n + 1) ∧ Nat.ModEq q k a) ∧ ¬ Even k)
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hq.coprime_two_left, hParity]
    tauto
  have hSplit : psi (2 * q) a n + ∑ k ∈ T, ArithmeticFunction.vonMangoldt k = psi q a n := by
    unfold psi
    rw [hoddFilter, add_comm]
    exact Finset.sum_filter_add_sum_filter_not S Even ArithmeticFunction.vonMangoldt
  have hNonneg : 0 ≤ ∑ k ∈ T, ArithmeticFunction.vonMangoldt k :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hLog : (∑ k ∈ T, ArithmeticFunction.vonMangoldt k) ≤ Real.log (n : ℝ) := by
    calc
      _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter Even, ArithmeticFunction.vonMangoldt k := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ _ := even_mangoldt_sum_le_log n hn
  have hPhi : (2 * q).totient = q.totient := by
    rw [Nat.totient_mul hq.coprime_two_left, show Nat.totient 2 = 1 by decide, one_mul]
  rw [hPhi, abs_le]
  rw [abs_le] at bound
  unfold margin
  constructor <;> linarith [bound.1, bound.2]

theorem interval_bound {q a l n r : ℕ} (hl : 1 ≤ l)
    (hln : l ≤ n) (hnr : n ≤ r)
    (lower : (r : ℝ) / q.totient - margin l ≤ psi q a l)
    (upper : psi q a r ≤ (l : ℝ) / q.totient + margin l) :
    |psi q a n - (n : ℝ) / q.totient| ≤ margin n := by
  have hlnReal : (l : ℝ) ≤ n := by exact_mod_cast hln
  have hnrReal : (n : ℝ) ≤ r := by exact_mod_cast hnr
  have hlNat : 0 < l := hl
  have hlPos : (0 : ℝ) < l := by exact_mod_cast hlNat
  have hphi : 0 ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hleft := div_le_div_of_nonneg_right hlnReal hphi
  have hright := div_le_div_of_nonneg_right hnrReal hphi
  have hfleft := psi_monotone q a hln
  have hfright := psi_monotone q a hnr
  have hmargin : margin l ≤ margin n := by
    unfold margin
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlnReal) (by norm_num))
      (Real.log_le_log hlPos hlnReal)
  rw [abs_le]
  constructor <;> linarith

def HasEndpointBounds (q a n : ℕ) : Prop :=
  ∃ l r : ℕ, 1 ≤ l ∧ l ≤ n ∧ n ≤ r ∧
    (r : ℝ) / q.totient - margin l ≤ psi q a l ∧
    psi q a r ≤ (l : ℝ) / q.totient + margin l

def gridPoint (lo hi step i : ℕ) : ℕ := min hi (lo + step * i)

theorem endpoint_bounds_from_grid {q a lo hi step : ℕ} (hLo : 1 ≤ lo) (hStep : 0 < step)
    (enclose : ∀ i ≤ (hi - lo) / step,
      let l := gridPoint lo hi step i
      let r := gridPoint lo hi step (i + 1)
      (r : ℝ) / q.totient - margin l ≤ psi q a l ∧
        psi q a r ≤ (l : ℝ) / q.totient + margin l) :
    ∀ n, lo ≤ n → n ≤ hi → HasEndpointBounds q a n := by
  intro n hnLo hnHi
  let i := (n - lo) / step
  have hIndex : i ≤ (hi - lo) / step := Nat.div_le_div_right (Nat.sub_le_sub_right hnHi lo)
  have hDiv : (n - lo) % step + step * i = n - lo := Nat.mod_add_div _ _
  have hRem : (n - lo) % step < step := Nat.mod_lt _ hStep
  have hLeft : gridPoint lo hi step i ≤ n := by
    unfold gridPoint
    exact (min_le_right _ _).trans (by omega)
  have hRight : n ≤ gridPoint lo hi step (i + 1) := by
    unfold gridPoint
    refine le_min hnHi ?_
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hLeftPos : 1 ≤ gridPoint lo hi step i := by
    unfold gridPoint
    exact le_min (hLo.trans (hnLo.trans hnHi)) (by omega)
  exact ⟨_, _, hLeftPos, hLeft, hRight, enclose i hIndex⟩

def Frozen : Prop :=
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → x2 < x1 →
      x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) →
      (10 : ℕ) ^ (11 : ℕ) < x3 →
      |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤
        (4 : ℝ) * √↑x3 + Real.log ↑x3

theorem frozen_from_endpoint_bounds
    (certificate : ∀ q a n : ℕ, 3 ≤ q → q ≤ 105 → Even q → a < q → a.Coprime q →
      10 ^ 10 ≤ n → n ≤ 10 ^ 12 → 10 ^ 11 < n → HasEndpointBounds q a n) : Frozen := by
  intro q a n hq hq' he ha hc hn hn' hhigh
  obtain ⟨l, r, hl, hln, hnr, lower, upper⟩ := certificate q a n hq hq' he ha hc hn hn' hhigh
  exact interval_bound hl hln hnr lower upper

theorem frozen_from_bmor_core
    (bmor : ∀ q a n : ℕ, 3 ≤ q → q ≤ 104 → Nat.mod q 4 ≠ 2 → a.Coprime q →
      10 ^ 11 < n → n ≤ 10 ^ 12 →
      |psi q a n - (n : ℝ) / q.totient| ≤ (1745 / 1000 : ℝ) * Real.sqrt n) : Frozen := by
  intro q a n hq hqUpper hqEven _ hc _ hnUpper hnLower
  have hnPos : 1 ≤ n := by omega
  have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hnPos
  have weaken : (1745 / 1000 : ℝ) * Real.sqrt n ≤ 4 * Real.sqrt n :=
    mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have hq104 : q ≤ 104 := by
    have := Nat.even_iff.mp hqEven
    omega
  change |psi q a n - (n : ℝ) / q.totient| ≤ margin n
  by_cases hq2 : Nat.mod q 4 = 2
  · change q % 4 = 2 at hq2
    have hDouble : q = 2 * (q / 2) := by omega
    have hHalfOdd : Odd (q / 2) := Nat.odd_iff.mpr (by omega)
    have haOdd : Odd a := by
      have hTwo : 2 ∣ q := ⟨q / 2, hDouble⟩
      exact (hc.coprime_dvd_right hTwo).odd_of_right
    have hHalfDvd : q / 2 ∣ q := ⟨2, hDouble.trans (Nat.mul_comm _ _)⟩
    have hHalfMod : Nat.mod (q / 2) 4 ≠ 2 := by
      change (q / 2) % 4 ≠ 2
      have := Nat.odd_iff.mp hHalfOdd
      omega
    have halfBound := bmor (q / 2) a n (by omega) (by omega) hHalfMod
      (hc.coprime_dvd_right hHalfDvd) hnLower hnUpper
    simpa only [← hDouble] using
      double_odd_modulus_bound hHalfOdd haOdd hnPos (halfBound.trans weaken)
  · exact ((bmor q a n hq hq104 hq2 hc hnLower hnUpper).trans weaken).trans
      (le_add_of_nonneg_right (Real.log_nonneg hnReal))

#print axioms GoldbachWindow.frozen_from_endpoint_bounds
#print axioms GoldbachWindow.frozen_from_bmor_core
#print axioms GoldbachWindow.endpoint_bounds_from_grid
