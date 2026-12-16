import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
theorem richert_large_weighted_power_tail : (∀ n : ℕ, 3 ≤ n → (∑ q ∈ (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2), ((Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter (fun t => ¬ Nat.Prime t ∧ ArithmeticFunction.vonMangoldt t ≠ 0)).card) ≤ ⌊3 * (n:ℝ) ^ (3/4:ℝ)⌋₊ * ⌊3 * Real.log (n:ℝ) / Real.log 2⌋₊ * 2) → ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (∑ q ∈ (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2), (ArithmeticFunction.vonMangoldt q / (2 * Real.log (n : ℝ) - Real.log (q : ℝ))) * ((∑ p ∈ Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ))) - (∑ q ∈ (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2), (ArithmeticFunction.vonMangoldt q / (2 * Real.log (n : ℝ) - Real.log (q : ℝ))) * ((∑ p ∈ (Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime, ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ))) ≤ (1 / 128 : ℝ) * (n:ℝ) := by
  intro hA
  have asym : ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
      ((⌊3 * (n:ℝ) ^ (3/4:ℝ)⌋₊ * ⌊3 * Real.log (n:ℝ) / Real.log 2⌋₊ * 2 : ℕ) : ℝ) *
      (3 * Real.log (n:ℝ)) ≤ (1 / 128 : ℝ) * (n:ℝ) := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlim := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/4 by norm_num)).bound
      (show (0:ℝ) < Real.log 2 / 6912 by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlim)
    refine ⟨max 3 N, le_max_left _ _, ?_⟩
    intro n hn
    have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnlog := Real.log_natCast_nonneg n
    have hsmall : Real.log (n:ℝ) ^ 2 ≤ Real.log 2 / 6912 * (n:ℝ) ^ (1/4:ℝ) := by
      have h := hN n ((le_max_right _ _).trans hn)
      rw [Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hpos.le _)] at h
      exact h
    have hpow : (n:ℝ) ^ (3/4:ℝ) * (n:ℝ) ^ (1/4:ℝ) = n := by
      rw [← Real.rpow_add hpos, show (3/4:ℝ)+1/4 = 1 by norm_num, Real.rpow_one]
    have haux := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hpos.le (3/4:ℝ))
    rw [mul_left_comm _ (Real.log 2 / 6912), hpow] at haux
    push_cast
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
       (mul_le_mul (Nat.floor_le (show 0 ≤ 3 * (n:ℝ) ^ (3/4:ℝ) by positivity))
         (Nat.floor_le (show 0 ≤ 3 * Real.log (n:ℝ) / Real.log 2 by positivity))
         (Nat.cast_nonneg _) (by positivity)) (by norm_num)) (by positivity)) ?_
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ h2]
    linarith only [haux]
  obtain ⟨N, hN, hs⟩ := asym
  refine ⟨N, hN, ?_⟩
  intro n hn
  have hn3 := hN.trans hn
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let Q := (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2)
  let I (q : ℕ) := Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)
  let S (q : ℕ) := ((Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter (fun t => ¬ Nat.Prime t ∧ ArithmeticFunction.vonMangoldt t ≠ 0))
  let L := 3 * Real.log (n:ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hb : (∑ q ∈ Q, ((S q).card:ℝ) * L) ≤ (1 / 128 : ℝ) * (n:ℝ) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hA n hn3)) hL).trans (hs n hn)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum ?_).trans hb
  intro q hq
  obtain ⟨hq2, hqn⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  have hq0 : 0 < q := by omega
  have hqlog := Real.log_le_log (x:=(q:ℝ)) (y:=(n:ℝ)) (by positivity) (by exact_mod_cast hqn)
  have hw : ArithmeticFunction.vonMangoldt q / (2 * Real.log (n:ℝ) - Real.log (q:ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < 2 * Real.log (n:ℝ) - Real.log (q:ℝ))).mpr
    linarith [ArithmeticFunction.vonMangoldt_le_log (n:=q)]
  have hsum : (∑ t ∈ S q, ArithmeticFunction.vonMangoldt t) =
      ∑ t ∈ (I q).filter (fun t => ¬ t.Prime), ArithmeticFunction.vonMangoldt t := by
    apply Finset.sum_subset
    · intro t ht
      obtain ⟨h, h', _⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨h,h'⟩
    · intro t ht ht'
      obtain ⟨h, h'⟩ := Finset.mem_filter.mp ht
      by_contra he
      exact ht' (Finset.mem_filter.mpr ⟨h,h',he⟩)
  rw [← mul_sub, sub_sub_sub_cancel_right, ← Finset.sum_filter_add_sum_filter_not
      (I q) Nat.Prime ArithmeticFunction.vonMangoldt,
      show ∀ a b : ℝ, a + b - a = b by intros; ring, ← hsum]
  refine (mul_le_of_le_one_left (Finset.sum_nonneg fun t _ =>
    ArithmeticFunction.vonMangoldt_nonneg) hw).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro t ht
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1
  have h0 : 0 < t := lt_of_le_of_lt (Nat.zero_le _) hl
  have hs' : t ≤ n^3 := by
    refine hu.trans ((Nat.div_le_self _ _).trans ?_)
    nlinarith [Nat.mul_le_mul_right (n^2) hn3, Nat.mul_le_mul_right n hn3]
  refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
  have hh := Real.log_le_log (x := (t:ℝ)) (y := (n:ℝ)^3) (by positivity) (by exact_mod_cast hs')
  rw [Real.log_pow] at hh
  simpa [L] using hh
#print axioms richert_large_weighted_power_tail
