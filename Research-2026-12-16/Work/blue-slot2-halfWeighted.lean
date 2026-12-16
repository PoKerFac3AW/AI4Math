import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
theorem halfWeighted : (∀ n : ℕ, 3 ≤ n → (∑ q ∈ ((Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2 ∧ 2 * q ≤ n)).filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0), 1 / (q:ℝ)) ≤ (⌊Real.log (n:ℝ) / Real.log 2⌋₊ : ℝ) * (8 / (n:ℝ)^(1/4:ℝ))) → ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (∑ q ∈ (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2 ∧ 2 * q ≤ n), (ArithmeticFunction.vonMangoldt q / (2 * Real.log (n : ℝ) - Real.log (q : ℝ))) * ((∑ p ∈ Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ))) - (∑ q ∈ ((Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2 ∧ 2 * q ≤ n)).filter Nat.Prime, (ArithmeticFunction.vonMangoldt q / (2 * Real.log (n : ℝ) - Real.log (q : ℝ))) * ((∑ p ∈ Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ))) ≤ (1 / 256 : ℝ) * (n:ℝ) := by
  intro hA
  have asym : ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
      ((⌊Real.log (n:ℝ) / Real.log 2⌋₊ : ℝ) * (8 / (n:ℝ)^(1/4:ℝ))) * (9 * (n:ℝ) * Real.log (n:ℝ)) ≤ (1 / 256 : ℝ) * (n:ℝ) := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlim := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/4 by norm_num)).bound
      (show (0:ℝ) < Real.log 2 / 18432 by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlim)
    refine ⟨max 3 N, le_max_left _ _, ?_⟩
    intro n hn
    have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnlog := Real.log_natCast_nonneg n
    have hsmall : Real.log (n:ℝ) ^ 2 ≤ Real.log 2 / 18432 * (n:ℝ) ^ (1/4:ℝ) := by
      have h := hN n ((le_max_right _ _).trans hn)
      rw [Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hpos.le _)] at h
      exact h
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.floor_le (show 0 ≤ Real.log (n:ℝ) / Real.log 2 by positivity))
      (show 0 ≤ 8 / (n:ℝ)^(1/4:ℝ) by positivity))
      (show 0 ≤ 9 * (n:ℝ) * Real.log (n:ℝ) by positivity)) ?_
    have hh : 0 < (n:ℝ)^(1/4:ℝ) := by positivity
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (mul_pos h2 hh)]
    linarith only [mul_le_mul_of_nonneg_left hsmall hpos.le]
  obtain ⟨N,hN,hs⟩ := asym
  refine ⟨N,hN,?_⟩
  intro n hn
  have hn3 := hN.trans hn
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let Q := (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2 ∧ 2 * q ≤ n)
  let I (q : ℕ) := Finset.Ioc (n^2/q) ((n^2+2*n)/q)
  let w (q : ℕ) := ArithmeticFunction.vonMangoldt q / (2 * Real.log (n:ℝ) - Real.log q)
  let F (q : ℕ) := w q * ((∑ t ∈ I q, ArithmeticFunction.vonMangoldt t) - 2 * (n:ℝ) / q)
  let S := ((Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2 ∧ 2 * q ≤ n)).filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0)
  have hsum : ∑ q ∈ S, F q = ∑ q ∈ Q.filter (fun q => ¬ Nat.Prime q), F q := by
    apply Finset.sum_subset
    · intro q hq
      obtain ⟨h,h',_⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨h,h'⟩
    · intro q hq he
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hq
      have hz : ArithmeticFunction.vonMangoldt q = 0 := by
        by_contra hz
        exact he (Finset.mem_filter.mpr ⟨h,h',hz⟩)
      simp [F,w,hz]
  change (∑ q ∈ Q, F q) - (∑ q ∈ Q.filter Nat.Prime, F q) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not Q Nat.Prime F,
      show ∀ a b : ℝ, a + b - a = b by intros; ring, ← hsum]
  have hb := (mul_le_mul_of_nonneg_right (hA n hn3)
    (show 0 ≤ 9 * (n:ℝ) * Real.log n by positivity)).trans (hs n hn)
  rw [Finset.sum_mul] at hb
  refine (Finset.sum_le_sum ?_).trans hb
  intro q hq
  obtain ⟨hq2,hqn⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hq0 : 0 < q := by omega
  have hqlog := Real.log_le_log (x:=(q:ℝ)) (y:=(n:ℝ)) (by positivity) (by exact_mod_cast hqn)
  have hd : 0 < 2 * Real.log (n:ℝ) - Real.log (q:ℝ) := by linarith
  have hw : w q ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    linarith [ArithmeticFunction.vonMangoldt_le_log (n:=q)]
  have hw0 : 0 ≤ w q := div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd.le
  have hc : ((I q).card:ℝ) ≤ 3 * (n:ℝ) / q := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < q)).mpr
    suffices h : (I q).card * q ≤ 3*n by exact_mod_cast h
    dsimp [I]
    rw [Nat.card_Ioc, Nat.sub_mul]
    have hi := Nat.mul_div_le (n^2+2*n) q
    have lo := Nat.lt_mul_div_succ (n^2) hq0
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q] at lo
    rw [Nat.mul_comm q] at hi
    omega
  have hu : ∑ t ∈ I q, ArithmeticFunction.vonMangoldt t ≤ (I q).card • (3 * Real.log (n:ℝ)) := by
    apply Finset.sum_le_card_nsmul
    intro t ht
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp ht
    have h0 : 0 < t := lt_of_le_of_lt (Nat.zero_le _) hl
    have hsize : t ≤ n^3 := by
      refine hu.trans ((Nat.div_le_self _ _).trans ?_)
      nlinarith [Nat.mul_le_mul_right (n^2) hn3, Nat.mul_le_mul_right n hn3]
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    have hh := Real.log_le_log (x := (t:ℝ)) (y := (n:ℝ)^3) (by positivity) (by exact_mod_cast hsize)
    rw [Real.log_pow] at hh
    simpa using hh
  rw [nsmul_eq_mul] at hu
  calc
    F q ≤ w q * ((I q).card * (3 * Real.log (n:ℝ))) :=
      mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans hu) hw0
    _ ≤ (I q).card * (3 * Real.log (n:ℝ)) := mul_le_of_le_one_left (by positivity) hw
    _ ≤ (3 * (n:ℝ) / q) * (3 * Real.log (n:ℝ)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring
#print axioms halfWeighted
theorem halfGlue (richert_half_recip_power_telescope : ∀ n : ℕ, 3 ≤ n → (∑ q ∈ ((Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2 ∧ 2 * q ≤ n)).filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0), 1 / (q:ℝ)) ≤ (⌊Real.log (n:ℝ) / Real.log 2⌋₊ : ℝ) * (8 / (n:ℝ)^(1/4:ℝ)))
    (richert_half_outer_power_tail : (∀ n : ℕ, 3 ≤ n → (∑ q ∈ ((Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2 ∧ 2 * q ≤ n)).filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0), 1 / (q:ℝ)) ≤ (⌊Real.log (n:ℝ) / Real.log 2⌋₊ : ℝ) * (8 / (n:ℝ)^(1/4:ℝ))) → ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (∑ q ∈ (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2 ∧ 2 * q ≤ n), (ArithmeticFunction.vonMangoldt q / (2 * Real.log (n : ℝ) - Real.log (q : ℝ))) * ((∑ p ∈ Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ))) - (∑ q ∈ ((Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2 ∧ 2 * q ≤ n)).filter Nat.Prime, (ArithmeticFunction.vonMangoldt q / (2 * Real.log (n : ℝ) - Real.log (q : ℝ))) * ((∑ p ∈ Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ))) ≤ (1 / 256 : ℝ) * (n:ℝ))
    (richert_half_outer_prime_average : ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∑ q ∈ ((Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2 ∧ 2 * q ≤ n)).filter Nat.Prime, (ArithmeticFunction.vonMangoldt q / (2 * Real.log (n : ℝ) - Real.log (q : ℝ))) * ((∑ p ∈ Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ)) ≤ (1 / 256 : ℝ) * (n:ℝ)) : ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∑ q ∈ (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2 ∧ 2 * q ≤ n), (ArithmeticFunction.vonMangoldt q / (2 * Real.log (n : ℝ) - Real.log (q : ℝ))) * ((∑ p ∈ Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), ArithmeticFunction.vonMangoldt p) - 2 * (n : ℝ) / (q : ℝ)) ≤ (1 / 128 : ℝ) * (n : ℝ) := by
  obtain ⟨N, hN, h⟩ := richert_half_outer_power_tail richert_half_recip_power_telescope
  obtain ⟨M, _, g⟩ := richert_half_outer_prime_average
  refine ⟨max N M, hN.trans (le_max_left _ _), ?_⟩
  intro n hn
  have ht := h n ((le_max_left N M).trans hn)
  have hp := g n ((le_max_right N M).trans hn)
  linarith only [ht, hp]
#print axioms halfGlue
