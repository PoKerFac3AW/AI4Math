import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset

private noncomputable def invTot (p : ℕ) : ℝ := p / ((p : ℝ) - 1)
private noncomputable def oddGain (p : ℕ) : ℝ := 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)
private noncomputable def root4 (p : ℕ) : ℝ := (p : ℝ) ^ (1/4 : ℝ)

private noncomputable def smallWeight : ℕ → ℝ
  | 3 => 456/100
  | 5 => 251/100
  | 7 => 192/100
  | 11 => 145/100
  | 13 => 134/100
  | 17 => 118/100
  | 19 => 113/100
  | 23 => 105/100
  | _ => 1

private def smallOddPrimes : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23}

private lemma smallWeight_one_of_notMem {p : ℕ} (hp : p ∉ smallOddPrimes) :
    smallWeight p = 1 := by
  by_cases h : p ≤ 23
  · interval_cases p <;> norm_num [smallWeight, smallOddPrimes] at *
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, p = k + 24 := ⟨p - 24, by omega⟩
    subst p
    rfl

private lemma smallWeight_ge_one (p : ℕ) : 1 ≤ smallWeight p := by
  by_cases hp : p ∈ smallOddPrimes
  · simp only [smallOddPrimes, mem_insert, mem_singleton] at hp
    rcases hp with h | h | h | h | h | h | h | h <;> subst p <;> norm_num [smallWeight]
  · simp [smallWeight_one_of_notMem hp]

private lemma quartic_test {a b : ℝ} {p : ℕ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : (a / b)^4 ≤ (p : ℝ)) : a ≤ b * root4 p := by
  rw [mul_comm b]
  apply (div_le_iff₀ hb).mp
  have hq := Real.rpow_le_rpow (pow_nonneg (div_nonneg ha hb.le) 4) h (by norm_num : 0 ≤ (1/4 : ℝ))
  rw [show (((a / b) ^ 4) ^ (1/4 : ℝ)) = a / b by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast (div_nonneg ha hb.le) (show (4 : ℕ) ≠ 0 by decide)] at hq
  exact hq

private lemma invTot_nonneg {p : ℕ} (hp : Nat.Prime p) : 0 ≤ invTot p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.le)

private lemma oddGain_nonneg {p : ℕ} (hp : Nat.Prime p) : 0 ≤ oddGain p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact div_nonneg (by positivity) (sub_nonneg.mpr h.le)

private lemma oddGain_local {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    invTot p * oddGain p ≤ smallWeight p * root4 p := by
  by_cases h27 : 27 ≤ p
  · have hp27 : (27 : ℝ) ≤ p := by exact_mod_cast h27
    have hd : 0 < (p : ℝ) - 1 := by linarith
    have ha : invTot p ≤ 27 / 26 := by
      unfold invTot
      rw [div_le_iff₀ hd]
      linarith
    have hb : oddGain p ≤ 28 / 13 := by
      unfold oddGain
      rw [div_le_iff₀ hd]
      linarith
    have hc : (27 / 26 : ℝ) * (28 / 13) ≤ root4 p := by
      have h := quartic_test (b := 1) (p := 27)
        (a := (27 / 26) * (28 / 13)) (by norm_num) (by norm_num) (by norm_num)
      have hr : root4 27 ≤ root4 p := Real.rpow_le_rpow (by norm_num) hp27 (by norm_num)
      exact (by simpa only [one_mul] using h : _ ≤ root4 27) |>.trans hr
    have hs : p ∉ smallOddPrimes := by
      simp only [smallOddPrimes, mem_insert, mem_singleton]
      omega
    rw [smallWeight_one_of_notMem hs, one_mul]
    exact (mul_le_mul ha hb (oddGain_nonneg hp) (by norm_num)).trans hc
  · interval_cases p <;>
      first
      | exact False.elim ((by decide : ¬Nat.Prime _) hp)
      | apply quartic_test <;> norm_num [invTot, oddGain, smallWeight]

private lemma invTot_local {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    invTot p ≤ (if p = 3 then 2 else 1) * root4 p := by
  by_cases h3 : p = 3
  · subst p
    apply quartic_test
    all_goals norm_num [invTot]
  · have hp5 : (5 : ℝ) ≤ p := by
      exact_mod_cast (show 5 ≤ p by
        have h4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
        omega)
    have hi : invTot p ≤ (5 : ℝ) / 4 := by
      unfold invTot
      rw [div_le_iff₀ (by linarith : 0 < (p : ℝ) - 1)]
      linarith
    have hr : (5 : ℝ) / 4 ≤ root4 5 := by
      have h := quartic_test (p := 5) (b := 1) (a := 5/4) (by norm_num) (by norm_num) (by norm_num)
      simpa only [one_mul] using h
    rw [ite_eq_right h3, one_mul]
    exact hi.trans (hr.trans (Real.rpow_le_rpow (by norm_num) hp5 (by norm_num)))

private lemma smallWeight_prod (s : Finset ℕ) : (∏ p ∈ s, smallWeight p) ≤ 60 := by
  have he : (∏ p ∈ s, smallWeight p) = ∏ p ∈ s.filter (· ∈ smallOddPrimes), smallWeight p := by
    rw [prod_filter]
    apply prod_congr rfl
    intro p _
    by_cases hp : p ∈ smallOddPrimes <;> simp [hp, smallWeight_one_of_notMem]
  rw [he]
  calc
    _ ≤ ∏ p ∈ smallOddPrimes, smallWeight p :=
      prod_le_prod_of_subset_of_one_le₀ (fun p hp => (mem_filter.mp hp).2)
        (fun p _ => le_trans zero_le_one (smallWeight_ge_one p))
        (fun p _ _ => smallWeight_ge_one p)
    _ ≤ 60 := by norm_num [smallOddPrimes, smallWeight]

private lemma root_prod_le (N : ℕ) (hN : N ≠ 0) (s : Finset ℕ) (hs : s ⊆ N.primeFactors) :
    (∏ p ∈ s, root4 p) ≤ root4 N := by
  have hx : (∏ p ∈ s, root4 p) = ((∏ p ∈ s, (p : ℝ)) ^ (1/4 : ℝ)) := by
    clear hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp h =>
      rw [prod_insert hp, prod_insert hp, h, root4, Real.mul_rpow] <;> positivity
  have hdiv : (∏ p ∈ s, p) ∣ N :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd N)
  rw [hx, ← Nat.cast_prod]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdiv)
    (by norm_num)

private lemma invTotient_split (N : ℕ) (hN : 0 < N) :
    (N : ℝ) / (N.totient : ℝ) =
      (if 2 ∈ N.primeFactors then 2 else 1) *
        ∏ p ∈ N.primeFactors.filter (2 < ·), invTot p := by
  have hphi : (N.totient : ℝ) = (N : ℝ) *
      ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors N)
    simpa using h
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have haux : ((N : ℝ) / (N.totient : ℝ)) = ∏ p ∈ N.primeFactors, invTot p := by
    rw [hphi, div_mul_eq_div_div, div_self hNR, one_div, ← prod_inv_distrib]
    apply prod_congr rfl
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hpr : (p : ℝ) ≠ 0 := by linarith
    have hd : (p : ℝ) - 1 ≠ 0 := by linarith
    unfold invTot
    have he : (1 : ℝ) - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p := by
      field_simp [hpr]
    rw [he, inv_div]
  rw [haux]
  calc
    _ = ∏ p ∈ N.primeFactors,
          (if p = 2 then (2 : ℝ) else 1) * (if 2 < p then invTot p else 1) := by
      apply prod_congr rfl
      intro p hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      by_cases h : p = 2
      · subst p
        norm_num [invTot]
      · simp [h, show 2 < p by omega]
    _ = _ := by rw [prod_mul_distrib, prod_ite_eq', ← prod_filter]


theorem Conjectures.Goldbach.AlpogeRouteParityDirichletNormalizedL1 : (∀ N : ℕ, 2 ≤ N →
  ((N : ℝ)/(N.totient : ℝ)) * (18 + (if 4 ∣ N then 72 else 18) *
        ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          2*((p : ℝ)+1)/((p : ℝ)-1)) ≤ 9000 * (N : ℝ)^(1/4 : ℝ)) := by
  intro N hN
  classical
  let s := N.primeFactors.filter (2 < ·)
  let t : ℝ := if 2 ∈ N.primeFactors then 2 else 1
  have ht : 0 ≤ t := by dsimp only [t]; split_ifs <;> norm_num
  have ht2 : t ≤ 2 := by dsimp only [t]; split_ifs <;> norm_num
  have hodd (p : ℕ) (hp : p ∈ s) : Nat.Prime p ∧ 2 < p :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have hR : (∏ p ∈ s, root4 p) ≤ root4 N :=
    root_prod_le N (by omega) s (filter_subset _ _)
  have hrootN : 0 ≤ root4 N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have htot : (N : ℝ) / (N.totient : ℝ) = t * ∏ p ∈ s, invTot p :=
    invTotient_split N (by omega)
  have hi : 0 ≤ ∏ p ∈ s, invTot p :=
    prod_nonneg fun p hp => invTot_nonneg (hodd p hp).1
  have hG : 0 ≤ ∏ p ∈ s, oddGain p :=
    prod_nonneg fun p hp => oddGain_nonneg (hodd p hp).1
  have hfirst : (∏ p ∈ s, invTot p) ≤ 2 * root4 N := calc
    _ ≤ ∏ p ∈ s, (if p = 3 then (2 : ℝ) else 1) * root4 p :=
      prod_le_prod₀ (fun p hp => invTot_nonneg (hodd p hp).1) (fun p hp =>
        invTot_local (hodd p hp).1 (hodd p hp).2)
    _ = (if 3 ∈ s then 2 else 1) * ∏ p ∈ s, root4 p := by rw [prod_mul_distrib, prod_ite_eq']
    _ ≤ 2 * root4 N := mul_le_mul (by split_ifs <;> norm_num) hR
      (prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
  have hsecond : (∏ p ∈ s, invTot p * oddGain p) ≤ 60 * root4 N := calc
    _ ≤ ∏ p ∈ s, smallWeight p * root4 p :=
      prod_le_prod₀ (fun p hp => mul_nonneg (invTot_nonneg (hodd p hp).1)
        (oddGain_nonneg (hodd p hp).1)) (fun p hp => oddGain_local (hodd p hp).1 (hodd p hp).2)
    _ = (∏ p ∈ s, smallWeight p) * (∏ p ∈ s, root4 p) := prod_mul_distrib
    _ ≤ 60 * root4 N := mul_le_mul (smallWeight_prod s) hR
      (prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
  have hb0 : 0 ≤ (if 4 ∣ N then 72 else 18 : ℝ) := by split_ifs <;> norm_num
  have hb : (if 4 ∣ N then 72 else 18 : ℝ) ≤ 72 := by split_ifs <;> norm_num
  change ((N : ℝ) / (N.totient : ℝ)) * (18 + (if 4 ∣ N then 72 else 18) *
    ∏ p ∈ s, oddGain p) ≤ 9000 * root4 N
  rw [htot]
  calc
    _ = 18 * (t * ∏ p ∈ s, invTot p) +
        (if 4 ∣ N then 72 else 18) * (t * ∏ p ∈ s, invTot p * oddGain p) := by
      rw [prod_mul_distrib]
      ring
    _ ≤ 18 * (2 * (2 * root4 N)) + 72 * (2 * (60 * root4 N)) := by
      have hleft := mul_le_mul_of_nonneg_left
        (mul_le_mul ht2 hfirst hi (by norm_num)) (show 0 ≤ (18 : ℝ) by norm_num)
      have hIG : 0 ≤ ∏ p ∈ s, invTot p * oddGain p := by
        rw [prod_mul_distrib]
        exact mul_nonneg hi hG
      have hright := mul_le_mul hb (mul_le_mul ht2 hsecond hIG (by norm_num))
        (mul_nonneg ht hIG) (by norm_num)
      linarith only [hleft, hright]
    _ ≤ _ := by linarith

#print axioms Conjectures.Goldbach.AlpogeRouteParityDirichletNormalizedL1
