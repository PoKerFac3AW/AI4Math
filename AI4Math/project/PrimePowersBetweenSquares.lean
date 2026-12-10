import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PrimePowersBetweenSquares

noncomputable def properPowers (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter fun m =>
    ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = m

theorem square_in_interval {n p : ℕ} (hlo : n ^ 2 < p ^ 2)
    (hhi : p ^ 2 ≤ (n + 1) ^ 2) : p = n + 1 := by
  have hleft : n < p := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) hlo
  have hright : p ≤ n + 1 := by
    by_contra! h
    exact (not_lt_of_ge hhi) (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
  omega

theorem card_properPowers_le (n B : ℕ) (hB : (n + 1) ^ 2 < (B + 1) ^ 3) :
    (properPowers n).card ≤ 1 + (B + 1) * (Nat.log 2 ((n + 1) ^ 2) + 1) := by
  classical
  let pairs := Finset.range (B + 1) ×ˢ Finset.range (Nat.log 2 ((n + 1) ^ 2) + 1)
  let higher := pairs.image fun pk : ℕ × ℕ => pk.1 ^ pk.2
  have hsubset : properPowers n ⊆ {(n + 1) ^ 2} ∪ higher := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hwindow, p, k, hp, hk, rfl⟩
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hwindow
    by_cases htwo : k = 2
    · subst k
      have h := square_in_interval hlo hhi
      rw [h]
      exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · have hk3 : 3 ≤ k := by omega
      have hpB : p ≤ B := by
        by_contra! hh
        have h₁ : (B + 1) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have h₂ : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk3
        exact (not_lt_of_ge (h₁.trans (h₂.trans hhi))) hB
      have hklog : k ≤ Nat.log 2 ((n + 1) ^ 2) :=
        Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le k).trans hhi)
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨⟨p, k⟩, Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩
  calc
    (properPowers n).card ≤ ({(n + 1) ^ 2} ∪ higher).card := Finset.card_le_card hsubset
    _ ≤ ({(n + 1) ^ 2} : Finset ℕ).card + higher.card := Finset.card_union_le _ _
    _ ≤ 1 + pairs.card := by
      rw [Finset.card_singleton]
      exact Nat.add_le_add_left (Finset.card_image_le (s := pairs) (f := fun pk => pk.1 ^ pk.2)) 1
    _ = _ := by simp [pairs]

open ArithmeticFunction

theorem vonMangoldt_error_le (n B : ℕ) (hB : (n + 1) ^ 2 < (B + 1) ^ 3) :
    let window := Finset.Ioc (n ^ 2) ((n + 1) ^ 2)
    (∑ m ∈ window, vonMangoldt m) - (∑ p ∈ window.filter Nat.Prime, Real.log p) ≤
      ((1 + (B + 1) * (Nat.log 2 ((n + 1) ^ 2) + 1) : ℕ) : ℝ) *
        Real.log (((n + 1) ^ 2 : ℕ) : ℝ) := by
  classical
  dsimp only
  let window := Finset.Ioc (n ^ 2) ((n + 1) ^ 2)
  let proper := fun m : ℕ => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = m
  have hpoint (m : ℕ) : vonMangoldt m ≤
      (if m.Prime then Real.log m else 0) + (if proper m then vonMangoldt m else 0) := by
    by_cases hp : m.Prime
    · simp only [hp, ite_true, vonMangoldt_apply_prime hp, le_add_iff_nonneg_right]
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    · by_cases hpow : IsPrimePow m
      · obtain ⟨p, k, hprime, hk, heq⟩ := (isPrimePow_nat_iff m).mp hpow
        have hk2 : 2 ≤ k := by
          by_contra! hsmall
          have h1 : k = 1 := by omega
          subst k
          rw [pow_one] at heq
          exact hp (heq ▸ hprime)
        simp [hp, show proper m from ⟨p, k, hprime, hk2, heq⟩]
      · rw [vonMangoldt_eq_zero_iff.mpr hpow]
        simp [hp]
  have hsum : (∑ m ∈ window, vonMangoldt m) ≤
      (∑ p ∈ window.filter Nat.Prime, Real.log p) + (∑ p ∈ properPowers n, vonMangoldt p) := by
    have h := Finset.sum_le_sum (s := window) (fun m _ => hpoint m)
    rwa [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at h
  have hmass : (∑ p ∈ properPowers n, vonMangoldt p) ≤
      ((properPowers n).card : ℝ) * Real.log (((n + 1) ^ 2 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ properPowers n, Real.log (((n + 1) ^ 2 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpwin := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        have hppos : 0 < p := by omega
        exact vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hppos) (by exact_mod_cast hpwin.2))
      _ = _ := by simp [nsmul_eq_mul]
  have hcount : ((properPowers n).card : ℝ) ≤
      ((1 + (B + 1) * (Nat.log 2 ((n + 1) ^ 2) + 1) : ℕ) : ℝ) := by
    exact_mod_cast card_properPowers_le n B hB
  have hlog : 0 ≤ Real.log (((n + 1) ^ 2 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have hpos : 0 < (n + 1) ^ 2 := pow_pos (by omega) _
    exact_mod_cast hpos
  exact (sub_le_iff_le_add.mpr (by simpa [add_comm] using hsum)).trans
    (hmass.trans (mul_le_mul_of_nonneg_right hcount hlog))

theorem explicit_vonMangoldt_error (n : ℕ) :
    let window := Finset.Ioc (n ^ 2) ((n + 1) ^ 2)
    (∑ m ∈ window, vonMangoldt m) - (∑ p ∈ window.filter Nat.Prime, Real.log p) ≤
      (1 + ((((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) + 2) *
        ((Nat.log 2 ((n + 1) ^ 2) : ℝ) + 1)) * Real.log (((n + 1) ^ 2 : ℕ) : ℝ) := by
  let y : ℝ := ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)
  let B := ⌈y⌉₊
  have hnonneg : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hB : (n + 1) ^ 2 < (B + 1) ^ 3 := by
    have hy : y < (B : ℝ) + 1 := (Nat.le_ceil y).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    have hy3 := pow_lt_pow_left₀ hy hnonneg (by decide : 3 ≠ 0)
    have heq : y ^ 3 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      change (((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = _
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg (n + 1))]
      rw [show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [heq] at hy3
    exact_mod_cast hy3
  have h := vonMangoldt_error_le n B hB
  dsimp only at h ⊢
  refine h.trans ?_
  push_cast
  have hBle : (B : ℝ) + 1 ≤ y + 2 := by
    dsimp [B]
    linarith [Nat.ceil_lt_add_one hnonneg]
  have hlog : 0 ≤ Real.log (((n + 1) ^ 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  push_cast at hlog
  have hBle' : (B : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ (2 / 3 : ℝ) + 2 := by
    simpa [y] using hBle
  apply mul_le_mul_of_nonneg_right _ hlog
  have hk : (0 : ℝ) ≤ (Nat.log 2 ((n + 1) ^ 2) : ℝ) + 1 := by positivity
  linarith only [mul_le_mul_of_nonneg_right hBle' hk]

theorem prime_log_sum_bounds (n : ℕ) (hn : 0 < n) :
    let primes := (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime
    (primes.card : ℝ) * (2 * Real.log n) ≤ (∑ p ∈ primes, Real.log p) ∧
      (∑ p ∈ primes, Real.log p) ≤ (primes.card : ℝ) * (2 * Real.log ((n + 1 : ℕ) : ℝ)) := by
  dsimp only
  let primes := (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime
  have hlow (p : ℕ) (hp : p ∈ primes) : 2 * Real.log n ≤ Real.log p := by
    obtain ⟨hlo, _⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h : Real.log ((n : ℝ) ^ 2) ≤ Real.log p :=
      Real.log_le_log (pow_pos hnpos 2) (by exact_mod_cast hlo.le)
    simpa [Real.log_pow] using h
  have hhigh (p : ℕ) (hp : p ∈ primes) : Real.log p ≤ 2 * Real.log ((n + 1 : ℕ) : ℝ) := by
    obtain ⟨_, hhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp0 := (Finset.mem_filter.mp hp).2.pos
    have h : Real.log p ≤ Real.log ((((n + 1 : ℕ) : ℝ)) ^ 2) :=
      Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hhi)
    simpa [Real.log_pow] using h
  constructor
  · calc
      _ = ∑ _p ∈ primes, 2 * Real.log n := by simp [nsmul_eq_mul, primes]
      _ ≤ _ := Finset.sum_le_sum hlow
  · calc
      _ ≤ ∑ _p ∈ primes, 2 * Real.log ((n + 1 : ℕ) : ℝ) := Finset.sum_le_sum hhigh
      _ = _ := by simp [nsmul_eq_mul, primes]

end PrimePowersBetweenSquares

#print axioms PrimePowersBetweenSquares.card_properPowers_le
#print axioms PrimePowersBetweenSquares.vonMangoldt_error_le
#print axioms PrimePowersBetweenSquares.explicit_vonMangoldt_error
#print axioms PrimePowersBetweenSquares.prime_log_sum_bounds
