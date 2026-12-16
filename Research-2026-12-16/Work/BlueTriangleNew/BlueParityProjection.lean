import Mathlib

open Nat Finset ArithmeticFunction

namespace BlueParityProjection

def signed (p : ℕ × ℕ) : ℝ :=
  (liouville p.1 : ℝ) * 2 ^ cardDistinctFactors (Nat.gcd p.1 p.2)

def block (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ n.divisorsAntidiagonal, signed p * w p.1

theorem reflection {n : ℕ} (p : ℕ × ℕ)
    (hp : p ∈ n.divisorsAntidiagonal) :
    signed p.swap = (liouville n : ℝ) * signed p := by
  obtain ⟨h, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have h₁ : p.1 ≠ 0 := by
    intro he
    exact hn (by rw [← h, he, zero_mul])
  have hsq : (liouville p.1 : ℝ) * (liouville p.1 : ℝ) = 1 := by
    rw [liouville_apply h₁]
    push_cast
    rw [← mul_pow]
    simp
  unfold signed
  simp only [Prod.fst_swap, Prod.snd_swap, Nat.gcd_comm p.2 p.1]
  rw [← h, liouville_apply_mul]
  push_cast
  linear_combination -(liouville p.2 : ℝ) *
    2 ^ cardDistinctFactors (Nat.gcd p.1 p.2) * hsq

/-- Complementary divisor identity with multiplicities, including squares. -/
theorem complementary (n : ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ n.divisorsAntidiagonal, signed p * w p.2) =
      (liouville n : ℝ) * block n w := by
  unfold block
  rw [Finset.mul_sum]
  conv_lhs =>
    rw [← Nat.map_swap_divisorsAntidiagonal, Finset.sum_map]
  refine Finset.sum_congr rfl ?_
  intro p hp
  change signed p.swap * w p.1 = _
  rw [reflection p hp, mul_assoc]

noncomputable def residual (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ n.divisorsAntidiagonal, signed p *
    (Real.log p.2 * w p.2 - Real.log p.1 * w p.1)

theorem factor (n : ℕ) (w : ℕ → ℝ) :
    residual n w = ((liouville n : ℝ) - 1) *
      block n (fun d => Real.log d * w d) := by
  unfold residual
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, sub_mul, one_mul]
  have hw := complementary n (fun d => Real.log d * w d)
  rw [hw]
  rfl

theorem even_vanish {n : ℕ} (hn : n ≠ 0) (h : Even (cardFactors n))
    (w : ℕ → ℝ) : residual n w = 0 := by
  rw [factor, liouville_apply hn, h.neg_one_pow]
  simp

theorem no_small_factor {n K : ℕ} (w : ℕ → ℝ)
    (hw : ∀ d : ℕ, K < d → w d = 0)
    (h : ∀ d : ℕ, d ∣ n → d ≤ K → d = 1) : residual n w = 0 := by
  rw [factor]
  suffices block n (fun d => Real.log d * w d) = 0 by simp [this]
  unfold block
  refine Finset.sum_eq_zero ?_
  intro p hp
  by_cases hK : K < p.1
  · simp [hw _ hK]
  · have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have h1 := h p.1 ⟨p.2, he.symm⟩ (le_of_not_gt hK)
    simp [h1]

/-- Exact finite identity before dropping the low-frequency aliases. -/
theorem cut_identity (n : ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ n.divisorsAntidiagonal, signed p * Real.log p.2) =
    (∑ p ∈ n.divisorsAntidiagonal,
      signed p * (Real.log p.2 * (1 - w p.2))) +
    block n (fun d => Real.log d * w d) + residual n w := by
  unfold residual block
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p hp
  ring

#print axioms cut_identity
#print axioms factor
#print axioms even_vanish
#print axioms no_small_factor
end BlueParityProjection

