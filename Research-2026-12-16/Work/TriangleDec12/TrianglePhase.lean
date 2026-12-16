import Mathlib

open Finset
namespace TrianglePhase

/-- A short geometric sum is controlled without dividing at resonances. -/
theorem geometric (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
    ‖∑ a ∈ range m, z^a‖ * ‖z-1‖ ≤ 2 := by
  rw [← norm_mul, geom_sum_mul]
  have h := norm_sub_le (z^m) (1 : ℂ)
  rw [norm_pow, hz, one_pow, norm_one] at h
  exact h.trans (by norm_num)

/-- Average over cofactors with a measured exceptional set. -/
theorem cofactor_average (s : Finset ℕ) (z : ℕ → ℂ)
    (m : ℕ → ℕ) (A δ B : ℝ) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) (hm : ∀ i ∈ s, (m i : ℝ) ≤ A)
    (hc : ((s.filter (fun i => ‖z i - 1‖ < δ)).card : ℝ) ≤ B) :
    (∑ i ∈ s, ‖∑ a ∈ range (m i), (z i)^a‖) ≤
      B*A + s.card*(2/δ) := by
  classical
  let r (i : ℕ) := ‖z i - 1‖ < δ
  rw [← sum_filter_add_sum_filter_not s r]
  apply add_le_add
  · calc
      _ ≤ ∑ _i ∈ s.filter r, A := by
        apply sum_le_sum
        intro i hi
        have hi' := (mem_filter.mp hi).1
        apply (norm_sum_le _ _).trans
        simpa [norm_pow, hz i hi'] using hm i hi'
      _ ≤ B*A := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc hA
  · calc
      _ ≤ ∑ _i ∈ s.filter (fun i => ¬ r i), 2/δ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨his, hri⟩ := mem_filter.mp hi
        apply (le_div_iff₀ hδ).mpr
        exact (mul_le_mul_of_nonneg_left (le_of_not_gt hri) (norm_nonneg _)).trans
          (geometric _ (hz i his) _)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

#print axioms geometric
#print axioms cofactor_average
end TrianglePhase

namespace TrianglePhase
open Finset
theorem weighted_geometric (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) (w : ℕ → ℂ)
    (h0 : w 0 = 0) (hend : w m = 0) :
    ‖∑ a ∈ range m, w a * z^a‖ * ‖z-1‖ ≤
      ∑ a ∈ range m, ‖w a - w (a+1)‖ := by
  have telescoping := Finset.sum_range_sub (fun a => w a * z^a) m
  rw [h0, hend, zero_mul, zero_mul, sub_zero] at telescoping
  rw [← norm_mul, sum_mul]
  have heq : (∑ a ∈ range m, w a * z^a * (z-1)) =
      ∑ a ∈ range m, (w a - w (a+1)) * z^(a+1) := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    convert telescoping using 1
    apply sum_congr rfl
    intro a _
    rw [pow_succ]
    ring
  rw [heq]
  apply (norm_sum_le _ _).trans
  simp [norm_pow, hz]

theorem weighted_cofactors (s : Finset ℕ) (z : ℕ → ℂ)
    (m : ℕ → ℕ) (w : ℕ → ℕ → ℂ) (A δ B D : ℝ)
    (hδ : 0 < δ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hz : ∀ i ∈ s, ‖z i‖ = 1)
    (h0 : ∀ i ∈ s, w i 0 = 0) (hend : ∀ i ∈ s, w i (m i) = 0)
    (hm : ∀ i ∈ s, (∑ a ∈ range (m i), ‖w i a‖) ≤ A)
    (hv : ∀ i ∈ s, (∑ a ∈ range (m i), ‖w i a - w i (a+1)‖) ≤ D)
    (hc : ((s.filter (fun i => ‖z i - 1‖ < δ)).card : ℝ) ≤ B) :
    (∑ i ∈ s, ‖∑ a ∈ range (m i), w i a * (z i)^a‖) ≤
      B*A + s.card*(D/δ) := by
  classical
  let r (i : ℕ) := ‖z i - 1‖ < δ
  rw [← sum_filter_add_sum_filter_not s r]
  apply add_le_add
  · calc
      _ ≤ ∑ _i ∈ s.filter r, A := by
        apply sum_le_sum
        intro i hi
        have hi' := (mem_filter.mp hi).1
        apply (norm_sum_le _ _).trans
        simpa [norm_mul, norm_pow, hz i hi'] using hm i hi'
      _ ≤ B*A := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc hA
  · calc
      _ ≤ ∑ _i ∈ s.filter (fun i => ¬ r i), D/δ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨his, hri⟩ := mem_filter.mp hi
        apply (le_div_iff₀ hδ).mpr
        exact (mul_le_mul_of_nonneg_left (le_of_not_gt hri) (norm_nonneg _)).trans
          ((weighted_geometric _ (hz i his) _ _ (h0 i his) (hend i his)).trans (hv i his))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

#print axioms weighted_geometric
#print axioms weighted_cofactors
end TrianglePhase


namespace TrianglePhase
open Finset

/-- The inverse local spacing t*T charges only one power of the prime log. -/
theorem hilbert_budget (primes cofactors : Finset ℕ)
    (weight : ℕ → ℝ) (T H L C U : ℝ) (hT : 0 ≤ T) (hH : 0 < H)
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hp : ∀ p ∈ primes, 1 ≤ p ∧ Real.log p ≤ L)
    (he : ∀ e ∈ cofactors, 1 ≤ e)
    (hprime : ∑ p ∈ primes, Real.log p ≤ C)
    (hweight : ∑ e ∈ cofactors, (weight e)^2 ≤ U)
    (count : ℕ → ℕ → ℕ)
    (hc : ∀ p ∈ primes, ∀ e ∈ cofactors,
      (count p e : ℝ) ≤ p * (e:ℝ) / H) :
    (∑ p ∈ primes, ∑ e ∈ cofactors, (count p e : ℝ) *
      ((Real.log p * weight e / ((p:ℝ)*e))^2 * ((p:ℝ)*e*T))) ≤
      C * L * U * T / H := by
  calc
    _ ≤ ∑ p ∈ primes, ∑ e ∈ cofactors,
        Real.log p * L * (weight e)^2 * T / H := by
      apply sum_le_sum
      intro p ip
      apply sum_le_sum
      intro e ie
      have hp' : (1:ℝ) ≤ p := by exact_mod_cast (hp p ip).1
      have he' : (1:ℝ) ≤ e := by exact_mod_cast he e ie
      have hpp : (0:ℝ) < p := by linarith
      have hep : (0:ℝ) < e := by linarith
      apply (mul_le_mul_of_nonneg_right (hc p ip e ie) (by positivity :
        0 ≤ (Real.log p * weight e / ((p:ℝ)*e))^2 * ((p:ℝ)*e*T))).trans
      calc
        _ = Real.log p * Real.log p * (weight e)^2 * T / H := by field_simp
        _ ≤ _ := by
          have hlog := Real.log_nonneg hp'
          gcongr
          exact (hp p ip).2
    _ = (∑ p ∈ primes, Real.log p) * L * (∑ e ∈ cofactors, (weight e)^2) * T / H := by
      simp_rw [← sum_div, ← sum_mul, ← mul_sum, ← sum_mul]
    _ ≤ _ := by gcongr
#print axioms hilbert_budget
end TrianglePhase


