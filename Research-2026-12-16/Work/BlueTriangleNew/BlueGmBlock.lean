import BlueGmRemainder
import BlueCellAccounting
open Finset BlueCellAccounting BlueExactWindow BlueGmZeta
namespace BlueGmBlock
noncomputable section
set_option maxHeartbeats 900000

/-- Exact zeta-zero difference on the integer cell i+u. -/
def critical (X i h : ℕ) (u : ℝ) := ∑' z : ℂ, term X i h u z
def spectral (j h : ℕ) (u : ℝ) := ∑ i ∈ block j, ‖critical (2^j) i h u‖^2

lemma comparison (a : ℝ) (b : ℂ) (h : ‖(a:ℂ)+b‖ ≤ 21/4) :
    a^2 ≤ 56+2*‖b‖^2 ∧ ‖b‖^2 ≤ 56+2*a^2 := by
  have ha : |a| ≤ 21/4 + ‖b‖ := by
    have h1 := norm_sub_le ((a:ℂ)+b) b
    rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs] at h1
    linarith
  have hb : ‖b‖ ≤ 21/4 + |a| := by
    have h1 := norm_sub_le ((a:ℂ)+b) (a:ℂ)
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs] at h1
    linarith
  constructor
  · have hh := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rw [sq_abs] at hh
    nlinarith [sq_nonneg (‖b‖-21/4)]
  · have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
    nlinarith [sq_nonneg (|a|-21/4),sq_abs a]

theorem both (j h : ℕ) (hh : h < 2^j)
    (u : ℝ) (hu : 1/4 ≤ u) (hu' : u ≤ 3/4) :
    B h j ≤ 56*(2:ℝ)^j + 2*spectral j h u ∧
    spectral j h u ≤ 56*(2:ℝ)^j + 2*B h j := by
  have cell (i : ℕ) (hi : i ∈ block j) :=
    comparison (err i - err ((i-h:ℕ):ℝ)) (critical (2^j) i h u)
      (BlueGmRemainder.sharp (2^j) i h
        (by have h1 := (mem_Ico.mp hi).2; rw [pow_succ'] at h1; exact h1)
        (hh.trans_le (mem_Ico.mp hi).1) u hu hu')
  have hc : (∑ _i ∈ block j, (56:ℝ)) = 56*(2:ℝ)^j := by
    rw [sum_const,nsmul_eq_mul,block,Nat.card_Ico,pow_succ',
      show 2*2^j-2^j = (2:ℕ)^j by omega]
    push_cast
    ring
  unfold B spectral
  constructor
  · rw [← hc,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i hi => (cell i hi).1
  · rw [← hc,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i hi => (cell i hi).2
end
end BlueGmBlock
#print axioms BlueGmBlock.both
