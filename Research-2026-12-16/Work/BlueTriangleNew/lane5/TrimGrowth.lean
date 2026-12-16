import TrimExact
namespace TriangleSharp.BlueTrim
noncomputable section
set_option maxHeartbeats 600000

theorem large_gap (N L : ℕ) (hn : 16 ≤ N) (a : admissible N L)
    (large : 8000 < Real.log N) :
    2*depth N ≤ L ∧ gap N L = 2^depth N ∧ stop N L + depth N = L := by
  let d := depth N
  obtain ⟨lo,hi⟩ := depth_spec N hn
  change (Real.log N)^2 < (d:ℝ)^3 at lo
  change (d:ℝ)^3 ≤ 8*(Real.log N)^2 at hi
  have dp : 1 ≤ d := by
    by_contra! z
    rw [show d = 0 by omega] at lo
    norm_num at lo
    linarith [sq_nonneg (Real.log N)]
  have dr : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have q : 1+Real.log N ≤ 2*(d:ℝ)^2 := by
    have y : (d:ℝ)^3 ≤ (d:ℝ)^4 := pow_le_pow_right₀ dr (by decide)
    nlinarith [one_le_pow₀ dr (n:=2)]
  have ub : (N:ℝ) ≤ 16*(d:ℝ)^4*2^L := by
    apply a.2.1.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [pow_le_pow_left₀ (by linarith) q 2]
  have b := Real.log_le_log (by positivity) ub
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow] at b
  norm_num at b
  have w : (16:ℝ) = 2^4 := by norm_num
  rw [w,Real.log_pow] at b
  norm_num at b
  have lc : 2*d ≤ L := by
    by_contra! low
    have lm : (L:ℝ) < 2*d := by exact_mod_cast low
    have y : Real.log N ≤ 10*d := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (d:ℝ)), Real.log_two_lt_d9,
        mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) L)]
    have e : 800 < (d:ℝ) := by linarith
    linarith [pow_le_pow_left₀ (by linarith) y 2,
      mul_lt_mul_of_pos_right e (by positivity : 0 < (d:ℝ)^2)]
  change 2*depth N ≤ L at lc
  have c : depth N ≤ stop N L := by unfold stop; omega
  exact ⟨lc,min_eq_right (Nat.pow_le_pow_right (by decide) c),by unfold stop; omega⟩
end
end TriangleSharp.BlueTrim
#print axioms TriangleSharp.BlueTrim.large_gap
