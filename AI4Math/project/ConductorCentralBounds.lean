import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace ConductorCentralBounds

private lemma exp_sub_one_bound (w : ℂ) (hw : w.re ≤ 0) :
    ‖1 - Complex.exp w‖ ≤ min 2 ‖w‖ := by
  have hexp : ∀ z : ℂ, z.re ≤ 0 → ‖Complex.exp z‖ ≤ 1 := by
    intro z hz
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hz
  refine le_min ?_ ?_
  · calc
      ‖1 - Complex.exp w‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp w‖ := norm_sub_le _ _
      _ ≤ 2 := by simpa [← one_add_one_eq_two] using add_le_add_left (hexp w hw) 1
  · let H : Set ℂ := {z | z.re ≤ 0}
    have hH : Convex ℝ H := convex_halfSpace_le Complex.reCLM.toLinearMap.isLinear 0
    have h0 : (0 : ℂ) ∈ H := by simp [H]
    have hmem : w ∈ H := hw
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Complex.exp) (f' := Complex.exp) (C := 1)
      (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
      (fun z hz => hexp z hz) hH h0 hmem
    rw [Complex.exp_zero, sub_zero, one_mul, norm_sub_rev] at h
    exact h

lemma cpow_neg_sub_one_bound (p : ℕ) (hp : 0 < p) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖1 - (p : ℂ) ^ (-z)‖ ≤ min 2 (‖z‖ * Real.log (p : ℝ)) := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  rw [Complex.cpow_def_of_ne_zero hpc, ← Complex.natCast_log]
  have h := exp_sub_one_bound ((Real.log (p : ℝ) : ℂ) * (-z)) (by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.neg_re]
    exact mul_nonpos_of_nonneg_of_nonpos hlog (neg_nonpos.mpr hz))
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog, mul_comm (Real.log _)] at h
  exact h

lemma odd_denominator_lower (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (z : ℂ)
    (hz : 0 < z.re) (him : |z.im| ≤ 1) :
    (1 - 1 / (p : ℝ)) / 2 ≤ ‖1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - z)‖ := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases h3 : p = 3
  · subst p
    have hlog_pos : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
    have hlog : Real.log (3 : ℝ) < 7 / 5 := by
      have hsq := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
      have hsr : Real.sqrt (2 : ℝ) < 10 / 7 := by
        by_contra! h
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 2 + 10/7 by positivity)]
      have hlog_sqrt := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by norm_num : 0 < (2 : ℝ)))
      have he : Real.log (2 : ℝ) = 2 * Real.log (Real.sqrt 2) := by
        conv_lhs => rw [← Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
        rw [Real.log_pow]
        norm_num
      have hmul : Real.log (3 : ℝ) = Real.log (3 / 2) + Real.log 2 := by
        rw [← Real.log_mul (by norm_num : (3 / 2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (3 / 2 : ℝ))]
    have hcos : 0 ≤ Real.cos ((((Real.log (3 : ℝ) : ℝ) : ℂ) * (-1 - z)).im) := by
      have hab : |(((Real.log (3 : ℝ) : ℝ) : ℂ) * (-1 - z)).im| ≤ Real.log 3 := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, zero_sub, abs_mul,
          abs_neg, abs_of_nonneg hlog_pos]
        exact mul_le_of_le_one_right hlog_pos him
      let u := (((Real.log (3 : ℝ) : ℝ) : ℂ) * (-1 - z)).im
      have hsmall : |u| ≤ 7 / 5 := hab.trans hlog.le
      have hu := abs_le.mp hsmall
      have hsq : u ^ 2 ≤ (7 / 5 : ℝ) ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ 7 / 5 - u by linarith)
          (show 0 ≤ 7 / 5 + u by linarith)]
      have h := Real.one_sub_sq_div_two_le_cos (x := u)
      change 0 ≤ Real.cos u
      linarith
    have hre : 0 ≤ ((3 : ℂ) ^ (-1 - z)).re := by
      change 0 ≤ (((3 : ℕ) : ℂ) ^ (-1 - z)).re
      rw [Complex.cpow_def_of_ne_zero hpc, ← Complex.natCast_log, Complex.exp_re]
      exact mul_nonneg (Real.exp_nonneg _) hcos
    calc
      _ ≤ ((1 : ℂ) - 2 / (3 : ℂ) + (3 : ℂ) ^ (-1 - z)).re := by
        rw [Complex.add_re]
        have hconst : ((1 : ℂ) - 2 / 3).re = 1 / 3 := by norm_num
        rw [hconst]
        norm_num at *
        linarith
      _ ≤ _ := Complex.re_le_norm _
  · have h5 : (5 : ℝ) ≤ p := by
      exact_mod_cast (show 5 ≤ p by
        have h4 : p ≠ 4 := by intro h; rw [h] at hp; exact (by decide : ¬Nat.Prime 4) hp
        omega)
    have hb : ‖(p : ℂ) ^ (-1 - z)‖ ≤ 1 / (p : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpR, ← inv_eq_one_div,
        ← Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le hp1.le
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      linarith
    have hconst : ‖(1 : ℂ) - 2 / (p : ℂ)‖ = 1 - 2 / (p : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (sub_nonneg.mpr ((div_le_one hpR).mpr (by linarith)))
    have htri := norm_add_le ((1 : ℂ) - 2 / (p : ℂ) + (p : ℂ) ^ (-1-z))
      (-((p : ℂ) ^ (-1-z)))
    rw [add_neg_cancel_right, norm_neg, hconst] at htri
    have hinv : 5 / (p : ℝ) ≤ 1 := (div_le_one hpR).mpr h5
    have ht : 2 / (p : ℝ) = 2 * (1 / (p : ℝ)) := by ring
    have hu : 5 / (p : ℝ) = 5 * (1 / (p : ℝ)) := by ring
    rw [ht] at htri
    rw [hu] at hinv
    linarith

lemma odd_factor_bound (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (z : ℂ)
    (hz : 0 < z.re) (him : |z.im| ≤ 1) :
    ‖(1 - 1 / (p : ℂ)) * (1 - (p : ℂ) ^ (-z)) /
      (1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - z))‖ ≤
    2 * min 2 (‖z‖ * Real.log (p : ℝ)) := by
  let d : ℂ := 1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - z)
  change ‖(1 - 1 / (p : ℂ)) * (1 - (p : ℂ) ^ (-z)) / d‖ ≤ _
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hR : 0 < 1 - 1 / (p : ℝ) :=
    sub_pos.mpr ((div_lt_one (by linarith : 0 < (p : ℝ))).mpr hpR)
  have hb := odd_denominator_lower p hp hp2 z hz him
  change (1 - 1 / (p : ℝ)) / 2 ≤ ‖d‖ at hb
  have hden : 0 < ‖d‖ := lt_of_lt_of_le (by positivity) hb
  have hcoef : ‖(1 : ℂ) - 1 / (p : ℂ)‖ / ‖d‖ ≤ 2 := by
    have he : ‖(1 : ℂ) - 1 / (p : ℂ)‖ = 1 - 1 / (p : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one,
        ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg hR.le
    rw [he, div_le_iff₀ hden]
    linarith
  rw [norm_div, norm_mul]
  calc
    _ = ‖(1 : ℂ) - 1 / (p : ℂ)‖ / ‖d‖ * ‖1 - (p : ℂ) ^ (-z)‖ := by ring
    _ ≤ _ := mul_le_mul hcoef (cpow_neg_sub_one_bound p hp.pos z hz.le) (norm_nonneg _)
      (by norm_num)

lemma central_bound_from_factorization (N : ℕ) (z S : ℂ)
    (hz : 0 < z.re) (him : |z.im| ≤ 1)
    (hS : S = (if 4 ∣ N then 2 * (1 - (2 : ℂ) ^ (-z)) else 1) *
        ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          (1 - 1 / (p : ℂ)) * (1 - (p : ℂ) ^ (-z)) /
            (1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - z))) :
    ‖S‖ ≤ (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
        2 * min 2 (‖z‖ * Real.log (p : ℝ)) := by
  rw [hS, norm_mul, norm_prod]
  have h2 : ‖(if 4 ∣ N then 2 * (1 - (2 : ℂ) ^ (-z)) else 1 : ℂ)‖ ≤
      (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) := by
    split_ifs
    · rw [norm_mul, Complex.norm_ofNat]
      gcongr
      simpa using cpow_neg_sub_one_bound 2 (by decide) z hz.le
    · simp
  refine mul_le_mul h2 (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (le_trans (norm_nonneg _) h2)
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpN, hp2⟩
  exact odd_factor_bound p (Nat.prime_of_mem_primeFactors hpN) hp2 z hz him

end ConductorCentralBounds

#print axioms ConductorCentralBounds.central_bound_from_factorization
