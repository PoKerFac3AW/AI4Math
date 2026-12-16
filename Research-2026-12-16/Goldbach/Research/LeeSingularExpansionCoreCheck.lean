import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open Finset Nat
open scoped ArithmeticFunction.zeta

namespace LeeSingularExpansion

private noncomputable def factor (p : ℕ) : ℝ :=
  if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1

private lemma factor_nonneg (p : ℕ) : 0 ≤ factor p := by
  unfold factor
  split_ifs with hp
  · have hp' : (2 : ℝ) < p := by exact_mod_cast hp
    exact div_nonneg (by linarith) (by linarith)
  · norm_num

private lemma factor_le_two (p : ℕ) : factor p ≤ 2 := by
  unfold factor
  split_ifs with hp
  · have hp3 : 3 ≤ p := by omega
    have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  · norm_num

private lemma one_le_factor (p : ℕ) : 1 ≤ factor p := by
  unfold factor
  split_ifs with hp
  · have hp' : (2 : ℝ) < p := by exact_mod_cast hp
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  · norm_num

private noncomputable def weight : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors, factor p, by simp⟩

private lemma weight_apply {n : ℕ} (hn : n ≠ 0) :
    weight n = ∏ p ∈ n.primeFactors, factor p := by
  simp [weight, hn]

private lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [weight_apply hn]
    exact prod_nonneg (fun p _ => factor_nonneg p)

private lemma weight_multiplicative : weight.IsMultiplicative := by
  refine ⟨by simp [weight], ?_⟩
  intro m n hmn
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [weight_apply (mul_ne_zero hm hn), weight_apply hm, weight_apply hn,
    hmn.primeFactors_mul, Finset.prod_union hmn.disjoint_primeFactors]

private lemma weight_le_divisors (n : ℕ) : weight n ≤ (n.divisors.card : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [weight_apply hn, Nat.card_divisors hn, Nat.cast_prod]
  apply Finset.prod_le_prod₀ (fun p _ => factor_nonneg p)
  intro p hp
  rw [Nat.cast_add, Nat.cast_one]
  have hnpos : 0 < n.factorization p := by
    have hp' : p ∈ n.factorization.support := by simpa only [Nat.support_factorization] using hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp')
  have hcast : (1 : ℝ) ≤ n.factorization p := by exact_mod_cast hnpos
  exact (factor_le_two p).trans (by linarith)

private lemma weight_geometric {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    weight (p ^ e) = factor p := by
  rw [weight_apply (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_pow p he, hp.primeFactors]
  simp

private lemma z_ne_zero {z : ℂ} (hz : 1 < z.re) : z ≠ 0 := by
  rintro rfl
  norm_num at hz

private noncomputable def weighted {z : ℂ} (hz : 1 < z.re) : ArithmeticFunction ℂ :=
  ⟨fun n => (weight n : ℂ) * riemannZetaSummandHom (z_ne_zero hz) n, by simp⟩

private lemma weighted_multiplicative {z : ℂ} (hz : 1 < z.re) :
    (weighted hz).IsMultiplicative := by
  refine ⟨by simp [weighted, weight], ?_⟩
  intro m n hmn
  simp only [weighted, ArithmeticFunction.coe_mk, weight_multiplicative.map_mul_of_coprime hmn,
    Complex.ofReal_mul, map_mul]
  ring

private lemma divisor_majorant (n : ℕ) :
    ((ζ : ArithmeticFunction ℂ) * ζ) n = (n.divisors.card : ℂ) := by
  have h : (ζ : ArithmeticFunction ℕ) * ζ = ArithmeticFunction.sigma 0 := by
    rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
  rw [← ArithmeticFunction.natCoe_mul, ArithmeticFunction.natCoe_apply, h,
    ArithmeticFunction.sigma_zero_apply]

private lemma weighted_summable {z : ℂ} (hz : 1 < z.re) :
    Summable (fun n => ‖weighted hz n‖) := by
  have hζ : LSeriesSummable (fun n => (ζ : ArithmeticFunction ℂ) n) z :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
  have hconv := (ArithmeticFunction.LSeriesSummable_mul hζ hζ).norm
  apply hconv.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  rw [LSeries.term_def₀ (show ((ζ : ArithmeticFunction ℂ) * ζ) 0 = 0 by simp), divisor_majorant]
  change ‖(weight n : ℂ) * (n : ℂ) ^ (-z)‖ ≤ ‖(n.divisors.card : ℂ) * (n : ℂ) ^ (-z)‖
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
    abs_of_nonneg (weight_nonneg n)]
  exact mul_le_mul_of_nonneg_right (weight_le_divisors n) (norm_nonneg _)

private lemma prime_ratio_norm {z : ℂ} (hz : 1 < z.re) {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) ^ (-z)‖ < 1 := by
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
    (lt_trans zero_lt_one hp₁), Complex.neg_re, ← Real.rpow_zero (p : ℝ)]
  exact Real.rpow_lt_rpow_of_exponent_lt hp₁ (by linarith)

private lemma local_series {z : ℂ} (hz : 1 < z.re) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, weighted hz (p ^ e)) =
      (1 + ((factor p : ℂ) - 1) * (p : ℂ) ^ (-z)) * (1 - (p : ℂ) ^ (-z))⁻¹ := by
  let r : ℂ := (p : ℂ) ^ (-z)
  have hr : ‖r‖ < 1 := prime_ratio_norm hz hp
  have hden : 1 - r ≠ 0 := by
    intro he
    have her : r = 1 := (sub_eq_zero.mp he).symm
    simp [her] at hr
  have hshift (e : ℕ) : weighted hz (p ^ (e + 1)) = ((factor p : ℂ) * r) * r ^ e := by
    change (weight (p ^ (e + 1)) : ℂ) *
        riemannZetaSummandHom (z_ne_zero hz) (p ^ (e + 1)) = _
    rw [weight_geometric hp (Nat.succ_ne_zero e), map_pow, pow_succ]
    change (factor p : ℂ) * (r ^ e * r) = _
    ring
  have htail : HasSum (fun e : ℕ => weighted hz (p ^ (e + 1)))
      (((factor p : ℂ) * r) * (1 - r)⁻¹) := by
    simpa only [hshift] using (hasSum_geometric_of_norm_lt_one hr).mul_left ((factor p : ℂ) * r)
  have hfull : Summable (fun e : ℕ => weighted hz (p ^ e)) :=
    (summable_nat_add_iff 1).mp htail.summable
  rw [hfull.tsum_eq_zero_add, pow_zero, (weighted_multiplicative hz).1, htail.tsum_eq]
  change 1 + (factor p : ℂ) * r * (1 - r)⁻¹ =
    (1 + ((factor p : ℂ) - 1) * r) * (1 - r)⁻¹
  field_simp
  <;> ring


end LeeSingularExpansion
