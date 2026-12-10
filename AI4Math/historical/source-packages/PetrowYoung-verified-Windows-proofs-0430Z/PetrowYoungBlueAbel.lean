import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Abel
/-! Nonprincipal character partial sums as a genuine conditional limit for Re s > 0.
The elementary periodic coefficient estimates are adapted from the official
DeepThreeQuartersExceptionalZeroCriterion, based on DNZJSJ PR #2486 (Apache 2.0).
The extension of finite Abel convergence to the whole right half-plane below
uses only character orthogonality; no zero-location or subconvexity hypotheses. -/
open scoped BigOperators Topology
open Asymptotics Complex Filter Finset MeasureTheory Set

noncomputable section

namespace PetrowYoungBlueAbel

variable {q : ℕ} [NeZero q]

/-- The average value of a Dirichlet character over a full period. -/
def charMean (χ : DirichletCharacter ℂ q) : ℂ :=
  (q : ℂ)⁻¹ * ∑ a : ZMod q, χ a

open scoped Classical in
theorem charMean_eq (χ : DirichletCharacter ℂ q) :
    charMean χ = if χ = 1 then (q.totient : ℂ) / (q : ℂ) else 0 := by
  by_cases hχ : χ = 1
  · subst χ
    simp [charMean, MulChar.sum_one_eq_card_units,
      ZMod.card_units_eq_totient, div_eq_inv_mul]
  · simp only [charMean, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero, ite_eq_right hχ]

private theorem level_mul_charMean (χ : DirichletCharacter ℂ q) :
    (q : ℂ) * charMean χ = ∑ a : ZMod q, χ a := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [charMean, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]

theorem norm_charMean_le_one (χ : DirichletCharacter ℂ q) : ‖charMean χ‖ ≤ 1 := by
  classical
  by_cases hχ : χ = 1
  · simp only [charMean_eq, ite_eq_left hχ, norm_div, Complex.norm_natCast]
    apply (div_le_one (by exact_mod_cast q.pos_of_neZero)).2
    exact_mod_cast q.totient_le
  · simp [charMean_eq, hχ]

/-- The character sum over the positive integers at most `n`. -/
def charPartialSum (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ k ∈ range n, χ ((k + 1 : ℕ) : ZMod q)

omit [NeZero q] in
theorem norm_charPartialSum_le (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖charPartialSum χ n‖ ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ k ∈ range n, ‖χ ((k + 1 : ℕ) : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range n, (1 : ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = n := by simp

private theorem sum_character_block (χ : DirichletCharacter ℂ q) (m : ℕ) :
    (∑ k ∈ range q, χ ((m + k : ℕ) : ZMod q)) = ∑ a : ZMod q, χ a := by
  let e : Fin q ≃ ZMod q :=
    { toFun := fun k => (k.val : ZMod q)
      invFun := fun a => ⟨a.val, a.val_lt⟩
      left_inv := fun k => Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
      right_inv := ZMod.natCast_zmod_val }
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => χ ((m + k : ℕ) : ZMod q)) q]
  refine Fintype.sum_equiv (e.trans (Equiv.addRight (m : ZMod q))) _ _ fun k => ?_
  change χ ((m + k.val : ℕ) : ZMod q) = χ ((k.val : ZMod q) + (m : ZMod q))
  rw [Nat.cast_add, add_comm]

/-- The centered character sum at a natural-number endpoint. -/
def integerRemainder (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  charPartialSum χ n - (n : ℂ) * charMean χ

theorem integerRemainder_periodic (χ : DirichletCharacter ℂ q) :
    Function.Periodic (integerRemainder χ) q := by
  intro n
  have hBlock : (∑ k ∈ range q, χ ((n + k + 1 : ℕ) : ZMod q)) = ∑ a : ZMod q, χ a := by
    simpa only [Nat.add_assoc, Nat.add_comm 1] using sum_character_block χ (n + 1)
  simp only [integerRemainder, charPartialSum, Finset.sum_range_add]
  rw [hBlock]
  simp only [Nat.cast_add, add_mul, level_mul_charMean]
  abel

theorem norm_integerRemainder_le (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖integerRemainder χ n‖ ≤ 2 * (q : ℝ) := by
  rw [← (integerRemainder_periodic χ).map_mod_nat n]
  let r := n % q
  have hr : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt n q.pos_of_neZero).le
  calc
    _ ≤ ‖charPartialSum χ r‖ + ‖(r : ℂ) * charMean χ‖ := norm_sub_le _ _
    _ ≤ (r : ℝ) + (r : ℝ) := by
      refine add_le_add (norm_charPartialSum_le χ r) ?_
      rw [norm_mul, Complex.norm_natCast]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_charMean_le_one χ) r.cast_nonneg
    _ ≤ _ := by linarith
omit [NeZero q] in
private def seriesCoefficient (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n = 0 then 0 else χ (n : ZMod q)

omit [NeZero q] in
private theorem sum_seriesCoefficient_eq (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, seriesCoefficient χ k) = charPartialSum χ n := by
  rw [← Nat.range_succ_eq_Icc_zero, Finset.sum_range_succ']
  simp [seriesCoefficient, charPartialSum]
theorem bounded_nonprincipal_coeff (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 0 n, seriesCoefficient χ k‖ ≤ 2 * (q : ℝ) := by
  rw [sum_seriesCoefficient_eq]
  simpa [integerRemainder, charMean_eq, hn] using norm_integerRemainder_le χ n

theorem conditional_character_limit (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 0 N,
      (k : ℂ) ^ (-s) * seriesCoefficient χ k) atTop (𝓝 L) := by
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (-s)
  have hs0 : s ≠ 0 := fun h => (by simpa [h] using hs : False)
  have hDiff : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ f x := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (zero_lt_one.trans_le (Set.mem_Ici.mp hx)).ne'
      (neg_ne_zero.mpr hs0)).differentiableAt
  have hDerivLoc : LocallyIntegrableOn (deriv f) (Ici (1 : ℝ)) := by
    have hNeg : (-s).re < 0 := by simpa using neg_lt_zero.mpr hs
    refine ((integrableOn_Ioi_deriv_ofReal_cpow (t := (1 / 2 : ℝ)) (by norm_num) hNeg).mono_set
      (fun x hx => ?_)).locallyIntegrableOn
    exact (by norm_num : (1 / 2 : ℝ) < 1).trans_le (Set.mem_Ici.mp hx)
  have hBoundary : Tendsto (fun n : ℕ => f n * ∑ k ∈ Finset.Icc 0 n, seriesCoefficient χ k)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-s.re)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
    have hp' := hp.mul_const (2 * (q : ℝ))
    rw [zero_mul] at hp'
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hp'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
    simp only [f, norm_mul, Complex.ofReal_natCast, norm_natCast_cpow_of_pos hn', neg_re]
    exact mul_le_mul_of_nonneg_left (bounded_nonprincipal_coeff χ hn n) (Real.rpow_nonneg n.cast_nonneg _)
  have hSum : (fun x : ℝ => ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, seriesCoefficient χ k) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := by
    apply IsBigO.of_bound (2 * (q : ℝ))
    exact Eventually.of_forall fun x => by simpa using bounded_nonprincipal_coeff χ hn ⌊x⌋₊
  have hProd : (fun x : ℝ => deriv f x * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, seriesCoefficient χ k)
      =O[atTop] (fun x : ℝ => x ^ (-s.re - 1)) := by
    simpa only [Pi.mul_apply, mul_one, neg_re, f] using
      (isBigO_deriv_ofReal_cpow_const_atTop (-s)).mul hSum
  have hInt : IntegrableAtFilter (fun x : ℝ => x ^ (-s.re - 1)) atTop :=
    ⟨Ioi (1 : ℝ), Ioi_mem_atTop _, integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one⟩
  refine ⟨(0 : ℂ) - ∫ x in Ioi (1 : ℝ), deriv f x * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, seriesCoefficient χ k, ?_⟩
  simpa only [f, Complex.ofReal_natCast] using
    tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (seriesCoefficient χ)
      (by simp [seriesCoefficient]) hDiff hDerivLoc hBoundary hProd hInt
/-- The frozen oscillatory weight is the correct branch of the complex power. -/
theorem frozen_phase (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ((((n : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (((t * Real.log (n : ℝ)) : ℝ) : ℂ))) =
    (n : ℂ) ^ (-(((1 : ℂ) / 2) + Complex.I * (t : ℂ))) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hx : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [Complex.ofReal_cpow hx, Complex.ofReal_natCast, neg_add,
      Complex.cpow_add _ _ hn', Complex.cpow_def_of_ne_zero hn' (-(Complex.I * (t : ℂ)))]
  push_cast
  congr 2
  rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log hx]
  ring

theorem frozen_character_limit (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (t : ℝ) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N,
      χ (k : ZMod q) * ((((k : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (((t * Real.log (k : ℝ)) : ℝ) : ℂ))) atTop (𝓝 L) := by
  let s : ℂ := (1 : ℂ) / 2 + Complex.I * (t : ℂ)
  have hs : 0 < s.re := by norm_num [s, Complex.add_re, Complex.mul_re]
  obtain ⟨L,hL⟩ := conditional_character_limit χ hn hs
  refine ⟨L, hL.congr' (Eventually.of_forall fun N => ?_)⟩
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N), Finset.sum_insert (by simp)]
  simp only [seriesCoefficient, if_pos, mul_zero, zero_add, Nat.zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : 0 < k := (Finset.mem_Icc.mp hk).1
  rw [if_neg hk'.ne', mul_assoc, frozen_phase k hk' t]
  exact mul_comm _ _
end PetrowYoungBlueAbel
end
#print axioms PetrowYoungBlueAbel.conditional_character_limit

#print axioms PetrowYoungBlueAbel.frozen_character_limit
