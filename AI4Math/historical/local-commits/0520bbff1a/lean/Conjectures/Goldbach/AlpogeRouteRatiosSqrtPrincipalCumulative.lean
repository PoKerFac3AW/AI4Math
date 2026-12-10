import Mathlib

open Finset MeasureTheory
open scoped Interval

namespace SqrtPrincipalCumulative

private noncomputable def partialSum (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ range (⌊t⌋₊ + 1), a n

private noncomputable def weight (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * ArithmeticFunction.vonMangoldt n

private noncomputable def bulk (t : ℝ) : ℝ := (2/3) * t ^ (3/2 : ℝ)

private theorem partialSum_integrable (a : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 t) :
    IntervalIntegrable (fun x => g x * partialSum a x) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hg ⊢
  simpa only [partialSum, Nat.range_succ_eq_Icc_zero] using
    integrableOn_mul_sum_Icc a (a := 0) (b := t) (m := 0) le_rfl hg

private theorem partialSum_integral (a : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 t) :
    (∫ x in 0..t, g x * partialSum a x) =
      ∑ n ∈ range (⌊t⌋₊ + 1), a n * (∫ x in (n : ℝ)..t, g x) := by
  classical
  let s := range (⌊t⌋₊ + 1)
  let f := fun (n : ℕ) => (Set.Ici (n : ℝ)).indicator (fun x => a n * g x)
  have hf : ∀ n ∈ s, IntervalIntegrable (f n) volume 0 t := by
    intro n _
    exact ⟨((hg.const_mul (a n)).1).indicator measurableSet_Ici,
      ((hg.const_mul (a n)).2).indicator measurableSet_Ici⟩
  calc
    _ = ∫ x in 0..t, ∑ n ∈ s, f n x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le ht] at hx
      change g x * (∑ n ∈ range (⌊x⌋₊ + 1), a n) = ∑ n ∈ s, f n x
      simp only [f, Set.indicator_apply, Set.mem_Ici, mul_sum]
      rw [← Finset.sum_filter]
      have hs : s.filter (fun (n : ℕ) => (n : ℝ) ≤ x) = range (⌊x⌋₊ + 1) := by
        ext n
        simp only [s, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx.1,
          Nat.le_floor_iff ht]
        exact ⟨fun h => h.2, fun h => ⟨h.trans hx.2, h⟩⟩
      rw [hs]
      exact sum_congr rfl fun n _ => mul_comm _ _
    _ = ∑ n ∈ s, ∫ x in 0..t, f n x :=
      intervalIntegral.integral_finsetSum hf
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnt : (n : ℝ) ≤ t := (Nat.le_floor_iff ht).mp (Nat.lt_succ_iff.mp (mem_range.mp hn))
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      have hset : Set.Ici (n : ℝ) ∩ Set.Ioc 0 t =ᵐ[volume] Set.Ioc (n : ℝ) t := by
        have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (n : ℝ) := by
          rw [ae_iff]
          simp
        filter_upwards [hne] with x hx
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc]
        exact ⟨fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2.2⟩,
          fun h => ⟨h.1.le, hn0.trans_lt h.1, h.2⟩⟩
      rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hnt]
      change (∫ x in Set.Ioc 0 t, (Set.Ici (n : ℝ)).indicator (fun x => a n * g x) x) = _
      rw [MeasureTheory.integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        Measure.restrict_congr_set hset, MeasureTheory.integral_const_mul]

private theorem bulk_derivative (x : ℝ) : HasDerivAt bulk (Real.sqrt x) x := by
  unfold bulk
  have h := (Real.hasDerivAt_rpow_const (x := x) (p := (3/2 : ℝ)) (Or.inr (by norm_num))).const_mul (2/3)
  convert h using 1
  rw [Real.sqrt_eq_rpow, show (3/2 : ℝ) - 1 = 1/2 by norm_num]
  ring

private theorem invSqrt_integrable {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun x : ℝ => 1 / (2 * Real.sqrt x)) volume 0 t := by
  refine ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1/2)) :
    IntervalIntegrable (fun x : ℝ => x ^ (-(1/2) : ℝ)) volume 0 t).const_mul (1/2)).congr ?_
  intro x hx
  rw [Set.uIoc_of_le ht] at hx
  dsimp only
  rw [Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow]
  ring

private theorem invSqrt_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, 1 / (2 * Real.sqrt x)) = Real.sqrt b - Real.sqrt a := by
  calc
    _ = ∫ x in a..b, (1/2) * x ^ (-(1/2) : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      dsimp only
      rw [Real.rpow_neg (ha.trans hx.1), ← Real.sqrt_eq_rpow]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
        show (-(1/2) : ℝ) + 1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      ring

private theorem psi_partialSum (x : ℝ) : Chebyshev.psi x = partialSum ArithmeticFunction.vonMangoldt x := by
  rw [Chebyshev.psi_eq_sum_Icc, partialSum, Nat.range_succ_eq_Icc_zero]

private theorem weighted_identity {t : ℝ} (ht : 0 ≤ t) :
    partialSum weight t = Real.sqrt t * Chebyshev.psi t -
      ∫ x in 0..t, (1 / (2 * Real.sqrt x)) * Chebyshev.psi x := by
  simp_rw [psi_partialSum]
  rw [partialSum_integral ArithmeticFunction.vonMangoldt ht (invSqrt_integrable ht)]
  simp only [partialSum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  have hnt : (n : ℝ) ≤ t := (Nat.le_floor_iff ht).mp (Nat.lt_succ_iff.mp (mem_range.mp hn))
  rw [invSqrt_integral (Nat.cast_nonneg _) hnt, weight]
  ring

private theorem bulk_identity {t : ℝ} (ht : 0 ≤ t) :
    bulk t = Real.sqrt t * t -
      ∫ x in 0..t, (1 / (2 * Real.sqrt x)) * x := by
  have hpow (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x * x = x ^ (3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3/2 : ℝ) = 1/2 + 1 by norm_num,
      Real.rpow_add_of_nonneg hx (by norm_num) zero_le_one, Real.rpow_one]
  have hfun : (∫ x in 0..t, (1 / (2 * Real.sqrt x)) * x) =
      ∫ x in 0..t, (1/2) * x ^ (1/2 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ht] at hx
    by_cases h : x = 0
    · simp [h]
    · have hsq := Real.sq_sqrt hx.1
      have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne hx.1 (Ne.symm h))).ne'
      dsimp only
      rw [← Real.sqrt_eq_rpow]
      field_simp
      nlinarith
  rw [hpow t ht, hfun, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    show (1/2 : ℝ) + 1 = 3/2 by norm_num, Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0)]
  unfold bulk
  ring


private theorem weighted_error {t κ : ℝ} (ht : 0 ≤ t)
    (h : ∀ x ∈ Set.Icc 0 t, |Chebyshev.psi x - x| ≤ κ * Real.sqrt x) :
    |partialSum weight t - bulk t| ≤ (3/2) * κ * t := by
  let g := fun x : ℝ => 1 / (2 * Real.sqrt x)
  have hg : IntervalIntegrable g volume 0 t := invSqrt_integrable ht
  have hp : IntervalIntegrable (fun x => g x * Chebyshev.psi x) volume 0 t := by
    simp_rw [psi_partialSum]
    exact partialSum_integrable _ ht hg
  have hx : IntervalIntegrable (fun x => g x * x) volume 0 t :=
    hg.mul_continuousOn continuousOn_id
  have hd : IntervalIntegrable (fun x => g x * (Chebyshev.psi x - x)) volume 0 t := by
    simpa only [mul_sub] using hp.sub hx
  have heq : partialSum weight t - bulk t =
      Real.sqrt t * (Chebyshev.psi t - t) - ∫ x in 0..t, g x * (Chebyshev.psi x - x) := by
    rw [weighted_identity ht, bulk_identity ht]
    simp only [mul_sub, intervalIntegral.integral_sub hp hx]
    dsimp [g]
    ring
  have hi : |∫ x in 0..t, g x * (Chebyshev.psi x - x)| ≤ κ / 2 * t := by
    calc
      _ ≤ ∫ x in 0..t, |g x * (Chebyshev.psi x - x)| :=
        intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ _ in 0..t, κ / 2 := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo ht hd.abs intervalIntegrable_const
        intro x hx
        have hpos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
        rw [abs_mul, abs_of_nonneg (by dsimp [g]; positivity : 0 ≤ g x)]
        calc
          _ ≤ g x * (κ * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left (h x ⟨hx.1.le, hx.2.le⟩) (by dsimp [g]; positivity)
          _ = _ := by dsimp [g]; field_simp
      _ = _ := by simp; ring
  rw [heq]
  calc
    _ ≤ |Real.sqrt t * (Chebyshev.psi t - t)| +
        |∫ x in 0..t, g x * (Chebyshev.psi x - x)| := abs_sub _ _
    _ ≤ Real.sqrt t * (κ * Real.sqrt t) + κ / 2 * t := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
      exact add_le_add (mul_le_mul_of_nonneg_left (h t ⟨ht, le_rfl⟩) (Real.sqrt_nonneg t)) hi
    _ = _ := by
      rw [show Real.sqrt t * (κ * Real.sqrt t) = κ * (Real.sqrt t)^2 by ring, Real.sq_sqrt ht]
      ring


private theorem integral_bulk_linear {t : ℝ} (κ : ℝ) :
    (∫ x in 0..t, bulk x + (3/2) * κ * x) =
      (4/15) * t ^ (5/2 : ℝ) + (3/4) * κ * t^2 := by
  have h₁ : IntervalIntegrable bulk volume 0 t :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3/2)).const_mul _ |>.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x : ℝ => (3/2) * κ * x) volume 0 t :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h₁ h₂]
  unfold bulk
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    show (3/2 : ℝ) + 1 = 5/2 by norm_num, Real.zero_rpow (by norm_num : (5/2 : ℝ) ≠ 0),
    intervalIntegral.integral_const_mul, integral_id]
  ring

private theorem reflected_bulk_integral {t a : ℝ} :
    (∫ x in a..t, Real.sqrt (t-x)) = bulk (t-a) := by
  rw [intervalIntegral.integral_comp_sub_left (f := Real.sqrt) t, sub_self]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => bulk_derivative x)
    (Real.continuous_sqrt.intervalIntegrable _ _)]
  simp [bulk, Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0)]

private theorem weight_nonneg (n : ℕ) : 0 ≤ weight n :=
  mul_nonneg (Real.sqrt_nonneg _) ArithmeticFunction.vonMangoldt_nonneg


private theorem sqrt_moment {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in 0..t, x * Real.sqrt (t-x)) = (4/15) * t ^ (5/2 : ℝ) := by
  have hhalf : IntervalIntegrable (fun x : ℝ => x ^ (1/2 : ℝ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow (Or.inl (by norm_num))
  have hthree : IntervalIntegrable (fun x : ℝ => x ^ (3/2 : ℝ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow (Or.inl (by norm_num))
  calc
    _ = ∫ x in 0..t, (t-x) * Real.sqrt x := by
      simpa only [sub_sub_cancel, sub_self, sub_zero] using
        (intervalIntegral.integral_comp_sub_left
          (a := 0) (b := t) (f := fun x => (t-x) * Real.sqrt x) t)
    _ = ∫ x in 0..t, t * x ^ (1/2 : ℝ) - x ^ (3/2 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le ht] at hx
      dsimp only
      rw [Real.sqrt_eq_rpow, show (3/2 : ℝ) = 1 + 1/2 by norm_num,
        Real.rpow_add_of_nonneg hx.1 zero_le_one (by norm_num), Real.rpow_one]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (hhalf.const_mul t) hthree, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
      norm_num [Real.zero_rpow]
      rw [show (5/2 : ℝ) = 1 + 3/2 by norm_num, Real.rpow_add_of_nonneg ht zero_le_one (by norm_num),
        Real.rpow_one]
      ring

private theorem bulk_moment {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in 0..t, Real.sqrt (t-x) * bulk x) = (Real.pi/24) * t^3 := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  have hΓ : Real.Gamma (5/2) = (3/4) * Real.sqrt Real.pi := by
    rw [show (5/2 : ℝ) = 3/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3/2 : ℝ) = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hΓ' : Real.Gamma (3/2) = (1/2) * Real.sqrt Real.pi := by
    rw [show (3/2 : ℝ) = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hβ : Complex.betaIntegral (5/2) (3/2) = (Real.pi/16 : ℝ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num),
      show (5/2 : ℂ) + 3/2 = 4 by ring]
    have h4 : Complex.Gamma 4 = 6 := by
      convert Complex.Gamma_nat_eq_factorial 3 using 1 <;> norm_num [Nat.factorial_succ]
    have hcast (x : ℝ) : Complex.Gamma (x : ℂ) = (Real.Gamma x : ℂ) := Complex.Gamma_ofReal x
    rw [← show ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) by push_cast; rfl, hcast, hΓ,
      ← show ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by push_cast; rfl, hcast, hΓ', h4]
    push_cast
    have hsq : (↑(Real.sqrt Real.pi) : ℂ)^2 = (Real.pi : ℂ) := by
      exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    calc
      _ = (↑(Real.sqrt Real.pi) : ℂ)^2 / 16 := by ring
      _ = _ := by rw [hsq]
  have hscale := Complex.betaIntegral_scaled (5/2) (3/2) htpos
  rw [show (5/2 : ℂ) - 1 = 3/2 by ring, show (3/2 : ℂ) - 1 = 1/2 by ring,
    show (5/2 : ℂ) + 3/2 - 1 = (3 : ℕ) by norm_num, Complex.cpow_natCast, hβ] at hscale
  have hreal :
      (∫ x in 0..t, x ^ (3/2 : ℝ) * Real.sqrt (t-x)) = t^3 * (Real.pi/16) := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    push_cast
    push_cast at hscale
    rw [← hscale]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ht] at hx
    dsimp only
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.1,
      Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
    push_cast
    norm_num
  simp only [bulk]
  have hfun : (fun x : ℝ => Real.sqrt (t-x) * ((2/3) * x ^ (3/2 : ℝ))) =
      fun x => (2/3) * (x ^ (3/2 : ℝ) * Real.sqrt (t-x)) := by
    ext x
    ring
  rw [intervalIntegral.integral_congr (fun x _ => congrFun hfun x),
    intervalIntegral.integral_const_mul, hreal]
  ring


private theorem cumulative {t κ : ℝ} (ht : 0 ≤ t) (hκ : 0 ≤ κ)
    (hψ : ∀ x ∈ Set.Icc 0 t, |Chebyshev.psi x - x| ≤ κ * Real.sqrt x) :
    |(∑ n ∈ range (⌊t⌋₊+1), weight n * partialSum weight (t-n)) - (Real.pi/24)*t^3| ≤
      (4/5)*κ*t^(5/2 : ℝ)+(9/8)*κ^2*t^2 := by
  let s := range (⌊t⌋₊+1)
  let H := partialSum weight
  let g := fun x : ℝ => Real.sqrt (t-x)
  have hb (x : ℝ) (hx : x ∈ Set.Icc 0 t) := weighted_error (κ := κ) hx.1
    (fun y hy => hψ y ⟨hy.1, hy.2.trans hx.2⟩)
  have htmem (n : ℕ) (hn : n ∈ s) : (n : ℝ) ≤ t :=
    (Nat.le_floor_iff ht).mp (Nat.lt_succ_iff.mp (mem_range.mp hn))
  have hg : IntervalIntegrable g volume 0 t :=
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hG : IntervalIntegrable (fun x => g x * H x) volume 0 t := partialSum_integrable _ ht hg
  have hBc : Continuous bulk := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3/2)).const_mul _
  have hB : IntervalIntegrable (fun x => g x * bulk x) volume 0 t :=
    hg.mul_continuousOn hBc.continuousOn
  have hH : IntervalIntegrable H volume 0 t := by
    simpa only [one_mul] using partialSum_integrable weight ht
      (g := fun _ => 1) intervalIntegrable_const
  have hsum : (∑ n ∈ s, weight n * bulk (t-n)) = ∫ x in 0..t, g x * H x := by
    rw [partialSum_integral weight ht hg]
    apply sum_congr rfl
    intro n _
    rw [reflected_bulk_integral (t := t) (a := (n : ℝ))]
  have hm : (∑ n ∈ s, weight n * (t-n)) = ∫ x in 0..t, H x := by
    simpa only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] using
      (partialSum_integral weight ht (g := fun _ => 1) intervalIntegrable_const).symm
  have hHi : (∫ x in 0..t, H x) ≤ (4/15)*t^(5/2 : ℝ)+(3/4)*κ*t^2 := by
    rw [← integral_bulk_linear κ]
    apply intervalIntegral.integral_mono_on ht hH
      ((hBc.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    intro x hx
    change partialSum weight x ≤ bulk x + (3/2)*κ*x
    linarith [(abs_le.mp (hb x hx)).2]
  have hinner : |(∑ n ∈ s, weight n * H (t-n)) - (∑ n ∈ s, weight n * bulk (t-n))| ≤
      (3/2)*κ*((4/15)*t^(5/2 : ℝ)+(3/4)*κ*t^2) := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ s, |weight n * H (t-n) - weight n * bulk (t-n)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ s, ((3/2)*κ) * (weight n * (t-n)) := by
        apply sum_le_sum
        intro n hn
        rw [← mul_sub, abs_mul, abs_of_nonneg (weight_nonneg n)]
        have hx : t - (n : ℝ) ∈ Set.Icc 0 t :=
          ⟨sub_nonneg.mpr (htmem n hn), sub_le_self _ (Nat.cast_nonneg _)⟩
        calc
          _ ≤ weight n * ((3/2)*κ*(t-n)) := mul_le_mul_of_nonneg_left (hb _ hx) (weight_nonneg n)
          _ = _ := by ring
      _ = ((3/2)*κ) * (∫ x in 0..t, H x) := by rw [← mul_sum, hm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hHi (by positivity)
  have houter : |(∑ n ∈ s, weight n * bulk (t-n)) - (Real.pi/24)*t^3| ≤
      (3/2)*κ*((4/15)*t^(5/2 : ℝ)) := by
    rw [hsum, ← bulk_moment ht]
    change |(∫ x in 0..t, g x * H x) - (∫ x in 0..t, g x * bulk x)| ≤ _
    rw [← intervalIntegral.integral_sub hG hB]
    calc
      _ ≤ ∫ x in 0..t, |g x * H x - g x * bulk x| :=
        intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ x in 0..t, ((3/2)*κ)*(x * g x) := by
        apply intervalIntegral.integral_mono_on ht (hG.sub hB).abs
          ((continuous_const.mul (continuous_id.mul
            (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))).intervalIntegrable _ _)
        intro x hx
        have hgpos : 0 ≤ g x := Real.sqrt_nonneg _
        rw [← mul_sub, abs_mul, abs_of_nonneg hgpos]
        calc
          _ ≤ g x * ((3/2)*κ*x) := mul_le_mul_of_nonneg_left (hb x hx) hgpos
          _ = _ := by
            change g x * ((3/2)*κ*x) = ((3/2)*κ)*(x*g x)
            ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, sqrt_moment ht]
  calc
    _ ≤ _ := abs_sub_le _ (∑ n ∈ s, weight n * bulk (t-n)) _
    _ ≤ _ := add_le_add hinner houter
    _ = _ := by ring

end SqrtPrincipalCumulative

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalCumulative : (by
  classical
  exact
    let ψError := fun K : ℝ =>
      ∀ x : ℝ, 0 ≤ x →
        |Chebyshev.psi x-x| ≤ K*Real.sqrt x*(1+Real.log (1+x))^2
    let S := fun t : ℝ =>
      ∑ m ∈ Finset.range (⌊t⌋₊+1), ∑ n ∈ Finset.range (⌊t⌋₊+1-m),
        (Real.sqrt (m : ℝ)*ArithmeticFunction.vonMangoldt m)*
          (Real.sqrt (n : ℝ)*ArithmeticFunction.vonMangoldt n)
    ∀ K : ℝ, 0 ≤ K → ψError K → ∀ t : ℝ, 0 ≤ t →
      let κ := K*(1+Real.log (1+t))^2
      |S t - (Real.pi/24)*t^3| ≤
        (4/5)*κ*t^(5/2 : ℝ)+(9/8)*κ^2*t^2) := by
  classical
  dsimp only
  intro K hK hψ t ht
  let κ := K * (1 + Real.log (1+t))^2
  have hκ : 0 ≤ κ := mul_nonneg hK (sq_nonneg _)
  have hxψ (x : ℝ) (hx : x ∈ Set.Icc 0 t) :
      |Chebyshev.psi x-x| ≤ κ * Real.sqrt x := by
    have hl := Real.log_le_log (by linarith [hx.1] : 0 < 1+x) (by linarith [hx.2] : 1+x ≤ 1+t)
    have hn := Real.log_nonneg (by linarith [hx.1] : 1 ≤ 1+x)
    calc
      _ ≤ _ := hψ x hx.1
      _ ≤ _ := by
        dsimp [κ]
        rw [mul_right_comm K ((1 + Real.log (1+t))^2) (Real.sqrt x)]
        gcongr 2
        linarith
  have hsum :
      (∑ m ∈ range (⌊t⌋₊+1), ∑ n ∈ range (⌊t⌋₊+1-m),
        SqrtPrincipalCumulative.weight m * SqrtPrincipalCumulative.weight n) =
      ∑ m ∈ range (⌊t⌋₊+1), SqrtPrincipalCumulative.weight m *
        SqrtPrincipalCumulative.partialSum SqrtPrincipalCumulative.weight (t-m) := by
    apply sum_congr rfl
    intro m hm
    have hm' := mem_range.mp hm
    rw [SqrtPrincipalCumulative.partialSum, Nat.floor_sub_natCast, mul_sum]
    have hlen : ⌊t⌋₊ + 1 - m = ⌊t⌋₊ - m + 1 := by omega
    rw [hlen]
  change |(∑ m ∈ range (⌊t⌋₊+1), ∑ n ∈ range (⌊t⌋₊+1-m),
    SqrtPrincipalCumulative.weight m * SqrtPrincipalCumulative.weight n) - (Real.pi/24)*t^3| ≤ _
  rw [hsum]
  exact SqrtPrincipalCumulative.cumulative ht hκ hxψ

