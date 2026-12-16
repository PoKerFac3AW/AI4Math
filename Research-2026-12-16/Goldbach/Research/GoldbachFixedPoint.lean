import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace GoldbachFixedPoint

theorem log_increment (u : ℝ) (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  have hLower : u - u ^ 2 / 2 ≤ 2 * u / (u + 2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [pow_nonneg hu 3]
  have hUpper := Real.log_le_sub_one_of_pos (show 0 < 1 + u by positivity)
  exact ⟨hLower.trans (Real.le_log_one_add_of_nonneg hu), by linarith only [hUpper]⟩

private noncomputable def logSeries (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range n, 2 * t ^ (2 * j + 1) / (2 * j + 1 : ℕ)

theorem log_series_24 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 3) :
    logSeries 24 t ≤ Real.log ((1 + t) / (1 - t)) ∧
      Real.log ((1 + t) / (1 - t)) ≤ logSeries 24 t + 1 / 2 ^ (44 : ℕ) := by
  have ht1 : t < 1 := by linarith
  have hLower := Real.sum_range_le_log_div ht ht1 24
  have hUpper := Real.log_div_le_sum_range_add ht ht1 24
  have hPartial : logSeries 24 t = (2 : ℝ) *
      ∑ j ∈ range 24, t ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    unfold logSeries
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_div_assoc]
  have hPow : t ^ 49 ≤ (1 / 3 : ℝ) ^ 49 := pow_le_pow_left₀ ht ht' _
  have hSquare : t ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ ht ht' _
  have hPos : 0 < 1 - t ^ 2 := by linarith
  have hRemainder : 2 * (t ^ 49 / (1 - t ^ 2)) ≤ 1 / 2 ^ (44 : ℕ) := by
    calc
      _ ≤ 2 * ((1 / 3 : ℝ) ^ 49 / (1 - t ^ 2)) := by gcongr
      _ ≤ 2 * ((1 / 3 : ℝ) ^ 49 / (1 - (1 / 3 : ℝ) ^ 2)) := by
        gcongr
      _ ≤ _ := by norm_num
  rw [hPartial]
  constructor
  · linarith only [hLower]
  · norm_num at hUpper
    linarith only [hUpper, hRemainder]

def scale : ℕ := 2 ^ 44

abbrev Bounds := ℕ × ℕ

def ceilDiv (x d : ℕ) : ℕ := (x + (d - 1)) / d

def enclose (bounds : Bounds) (x : ℝ) : Prop :=
  (bounds.1 : ℝ) ≤ (scale : ℝ) * x ∧ (scale : ℝ) * x ≤ (bounds.2 : ℝ)

def add (x y : Bounds) : Bounds := (x.1 + y.1, x.2 + y.2)

def multiply (x y : Bounds) : Bounds :=
  (x.1 * y.1 / scale, ceilDiv (x.2 * y.2) scale)

def seriesTerm (x : Bounds) (d : ℕ) : Bounds :=
  (2 * x.1 / d, ceilDiv (2 * x.2) d)

private theorem scale_pos : 0 < scale := by decide

private theorem nat_le_ceilDiv_mul (x d : ℕ) (hd : 0 < d) : x ≤ ceilDiv x d * d := by
  unfold ceilDiv
  have hRem := Nat.mod_lt (x + (d - 1)) hd
  have hDecomp := Nat.mod_add_div (x + (d - 1)) d
  rw [Nat.mul_comm d] at hDecomp
  omega

theorem add_sound {a b : Bounds} {x y : ℝ} (ha : enclose a x) (hb : enclose b y) :
    enclose (add a b) (x + y) := by
  unfold enclose add at *
  simp only [Nat.cast_add]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

theorem multiply_sound {a b : Bounds} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : enclose a x) (hb : enclose b y) : enclose (multiply a b) (x * y) := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hFloor : (((a.1 * b.1 / scale : ℕ) : ℝ) * scale) ≤ (a.1 : ℝ) * b.1 := by
    exact_mod_cast Nat.div_mul_le_self (a.1 * b.1) scale
  have hCeil : (a.2 : ℝ) * b.2 ≤ ((ceilDiv (a.2 * b.2) scale : ℕ) : ℝ) * scale := by
    exact_mod_cast nat_le_ceilDiv_mul (a.2 * b.2) scale scale_pos
  have hLo := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) (mul_nonneg hs.le hx)
  have hHi := mul_le_mul ha.2 hb.2 (mul_nonneg hs.le hy) (Nat.cast_nonneg _)
  change ((a.1 * b.1 / scale : ℕ) : ℝ) ≤ (scale : ℝ) * (x * y) ∧
    (scale : ℝ) * (x * y) ≤ ((ceilDiv (a.2 * b.2) scale : ℕ) : ℝ)
  constructor
  · apply le_of_mul_le_mul_right _ hs
    exact hFloor.trans (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hLo)
  · apply le_of_mul_le_mul_right _ hs
    exact (show (scale : ℝ) * (x * y) * scale ≤ (a.2 : ℝ) * b.2 by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hHi).trans hCeil

theorem seriesTerm_sound {a : Bounds} {x : ℝ} (d : ℕ) (hd : 0 < d) (ha : enclose a x) :
    enclose (seriesTerm a d) (2 * x / d) := by
  have hdReal : (0 : ℝ) < d := by exact_mod_cast hd
  have hFloor : (((2 * a.1 / d : ℕ) : ℝ) * d) ≤ 2 * (a.1 : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (2 * a.1) d
  have hCeil : 2 * (a.2 : ℝ) ≤ ((ceilDiv (2 * a.2) d : ℕ) : ℝ) * d := by
    exact_mod_cast nat_le_ceilDiv_mul (2 * a.2) d hd
  unfold enclose seriesTerm
  simp only [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hdReal).mpr
    exact hFloor.trans (by linarith only [ha.1])
  · apply (div_le_iff₀ hdReal).mpr
    exact (show (scale : ℝ) * (2 * x) ≤ 2 * (a.2 : ℝ) by linarith only [ha.2]).trans hCeil

def ratioBounds (n d : ℕ) : Bounds := (n * scale / d, ceilDiv (n * scale) d)

theorem ratioBounds_sound (n d : ℕ) (hd : 0 < d) :
    enclose (ratioBounds n d) ((n : ℝ) / d) := by
  have hdReal : (0 : ℝ) < d := by exact_mod_cast hd
  have hFloor : (((n * scale / d : ℕ) : ℝ) * d) ≤ (n : ℝ) * scale := by
    exact_mod_cast Nat.div_mul_le_self (n * scale) d
  have hCeil : (n : ℝ) * scale ≤ ((ceilDiv (n * scale) d : ℕ) : ℝ) * d := by
    exact_mod_cast nat_le_ceilDiv_mul (n * scale) d hd
  unfold enclose ratioBounds
  simp only [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hdReal).mpr
    simpa only [mul_comm (scale : ℝ) (n : ℝ)] using hFloor
  · apply (div_le_iff₀ hdReal).mpr
    simpa only [mul_comm (scale : ℝ) (n : ℝ)] using hCeil

def seriesAcc (t square : Bounds) : ℕ → Bounds × Bounds
  | 0 => (t, (0, 0))
  | j + 1 =>
    let prev := seriesAcc t square j
    (multiply prev.1 square, add prev.2 (seriesTerm prev.1 (2 * j + 1)))

theorem seriesAcc_sound {t square : Bounds} {x : ℝ} (hx : 0 ≤ x)
    (ht : enclose t x) (hsq : enclose square (x ^ 2)) (j : ℕ) :
    enclose (seriesAcc t square j).1 (x ^ (2 * j + 1)) ∧
      enclose (seriesAcc t square j).2 (logSeries j x) := by
  induction j with
  | zero => simpa [seriesAcc, logSeries, enclose] using ht
  | succ j ih =>
    simp only [seriesAcc]
    constructor
    · rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]
      exact multiply_sound (pow_nonneg hx _) (sq_nonneg _) ih.1 hsq
    · rw [logSeries, Finset.sum_range_succ]
      exact add_sound ih.2 (seriesTerm_sound _ (by omega) ih.1)

def logRatio (n d : ℕ) : Bounds :=
  let t := ratioBounds n d
  let result := (seriesAcc t (multiply t t) 24).2
  (result.1, result.2 + 1)

set_option maxRecDepth 4096 in
theorem logRatio_sound (n d : ℕ) (hd : 0 < d) (hThird : 3 * n ≤ d) :
    let t : ℝ := (n : ℝ) / d
    enclose (logRatio n d) (Real.log ((1 + t) / (1 - t))) := by
  let t : ℝ := (n : ℝ) / d
  have hdReal : (0 : ℝ) < d := by exact_mod_cast hd
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hdReal.le
  have hThirdReal : 3 * (n : ℝ) ≤ d := by exact_mod_cast hThird
  have ht' : t ≤ 1 / 3 := by
    apply (div_le_iff₀ hdReal).mpr
    linarith only [hThirdReal]
  have hStart := ratioBounds_sound n d hd
  have hSquare : enclose (multiply (ratioBounds n d) (ratioBounds n d)) (t ^ 2) := by
    rw [pow_two]
    exact multiply_sound ht ht hStart hStart
  have hResult := (seriesAcc_sound ht hStart hSquare 24).2
  have hMath := log_series_24 ht ht'
  have hScale : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hUnit : (scale : ℝ) * (1 / 2 ^ (44 : ℕ)) = 1 := by norm_num [scale]
  unfold enclose logRatio
  constructor
  · exact hResult.1.trans (mul_le_mul_of_nonneg_left hMath.1 hScale.le)
  · simp only [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (scale : ℝ) * (logSeries 24 t + 1 / 2 ^ (44 : ℕ)) :=
        mul_le_mul_of_nonneg_left hMath.2 hScale.le
      _ ≤ _ := by rw [mul_add, hUnit]; exact add_le_add_left hResult.2 _

def scaleBy (k : ℕ) (x : Bounds) : Bounds := (k * x.1, k * x.2)

theorem scaleBy_sound (k : ℕ) {box : Bounds} {x : ℝ} (h : enclose box x) :
    enclose (scaleBy k box) ((k : ℝ) * x) := by
  unfold scaleBy enclose at *
  simp only [Nat.cast_mul]
  rw [mul_left_comm (scale : ℝ) (k : ℝ) x]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)⟩

def logDyadic (n e : ℕ) : Bounds :=
  let b := 2 ^ e
  add (scaleBy e (logRatio 1 3)) (logRatio (n - b) (n + b))

set_option maxRecDepth 4096 in
theorem logDyadic_sound (n e : ℕ) (hLo : 2 ^ e ≤ n) (hHi : n ≤ 2 * 2 ^ e) :
    enclose (logDyadic n e) (Real.log (n : ℝ)) := by
  let b : ℕ := 2 ^ e
  change b ≤ n at hLo
  change n ≤ 2 * b at hHi
  have hb : 0 < b := by dsimp [b]; positivity
  have hn : 0 < n := hb.trans_le hLo
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hTwo := logRatio_sound 1 3 (by decide) (by decide)
  change enclose (logRatio 1 3) (Real.log ((1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3))) at hTwo
  rw [show (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 by norm_num] at hTwo
  have hCore := logRatio_sound (n - b) (n + b) (by omega) (by omega)
  let t : ℝ := ((n - b : ℕ) : ℝ) / ((n + b : ℕ) : ℝ)
  change enclose (logRatio (n - b) (n + b)) (Real.log ((1 + t) / (1 - t))) at hCore
  have hDen : (n : ℝ) + b ≠ 0 := by positivity
  have hArgument : (1 + t) / (1 - t) = (n : ℝ) / b := by
    dsimp [t]
    rw [Nat.cast_sub hLo, Nat.cast_add]
    have hNonzero : 1 - ((n : ℝ) - b) / ((n : ℝ) + b) ≠ 0 := by
      intro h
      field_simp [hDen] at h
      linarith
    field_simp [hDen, hbR.ne', hNonzero]
    ring
  rw [hArgument] at hCore
  have hLog : (e : ℝ) * Real.log 2 + Real.log ((n : ℝ) / b) = Real.log (n : ℝ) := by
    have hLogBase : Real.log (b : ℝ) = (e : ℝ) * Real.log 2 := by
      have hCast : (b : ℝ) = (2 : ℝ) ^ e := by dsimp [b]; exact_mod_cast rfl
      rw [hCast, Real.log_pow]
    rw [← hLogBase, ← Real.log_mul hbR.ne' (div_ne_zero hnR.ne' hbR.ne')]
    congr 1
    field_simp [hbR.ne']
  rw [← hLog]
  exact add_sound (scaleBy_sound e hTwo) hCore

theorem weighted_log_bounds (s : Finset ℕ) {a b : ℝ} (ha : 0 < a)
    (inside : ∀ n ∈ s, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b) :
    (s.card : ℝ) * (Real.log a - ((b - a) / a) ^ 2 / 2) +
        (∑ n ∈ s, ((n : ℝ) - a)) / a ≤ ∑ n ∈ s, Real.log (n : ℝ) ∧
    (∑ n ∈ s, Real.log (n : ℝ)) ≤ (s.card : ℝ) * Real.log a +
        (∑ n ∈ s, ((n : ℝ) - a)) / a := by
  have pointwise (n : ℕ) (hn : n ∈ s) :
      Real.log a - ((b - a) / a) ^ 2 / 2 + ((n : ℝ) - a) / a ≤ Real.log (n : ℝ) ∧
        Real.log (n : ℝ) ≤ Real.log a + ((n : ℝ) - a) / a := by
    let t := ((n : ℝ) - a) / a
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (inside n hn).1) ha.le
    have htLe : t ≤ (b - a) / a :=
      div_le_div_of_nonneg_right (sub_le_sub_right (inside n hn).2 a) ha.le
    have hSquare : t ^ 2 ≤ ((b - a) / a) ^ 2 := pow_le_pow_left₀ ht htLe _
    have hTpos : 0 < 1 + t := by positivity
    have hArgument : a * (1 + t) = (n : ℝ) := by
      dsimp [t]
      field_simp [ha.ne']
      ring
    have hLogEq : Real.log (n : ℝ) = Real.log a + Real.log (1 + t) := by
      rw [← hArgument, Real.log_mul ha.ne' hTpos.ne']
    rw [hLogEq]
    have hInterval := log_increment t ht
    change Real.log a - ((b - a) / a) ^ 2 / 2 + t ≤ Real.log a + Real.log (1 + t) ∧
      Real.log a + Real.log (1 + t) ≤ Real.log a + t
    constructor <;> linarith only [hSquare, hInterval.1, hInterval.2]
  constructor
  · have h := Finset.sum_le_sum (fun n hn => (pointwise n hn).1)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
      Finset.sum_mul] using h
  · have h := Finset.sum_le_sum (fun n hn => (pointwise n hn).2)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
      Finset.sum_mul] using h

#print axioms GoldbachFixedPoint.log_series_24
#print axioms GoldbachFixedPoint.multiply_sound
#print axioms GoldbachFixedPoint.logRatio_sound
#print axioms GoldbachFixedPoint.logDyadic_sound
#print axioms GoldbachFixedPoint.weighted_log_bounds

set_option maxRecDepth 12000 in
theorem firstCell_log_checked :
    logDyadic 100000000000 36 = (445582558729294, 445582558730293) ∧
      logDyadic 100000004096 36 = (445582559449871, 445582559450871) := by
  decide +kernel

theorem firstCell_log_bounds :
    enclose (445582558729294, 445582558730293) (Real.log (100000000000 : ℝ)) ∧
      enclose (445582559449871, 445582559450871) (Real.log (100000004096 : ℝ)) := by
  have hLower := logDyadic_sound 100000000000 36 (by decide) (by decide)
  have hUpper := logDyadic_sound 100000004096 36 (by decide) (by decide)
  rw [firstCell_log_checked.1] at hLower
  rw [firstCell_log_checked.2] at hUpper
  exact ⟨hLower, hUpper⟩

#print axioms GoldbachFixedPoint.firstCell_log_bounds
