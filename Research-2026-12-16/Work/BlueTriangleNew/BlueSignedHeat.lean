import BlueReflectArea
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset MeasureTheory TriangleReflection
namespace BlueSignedHeat
noncomputable section
set_option maxHeartbeats 600000

def kernel (d t : ℝ) : ℝ := d / Real.sqrt Real.pi * Real.exp (-(d^2) * t^2)

theorem kernel_integrable (d : ℝ) : Integrable (kernel d) := by
  by_cases h : d = 0
  · rw [h, show kernel 0 = (0 : ℝ → ℝ) by ext t; simp [kernel]]
    exact integrable_zero _ _ _
  · exact (integrable_exp_neg_mul_sq (sq_pos_of_ne_zero h)).const_mul _

theorem kernel_integral (d : ℝ) :
    (∫ t : ℝ, kernel d t) =
    (if 0 ≤ d then (2 : ℝ) else 0) - 1 - (if d = 0 then 1 else 0) := by
  unfold kernel
  rw [integral_const_mul, integral_gaussian, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq_eq_abs]
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rcases lt_trichotomy d 0 with h | h | h
  · rw [ite_eq_right (not_le.mpr h), ite_eq_right h.ne, abs_of_neg h]
    have hz := h.ne
    field_simp
    ring
  · simp [h]; norm_num
  · rw [ite_eq_left h.le, ite_eq_right h.ne', abs_of_pos h]
    have hz := h.ne'
    field_simp
    ring

def band (N : ℤ) (f g : ℤ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Icc (-N) (N - -N), ∑ j ∈ Icc (-N) (N - -N),
    f i * g j * kernel ((N : ℝ) - i - j) t

theorem band_reflect (N : ℤ) (f : ℤ → ℝ) (t : ℝ) :
    band N f f t = 2 * band N (evenPart f N) (oddPart f N) t := by
  let s := Icc (-N) (N - -N)
  let B := fun i j : ℤ => f i * f j * kernel ((N : ℝ) - i - j) t
  have rr : (∑ i ∈ s, ∑ j ∈ s, B i j) =
      ∑ i ∈ s, ∑ j ∈ s, B (N-j) (N-i) := by
    rw [sum_comm]
    exact (reverse_sum (-N) N (fun j => ∑ i ∈ s, B i j)).trans
      (sum_congr rfl fun i _ => reverse_sum (-N) N (fun j => B j (N-i)))
  have e : (∑ i ∈ s, ∑ j ∈ s, B i j) =
      ∑ i ∈ s, ∑ j ∈ s, B (N-i) (N-j) := by
    rw [rr]
    exact sum_comm
  have p : (∑ i ∈ s, ∑ j ∈ s,
      f (N-i) * f j * kernel ((N : ℝ) - i - j) t) =
      (∑ i ∈ s, ∑ j ∈ s, f i * f (N-j) * kernel ((N : ℝ) - i - j) t) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show (N : ℝ) - j - i = (N : ℝ) - i - j by ring]
    ring
  have flip (i j : ℤ) : B (N-i) (N-j) =
      -(f (N-i) * f (N-j) * kernel ((N : ℝ) - i - j) t) := by
    dsimp [B]
    rw [show (N : ℝ) - ↑(N-i) - ↑(N-j) = -((N : ℝ) - i - j) by push_cast; ring]
    unfold kernel
    rw [neg_sq]
    ring
  simp_rw [flip] at e
  simp only [sum_neg_distrib] at e
  have eq : 4 * band N (evenPart f N) (oddPart f N) t =
      (∑ i ∈ s, ∑ j ∈ s, B i j) -
      (∑ i ∈ s, ∑ j ∈ s, f (N-i) * f (N-j) * kernel ((N : ℝ) - i - j) t) +
      ((∑ i ∈ s, ∑ j ∈ s, f (N-i) * f j * kernel ((N : ℝ) - i - j) t) -
       (∑ i ∈ s, ∑ j ∈ s, f i * f (N-j) * kernel ((N : ℝ) - i - j) t)) := by
    unfold band
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold evenPart oddPart
    dsimp [B]
    ring
  rw [p, sub_self, add_zero] at eq
  change (∑ i ∈ s, ∑ j ∈ s, B i j) = _
  linarith

theorem triangle_heat (N : ℤ) (f : ℤ → ℝ) :
    2 * (∑ i ∈ Icc (-N) (N - -N), ∑ j ∈ Icc (-N) (N - -N),
      if i+j ≤ N then f i * f j else 0) =
    (∑ i ∈ Icc (-N) (N - -N), f i)^2 +
    (∑ i ∈ Icc (-N) (N - -N), ∑ j ∈ Icc (-N) (N - -N),
      if i+j = N then f i * f j else 0) +
    2 * ∫ t : ℝ, band N (evenPart f N) (oddPart f N) t := by
  rw [← integral_const_mul, ← show band N f f = fun t => 2 * band N (evenPart f N) (oddPart f N) t from
    funext (band_reflect N f)]
  unfold band
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
       (kernel_integrable _).const_mul _))]
  simp only [sq, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (kernel_integrable _).const_mul _)]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, kernel_integral]
  have e1 : 0 ≤ (N : ℝ) - i - j ↔ i+j ≤ N := by
    rw [show (N : ℝ) - i - j = N - ((i : ℝ) + j) by ring, sub_nonneg]
    exact_mod_cast Iff.rfl
  have e2 : (N : ℝ) - i - j = 0 ↔ i+j = N := by
    rw [show (N : ℝ) - i - j = N - ((i : ℝ) + j) by ring, sub_eq_zero, eq_comm]
    exact_mod_cast Iff.rfl
  simp only [e1,e2]
  split_ifs <;> ring

#print axioms kernel_integral
#print axioms band_reflect
#print axioms triangle_heat
end
end BlueSignedHeat

