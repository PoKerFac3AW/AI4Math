import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite reflected triangle bands, without any analytic hypothesis.
Use c = N + h - 1 and a = 2*h. Integer indices avoid truncated subtraction.
The output is twice the oriented determinant on the very same index set. -/
open Finset
namespace TriangleReflection
noncomputable section

def evenPart (X : ℤ → ℝ) (c i : ℤ) := (X i + X (c-i))/2
def oddPart (X : ℤ → ℝ) (c i : ℤ) := (X i - X (c-i))/2
def area (P Q : ℤ → ℝ) (h i : ℤ) := Q i * P (i+h) - P i * Q (i+h)

theorem reverse_sum (a c : ℤ) (f : ℤ → ℝ) :
    ∑ i ∈ Icc a (c-a), f i = ∑ i ∈ Icc a (c-a), f (c-i) := by
  refine sum_bij' (fun i _ => c-i) (fun i _ => c-i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_Icc] at *; omega
  · intro i hi; rw [mem_Icc] at *; omega
  · intro i _; omega
  · intro i _; omega
  · intro i _; rw [show c-(c-i)=i by omega]

theorem pure_even (a c h : ℤ) (P : ℤ → ℝ) (hp : ∀ i, P (c-i) = P i) :
    ∑ i ∈ Icc a (c-a), P i * (P (i+h) - P (i-h)) = 0 := by
  have e := reverse_sum a c (fun i => P i * (P (i+h) - P (i-h)))
  have k (i : ℤ) : P (c-i) * (P (c-i+h) - P (c-i-h)) =
      -(P i * (P (i+h) - P (i-h))) := by
    rw [show c-i+h=c-(i-h) by omega, show c-i-h=c-(i+h) by omega, hp,hp,hp]; ring
  simp only [k, sum_neg_distrib] at e
  linarith

theorem pure_odd (a c h : ℤ) (Q : ℤ → ℝ) (hq : ∀ i, Q (c-i) = -Q i) :
    ∑ i ∈ Icc a (c-a), Q i * (Q (i+h) - Q (i-h)) = 0 := by
  have e := reverse_sum a c (fun i => Q i * (Q (i+h) - Q (i-h)))
  have k (i : ℤ) : Q (c-i) * (Q (c-i+h) - Q (c-i-h)) =
      -(Q i * (Q (i+h) - Q (i-h))) := by
    rw [show c-i+h=c-(i-h) by omega, show c-i-h=c-(i+h) by omega, hq,hq,hq]; ring
  simp only [k, sum_neg_distrib] at e
  linarith

theorem mixed (a c h : ℤ) (P Q : ℤ → ℝ) (hp : ∀ i, P (c-i) = P i)
    (hq : ∀ i, Q (c-i) = -Q i) :
    ∑ i ∈ Icc a (c-a), (Q i * (P (i+h) - P (i-h)) - P i * (Q (i+h) - Q (i-h))) =
    2 * ∑ i ∈ Icc a (c-a), area P Q h i := by
  have k (i : ℤ) : Q i * (P (i+h) - P (i-h)) - P i * (Q (i+h) - Q (i-h)) =
      area P Q h i + area P Q h (c-i) := by
    unfold area
    rw [show c-i+h=c-(i-h) by omega, hp,hp,hq,hq]; ring
  simp_rw [k]
  rw [sum_add_distrib, ← reverse_sum a c (area P Q h), two_mul]

theorem reflected_band (a c h : ℤ) (X : ℤ → ℝ) :
    ∑ i ∈ Icc a (c-a), X i * (X (c-(i+h)) - X (c-(i-h))) =
    2 * ∑ i ∈ Icc a (c-a), area (evenPart X c) (oddPart X c) h i := by
  let P := evenPart X c
  let Q := oddPart X c
  have hp (i : ℤ) : P (c-i) = P i := by
    unfold P evenPart
    rw [show c-(c-i)=i by omega]; ring
  have hq (i : ℤ) : Q (c-i) = -Q i := by
    unfold Q oddPart
    rw [show c-(c-i)=i by omega]; ring
  have decomp (i : ℤ) : X i * (X (c-(i+h)) - X (c-(i-h))) =
      P i * (P (i+h) - P (i-h)) - Q i * (Q (i+h) - Q (i-h)) +
      (Q i * (P (i+h) - P (i-h)) - P i * (Q (i+h) - Q (i-h))) := by
    unfold P Q evenPart oddPart
    ring
  simp_rw [decomp]
  rw [sum_add_distrib, sum_sub_distrib, pure_even a c h P hp, pure_odd a c h Q hq,
    mixed a c h P Q hp hq, sub_zero, zero_add]

theorem triangle_band (N h : ℤ) (X : ℤ → ℝ) :
    ∑ i ∈ Icc (2*h) (N-h-1), X i * (X (N-1-i) - X (N+2*h-1-i)) =
    2 * ∑ i ∈ Icc (2*h) (N-h-1), area (evenPart X (N+h-1)) (oddPart X (N+h-1)) h i := by
  have e := reflected_band (2*h) (N+h-1) h X
  simp only [show N+h-1-2*h=N-h-1 by omega, show ∀ i, N+h-1-(i+h)=N-1-i by intro; omega,
    show ∀ i, N+h-1-(i-h)=N+2*h-1-i by intro; omega] at e
  exact e

#print axioms pure_even
#print axioms pure_odd
#print axioms mixed
#print axioms triangle_band
end
end TriangleReflection