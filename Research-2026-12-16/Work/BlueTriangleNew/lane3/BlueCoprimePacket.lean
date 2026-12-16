import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-! SmoothAsymmetricCoprime §D: exact finite statement at a fixed frequency.
No dependence on RH, GRH, oscillatory estimates, or specific packet coefficients. -/
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace BlueCoprimePacket

theorem weight (d e : ℕ) (hd : 0 < d) :
    (∑ s ∈ d.divisors, if s ∣ e then (μ s : ℂ) else 0) =
    if d.Coprime e then (1 : ℂ) else 0 := by
  have h : d.divisors.filter (fun s => s ∣ e) = (d.gcd e).divisors := by
    ext s
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hd.ne', (Nat.gcd_pos_of_pos_left e hd).ne']
  rw [← sum_filter, h]
  have t := congrArg (fun f : ArithmeticFunction ℤ => f (d.gcd e)) moebius_mul_coe_zeta
  rw [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at t
  rw [← Int.cast_sum, t]
  simp [Nat.Coprime]

theorem row (d E : ℕ) (V : ℕ → ℂ) (hd : 0 < d) :
    (∑ e ∈ Icc 1 E, if d.Coprime e then V e else 0) =
    ∑ s ∈ d.divisors, (μ s : ℂ) * ∑ e ∈ Icc 1 E, if s ∣ e then V e else 0 := by
  simp only [mul_sum]
  rw [sum_comm (s := d.divisors)]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_ite, mul_zero]
  have w := congrArg (fun z : ℂ => z * V e) (weight d e hd)
  simpa only [sum_mul, ite_mul, zero_mul, one_mul] using w.symm

theorem split (D : ℕ) (h : 1 ≤ D) (U : ℕ → ℂ) :
    (∑ d ∈ Icc 1 D, U d) = U 1 + ∑ d ∈ Icc 2 D, U d := by
  have t : Icc 1 D = insert 1 (Icc 2 D) := by
    ext d
    simp only [mem_insert, mem_Icc]
    omega
  rw [t, sum_insert (by simp)]

theorem packet (D E : ℕ) (hD : 1 ≤ D) (hE : 1 ≤ E) (U V : ℕ → ℂ) :
    (∑ d ∈ Icc 2 D, ∑ e ∈ Icc 2 E, if d.Coprime e then U d * V e else 0) =
    U 1 * V 1 - (∑ d ∈ Icc 1 D, U d) * V 1 +
    ∑ d ∈ Icc 2 D, U d * ∑ s ∈ d.divisors, (μ s : ℂ) *
         ∑ e ∈ Icc 1 E, if s ∣ e then V e else 0 := by
  have r (d : ℕ) (hd : d ∈ Icc 2 D) :
      (∑ e ∈ Icc 2 E, if d.Coprime e then U d * V e else 0) =
      U d * (∑ s ∈ d.divisors, (μ s : ℂ) *
         ∑ e ∈ Icc 1 E, if s ∣ e then V e else 0) - U d * V 1 := by
    rw [← row d E V (by have := (mem_Icc.mp hd).1; omega), split E hE]
    have hc : d.Coprime 1 := by simp [Nat.Coprime]
    simp only [mul_add, mul_sum, mul_ite, mul_zero]
    rw [if_pos hc, add_sub_cancel_left]
  rw [sum_congr rfl r, sum_sub_distrib, ← sum_mul, split D hD]
  ring

end BlueCoprimePacket
#print axioms BlueCoprimePacket.packet
