import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
open Finset
namespace CenteredTriangleBlue
noncomputable section
def tri (f g : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), f a * g b

theorem prefixForm (f g : ℕ → ℝ) (N : ℕ) :
    tri f g N = ∑ a ∈ Icc 1 N, f a * ∑ b ∈ Icc 1 (N-a), g b := by
  simp only [tri, mul_sum]

theorem box (f g : ℕ → ℝ) (N : ℕ) :
    tri f g N = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a+b ≤ N then f a * g b else 0 := by
  unfold tri
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_filter]
  have e : (Icc 1 N).filter (fun b => a+b ≤ N) = Icc 1 (N-a) := by
    ext b
    simp only [mem_filter, mem_Icc]
    omega
  rw [e]

theorem flip (f g : ℕ → ℝ) (N : ℕ) : tri f g N = tri g f N := by
  rw [box, box, sum_comm]
  simp only [Nat.add_comm, mul_comm]

theorem side (f : ℕ → ℝ) (N : ℕ) :
    tri f (fun _ => 1) N = ∑ a ∈ Icc 1 N, f a * ((N:ℝ)-a) := by
  rw [prefixForm]
  refine sum_congr rfl fun a ha => ?_
  simp [Nat.card_Icc, Nat.cast_sub (mem_Icc.mp ha).2]

theorem area (N : ℕ) :
    tri (fun _ => 1) (fun _ => 1) N = (N:ℝ) * (N-1) / 2 := by
  rw [side]
  simp only [one_mul]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N+1)]
    simp only [sub_self, add_zero, Nat.cast_succ]
    simp_rw [show ∀ a : ℕ, (N:ℝ)+1-a = (N-a)+1 from fun a => by ring]
    rw [sum_add_distrib, ih, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring

theorem centered (f : ℕ → ℝ) (N : ℕ) :
    tri (fun a => f a - 1) (fun a => f a - 1) N =
      tri f f N - 2 * (∑ a ∈ Icc 1 N, f a * ((N:ℝ)-a)) + (N:ℝ) * (N-1)/2 := by
  have h : tri (fun a => f a - 1) (fun a => f a - 1) N =
      tri f f N - tri f (fun _ => 1) N - tri (fun _ => 1) f N + tri (fun _ => 1) (fun _ => 1) N := by
    unfold tri
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    ring
  rw [h, flip (fun _ => 1) f, side, area]
  ring
#print axioms centered
end
end CenteredTriangleBlue
