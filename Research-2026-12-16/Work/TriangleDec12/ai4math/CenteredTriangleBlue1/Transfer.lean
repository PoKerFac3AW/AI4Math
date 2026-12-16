import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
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
theorem diagonal (f g : ℕ → ℝ) (N : ℕ) :
    tri f g N = ∑ n ∈ Icc 1 N, ∑ a ∈ Icc 1 (n-1), f a * g (n-a) := by
  induction N with
  | zero => simp [tri]
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N+1), ← ih, Nat.add_sub_cancel]
    unfold tri
    rw [sum_Icc_succ_top (by omega : 1 ≤ N+1), Nat.sub_self]
    simp only [show Icc (1:ℕ) 0 = ∅ from by simp, sum_empty, add_zero]
    rw [←sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    have h := (mem_Icc.mp ha).2
    rw [show N+1-a = N-a+1 by omega, sum_Icc_succ_top (by omega : 1 ≤ N-a+1)]

theorem frozen_expansion (N : ℕ) :
    let f := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ)
    let z := fun n : ℕ => f n - (1:ℝ)
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b) =
      (∑ n ∈ Icc 1 N, ∑ a ∈ Icc 1 (n-1), f a * f (n-a))
        - 2 * (∑ a ∈ Icc 1 N, f a * ((N:ℝ)-a)) + (N:ℝ) * (N-1)/2 := by
  intro f z
  exact (centered f N).trans (by rw [diagonal])

theorem transfer
    (h : RiemannHypothesis → ∃ (Z : ℕ → ℝ) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧
      ∀ N : ℕ, 2 ≤ N →
      let f := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ)
      |(∑ n ∈ Icc 1 N, ∑ a ∈ Icc 1 (n-1), f a * f (n-a)) -
        ((N:ℝ)^2/2 - 2 * Z N)| ≤ A * (N:ℝ) * Real.log (N:ℝ)^2 ∧
      |(∑ a ∈ Icc 1 N, f a * ((N:ℝ)-a)) - ((N:ℝ)^2/2 - Z N)| ≤
        B * (N:ℝ) * Real.log (N:ℝ)^2) :
    let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ)
    RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b| ≤ C*(N : ℝ)*(Real.log (N : ℝ))^2 := by
  intro z hr
  obtain ⟨Z, A, B, hA, hB, hZ⟩ := h hr
  refine ⟨A + 2*B + 2, by positivity, ?_⟩
  intro N hN
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hlog : (1:ℝ)/2 ≤ Real.log N := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ)<2) hn]
  have hl2 : (1:ℝ)/4 ≤ (Real.log N)^2 := by nlinarith
  have hl := mul_le_mul_of_nonneg_left hl2 (show (0:ℝ) ≤ N by positivity)
  obtain ⟨h₁, h₂⟩ := hZ N hN
  rw [show (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b) = _ from frozen_expansion N]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith
#print axioms transfer
end
end CenteredTriangleBlue
