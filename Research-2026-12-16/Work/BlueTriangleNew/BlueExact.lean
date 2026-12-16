import Mathlib
open Finset ArithmeticFunction MeasureTheory
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace BlueExact
noncomputable section
abbrev AF := ArithmeticFunction ℝ
def cut (D : ℕ) (f : AF) : AF :=
  ⟨fun n => if n ≤ D then f n else 0, by simp⟩
def first (U V : ℕ) : AF :=
  cut U μ * ArithmeticFunction.log - cut U μ * cut V vonMangoldt * ζ - ζ + cut V vonMangoldt
def second (U V : ℕ) : AF :=
  ((μ : AF) - cut U μ) * ((vonMangoldt - cut V vonMangoldt) * ζ)
theorem exact_AF (U V : ℕ) :
    first U V + second U V = vonMangoldt - (ζ : AF) := by
  unfold first second
  rw [← vonMangoldt_mul_zeta]
  have h : (μ : AF) * (ζ : AF) = 1 := coe_moebius_mul_coe_zeta
  linear_combination (vonMangoldt - cut V vonMangoldt) * h

def f (n : ℕ) := vonMangoldt n - (1:ℝ)
theorem exact_nat (U V n : ℕ) (hn : 1 ≤ n) :
    f n = first U V n + second U V n := by
  have h := congrArg (fun a : AF => a n) (exact_AF U V)
  have nz : n ≠ 0 := by omega
  simpa [f,nz] using h.symm

def tri (N : ℕ) (x y : ℕ → ℝ) :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), x a*y b
def mixed (N U V : ℕ) :=
  tri N f (first U V) + tri N (first U V) f - tri N (first U V) (first U V)
theorem split_tri (N U V : ℕ) :
    tri N f f = tri N (second U V) (second U V) + mixed N U V := by
  unfold mixed tri
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [exact_nat U V a (mem_Icc.mp ha).1, exact_nat U V b (mem_Icc.mp hb).1]
  ring
def wave (N : ℕ) (w : ℝ → ℕ → ℂ) (x : ℕ → ℝ) (m : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, (x n : ℂ)*w m n

theorem packet (N U V : ℕ) (w : ℝ → ℕ → ℂ) (h : ℝ → ℂ)
    (hi : Integrable (fun m => h m * wave N w (second U V) m ^ 2))
    (hc : Integrable (fun m => h m * (2*wave N w f m * wave N w (first U V) m -
       wave N w (first U V) m ^ 2))) :
    (∫ m, h m * wave N w f m ^ 2) =
    (∫ m, h m * wave N w (second U V) m ^ 2) +
    ∫ m, h m * (2*wave N w f m * wave N w (first U V) m -
       wave N w (first U V) m ^ 2) := by
  rw [← integral_add hi hc]
  apply integral_congr_ae
  filter_upwards with m
  have t : wave N w f m = wave N w (first U V) m + wave N w (second U V) m := by
    unfold wave
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    rw [exact_nat U V n (mem_Icc.mp hn).1,Complex.ofReal_add,add_mul]
  change h m * wave N w f m ^ 2 = h m * wave N w (second U V) m ^ 2 +
    h m * (2*wave N w f m * wave N w (first U V) m - wave N w (first U V) m ^ 2)
  rw [t]
  ring

theorem rh_bridge (U V : ℕ → ℕ)
    (bounds : RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |tri N (second (U N) (V N)) (second (U N) (V N))| +
      |mixed N (U N) (V N)| ≤ C*N*(Real.log N)^2) :
    RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
      (vonMangoldt a - 1) * (vonMangoldt b - 1)| ≤ C*N*(Real.log N)^2 := by
  intro rh
  obtain ⟨C,hc,h⟩ := bounds rh
  refine ⟨C,hc,fun N hn => ?_⟩
  change |tri N f f| ≤ _
  rw [split_tri N (U N) (V N)]
  exact (abs_add_le _ _).trans (h N hn)
end
end BlueExact
#print axioms BlueExact.split_tri
#print axioms BlueExact.packet
#print axioms BlueExact.rh_bridge
