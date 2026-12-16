import Mathlib
open Finset ArithmeticFunction MeasureTheory
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace BlueVaughanFactored
noncomputable section

abbrev AF := ArithmeticFunction ℝ

def logCut (u₀ u₁ : ℝ) : AF :=
  ⟨fun n => (μ : AF) n * (max 0 (Real.log (u₁ / n)) -
     max 0 (Real.log (u₀ / n))) / Real.log (u₁ / u₀), by simp⟩

def low (v : ℕ) : AF :=
  ⟨fun n => if n ≤ v then vonMangoldt n else 0, by simp⟩

def first (a : AF) (v : ℕ) : AF :=
  a * ArithmeticFunction.log - a * low v * ζ - ζ + low v

def tail (a : AF) (v : ℕ) : AF :=
  ((μ : AF) - a) * ((vonMangoldt - low v) * ζ)

theorem split_af (a : AF) (v : ℕ) :
    first a v + tail a v = vonMangoldt - (ζ : AF) := by
  unfold first tail
  rw [← vonMangoldt_mul_zeta]
  have h : (μ : AF) * (ζ : AF) = 1 := coe_moebius_mul_coe_zeta
  linear_combination (vonMangoldt - low v) * h

def packet (N : ℕ) (w : ℝ → ℕ → ℂ) (a : AF) (m : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, (a n : ℂ) * w m n

theorem packet_add (N : ℕ) (w : ℝ → ℕ → ℂ) (a b : AF) (m : ℝ) :
    packet N w (a+b) m = packet N w a m + packet N w b m := by
  simp [packet, add_mul, sum_add_distrib]

theorem signed_remainder (N v : ℕ) (u₀ u₁ : ℝ)
    (w : ℝ → ℕ → ℂ) (h : ℝ → ℂ)
    (hi : Integrable (fun m => h m * packet N w (first (logCut u₀ u₁) v) m ^ 2))
    (ht : Integrable (fun m => h m * packet N w (tail (logCut u₀ u₁) v) m *
      (packet N w (tail (logCut u₀ u₁) v) m + 2 * packet N w (first (logCut u₀ u₁) v) m))) :
    (∫ m, h m * packet N w (vonMangoldt - (ζ : AF)) m ^ 2) -
    (∫ m, h m * packet N w (tail (logCut u₀ u₁) v) m *
      (packet N w (tail (logCut u₀ u₁) v) m + 2 * packet N w (first (logCut u₀ u₁) v) m)) =
    ∫ m, h m * packet N w (first (logCut u₀ u₁) v) m ^ 2 := by
  apply sub_eq_iff_eq_add.mpr
  rw [← integral_add hi ht]
  apply integral_congr_ae
  filter_upwards with m
  rw [← split_af (logCut u₀ u₁) v, packet_add]
  ring

theorem di_margins (l j u v e : ℝ) (he : 0 < e)
    (hl : l ≤ 3/5 - 2*e) (hj : j ≤ 2/5 - e)
    (hu : u ≤ 1/5 - e) (hv : v ≤ 1/5 - e) :
    let a := max u v
    let b := max l (2*v)
    (l+j)/2 ≤ 1/2-e ∧
    (2*a+l+j+b)/4 ≤ 1/2-e ∧
    (a+u+2*v+2*j)/4 ≤ 1/2-e := by
  have ha : max u v ≤ 1/5-e := max_le hu hv
  have hb : max l (2*v) ≤ 3/5-2*e := max_le hl (by linarith)
  dsimp
  exact ⟨by linarith, by linarith, by linarith⟩

end
end BlueVaughanFactored
#print axioms BlueVaughanFactored.split_af
#print axioms BlueVaughanFactored.signed_remainder
#print axioms BlueVaughanFactored.di_margins
