import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace BlueThreePhases
noncomputable section
set_option maxHeartbeats 800000

theorem identity (a b c : ℝ) :
    4*(Real.cos (b-a)^2 + Real.cos (c-a)^2 + Real.cos (c-b)^2) =
    3 + (Real.cos (2*a) + Real.cos (2*b) + Real.cos (2*c))^2 +
        (Real.sin (2*a) + Real.sin (2*b) + Real.sin (2*c))^2 := by
  have p (u v : ℝ) : 2 * Real.cos (u-v)^2 =
      1 + Real.cos (2*u)*Real.cos (2*v) + Real.sin (2*u)*Real.sin (2*v) := by
    rw [add_assoc, ← Real.cos_sub, ← mul_sub, Real.cos_two_mul]
    ring
  linarith only [p b a, p c a, p c b, Real.sin_sq_add_cos_sq (2*a),
    Real.sin_sq_add_cos_sq (2*b), Real.sin_sq_add_cos_sq (2*c)]

theorem lower (a b c : ℝ) :
    (3:ℝ)/4 ≤ |Real.cos (b-a)| + |Real.cos (c-a)| + |Real.cos (c-b)| := by
  have h (u : ℝ) : Real.cos u ^ 2 ≤ |Real.cos u| := by
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  linarith only [identity a b c, h (b-a), h (c-a), h (c-b),
    sq_nonneg (Real.cos (2*a) + Real.cos (2*b) + Real.cos (2*c)),
    sq_nonneg (Real.sin (2*a) + Real.sin (2*b) + Real.sin (2*c))]

variable {ι : Type*}
def avg (s : Finset ι) (m f : ι → ℝ) := ∑ i ∈ s, m i * f i

theorem avg_add (s : Finset ι) (m f g : ι → ℝ) :
    avg s m (fun i => f i + g i) = avg s m f + avg s m g := by
  simp [avg, mul_add, sum_add_distrib]

theorem avg_const (s : Finset ι) (m : ι → ℝ) (hm : ∑ i ∈ s, m i = 1) (a : ℝ) :
    avg s m (fun _ => a) = a := by
  unfold avg
  rw [← sum_mul, hm, one_mul]

theorem avg_le {s : Finset ι} {m f g : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (h : ∀ i, f i ≤ g i) : avg s m f ≤ avg s m g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hm i)

def pairs (s : Finset ι) (lo hi : ι → ℝ) (x : ι → ℝ) :=
  avg s lo (fun i => avg s hi (fun j => |Real.cos (x j - x i)|))

theorem weighted_lower (s : Finset ι) (m n p x : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hp : ∀ i, 0 ≤ p i)
    (hm1 : ∑ i ∈ s, m i = 1) (hn1 : ∑ i ∈ s, n i = 1) (hp1 : ∑ i ∈ s, p i = 1) :
    (3:ℝ)/4 ≤ pairs s m n x + pairs s m p x + pairs s n p x := by
  have hl (i j : ι) : (3:ℝ)/4 ≤ |Real.cos (x j-x i)| +
      avg s p (fun k => |Real.cos (x k-x i)|) + avg s p (fun k => |Real.cos (x k-x j)|) := by
    have h := avg_le (s:=s) (f:=fun _ => (3:ℝ)/4)
      (g:=fun k => |Real.cos (x j-x i)| + |Real.cos (x k-x i)| + |Real.cos (x k-x j)|)
      hp (fun k => lower (x i) (x j) (x k))
    rwa [avg_const s p hp1, avg_add, avg_add, avg_const s p hp1] at h
  have hl' (i : ι) : (3:ℝ)/4 ≤ avg s n (fun j => |Real.cos (x j-x i)|) +
      avg s p (fun k => |Real.cos (x k-x i)|) + pairs s n p x := by
    have h := avg_le (s:=s) (f:=fun _ => (3:ℝ)/4)
      (g:=fun j => |Real.cos (x j-x i)| + avg s p (fun k => |Real.cos (x k-x i)|) +
        avg s p (fun k => |Real.cos (x k-x j)|)) hn (hl i)
    rw [avg_const s n hn1, avg_add, avg_add, avg_const s n hn1] at h
    exact h
  have h := avg_le (s:=s) (f:=fun _ => (3:ℝ)/4)
    (g:=fun i => avg s n (fun j => |Real.cos (x j-x i)|) +
      avg s p (fun k => |Real.cos (x k-x i)|) + pairs s n p x) hm hl'
  rw [avg_const s m hm1, avg_add, avg_add, avg_const s m hm1] at h
  exact h

#print axioms identity
#print axioms lower
#print axioms weighted_lower
end
end BlueThreePhases

