import Mathlib

namespace BlueDyadicAH
open Finset
noncomputable section

def diff (f : ℕ → ℝ) (n d : ℕ) := f (n+2*d) - 2*f (n+d) + f n

theorem reverse_id (f : ℕ → ℝ) (n d r : ℕ) (hr : r ≤ d) (hn : r ≤ n) :
    2*diff f n d = diff f (n-r) (d+r) + diff f (n+r) (d-r) -
      diff f (n-r) r - diff f (n+2*d-r) r := by
  unfold diff
  simp only [show n-r+2*(d+r) = n+2*d+r by omega,
    show n-r+(d+r) = n+d by omega, show n+r+2*(d-r) = n+2*d-r by omega,
    show n+r+(d-r) = n+d by omega, show n-r+2*r = n+r by omega,
    show n-r+r = n by omega, show n+2*d-r+2*r = n+2*d+r by omega,
    show n+2*d-r+r = n+2*d by omega]
  ring

theorem reverse_sq (f : ℕ → ℝ) (n d r : ℕ) (hr : r ≤ d) (hn : r ≤ n) :
    diff f n d ^ 2 ≤ diff f (n-r) (d+r)^2 + diff f (n+r) (d-r)^2 +
      diff f (n-r) r ^ 2 + diff f (n+2*d-r) r ^ 2 := by
  have aux (x a b c e : ℝ) (h : 2*x = a+b-c-e) :
      x^2 ≤ a^2+b^2+c^2+e^2 := by
    have hh := congrArg (fun z : ℝ => z^2) h

    nlinarith [sq_nonneg (a-b),sq_nonneg (c-e),sq_nonneg (a+b+c+e)]
  exact aux _ _ _ _ _ (reverse_id f n d r hr hn)

def line (a b x : ℝ) := (1-x)*a+x*b

theorem refine_left (a b c x : ℝ) :
    line a b (2*x) - line a c x = -(2*x)/2*(c-2*b+a) := by
  unfold line; ring

theorem refine_right (a b c x : ℝ) :
    line b c (2*x-1) - line a c x = -(2-2*x)/2*(c-2*b+a) := by
  unfold line; ring

theorem shift_inj (i d T : ℕ) :
    Function.Injective (fun n : ℕ => n + 2*d*((i*(n/T))/(2*d))) := by
  have h : StrictMono (fun n : ℕ => n + 2*d*((i*(n/T))/(2*d))) := by
    intro a b hab
    exact Nat.add_lt_add_of_lt_of_le hab (Nat.mul_le_mul_left _
      (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.div_le_div_right hab.le))))
  exact h.injective

theorem cost_sq (a b c : ℝ) : (c-2*b+a)^2 ≤ 2*((c-b)^2+(b-a)^2) := by
  nlinarith [sq_nonneg (c-a)]

theorem geom (N : ℕ) : ∑ i ∈ range N, (5/7:ℝ)^i ≤ 7/2 := by
  linarith [geom_sum_mul (5/7:ℝ) N, show (0:ℝ) ≤ (5/7:ℝ)^N by positivity]

theorem tail (N : ℕ) : ∑ i ∈ range N, (5/7:ℝ)^(32+i) ≤ 1/10000 := by
  simp_rw [pow_add, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (geom N) (by positivity : 0 ≤ (5/7:ℝ)^32)).trans ?_
  norm_num

theorem force (x : ℕ → ℝ) (N : ℕ)
    (hbig : (7:ℝ)/5 ≤ (3/2:ℝ)*(3/2*x 0 + ∑ i ∈ range (32+N), (5/7:ℝ)^i*x (i+1)))
    (hcap : ∀ i, 32 < i → x i ≤ 400) :
    ∃ i ≤ 32, 1/6 < x i := by
  by_contra! h
  have h1 : (∑ i ∈ range 32, (5/7:ℝ)^i*x (i+1)) ≤ 7/2*(1/6) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (geom 32) (by norm_num : (0:ℝ) ≤ 1/6))
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (h _ (mem_range.mp hi)) (by positivity)
  have h2 : (∑ i ∈ range N, (5/7:ℝ)^(32+i)*x (32+i+1)) ≤ 1/10000*400 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (tail N) (by norm_num : (0:ℝ) ≤ 400))
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (hcap _ (by omega)) (by positivity)
  rw [sum_range_add] at hbig
  linarith [h 0 (by decide)]

#print axioms reverse_id
#print axioms reverse_sq
#print axioms refine_left
#print axioms refine_right
#print axioms shift_inj
#print axioms cost_sq
#print axioms geom
#print axioms tail
#print axioms force
end
end BlueDyadicAH
