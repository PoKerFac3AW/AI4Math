import Mathlib
open Finset Real
namespace BluePhaseTransport
noncomputable section

-- One large step error already pays for the full cosine loss.
theorem broken {I : Type*} (s : Finset I) (d : I → ℝ) (x : ℝ)
    (h : ∃ i ∈ s, 1/4 ≤ |d i|) :
    1 - cos x ≤ 32 * ∑ i ∈ s, d i ^ 2 := by
  obtain ⟨i,hi,hd⟩ := h
  have he := single_le_sum (f := fun j => d j ^ 2) (fun _ _ => sq_nonneg _) hi
  nlinarith [neg_one_le_cos x, sq_abs (d i)]

theorem path {I : Type*} (s : Finset I) (d : I → ℝ) (k : ℕ)
    (x : ℝ) (m : ℤ) (hx : x = 4*π*k*(∑ i ∈ s, d i) + m*(2*π)) :
    1 - cos x ≤ 8*π^2*(k:ℝ)^2*s.card*(∑ i ∈ s, d i^2) := by
  rw [hx, Real.cos_add_int_mul_two_pi]
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) d
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8*π^2*(k:ℝ)^2)
  linarith [one_sub_sq_div_two_le_cos (x := 4*π*k*(∑ i ∈ s, d i))]

theorem traffic {I J : Type*} [DecidableEq J] (starts : Finset I)
    (edges : Finset J) (p : I → Finset J) (a : I → ℝ) (d : J → ℝ)
    (C B : ℝ) (hc : 0 ≤ C)
    (hp : ∀ i ∈ starts, p i ⊆ edges)
    (ha : ∀ i ∈ starts, a i ≤ C * ∑ j ∈ p i, d j ^ 2)
    (hb : ∀ j ∈ edges, ((starts.filter fun i => j ∈ p i).card : ℝ) ≤ B) :
    ∑ i ∈ starts, a i ≤ C * B * ∑ j ∈ edges, d j ^ 2 := by
  refine (sum_le_sum ha).trans ?_
  rw [← mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have h (i : I) (hi : i ∈ starts) :
      ∑ j ∈ p i, d j ^ 2 = ∑ j ∈ edges, if j ∈ p i then d j ^ 2 else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hp i hi)]
  rw [sum_congr rfl h, sum_comm, mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hb j hj) (sq_nonneg _)

theorem cost (u k : ℝ) (hk : 1 ≤ k) :
    32 + 8*π^2*k^2*(1+8*|u|)^2 ≤ k^2*(192+10240*u^2) := by
  have h : 8*π^2 ≤ 80 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have ht : (1+8*|u|)^2 ≤ 2 + 128*u^2 := by
    nlinarith [sq_nonneg (1-8*|u|), sq_abs u]
  have hh := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ k^2*(1+8*|u|)^2)
  have hh' := mul_le_mul_of_nonneg_left ht (sq_nonneg k)
  nlinarith

theorem deficit (n m D R E c : ℝ) (hm : 0 < m)
    (he : E ≤ (1-c)^2) (hp : n-D ≤ R) (hs : R^2 ≤ m^2*E)
    (hu : c ≤ 1) : n - (1-c)*m ≤ D := by
  have h := hs.trans (mul_le_mul_of_nonneg_left he (sq_nonneg m))
  rw [← mul_pow] at h
  have ht : 0 ≤ m*(1-c) := mul_nonneg hm.le (sub_nonneg.mpr hu)
  nlinarith

#print axioms broken
#print axioms path
#print axioms traffic
#print axioms cost
#print axioms deficit
end
end BluePhaseTransport

namespace BluePhaseTransport
open Finset
theorem bad_count {I : Type*} (s : Finset I) (d : I → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hd : ∀ i ∈ s, |d i| ≤ 1/2) :
    (∑ i ∈ s, d i ^ 2) ≤ s.card * r^2 +
      ((s.filter fun i => r < |d i|).card:ℝ)/4 := by
  calc
    _ ≤ ∑ i ∈ s, (r^2 + if r < |d i| then (1:ℝ)/4 else 0) := by
      apply sum_le_sum
      intro i hi
      split
      · nlinarith [hd i hi, sq_abs (d i), abs_nonneg (d i), sq_nonneg r]
      · nlinarith [sq_abs (d i), abs_nonneg (d i)]
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp; ring

theorem prime_test (N M D R E diag off err : ℝ) (hM : 0 < M)
    (hp : N-D ≤ R) (hs : R^2 ≤ M^2*E)
    (ha : E ≤ diag + off + err) (hd : diag ≤ 1/25)
    (ho : off + err ≤ 77/100) : N - 9/10*M ≤ D := by
  have h := deficit N M D R E (1/10) hM (by linarith) hp hs (by norm_num)
  linarith

#print axioms bad_count
#print axioms prime_test
end BluePhaseTransport
