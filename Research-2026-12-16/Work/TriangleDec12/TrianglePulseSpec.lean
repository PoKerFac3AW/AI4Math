import TriangleSpectrum
open Finset AnalyticNumberTheory.SieveMethods
namespace TriangleSpectrum
noncomputable section

def block (θ : ℝ) (h : ℕ) := ∑ t ∈ range h, e (θ*t)
def response (θ : ℝ) (h : ℕ) := star (block θ h * (1-e (θ*h)))

lemma reduce_block (q r h : ℕ) (hr : 0 < r) (hqr : r < q) :
    block (r/q:ℝ) h = block (r/q:ℝ) (h%q) := by
  have step (n : ℕ) : block (r/q:ℝ) (q+n) = block (r/q:ℝ) n := by
    have eq : block (r/q:ℝ) q = 0 := by
      unfold block
      convert sum_e_div_prime_eq_zero (by omega : 0 < q) hr hqr using 1
      refine sum_congr rfl fun i _ => ?_
      rw [div_mul_eq_mul_div]
    unfold block at *
    rw [sum_range_add,eq,zero_add]
    refine sum_congr rfl fun i _ => ?_
    have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [Nat.cast_add,mul_add,div_mul_cancel₀ _ hq,add_comm]
    simpa using e_add_int ((r:ℝ)/q*i) r
  have aux (k n : ℕ) : block (r/q:ℝ) (q*k+n) = block (r/q:ℝ) n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,show q*k+q+n=q+(q*k+n) by omega,step,ih]
  simpa only [Nat.div_add_mod] using aux (h/q) (h%q)

lemma residual_power (q h : ℕ) (hq : 0 < q) :
    (∑ r ∈ range q, ‖block (r/q:ℝ) (h%q)‖^2) ≤ (q:ℝ)^2 := by
  let b := fun t : ℕ => if t < h%q then (1:ℂ) else 0
  have eq (r : ℕ) : block (r/q:ℝ) (h%q) =
      ∑ t ∈ range q, b t * e ((r:ℝ)*t/q) := by
    unfold block b
    simp only [ite_mul,one_mul,zero_mul,← sum_filter]
    rw [show (range q).filter (fun t => t < h%q) = range (h%q) by
      ext t; simp only [mem_filter,mem_range]; have := Nat.mod_lt h hq; omega]
    simp_rw [div_mul_eq_mul_div]
  simp_rw [eq]
  rw [← parseval_mod_prime q hq,sq (q:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _t ∈ range q, (1:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      unfold b; split <;> simp
    _ = _ := by simp

lemma response_power (q h : ℕ) (hq : 0 < q) :
    (∑ r ∈ range q, ‖response (r/q:ℝ) h‖^2) ≤ 4*(q:ℝ)^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (residual_power q h hq) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  by_cases hz : r = 0
  · simp [hz,response]
  unfold response
  rw [norm_star,norm_mul,mul_pow,reduce_block q r h (by omega) (mem_range.mp hr),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have e1 := norm_sub_le (1:ℂ) (e ((r:ℝ)/q*h))
  rw [norm_e,norm_one] at e1
  nlinarith [norm_nonneg (1-e ((r:ℝ)/q*h))]
end
end TriangleSpectrum
#print axioms TriangleSpectrum.response_power
