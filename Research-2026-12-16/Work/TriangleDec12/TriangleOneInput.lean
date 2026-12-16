import TriangleHaarTarget
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def Jbound (C : ℝ) : Prop := ∀ M h : ℕ, 0 < h → h ≤ M →
    (∑ j ∈ range M, (err (j+h)-err j)^2) ≤ C*M*h*(1+Real.log (M/h:ℝ))^2

lemma prefix_double (C : ℝ) (j : Jbound C) (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ range (n+n), err i^2) ≤ 3*(∑ i ∈ range n, err i^2) + 2*C*n^2 := by
  have a := j n n hn le_rfl
  rw [div_self (by positivity : (n:ℝ) ≠ 0),Real.log_one,add_zero,one_pow,mul_one] at a
  rw [sum_range_add]
  have b : (∑ i ∈ range n, err (n+i)^2) ≤ ∑ i ∈ range n, (2*err i^2 + 2*(err (i+n)-err i)^2) := by
    refine sum_le_sum fun i hi => ?_
    rw [Nat.add_comm n i]
    nlinarith [sq_nonneg (err (i+n)-2*err i)]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at b
  linarith

lemma dyadic_cramer (C : ℝ) (hc : 0 ≤ C) (j : Jbound C) (k : ℕ) :
    (∑ i ∈ range (2^k), err i^2) ≤ 2*C*((2:ℝ)^k)^2 := by
  induction k with
  | zero => simp [show err 0 = 0 by simp [err_sum],hc]
  | succ k ih =>
    rw [pow_succ, Nat.mul_two]
    apply (prefix_double C j _ (by positivity)).trans
    push_cast
    rw [pow_succ (2:ℝ) k]
    linarith

lemma from_J (C : ℝ) (hc : 0 ≤ C) (j : Jbound C) (m : ℕ) :
    (∑ i ∈ range m, err i^2) ≤ 8*C*m^2 := by
  by_cases hm : m = 0
  · simp [hm]
  have ex : ∃ k : ℕ, m ≤ 2^k := ⟨_,Nat.le_pow_clog (by decide) m⟩
  let k := Nat.find ex
  have lo : m ≤ 2^k := Nat.find_spec ex
  have hi : 2^k ≤ 2*m := by
    by_cases h : k = 0
    · rw [h,pow_zero]; omega
    have b : ¬m ≤ 2^(k-1) := Nat.find_min ex (show k-1 < k by omega)
    rw [show k=k-1+1 by omega,pow_succ]; omega
  apply le_trans _ ((dyadic_cramer C hc j k).trans (show 2*C*((2:ℝ)^k)^2 ≤ 8*C*m^2 by
    have h : (2:ℝ)^k ≤ 2*m := by exact_mod_cast hi
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hc
    linarith))
  exact sum_le_sum_of_subset_of_nonneg (range_mono lo) (fun _ _ _ => sq_nonneg _)

lemma J_window (N M : ℕ) (hn : 1 ≤ N) (hm : M ≤ N) (C : ℝ) (hc : 0 ≤ C)
    (j : Jbound C) : windowBound M (32*C*(1+Real.log N)^2) := by
  let u := 1+Real.log N
  have l : 1 ≤ u := by unfold u; linarith [Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)]
  have w : windowBound M (8*C+C*u^2) := by
    apply discrete_selberg M (8*C) (C*u^2) (by positivity) (fun h _ => from_J C hc j h)
    intro h hh
    by_cases hz : h = 0
    · simp [hz]
    have hp : 0 < h := by omega
    apply le_trans _ ((j M h hp hh).trans ?_)
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
    have low : (1:ℝ) ≤ M/h := (one_le_div (by positivity)).mpr (by exact_mod_cast hh)
    have high : (M:ℝ)/h ≤ N := (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ h by omega))).trans (by exact_mod_cast hm)
    have s : 1+Real.log (M/h:ℝ) ≤ u := add_le_add le_rfl (Real.log_le_log (by linarith) high)
    have r := pow_le_pow_left₀ (by linarith [Real.log_nonneg low]) s 2
    linarith [mul_le_mul_of_nonneg_left r (show 0 ≤ C*M*h by positivity)]
  intro t
  apply (w t).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change 8*C+C*u^2 ≤ 32*C*u^2
  linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ l (n:=2)) hc]

end
end TriangleSharp
#print axioms TriangleSharp.J_window
