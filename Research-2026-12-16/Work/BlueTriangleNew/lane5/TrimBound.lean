import BlueArithmeticGap
import BlueCountRH
open Finset BlueCenteredPhysical
namespace TriangleSharp.BlueTrim
open BluePrimeGap BlueWide
noncomputable section
set_option maxHeartbeats 600000

lemma depth_exists (N : ℕ) : ∃ d : ℕ, (Real.log N)^2 < (d:ℝ)^3 := by
  obtain ⟨d,hd⟩ := exists_nat_gt ((Real.log N)^2)
  exact ⟨d,hd.trans_le (by exact_mod_cast (Nat.le_self_pow (by decide : 3 ≠ 0) d))⟩

open scoped Classical in
def depth (N : ℕ) := Nat.find (depth_exists N)
def stop (N L : ℕ) := L - depth N
def gap (N L : ℕ) := min (2^(stop N L)) (2^(depth N))

lemma depth_spec (N : ℕ) (hn : 16 ≤ N) :
    (Real.log N)^2 < (depth N:ℝ)^3 ∧ (depth N:ℝ)^3 ≤ 8*(Real.log N)^2 := by
  classical
  have lh : 1 ≤ Real.log N := by
    have z := Real.log_le_log (by norm_num : (0:ℝ)<2^4)
      (show (2:ℝ)^4 ≤ N by exact_mod_cast hn)
    rw [Real.log_pow] at z
    norm_num at z
    linarith [Real.log_two_gt_d9]
  have a : (Real.log N)^2 < (depth N:ℝ)^3 := Nat.find_spec (depth_exists N)
  have d : 2 ≤ depth N := by
    by_contra! h
    have w : (depth N:ℝ) ≤ 1 := by exact_mod_cast (show depth N ≤ 1 by omega)
    have e := pow_le_pow_left₀ (by positivity) w 3
    linarith [one_le_pow₀ lh (n:=2)]
  have b : ¬ (Real.log N)^2 < (↑(depth N-1:ℕ):ℝ)^3 :=
    Nat.find_min (depth_exists N) (show depth N-1 < depth N by omega)
  have f : (depth N:ℝ) ≤ 2*↑(depth N-1:ℕ) := by exact_mod_cast (show depth N ≤ 2*(depth N-1) by omega)
  exact ⟨a, by linarith [pow_le_pow_left₀ (by positivity) f 3]⟩

lemma params (N L : ℕ) (hn : 16 ≤ N) (a : admissible N L) :
    8*2^(stop N L) ≤ N ∧ 0 < gap N L ∧ gap N L ≤ 2^(stop N L) ∧
    (2:ℝ)^(stop N L)*gap N L ≤ N*(Real.log N)^2 ∧
    ((L-stop N L:ℕ):ℝ)*(1+Real.log ((N:ℝ)/2^(stop N L)))^2 ≤ 4000*(Real.log N)^2 := by
  let d := depth N
  let j := stop N L
  have lh : 1 ≤ Real.log N := by
    have z := Real.log_le_log (by norm_num : (0:ℝ)<2^4)
      (show (2:ℝ)^4 ≤ N by exact_mod_cast hn)
    rw [Real.log_pow] at z
    norm_num at z
    linarith [Real.log_two_gt_d9]
  obtain ⟨lo,hi⟩ := depth_spec N hn
  have dp : 1 ≤ d := by
    by_contra! z
    rw [show depth N = 0 by change d=0; omega] at lo
    norm_num at lo
    linarith [sq_nonneg (Real.log N)]
  have dr : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have jl : j ≤ L := Nat.sub_le _ _
  have jd : L-j ≤ d := by unfold j stop d; omega
  have nn : 8*2^L ≤ N := by
    by_cases z : L = 0
    · simp [z]; omega
    have v := a.1
    rw [cutoffH,ite_eq_right z] at v
    push_cast at v
    have p : 4 ≤ (1+Real.log N)^2 := by nlinarith
    have : 8*(2:ℝ)^L ≤ N := by linarith [mul_le_mul_of_nonneg_right p (by positivity : (0:ℝ) ≤ 2^L)]
    exact_mod_cast this
  have t : 8*2^j ≤ N := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) jl)).trans nn
  refine ⟨t,by unfold gap; positivity,min_le_left _ _,?_,?_⟩
  · have g : 2^j * gap N L ≤ N := by
      by_cases e : d ≤ L
      · have z : j+d = L := by unfold j stop d at *; omega
        apply (Nat.mul_le_mul_left (2^j) (show gap N L ≤ 2^d from min_le_right _ _)).trans
        rw [←pow_add,z]; omega
      · have v : j = 0 := by unfold j stop d at *; omega
        have q : gap N L ≤ 2^j := min_le_left _ _
        rw [v,pow_zero] at q ⊢
        omega
    exact (show (2:ℝ)^j * gap N L ≤ N by exact_mod_cast g).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ lh))
  · have pos : 0 < (N:ℝ)/2^j := by positivity
    have z : 0 ≤ Real.log ((N:ℝ)/2^j) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast (show 2^j ≤ N by omega)))
    have q : 1+Real.log N ≤ 2*(d:ℝ)^2 := by
      have y : (d:ℝ)^3 ≤ (d:ℝ)^4 := pow_le_pow_right₀ dr (by decide)
      change (Real.log N)^2 < (d:ℝ)^3 at lo
      nlinarith [one_le_pow₀ dr (n:=2)]
    have ub : (N:ℝ)/2^j ≤ 16*(d:ℝ)^4*2^d := by
      rw [div_le_iff₀ (by positivity)]
      apply a.2.1.trans
      have v : (2:ℝ)^L ≤ 2^(d+j) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_add] at v
      apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) q 2)
        (by norm_num : (0:ℝ) ≤ 4)) v (by positivity) (by positivity)).trans
      exact le_of_eq (by ring)
    have b := Real.log_le_log pos ub
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at b
    have y : 1+Real.log ((N:ℝ)/2^j) ≤ 21*d := by
      norm_num at b
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16),
        Real.log_le_sub_one_of_pos (by positivity : 0 < (d:ℝ)),
        mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) d)]
    apply (mul_le_mul (by exact_mod_cast jd : (↑(L-j:ℕ):ℝ) ≤ d) (pow_le_pow_left₀ (by linarith) y 2)
      (sq_nonneg _) (by positivity)).trans
    change (d:ℝ)^3 ≤ 8*(Real.log N)^2 at hi
    linarith [sq_nonneg (Real.log N)]
end
end TriangleSharp.BlueTrim
#print axioms TriangleSharp.BlueTrim.params
