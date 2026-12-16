import BluePrefixRecovery
open Finset BluePrefixRecovery BlueCellAccounting BlueExactWindow
namespace BlueShortBudget
noncomputable section
set_option maxHeartbeats 900000

def cost (j m : ℕ) := B (2^m) j / (2:ℝ)^m / (2:ℝ)^j
def short (j : ℕ) := ∑ m ∈ range j, cost j m
def allCost (j : ℕ) := short j + 8*F j

lemma cost_nn (j m : ℕ) : 0 ≤ cost j m :=
  div_nonneg (div_nonneg (B_nn _ _) (by positivity)) (by positivity)
lemma short_nn (j : ℕ) : 0 ≤ short j := sum_nonneg fun _ _ => cost_nn _ _
lemma F_nn (j : ℕ) : 0 ≤ F j := div_nonneg (P_nn _) (by positivity)
lemma allCost_nn (j : ℕ) : 0 ≤ allCost j := add_nonneg (short_nn j) (mul_nonneg (by norm_num) (F_nn j))

lemma init : F 0 = 1 := by
  norm_num [F,P,sum_range_succ,err,Chebyshev.psi]

lemma step (j : ℕ) : F (j+1) ≤ 7/8 * F j + 10 * short (j+1) := by
  have h : cost (j+1) j ≤ short (j+1) :=
    single_le_sum (f := cost (j+1)) (fun _ _ => cost_nn _ _) (mem_range.mpr (by omega))
  have he : cost (j+1) j = 2 * A j := by
    unfold cost A
    rw [pow_succ (2:ℝ) j]
    field_simp
  linarith [contracted j]

lemma alg (p a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    4*p/(a*b)/a = 4*(p/a^2)*(1/b) := by field_simp

lemma term (j m : ℕ) :
    cost j (j+m) ≤ 4 * F j * (1/2:ℝ)^m := by
  unfold cost F
  rw [pow_add (2:ℝ) j m, div_pow,one_pow]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (block_cramer j (2^(j+m))) (by positivity)) (by positivity)).trans ?_
  exact (alg (P (2^(j+1))) ((2:ℝ)^j) ((2:ℝ)^m) (by positivity) (by positivity)).le

lemma tail (j n : ℕ) : (∑ m ∈ range n, cost j (j+m)) ≤ 8 * F j := by
  have hg : (∑ m ∈ range n, (1/2:ℝ)^m) ≤ 2 := by
    have h := geom_sum_mul (1/2:ℝ) n
    linarith [show (0:ℝ) ≤ (1/2:ℝ)^n by positivity]
  calc
    _ ≤ ∑ m ∈ range n, 4 * F j * (1/2:ℝ)^m := by
      exact sum_le_sum fun m _ => term j m
    _ = 4*F j * ∑ m ∈ range n, (1/2:ℝ)^m := by rw [mul_sum]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (F_nn j))).trans ?_
      exact le_of_eq (by ring)

theorem row (j k : ℕ) (hj : j ≤ k) :
    (∑ m ∈ range (k+1), cost j m) ≤ allCost j := by
  rw [show k+1=j+(k+1-j) by omega,sum_range_add]
  exact add_le_add le_rfl (tail j (k+1-j))

def normFee (f : ℕ → ℝ) (j : ℕ) := f j / ((j:ℝ)+1)^2
lemma fee_step (j : ℕ) :
    normFee F (j+1) ≤ 7/8 * normFee F j + 10*normFee short (j+1) := by
  unfold normFee
  refine (div_le_div_of_nonneg_right (step j) (by positivity)).trans ?_
  rw [add_div, mul_div_assoc,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (F_nn _)
    (by positivity) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j])) (by norm_num)) le_rfl

theorem summation (J : ℕ) :
    (∑ j ∈ range (J+1), normFee F j) ≤
       8 + 80 * ∑ j ∈ range (J+1), normFee short j := by
  have hb := sum_le_sum (s := range J) (fun j _ => fee_step j)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hb
  have h₁ := sum_range_succ' (normFee F) J
  have h₂ := sum_range_succ' (normFee short) J
  have h₃ := sum_range_succ (normFee F) J
  have h₄ : normFee F 0 = 1 := by simp [normFee,init]
  have h₅ : normFee short 0 = 0 := by simp [normFee,short]
  have h₆ : 0 ≤ normFee F J := div_nonneg (F_nn _) (by positivity)
  linarith

theorem total_fee (J : ℕ) :
    (∑ j ∈ range (J+1), normFee allCost j) ≤
        64 + 641 * ∑ j ∈ range (J+1), normFee short j := by
  have he (j : ℕ) : normFee allCost j = normFee short j + 8*normFee F j := by
    unfold normFee allCost
    rw [add_div,mul_div_assoc]
  simp_rw [he, sum_add_distrib,← mul_sum]
  linarith [summation J]
end
end BlueShortBudget
#print axioms BlueShortBudget.row
#print axioms BlueShortBudget.total_fee
