import BlueShortBudget
import BlueDyadicAH

open Finset BlueExactWindow BlueCellAccounting BlueShortBudget BlueDyadicAH
namespace BlueAHCost
noncomputable section
def F (n : ℕ) := err (n:ℝ)
def sqInc (d n : ℕ) := (F n - F (n-d))^2

theorem shifted (j d a : ℕ) (ha : a ≤ 2^j) :
    (∑ n ∈ Ico (2^j) (3*2^j), sqInc d (n+a)) ≤ B d j + B d (j+1) := by
  let s := Ico (2^j:ℕ) (3*2^j)
  have eq : B d j + B d (j+1) = ∑ n ∈ Ico (2^j) (2^(j+1+1)), sqInc d n := by
    exact sum_Ico_consecutive (f := sqInc d) (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [eq, ← sum_image (f := sqInc d) (show Set.InjOn (fun n : ℕ => n+a) ↑s from
    fun _ _ _ _ he => Nat.add_right_cancel he)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    have h := mem_Ico.mp hn
    apply mem_Ico.mpr
    rw [pow_succ, pow_succ]
    omega
  · exact fun _ _ _ => sq_nonneg _

theorem raw (j d : ℕ) (hd : 2*d ≤ 2^j) :
    (∑ n ∈ Ico (2^j) (3*2^j), diff F n d ^ 2) ≤ 4*(B d j+B d (j+1)) := by
  have h (n : ℕ) : diff F n d ^ 2 ≤ 2*(sqInc d (n+2*d) + sqInc d (n+d)) := by
    unfold diff sqInc
    rw [show n+2*d-d=n+d by omega, Nat.add_sub_cancel]
    exact cost_sq _ _ _
  refine (sum_le_sum fun n _ => h n).trans ?_
  rw [← mul_sum, sum_add_distrib]
  linarith [shifted j d (2*d) hd, shifted j d d (by omega)]

theorem original_cost (j m : ℕ) (hm : m < j) :
    (∑ n ∈ Ico (2^j) (3*2^j), diff F n (2^m) ^ 2) / (2:ℝ)^m / (2:ℝ)^j ≤
    4*(cost j m + 2*cost (j+1) m) := by
  have h : 2*2^m ≤ (2:ℕ)^j := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hm
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (raw j (2^m) h)
    (by positivity)) (by positivity)).trans ?_
  unfold cost
  rw [pow_succ (2:ℝ) j]
  exact le_of_eq (by field_simp)

#print axioms original_cost
end
end BlueAHCost
