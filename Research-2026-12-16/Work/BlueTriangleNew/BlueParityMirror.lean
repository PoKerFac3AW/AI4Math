import Mathlib
open Finset ArithmeticFunction
namespace BlueParityMirror
noncomputable section

def L : ArithmeticFunction ℝ := ⟨fun n => (liouville n : ℝ), by simp⟩
def W (n : ℕ) : ℝ := ∑ p ∈ n.divisorsAntidiagonal,
  L p.1 * max (Real.log p.2 - Real.log p.1) 0

lemma opposite {n : ℕ} (hn : liouville n = -1)
    (p : ℕ × ℕ) (hp : p ∈ n.divisorsAntidiagonal) : L p.2 = - L p.1 := by
  have e := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← e, liouville_apply_mul] at hn
  have hs : liouville p.1 ^ 2 = 1 := by
    have h : p.1 ≠ 0 := by intro h; simp [h] at hn
    rw [liouville_apply h, ← pow_mul, mul_comm, pow_mul]
    simp
  have g : liouville p.2 = -liouville p.1 := by
    calc
      _ = liouville p.1 ^ 2 * liouville p.2 := by rw [hs,one_mul]
      _ = liouville p.1 * (liouville p.1 * liouville p.2) := by ring
      _ = _ := by rw [hn]; ring
  change (liouville p.2 : ℝ) = - (liouville p.1 : ℝ)
  exact_mod_cast g

lemma swap (n : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ p ∈ n.divisorsAntidiagonal, f p) =
    ∑ p ∈ n.divisorsAntidiagonal, f p.swap := by
  conv_lhs => rw [← Nat.map_swap_divisorsAntidiagonal, sum_map]
  rfl

lemma odd_log (n : ℕ) (hn : liouville n = -1) :
    W n = (L * ArithmeticFunction.log) n := by
  let a := fun p : ℕ × ℕ => L p.1 * max (Real.log p.2 - Real.log p.1) 0
  let b := fun p : ℕ × ℕ => L p.1 * Real.log p.2
  have h : (∑ p ∈ n.divisorsAntidiagonal, (a p + a p.swap)) =
      ∑ p ∈ n.divisorsAntidiagonal, (b p + b p.swap) := by
    apply sum_congr rfl
    intro p hp
    simp only [a,b,Prod.fst_swap,Prod.snd_swap,opposite hn p hp]
    rcases le_total (Real.log p.1) (Real.log p.2) with e|e
    · rw [max_eq_left (sub_nonneg.mpr e), max_eq_right (sub_nonpos.mpr e)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr e), max_eq_left (sub_nonneg.mpr e)]
      ring
  rw [sum_add_distrib, sum_add_distrib, ← swap n a, ← swap n b] at h
  rw [ArithmeticFunction.mul_apply]
  change (∑ p ∈ n.divisorsAntidiagonal, a p) = ∑ p ∈ n.divisorsAntidiagonal, b p
  linarith

theorem odd_project (n : ℕ) (hn : liouville n = -1) :
    W n = (vonMangoldt * (L * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n := by
  rw [odd_log n hn, ← mul_assoc, mul_comm vonMangoldt, mul_assoc, vonMangoldt_mul_zeta]

#print axioms opposite
#print axioms odd_project
end
end BlueParityMirror

namespace BlueParityMirror
open Finset
noncomputable section

def evenW (n : ℕ) := if liouville n = 1 then W n else 0

theorem split_W (n : ℕ) (h : n ≠ 0) :
    W n = evenW n + (if liouville n = -1 then
      (vonMangoldt * (L * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n else 0) := by
  have hl : liouville n ^ 2 = 1 := by
    rw [liouville_apply h, ← pow_mul, mul_comm, pow_mul]
    simp
  rcases sq_eq_one_iff.mp hl with he|he
  · simp [evenW, he]
  · simp [evenW, he, odd_project n he]

theorem delete_near (s : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) :
    |(∑ i ∈ s, a i)^2 -
      (∑ i ∈ s, ∑ j ∈ s, if k < Nat.dist i j then a i * a j else 0)| ≤
      (2*(k:ℝ)+1) * ∑ i ∈ s, a i ^ 2 := by
  let b := fun i j => if Nat.dist i j ≤ k then a i ^ 2 else 0
  have row (i : ℕ) : ∑ j ∈ s, b i j ≤ (2*(k:ℝ)+1) * a i ^ 2 := by
    unfold b
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have sub : (s.filter fun j => Nat.dist i j ≤ k) ⊆ Icc (i-k) (i+k) := by
      intro j hj
      have e := (mem_filter.mp hj).2
      unfold Nat.dist at e
      apply mem_Icc.mpr
      omega
    have h1 := card_le_card sub
    rw [Nat.card_Icc] at h1
    exact_mod_cast (show (s.filter fun j => Nat.dist i j ≤ k).card ≤ 2*k+1 by omega)
  have tot : ∑ i ∈ s, ∑ j ∈ s, b i j ≤ (2*(k:ℝ)+1) * ∑ i ∈ s, a i ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => row i
  rw [sq, sum_mul_sum, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (b i j + b j i)/2 := by
      apply sum_le_sum
      intro i hi
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      unfold b
      rw [Nat.dist_comm j i]
      by_cases e : k < Nat.dist i j
      · simp [e, not_le.mpr e]
      simp only [ite_eq_right e, ite_eq_left (le_of_not_gt e), sub_zero]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (a i - a j),sq_nonneg (a i + a j)]
    _ ≤ _ := by
      simp only [← sum_div, sum_add_distrib]
      have sw : (∑ i ∈ s, ∑ j ∈ s, b j i) = ∑ i ∈ s, ∑ j ∈ s, b i j := sum_comm
      linarith

#print axioms split_W
#print axioms delete_near
end
end BlueParityMirror
