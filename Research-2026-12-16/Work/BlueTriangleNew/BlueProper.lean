import BlueExact
open Finset ArithmeticFunction BlueExact
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace BlueProper
noncomputable section

theorem cut_mu : cut 1 μ = 1 := by
  ext n
  by_cases h : n = 1
  · simp [h,cut]
  · by_cases hn : n = 0
    · simp [hn]
    · have hn1 : ¬n ≤ 1 := by omega
      simp [cut,hn1,h]

theorem tail_eq (Y : ℕ) :
    second 1 Y = (vonMangoldt - cut Y vonMangoldt) -
      (vonMangoldt - cut Y vonMangoldt) * ζ := by
  unfold second
  rw [cut_mu,sub_mul,one_mul,mul_comm (vonMangoldt - cut Y vonMangoldt),
    ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul]

def proper (Y n : ℕ) : ℝ :=
  ∑ d ∈ n.properDivisors.filter (Y < ·), vonMangoldt d

theorem tail_apply (Y n : ℕ) (hn : 0 < n) :
    second 1 Y n = -proper Y n := by
  rw [tail_eq]
  change (vonMangoldt - cut Y vonMangoldt) n -
      ((vonMangoldt - cut Y vonMangoldt) * ζ) n = _
  rw [coe_mul_zeta_apply,
      ← Nat.cons_self_properDivisors hn.ne', sum_cons]
  unfold proper
  rw [sum_filter]
  have hs : (∑ d ∈ n.properDivisors, (vonMangoldt - cut Y vonMangoldt) d) =
      ∑ d ∈ n.properDivisors, if Y < d then vonMangoldt d else 0 := by
    refine sum_congr rfl fun d _ => ?_
    change vonMangoldt d - (if d ≤ Y then vonMangoldt d else 0) = _
    by_cases hd : d ≤ Y
    · simp [hd,not_lt.mpr hd]
    · simp [hd,lt_of_not_ge hd]
  rw [hs]
  ring
theorem proper_triangle (N Y : ℕ) :
    tri N f f = tri N (proper Y) (proper Y) + mixed N 1 Y := by
  rw [split_tri N 1 Y]
  congr 1
  unfold tri
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [tail_apply Y a (mem_Icc.mp ha).1, tail_apply Y b (mem_Icc.mp hb).1, neg_mul_neg]
end
end BlueProper
#print axioms BlueProper.proper_triangle
#print axioms BlueProper.tail_apply
