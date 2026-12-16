import BlueDecouple
open Finset ArithmeticFunction BlueExact BlueDecouple
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace BlueSharpTail
noncomputable section

theorem tail_support {U V n : ℕ} (hn : n < (U+1)*(V+1)) : second U V n = 0 := by
  rw [free]
  refine sum_eq_zero fun d hd => sum_eq_zero fun p hp => ?_
  obtain ⟨hm,hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  obtain ⟨hdv, hnz⟩ := Nat.mem_divisors.mp hd
  have hdn := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hdv
  by_cases ha : p.1 ≤ U
  · have hx : BlueDecouple.mt U p.1 = 0 := by
      change (μ p.1 : ℝ) - (if p.1 ≤ U then (μ p.1 : ℝ) else 0) = 0
      simp [ha]
    rw [hx,zero_mul]
  · have hb : p.2 ≤ V := by
      by_contra! hg
      have he := Nat.mul_le_mul (Nat.lt_of_not_ge ha) hg
      rw [hm] at he
      exact (not_le_of_gt hn) (he.trans hdn)
    have hx : lt V p.2 = 0 := by
      change vonMangoldt p.2 - (if p.2 ≤ V then vonMangoldt p.2 else 0) = 0
      simp [hb]
    rw [hx,mul_zero]

theorem square_zero {N U V : ℕ} (h : N < 2 * ((U+1)*(V+1))) :
    tri N (second U V) (second U V) = 0 := by
  unfold tri
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  have ha' := mem_Icc.mp ha
  have hb' := mem_Icc.mp hb
  by_cases h1 : a < (U+1)*(V+1)
  · rw [tail_support h1,zero_mul]
  · rw [tail_support (show b < (U+1)*(V+1) by omega),mul_zero]

theorem tri_comm (N : ℕ) (x y : ℕ → ℝ) : tri N x y = tri N y x := by
  have core (u v : ℕ → ℝ) : tri N u v =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a+b≤N then u a * v b else 0 := by
    unfold tri
    refine sum_congr rfl fun a ha => ?_
    rw [← sum_filter]
    have h : (Icc 1 N).filter (fun b => a+b≤N) = Icc 1 (N-a) := by
      ext b
      simp only [mem_filter,mem_Icc]
      omega
    rw [h]
  rw [core x y, core y x,sum_comm]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [add_comm, mul_comm]

theorem sharp_cross (N U V : ℕ) :
    tri N f f =
    tri N (first U V) (first U V) + 2 * tri N (second U V) f -
      tri N (second U V) (second U V) := by
  rw [two_mul]
  conv_rhs =>
    arg 1
    arg 2
    arg 2
    rw [tri_comm]
  unfold tri
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [exact_nat U V a (mem_Icc.mp ha).1,exact_nat U V b (mem_Icc.mp hb).1]
  ring

def pref (x : ℕ → ℝ) (H : ℕ) : ℝ := ∑ b ∈ Icc 1 H, x b

theorem tail_error {N U V : ℕ} (h : N < 2 * ((U+1)*(V+1)))
    (A : ℝ) (ha : ∀ k ≤ N-(U+1)*(V+1), |pref f k| ≤ A) :
    |tri N f f - tri N (first U V) (first U V)| ≤
      2 * (∑ n ∈ Icc 1 N, |second U V n|) * A := by
  rw [sharp_cross N U V, square_zero h,sub_zero,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold tri
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun n hn => ?_
  rw [←mul_sum,abs_mul]
  by_cases hs : n < (U+1)*(V+1)
  · rw [tail_support hs, abs_zero,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (ha (N-n) (by omega)) (abs_nonneg _)

def small (U : ℕ) (n : ℕ) : ℝ := if n ≤ U then f n else 0
def large (U : ℕ) (n : ℕ) : ℝ := if U < n then f n else 0

theorem outer (N U : ℕ) :
    tri N f f - tri N (large U) (large U) =
    2 * tri N (small U) f - tri N (small U) (small U) := by
  rw [two_mul]
  conv_rhs =>
    arg 1
    arg 2
    rw [tri_comm]
  unfold tri
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  by_cases e : a ≤ U <;> by_cases g : b ≤ U <;>
    simp [large,small,←not_le,e,g]

theorem edge_bound {N U : ℕ} (A : ℝ) (ha : ∀ k ≤ N, |pref f k| ≤ A) :
    |tri N f f - tri N (large U) (large U)| ≤
    3 * (∑ n ∈ Icc 1 N, |small U n|) * A := by
  have bound (g : ℕ → ℝ) (hg : ∀ k ≤ N, |pref g k| ≤ A) :
      |tri N (small U) g| ≤ (∑ n ∈ Icc 1 N, |small U n|) * A := by
    unfold tri
    rw [sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun n hn => ?_
    rw [←mul_sum,abs_mul]
    exact mul_le_mul_of_nonneg_left (hg (N-n) (by omega)) (abs_nonneg _)
  have hsmall (k : ℕ) (hk : k ≤ N) : |pref (small U) k| ≤ A := by
    have h : pref (small U) k = pref f (min k U) := by
      unfold pref small
      rw [← sum_filter]
      have hx : (Icc 1 k).filter (fun n => n ≤ U) = Icc 1 (min k U) := by
        ext n
        simp only [mem_Icc,mem_filter,le_min_iff]
        tauto
      rw [hx]
    rw [h]
    exact ha _ (by omega)
  rw [outer]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [bound f ha,bound (small U) hsmall]
end
end BlueSharpTail
#print axioms BlueSharpTail.tail_support
#print axioms BlueSharpTail.square_zero
#print axioms BlueSharpTail.sharp_cross
#print axioms BlueSharpTail.tail_error
#print axioms BlueSharpTail.outer
#print axioms BlueSharpTail.edge_bound
