import TriangleRenyi
import TriangleTail
open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

def primeBlock (P Q : ℕ) := (Ioc P Q).filter Nat.Prime

theorem block_sub (P Q : ℕ) : primeBlock P Q ⊆ (Icc 1 Q).filter Nat.Prime := by
  intro p hp
  obtain ⟨h,hp⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,(mem_Ioc.mp h).2⟩,hp⟩

theorem block_cost (P Q : ℕ) (hq : 1 ≤ Q) (hd : Q ≤ 2*P) :
    (∑ p ∈ primeBlock P Q, vonMangoldt p ^ 2 / (p:ℝ)) ≤ 2 * Real.log 4 * Real.log Q := by
  have hq' : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have hlog := Real.log_nonneg hq'
  have hsum : (∑ p ∈ primeBlock P Q, Real.log p) ≤ Real.log 4 * Q := by
    apply le_trans _ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Q))
    rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast]
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      obtain ⟨h,hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ioc.mp h).2⟩,hp⟩
    · intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.pos)
  apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < Q)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primeBlock P Q, 2 * Real.log Q * Real.log p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h,hpr⟩ := mem_filter.mp hp
      obtain ⟨a,b⟩ := mem_Ioc.mp h
      have h1 : (1:ℝ) ≤ p := by exact_mod_cast hpr.pos
      have h2 : (Q:ℝ) ≤ 2*p := by exact_mod_cast (show Q ≤ 2*p by omega)
      have h3 := Real.log_le_log (by linarith : (0:ℝ) < p) (by exact_mod_cast b : (p:ℝ) ≤ Q)
      rw [vonMangoldt_apply_prime hpr,← mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ) < p)]
      calc
        _ ≤ 2*p * Real.log p ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ ≤ 2*p * (Real.log Q * Real.log p) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (Real.log_nonneg h1)) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * Real.log Q)).trans (le_of_eq (by ring))

theorem block_eq (P Q x : ℕ) (hp : P ≤ Q) (hx : Q < x) :
    primeMass P x - primeMass Q x = primeLayer (primeBlock P Q) x := by
  have a : (primesAbove P x).filter (· ≤ Q) = (primeBlock P Q).filter (· ∣ x) := by
    ext p
    simp only [primesAbove,primeBlock,mem_filter,Nat.mem_properDivisors,mem_Ioc]
    grind
  have b : (primesAbove P x).filter (fun p => ¬ p ≤ Q) = primesAbove Q x := by
    ext p
    simp only [primesAbove,mem_filter]
    grind
  unfold primeMass primeLayer
  rw [← sum_filter_add_sum_filter_not (primesAbove P x) (· ≤ Q),a,b,add_sub_cancel_right,sum_filter]
  refine sum_congr rfl fun p h => ?_
  rw [vonMangoldt_apply_prime (mem_filter.mp h).2]
  simp [hit]

theorem tail_window (A w : ℕ → ℝ) (M B N H P Q : ℕ)
    (hn : M+B+H+Q < N) (hb : 1 ≤ B) (hq : 1 ≤ Q) (hp : P ≤ Q)
    (hd : Q ≤ 2*P) (hh : H ≤ P+1) :
    (∑ n ∈ Ioc M (M+B), A n * osc (N-n) H w (fun x => primeMass P x - primeMass Q x))^2 ≤
      (2 * Real.log 4 * Real.log Q) *
      (4 * (∑ i ∈ range H, w i ^ 2) * (((B:ℝ)-1+(Q:ℝ)^2) * ∑ n ∈ Ioc M (M+B), A n ^ 2)) := by
  have he : (∑ n ∈ Ioc M (M+B), A n * osc (N-n) H w (fun x => primeMass P x - primeMass Q x)) =
      ∑ n ∈ Ioc M (M+B), A n * osc (N-n) H w (primeLayer (primeBlock P Q)) := by
    refine sum_congr rfl fun n h => ?_
    have := (mem_Ioc.mp h).2
    unfold osc
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    dsimp only
    rw [block_eq P Q _ hp (by omega),block_eq P Q _ hp (by omega)]
  rw [he]
  apply (sieve_window A w M B N H Q _ (by omega) hb hq (block_sub P Q) (by
    intro p h
    have := (mem_Ioc.mp (mem_filter.mp h).1).1; omega)).trans
  have h : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
  exact mul_le_mul_of_nonneg_right (block_cost P Q hq hd) (by positivity)
end
end TrianglePrimitive
#print axioms TrianglePrimitive.tail_window

