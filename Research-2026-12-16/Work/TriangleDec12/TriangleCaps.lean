import TriangleSmooth
open Finset ArithmeticFunction
namespace TrianglePrimitive
noncomputable section

theorem edge_cap (w : ℕ → ℝ) (P Q H x : ℕ) (hx : Q < x) (hp : P ≤ Q)
    (hh : H ≤ P+1) (hw : ∀ i < H, |w i| ≤ 1) :
    |wbox w (fluct P Q) H x| ≤ 2 * Real.log 4 * Q := by
  have aux (p : ℕ) (h : p ∈ primeBlock P Q) :
      |∑ i ∈ range H, w i * (hit p (x+i) - 1/(p:ℝ))| ≤ 2 := by
    have hp0 := (mem_filter.mp h).2.pos
    have hp1 : H ≤ p := hh.trans (mem_Ioc.mp (mem_filter.mp h).1).1
    have hsum : (∑ i ∈ range H, hit p (x+i)) ≤ 1 := by
      have a := interval_hit p (x-1) H
      have b : (x-1+H)/p ≤ (x-1)/p+1 := by
        apply le_trans (Nat.div_le_div_right (show x-1+H ≤ x-1+p by omega))
        rw [Nat.add_div_right _ hp0]
      have eq : (∑ i ∈ range H, hit p (x+i)) = ∑ i ∈ range H, hit p (x-1+i+1) := by
        exact sum_congr rfl fun i _ => by rw [show x-1+i+1=x+i by omega]
      rw [eq,a]; exact_mod_cast (show (x-1+H)/p-(x-1)/p ≤ 1 by omega)
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i ∈ range H, (hit p (x+i) + 1/(p:ℝ)) := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul]
        apply (mul_le_of_le_one_left (abs_nonneg _) (hw i (mem_range.mp hi))).trans
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (show 0 ≤ hit p (x+i) by unfold hit; split <;> norm_num),abs_of_nonneg (by positivity : 0 ≤ 1/(p:ℝ))])
      _ ≤ 2 := by
        rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]
        have a : (H:ℝ)/p ≤ 1 := (div_le_one (by exact_mod_cast hp0 : (0:ℝ) < p)).mpr (by exact_mod_cast hp1)
        linarith
  have eq : wbox w (fluct P Q) H x = ∑ p ∈ primeBlock P Q, vonMangoldt p *
      ∑ i ∈ range H, w i * (hit p (x+i) - 1/(p:ℝ)) := by
    unfold wbox
    simp only [mul_sum]
    rw [sum_comm (s := primeBlock P Q)]
    refine sum_congr rfl fun i _ => ?_
    rw [fluct_eq P Q _ hp (by omega),mul_sum]
    exact sum_congr rfl fun p _ => by ring
  rw [eq]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ primeBlock P Q, vonMangoldt p * 2 := by
      refine sum_le_sum fun p h => ?_
      rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_left (aux p h) vonMangoldt_nonneg
    _ ≤ _ := by rw [← sum_mul]; linarith [label_cost P Q]

def scaleCost (N : ℕ) : ℝ := 4 * Real.log 4 * Real.log N * N

theorem energy_cap (w : ℕ → ℝ) (M B T H P Q N : ℕ) (hn : M+B+Q < T) (hp : P ≤ Q)
    (hb : 1 ≤ B) (hq : 1 ≤ Q) (hh : H ≤ P+1) (hd : Q ≤ 2*P)
    (hs : Q^2 ≤ N) (hB : B ≤ N) :
    (∑ n ∈ Ioc M (M+B), wbox w (fluct P Q) H (T-n) ^ 2) ≤
      scaleCost N * (∑ i ∈ range H, w i ^ 2) := by
  apply (wenergy w M B T H P Q hn hp hb hq hh hd).trans
  have a : (Q:ℝ)^2 ≤ N := by exact_mod_cast hs
  have b : (B:ℝ) ≤ N := by exact_mod_cast hB
  have c : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have l := Real.log_nonneg c
  have t := Real.log_le_log (by linarith : (0:ℝ) < Q) (show (Q:ℝ) ≤ N by nlinarith)
  have u := l.trans t
  have y : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
  calc
    _ ≤ 2 * Real.log 4 * Real.log N * (∑ i ∈ range H, w i ^ 2) * (2*N) := by gcongr; linarith
    _ = _ := by unfold scaleCost; ring

theorem forward_cap (w : ℕ → ℝ) (M B k H D E N : ℕ) (hm : E ≤ M) (hd : D ≤ E)
    (hb : 1 ≤ B) (he : 1 ≤ E) (hh : H ≤ D+1) (hed : E ≤ 2*D)
    (hs : E^2 ≤ N) (hB : B ≤ N) :
    (∑ n ∈ Ioc M (M+B), wbox w (fluct D E) H (n+k) ^ 2) ≤
      scaleCost N * (∑ i ∈ range H, w i ^ 2) := by
  apply le_trans _ (energy_cap w M B (M+M+B+1+k) H D E N (by omega) hd hb he hh hed hs hB)
  apply le_of_eq
  refine sum_bij (fun n _ => M+M+B+1-n) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Ioc] at *; omega
  · intro i hi j hj he; simp only [mem_Ioc] at *; omega
  · intro j hj; refine ⟨M+M+B+1-j,?_,?_⟩ <;> simp only [mem_Ioc] at * <;> omega
  · intro i hi; have := (mem_Ioc.mp hi).2
    rw [show M+M+B+1+k-(M+M+B+1-i)=i+k by omega]
end
end TrianglePrimitive
#print axioms TrianglePrimitive.edge_cap
#print axioms TrianglePrimitive.forward_cap
