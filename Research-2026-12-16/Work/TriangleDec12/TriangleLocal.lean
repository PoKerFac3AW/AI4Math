import TriangleTwoSides
open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

theorem local_hits (M B p E : ℕ) (hp : 0 < p) (he : p ≤ E) :
    (∑ n ∈ Ioc M (M+B), hit p n) ≤ ((B+min M E:ℕ):ℝ) / p := by
  have eq : (range B).image (fun i => M+i+1) = Ioc M (M+B) := by
    ext n
    simp only [mem_image,mem_range,mem_Ioc]
    constructor
    · rintro ⟨i,hi,rfl⟩; omega
    · intro h; exact ⟨n-M-1,by omega,by omega⟩
  have inj : Set.InjOn (fun i : ℕ => M+i+1) (range B) := by
    intro i _ j _ hij
    dsimp at hij
    omega
  rw [← eq,sum_image inj,interval_hit,le_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < p)]
  have a := Nat.mul_le_mul_right p (floor_error M B p hp).2
  rw [Nat.add_mul,one_mul] at a
  have b := Nat.mul_le_mul_right p (Nat.sub_le ((M+B)/p) (M/p))
  have c := Nat.div_mul_le_self B p
  have d := Nat.div_mul_le_self (M+B) p
  exact_mod_cast (show ((M+B)/p-M/p)*p ≤ B+min M E by omega)

theorem local_energy (D E M B : ℕ) (h : D ≤ E) (he : 1 ≤ E) (hd : E ≤ 2*D) (hb : M+B < (D+1)^3) :
    (∑ n ∈ Ioc M (M+B), strip D E n ^ 2) ≤ 2 * (((B+min M E:ℕ):ℝ) * (2 * Real.log 4 * Real.log E)) := by
  apply (sum_le_sum (s := Ioc M (M+B)) (fun n hn => strip_point D E n h ((mem_Ioc.mp hn).2.trans_lt hb))).trans
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (block_cost D E he hd) (Nat.cast_nonneg (B+min M E)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_sum]
  have hf := local_hits M B p E (mem_filter.mp hp).2.pos (mem_Ioc.mp (mem_filter.mp hp).1).2
  exact (mul_le_mul_of_nonneg_left hf (sq_nonneg (vonMangoldt p))).trans (le_of_eq (by ring))

def localPair (D E P Q N M B H : ℕ) (w : ℕ → ℝ) :=
  ∑ n ∈ Ioc M (M+B), strip D E n * osc (N-n) H w (strip P Q)

theorem local_sq (D E P Q N M B H : ℕ) (w : ℕ → ℝ)
    (h : D ≤ E) (he : 1 ≤ E) (hd : E ≤ 2*D) (hc : M+B < (D+1)^3)
    (hn : M+B+H+Q < N) (hb : 1 ≤ B) (hq : 1 ≤ Q) (hp : P ≤ Q)
    (hr : Q ≤ 2*P) (hh : H ≤ P+1) :
    localPair D E P Q N M B H w ^ 2 ≤
    32 * Real.log 4 ^ 2 * Real.log E * Real.log Q *
    (((B+min M E:ℕ):ℝ) * (B-1+(Q:ℝ)^2) * ∑ i ∈ range H, w i ^ 2) := by
  have ht := tail_window (strip D E) w M B N H P Q (by omega) hb hq hp hr hh

  have hq' := Real.log_nonneg (show (1:ℝ) ≤ Q by exact_mod_cast hq)
  have hb' : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
  have hx := local_energy D E M B h he hd hc
  apply ht.trans
  calc
    _ ≤ (2 * Real.log 4 * Real.log Q) *
      (4 * (∑ i ∈ range H, w i ^ 2) * (((B:ℝ)-1+(Q:ℝ)^2) * (2 * (((B+min M E:ℕ):ℝ) * (2 * Real.log 4 * Real.log E))))) := by
      gcongr
    _ = _ := by ring

theorem local_budget (D E P Q N M B H : ℕ) (w : ℕ → ℝ)
    (h : D ≤ E) (he : 1 ≤ E) (hd : E ≤ 2*D) (hc : M+B < (D+1)^3)
    (hn : M+B+H+Q < N) (hb : 1 ≤ B) (hq : 1 ≤ Q) (hp : P ≤ Q)
    (hr : Q ≤ 2*P) (hh : H ≤ P+1) (hen : E ≤ N)
    (hw : (∑ i ∈ range H, w i ^ 2) ≤ (H:ℝ)) (size : (B+min M E) * (B+Q^2) * H ≤ N^2) :
    |localPair D E P Q N M B H w| ≤ 6 * Real.log 4 * N * Real.log N := by
  have hb0 : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
  have hE : (1:ℝ) ≤ E := by exact_mod_cast he
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (he.trans hen)
  have lE := Real.log_nonneg hE
  have lQ := Real.log_nonneg hQ
  have lN := Real.log_nonneg hN
  have a := Real.log_le_log (by linarith : (0:ℝ) < E) (by exact_mod_cast hen : (E:ℝ) ≤ N)
  have b := Real.log_le_log (by linarith : (0:ℝ) < Q) (by exact_mod_cast (show Q ≤ N by omega) : (Q:ℝ) ≤ N)
  have c : ((B+min M E:ℕ):ℝ) * (B-1+(Q:ℝ)^2) * (∑ i ∈ range H, w i ^ 2) ≤ (N:ℝ)^2 := by
    apply le_trans _ (show ((B+min M E:ℕ):ℝ) * (B+(Q:ℝ)^2) * H ≤ (N:ℝ)^2 by exact_mod_cast size)
    gcongr; linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (local_sq D E P Q N M B H w h he hd hc hn hb hq hp hr hh).trans
  calc
    _ ≤ 36 * Real.log 4 ^ 2 * Real.log N * Real.log N * (N:ℝ)^2 := by
      gcongr; norm_num
    _ = _ := by ring
end
end TrianglePrimitive
#print axioms TrianglePrimitive.local_energy
#print axioms TrianglePrimitive.local_sq
#print axioms TrianglePrimitive.local_budget



