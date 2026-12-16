import TriangleBlock
open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

def strip (D E n : ℕ) := primeMass D n - primeMass E n

theorem strip_formula (D E n : ℕ) (h : D ≤ E) :
    strip D E n = ∑ p ∈ (primesAbove D n).filter (· ≤ E), Real.log p := by
  have b : (primesAbove D n).filter (fun p => ¬ p ≤ E) = primesAbove E n := by
    ext p
    simp only [primesAbove,mem_filter]
    grind
  unfold strip primeMass
  rw [← sum_filter_add_sum_filter_not (primesAbove D n) (· ≤ E),b,add_sub_cancel_right]

theorem strip_point (D E n : ℕ) (h : D ≤ E) (hn : n < (D+1)^3) :
    strip D E n ^ 2 ≤ 2 * ∑ p ∈ primeBlock D E, vonMangoldt p ^ 2 * hit p n := by
  let s := (primesAbove D n).filter (· ≤ E)
  have hc : s.card ≤ 2 := (card_filter_le _ _).trans (prime_count hn)
  have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun p => Real.log p)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  rw [strip_formula D E n h]
  apply cs.trans
  apply mul_le_mul (by exact_mod_cast hc) _ (by positivity) (by norm_num)
  have sub : s ⊆ primeBlock D E := by
    intro p hp
    simp only [s,primesAbove,primeBlock,mem_filter,mem_Ioc] at *
    exact ⟨⟨hp.1.1.2,hp.2⟩,hp.1.2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by unfold hit; split <;> positivity))
  refine le_of_eq (sum_congr rfl fun p hp => ?_)
  simp only [s,primesAbove,mem_filter,Nat.mem_properDivisors] at hp
  rw [vonMangoldt_apply_prime hp.1.2,hit,ite_eq_left hp.1.1.1.1,mul_one]

theorem multiples (p B : ℕ) : (∑ n ∈ Ioc 0 B, hit p n) = ((B/p:ℕ):ℝ) := by
  have he : (range B).image Nat.succ = Ioc 0 B := by
    ext n
    simp only [mem_image,mem_range,mem_Ioc]
    constructor
    · rintro ⟨i,hi,rfl⟩; omega
    · intro h; exact ⟨n-1,by omega,by omega⟩
  rw [← he,sum_image (Nat.succ_injective.injOn)]
  simpa only [zero_add,Nat.zero_div,Nat.sub_zero] using interval_hit p 0 B

theorem strip_energy (D E B : ℕ) (h : D ≤ E) (he : 1 ≤ E) (hd : E ≤ 2*D) (hb : B < (D+1)^3) :
    (∑ n ∈ Ioc 0 B, strip D E n ^ 2) ≤ 2 * ((B:ℝ) * (2 * Real.log 4 * Real.log E)) := by
  apply (sum_le_sum (s := Ioc 0 B) (fun n hn => strip_point D E n h ((mem_Ioc.mp hn).2.trans_lt hb))).trans
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (block_cost D E he hd) (Nat.cast_nonneg B))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_sum,multiples]
  have hpos : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
  have hf : ((B/p:ℕ):ℝ) ≤ (B:ℝ)/p := by
    rw [le_div_iff₀ hpos]
    exact_mod_cast Nat.div_mul_le_self B p
  exact (mul_le_mul_of_nonneg_left hf (sq_nonneg (vonMangoldt p))).trans (le_of_eq (by ring))

def stripPair (D E P Q N B H : ℕ) (w : ℕ → ℝ) :=
  ∑ n ∈ Ioc 0 B, strip D E n * osc (N-n) H w (strip P Q)

theorem paired_sq (D E P Q N B H : ℕ) (w : ℕ → ℝ)
    (h : D ≤ E) (he : 1 ≤ E) (hd : E ≤ 2*D) (hc : B < (D+1)^3)
    (hn : B+H+Q < N) (hb : 1 ≤ B) (hq : 1 ≤ Q) (hp : P ≤ Q)
    (hr : Q ≤ 2*P) (hh : H ≤ P+1) :
    stripPair D E P Q N B H w ^ 2 ≤
    32 * Real.log 4 ^ 2 * Real.log E * Real.log Q *
    ((B:ℝ) * (B-1+(Q:ℝ)^2) * ∑ i ∈ range H, w i ^ 2) := by
  have ht := tail_window (strip D E) w 0 B N H P Q (by omega) hb hq hp hr hh
  rw [zero_add] at ht
  have hq' := Real.log_nonneg (show (1:ℝ) ≤ Q by exact_mod_cast hq)
  have hb' : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
  have hx := strip_energy D E B h he hd hc
  apply ht.trans
  calc
    _ ≤ (2 * Real.log 4 * Real.log Q) *
      (4 * (∑ i ∈ range H, w i ^ 2) * (((B:ℝ)-1+(Q:ℝ)^2) * (2 * ((B:ℝ) * (2 * Real.log 4 * Real.log E))))) := by
      gcongr
    _ = _ := by ring

theorem paired_budget (D E P Q N B H : ℕ) (w : ℕ → ℝ)
    (h : D ≤ E) (he : 1 ≤ E) (hd : E ≤ 2*D) (hc : B < (D+1)^3)
    (hn : B+H+Q < N) (hb : 1 ≤ B) (hq : 1 ≤ Q) (hp : P ≤ Q)
    (hr : Q ≤ 2*P) (hh : H ≤ P+1) (hen : E ≤ N)
    (hw : (∑ i ∈ range H, w i ^ 2) ≤ (H:ℝ)) (size : B * (B+Q^2) * H ≤ N^2) :
    |stripPair D E P Q N B H w| ≤ 6 * Real.log 4 * N * Real.log N := by
  have hb0 : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
  have hE : (1:ℝ) ≤ E := by exact_mod_cast he
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (he.trans hen)
  have lE := Real.log_nonneg hE
  have lQ := Real.log_nonneg hQ
  have lN := Real.log_nonneg hN
  have a := Real.log_le_log (by linarith : (0:ℝ) < E) (by exact_mod_cast hen : (E:ℝ) ≤ N)
  have b := Real.log_le_log (by linarith : (0:ℝ) < Q) (by exact_mod_cast (show Q ≤ N by omega) : (Q:ℝ) ≤ N)
  have c : (B:ℝ) * (B-1+(Q:ℝ)^2) * (∑ i ∈ range H, w i ^ 2) ≤ (N:ℝ)^2 := by
    apply le_trans _ (show (B:ℝ) * (B+(Q:ℝ)^2) * H ≤ (N:ℝ)^2 by exact_mod_cast size)
    gcongr; linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (paired_sq D E P Q N B H w h he hd hc hn hb hq hp hr hh).trans
  calc
    _ ≤ 36 * Real.log 4 ^ 2 * Real.log N * Real.log N * (N:ℝ)^2 := by
      gcongr; norm_num
    _ = _ := by ring
end
end TrianglePrimitive
#print axioms TrianglePrimitive.strip_energy
#print axioms TrianglePrimitive.paired_sq
#print axioms TrianglePrimitive.paired_budget


