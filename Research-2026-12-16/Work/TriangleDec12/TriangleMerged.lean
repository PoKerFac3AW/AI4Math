import TriangleFlip
open Finset TriangleTail
namespace TrianglePrimitive
noncomputable section

theorem merged_abs (D E P Q N L B H : ℕ) (w : ℕ → ℝ)
    (hd : D ≤ E) (hp : P ≤ Q) (hn : L+B+H+E < N) (hb : 1 ≤ B)
    (he : 1 ≤ E) (hr : E ≤ 2*D) (hh : H ≤ D+1) (hw : ∀ i < H, |w i| ≤ 1) :
    (∑ n ∈ Ioc L (L+B), |strip P Q n * ripple D E H w (N-n)|)^2 ≤
      8 * Real.log 4 * Real.log N ^ 3 * ((B:ℝ) * (B+(E:ℝ)^2) * H) := by
  have hE : (1:ℝ) ≤ E := by exact_mod_cast he
  have hN : (E:ℝ) ≤ N := by exact_mod_cast (show E ≤ N by omega)
  have lE := Real.log_nonneg hE
  have lN := Real.log_nonneg (hE.trans hN)
  have leE := Real.log_le_log (by linarith : (0:ℝ) < E) hN
  have hw' : (∑ i ∈ range H, w i ^ 2) ≤ (H:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range H, (1:ℝ) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨a,b⟩ := abs_le.mp (hw i (mem_range.mp hi)); nlinarith
      _ = _ := by simp
  have a : (∑ n ∈ Ioc L (L+B), |strip P Q n|^2) ≤ (B:ℝ)*Real.log N ^ 2 := by
    calc
      _ ≤ ∑ _n ∈ Ioc L (L+B), Real.log N ^ 2 := by
        refine sum_le_sum fun n h => ?_
        obtain ⟨u,v⟩ := mem_Ioc.mp h
        exact pow_le_pow_left₀ (abs_nonneg _) (strip_log P Q n N hp (by omega) (by omega)) 2
      _ = _ := by simp [Nat.card_Ioc]
  have b : (∑ n ∈ Ioc L (L+B), |ripple D E H w (N-n)|^2) ≤
      8 * Real.log 4 * Real.log N * H * ((B:ℝ)+(E:ℝ)^2) := by
    simp only [sq_abs]
    apply (reverse_energy w L B N H D E hn hb he hd hr hh).trans
    have h0 : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
    gcongr; linarith
  simp only [abs_mul]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  apply (mul_le_mul a b (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem merged_budget (D E P Q N M B L H : ℕ) (w : ℕ → ℝ)
    (hd : D ≤ E) (hp : P ≤ Q) (hn : N=M+B+L+1) (hm : H+E ≤ M) (hl : H ≤ L)
    (hb : 1 ≤ B) (he : 1 ≤ E) (hr : E ≤ 2*D) (hh : H ≤ D+1) (hw : ∀ i < H, |w i| ≤ 1)
    (size : ((B*(B+E^2)*H:ℕ):ℝ) * Real.log N ≤ (N:ℝ)^2) :
    |localPair D E P Q N M B H w| ≤ 4 * N * Real.log N + 2 * (H:ℝ)^2 * Real.log (↑(N+H:ℕ)) ^ 2 := by
  have lN := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  have z := merged_abs D E P Q N L B H w hd hp (by omega) hb he hr hh hw
  have a : |localPair P Q D E N L B H w| ≤ 4 * N * Real.log N := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_of_sq_le_sq _ (by positivity)
    apply z.trans
    push_cast at size
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ = 8 * Real.log 4 * Real.log N ^ 2 * ((B:ℝ)*(B+(E:ℝ)^2)*H*Real.log N) := by ring
      _ ≤ 8 * 2 * Real.log N ^ 2 * (N:ℝ)^2 := by gcongr
      _ = _ := by ring
  have b := flip_error D E P Q N M B L H w hd hp hn (by omega) hl hw
  have c := abs_add_le (localPair D E P Q N M B H w - localPair P Q D E N L B H w) (localPair P Q D E N L B H w)
  rw [sub_add_cancel] at c
  linarith
end
end TrianglePrimitive
#print axioms TrianglePrimitive.merged_abs
#print axioms TrianglePrimitive.merged_budget
