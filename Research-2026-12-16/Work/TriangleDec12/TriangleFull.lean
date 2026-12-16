import TriangleAll
open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

def fullCost (N : ℕ) : ℝ := 4 * Real.log N ^ 2 * N

theorem full_wenergy (w : ℕ → ℝ) (M B N H P Q : ℕ) (hn : M+B+Q < N) (hp : P ≤ Q)
    (hb : 1 ≤ B) (hq : 1 ≤ Q) (hh : H ≤ P+1) :
    (∑ n ∈ Ioc M (M+B), wbox w (fluct P Q) H (N-n) ^ 2) ≤
      2 * Real.log Q ^ 2 * (∑ i ∈ range H, w i ^ 2) * ((B:ℝ)-1+(Q:ℝ)^2) := by
  let A := fun n => wbox w (fluct P Q) H (N-n)
  have ht := wsieve w A M B N H P Q hn hp hb hq hh
  change (∑ n ∈ Ioc M (M+B), A n * A n)^2 ≤ _ at ht
  simp only [← sq] at ht
  have hb' : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
  have lq := Real.log_nonneg (show (1:ℝ) ≤ Q by exact_mod_cast hq)
  change (∑ n ∈ Ioc M (M+B), A n ^ 2) ≤ _
  rcases (sum_nonneg (s := Ioc M (M+B)) (fun n _ => sq_nonneg (A n))).eq_or_lt with hz|hz
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_right _ hz
  rw [← sq]
  apply ht.trans
  apply le_trans (mul_le_mul_of_nonneg_right (all_cost P Q hq) (by positivity))
  exact le_of_eq (by ring)
theorem full_energy_cap (w : ℕ → ℝ) (M B T H P Q N : ℕ) (hn : M+B+Q < T) (hp : P ≤ Q)
    (hb : 1 ≤ B) (hq : 1 ≤ Q) (hh : H ≤ P+1)
    (hs : Q^2 ≤ N) (hB : B ≤ N) :
    (∑ n ∈ Ioc M (M+B), wbox w (fluct P Q) H (T-n) ^ 2) ≤
      fullCost N * (∑ i ∈ range H, w i ^ 2) := by
  apply (full_wenergy w M B T H P Q hn hp hb hq hh).trans
  have a : (Q:ℝ)^2 ≤ N := by exact_mod_cast hs
  have b : (B:ℝ) ≤ N := by exact_mod_cast hB
  have c : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have l := Real.log_nonneg c
  have t := Real.log_le_log (by linarith : (0:ℝ) < Q) (show (Q:ℝ) ≤ N by nlinarith)
  have u := l.trans t
  have y : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
  calc
    _ ≤ 2 * Real.log N ^ 2 * (∑ i ∈ range H, w i ^ 2) * (2*N) := by gcongr; linarith
    _ = _ := by unfold fullCost; ring

theorem full_forward_cap (w : ℕ → ℝ) (M B k H D E N : ℕ) (hm : E ≤ M) (hd : D ≤ E)
    (hb : 1 ≤ B) (he : 1 ≤ E) (hh : H ≤ D+1)
    (hs : E^2 ≤ N) (hB : B ≤ N) :
    (∑ n ∈ Ioc M (M+B), wbox w (fluct D E) H (n+k) ^ 2) ≤
      fullCost N * (∑ i ∈ range H, w i ^ 2) := by
  apply le_trans _ (full_energy_cap w M B (M+M+B+1+k) H D E N (by omega) hd hb he hh hs hB)
  apply le_of_eq
  refine sum_bij (fun n _ => M+M+B+1-n) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Ioc] at *; omega
  · intro i hi j hj he; simp only [mem_Ioc] at *; omega
  · intro j hj; refine ⟨M+M+B+1-j,?_,?_⟩ <;> simp only [mem_Ioc] at * <;> omega
  · intro i hi; have := (mem_Ioc.mp hi).2
    rw [show M+M+B+1+k-(M+M+B+1-i)=i+k by omega]
theorem full_center (D E P Q N M B H : ℕ) (v : ℕ → ℝ) (C : ℝ)
    (hm : E ≤ M) (hn : M+B+1+Q < N) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hl : H ≤ D+1)
    (hq : 1 ≤ Q) (hp : P ≤ Q) (hr : H ≤ P+1)
    (hes : E^2 ≤ N) (hqs : Q^2 ≤ N) (hC : 0 ≤ C)
    (h0 : v 0 = 0) (hend : v H = 0) (hv : ∀ i < H, |v i| ≤ 1)
    (hs : (H:ℝ) * (∑ i ∈ range H, (v (i+1)-v i)^2) ≤ C^2) :
    |smoothPair (fluct D E) (fluct P Q) v N M B H| ≤ (3+C) * fullCost N := by
  let R := wbox (ramp H) (fluct D E) H
  let G := fun n => wbox v (fluct P Q) H (N-n)
  let W := fun n => wbox (fun i => v (i+1)-v i) (fluct P Q) H (N-n)
  let I := Ioc M (M+B)
  let K := fullCost N
  have h4 : (4:ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
  have l4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have l := Real.log_le_log (by norm_num : (0:ℝ) < 4) h4
  have ln := l4.trans l
  have k0 : 0 ≤ K := by unfold K fullCost; positivity
  have hH : (0:ℝ) < H := by exact_mod_cast hh
  have hB : B ≤ N := by omega
  have fr : (∑ n ∈ I, R (n+1)^2) ≤ K * H :=
    (full_forward_cap (ramp H) M B 1 H D E N hm hd hb he hl hes hB).trans
      (mul_le_mul_of_nonneg_left (ramp_norm H) k0)
  have fg : (∑ n ∈ I, G n ^ 2) ≤ K * H := by
    apply (full_energy_cap v M B N H P Q N (by omega) hp hb hq hr hqs hB).trans
    apply mul_le_mul_of_nonneg_left _ k0
    calc
      _ ≤ ∑ _i ∈ range H, (1:ℝ) := by
        refine sum_le_sum fun i hi => ?_
        have := abs_le.mp (hv i (mem_range.mp hi)); nlinarith [this.1,this.2]
      _ = _ := by simp
  have fb : (∑ n ∈ I, boxSum (fluct D E) H n ^ 2) ≤ K * H := by
    simpa [wbox,boxSum,I,K] using full_forward_cap (fun _ => 1) M B 0 H D E N hm hd hb he hl hes hB
  have main : |(∑ n ∈ I, boxSum (fluct D E) H n * G n) / H| ≤ K := by
    rw [abs_div,Nat.abs_cast,div_le_iff₀ hH]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,sq (K * H)]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul fb fg (by positivity) (by positivity))
  have rem : |∑ n ∈ I, R (n+1) * W n| ≤ C*K := by
    have fw := full_energy_cap (fun i => v (i+1)-v i) M B N H P Q N (by omega) hp hb hq hr hqs hB
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    apply (mul_le_mul fr fw (by positivity) (by positivity)).trans
    calc
      _ = K^2 * ((H:ℝ) * (∑ i ∈ range H, (v (i+1)-v i)^2)) := by unfold K; ring
      _ ≤ K^2 * C^2 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = _ := by ring
  have hramp (i : ℕ) (hi : i < H) : |ramp H i| ≤ 1 := by
    have a : (i:ℝ)+1 ≤ H := by exact_mod_cast (show i+1 ≤ H from hi)
    unfold ramp
    rw [abs_of_nonneg (div_nonneg (by linarith) hH.le),div_le_iff₀ hH]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have eq : (E:ℝ)*Q ≤ N := by
    have e : (E:ℝ)^2 ≤ N := by exact_mod_cast hes
    have q : (Q:ℝ)^2 ≤ N := by exact_mod_cast hqs
    nlinarith [sq_nonneg ((E:ℝ)-Q)]
  have edge (n : ℕ) (a : E < n) (b : Q < N-n) : |R n * G n| ≤ K := by
    rw [abs_mul]
    apply (mul_le_mul (edge_cap (ramp H) D E H n a hd hl hramp) (edge_cap v P Q H (N-n) b hp hr hv)
      (abs_nonneg _) (by positivity)).trans
    calc
      _ = 4 * Real.log 4 ^ 2 * ((E:ℝ)*Q) := by ring
      _ ≤ K := by unfold K fullCost; gcongr
  have el := edge (M+1) (by omega) (by omega)
  have er := edge (M+B+1) (by omega) (by omega)
  rw [smooth_decomp _ _ _ _ _ _ _ hh (by omega) h0 hend]
  change |(∑ n ∈ I, boxSum (fluct D E) H n * G n) / H + (R (M+1)*G (M+1) - R (M+B+1)*G (M+B+1) + ∑ n ∈ I, R (n+1)*W n)| ≤ (3+C)*K
  apply (abs_add_le _ _).trans
  apply (add_le_add main (abs_add_le _ _)).trans
  apply (add_le_add le_rfl (add_le_add (abs_sub _ _) rem)).trans
  linarith
end
end TrianglePrimitive
#print axioms TrianglePrimitive.full_center
