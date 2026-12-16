import TriangleCaps
open Finset
namespace TrianglePrimitive
noncomputable section

theorem smooth_center (D E P Q N M B H : ℕ) (v : ℕ → ℝ) (C : ℝ)
    (hm : E ≤ M) (hn : M+B+1+Q < N) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hq : 1 ≤ Q) (hp : P ≤ Q) (hqp : Q ≤ 2*P) (hr : H ≤ P+1)
    (hes : E^2 ≤ N) (hqs : Q^2 ≤ N) (hC : 0 ≤ C)
    (h0 : v 0 = 0) (hend : v H = 0) (hv : ∀ i < H, |v i| ≤ 1)
    (hs : (H:ℝ) * (∑ i ∈ range H, (v (i+1)-v i)^2) ≤ C^2) :
    |smoothPair (fluct D E) (fluct P Q) v N M B H| ≤ (3+C) * scaleCost N := by
  let R := wbox (ramp H) (fluct D E) H
  let G := fun n => wbox v (fluct P Q) H (N-n)
  let W := fun n => wbox (fun i => v (i+1)-v i) (fluct P Q) H (N-n)
  let I := Ioc M (M+B)
  let K := scaleCost N
  have h4 : (4:ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
  have l4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have l := Real.log_le_log (by norm_num : (0:ℝ) < 4) h4
  have ln := l4.trans l
  have k0 : 0 ≤ K := by unfold K scaleCost; positivity
  have hH : (0:ℝ) < H := by exact_mod_cast hh
  have hB : B ≤ N := by omega
  have fr : (∑ n ∈ I, R (n+1)^2) ≤ K * H :=
    (forward_cap (ramp H) M B 1 H D E N hm hd hb he hl hed hes hB).trans
      (mul_le_mul_of_nonneg_left (ramp_norm H) k0)
  have fg : (∑ n ∈ I, G n ^ 2) ≤ K * H := by
    apply (energy_cap v M B N H P Q N (by omega) hp hb hq hr hqp hqs hB).trans
    apply mul_le_mul_of_nonneg_left _ k0
    calc
      _ ≤ ∑ _i ∈ range H, (1:ℝ) := by
        refine sum_le_sum fun i hi => ?_
        have := abs_le.mp (hv i (mem_range.mp hi)); nlinarith [this.1,this.2]
      _ = _ := by simp
  have fb : (∑ n ∈ I, boxSum (fluct D E) H n ^ 2) ≤ K * H := by
    simpa [wbox,boxSum,I,K] using forward_cap (fun _ => 1) M B 0 H D E N hm hd hb he hl hed hes hB
  have main : |(∑ n ∈ I, boxSum (fluct D E) H n * G n) / H| ≤ K := by
    rw [abs_div,Nat.abs_cast,div_le_iff₀ hH]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,sq (K * H)]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul fb fg (by positivity) (by positivity))
  have rem : |∑ n ∈ I, R (n+1) * W n| ≤ C*K := by
    have fw := energy_cap (fun i => v (i+1)-v i) M B N H P Q N (by omega) hp hb hq hr hqp hqs hB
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
      _ = 4 * Real.log 4 * Real.log 4 * ((E:ℝ)*Q) := by ring
      _ ≤ K := by unfold K scaleCost; gcongr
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
#print axioms TrianglePrimitive.smooth_center
