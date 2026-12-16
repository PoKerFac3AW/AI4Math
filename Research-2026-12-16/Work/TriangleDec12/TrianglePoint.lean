import TriangleCenter
open Finset ArithmeticFunction
namespace TrianglePrimitive
noncomputable section

theorem reflect_window (f : ℕ → ℝ) (H x : ℕ) (v : ℕ → ℝ) (hx : H ≤ x)
    (h0 : v 0 = 0) (he : v H = 0) :
    osc x H (fun i => v (i+1)) f = wbox v f H x - wbox (fun i => v (H-i)) f H (x-H) := by
  have t := sum_range_sub (fun i => v i * f (x+i)) H
  simp only [h0,he,zero_mul,sub_zero,sum_sub_distrib,sub_eq_zero] at t
  unfold osc wbox
  simp only [mul_sub,sum_sub_distrib]
  congr 1

  · rw [← sum_range_reflect (fun i => v (i+1)*f (x-(i+1))) H]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    congr 2 <;> omega

theorem smooth_local (D E P Q N M B H : ℕ) (v : ℕ → ℝ) (C : ℝ)
    (hm : E ≤ M) (hn : M+B+1+H+Q < N) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hq : 1 ≤ Q) (hp : P ≤ Q) (hqp : Q ≤ 2*P) (hr : H ≤ P+1)
    (hes : E^2 ≤ N-H) (hqs : Q^2 ≤ N-H) (hC : 0 ≤ C)
    (h0 : v 0 = 0) (hend : v H = 0) (hv : ∀ i ≤ H, |v i| ≤ 1)
    (hs : (H:ℝ) * (∑ i ∈ range H, (v (i+1)-v i)^2) ≤ C^2) :
    |localPair D E P Q N M B H (fun i => v (i+1))| ≤ (7+2*C) * scaleCost N := by
  let w := fun i => v (i+1)
  let u := fun i => v (H-i)
  have hu : (H:ℝ) * (∑ i ∈ range H, (u (i+1)-u i)^2) ≤ C^2 := by
    rw [← sum_range_reflect]
    apply le_trans _ hs
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    unfold u
    rw [show H-(H-1-i+1)=i by omega,show H-(H-1-i)=i+1 by omega]
    ring
  have a := smooth_center D E P Q N M B H v C hm (by omega) hb hh he hd hed hl hq hp hqp hr
    (by omega) (by omega) hC h0 hend (fun i h => hv i h.le) hs
  have b := smooth_center D E P Q (N-H) M B H u C hm (by omega) hb hh he hd hed hl hq hp hqp hr
    hes hqs hC (by simpa [u] using hend) (by simpa [u] using h0) (fun i _ => hv _ (Nat.sub_le _ _)) hu

  have hsmall : (4:ℝ) ≤ ((N-H:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ N-H by omega)
  have hbig : ((N-H:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N H
  have l4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have l := Real.log_le_log (by norm_num : (0:ℝ) < 4) hsmall
  have ln := Real.log_le_log (by linarith : (0:ℝ) < ((N-H:ℕ):ℝ)) hbig
  have ls := l4.trans l
  have lb := ls.trans ln
  have k : scaleCost (N-H) ≤ scaleCost N := by unfold scaleCost; gcongr
  have hw : (∑ i ∈ range H, w i ^ 2) ≤ (H:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range H, (1:ℝ) := by
        refine sum_le_sum fun i hi => ?_
        have ht := abs_le.mp (hv (i+1) (mem_range.mp hi))
        unfold w; nlinarith [ht.1,ht.2]
      _ = _ := by simp
  have base : |baseline D E P Q N M B H w| ≤ scaleCost N := by
    unfold baseline
    rw [abs_mul,abs_of_nonneg (sum_nonneg (s := primeBlock D E) (fun p _ => div_nonneg (vonMangoldt_nonneg (n := p)) (Nat.cast_nonneg p)))]
    apply (mul_le_mul (label_mean D E he hed) (ripple_total P Q N M B H w hp (by omega) hw) (abs_nonneg _) (by positivity)).trans
    have hprod : (H:ℝ)*Q ≤ 2*N := by
      exact_mod_cast (show H*Q ≤ 2*N by
        apply le_trans (Nat.mul_le_mul_right Q (show H ≤ 2*Q by omega))
        rw [mul_assoc,← sq]; omega)
    calc
      _ = 2 * Real.log 4 * Real.log 4 * ((H:ℝ)*Q) := by ring
      _ ≤ 2 * Real.log 4 * Real.log N * (2*N) := by gcongr; exact hsmall.trans hbig
      _ = _ := by unfold scaleCost; ring
  have eq : localPair D E P Q N M B H w = smoothPair (fluct D E) (fluct P Q) v N M B H -
      smoothPair (fluct D E) (fluct P Q) u (N-H) M B H + baseline D E P Q N M B H w := by
    unfold localPair smoothPair baseline ripple
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun n hn' => ?_
    have := (mem_Ioc.mp hn').2
    have hosc : osc (N-n) H w (strip P Q) = osc (N-n) H w (fluct P Q) := by
      unfold osc fluct
      exact sum_congr rfl fun i _ => by ring
    rw [hosc,reflect_window _ _ _ v (by omega) h0 hend,show N-n-H=N-H-n by omega]
    unfold u fluct
    ring
  change |localPair D E P Q N M B H w| ≤ _
  rw [eq]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) base).trans
  have b' := b.trans (mul_le_mul_of_nonneg_left k (by positivity))
  linarith
end
end TrianglePrimitive
#print axioms TrianglePrimitive.smooth_local

