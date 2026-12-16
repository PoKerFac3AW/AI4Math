import TrianglePoint
open Finset ArithmeticFunction
namespace TrianglePrimitive
noncomputable section

theorem split_center (D E P Q N M B H X Y T : ℕ) (v : ℕ → ℝ) (C : ℝ)
    (hm : E ≤ M) (hn : M+B+1+Q < N) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hq : 1 ≤ Q) (hp : P ≤ Q) (hqp : Q ≤ 2*P) (hr : H ≤ P+1)
    (hes : E^2 ≤ X) (hqs : Q^2 ≤ Y) (bx : B ≤ X) (byy : B ≤ Y) (ht : N ≤ T) (prod : X*Y ≤ T^2) (hC : 0 ≤ C)
    (h0 : v 0 = 0) (hend : v H = 0) (hv : ∀ i < H, |v i| ≤ 1)
    (hs : (H:ℝ) * (∑ i ∈ range H, (v (i+1)-v i)^2) ≤ C^2) :
    |smoothPair (fluct D E) (fluct P Q) v N M B H| ≤ (4+2*C) * scaleCost T := by
  let R := wbox (ramp H) (fluct D E) H
  let G := fun n => wbox v (fluct P Q) H (N-n)
  let W := fun n => wbox (fun i => v (i+1)-v i) (fluct P Q) H (N-n)
  let I := Ioc M (M+B)
  let K := scaleCost T
  have h4 : (4:ℝ) ≤ T := by exact_mod_cast (show 4 ≤ T by omega)
  have l4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have l := Real.log_le_log (by norm_num : (0:ℝ) < 4) h4
  have ln := l4.trans l
  have k0 : 0 ≤ K := by unfold K scaleCost; positivity
  have hH : (0:ℝ) < H := by exact_mod_cast hh
  have xy : (X:ℝ)*Y ≤ (T:ℝ)^2 := by exact_mod_cast prod
  have x : (1:ℝ) ≤ X := by exact_mod_cast hb.trans bx
  have y : (1:ℝ) ≤ Y := by exact_mod_cast hb.trans byy
  have logs (Z : ℕ) (hz : (1:ℝ) ≤ Z) (hz' : (Z:ℝ) ≤ (T:ℝ)^2) : scaleCost Z ≤ 2 * (4 * Real.log 4 * Real.log T) * Z := by
    have a := Real.log_le_log (by linarith : (0:ℝ) < Z) hz'
    rw [Real.log_pow] at a
    push_cast at a
    unfold scaleCost
    calc
      _ ≤ 4 * Real.log 4 * (2 * Real.log T) * Z := by gcongr
      _ = _ := by ring
  have lx := logs X x (by nlinarith)
  have ly := logs Y y (by nlinarith)
  have x0 : 0 ≤ scaleCost X := by have := Real.log_nonneg x; unfold scaleCost; positivity
  have y0 : 0 ≤ scaleCost Y := by have := Real.log_nonneg y; unfold scaleCost; positivity
  have cost : scaleCost X * scaleCost Y ≤ (2*K)^2 := by
    apply (mul_le_mul lx ly y0 (by positivity)).trans
    calc
      _ = (2 * (4 * Real.log 4 * Real.log T))^2 * ((X:ℝ)*Y) := by ring
      _ ≤ (2 * (4 * Real.log 4 * Real.log T))^2 * (T:ℝ)^2 := mul_le_mul_of_nonneg_left xy (sq_nonneg _)
      _ = _ := by unfold K scaleCost; ring
  have fr : (∑ n ∈ I, R (n+1)^2) ≤ scaleCost X * H :=
    (forward_cap (ramp H) M B 1 H D E X hm hd hb he hl hed hes bx).trans
      (mul_le_mul_of_nonneg_left (ramp_norm H) x0)
  have fg : (∑ n ∈ I, G n ^ 2) ≤ scaleCost Y * H := by
    apply (energy_cap v M B N H P Q Y (by omega) hp hb hq hr hqp hqs byy).trans
    apply mul_le_mul_of_nonneg_left _ y0
    calc
      _ ≤ ∑ _i ∈ range H, (1:ℝ) := by
        refine sum_le_sum fun i hi => ?_
        have := abs_le.mp (hv i (mem_range.mp hi)); nlinarith [this.1,this.2]
      _ = _ := by simp
  have fb : (∑ n ∈ I, boxSum (fluct D E) H n ^ 2) ≤ scaleCost X * H := by
    simpa [wbox,boxSum,I] using forward_cap (fun _ => 1) M B 0 H D E X hm hd hb he hl hed hes bx
  have main : |(∑ n ∈ I, boxSum (fluct D E) H n * G n) / H| ≤ 2*K := by
    rw [abs_div,Nat.abs_cast,div_le_iff₀ hH]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    apply (mul_le_mul fb fg (by positivity) (by positivity)).trans
    rw [mul_mul_mul_comm,← sq (H:ℝ),mul_pow (2*K)]
    exact mul_le_mul_of_nonneg_right cost (sq_nonneg _)
  have rem : |∑ n ∈ I, R (n+1) * W n| ≤ C*(2*K) := by
    have fw := energy_cap (fun i => v (i+1)-v i) M B N H P Q Y (by omega) hp hb hq hr hqp hqs byy
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    apply (mul_le_mul fr fw (by positivity) (by positivity)).trans
    calc
      _ = (scaleCost X * scaleCost Y) * ((H:ℝ) * (∑ i ∈ range H, (v (i+1)-v i)^2)) := by ring
      _ ≤ (2*K)^2 * C^2 := mul_le_mul cost hs (by positivity) (sq_nonneg _)
      _ = _ := by ring
  have hramp (i : ℕ) (hi : i < H) : |ramp H i| ≤ 1 := by
    have a : (i:ℝ)+1 ≤ H := by exact_mod_cast (show i+1 ≤ H from hi)
    unfold ramp
    rw [abs_of_nonneg (div_nonneg (by linarith) hH.le),div_le_iff₀ hH]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have eq : (E:ℝ)*Q ≤ T := by
    have a : (E:ℝ)^2 ≤ X := by exact_mod_cast hes
    have b : (Q:ℝ)^2 ≤ Y := by exact_mod_cast hqs
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul a b (by positivity) (by positivity)).trans xy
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
  change |(∑ n ∈ I, boxSum (fluct D E) H n * G n) / H + (R (M+1)*G (M+1) - R (M+B+1)*G (M+B+1) + ∑ n ∈ I, R (n+1)*W n)| ≤ (4+2*C)*K
  apply (abs_add_le _ _).trans
  apply (add_le_add main (abs_add_le _ _)).trans
  apply (add_le_add le_rfl (add_le_add (abs_sub _ _) rem)).trans
  linarith

theorem split_local (D E P Q N M B H X Y T : ℕ) (v : ℕ → ℝ) (C : ℝ)
    (hm : E ≤ M) (hn : M+B+1+H+Q < N) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hq : 1 ≤ Q) (hp : P ≤ Q) (hqp : Q ≤ 2*P) (hr : H ≤ P+1)
    (hes : E^2 ≤ X) (hqs : Q^2 ≤ Y) (bx : B ≤ X) (byy : B ≤ Y) (ht : N ≤ T) (prod : X*Y ≤ T^2) (hC : 0 ≤ C)
    (h0 : v 0 = 0) (hend : v H = 0) (hv : ∀ i ≤ H, |v i| ≤ 1)
    (hs : (H:ℝ) * (∑ i ∈ range H, (v (i+1)-v i)^2) ≤ C^2) :
    |localPair D E P Q N M B H (fun i => v (i+1))| ≤ (9+4*C) * scaleCost T := by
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
  have a := split_center D E P Q N M B H X Y T v C hm (by omega) hb hh he hd hed hl hq hp hqp hr
    hes hqs bx byy ht prod hC h0 hend (fun i h => hv i h.le) hs
  have b := split_center D E P Q (N-H) M B H X Y T u C hm (by omega) hb hh he hd hed hl hq hp hqp hr
    hes hqs bx byy (by omega) prod hC (by simpa [u] using hend) (by simpa [u] using h0) (fun i _ => hv _ (Nat.sub_le _ _)) hu

  have hbig : (4:ℝ) ≤ T := by exact_mod_cast (show 4 ≤ T by omega)
  have l4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have ln := Real.log_le_log (by norm_num : (0:ℝ) < 4) hbig
  have lb := l4.trans ln
  have hw : (∑ i ∈ range H, w i ^ 2) ≤ (H:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range H, (1:ℝ) := by
        refine sum_le_sum fun i hi => ?_
        have ht := abs_le.mp (hv (i+1) (mem_range.mp hi))
        unfold w; nlinarith [ht.1,ht.2]
      _ = _ := by simp
  have base : |baseline D E P Q N M B H w| ≤ scaleCost T := by
    unfold baseline
    rw [abs_mul,abs_of_nonneg (sum_nonneg (s := primeBlock D E) (fun p _ => div_nonneg (vonMangoldt_nonneg (n := p)) (Nat.cast_nonneg p)))]
    apply (mul_le_mul (label_mean D E he hed) (ripple_total P Q N M B H w hp (by omega) hw) (abs_nonneg _) (by positivity)).trans
    have heq : E*Q ≤ T := by
      have a : (E*Q)^2 ≤ T^2 := by rw [mul_pow]; exact (Nat.mul_le_mul hes hqs).trans prod
      nlinarith
    have hprod : (H:ℝ)*Q ≤ 2*T := by
      exact_mod_cast (show H*Q ≤ 2*T by
        apply le_trans (Nat.mul_le_mul_right Q (show H ≤ 2*E by omega))
        rw [mul_assoc]; omega)
    calc
      _ = 2 * Real.log 4 * Real.log 4 * ((H:ℝ)*Q) := by ring
      _ ≤ 2 * Real.log 4 * Real.log T * (2*T) := by gcongr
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

  linarith
end
end TrianglePrimitive
#print axioms TrianglePrimitive.split_local


