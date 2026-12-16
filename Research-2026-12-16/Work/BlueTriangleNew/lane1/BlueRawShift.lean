import BlueSmoothPhase
open Finset TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

lemma raw_two (N M X h : ℕ) (C : ℝ) (hn : 3 ≤ N) (hm : M ≤ N)
    (hc : 0 ≤ C) (s : SelbergInput C) :
    power2 (rawClipped X h) M ≤ 128*C*(1+Real.log N)^2*M*h := by
  have w := J_window N M (by omega) hm C hc (from_integral C s) h
  have z : 0 ≤ energy raw M (2*h) := by unfold energy; positivity
  have t : (↑(min h M):ℝ) ≤ h := by exact_mod_cast min_le_left h M
  have u := w.trans (mul_le_mul_of_nonneg_left t (by positivity))
  linarith [haar_step M X h]

lemma raw_shift (N M X Y h : ℕ) (C : ℝ) (hn : 3 ≤ N) (hm : M ≤ N)
    (xy : X ≤ Y) (hy : Y ≤ N) (cy : (1+Real.log N)^2*Y ≤ 2*N)
    (hc : 0 ≤ C) (s : SelbergInput C) :
    |cv (rawClipped X h) (rawClipped X h) M - cv (rawClipped Y h) (rawClipped Y h) M| ≤
      1152*C*N*h*Real.log N := by
  let D := fun i => rawClipped X h i - rawClipped Y h i
  let u := 1+Real.log N
  have a := log_lower N (by omega)
  have hu : 0 < u := by unfold u;linarith
  have hd : power2 D M ≤ 256*C*N*h := by
    calc
      _ ≤ power2 (rawClipped X h) Y := by
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (by omega :
          min M Y + 1 ≤ Y + 1)) (fun _ _ _ => sq_nonneg _))
        unfold power2
        rw [← sum_subset (range_mono (by omega : min M Y+1 ≤ M+1)) (fun i hi ho => by
          have := mem_range.mp hi
          have : Y < i := by simp only [mem_range] at ho;omega
          simp [D,rawClipped,this,xy.trans_lt this])]
        refine sum_le_sum fun i hi => ?_
        have := mem_range.mp hi
        simp [D,rawClipped,show ¬ (Y < i) by omega]
      _ ≤ _ := by
        apply (raw_two N Y X h C hn hy hc s).trans
        linarith [mul_le_mul_of_nonneg_left cy (by positivity : 0 ≤ C*h)]
  have cross (Z : ℕ) : |cv (rawClipped Z h) D M| ≤ 192*C*N*h*u := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*u)
    apply (cv_young _ _ _ _ hu.le).trans
    have y := raw_two N N Z h C hn le_rfl hc s
    have p := (power_mono (rawClipped Z h) hm).trans y
    apply (add_le_add p (mul_le_mul_of_nonneg_left hd (sq_nonneg u))).trans
    unfold u
    exact le_of_eq (by ring)
  have v : cv (rawClipped X h) (rawClipped X h) M - cv (rawClipped Y h) (rawClipped Y h) M =
      cv (rawClipped X h) D M + cv (rawClipped Y h) D M := by
    have e := cv_swap (rawClipped X h) (rawClipped Y h) M
    unfold D
    unfold cv at *
    simp only [mul_sub,sum_sub_distrib]
    linarith
  rw [v]
  apply ((abs_add_le _ _).trans (add_le_add (cross X) (cross Y))).trans
  linarith [mul_le_mul_of_nonneg_left (show u ≤ 3*Real.log N by unfold u;linarith)
    (by positivity : 0 ≤ C*N*h)]

def moveCost (C : ℝ) := 2*(unionCost C+edgeCost C+6860*Real.exp 6)+1152*C

lemma far_move (N X Y M h P Q T D : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (hp : 1 ≤ P) (hp' : P ≤ h) (hh : h ≤ N)
    (hs : P^3 ≤ N*h) (hq : Q^2 ≤ N) (ht : T^3 ≤ N^2)
    (hD : 2*D ≤ N) (he : D^4 ≤ N^3) (ha : P ≤ N-D)
    (hb : Q ≤ N-D) (hg : T ≤ N-D)
    (hx : 2*h+1 ≤ X) (hm : M ≤ N) (hc : 0 ≤ C) (s : SelbergInput C)
    (xy : X ≤ Y) (hy : Y ≤ N) (cy : (1+Real.log N)^2*Y ≤ 2*N) :
    |farFreq N X M h P Q T (N-D) - farFreq N Y M h P Q T (N-D)| ≤
      moveCost C*N*h*Real.log N := by
  have w (Z : ℕ) (hz : 2*h+1 ≤ Z) :
      |cv (rawClipped Z h) (rawClipped Z h) M - farFreq N Z M h P Q T (N-D)| ≤
      (unionCost C+edgeCost C+6860*Real.exp 6)*N*h*Real.log N := by
    have p := abs_le.mp (survivor_cost N Z M h P Q T C hn hp hp' hh hs hq ht hz hm hc s)
    have q := abs_le.mp (edge_cost N Z M h P Q T D C hn hp hp' hh hs hD he ha hb hg hz hm hc s)
    have r := abs_le.mp (freq_cost N Z M h P Q T (N-D) (by omega) hm (by omega) (by omega))
    rw [abs_le];constructor <;>linarith
  have a := abs_le.mp (w X hx)
  have b := abs_le.mp (w Y (hx.trans xy))
  have e := abs_le.mp (raw_shift N M X Y h C hn hm xy hy cy hc s)
  unfold moveCost
  rw [abs_le];constructor <;>linarith

theorem smooth_stability (J k X : ℕ) (f : ℕ → ℝ) (A B : ℝ) (hj : 0 < J)
    (hf : ∀ Y, X ≤ Y → Y ≤ X+k*J → |A - f Y| ≤ B) :
    |A - smoothX J f k X| ≤ B := by
  induction k generalizing X with
  | zero => exact hf X le_rfl (Nat.le_add_right _ _)
  | succ k ih =>
    rw [smoothX]
    have j : (0:ℝ) < J := by positivity
    rw [← mul_div_cancel_right₀ A j.ne',← sub_div,abs_div,abs_of_pos j,div_le_iff₀ j,
      show A * (J:ℝ) = ∑ _t ∈ range J, A by rw [sum_const,card_range,nsmul_eq_mul,mul_comm],← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (show (∑ _t ∈ range J, B) ≤ B * J by rw [sum_const,card_range,nsmul_eq_mul,mul_comm])
    refine sum_le_sum fun t ht => ih (X+t) ?_
    intro Y h1 h2
    have g := mem_range.mp ht
    rw [Nat.succ_mul k J] at hf
    exact hf Y (by omega) (by omega)
end
end BlueMobius
#print axioms BlueMobius.raw_shift
#print axioms BlueMobius.far_move
#print axioms BlueMobius.smooth_stability