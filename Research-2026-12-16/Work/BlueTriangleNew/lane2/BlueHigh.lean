import BlueLowCost
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def highBand (N X h T : ℕ) : ℝ :=
  (11*highDen N X N h T + 8*highDen N X (N-h) h T + 2*highDen N X (N-2*h) h T)/(12*h)

def highTotal (N L T : ℕ) : ℝ :=
  ∑ k ∈ range L, highBand N (cutoffH L) (2^k) T

lemma high_cost (N X h T : ℕ) (hh : 0 < h) (ht : T^3 ≤ N^2) :
    |offBand N X h - highBand N X h T| ≤ 4*N*trueWeight N := by
  have a := abs_le.mp (low_cost N X N h T ht)
  have b := abs_le.mp (low_cost N X (N-h) h T ht)
  have c := abs_le.mp (low_cost N X (N-2*h) h T ht)
  unfold offBand highBand
  rw [← sub_div,abs_div,abs_of_pos (by positivity :
      (0:ℝ)<12*h),div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith

theorem high_triangle (N L T : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (a : admissible N L) (hc : 0 ≤ C) (s : SelbergInput C)
    (ht : T^3 ≤ N^2) :
    |tri N raw raw - highTotal N L T| ≤
      (24+21888*C+198*(49*radCap^2))*N*(Real.log N)^2 := by
  apply (abs_sub_le _ (offTotal N L) _).trans
  apply le_trans (add_le_add (true_triangle_off N L C hn a hc s)
    (show |offTotal N L - highTotal N L T| ≤ 4*N*L*trueWeight N from by
      unfold offTotal highTotal
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _k ∈ range L, 4*(N:ℝ)*trueWeight N := by
          exact sum_le_sum fun k _ => high_cost _ _ _ _ (by positivity) ht
        _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring))
  have hl : (L:ℝ)+1 ≤ 6*Real.log N :=
    (add_le_add_left (Nat.cast_le.mpr a.2.2) 1).trans (layers N (by omega))
  have hu : 1 + Real.log N ≤ 3*Real.log N := by linarith [log_lower N (by omega)]
  have ln : 0 ≤ Real.log N := by linarith
  have hw := true_weight_bound N (by omega)
  have e := mul_le_mul (show (L:ℝ) ≤ 6*Real.log N by linarith)
    (hw.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
    (show 0 ≤ trueWeight N by unfold trueWeight; positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) N)]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.high_triangle
