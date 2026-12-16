import BlueUnion
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def survivorBand (N X h P Q T : ℕ) : ℝ :=
  (11*survivor N X N h P Q T + 8*survivor N X (N-h) h P Q T +
    2*survivor N X (N-2*h) h P Q T)/(12*h)

def survivorTotal (N L : ℕ) (P : ℕ → ℕ) (Q T : ℕ) : ℝ :=
  ∑ k ∈ range L, survivorBand N (cutoffH L) (2^k) (P k) Q T

lemma survivor_band (N X h P Q T : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (hp : 1 ≤ P) (hp' : P ≤ h) (hh : h ≤ N)
    (hs : P^3 ≤ N*h) (hq : Q^2 ≤ N) (ht : T^3 ≤ N^2)
    (hx : 2*h+1 ≤ X) (hc : 0 ≤ C) (s : SelbergInput C) :
    |adjBand N X h (cut X 1 h (fun _ => 0)) - survivorBand N X h P Q T| ≤
      2*unionCost C*N*Real.log N := by
  have w : shifted X h (cut X 1 h (fun _ => 0)) = rawClipped X h := by
    funext i
    simp [shifted,cut,signal,amp,rawClipped]
  have a := abs_le.mp (survivor_cost N X N h P Q T C hn hp hp' hh hs hq ht hx le_rfl hc s)
  have b := abs_le.mp (survivor_cost N X (N-h) h P Q T C hn hp hp' hh hs hq ht hx (Nat.sub_le _ _) hc s)
  have c := abs_le.mp (survivor_cost N X (N-2*h) h P Q T C hn hp hp' hh hs hq ht hx (Nat.sub_le _ _) hc s)
  have hh' : 0 < h := by omega
  unfold adjBand survivorBand adjusted
  rw [w,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<12*h),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith

theorem triangle_survivor (N L : ℕ) (P : ℕ → ℕ) (Q T : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (a : admissible N L) (hc : 0 ≤ C) (s : SelbergInput C)
    (hp : ∀ k < L, 1 ≤ P k ∧ P k ≤ 2^k ∧ (P k)^3 ≤ N*2^k)
    (hq : Q^2 ≤ N) (ht : T^3 ≤ N^2) :
    |tri N raw raw - survivorTotal N L P Q T| ≤
      (24+21888*C+12*unionCost C)*N*(Real.log N)^2 := by
  have t := spectral_target N L (fun _ => 1) (fun _ _ => 0) C 0 hn a hc le_rfl s (by
    intro k _
    refine ⟨le_rfl,Nat.one_le_iff_ne_zero.mpr (by positivity),?_,?_⟩
    · rw [one_pow]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · simp [spectrum])
  norm_num at t
  apply (abs_sub_le _ (adjustedSum N L (fun _ => 1) (fun _ _ => 0)) _).trans
  have ln : 0 ≤ Real.log N := by linarith [log_lower N (by omega)]
  have cu : cutoffH L ≤ N := by
    have v : (1:ℝ) ≤ (1+Real.log N)^2 := by nlinarith
    have x := (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (cutoffH L)) v).trans a.1
    exact_mod_cast x
  apply le_trans (add_le_add t (show |adjustedSum N L (fun _ => 1) (fun _ _ => 0) -
      survivorTotal N L P Q T| ≤ L*(2*unionCost C*N*Real.log N) from by
    unfold adjustedSum survivorTotal
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ range L, 2*unionCost C*N*Real.log N := by
        refine sum_le_sum fun k hk => ?_
        have hl := mem_range.mp hk
        obtain ⟨e,f,g⟩ := hp k hl
        have hx : 2*2^k+1 ≤ cutoffH L := by
          rw [cutoffH,ite_eq_right (by omega : L ≠ 0)]
          have v := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
          omega
        exact survivor_band _ _ _ _ _ _ _ hn e f (by omega) g hq ht hx hc s
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]))
  have hl : (L:ℝ)+1 ≤ 6*Real.log N :=
    (add_le_add_left (Nat.cast_le.mpr a.2.2) 1).trans (layers N (by omega))
  linarith [mul_le_mul_of_nonneg_right (by linarith : (L:ℝ) ≤ 6*Real.log N)
    (show 0 ≤ 2*unionCost C*N*Real.log N by unfold unionCost; positivity)]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.triangle_survivor
