import BlueTruePacket
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical

namespace TriangleSpectrum
noncomputable section

def trueWeight (N : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 N, (q:ℝ)*‖trueCoeff N q‖^2

def sameDen (N X M h : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 N, cv (clippedPacket N X q h) (clippedPacket N X q h) M

def offDen (N X M h : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 N, ∑ r ∈ (Icc 1 N).erase q,
    cv (clippedPacket N X q h) (clippedPacket N X r h) M

theorem true_split (N X M h : ℕ) (hn : 0 < N) (hx : 2*h+1 ≤ X) (hm : M ≤ N) :
    cv (rawClipped X h) (rawClipped X h) M = offDen N X M h + sameDen N X M h := by
  calc
    _ = ∑ i ∈ range (M+1), ∑ q ∈ Icc 1 N, ∑ r ∈ Icc 1 N,
        clippedPacket N X q h i * clippedPacket N X r h (M-i) := by
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [raw_exact_packets N X h i hn hx (by omega),raw_exact_packets N X h (M-i) hn hx
        (by omega),sum_mul_sum]
    _ = _ := by
      rw [sum_comm,offDen,sameDen,← sum_add_distrib]
      refine sum_congr rfl fun q hq => ?_
      rw [sum_comm]
      exact (sum_erase_add _ (fun r => cv (clippedPacket N X q h) (clippedPacket N X r h) M) hq).symm

theorem sameDen_cost (N X M h : ℕ) (hm : M ≤ N) :
    |sameDen N X M h| ≤ 4*(N:ℝ)*h*trueWeight N := by
  unfold sameDen trueWeight
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun q hq => ?_
  apply le_trans _ ((power_mono _ hm).trans (packet_energy N X q h hq))
  linarith [cv_young (clippedPacket N X q h) (clippedPacket N X q h) M 1 (by norm_num)]

def offBand (N X h : ℕ) : ℝ :=
  (11*offDen N X N h + 8*offDen N X (N-h) h + 2*offDen N X (N-2*h) h)/(12*h)

def offTotal (N L : ℕ) : ℝ :=
  ∑ k ∈ range L, offBand N (cutoffH L) (2^k)

lemma off_cost (N X h : ℕ) (hn : 0 < N) (hh : 0 < h) (hx : 2*h+1 ≤ X) :
    |adjBand N X h (cut X 1 h (fun _ => 0)) - offBand N X h| ≤ 7*N*trueWeight N := by
  have w : shifted X h (cut X 1 h (fun _ => 0)) = rawClipped X h := by
    funext i
    simp [shifted,cut,signal,amp,rawClipped]
  have a := abs_le.mp (sameDen_cost N X N h le_rfl)
  have b := abs_le.mp (sameDen_cost N X (N-h) h (Nat.sub_le _ _))
  have c := abs_le.mp (sameDen_cost N X (N-2*h) h (Nat.sub_le _ _))
  unfold adjBand offBand adjusted
  rw [w,true_split N X N h hn hx le_rfl,true_split N X _ h hn hx (Nat.sub_le _ _),
    true_split N X _ h hn hx (Nat.sub_le _ _),← sub_div,abs_div,abs_of_pos (by positivity :
      (0:ℝ)<12*h),div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith

theorem triangle_off_raw (N L : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (a : admissible N L) (hc : 0 ≤ C) (s : SelbergInput C) :
    |tri N raw raw - offTotal N L| ≤
      (24+21888*C)*N*(Real.log N)^2 + 7*N*L*trueWeight N := by
  have t := spectral_target N L (fun _ => 1) (fun _ _ => 0) C 0 hn a hc le_rfl s (by
    intro k _
    refine ⟨le_rfl,Nat.one_le_iff_ne_zero.mpr (by positivity),?_,?_⟩
    · rw [one_pow]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · simp [spectrum])
  norm_num at t
  apply (abs_sub_le _ (adjustedSum N L (fun _ => 1) (fun _ _ => 0)) _).trans
  refine add_le_add t ?_
  unfold adjustedSum offTotal
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k ∈ range L, 7*(N:ℝ)*trueWeight N := by
      refine sum_le_sum fun k hk => off_cost _ _ _ (by omega) (by positivity) ?_
      have hl := mem_range.mp hk
      rw [cutoffH,ite_eq_right (by omega : L ≠ 0)]
      have v := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
      omega
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];ring

theorem triangle_off (N L : ℕ) (C D : ℝ)
    (hn : 3 ≤ N) (a : admissible N L) (hc : 0 ≤ C) (s : SelbergInput C)
    (hD : 0 ≤ D) (hw : trueWeight N ≤ D*(1+Real.log N)) :
    |tri N raw raw - offTotal N L| ≤
      (24+21888*C+126*D)*N*(Real.log N)^2 := by
  have hl : (L:ℝ)+1 ≤ 6*Real.log N :=
    (add_le_add_left (Nat.cast_le.mpr a.2.2) 1).trans (layers N (by omega))
  have hu : 1 + Real.log N ≤ 3*Real.log N := by linarith [log_lower N (by omega)]
  have ln : 0 ≤ Real.log N := by linarith
  apply (triangle_off_raw N L C hn a hc s).trans
  have e := mul_le_mul (show (L:ℝ) ≤ 6*Real.log N by linarith)
    (hw.trans (mul_le_mul_of_nonneg_left hu hD))
    (show 0 ≤ trueWeight N by unfold trueWeight; positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) N)]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.true_split
#print axioms TriangleSpectrum.sameDen_cost
#print axioms TriangleSpectrum.triangle_off_raw
#print axioms TriangleSpectrum.triangle_off

