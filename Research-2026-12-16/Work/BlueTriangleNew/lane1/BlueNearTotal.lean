import BlueNearNarrow
open Finset TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section
def farBand (N X h P Q T U : ℕ) : ℝ :=
  (11*farFreq N X N h P Q T U + 8*farFreq N X (N-h) h P Q T U +
    2*farFreq N X (N-2*h) h P Q T U)/(12*h)

def farTotal (N L : ℕ) (P : ℕ → ℕ) (Q T U : ℕ) : ℝ :=
  ∑ k ∈ range L, farBand N (cutoffH L) (2^k) (P k) Q T U

lemma far_band (N X h P Q T U : ℕ) (hn : 2 ≤ N) (hh : 0 < h) (hu : U ≤ N) (hx : 2*h ≤ X) :
    |narrowBand N X h P Q T U - farBand N X h P Q T U| ≤ 13720*Real.exp 6*N*Real.log N := by
  have w (M : ℕ) (hm : M ≤ N) := abs_le.mp (freq_cost N X M h P Q T U hn hm hu hx)
  have a := w N le_rfl
  have b := w (N-h) (Nat.sub_le _ _)
  have c := w (N-2*h) (Nat.sub_le _ _)
  unfold narrowBand farBand
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<12*h),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith

theorem triangle_far_RH (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N L : ℕ) (P : ℕ → ℕ) (Q T D : ℕ),
    3 ≤ N → admissible N L →
    (∀ k < L, 1 ≤ P k ∧ P k ≤ 2^k ∧ (P k)^3 ≤ N*2^k ∧ P k ≤ N-D) →
    Q^2 ≤ N → T^3 ≤ N^2 → 2*D ≤ N → D^4 ≤ N^3 → Q ≤ N-D → T ≤ N-D →
    |tri N raw raw - farTotal N L P Q T (N-D)| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨C,hc,s⟩ := triangle_narrow_RH rh
  refine ⟨C+82320*Real.exp 6, by positivity, ?_⟩
  intro N L P Q T D hn a hp hq ht hD he hb hg
  have t := s N L P Q T D hn a hp hq ht hD he hb hg
  apply (abs_sub_le _ (narrowTotal N L P Q T (N-D)) _).trans
  have ln : 0 ≤ Real.log N := by linarith [log_lower N (by omega)]
  apply le_trans (add_le_add t (show |narrowTotal N L P Q T (N-D) -
      farTotal N L P Q T (N-D)| ≤ L*(13720*Real.exp 6*N*Real.log N) from by
    unfold narrowTotal farTotal
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ range L, 13720*Real.exp 6*N*Real.log N := by
        refine sum_le_sum fun k hk => ?_
        have hl := mem_range.mp hk
        have hx : 2*2^k ≤ cutoffH L := by
          rw [cutoffH,ite_eq_right (by omega : L ≠ 0)]
          have v := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
          omega
        exact far_band _ _ _ _ _ _ _ (by omega) (by positivity) (by omega) hx
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]))
  have hl : (L:ℝ)+1 ≤ 6*Real.log N :=
    (add_le_add_left (Nat.cast_le.mpr a.2.2) 1).trans (layers N (by omega))
  linarith [mul_le_mul_of_nonneg_right (by linarith : (L:ℝ) ≤ 6*Real.log N)
    (show 0 ≤ 13720*Real.exp 6*N*Real.log N by positivity)]

end
end BlueMobius
#print axioms BlueMobius.triangle_far_RH