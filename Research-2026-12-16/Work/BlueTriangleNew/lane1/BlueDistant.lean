import BlueSmoothPhase
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

def distant (J : ℕ) (p r : Fr) : Prop := 4 ≤ (J:ℝ)*‖1-e (gapC p r)‖

lemma chord_neg (d : ℝ) : ‖1-e (-d)‖ = ‖1-e d‖ := by
  rw [e_neg,show 1-star (e d) = star (1-e d) by rw [star_sub,star_one],norm_star]

lemma avg_decay (J : ℕ) (d : ℝ) (hj : 0 < J) (ha : 4 ≤ (J:ℝ)*‖1-e d‖) :
    ‖avgPhase J d‖ ≤ 1/2 := by
  have hn := norm_sub_le (e (d*↑(0:ℕ))) (e (d*↑J))
  rw [norm_e,norm_e,← geom_telescope d 0 J (by omega),Nat.Ico_zero_eq_range,norm_mul] at hn
  rw [avgPhase,norm_div,Complex.norm_natCast]
  have y : 0 < ‖1-e d‖ := by
    by_contra! ht
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) J) ht]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ y
  unfold block;linarith

theorem distant_decay (N X M h J k : ℕ) (p r : Fr) (hm : 2*(X+k*J)+1 ≤ M)
    (hj : 0 < J) (ha : distant J p r) :
    |smoothX J (fun Y => cell N Y M h p r) k X| ≤
    ((J:ℝ)*(1/2:ℝ)^k)*(A N h p * A N h r) := by
  unfold distant at ha
  have hd : 1-e (gapC p r) ≠ 0 := by
    intro he
    rw [he,norm_zero,mul_zero] at ha;norm_num at ha
  have hpos := norm_pos_iff.mpr hd
  have hx := pow_le_pow_left₀ (norm_nonneg _) (avg_decay J (gapC p r) hj ha) k
  have hy := pow_le_pow_left₀ (norm_nonneg _) (avg_decay J (-gapC p r) hj (by rw [chord_neg]; exact ha)) k
  rw [smooth_formula N X M h J k p r hm hd]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_div,mul_comm _ (A _ _ _ * A _ _ _)]
  have b : ‖factorC N M h p r‖ = A N h p * A N h r := by
    rw [factorC,norm_mul,norm_e,mul_one,norm_mul]; rfl
  rw [b]
  apply mul_le_mul_of_nonneg_left _ (by unfold A; positivity)
  rw [div_le_iff₀ hpos]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,norm_e,one_mul,norm_pow]
  have t := mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ)≤ (1/2:ℝ)^k)
  linarith [show 0 ≤ (1/2:ℝ)^k by positivity]
end
end BlueMobius
#print axioms BlueMobius.distant_decay