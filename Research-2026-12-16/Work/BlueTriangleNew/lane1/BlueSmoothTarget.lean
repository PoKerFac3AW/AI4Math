import BlueSmoothSum
import BlueRawShift
open Finset TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section
open scoped Classical

def remFreq (N X M h P Q T U J l : ℕ) :=
  residual N M h J l X (fun p r => guardDen P Q T U p r ∧ ¬localEdge N p r)

def remCost (C : ℝ) := moveCost C + 3430 * Real.exp 6

theorem rem_cost (N X M h P Q T D J l : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (hp : 1 ≤ P) (hp' : P ≤ h) (hh : h ≤ N)
    (hs : P^3 ≤ N*h) (hq : Q^2 ≤ N) (ht : T^3 ≤ N^2)
    (hD : 2*D ≤ N) (he : D^4 ≤ N^3) (ha : P ≤ N-D)
    (hb : Q ≤ N-D) (hg : T ≤ N-D)
    (hx : 2*h+1 ≤ X) (hm : M ≤ N) (hc : 0 ≤ C) (s : SelbergInput C)
    (cx : (1+Real.log N)^2*X ≤ N) (hj : 0 < J) (hjN : J ≤ N)
    (hl : N^2 ≤ 2^l) (hjx : l*J ≤ X) (hjM : 2*(X+l*J)+1 ≤ M) :
    |farFreq N X M h P Q T (N-D) - remFreq N X M h P Q T (N-D) J l| ≤
      remCost C*N*h*Real.log N := by
  let f := fun Y => farFreq N Y M h P Q T (N-D)
  have w : |f X - smoothX J f l X| ≤ moveCost C*N*h*Real.log N := by
    apply smooth_stability J l X f _ _ hj
    intro Y xy y
    have yy : (Y:ℝ) ≤ 2*X := by exact_mod_cast (by omega : Y ≤ 2*X)
    have cy := mul_le_mul_of_nonneg_left yy (sq_nonneg (1+Real.log N))
    exact far_move N X Y M h P Q T D C hn hp hp' hh hs hq ht hD he ha hb hg hx hm hc s xy
      (by omega) (by linarith)
  apply (abs_sub_le _ (smoothX J f l X) _).trans
  apply (add_le_add w (distant_sum N M h J l X (fun p r => guardDen P Q T (N-D) p r ∧ ¬localEdge N p r)
    (by omega) hjM hj hjN hl)).trans
  unfold remCost; exact le_of_eq (by ring)

def remBand (N X h P Q T U J l : ℕ) : ℝ :=
  (11*remFreq N X N h P Q T U J l + 8*remFreq N X (N-h) h P Q T U J l +
    2*remFreq N X (N-2*h) h P Q T U J l)/(12*h)
def remTotal (N L : ℕ) (P : ℕ → ℕ) (Q T U J l : ℕ) : ℝ :=
  ∑ k ∈ range L, remBand N (cutoffH L) (2^k) (P k) Q T U J l

theorem rem_band (N X h P Q T D J l : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (hp : 1 ≤ P) (hp' : P ≤ h) (hh : h ≤ N)
    (hs : P^3 ≤ N*h) (hq : Q^2 ≤ N) (ht : T^3 ≤ N^2)
    (hD : 2*D ≤ N) (he : D^4 ≤ N^3) (ha : P ≤ N-D)
    (hb : Q ≤ N-D) (hg : T ≤ N-D)
    (hx : 2*h+1 ≤ X) (hc : 0 ≤ C) (s : SelbergInput C)
    (cx : (1+Real.log N)^2*X ≤ N) (hj : 0 < J) (hjN : J ≤ N)
    (hl : N^2 ≤ 2^l) (hjx : l*J ≤ X) (hjM : 5*X+1 ≤ N) :
    |farBand N X h P Q T (N-D) - remBand N X h P Q T (N-D) J l| ≤
      2*remCost C*N*Real.log N := by
  have w (M : ℕ) (hm : M ≤ N) (hv : 2*(X+l*J)+1 ≤ M) := abs_le.mp
    (rem_cost N X M h P Q T D J l C hn hp hp' hh hs hq ht hD he ha hb hg hx hm hc s cx hj hjN hl hjx hv)
  have a := w N le_rfl (by omega)
  have b := w (N-h) (Nat.sub_le _ _) (by omega)
  have c := w (N-2*h) (Nat.sub_le _ _) (by omega)
  have h0 : 0 < h := by omega
  unfold farBand remBand
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<12*h),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith
theorem triangle_smooth_RH (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N L : ℕ) (P : ℕ → ℕ) (Q T D J l : ℕ),
    3 ≤ N → admissible N L →
    (∀ k < L, 1 ≤ P k ∧ P k ≤ 2^k ∧ (P k)^3 ≤ N*2^k ∧ P k ≤ N-D) →
    Q^2 ≤ N → T^3 ≤ N^2 → 2*D ≤ N → D^4 ≤ N^3 → Q ≤ N-D → T ≤ N-D →
    0 < J → J ≤ N → N^2 ≤ 2^l → l*J ≤ cutoffH L → 5*cutoffH L+1 ≤ N →
    |tri N raw raw - remTotal N L P Q T (N-D) J l| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨K,hK,b⟩ := triangle_far_RH rh
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  refine ⟨K+12*remCost C, by unfold remCost moveCost unionCost edgeCost; positivity, ?_⟩
  intro N L P Q T D J l hn a hp hq ht hD he hb hg hj hjN hl0 hjx hjM
  have t := b N L P Q T D hn a hp hq ht hD he hb hg
  apply (abs_sub_le _ (farTotal N L P Q T (N-D)) _).trans
  have ln : 0 ≤ Real.log N := by linarith [log_lower N (by omega)]
  apply le_trans (add_le_add t (show |farTotal N L P Q T (N-D) -
      remTotal N L P Q T (N-D) J l| ≤ L*(2*remCost C*N*Real.log N) from by
    unfold farTotal remTotal
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ range L, 2*remCost C*N*Real.log N := by
        refine sum_le_sum fun k hk => ?_
        have hl := mem_range.mp hk
        have hx : 2*2^k+1 ≤ cutoffH L := by
          rw [cutoffH,ite_eq_right (by omega : L ≠ 0)]
          have v := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
          omega
        obtain ⟨e,f,g,u⟩ := hp k hl
        exact rem_band N (cutoffH L) (2^k) (P k) Q T D J l C hn e f (by omega) g hq ht hD he u hb hg hx hc.le s a.1 hj hjN hl0 hjx hjM
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]))
  have hl : (L:ℝ)+1 ≤ 6*Real.log N :=
    (add_le_add_left (Nat.cast_le.mpr a.2.2) 1).trans (layers N (by omega))
  linarith [mul_le_mul_of_nonneg_right (by linarith : (L:ℝ) ≤ 6*Real.log N)
    (show 0 ≤ 2*remCost C*N*Real.log N by unfold remCost moveCost unionCost edgeCost; positivity)]

end
end BlueMobius
#print axioms BlueMobius.rem_band
#print axioms BlueMobius.triangle_smooth_RH