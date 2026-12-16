import BlueUnionTarget
import BlueEdgeCost
import RHFar
open TriangleSpectrum
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical
namespace BlueMobius
noncomputable section

def narrowBand (N X h P Q T U : ℕ) : ℝ :=
  (11*narrowed N X N h P Q T U + 8*narrowed N X (N-h) h P Q T U +
    2*narrowed N X (N-2*h) h P Q T U)/(12*h)

def narrowTotal (N L : ℕ) (P : ℕ → ℕ) (Q T U : ℕ) : ℝ :=
  ∑ k ∈ range L, narrowBand N (cutoffH L) (2^k) (P k) Q T U

lemma narrow_band (N X h P Q T D : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (hp : 1 ≤ P) (hp' : P ≤ h) (hh : h ≤ N)
    (hs : P^3 ≤ N*h) (hD : 2*D ≤ N) (he : D^4 ≤ N^3) (ha : P ≤ N-D)
    (hb : Q ≤ N-D) (hg : T ≤ N-D)
    (hx : 2*h+1 ≤ X) (hc : 0 ≤ C) (s : SelbergInput C) :
    |survivorBand N X h P Q T - narrowBand N X h P Q T (N-D)| ≤
      2*edgeCost C*N*Real.log N := by
  have w (M : ℕ) (hm : M ≤ N) := abs_le.mp (edge_cost N X M h P Q T D C hn hp hp' hh hs hD he ha hb hg hx hm hc s)
  have a := w N le_rfl
  have b := w (N-h) (Nat.sub_le _ _)
  have c := w (N-2*h) (Nat.sub_le _ _)
  have hh' : 0 < h := by omega
  unfold narrowBand survivorBand
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<12*h),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith

theorem triangle_narrow_RH (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N L : ℕ) (P : ℕ → ℕ) (Q T D : ℕ),
    3 ≤ N → admissible N L →
    (∀ k < L, 1 ≤ P k ∧ P k ≤ 2^k ∧ (P k)^3 ≤ N*2^k ∧ P k ≤ N-D) →
    Q^2 ≤ N → T^3 ≤ N^2 → 2*D ≤ N → D^4 ≤ N^3 → Q ≤ N-D → T ≤ N-D →
    |tri N raw raw - narrowTotal N L P Q T (N-D)| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  refine ⟨24+21888*C+12*unionCost C+12*edgeCost C, by unfold unionCost edgeCost; positivity, ?_⟩
  intro N L P Q T D hn a hp hq ht hD he hb hg
  have t := triangle_survivor N L P Q T C hn a hc.le s (fun k hk =>
    ⟨(hp k hk).1,(hp k hk).2.1,(hp k hk).2.2.1⟩) hq ht
  apply (abs_sub_le _ (survivorTotal N L P Q T) _).trans
  have ln : 0 ≤ Real.log N := by linarith [log_lower N (by omega)]
  have cu : cutoffH L ≤ N := by
    have v : (1:ℝ) ≤ (1+Real.log N)^2 := by nlinarith
    have x := (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (cutoffH L)) v).trans a.1
    exact_mod_cast x
  apply le_trans (add_le_add t (show |survivorTotal N L P Q T -
      narrowTotal N L P Q T (N-D)| ≤ L*(2*edgeCost C*N*Real.log N) from by
    unfold survivorTotal narrowTotal
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ range L, 2*edgeCost C*N*Real.log N := by
        refine sum_le_sum fun k hk => ?_
        have hl := mem_range.mp hk
        obtain ⟨e,f,g,r⟩ := hp k hl
        have hx : 2*2^k+1 ≤ cutoffH L := by
          rw [cutoffH,ite_eq_right (by omega : L ≠ 0)]
          have v := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
          omega
        exact narrow_band _ _ _ _ _ _ _ _ hn e f (by omega) g hD he r hb hg hx hc.le s
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]))
  have hl : (L:ℝ)+1 ≤ 6*Real.log N :=
    (add_le_add_left (Nat.cast_le.mpr a.2.2) 1).trans (layers N (by omega))
  linarith [mul_le_mul_of_nonneg_right (by linarith : (L:ℝ) ≤ 6*Real.log N)
    (show 0 ≤ 2*edgeCost C*N*Real.log N by unfold edgeCost; positivity)]

end
end BlueMobius
#print axioms BlueMobius.triangle_narrow_RH