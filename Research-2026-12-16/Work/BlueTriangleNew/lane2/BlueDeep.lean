import BlueWideUnion
import BlueUnionRH
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section
lemma wide_band (N X h P Q T : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (hp : 1 ≤ P) (hp' : P ≤ h) (hh : h ≤ N)
    (hs : P^3 ≤ N*h) (hq : Q ≤ N) (qwide : (Q:ℝ)^2 ≤ N*(1+Real.log N)) (ht : T^3 ≤ N^2)
    (hx : 2*h+1 ≤ X) (hc : 0 ≤ C) (s : SelbergInput C) :
    |adjBand N X h (cut X 1 h (fun _ => 0)) - survivorBand N X h P Q T| ≤
      2*wideCost C*N*Real.log N := by
  have w : shifted X h (cut X 1 h (fun _ => 0)) = rawClipped X h := by
    funext i
    simp [shifted,cut,signal,amp,rawClipped]
  have a := abs_le.mp (wide_survivor_cost N X N h P Q T C hn hp hp' hh hs hq qwide ht hx le_rfl hc s)
  have b := abs_le.mp (wide_survivor_cost N X (N-h) h P Q T C hn hp hp' hh hs hq qwide ht hx (Nat.sub_le _ _) hc s)
  have c := abs_le.mp (wide_survivor_cost N X (N-2*h) h P Q T C hn hp hp' hh hs hq qwide ht hx (Nat.sub_le _ _) hc s)
  have hh' : 0 < h := by omega
  unfold adjBand survivorBand adjusted
  rw [w,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<12*h),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith

theorem wide_compare (N L : ℕ) (P : ℕ → ℕ) (Q T : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (a : admissible N L) (hc : 0 ≤ C) (s : SelbergInput C)
    (hp : ∀ k < L, 1 ≤ P k ∧ P k ≤ 2^k ∧ (P k)^3 ≤ N*2^k)
    (hq : Q ≤ N) (qwide : (Q:ℝ)^2 ≤ N*(1+Real.log N)) (ht : T^3 ≤ N^2) :
    |tri N raw raw - survivorTotal N L P Q T| ≤
      (24+21888*C+12*wideCost C)*N*(Real.log N)^2 := by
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
      survivorTotal N L P Q T| ≤ L*(2*wideCost C*N*Real.log N) from by
    unfold adjustedSum survivorTotal
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ range L, 2*wideCost C*N*Real.log N := by
        refine sum_le_sum fun k hk => ?_
        have hl := mem_range.mp hk
        obtain ⟨e,f,g⟩ := hp k hl
        have hx : 2*2^k+1 ≤ cutoffH L := by
          rw [cutoffH,ite_eq_right (by omega : L ≠ 0)]
          have v := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
          omega
        exact wide_band _ _ _ _ _ _ _ hn e f (by omega) g hq qwide ht hx hc s
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]))
  have hl : (L:ℝ)+1 ≤ 6*Real.log N :=
    (add_le_add_left (Nat.cast_le.mpr a.2.2) 1).trans (layers N (by omega))
  linarith [mul_le_mul_of_nonneg_right (by linarith : (L:ℝ) ≤ 6*Real.log N)
    (show 0 ≤ 2*wideCost C*N*Real.log N by unfold wideCost; positivity)]

def wideQ (N : ℕ) := Nat.nthRoot 2 ⌊(N:ℝ)*(1+Real.log N)⌋₊

theorem wideQ_spec (N : ℕ) (hn : 3 ≤ N) :
    wideQ N ≤ N ∧ (wideQ N:ℝ)^2 ≤ N*(1+Real.log N) := by
  have hl : 0 ≤ Real.log N := by linarith [log_lower N (by omega)]
  have u : (wideQ N:ℝ)^2 ≤ N*(1+Real.log N) := by
    have v : (wideQ N)^2 ≤ ⌊(N:ℝ)*(1+Real.log N)⌋₊ :=
      (Nat.le_nthRoot_iff (by decide : 2≠0)).mp le_rfl
    exact (show (wideQ N:ℝ)^2 ≤ (⌊(N:ℝ)*(1+Real.log N)⌋₊:ℝ) by exact_mod_cast v).trans
      (Nat.floor_le (by positivity))
  refine ⟨?_,u⟩
  have l := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<N)
  have w : (wideQ N:ℝ) ≤ N := by
    nlinarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) N),Nat.cast_nonneg (α:=ℝ) N]
  exact_mod_cast w

def deepCross (N L : ℕ) :=
  survivorTotal N L (edgeCut N) (wideQ N) (Nat.nthRoot 3 (N^2))

theorem deep_compare (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
      |tri N raw raw - deepCross N L| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  refine ⟨24+21888*C+12*wideCost C, by unfold wideCost; positivity, ?_⟩
  intro N L hn a
  apply wide_compare _ _ _ _ _ C hn a hc.le s
  · intro k _
    unfold edgeCut
    refine ⟨le_min (Nat.one_le_iff_ne_zero.mpr (by positivity)) ?_,min_le_left _ _,?_⟩
    · rw [Nat.le_nthRoot_iff (by decide : 3 ≠ 0),one_pow]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · exact (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mp (min_le_right _ _)
  · exact (wideQ_spec N hn).1
  · exact (wideQ_spec N hn).2
  · exact (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mp le_rfl

def DeepBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
    |deepCross N L| ≤ K*N*(Real.log N)^2

theorem rh_deep_iff :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → DeepBound) := by
  change (RiemannHypothesis → SharpBound) ↔ _
  constructor
  · intro h rh
    obtain ⟨K,hk,c⟩ := deep_compare rh
    obtain ⟨B,hb,b⟩ := h rh
    refine ⟨B+K,by positivity,?_⟩
    intro N L hn a
    have e := abs_le.mp (c N L hn a)
    have d := abs_le.mp (b N (by omega))
    rw [abs_le];constructor <;> linarith
  · intro h rh
    obtain ⟨K,hk,c⟩ := deep_compare rh
    obtain ⟨B,hb,b⟩ := h rh
    refine ⟨B+K+2,by positivity,?_⟩
    intro N hn
    by_cases n : N = 2
    · subst N
      have e : tri 2 raw raw = 1 := by
        norm_num [tri,show Icc 1 2 = ({1,2}:Finset ℕ) by decide,raw]
      rw [e,abs_one]
      have l : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      nlinarith [mul_nonneg (add_nonneg hb.le hk.le) (sq_nonneg (Real.log 2))]
    have n3 : 3 ≤ N := by omega
    obtain ⟨L,a⟩ := choose_hscale N hn
    have e := abs_le.mp (c N L n3 a)
    have d := abs_le.mp (b N L n3 a)
    have z : 0 ≤ (N:ℝ)*(Real.log N)^2 := by positivity
    rw [abs_le]; constructor <;> linarith

end
end TriangleSpectrum
#print axioms TriangleSpectrum.deep_compare
#print axioms TriangleSpectrum.rh_deep_iff
