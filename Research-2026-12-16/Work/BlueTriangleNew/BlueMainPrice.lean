import BluePacketShell
import BlueLateMatrix
import BlueShellHigh
open Finset MeasureTheory BlueTranslateL2 BlueExplicitMatrix BlueLateMatrix
open BlueLiftBounds BlueDyadicCubic MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueMainPrice
noncomputable section
set_option maxHeartbeats 1200000

lemma decay (m n : ℕ) (h : m ≤ n) :
    (2:ℝ)^m ≤ (2:ℝ)^n * (BluePair.w m n)^2 := by
  conv_rhs => lhs; rw [show n=m+(n-m) by omega,pow_add]
  rw [BluePair.w,Nat.sub_eq_zero_of_le h,zero_add, mul_assoc]
  apply le_mul_of_one_le_right (by positivity)
  rw [← pow_mul,mul_comm (n-m) 2,pow_mul,← mul_pow]
  exact one_le_pow₀ (by norm_num)

lemma min_price (m n : ℕ) :
    min (((2:ℝ)^m)^2) (((2:ℝ)^n)^2) ≤
      (2:ℝ)^m*(2:ℝ)^n*(BluePair.w m n)^2 := by
  rcases le_total m n with h|h
  · apply (min_le_left _ _).trans
    rw [mul_assoc,sq ((2:ℝ)^m)]
    exact mul_le_mul_of_nonneg_left (decay _ _ h) (by positivity)
  · apply (min_le_right _ _).trans
    rw [mul_comm ((2:ℝ)^m),mul_assoc,sq ((2:ℝ)^n),
      show BluePair.w m n = BluePair.w n m by unfold BluePair.w; rw [add_comm]]
    exact mul_le_mul_of_nonneg_left (decay _ _ h) (by positivity)

lemma calc_price (h N T w W C e A B : ℝ) (ht : 0 < T) (hw : 0 ≤ W)
    (ha : 0 < A) (hc : 0 < C) (he : e ≤ C*T)
    (hp : min (h^2) (N^2) ≤ h*N*w^2) (hb : 0 ≤ B) :
    A * min (h^2*W) ((N*T)^2/T^2*(W+e)) ≤
      h * (w^2 * ((A*(C+1))*(N*T)*(W/T+1+B))) := by
  have h0 : W ≤ (C+1)*T*(W/T+1+B) ∧ W+e ≤ (C+1)*T*(W/T+1+B) := by
    rw [show (C+1)*T*(W/T+1+B) = W + C*W + C*T + T + (C+1)*T*B by field_simp;ring]
    constructor <;> linarith [show 0 ≤ C*T by positivity,show 0 ≤ C*W by positivity,show 0 ≤ (C+1)*T*B by positivity]
  rw [mul_pow,mul_div_cancel_right₀ _ (by positivity : T^2 ≠ 0)]
  have hd : 0 ≤ (C+1)*T*(W/T+1+B) := by positivity
  calc
    _ ≤ A * min (h^2*((C+1)*T*(W/T+1+B))) (N^2*((C+1)*T*(W/T+1+B))) :=
      mul_le_mul_of_nonneg_left (min_le_min (mul_le_mul_of_nonneg_left h0.1 (sq_nonneg _))
        (mul_le_mul_of_nonneg_left h0.2 (sq_nonneg _))) ha.le
    _ = A * (min (h^2) (N^2) * ((C+1)*T*(W/T+1+B))) := by rw [min_mul_of_nonneg _ _ hd]
    _ ≤ A * ((h*N*w^2) * ((C+1)*T*(W/T+1+B))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hd) ha.le
    _ = _ := by ring

lemma single (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t) :
    ∃ D : ℝ, 0 < D ∧ ∀ j m n : ℕ, m < j → n ≤ j →
    energy (wavePacket (s (j-n)) (fun i => (Z.zero i).im) j m) ((2:ℝ)^j) (2*(2:ℝ)^j) ≤
      (2:ℝ)^m*(BluePair.w m n * row s (fun i => (Z.zero i).im) D j n)^2 := by
  obtain ⟨A,ha,hh⟩ := BluePacketShell.bound
  obtain ⟨C,hc,hc'⟩ := BlueShellTail.cards hRH Z s hs
  have hd : 0 < A*(C+1) := by positivity
  refine ⟨A*(C+1),hd,?_⟩
  intro j m n hm hn
  let γ := fun i => (Z.zero i).im
  have hw : 0 ≤ W (s (j-n)) γ j := integral_nonneg (BlueDyadicAverage.G_nonneg _ _)
  refine (hh j m (j-n) hm (s (j-n)) γ
    (fun i hi => (hs _ i hi).1.trans (le_abs_self _))).trans ?_
  rw [mul_pow, square _ _ _ hd _ _ hn,component]
  have hp : (2:ℝ)^j = (2:ℝ)^n * (2:ℝ)^(j-n) := by rw [← pow_add,Nat.add_sub_of_le hn]
  conv_lhs => rhs; rhs; lhs; lhs; rw [hp]
  conv_rhs => rhs; rhs; lhs; rhs; rw [hp]
  exact calc_price _ _ _ _ _ C _ A _ (by positivity) hw ha hc (hc' _) (min_price _ _)
    (by split <;> positivity)
end
end BlueMainPrice
#print axioms BlueMainPrice.single
