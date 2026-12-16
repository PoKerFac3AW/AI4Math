import BlueLiftBounds
open Finset MeasureTheory BlueTranslateL2 BlueTruePrimitive BlueLogLift BlueGmTruncation
open BlueSmoothLocal BlueLogEdges BlueLiftBounds BluePrimitive BlueSpectralLocal
open BlueDyadicCubic BlueDyadicAverage
namespace BluePacketShell
noncomputable section
set_option maxHeartbeats 1200000

lemma local_bound (s : Finset ℕ) (a : ℕ → ℂ) (γ : ℕ → ℝ) (j : ℕ) :
    energy (poly s (damp a γ (delta (2^j))) γ)
      (Real.log ((2:ℝ)^j)-3/4) (Real.log ((2:ℝ)^j)+3/4) ≤
    Real.exp 1 ^ 2 * energy (poly s a γ) ((j:ℝ)*Real.log 2-1) ((j:ℝ)*Real.log 2+1) := by
  have hu : delta (2^j) ≤ 1/4 := by
    unfold delta
    push_cast
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)]
  rw [Real.log_pow,sq, mul_assoc]
  exact BlueSmoothedShell.local_bound _ _ _ _ (delta_pos (by positivity)) hu _

lemma unit (s : Finset ℕ) (γ : ℕ → ℝ) (j : ℕ) :
    energy (poly s (fun _ => 1) γ) ((j:ℝ)*Real.log 2-1) ((j:ℝ)*Real.log 2+1) ≤ W s γ j := by
  have he : energy (poly s (fun _ => 1) γ) ((j:ℝ)*Real.log 2-2) ((j:ℝ)*Real.log 2+2) = W s γ j := by
    unfold energy W window
    simp_rw [poly_sq]
  rw [← he]
  apply setIntegral_mono_set (((poly_cont _ _ _).norm.pow 2).integrableOn_Icc)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  exact Filter.Eventually.of_forall (fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩)

lemma forward (s : Finset ℕ) (γ : ℕ → ℝ) (j m : ℕ) (hm : m < j) :
    energy (wavePacket s γ j m) ((2:ℝ)^j) (2*(2:ℝ)^j) ≤
    Real.exp 1 ^ 2 * (((2:ℝ)^m)^2 * W s γ j) := by
  refine (BlueLiftBounds.main s γ j m hm).trans ((min_le_left _ _).trans ?_)
  rw [mul_left_comm (Real.exp 1 ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (energy_slope _ _ _ _ (by positivity)).trans ((local_bound _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (unit s γ j) (by positivity)))

lemma arith (e X T W C : ℝ) (hx : 0 ≤ X) (ht : 0 < T) (hw : 0 ≤ W) (hc : 0 ≤ C) :
    4*((2*X)^2 * (e^2*(L*(R*((2*W+12*C)/T^2))))) ≤
    (192*e^2*L*R) * (X^2/T^2*(W+C)) := by
  have hl := Lnn
  have hr := Rnn
  have hi : 0 ≤ 160*e^2*L*R*X^2*W/T^2 := by positivity
  apply sub_nonneg.mp
  convert hi using 1
  ring

lemma backward (s : Finset ℕ) (γ : ℕ → ℝ) (j m t : ℕ) (hm : m < j)
    (hg : ∀ n ∈ s, (2:ℝ)^t ≤ |γ n|) :
    energy (wavePacket s γ j m) ((2:ℝ)^j) (2*(2:ℝ)^j) ≤
    (192 * Real.exp 1 ^ 2 * L * R) * (((2:ℝ)^j)^2 / ((2:ℝ)^t)^2 *
      (W s γ j + ((s.card:ℝ)/(2:ℝ)^t)^2)) := by
  have hw : 0 ≤ W s γ j := integral_nonneg (G_nonneg _ _)
  refine (BlueLiftBounds.main s γ j m hm).trans ((min_le_right _ _).trans ?_)
  refine le_trans ?_ (arith _ _ _ _ _ (by positivity) (by positivity) hw (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (energy_lift _ _ _ _ (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (local_bound _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (shell s γ ((2:ℝ)^t) (by positivity) hg j) (by positivity))

theorem bound : ∃ A : ℝ, 0 < A ∧ ∀ j m t : ℕ, m < j → ∀ (s : Finset ℕ) (γ : ℕ → ℝ),
    (∀ n ∈ s, (2:ℝ)^t ≤ |γ n|) →
    energy (wavePacket s γ j m) ((2:ℝ)^j) (2*(2:ℝ)^j) ≤
    A * min (((2:ℝ)^m)^2 * W s γ j) (((2:ℝ)^j)^2 / ((2:ℝ)^t)^2 *
      (W s γ j + ((s.card:ℝ)/(2:ℝ)^t)^2)) := by
  let A := max (Real.exp 1 ^ 2) (192 * Real.exp 1 ^ 2 * L * R)
  have ha : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨A,ha,?_⟩
  intro j m t hm s γ hg
  have hw : 0 ≤ W s γ j := integral_nonneg (G_nonneg _ _)
  rw [mul_min_of_nonneg _ _ ha.le]
  exact le_min ((forward s γ j m hm).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (by positivity))) ((backward s γ j m t hm hg).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
end
end BluePacketShell
#print axioms BluePacketShell.bound
