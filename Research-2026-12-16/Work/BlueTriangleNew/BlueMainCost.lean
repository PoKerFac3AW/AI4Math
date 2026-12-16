import BlueMainBlock
open Finset MeasureTheory BlueTranslateL2 BlueExplicitMatrix BlueLateMatrix BlueShellTail
open BlueLiftBounds BlueDyadicCubic
namespace BlueMainBlock
noncomputable section
set_option maxHeartbeats 1300000

lemma scale (s : ℕ → Finset ℕ) (γ : ℕ → ℝ) (D K : ℝ) (hk : 0 ≤ K) (j m : ℕ) :
    cost s γ (K*D) j m = K * cost s γ D j m := by
  have he (n : ℕ) (hn : n ∈ range (j+1)) :
      weight s γ (K*D) j m n = Real.sqrt K * weight s γ D j m n := by
    have hn' := Nat.le_of_lt_succ (mem_range.mp hn)
    unfold weight row
    rw [ite_eq_left hn',ite_eq_left hn',mul_assoc K D, mul_assoc K,Real.sqrt_mul hk,mul_left_comm]
  unfold cost
  rw [sum_congr rfl he, ← mul_sum,mul_pow,Real.sq_sqrt hk]
  ring

lemma lower (s : ℕ → Finset ℕ) (γ : ℕ → ℝ) (D : ℝ) (hd : 0 < D) (j m n : ℕ) (hn : n ≤ j) :
    (2:ℝ)^m*(BluePair.w m n)^2*(D*(2:ℝ)^j*
      (component s γ j (j-n)+1+if n=0 then ((j:ℝ)+1)^2 else 0)) ≤ cost s γ D j m := by
  rw [← square s γ D hd j n hn,mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (pos s γ D hd j m n hn).le
    (single_le_sum (f:=weight s γ D j m)
      (fun i hi => (pos s γ D hd j m i (Nat.le_of_lt_succ (mem_range.mp hi))).le)
      (mem_range.mpr (Nat.lt_succ_of_le hn))) 2

lemma floorX (s : ℕ → Finset ℕ) (γ : ℕ → ℝ) (D : ℝ) (hd : 0 < D) (j m : ℕ) (hm : m < j) :
    D * ((2:ℝ)^m * (2:ℝ)^j) ≤ cost s γ D j m := by
  refine le_trans ?_ (lower s γ D hd j m m hm.le)
  rw [show BluePair.w m m = 1 by simp [BluePair.w],one_pow,mul_one, mul_left_comm D,
     ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_mul_of_one_le_right (by positivity)
  have hw := component_nn s γ j (j-m)
  split <;> nlinarith

lemma floorJ (s : ℕ → Finset ℕ) (γ : ℕ → ℝ) (D : ℝ) (hd : 0 < D) (j m : ℕ) :
    D * ((2:ℝ)^j * ((j:ℝ)+1)^2) ≤ cost s γ D j m := by
  refine le_trans ?_ (lower s γ D hd j m 0 (Nat.zero_le _))
  have h : 1 ≤ (2:ℝ)^m*(BluePair.w m 0)^2 := by
    simpa [BluePair.w] using BlueMainPrice.decay 0 m (Nat.zero_le m)
  rw [ite_eq_left rfl,← mul_assoc D]
  refine le_trans ?_ (le_mul_of_one_le_left ?_ h)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [component_nn s γ j (j-0)]
  · have hw := component_nn s γ j (j-0)
    positivity

lemma low (lo : Finset ℕ) (γ : ℕ → ℝ) (j m : ℕ) (hm : m < j) :
    energy (wavePacket lo γ j m) ((2:ℝ)^j) (2*(2:ℝ)^j) ≤
      (Real.exp 1 ^ 2 * (4 * (lo.card:ℝ)^2)) * ((2:ℝ)^m * (2:ℝ)^j) := by
  refine (BluePacketShell.forward lo γ j m hm).trans ?_
  rw [mul_assoc (Real.exp 1 ^ 2),mul_comm (4 * (lo.card:ℝ)^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sq ((2:ℝ)^m)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hm.le)
    (by positivity)) (crude _ _ _) (integral_nonneg (BlueDyadicAverage.G_nonneg _ _)) (by positivity)
end
end BlueMainBlock
#print axioms BlueMainBlock.scale
#print axioms BlueMainBlock.floorX
#print axioms BlueMainBlock.floorJ
#print axioms BlueMainBlock.low
