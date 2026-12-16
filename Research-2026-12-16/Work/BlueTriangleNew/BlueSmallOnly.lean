import BlueShortBudget
import BlueExplicitMatrix
open Finset BlueExactWindow BlueCellAccounting BlueShortBudget BlueCenteredPhysical
open BlueMaximalBridge BlueExplicitMatrix BlueDyadicCubic
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueSmallOnly
noncomputable section
set_option maxHeartbeats 1200000

lemma raw (k N : ℕ) (hn : N ≤ 2^k) : |triangle N| ≤ total allCost k := by
  refine (BlueCenteredPhysical.bound z0 N k hn).trans ?_
  refine (sum_le_sum (s := range (k+1)) (fun m _ => div_le_div_of_nonneg_right
    (block_bound k N (2^m) hn) (show 0 ≤ (2:ℝ)^m by positivity))).trans ?_
  simp_rw [sum_div]
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  have hh := BlueShortBudget.row j k (Nat.le_of_lt_succ (mem_range.mp hj))
  calc
    _ = (2:ℝ)^j * (∑ m ∈ range (k+1), cost j m) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      unfold cost
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_right (sq_nonneg _))) (by positivity)

lemma point (k N : ℕ) (hk : 1 ≤ k) (hn : 2^k < 2*N) (hn' : N ≤ 2^k) :
    |triangle N| / ((N:ℝ)*k^2) ≤ 8*fee allCost k := by
  have hN : (2:ℝ)^k < 2*N := by exact_mod_cast hn
  have hn0 : 0 < (N:ℝ) := by linarith [show 0 < (2:ℝ)^k by positivity]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hd : (2:ℝ)^k*((k:ℝ)+1)^2 ≤ 8*((N:ℝ)*k^2) := by
    calc
      _ ≤ (2*(N:ℝ))*(4*(k:ℝ)^2) := mul_le_mul hN.le (by nlinarith) (by positivity) (by positivity)
      _ = _ := by ring
  refine (div_le_div_of_nonneg_right (raw k N hn') (by positivity)).trans ?_
  unfold fee
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hd (total_nn _ allCost_nn k)]

/-- The only analytic input: for h=2^m strictly below the shell width 2^j. -/
def Local (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ j m : ℕ, m < j →
    B (2^m) j / (2:ℝ)^m ≤
      (∑ n ∈ range (j+1), BluePair.w m n * BlueExplicitMatrix.row s x D j n)^2

lemma short_estimate (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (D : ℝ) (hd : 0 < D)
    (hl : Local s x D) (j : ℕ) :
    short j ≤ (128*D)*(E s x j + ((j:ℝ)+1)^2) := by
  unfold short cost
  rw [← sum_div]
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^j)).mpr
  refine (sum_le_sum (fun m hm => hl j m (mem_range.mp hm))).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ j))
    (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (BluePair.schur (j+1) (BlueExplicitMatrix.row s x D j)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (row_energy s x D hd j j (mem_range.mpr (by omega))) (by norm_num : (0:ℝ) ≤ 64)).trans ?_
  exact le_of_eq (by ring)

lemma bound_mean (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (D : ℝ) (hd : 0 < D)
    (hl : Local s x D) (K : ℝ) (J : ℕ) (hJ : 1 ≤ J)
    (h : ∑ j ∈ range (J+1), E s x j / ((j:ℝ)+1)^2 ≤ K*J) :
    (∑ j ∈ range (J+1), normFee short j) ≤ 128*D*(K+2)*J := by
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  calc
    _ ≤ ∑ j ∈ range (J+1), 128*D*(E s x j / ((j:ℝ)+1)^2 + 1) := by
      apply sum_le_sum
      intro j _
      refine (div_le_div_of_nonneg_right (short_estimate s x D hd hl j) (by positivity)).trans ?_
      rw [mul_div_assoc,add_div,div_self (by positivity)]
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib, sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_assoc (128*D)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem maximal_short (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t)
    (D : ℝ) (hd : 0 < D) (hp : Local s (fun i => (Z.zero i).im) D) :
    ∃ C : ℝ, 0 < C ∧
      (∀ J : ℕ, 1 ≤ J → ∑ k ∈ range (J+1), 8*fee allCost k ≤ C*J) ∧
      ∀ k N : ℕ, 1 ≤ k → 2^k < 2*N → N ≤ 2^k →
        |triangle N| / ((N:ℝ)*k^2) ≤ 8*fee allCost k := by
  obtain ⟨K,hK,h⟩ := BlueNormalizedWindows.normalized hRH Z s hs
  refine ⟨16*(66+641*(128*D*(K+2))),by positivity,?_,point⟩
  intro J hJ
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hb := bound_mean s _ D hd hp K J hJ (h J hJ)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (fee_sum allCost allCost_nn J) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  have ht := total_fee J
  unfold normFee at ht hb
  linarith
end
end BlueSmallOnly
#print axioms BlueSmallOnly.point
#print axioms BlueSmallOnly.maximal_short
