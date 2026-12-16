import BlueDyadicCubic
open Finset MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
open BlueDyadicCubic
namespace BlueNormalizedWindows
noncomputable section
set_option maxHeartbeats 1200000

lemma step (K x R : ℝ) (hK : 0 ≤ K) (hx : 0 ≤ x) (hR : R ≤ K*x^3) :
    R/(x+1)^2 - R/(x+2)^2 ≤ 2*K := by
  have hp : 0 < x+1 := by linarith
  have hq : 0 < x+2 := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hR (show 0 ≤ 2*x+3 by linarith),
    show 0 ≤ K*(9*x^3+26*x^2+24*x+8) by positivity]

theorem normalize (e : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (he : ∀ J : ℕ, 1 ≤ J → ∑ j ∈ range (J+1), e j ≤ K*J^3) :
    ∀ J : ℕ, 1 ≤ J → ∑ j ∈ range (J+1), e j / ((j:ℝ)+1)^2 ≤ (3*K+|e 0|)*J := by
  have aux (J : ℕ) (hJ : 1 ≤ J) :
      (∑ j ∈ range (J+1), e j / ((j:ℝ)+1)^2) ≤
        2*K*J + |e 0| + (∑ j ∈ range (J+1), e j)/((J:ℝ)+1)^2 := by
    induction J, hJ using Nat.le_induction with
    | base =>
      norm_num [sum_range_succ]
      linarith [le_abs_self (e 0),abs_nonneg (e 0)]
    | succ J hJ ih =>
      rw [sum_range_succ, sum_range_succ (f := e), Nat.cast_succ, add_div]
      have ht := step K J _ hK (Nat.cast_nonneg J) (he J hJ)
      rw [show (J:ℝ)+1+1 = J+2 by ring]
      linarith
  intro J hJ
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hl : (∑ j ∈ range (J+1), e j)/((J:ℝ)+1)^2 ≤ K*J := by
    apply (div_le_iff₀ (by positivity : 0 < ((J:ℝ)+1)^2)).mpr
    refine (he _ hJ).trans ?_
    nlinarith [show 0 ≤ K * J * (2*J+1) by positivity]
  linarith [aux J hJ, mul_le_mul_of_nonneg_left hj (abs_nonneg (e 0))]

theorem normalized (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 1 ≤ J →
      (∑ j ∈ range (J+1), E s (fun i => (Z.zero i).im) j / ((j:ℝ)+1)^2) ≤ C*J := by
  obtain ⟨K,hK,h⟩ := cubic hRH Z s hs
  exact ⟨_, by exact add_pos_of_pos_of_nonneg (by positivity : 0 < 3*K) (abs_nonneg _),
    normalize _ K hK.le h⟩
end
end BlueNormalizedWindows
#print axioms BlueNormalizedWindows.normalized
