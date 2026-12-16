import BlueMainCombine
import BlueShellReflection
open Finset MeasureTheory Filter BlueTranslateL2 BlueShellTail BlueExplicitMatrix
open BlueLiftBounds BlueGmTruncation BlueShellEnumeration BlueCellAccounting
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueMainBlock
noncomputable section
set_option maxHeartbeats 1800000

lemma pay (D P X Y Z L U E : ℝ) (hd : 0 < D) (hl : 0 ≤ L) (hu : 0 < U)
    (hx : D*X ≤ P) (hy : D*Y ≤ P) (hz : Z ≤ X)
    (he : E ≤ 56*Z + 4*(4*(L*X)+12*P+12*(U*Y))) :
    E ≤ ((56 + 16*L + 48*U)/D+48)*P := by
  rw [add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right he hd.le,
    mul_le_mul_of_nonneg_left hz hd.le,hx,mul_le_mul_of_nonneg_left hx hl,
    mul_le_mul_of_nonneg_left hy hu.le]

theorem physical (hRH : RHyp) (Z : ZetaZeroEnumeration) :
    ∃ D : ℝ, 0 < D ∧ ∀ j m : ℕ, m < j →
      B (2^m) j / (2:ℝ)^m ≤ (∑ n ∈ range (j+1), BluePair.w m n *
        row (shell Z) (fun i => (Z.zero i).im) D j n)^2 := by
  obtain ⟨sn,lo,hsn,hdec⟩ := decomposition hRH Z
  obtain ⟨D,hd,hmain⟩ := main hRH Z (shell Z) (valid Z)
  obtain ⟨U,hu,htail⟩ := true_tail hRH Z (shell Z) (valid Z)
  let L := Real.exp 1 ^ 2 * (4 * (lo.card:ℝ)^2)
  let K := (56 + 16*L + 48*U)/D+48
  have hl : 0 ≤ L := by unfold L; positivity
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K*D,by positivity,?_⟩
  intro j m hm
  let γ := fun i => (Z.zero i).im
  let X := (2:ℝ)^m * (2:ℝ)^j
  let Y := (2:ℝ)^j * ((j:ℝ)+1)^2
  let P := cost (shell Z) γ D j m
  let Q := 4*(L*X)+12*P+12*(U*Y)
  have hv (M : ℕ) : energy (whole (shell Z) γ lo j m (j+1+M)) ((2:ℝ)^j) (2*(2:ℝ)^j) ≤ Q := by
    refine (combine _ _ _ _ _ M hm).trans ?_
    apply add_le_add
    · exact add_le_add (mul_le_mul_of_nonneg_left (low lo γ j m hm) (by norm_num))
        (mul_le_mul_of_nonneg_left (hmain j m hm) (by norm_num))
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold Y
      rw [← mul_assoc U]
      exact htail j m M hm
  have hb : B (2^m) j ≤ 56*(2:ℝ)^j + 4*Q := by
    apply transfer Z sn hsn j (2^m) (pow_lt_pow_right₀ (by norm_num) hm) Q
    filter_upwards [eventually_ge_atTop (j+1)] with M hM
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hM
    have he : packet Z (sn (j+1+d)) (2^j) (2^m) = whole (shell Z) γ lo j m (j+1+d) :=
      funext (hdec j m _)
    rw [he,pow_succ',intervalIntegral.integral_of_le (by linarith [show 0 < (2:ℝ)^j by positivity] :
      (2:ℝ)^j ≤ 2*2^j),← integral_Icc_eq_integral_Ioc]
    exact hv d
  rw [div_le_iff₀ (by positivity : (0:ℝ)<2^m),mul_comm _ ((2:ℝ)^m)]
  change B (2^m) j ≤ cost (shell Z) γ (K*D) j m
  rw [scale _ _ _ _ hk.le]
  exact pay D P X Y ((2:ℝ)^j) L U _ hd hl hu (floorX _ _ _ hd j m hm)
    (floorJ _ _ _ hd j m) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))) hb

theorem real_local (hRH : RHyp) (Z : ZetaZeroEnumeration) :
    ∃ D : ℝ, 0 < D ∧ ∀ j k : ℕ, BlueLateMatrix.LocalAfter (shell Z) (fun i => (Z.zero i).im) D j k := by
  obtain ⟨D,hd,h⟩ := physical hRH Z
  exact ⟨D,hd, fun j _ m _ hm => h j m hm⟩
end
end BlueMainBlock
#print axioms BlueMainBlock.physical
#print axioms BlueMainBlock.real_local
