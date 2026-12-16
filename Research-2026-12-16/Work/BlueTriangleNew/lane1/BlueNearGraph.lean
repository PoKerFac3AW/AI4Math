import BlueNearDegree
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section
open scoped Classical

def costFactor (N q : ℕ) : ℝ := 9+8*Real.log N*q/N

lemma nearEnergy (N h : ℕ) (hn : 2 ≤ N) :
    (∑ p ∈ fareyPairs N, costFactor N p.1 * ‖amp (trueCoeff N) h p‖^2) ≤
      3430 * Real.exp 6 * h * Real.log N := by
  have hn' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hl := log_lower N hn
  have l : 0 ≤ Real.log N := by linarith
  calc
    _ ≤ ∑ q ∈ Icc 1 N, costFactor N q * (‖trueCoeff N q‖^2 * (2*(q:ℝ)*h)) := by
      unfold fareyPairs
      rw [sum_biUnion]
      · refine sum_le_sum fun q hq => ?_
        rw [sum_image (fun i _ j _ he => (Prod.mk.inj he).2)]
        simp only [amp,fareyFraction,norm_mul,mul_pow,← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by unfold costFactor; positivity)
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
        rw [exact_response_power q h (mem_Icc.mp hq).1]
        have hm : (↑(min (h%q) (q-h%q)):ℝ) ≤ h := by
          exact_mod_cast (min_le_left _ _).trans (Nat.mod_le h q)
        gcongr
      · intro q _ r _ hqr
        apply disjoint_left.mpr
        intro x hx hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        obtain ⟨j,_,e⟩ := mem_image.mp hy
        exact hqr (Prod.mk.inj e).1.symm
    _ = 18*h*trueWeight N + (16*h*Real.log N/N) * TriangleSpectrum.spectrum N (trueCoeff N) := by
      rw [trueWeight,TriangleSpectrum.spectrum,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      unfold costFactor; ring
    _ ≤ 18*h*(49*Real.exp 6*(3*Real.log N)) +
         (16*h*Real.log N/N)*(49*Real.exp 6*N) :=
      add_le_add (mul_le_mul_of_nonneg_left ((true_weight N).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity))
        (mul_le_mul_of_nonneg_left (prefix_spectrum N N le_rfl) (by positivity))
    _ = _ := by field_simp;ring

def localEdge (N : ℕ) (p r : ℕ × ℕ) : Prop := nearWing N p r ∧ nearWing N r p

lemma localEdge_symm (N : ℕ) (p r : ℕ × ℕ) : localEdge N p r ↔ localEdge N r p := and_comm

def A (N h : ℕ) (p : ℕ × ℕ) := ‖amp (trueCoeff N) h p‖

theorem nearGraph (N h : ℕ) (hn : 2 ≤ N) :
    (∑ p ∈ fareyPairs N, ∑ r ∈ fareyPairs N,
      if localEdge N p r then A N h p * A N h r else 0) ≤
      3430 * Real.exp 6 * h * Real.log N := by
  let f := fun p r => if localEdge N p r then A N h p ^ 2 else 0
  have m : (∑ p ∈ fareyPairs N, ∑ r ∈ fareyPairs N, f p r) ≤
      3430 * Real.exp 6 * h * Real.log N := by
    apply le_trans _ (nearEnergy N h hn)
    refine sum_le_sum fun p hp => ?_
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have sub : (fareyPairs N).filter (localEdge N p) ⊆ (fareyPairs N).filter (nearWing N p) :=
      fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sub)).trans
      (degree N p hp)) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2 by norm_num)
  calc
    _ ≤ ∑ p ∈ fareyPairs N, ∑ r ∈ fareyPairs N, (f p r + f r p) := by
      rw [mul_sum]
      refine sum_le_sum fun p _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun r _ => ?_
      unfold f
      rw [localEdge_symm N r p]
      split <;> nlinarith [sq_nonneg (A N h p-A N h r)]
    _ ≤ _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f:=fun p r => f r p)]
      linarith
end
end BlueMobius
#print axioms BlueMobius.nearGraph