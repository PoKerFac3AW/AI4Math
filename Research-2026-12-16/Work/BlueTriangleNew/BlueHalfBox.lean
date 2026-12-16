import BlueHalfShort
open Finset PowerSeries
open BlueCenteredPhysical (z0 smooth)
namespace BlueDiscreteHalf
noncomputable section
set_option maxHeartbeats 1100000

def box (M : ℕ) := PowerSeries.mk (fun i => if i<M then (1:ℝ)/M else 0)
def wave (r : ℝ) (M : ℕ) (i : ℕ) := coeff i (F*root r*box M)
def pair (r : ℝ) (M n : ℕ) := ∑ i ∈ range (n+1), wave r M i * wave r M (n-i)
lemma pair_coeff (r : ℝ) (M n : ℕ) : pair r M n = coeff n (F*F*g r*box M*box M) := by
  unfold pair wave
  rw [← ant,show F*root r*box M*(F*root r*box M)=F*F*(root r*root r)*box M*box M by ring,root_sq]

lemma total (M n : ℕ) :
    ∑ i ∈ range (n+1), coeff i (box M) = (min M (n+1):ℕ)/(M:ℝ) := by
  simp only [box,coeff_mk]
  rw [← sum_filter,show (range (n+1)).filter (fun i => i<M) = range (min M (n+1)) by
    ext k; simp;omega,sum_const,card_range,nsmul_eq_mul]
  ring

lemma prefix_box (M n : ℕ) : coeff n (g 1 * box M) = (min M (n+1):ℕ)/(M:ℝ) := by
  rw [mul_comm,ant,←total]
  simp [g]

lemma smooth_box (M n : ℕ) :
    coeff n (F*F*g 1*box M) = smooth z0 n M / (M:ℝ) := by
  rw [mul_assoc (F*F),mul_assoc F]
  unfold F smooth
  rw [conv,sum_div]
  apply sum_congr rfl
  intro i hi
  rw [conv,mul_sum,sum_div]
  refine Eq.trans ?_ (sum_subset (show Icc 1 (n-i) ⊆ Icc 1 n by
    intro j hj; simp at *; omega) ?_)
  · apply sum_congr rfl
    intro j hj
    simp only [mem_Icc] at hi hj
    rw [prefix_box, show n-i-j+1=n+1-i-j by omega]
    ring
  · intro j hj hj'
    simp only [mem_Icc] at hi hj hj'
    simp [show n+1-i-j=0 by omega]

lemma contraction (M n : ℕ) (P Q : PowerSeries ℝ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ i ≤ n, |coeff i P - coeff i Q| ≤ C) :
    |coeff n (P*box M) - coeff n (Q*box M)| ≤ C := by
  rw [mul_comm P,mul_comm Q,ant,ant,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (n+1), coeff i (box M)*C := by
      apply sum_le_sum
      intro i hi
      have hi' : 0 ≤ coeff i (box M) := by rw [box,coeff_mk];split <;> positivity
      rw [←mul_sub,abs_mul,abs_of_nonneg hi']
      exact mul_le_mul_of_nonneg_left (h _ (Nat.sub_le _ _)) hi'
    _ ≤ C := by
      rw [←sum_mul,total]
      apply mul_le_of_le_one_left hc
      rcases eq_or_ne M 0 with h0|h0
      · simp [h0]
      exact (div_le_one (by positivity : 0 < (M:ℝ))).mpr (Nat.cast_le.mpr (min_le_left _ _))

lemma wave_eval (r : ℝ) (M n : ℕ) :
    wave r M n = (∑ i ∈ range (min M (n+1)), signal r (n-i)) / M := by
  rw [wave,mul_comm,ant]
  simp only [box,coeff_mk,coeff_signal,ite_mul,zero_mul]
  rw [←sum_filter,show (range (n+1)).filter (fun i => i<M) = range (min M (n+1)) by
    ext k; simp;omega,←mul_sum]
  ring
end
end BlueDiscreteHalf
#print axioms BlueDiscreteHalf.smooth_box
#print axioms BlueDiscreteHalf.wave_eval
