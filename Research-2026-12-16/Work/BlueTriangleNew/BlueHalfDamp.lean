import BlueDiscreteHalf
import BlueExactWindow
import BlueCramer
open Finset PowerSeries BlueCenteredPhysical BlueExactWindow
namespace BlueDiscreteHalf
noncomputable section
set_option maxHeartbeats 1000000

def g (r : ℝ) := PowerSeries.mk (fun n : ℕ => r^n)
def root (r : ℝ) := PowerSeries.mk (fun n : ℕ => r^n * b n)
def sm (P : PowerSeries ℝ) (r : ℝ) (n : ℕ) := coeff n (P*g r)
def prefixSq (P : PowerSeries ℝ) (n : ℕ) := sm (P*g 1) 1 n

lemma root_sq (r : ℝ) : root r * root r = g r := by
  ext n
  rw [ant]
  unfold root g
  simp only [coeff_mk]
  calc
    _ = ∑ i ∈ range (n+1), r^n*(b i*b (n-i)) := by
      apply sum_congr rfl
      intro i hi
      rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = _ := by rw [← mul_sum,square,mul_one]

lemma sm0 (P : PowerSeries ℝ) (r : ℝ) : sm P r 0 = coeff 0 P := by
  simp [sm,ant,g]
lemma rec_sm (P : PowerSeries ℝ) (r : ℝ) (n : ℕ) :
    sm P r (n+1) = r*sm P r n + coeff (n+1) P := by
  unfold sm
  rw [ant,ant,sum_range_succ,mul_sum]
  simp only [g,coeff_mk,Nat.sub_self,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show n+1-i=n-i+1 by simp at hi;omega,pow_succ]
  ring

lemma stability (P : PowerSeries ℝ) (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1)
    (B : ℝ) (hb : 0 ≤ B) (n : ℕ)
    (ha : ∀ i ≤ n, |prefixSq P i| ≤ B) :
    |(sm P 1 (n+1)-sm P r (n+1))-(1-r)*prefixSq P n| ≤ (1-r)*B := by
  induction n with
  | zero =>
    rw [rec_sm,rec_sm,sm0,sm0,prefixSq,sm0]
    change |1*coeff 0 P + coeff 1 P - (r*coeff 0 P + coeff 1 P) - (1-r)*sm P 1 0| ≤ _
    rw [sm0,show 1*coeff 0 P + coeff 1 P - (r*coeff 0 P + coeff 1 P) - (1-r)*coeff 0 P = 0 by ring,abs_zero]
    exact mul_nonneg (sub_nonneg.mpr hu) hb
  | succ n ih =>
    have h0 := ih (fun i hi => ha i (by omega))
    have h1 : prefixSq P (n+1) = prefixSq P n + sm P 1 (n+1) := by
      rw [prefixSq,rec_sm,one_mul];rfl
    rw [rec_sm P 1 (n+1),rec_sm P r (n+1),h1]
    have hx := abs_le.mp h0
    have hy := abs_le.mp (ha n (by omega))
    have hp := sq_nonneg (1-r)
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hx.1 hr,
      mul_le_mul_of_nonneg_left hx.2 hr,mul_le_mul_of_nonneg_left hy.1 hp,
      mul_le_mul_of_nonneg_left hy.2 hp]

lemma damping (P : PowerSeries ℝ) (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1)
    (B : ℝ) (hb : 0 ≤ B) (n : ℕ)
    (ha : ∀ i < n, |prefixSq P i| ≤ B) :
    |sm P 1 n-sm P r n| ≤ 2*(1-r)*B := by
  cases n with
  | zero => rw [sm0,sm0,sub_self,abs_zero]; exact mul_nonneg (by linarith) hb
  | succ n =>
    have h := abs_le.mp (stability P r hr hu B hb n (fun i hi => ha i (by omega)))
    have q := abs_le.mp (ha n (by omega))
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2,mul_le_mul_of_nonneg_left q.1 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left q.2 (sub_nonneg.mpr hu)]

end
end BlueDiscreteHalf
#print axioms BlueDiscreteHalf.damping
