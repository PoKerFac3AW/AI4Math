import BlueHalfDamp
open Finset PowerSeries BlueExactWindow
open BlueCenteredPhysical (z0)
namespace BlueDiscreteHalf
noncomputable section
set_option maxHeartbeats 1100000

def F := PowerSeries.mk (seq z0)
def signal (r : ℝ) (n : ℕ) := ∑ a ∈ Icc 1 n, z0 a * (r^(n-a) * b (n-a))
def mirror (r : ℝ) (n : ℕ) := ∑ i ∈ range (n+1), signal r i * signal r (n-i)
lemma coeff_signal (r : ℝ) (n : ℕ) : coeff n (F*root r) = signal r n := by
  simp only [F,conv,root,coeff_mk,signal]
lemma mirror_eq (r : ℝ) (n : ℕ) : mirror r n = sm (F*F) r n := by
  unfold mirror sm
  simp_rw [← coeff_signal]
  rw [← ant,show F * root r * (F * root r) = F*F*(root r * root r) by ring,root_sq]

lemma tri_eq (n : ℕ) : tri n z0 = sm (F*F) 1 n := by
  rw [reflect,← mirror_eq]
  simp [mirror,signal,half]

lemma prefix_coeff (n : ℕ) :
    coeff n (F*g 1) = Chebyshev.psi n - n := by
  rw [F,conv, ← winprefix_psi,show Icc 1 n = Ioc 0 n by ext i; simp;omega]
  simp [g]

lemma corr_sq (f : ℕ → ℝ) (n : ℕ) :
    |∑ i ∈ range (n+1), f i * f (n-i)| ≤ ∑ i ∈ range (n+1), (f i)^2 := by
  have h : (∑ i ∈ range (n+1), f (n-i)^2) = ∑ i ∈ range (n+1), f i^2 := by
    apply sum_bij' (fun i _ => n-i) (fun i _ => n-i)
    · intro i hi; simp
    · intro i hi; simp
    · intro i hi; simp at hi; omega
    · intro i hi; simp at hi; omega
    · intro i hi; rfl
  have hh : (∑ i ∈ range (n+1), |f i * f (n-i)|) ≤
      ∑ i ∈ range (n+1), ((f i)^2+f (n-i)^2)/2 := by
    apply sum_le_sum
    intro i _
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (f i+f (n-i)),sq_nonneg (f i-f (n-i))]
  rw [← sum_div,sum_add_distrib,h] at hh
  exact (abs_sum_le_sum_abs _ _).trans (by linarith)

lemma bound_prefix (n : ℕ) :
    |prefixSq (F*F) n| ≤ ∑ i ∈ range (n+1), (Chebyshev.psi i - (i:ℝ))^2 := by
  unfold prefixSq sm
  rw [show F*F*g 1*g 1=F*g 1*(F*g 1) by ring,ant]
  simp_rw [prefix_coeff]
  exact corr_sq (fun i => Chebyshev.psi i - (i:ℝ)) n

theorem rh_damp (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r ≤ 1 →
      |tri n z0 - mirror r n| ≤ 2*(1-r)*(C*(n:ℝ)^2) := by
  obtain ⟨C,hc,hr⟩ := GoldbachShortInterval.RH_discrete_cramer rh
  refine ⟨C,hc,?_⟩
  intro n r h0 h1
  rw [tri_eq,mirror_eq]
  apply damping _ _ h0 h1 _ (by positivity)
  intro i hi
  exact (bound_prefix i).trans ((hr (i+1)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr hi) 2) hc.le))
end
end BlueDiscreteHalf
#print axioms BlueDiscreteHalf.rh_damp
