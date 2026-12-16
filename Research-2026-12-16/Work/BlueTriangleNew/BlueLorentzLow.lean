import BluePrefixLorentz
import BlueRHTrim
open MeasureTheory Real Finset BlueDyadicAverage BlueDyadicCubic BlueExplicitMatrix BlueRHMicro
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueLorentz
noncomputable section
set_option maxHeartbeats 1400000
def kernel (v d : ℝ) := 4*v^2 / (4*v^2+d^2)

lemma simple (v d : ℝ) (hv : 0 < v) : kernel v d ≤ 1 := by
  unfold kernel
  rw [div_le_iff₀ (by positivity : 0 < 4*v^2+d^2)]
  nlinarith [sq_nonneg d]

lemma split_k (v d : ℝ) (hv : 0 < v) :
    kernel v d ≤ cap 0 (6*v) d + (1/3)*kernel (2*v) d := by
  by_cases h : |d| ≤ 6*v
  · rw [show cap 0 (6*v) d = 1 by simp [cap,h]]
    refine (simple v d hv).trans (le_add_of_nonneg_right ?_)
    unfold kernel; positivity
  have h2 : 32*v^2 ≤ d^2 := by
    have hi := pow_le_pow_left₀ (show 0 ≤ 6*v by positivity) (not_le.mp h).le 2
    rw [sq_abs] at hi
    nlinarith [sq_nonneg v]
  rw [show cap 0 (6*v) d = 0 by simp [cap,h],zero_add]
  unfold kernel
  have h1 : 0 < 4*v^2+d^2 := by positivity
  have h3 : 0 < 4*(2*v)^2+d^2 := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg v)]

lemma kernel_mass (s : Finset ℕ) (x : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hn : ∀ v : ℝ, 1 ≤ v → num s x 0 (6*v) ≤ A*v)
    (m : ℕ) (v : ℝ) (hv : 1 ≤ v)
    (hx : ∀ i ∈ s, ∀ k ∈ s, |x i-x k| ≤ (2:ℝ)^m*v) :
    form s x (kernel v) ≤ 3*A*v := by
  have hv0 : 0 < v := by linarith
  induction m generalizing v with
  | zero =>
    have h : form s x (kernel v) ≤ num s x 0 (6*v) := by
      rw [← cap_sum]
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro k hk
      have hh := hx i hi k hk
      rw [pow_zero,one_mul] at hh
      have hu : |x i-x k| ≤ 6*v := by linarith
      simpa [cap,hu] using simple v (x i-x k) hv0
    exact h.trans ((hn v hv).trans (by nlinarith))
  | succ m ih =>
    have hh : ∀ i ∈ s, ∀ k ∈ s, |x i-x k| ≤ (2:ℝ)^m*(2*v) := by
      intro i hi k hk
      simpa only [pow_succ,mul_assoc] using hx i hi k hk
    have ho := ih (2*v) (by linarith) hh (by positivity)
    have h : form s x (kernel v) ≤ num s x 0 (6*v) + (1/3)*form s x (kernel (2*v)) := by
      rw [← cap_sum]
      unfold form
      simp only [mul_sum,← sum_add_distrib]
      exact sum_le_sum fun i _ => sum_le_sum fun k _ => split_k _ _ hv0
    linarith [hn v hv]

theorem low_large (hRH : RHyp) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ) (t j : ℕ),
      Real.exp 8 ≤ (2:ℝ)^t →
      (∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t) →
      component s (fun i => (Z.zero i).im) j t ≤ A*((t:ℝ)+1)^2 := by
  obtain ⟨K,hK,hp⟩ := wide_pairs hRH
  refine ⟨21*Real.exp 4*K, by positivity, ?_⟩
  intro Z s t j ht hs
  let T := (2:ℝ)^t
  let x := fun i => (Z.zero i).im
  have ht0 : 0 < T := by unfold T; positivity
  have hl := (Real.le_log_iff_exp_le ht0).2 ht
  have hl0 : 0 < Real.log T := by linarith
  have hL : Real.log T ≤ (t:ℝ)+1 := by
    unfold T
    rw [Real.log_pow]
    nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α := ℝ) t]
  have hn (v : ℝ) (hv : 1 ≤ v) : num (s t) x 0 (6*v) ≤ (7*K*T*Real.log T^2)*v := by
    refine (hp T ht Z (s t) hs 0 (6*v) (by linarith)).trans ?_
    have hu : 1+6*v*Real.log T ≤ 7*v*Real.log T := by nlinarith
    convert mul_le_mul_of_nonneg_right hu (show 0 ≤ K*T*Real.log T by positivity) using 1 <;> ring
  have hx (i : ℕ) (hi : i ∈ s t) (k : ℕ) (hk : k ∈ s t) :
      |x i-x k| ≤ (2:ℝ)^t*1 := by
    unfold x
    obtain ⟨h1,h2⟩ := hs i hi
    obtain ⟨h3,h4⟩ := hs k hk
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hm := kernel_mass (s t) x _ (by positivity) hn t 1 le_rfl hx
  have he : F (s t) x ((j:ℝ)*Real.log 2) ≤ form (s t) x (kernel 1) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro k hk
    simp only [kernel,one_pow,mul_one]
    exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
  unfold component
  rw [div_le_iff₀ ht0]
  refine (window_le _ _ _).trans (le_trans
    (mul_le_mul_of_nonneg_left (he.trans hm) (Real.exp_pos _).le) ?_)
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le hL 2)
    (show 0 ≤ 21*Real.exp 4*K*T by positivity) using 1 <;> unfold T <;> ring

#print axioms low_large
end
end BlueLorentz

