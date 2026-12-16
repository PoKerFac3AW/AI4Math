import BlueRHWidePairs
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools Finset
namespace BlueRHMicro
noncomputable section
set_option maxHeartbeats 800000

def tent (ω d : ℝ) := max 0 (1-|d|) * Real.cos (d*ω)
def cut (r w ω d : ℝ) := if r < |d| ∧ |d| < 1-w then tent ω d else 0
def cap (b r d : ℝ) := if |d-b| ≤ r then (1:ℝ) else 0

lemma cap_sum (s : Finset ℕ) (x : ℕ → ℝ) (b r : ℝ) :
    (∑ i ∈ s, ∑ k ∈ s, cap b r (x i - x k)) = num s x b r := by
  simp only [num, cap, sum_boole]

lemma trim_point (r w ω d : ℝ) (hw : 0 ≤ w) :
    |tent ω d - cut r w ω d| ≤ cap 0 r d + w * (cap 1 w d + cap (-1) w d) := by
  have hc (b v : ℝ) : 0 ≤ cap b v d := by unfold cap; split <;> norm_num
  have hc' : 0 ≤ w * (cap 1 w d + cap (-1) w d) :=
    mul_nonneg hw (add_nonneg (hc _ _) (hc _ _))
  have ht : |tent ω d| ≤ max 0 (1-|d|) := by
    rw [tent,abs_mul,abs_of_nonneg (le_max_left _ _)]
    exact mul_le_of_le_one_right (le_max_left _ _) (Real.abs_cos_le_one _)
  unfold cut
  split
  · rw [sub_self, abs_zero]; exact add_nonneg (hc _ _) hc'
  next h =>
    rw [sub_zero]
    refine ht.trans (max_le (add_nonneg (hc _ _) hc') ?_)
    by_cases hr : |d| ≤ r
    · have hm : cap 0 r d = 1 := by simp [cap,hr]
      linarith [abs_nonneg d]
    have h1 : 1-w ≤ |d| := not_lt.mp fun hh => h ⟨lt_of_not_ge hr,hh⟩
    by_cases h2 : 1 ≤ |d|
    · exact (sub_nonpos.mpr h2).trans (add_nonneg (hc _ _) hc')
    have h3 : 1 ≤ cap 1 w d + cap (-1) w d := by
      rcases le_total 0 d with hd|hd
      · rw [abs_of_nonneg hd] at h1 h2
        have hh : |d-1| ≤ w := abs_le.mpr ⟨by linarith,by linarith⟩
        have hh' : cap 1 w d = 1 := by simp [cap,hh]
        linarith [hc (-1) w]
      · rw [abs_of_nonpos hd] at h1 h2
        have hh : |d-(-1)| ≤ w := abs_le.mpr ⟨by linarith,by linarith⟩
        have hh' : cap (-1) w d = 1 := by simp only [cap,ite_eq_left hh]
        linarith [hc 1 w]
    linarith [hc 0 r, mul_le_mul_of_nonneg_left h3 hw]

def form (s : Finset ℕ) (x : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ s, ∑ k ∈ s, f (x i - x k)

theorem trim (hRH : RHyp) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, Real.exp 8 ≤ T →
      ∀ (Z : ZetaZeroEnumeration) (s : Finset ℕ),
        (∀ i ∈ s, T ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*T) →
        ∀ r w ω : ℝ, 0 ≤ r → r * Real.log T ≤ 1 → 0 ≤ w → w^2*Real.log T ≤ 1 →
        |form s (fun i => (Z.zero i).im) (tent ω) -
          form s (fun i => (Z.zero i).im) (cut r w ω)| ≤ A*T*Real.log T := by
  obtain ⟨K,hK,hp⟩ := wide_pairs hRH
  refine ⟨6*K, by positivity, ?_⟩
  intro T hT Z s hs r w ω hr hr' hw hw'
  have hT0 := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL := (Real.le_log_iff_exp_le hT0).2 hT
  have hL0 : 0 < Real.log T := by linarith
  have hw1 : w ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg w)]
  let x := fun i => (Z.zero i).im
  unfold form
  rw [← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have H : ∀ i : ℕ, |∑ k ∈ s, (tent ω (x i - x k) - cut r w ω (x i - x k))| ≤
      ∑ k ∈ s, (cap 0 r (x i - x k) + w * (cap 1 w (x i - x k) + cap (-1) w (x i - x k))) :=
    fun i => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => trim_point _ _ _ _ hw)
  refine (sum_le_sum fun i _ => H i).trans ?_
  simp only [sum_add_distrib, ← mul_sum, cap_sum]
  refine (add_le_add (hp T hT Z s hs 0 r hr) (mul_le_mul_of_nonneg_left
      (add_le_add (hp T hT Z s hs 1 w hw) (hp T hT Z s hs (-1) w hw)) hw)).trans ?_
  have hcoef : 1+r*Real.log T + w*((1+w*Real.log T)+(1+w*Real.log T)) ≤ 6 := by nlinarith
  convert mul_le_mul_of_nonneg_right hcoef (show 0 ≤ K*T*Real.log T by positivity) using 1 <;> ring

#print axioms trim
end
end BlueRHMicro

