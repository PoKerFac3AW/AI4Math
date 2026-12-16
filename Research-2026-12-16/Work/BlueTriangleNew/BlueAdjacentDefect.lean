import Mathlib

open Finset Filter
namespace BlueAdjacentDefect
noncomputable section

def gapMass {ι : Type*} (s : Finset ι) (x m : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if 1 ≤ x i - x j ∧ x i - x j ≤ 2 then m i * m j else 0

def term (t : ℕ) (d : ℝ) : ℝ :=
  4 / (4 + d^2) * Real.sin (d * Real.log ((2:ℝ)^t))^2

def D {ι : Type*} (s : Finset ι) (x m : ι → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, m i * m j * term t (x i - x j)

def scale (t : ℕ) : ℝ := (2:ℝ)^t * (t:ℝ)^2

def kappa : ℝ := Real.sin (Real.log 2)^2 / 4

theorem kappa_pos : 0 < kappa := by
  have h := Real.sin_pos_of_pos_of_lt_pi (Real.log_pos (by norm_num : (1:ℝ)<2))
    (by linarith [Real.pi_gt_three, Real.log_two_lt_d9])
  unfold kappa
  positivity

theorem term_nonneg (t : ℕ) (d : ℝ) : 0 ≤ term t d := by
  unfold term
  positivity

theorem pair_lower (t : ℕ) {d : ℝ} (hd : 1 ≤ d ∧ d ≤ 2) :
    kappa ≤ term t d + term (t+1) d := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsin := Real.sin_pos_of_pos_of_lt_pi hl
    (by linarith [Real.pi_gt_three, Real.log_two_lt_d9])
  have hm : Real.sin (Real.log 2) ≤ Real.sin (d * Real.log 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three])
      (by nlinarith [hd.2, Real.log_two_lt_d9, Real.pi_gt_three])
      (by nlinarith [hd.1])
  let u := d * Real.log ((2:ℝ)^t)
  let v := d * Real.log ((2:ℝ)^(t+1))
  have hv : d * Real.log 2 = v-u := by
    unfold v u
    rw [pow_succ, Real.log_mul (by positivity) (by norm_num)]
    ring
  rw [hv, Real.sin_sub] at hm
  have ha : Real.sin v * Real.cos u ≤ |Real.sin v| := by
    exact le_trans (le_abs_self _) (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hb : -(Real.cos v * Real.sin u) ≤ |Real.sin u| := by
    exact le_trans (neg_le_abs _) (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
  have hsq := pow_le_pow_left₀ hsin.le
    (show Real.sin (Real.log 2) ≤ |Real.sin v| + |Real.sin u| by linarith) 2
  have ht : Real.sin (Real.log 2)^2 ≤ 2 * (Real.sin u^2 + Real.sin v^2) := by
    nlinarith [sq_nonneg (|Real.sin v| - |Real.sin u|),
      sq_abs (Real.sin v), sq_abs (Real.sin u)]
  have hw : (1:ℝ)/2 ≤ 4 / (4+d^2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hd.1,hd.2]
  unfold kappa term
  rw [← mul_add]
  exact le_trans (by linarith : Real.sin (Real.log 2)^2 / 4 ≤
    (1:ℝ)/2 * (Real.sin u^2 + Real.sin v^2))
    (mul_le_mul_of_nonneg_right hw (by positivity))

variable {ι : Type*} (x m : ι → ℝ)

theorem D_nonneg (s : Finset ι) (hm : ∀ i, 0 ≤ m i) (t : ℕ) :
    0 ≤ D s x m t := by
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hm i) (hm j)) (term_nonneg _ _)

theorem D_mono {s r : Finset ι} (hs : s ⊆ r) (hm : ∀ i, 0 ≤ m i) (t : ℕ) :
    D s x m t ≤ D r x m t := by
  unfold D
  apply le_trans (b := ∑ i ∈ s, ∑ j ∈ r, m i * m j * term t (x i - x j))
  · exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hs fun j _ _ =>
      mul_nonneg (mul_nonneg (hm i) (hm j)) (term_nonneg _ _)
  · exact sum_le_sum_of_subset_of_nonneg hs fun i _ _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hm i) (hm j)) (term_nonneg _ _)

theorem adjacent_mass {s r : Finset ι} (hs : s ⊆ r) (hm : ∀ i, 0 ≤ m i) (t : ℕ) :
    kappa * gapMass s x m ≤ D s x m t + D r x m (t+1) := by
  refine le_trans ?_ (add_le_add le_rfl (D_mono x m hs hm (t+1)))
  unfold gapMass D
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_add]
  split_ifs with hd
  · rw [mul_comm kappa]
    exact mul_le_mul_of_nonneg_left (pair_lower t hd) (mul_nonneg (hm i) (hm j))
  · rw [mul_zero]
    exact mul_nonneg (mul_nonneg (hm i) (hm j))
      (add_nonneg (term_nonneg _ _) (term_nonneg _ _))

theorem scale_step (t : ℕ) (ht : 1 ≤ t) : scale (t+1) ≤ 8 * scale t := by
  have ha : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  unfold scale
  rw [pow_succ (2:ℝ) t, Nat.cast_add, Nat.cast_one]
  have hs : 2 * ((t:ℝ)+1)^2 ≤ 8 * (t:ℝ)^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ (2:ℝ)^t by positivity)]

theorem not_summable (s : ℕ → Finset ι) (hs : ∀ t, s t ⊆ s (t+1))
    (hm : ∀ i, 0 ≤ m i)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
      c * (2:ℝ)^t * (t:ℝ)^2 ≤ gapMass (s t) x m) :
    ¬ Summable (fun t : ℕ => D (s t) x m t / scale t) := by
  obtain ⟨c,hc,hg⟩ := hc
  intro h
  have h0 := h.tendsto_atTop_zero
  have h1 := h0.comp (tendsto_add_atTop_nat 1)
  have he : 0 < kappa * c / 10 := by have := kappa_pos; positivity
  obtain ⟨t,ht,hl,hu,hv⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hg.and ((h0.eventually_lt_const he).and (h1.eventually_lt_const he)))).exists
  change D (s t) x m t / scale t < kappa * c / 10 at hu
  change D (s (t+1)) x m (t+1) / scale (t+1) < kappa * c / 10 at hv
  have ht0 : 0 < t := ht
  have htp : 0 < scale t := by unfold scale; positivity
  have htq : 0 < scale (t+1) := by unfold scale; positivity
  rw [div_lt_iff₀ htp] at hu
  rw [div_lt_iff₀ htq] at hv
  have hstep := mul_le_mul_of_nonneg_left (scale_step t ht) he.le
  have hg' : c * scale t ≤ gapMass (s t) x m := by
    unfold scale
    rwa [← mul_assoc]
  have hlow := le_trans (mul_le_mul_of_nonneg_left hg' kappa_pos.le)
    (adjacent_mass x m (hs t) hm t)
  linarith only [hu,hv,hstep,hlow,mul_pos he htp]

end
end BlueAdjacentDefect
#print axioms BlueAdjacentDefect.pair_lower
#print axioms BlueAdjacentDefect.adjacent_mass
#print axioms BlueAdjacentDefect.not_summable
