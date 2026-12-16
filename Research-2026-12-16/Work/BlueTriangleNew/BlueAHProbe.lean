import BlueMicroPairs
import BlueWeightedOverlap
open Finset
namespace BlueAHProbe
noncomputable section

def total {ι : Type*} (s : Finset ι) (w : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, w i j

def defect {ι : Type*} (s : Finset ι) (x : ι → ℝ) (w : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, w i j * Real.sin (x i-x j)^2

/-- Frequency two measures the weighted failure of half-lattice alignment. -/
theorem defect_identity {ι : Type*} (s : Finset ι) (x : ι → ℝ) (w : ι → ι → ℝ) :
    defect s x w = (total s w - BlueMicroPairs.form s x w 2)/2 := by
  unfold defect total BlueMicroPairs.form
  rw [← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro i hi
  rw [← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro j hj
  rw [Real.sin_sq_eq_half_sub]
  ring

theorem defect_nonneg {ι : Type*} (s : Finset ι) (x : ι → ℝ) (w : ι → ι → ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j) : 0 ≤ defect s x w :=
  sum_nonneg fun i hi => sum_nonneg fun j hj => mul_nonneg (hw i hi j hj) (sq_nonneg _)

def offLattice {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (e : ℝ) :=
  (s ×ˢ s).filter (fun p => e ≤ |Real.sin (x p.1-x p.2)|)

/-- A small defect controls the weight of exceptional pairs at a fixed threshold. -/
theorem exceptional_weight {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (w : ι → ι → ℝ) (e : ℝ) (he : 0 ≤ e)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j) :
    e^2 * (∑ p ∈ offLattice s x e, w p.1 p.2) ≤ defect s x w := by
  calc
    _ = ∑ p ∈ offLattice s x e, w p.1 p.2*e^2 := by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ ∑ p ∈ offLattice s x e, w p.1 p.2*Real.sin (x p.1-x p.2)^2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpair,hgap⟩ := mem_filter.mp hp
      obtain ⟨hi,hj⟩ := mem_product.mp hpair
      apply mul_le_mul_of_nonneg_left _ (hw _ hi _ hj)
      have hsq := sq_abs (Real.sin (x p.1-x p.2))
      nlinarith
    _ ≤ ∑ p ∈ s ×ˢ s, w p.1 p.2*Real.sin (x p.1-x p.2)^2 := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp hnot
      obtain ⟨hi,hj⟩ := mem_product.mp hp
      exact mul_nonneg (hw _ hi _ hj) (sq_nonneg _)
    _ = _ := by rw [sum_product]; rfl


/-- A normalized gap has zero phase defect exactly on the half-integer lattice. -/
theorem sin_normalized_eq_zero_iff (u : ℝ) :
    Real.sin (2 * Real.pi * u) = 0 ↔ ∃ k : ℤ, u = (k : ℝ) / 2 := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hp := Real.pi_pos
    nlinarith
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- Each nonnegative pair contribution is bounded by the full defect. -/
theorem pair_le_defect {ι : Type*} (s : Finset ι) (x : ι → ℝ) (w : ι → ι → ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    w i j * Real.sin (x i - x j)^2 ≤ defect s x w := by
  unfold defect
  calc
    _ ≤ ∑ b ∈ s, w i b * Real.sin (x i - x b)^2 :=
      single_le_sum (fun b hb => mul_nonneg (hw i hi b hb) (sq_nonneg _)) hj
    _ ≤ ∑ a ∈ s, ∑ b ∈ s, w a b * Real.sin (x a - x b)^2 :=
      Finset.single_le_sum
        (f := fun a => ∑ b ∈ s, w a b * Real.sin (x a - x b)^2)
        (fun a ha => Finset.sum_nonneg
          (fun b hb => mul_nonneg (hw a ha b hb) (sq_nonneg _))) hi

/-- Uniform phase alignment needs an absolute defect bound relative to each weight. -/
theorem uniform_phase_bound {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (c e : ℝ) (hc : 0 < c) (he : 0 < e)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (hd : defect s x w < c * e^2)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hweight : c ≤ w i j) :
    |Real.sin (x i - x j)| < e := by
  have hp := pair_le_defect s x w hw hi hj
  have hl : c * Real.sin (x i - x j)^2 ≤
      w i j * Real.sin (x i - x j)^2 :=
    mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
  have hs := sq_abs (Real.sin (x i - x j))
  have ha := abs_nonneg (Real.sin (x i - x j))
  by_contra hn
  have hge : e ≤ |Real.sin (x i - x j)| := le_of_not_gt hn
  have hsq : e^2 ≤ Real.sin (x i - x j)^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hsq (le_of_lt hc)
  linarith

/-- Saturation of the frequency-two sum forces exact alignment at positive weights. -/
theorem saturated_pair {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (hsat : BlueMicroPairs.form s x w 2 = total s w)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hweight : 0 < w i j) :
    ∃ k : ℤ, (x i - x j) / (2 * Real.pi) = (k : ℝ) / 2 := by
  have hd : defect s x w = 0 := by rw [defect_identity, hsat]; ring
  have hp := pair_le_defect s x w hw hi hj
  rw [hd] at hp
  have hz : Real.sin (x i - x j) = 0 := by
    have hs := sq_nonneg (Real.sin (x i - x j))
    have hm : Real.sin (x i - x j)^2 = 0 := by nlinarith
    nlinarith
  apply (sin_normalized_eq_zero_iff _).mp
  have hpi : 2 * Real.pi ≠ 0 := ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
  rw [mul_div_cancel₀ _ hpi]
  exact hz


/-- A strict frequency-two deficit forces a separated pair with positive weight. -/
theorem exists_phase_separation {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (e : ℝ) (he : 0 ≤ e)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (hgap : BlueMicroPairs.form s x w 2 < (1 - 2 * e^2) * total s w) :
    ∃ i ∈ s, ∃ j ∈ s, 0 < w i j ∧ e < |Real.sin (x i - x j)| := by
  classical
  by_contra hn
  push Not at hn
  have hp : ∀ i ∈ s, ∀ j ∈ s,
      w i j * Real.sin (x i - x j)^2 ≤ w i j * e^2 := by
    intro i hi j hj
    by_cases hz : w i j = 0
    · simp [hz]
    · have hpos : 0 < w i j := lt_of_le_of_ne (hw i hi j hj) (Ne.symm hz)
      have hb := hn i hi j hj hpos
      have ha := abs_nonneg (Real.sin (x i - x j))
      have hs := sq_abs (Real.sin (x i - x j))
      apply mul_le_mul_of_nonneg_left _ (hw i hi j hj)
      nlinarith
  have hd : defect s x w ≤ total s w * e^2 := by
    unfold defect total
    simp only [sum_mul]
    exact sum_le_sum fun i hi => sum_le_sum fun j hj => hp i hi j hj
  rw [defect_identity] at hd
  nlinarith

/-- A small half-lattice defect forces approximate period two at every frequency. -/
theorem frequency_shift_square_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (t : ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j) :
    (BlueMicroPairs.form s x w (t + 2) - BlueMicroPairs.form s x w t)^2 ≤
      4 * total s w * defect s x w := by
  classical
  let a : ι × ι → ℝ := fun p =>
    Real.cos ((t + 2) * (x p.1 - x p.2)) - Real.cos (t * (x p.1 - x p.2))
  have ha (p : ι × ι) : a p ^ 2 ≤ 4 * Real.sin (x p.1 - x p.2)^2 := by
    have hid : a p = -2 * Real.sin ((t + 1) * (x p.1 - x p.2)) *
        Real.sin (x p.1 - x p.2) := by
      dsimp [a]
      have hplus : (t + 2) * (x p.1 - x p.2) =
          (t + 1) * (x p.1 - x p.2) + (x p.1 - x p.2) := by ring
      have hminus : t * (x p.1 - x p.2) =
          (t + 1) * (x p.1 - x p.2) - (x p.1 - x p.2) := by ring
      calc
        _ = Real.cos ((t + 1) * (x p.1 - x p.2) + (x p.1 - x p.2)) -
            Real.cos ((t + 1) * (x p.1 - x p.2) - (x p.1 - x p.2)) :=
          congrArg₂ (fun a b : ℝ => a - b) (congrArg Real.cos hplus) (congrArg Real.cos hminus)
        _ = _ := by
          rw [Real.cos_add ((t + 1) * (x p.1 - x p.2)) (x p.1 - x p.2),
            Real.cos_sub ((t + 1) * (x p.1 - x p.2)) (x p.1 - x p.2)]
          ring
    rw [hid]
    have hb := Real.sin_sq_add_cos_sq ((t + 1) * (x p.1 - x p.2))
    have hn := sq_nonneg (Real.cos ((t + 1) * (x p.1 - x p.2)))
    have hm := mul_nonneg (sq_nonneg (Real.cos ((t + 1) * (x p.1 - x p.2))))
      (sq_nonneg (Real.sin (x p.1 - x p.2)))
    nlinarith
  have hc := BlueWeightedOverlap.weighted_square (s ×ˢ s)
    (fun p => w p.1 p.2) a
    (fun p hp => hw p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
  have he : (∑ p ∈ s ×ˢ s, w p.1 p.2 * a p^2) ≤ 4 * defect s x w := by
    calc
      _ ≤ ∑ p ∈ s ×ˢ s, w p.1 p.2 * (4 * Real.sin (x p.1-x p.2)^2) :=
        sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (ha p)
          (hw p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
      _ = _ := by
        rw [sum_product]
        unfold defect
        simp only [mul_sum]
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        ring
  have hW : 0 ≤ total s w :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => hw i hi j hj
  have hid : (∑ p ∈ s ×ˢ s, w p.1 p.2 * a p) =
      BlueMicroPairs.form s x w (t + 2) - BlueMicroPairs.form s x w t := by
    rw [sum_product]
    unfold BlueMicroPairs.form
    simp only [a, mul_sub, sum_sub_distrib]
  rw [hid] at hc
  have htotal : (∑ p ∈ s ×ˢ s, w p.1 p.2) = total s w := by
    rw [sum_product]; rfl
  rw [htotal] at hc
  calc
    _ ≤ total s w * (∑ p ∈ s ×ˢ s, w p.1 p.2 * a p^2) := hc
    _ ≤ total s w * (4 * defect s x w) := mul_le_mul_of_nonneg_left he hW
    _ = _ := by ring

/-- Every weighted configuration has either near period two or a definite drop at two. -/
theorem periodicity_or_drop {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (t e : ℝ) (he : 0 ≤ e)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j) :
    |BlueMicroPairs.form s x w (t + 2) - BlueMicroPairs.form s x w t| ≤
        e * total s w ∨
      BlueMicroPairs.form s x w 2 < (1 - e^2 / 2) * total s w := by
  have hW : 0 ≤ total s w :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => hw i hi j hj
  by_cases hd : defect s x w ≤ e^2 * total s w / 4
  · left
    have hc := frequency_shift_square_le s x w t hw
    have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4 * total s w by positivity)
    have ha := sq_abs (BlueMicroPairs.form s x w (t + 2) - BlueMicroPairs.form s x w t)
    have hn : 0 ≤ e * total s w := mul_nonneg he hW
    have hab := abs_nonneg (BlueMicroPairs.form s x w (t + 2) - BlueMicroPairs.form s x w t)
    nlinarith
  · right
    rw [defect_identity] at hd
    push Not at hd
    nlinarith

end
end BlueAHProbe
#print axioms BlueAHProbe.defect_identity
#print axioms BlueAHProbe.exceptional_weight

#print axioms BlueAHProbe.sin_normalized_eq_zero_iff
#print axioms BlueAHProbe.uniform_phase_bound
#print axioms BlueAHProbe.saturated_pair

#print axioms BlueAHProbe.exists_phase_separation

#print axioms BlueAHProbe.frequency_shift_square_le

#print axioms BlueAHProbe.periodicity_or_drop
