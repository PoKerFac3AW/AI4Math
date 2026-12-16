import BlueAdjacentDefect

open Finset Filter BlueAdjacentDefect
namespace BlueAdjacentWindows
noncomputable section

variable {ι : Type*}

def cumulative (s : ℝ → Finset ι) (m : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ s u, m i

theorem pair_mass (s : ℝ → Finset ι) (x m : ι → ℝ)
    (hs : ∀ u v : ℝ, u ≤ v → s u ⊆ s v)
    (hx : ∀ u : ℝ, ∀ i ∈ s u, x i ≤ u)
    (hmem : ∀ u v : ℝ, ∀ i ∈ s v, x i ≤ u → i ∈ s u)
    (hm : ∀ i, 0 ≤ m i) (T B : ℝ) (hT : 0 ≤ T)
    (hw : ∀ u : ℝ, T/2 ≤ u → u ≤ T →
      B ≤ cumulative s m (u-1) - cumulative s m (u-2)) :
    (cumulative s m T - cumulative s m (T/2)) * B ≤ gapMass (s T) x m := by
  classical
  have hdiff {a b : ℝ} (hab : a ≤ b) :
      cumulative s m b - cumulative s m a = ∑ i ∈ s b \ s a, m i := by
    unfold cumulative
    exact (sum_sdiff_eq_sub (hs a b hab)).symm
  rw [hdiff (show T/2 ≤ T by linarith), sum_mul]
  unfold gapMass
  have hn (i j : ι) : 0 ≤
      (if 1 ≤ x i - x j ∧ x i - x j ≤ 2 then m i * m j else 0) := by
    split_ifs
    · exact mul_nonneg (hm i) (hm j)
    · exact le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show s T \ s (T/2) ⊆ s T from sdiff_subset)
    (fun i _ _ => sum_nonneg fun j _ => hn i j))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hi',hi''⟩ := mem_sdiff.mp hi
  have hhi := hx T i hi'
  have hlo : T/2 ≤ x i := le_of_not_ge fun h => hi'' (hmem _ _ _ hi' h)
  have hB := hw (x i) hlo hhi
  rw [hdiff (show x i - 2 ≤ x i - 1 by linarith)] at hB
  refine le_trans (mul_le_mul_of_nonneg_left hB (hm i)) ?_
  rw [mul_sum]
  have hsub : s (x i - 1) \ s (x i - 2) ⊆ s T :=
    Subset.trans sdiff_subset (hs _ _ (by linarith))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hn i j))
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj',hj''⟩ := mem_sdiff.mp hj
  have hhj := hx _ _ hj'
  have hlj : x i - 2 ≤ x j := le_of_not_ge fun h => hj'' (hmem _ _ _ hj' h)
  rw [if_pos (show 1 ≤ x i - x j ∧ x i - x j ≤ 2 by constructor <;> linarith)]

theorem not_summable (s : ℝ → Finset ι) (x m : ι → ℝ)
    (hs : ∀ u v : ℝ, u ≤ v → s u ⊆ s v)
    (hx : ∀ u : ℝ, ∀ i ∈ s u, x i ≤ u)
    (hmem : ∀ u v : ℝ, ∀ i ∈ s v, x i ≤ u → i ∈ s u)
    (hm : ∀ i, 0 ≤ m i)
    (hw : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
      c*(2:ℝ)^t*(t:ℝ) ≤ cumulative s m ((2:ℝ)^t) - cumulative s m ((2:ℝ)^t/2) ∧
      ∀ u : ℝ, (2:ℝ)^t/2 ≤ u → u ≤ (2:ℝ)^t →
        c*(t:ℝ) ≤ cumulative s m (u-1) - cumulative s m (u-2)) :
    ¬ Summable (fun t : ℕ => D (s ((2:ℝ)^t)) x m t / scale t) := by
  obtain ⟨c,hc,hwin⟩ := hw
  refine BlueAdjacentDefect.not_summable x m (fun t : ℕ => s ((2:ℝ)^t))
    (fun t => hs _ _ (by rw [pow_succ]; linarith [show 0 < (2:ℝ)^t by positivity]))
    hm ⟨c^2, sq_pos_of_pos hc, ?_⟩
  filter_upwards [hwin] with t ht
  have h := pair_mass s x m hs hx hmem hm ((2:ℝ)^t) (c*(t:ℝ)) (by positivity) ht.2
  refine le_trans ?_ h
  calc
    _ = c * (2:ℝ)^t * (t:ℝ) * (c * (t:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht.1 (by positivity)

end
end BlueAdjacentWindows
#print axioms BlueAdjacentWindows.pair_mass
#print axioms BlueAdjacentWindows.not_summable
