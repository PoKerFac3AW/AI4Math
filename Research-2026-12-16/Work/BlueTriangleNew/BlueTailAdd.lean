import BlueShellTail
import BlueTranslateL2
open Finset MeasureTheory BlueTranslateL2
namespace BlueShellTail
noncomputable section
set_option maxHeartbeats 1500000

lemma assemble (s : Finset ℕ) (F : ℕ → ℝ → ℂ) (a b : ℝ)
    (hc : ∀ n ∈ s, ContinuousOn (F n) (Set.Icc a b))
    (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 < w n) :
    energy (fun x => ∑ n ∈ s, F n x) a b ≤
      (∑ n ∈ s, w n) * ∑ n ∈ s, energy (F n) a b / w n := by
  let μ := volume.restrict (Set.Icc a b)
  have hd : ContinuousOn (fun x => ∑ n ∈ s, F n x) (Set.Icc a b) :=
    continuousOn_finsetSum s hc
  have hi : Integrable (fun x => ‖∑ n ∈ s, F n x‖^2) μ :=
    (hd.norm.pow 2).integrableOn_compact isCompact_Icc
  have hk (n) (hn : n ∈ s) : Integrable (fun x => ‖F n x‖^2 / w n) μ :=
    ((hc n hn).norm.pow 2).div_const _ |>.integrableOn_compact isCompact_Icc
  have hj : Integrable (fun x => ∑ n ∈ s, ‖F n x‖^2 / w n) μ :=
    integrable_finsetSum _ hk
  have hp (x : ℝ) : ‖∑ n ∈ s, F n x‖^2 ≤ (∑ n ∈ s, w n)*(∑ n ∈ s, ‖F n x‖^2 / w n) := by
    have h := BlueWeightedOverlap.weighted_square s w (fun n => ‖F n x‖/w n)
      (fun i hi => (hw i hi).le)
    rw [sum_congr rfl (g := fun n => ‖F n x‖) (fun n hn => by have := hw n hn;field_simp),
        sum_congr rfl (f := fun n => w n * (‖F n x‖/w n)^2) (g := fun n => ‖F n x‖^2/w n) (fun n hn => by have := hw n hn;field_simp)] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s (fun n => F n x)) 2).trans h
  refine (integral_mono hi (hj.const_mul (∑ n ∈ s, w n)) hp).trans (le_of_eq ?_)
  rw [integral_const_mul,integral_finsetSum _ hk]
  simp_rw [integral_div]
  rfl

lemma tail_price (j M : ℕ) :
    (∑ d ∈ range M, (2/3:ℝ)^d * ((j:ℝ)+2+d)^2) ≤ 66*((j:ℝ)+1)^2 := by
  let p := fun x : ℝ => 3*x^2 + 12*x + 30
  let v := fun d : ℕ => (2/3:ℝ)^d * p ((j:ℝ)+2+d)
  have h (d : ℕ) : (2/3:ℝ)^d * ((j:ℝ)+2+d)^2 = v d-v (d+1) := by
    unfold v p
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    ring
  simp_rw [h]
  rw [sum_range_sub']
  refine (sub_le_self _ (show 0 ≤ v M by unfold v p;positivity)).trans ?_
  unfold v p
  norm_num
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

lemma tail_add (j M : ℕ) (F : ℕ → ℝ → ℂ) (a b : ℝ)
    (hc : ∀ n : ℕ, ContinuousOn (F n) (Set.Icc a b))
    (U : ℝ) (hu : 0 ≤ U)
    (h : ∀ d : ℕ, energy (F d) a b ≤ U * (1/2:ℝ)^d * ((j:ℝ)+2+d)^2) :
    energy (fun x => ∑ n ∈ range M, F n x) a b ≤ 264*U*((j:ℝ)+1)^2 := by
  have hs (d : ℕ) : energy (F d) a b / (3/4:ℝ)^d ≤ U*((2/3:ℝ)^d * ((j:ℝ)+2+d)^2) := by
    rw [div_le_iff₀ (by positivity)]
    refine (h d).trans (le_of_eq ?_)
    rw [show (1/2:ℝ) = 2/3*(3/4) by norm_num,mul_pow]
    ring
  refine (assemble (range M) F a b (fun n _ => hc n) (fun n => (3/4:ℝ)^n)
    (fun _ _ => by positivity)).trans ?_
  have hv := sum_le_sum (s := range M) (fun n _ => hs n)
  rw [← mul_sum] at hv
  refine (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left (tail_price j M) hu))
    (by positivity : 0 ≤ ∑ n ∈ range M, (3/4:ℝ)^n)).trans ?_
  refine (mul_le_mul_of_nonneg_right (BluePair.geom M) (by positivity :
    0 ≤ U*(66*((j:ℝ)+1)^2))).trans ?_
  linarith [mul_nonneg hu (sq_nonneg ((j:ℝ)+1))]

#print axioms assemble
#print axioms tail_add
end
end BlueShellTail
