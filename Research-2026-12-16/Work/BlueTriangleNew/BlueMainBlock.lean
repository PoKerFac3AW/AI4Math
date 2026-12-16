import BlueMainPrice
open Finset MeasureTheory BlueTranslateL2 BlueExplicitMatrix BlueLateMatrix BlueShellTail
open BlueLiftBounds BlueDyadicCubic MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueMainBlock
noncomputable section
set_option maxHeartbeats 1300000

def weight (s : ℕ → Finset ℕ) (γ : ℕ → ℝ) (D : ℝ) (j m n : ℕ) :=
  BluePair.w m n * row s γ D j n
def cost (s : ℕ → Finset ℕ) (γ : ℕ → ℝ) (D : ℝ) (j m : ℕ) :=
  (2:ℝ)^m * (∑ n ∈ range (j+1), weight s γ D j m n)^2
def block (s : ℕ → Finset ℕ) (γ : ℕ → ℝ) (j m M : ℕ) (x : ℝ) :=
  ∑ t ∈ range M, wavePacket (s t) γ j m x
lemma pos (s : ℕ → Finset ℕ) (γ : ℕ → ℝ) (D : ℝ) (hd : 0 < D) (j m n : ℕ) (hn : n ≤ j) :
    0 < weight s γ D j m n := by
  unfold weight BluePair.w row
  rw [if_pos hn]
  have hw := component_nn s γ j (j-n)
  split <;> positivity

lemma minkowski (s : Finset ℕ) (F : ℕ → ℝ → ℂ) (a b : ℝ)
    (hc : ∀ n ∈ s, ContinuousOn (F n) (Set.Icc a b))
    (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 < w n) (H : ℝ)
    (he : ∀ n ∈ s, energy (F n) a b ≤ H*(w n)^2) :
    energy (fun x => ∑ n ∈ s, F n x) a b ≤ H*(∑ n ∈ s, w n)^2 := by
  refine (assemble _ _ _ _ hc w hw).trans ?_
  have hu : ∑ n ∈ s, energy (F n) a b / w n ≤ H * ∑ n ∈ s, w n := by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    rw [div_le_iff₀ (hw n hn),mul_assoc,← sq]
    exact he n hn
  refine (mul_le_mul_of_nonneg_left hu (sum_nonneg fun n hn => (hw n hn).le)).trans ?_
  exact le_of_eq (by ring)

theorem main (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t) :
    ∃ D : ℝ, 0 < D ∧ ∀ j m : ℕ, m < j →
    energy (block s (fun i => (Z.zero i).im) j m (j+1)) ((2:ℝ)^j) (2*(2:ℝ)^j) ≤
      cost s (fun i => (Z.zero i).im) D j m := by
  obtain ⟨D,hd,h⟩ := BlueMainPrice.single hRH Z s hs
  refine ⟨D,hd,?_⟩
  intro j m hm
  let γ := fun i => (Z.zero i).im
  have he : block s γ j m (j+1) =
      fun y => ∑ n ∈ range (j+1), wavePacket (s (j-n)) γ j m y := by
    funext y
    unfold block
    apply sum_bij' (fun t _ => j-t) (fun n _ => j-n)
    · intro t ht; simp
    · intro n hn; simp
    · intro t ht; simp at ht; omega
    · intro n hn; simp at hn; omega
    · intro t ht; simp at ht; rw [Nat.sub_sub_self (by omega : t ≤ j)]
  change energy (block s γ j m (j+1)) _ _ ≤ _
  rw [he]
  exact minkowski _ (fun n => wavePacket (s (j-n)) γ j m) _ _
    (fun n _ => packet_continuous _ _ _ _ hm) (weight s γ D j m)
    (fun n hn => pos _ _ _ hd _ _ _ (Nat.le_of_lt_succ (mem_range.mp hn))) _
    (fun n hn => h _ _ _ hm (Nat.le_of_lt_succ (mem_range.mp hn)))
end
end BlueMainBlock
#print axioms BlueMainBlock.main
