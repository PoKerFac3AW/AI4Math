import BlueMaximalEnvelope
open Finset MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
open BlueMaximalBridge BlueDyadicCubic BlueCenteredPhysical
namespace BlueExplicitMatrix
noncomputable section
set_option maxHeartbeats 1000000

def component (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (j t : ℕ) :=
  W (s t) x j / (2:ℝ)^t

lemma component_nn (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (j t : ℕ) :
    0 ≤ component s x j t :=
  div_nonneg (MeasureTheory.integral_nonneg (BlueDyadicAverage.G_nonneg _ _)) (by positivity)

/-- The two deterministic pieces absorb the smooth endpoint/small heights
and the t > j geometric tail. The Euclidean norm of three nonnegative
entries is equivalent to their sum up to a factor sqrt 3. -/
def row (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (D : ℝ) (j n : ℕ) :=
  if n ≤ j then Real.sqrt (D*(2:ℝ)^j*
     (component s x j (j-n) + 1 + if n=0 then ((j:ℝ)+1)^2 else 0)) else 0

lemma row_energy (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (D : ℝ) (hd : 0 < D) (k j : ℕ)
    (hj : j ∈ range (k+1)) :
    (∑ n ∈ range (k+1), row s x D j n ^ 2) ≤
      (2*D)*((2:ℝ)^j*(E s x j + ((j:ℝ)+1)^2)) := by
  have hs : (∑ n ∈ range (k+1), row s x D j n ^ 2) =
      ∑ n ∈ range (j+1), row s x D j n ^ 2 := by
    symm
    apply sum_subset (range_mono (mem_range.mp hj))
    intro n hn hn'
    have hn0 : ¬n ≤ j := by simpa using hn'
    simp [row,hn0]
  rw [hs]
  have hr : (∑ n ∈ range (j+1), component s x j (j-n)) = E s x j := by
    unfold E
    apply sum_bij' (fun n _ => j-n) (fun n _ => j-n)
    · intro n hn; simp
    · intro n hn; simp
    · intro n hn; simp at hn; omega
    · intro n hn; simp at hn; omega
    · intro n hn; rfl
  have he : 0 ≤ E s x j := by rw [← hr]; exact sum_nonneg fun _ _ => component_nn _ _ _ _
  calc
    _ = D*(2:ℝ)^j * ∑ n ∈ range (j+1),
        (component s x j (j-n) + 1 + if n=0 then ((j:ℝ)+1)^2 else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      rw [row, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hn)), Real.sq_sqrt]
      have hp := component_nn s x j (j-n)
      split <;> positivity
    _ = D*(2:ℝ)^j * (E s x j + ((j:ℝ)+1) + ((j:ℝ)+1)^2) := by
      rw [sum_add_distrib,sum_add_distrib,hr]; simp
    _ ≤ D*(2:ℝ)^j * (2*(E s x j + ((j:ℝ)+1)^2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
    _ = _ := by ring

def Physical (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ k N : ℕ, 1 ≤ k → 2^k < 2*N → N ≤ 2^k →
    ∀ m ∈ range (k+1), energy z0 N (2^m) / (2^m:ℝ) ≤
      ∑ j ∈ range (k+1), (∑ n ∈ range (k+1), BluePair.w m n * row s x D j n)^2

theorem maximal (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t)
    (D : ℝ) (hd : 0 < D) (hp : Physical s (fun i => (Z.zero i).im) D) :
    ∃ (C : ℝ) (R : ℕ → ℝ), 0 < C ∧ (∀ k : ℕ, 0 ≤ R k) ∧
      (∀ J : ℕ, 1 ≤ J → ∑ k ∈ range (J+1), R k ≤ C*J) ∧
      ∀ k N : ℕ, 1 ≤ k → 2^k < 2*N → N ≤ 2^k →
        |triangle N| / ((N:ℝ)*k^2) ≤ R k := by
  apply BlueMaximalEnvelope.envelope hRH Z s hs (2*D) (by positivity)
  intro k N hk hn hn'
  exact ⟨row s _ D, hp k N hk hn hn', fun j hj => row_energy s _ D hd k j hj⟩

end
end BlueExplicitMatrix
#print axioms BlueExplicitMatrix.row_energy
#print axioms BlueExplicitMatrix.maximal
