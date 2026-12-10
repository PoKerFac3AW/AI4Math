import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Algebra.BigOperators.Intervals
open Finset
open scoped Classical
namespace PetrowYoungInterval
noncomputable section
/-- The half-open interval starting at N, understood in Z/q. -/
def win {q : ℕ} (f:ZMod q→ℂ) (N:ZMod q) (H:ℕ) : ℂ :=
  ∑ i ∈ range H, f (N+(i:ZMod q))

private lemma win_add {q : ℕ} (f:ZMod q→ℂ) (N:ZMod q) (H K:ℕ) :
    win f N (H+K)=win f N H+win f (N+H) K := by
  unfold win
  rw [sum_range_add]
  simp [Nat.cast_add,add_assoc]

/-- No endpoint correction is discarded: the exact difference between two
long intervals is a difference of two intervals of precisely the shift length. -/
theorem shift_difference {q : ℕ} (f:ZMod q→ℂ) (N:ZMod q) (H k:ℕ) :
    win f N H-win f (N-k) H=win f (N-k+H) k - win f (N-k) k := by
  have h₁ := win_add f (N-k) k H
  have h₂ := win_add f (N-k) H k
  rw [Nat.add_comm k H] at h₁
  simp only [sub_add_cancel] at h₁
  rw [h₁] at h₂
  linear_combination h₂

/-- The complete average which has to be estimated after short-interval
induction. Any set of shifts (even with repeated values) works. -/
theorem average_shifts {q : ℕ} {T:Type*} (s:Finset T) (k:T→ℕ) (f:ZMod q→ℂ) (N:ZMod q)
    (H K:ℕ) {M:ℝ} (hm:∀ n≤K, ∀ x:ZMod q, ‖win f x n‖ ≤ M)
    (hk:∀ t∈s, k t≤K) :
    s.card*‖win f N H‖ ≤ ‖∑ t ∈ s, win f (N-k t) H‖ + s.card*(2*M) := by
  classical
  let S := ∑ t ∈ s, win f (N-k t) H
  have hd : ‖∑ t ∈ s, (win f N H-win f (N-k t) H)‖ ≤ s.card*(2*M) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _t ∈ s, (2*M) := by
        apply sum_le_sum
        intro t ht
        rw [shift_difference]
        exact (norm_sub_le ..).trans (by have h₁ := hm _ (hk _ ht) (N-k t+H)
                                         have h₂ := hm _ (hk _ ht) (N-k t)
                                         linarith)
      _ = _ := by simp
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hd
  have hh : ((s.card:ℂ)*win f N H) = S+((s.card:ℂ)*win f N H - S) := by ring
  calc
    _ = ‖(s.card:ℂ)*win f N H‖ := by rw [norm_mul,Complex.norm_natCast]
    _ ≤ _ := by
      conv_lhs => rw [hh]
      exact (norm_add_le ..).trans (add_le_add_right hd _)
end
end PetrowYoungInterval
#print axioms PetrowYoungInterval.average_shifts
