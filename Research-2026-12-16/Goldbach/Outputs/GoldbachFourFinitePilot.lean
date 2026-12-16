import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

namespace GoldbachFourFinite

private def twoPrimes (n : ℕ) : List ℕ :=
  let candidates : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]
  match candidates.find? (fun p => decide (p ≤ n ∧ (n - p).Prime)) with
  | some p => [p, n - p]
  | none => []

private def representation (n : ℕ) : List ℕ :=
  if n.Prime then [n]
  else if n % 2 = 0 then twoPrimes n
  else 3 :: twoPrimes (n - 3)

private def Checked (n : ℕ) : Prop :=
  2 ≤ n → (representation n).length ≤ 4 ∧
    (∀ p ∈ representation n, p = 0 ∨ p.Prime) ∧ (representation n).sum = n

private instance (n : ℕ) : Decidable (Checked n) := by
  unfold Checked
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block0 : ∀ i : Fin 64, Checked (0 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1 : ∀ i : Fin 64, Checked (1 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2 : ∀ i : Fin 64, Checked (2 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block3 : ∀ i : Fin 64, Checked (3 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block4 : ∀ i : Fin 64, Checked (4 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block5 : ∀ i : Fin 64, Checked (5 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block6 : ∀ i : Fin 64, Checked (6 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block7 : ∀ i : Fin 64, Checked (7 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 8192 in
private theorem certified : ∀ (j : Fin 8) (i : Fin 64),
    Checked ((j : ℕ) * 64 + (i : ℕ)) :=
  (Fin.cases block0 (Fin.cases block1 (Fin.cases block2 (Fin.cases block3 (Fin.cases block4 (Fin.cases block5 (Fin.cases block6 (Fin.cases block7 (fun b => Fin.elim0 b)))))))))

theorem atMostFourThrough511 (n : ℕ) (h₂ : 2 ≤ n) (hn : n ≤ 511) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  have hquot : n / 64 < 8 := by omega
  have hrem : n % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdecomp : n / 64 * 64 + n % 64 = n := by omega
  have hc := certified ⟨n / 64, hquot⟩ ⟨n % 64, hrem⟩
  change Checked (n / 64 * 64 + n % 64) at hc
  rw [hdecomp] at hc
  exact ⟨representation n, hc h₂⟩

end GoldbachFourFinite

#print axioms GoldbachFourFinite.atMostFourThrough511
