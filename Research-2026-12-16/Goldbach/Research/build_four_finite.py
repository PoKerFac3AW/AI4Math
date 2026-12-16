"""Generate Lean's finite coverage proof in independent blocks."""
from pathlib import Path
import sys


SIZE = 64
SMALL_PRIMES = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
    113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
]


def source(blocks: int) -> str:
    prefix = f"""import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

namespace GoldbachFourFinite

private def twoPrimes (n : ℕ) : List ℕ :=
  let candidates : List ℕ := {SMALL_PRIMES}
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

"""
    certificates = "\n".join(
        f"""set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block{index} : ∀ i : Fin {SIZE}, Checked ({index} * {SIZE} + (i : ℕ)) := by
  decide
"""
        for index in range(blocks)
    )
    lookup = "(fun b => Fin.elim0 b)"
    for index in reversed(range(blocks)):
        lookup = f"(Fin.cases block{index} {lookup})"
    maximum = SIZE * blocks - 1
    suffix = f"""
set_option maxRecDepth 8192 in
private theorem certified : ∀ (j : Fin {blocks}) (i : Fin {SIZE}),
    Checked ((j : ℕ) * {SIZE} + (i : ℕ)) :=
  {lookup}

theorem atMostFourThrough{maximum} (n : ℕ) (h₂ : 2 ≤ n) (hn : n ≤ {maximum}) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  have hquot : n / {SIZE} < {blocks} := by omega
  have hrem : n % {SIZE} < {SIZE} := Nat.mod_lt _ (by decide)
  have hdecomp : n / {SIZE} * {SIZE} + n % {SIZE} = n := by omega
  have hc := certified ⟨n / {SIZE}, hquot⟩ ⟨n % {SIZE}, hrem⟩
  change Checked (n / {SIZE} * {SIZE} + n % {SIZE}) at hc
  rw [hdecomp] at hc
  exact ⟨representation n, hc h₂⟩

end GoldbachFourFinite

#print axioms GoldbachFourFinite.atMostFourThrough{maximum}
"""
    return prefix + certificates + suffix


if __name__ == "__main__":
    Path(sys.argv[2]).write_text(source(int(sys.argv[1])), encoding="utf-8")
