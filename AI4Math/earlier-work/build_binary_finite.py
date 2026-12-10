"""Pack suggested prime witnesses. Lean validates each one before use."""
from math import isqrt
from pathlib import Path
import sys


BLOCK = 64


def suggested_witnesses(count: int) -> list[int]:
    maximum = 2 * (count - 1)
    prime = [False, False] + [True] * (maximum - 1)
    for p in range(2, isqrt(maximum) + 1):
        if prime[p]:
            prime[p * p : maximum + 1 : p] = [False] * (1 + (maximum - p * p) // p)
    return [0, 0] + [
        next(p for p in range(2, min(256, 2 * half)) if prime[p] and prime[2 * half - p])
        for half in range(2, count)
    ]


def source(blocks: int, explicit: bool = False) -> str:
    witnesses = suggested_witnesses(BLOCK * blocks)
    maximum = 2 * len(witnesses) - 1
    prefix = """import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Tactic.FinCases

namespace GoldbachFourPackedFinite

private def witness (data i : ℕ) : ℕ := (data >>> (8 * i)) % 256

private def Checked (data i half : ℕ) : Prop :=
  let p := witness data i
  2 ≤ half → p.Prime ∧ (2 * half - p).Prime ∧ p ≤ 2 * half

private instance (data i half : ℕ) : Decidable (Checked data i half) := by
  unfold Checked
  infer_instance

private def Verified (half : ℕ) : Prop :=
  2 ≤ half → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * half

private theorem witness_sound {data i half : ℕ} (hc : Checked data i half) : Verified half := by
  intro hhalf
  obtain ⟨hp, hq, hle⟩ := hc hhalf
  exact ⟨witness data i, 2 * half - witness data i, hp, hq, Nat.add_sub_of_le hle⟩

private def VerifiedBlocks (start count : ℕ) : Prop :=
  ∀ (j : Fin count) (i : Fin 64), Verified ((start + (j : ℕ)) * 64 + (i : ℕ))

private theorem joinBlocks {start left right : ℕ}
    (hl : VerifiedBlocks start left) (hr : VerifiedBlocks (start + left) right) :
    VerifiedBlocks start (left + right) := by
  intro j i
  by_cases hj : (j : ℕ) < left
  · exact hl ⟨j, hj⟩ i
  · have hright : (j : ℕ) - left < right := by omega
    have heq : start + left + ((j : ℕ) - left) = start + (j : ℕ) := by omega
    simpa only [heq] using hr ⟨(j : ℕ) - left, hright⟩ i

"""
    certificates = []
    if explicit:
        certified_primes = set(witnesses[2:]) | {
            2 * half - p for half, p in enumerate(witnesses) if half >= 2
        }
        certificates.extend(
            f"private theorem prime{p} : Nat.Prime {p} := by decide\n"
            for p in sorted(certified_primes)
        )
    for index in range(blocks):
        start = index * BLOCK
        packed = sum(p << (8 * i) for i, p in enumerate(witnesses[start : start + BLOCK]))
        if explicit:
            proofs = []
            for i, p in enumerate(witnesses[start : start + BLOCK]):
                if start + i < 2:
                    proofs.append("  · intro h; omega")
                else:
                    q = 2 * (start + i) - p
                    proofs.append(f"  · intro _; exact ⟨{p}, {q}, prime{p}, prime{q}, by decide⟩")
            body = "  intro i\n  fin_cases i\n" + "\n".join(proofs)
        else:
            body = f"  have check : ∀ i : Fin {BLOCK}, Checked {packed} (i : ℕ) ({start} + (i : ℕ)) := by decide\n  intro i\n  exact witness_sound (check i)"
        certificates.append(f"""set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block{index} : ∀ i : Fin {BLOCK}, Verified ({start} + (i : ℕ)) := by
{body}

private theorem blocks_{index}_1 : VerifiedBlocks {index} 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block{index} i
""")
    def join(start: int, count: int) -> str:
        target = f"blocks_{start}_{count}"
        if count > 1:
            left = count // 2
            right = count - left
            hl, hr = join(start, left), join(start + left, right)
            certificates.append(
                f"private theorem {target} : VerifiedBlocks {start} {count} :=\n"
                f"  joinBlocks {hl} {hr}\n"
            )
        return target

    lookup = join(0, blocks)
    suffix = f"""
private theorem certified : ∀ (j : Fin {blocks}) (i : Fin {BLOCK}),
    Verified ((j : ℕ) * {BLOCK} + (i : ℕ)) :=
  fun j i => by simpa only [Nat.zero_add] using {lookup} j i

private theorem binary (half : ℕ) (h₂ : 2 ≤ half) (hmax : half < {len(witnesses)}) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * half := by
  have hquot : half / {BLOCK} < {blocks} := by omega
  have hrem : half % {BLOCK} < {BLOCK} := Nat.mod_lt _ (by decide)
  have hdecomp : half / {BLOCK} * {BLOCK} + half % {BLOCK} = half := by omega
  have hc := certified ⟨half / {BLOCK}, hquot⟩ ⟨half % {BLOCK}, hrem⟩
  change Verified (half / {BLOCK} * {BLOCK} + half % {BLOCK}) at hc
  rw [hdecomp] at hc
  exact hc h₂

theorem atMostFourThrough{maximum} (n : ℕ) (h₂ : 2 ≤ n) (hn : n ≤ {maximum}) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  by_cases hsmall : n < 7
  · have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨[2], by decide⟩
    · exact ⟨[3], by decide⟩
    · exact ⟨[2, 2], by decide⟩
    · exact ⟨[5], by decide⟩
    · exact ⟨[3, 3], by decide⟩
  · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨p, q, hp, hq, hpq⟩ := binary k (by omega) (by omega)
      refine ⟨[p, q], by simp, by simp [hp, hq], ?_⟩
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · obtain ⟨p, q, hp, hq, hpq⟩ := binary (k - 1) (by omega) (by omega)
      refine ⟨[3, p, q], by simp, by simp [hp, hq, Nat.prime_three], ?_⟩
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
      omega

end GoldbachFourPackedFinite

#print axioms GoldbachFourPackedFinite.atMostFourThrough{maximum}
"""
    return prefix + "\n".join(certificates) + suffix


if __name__ == "__main__":
    Path(sys.argv[2]).write_text(source(int(sys.argv[1]), "--explicit" in sys.argv[3:]), encoding="utf-8")
