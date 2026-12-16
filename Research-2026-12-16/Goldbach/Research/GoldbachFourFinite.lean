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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block8 : ∀ i : Fin 64, Checked (8 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block9 : ∀ i : Fin 64, Checked (9 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block10 : ∀ i : Fin 64, Checked (10 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block11 : ∀ i : Fin 64, Checked (11 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block12 : ∀ i : Fin 64, Checked (12 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block13 : ∀ i : Fin 64, Checked (13 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block14 : ∀ i : Fin 64, Checked (14 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block15 : ∀ i : Fin 64, Checked (15 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block16 : ∀ i : Fin 64, Checked (16 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block17 : ∀ i : Fin 64, Checked (17 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block18 : ∀ i : Fin 64, Checked (18 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block19 : ∀ i : Fin 64, Checked (19 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block20 : ∀ i : Fin 64, Checked (20 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block21 : ∀ i : Fin 64, Checked (21 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block22 : ∀ i : Fin 64, Checked (22 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block23 : ∀ i : Fin 64, Checked (23 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block24 : ∀ i : Fin 64, Checked (24 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block25 : ∀ i : Fin 64, Checked (25 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block26 : ∀ i : Fin 64, Checked (26 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block27 : ∀ i : Fin 64, Checked (27 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block28 : ∀ i : Fin 64, Checked (28 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block29 : ∀ i : Fin 64, Checked (29 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block30 : ∀ i : Fin 64, Checked (30 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block31 : ∀ i : Fin 64, Checked (31 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block32 : ∀ i : Fin 64, Checked (32 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block33 : ∀ i : Fin 64, Checked (33 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block34 : ∀ i : Fin 64, Checked (34 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block35 : ∀ i : Fin 64, Checked (35 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block36 : ∀ i : Fin 64, Checked (36 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block37 : ∀ i : Fin 64, Checked (37 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block38 : ∀ i : Fin 64, Checked (38 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block39 : ∀ i : Fin 64, Checked (39 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block40 : ∀ i : Fin 64, Checked (40 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block41 : ∀ i : Fin 64, Checked (41 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block42 : ∀ i : Fin 64, Checked (42 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block43 : ∀ i : Fin 64, Checked (43 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block44 : ∀ i : Fin 64, Checked (44 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block45 : ∀ i : Fin 64, Checked (45 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block46 : ∀ i : Fin 64, Checked (46 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block47 : ∀ i : Fin 64, Checked (47 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block48 : ∀ i : Fin 64, Checked (48 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block49 : ∀ i : Fin 64, Checked (49 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block50 : ∀ i : Fin 64, Checked (50 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block51 : ∀ i : Fin 64, Checked (51 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block52 : ∀ i : Fin 64, Checked (52 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block53 : ∀ i : Fin 64, Checked (53 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block54 : ∀ i : Fin 64, Checked (54 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block55 : ∀ i : Fin 64, Checked (55 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block56 : ∀ i : Fin 64, Checked (56 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block57 : ∀ i : Fin 64, Checked (57 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block58 : ∀ i : Fin 64, Checked (58 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block59 : ∀ i : Fin 64, Checked (59 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block60 : ∀ i : Fin 64, Checked (60 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block61 : ∀ i : Fin 64, Checked (61 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block62 : ∀ i : Fin 64, Checked (62 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block63 : ∀ i : Fin 64, Checked (63 * 64 + (i : ℕ)) := by
  decide

set_option maxRecDepth 8192 in
private theorem certified : ∀ (j : Fin 64) (i : Fin 64),
    Checked ((j : ℕ) * 64 + (i : ℕ)) :=
  (Fin.cases block0 (Fin.cases block1 (Fin.cases block2 (Fin.cases block3 (Fin.cases block4 (Fin.cases block5 (Fin.cases block6 (Fin.cases block7 (Fin.cases block8 (Fin.cases block9 (Fin.cases block10 (Fin.cases block11 (Fin.cases block12 (Fin.cases block13 (Fin.cases block14 (Fin.cases block15 (Fin.cases block16 (Fin.cases block17 (Fin.cases block18 (Fin.cases block19 (Fin.cases block20 (Fin.cases block21 (Fin.cases block22 (Fin.cases block23 (Fin.cases block24 (Fin.cases block25 (Fin.cases block26 (Fin.cases block27 (Fin.cases block28 (Fin.cases block29 (Fin.cases block30 (Fin.cases block31 (Fin.cases block32 (Fin.cases block33 (Fin.cases block34 (Fin.cases block35 (Fin.cases block36 (Fin.cases block37 (Fin.cases block38 (Fin.cases block39 (Fin.cases block40 (Fin.cases block41 (Fin.cases block42 (Fin.cases block43 (Fin.cases block44 (Fin.cases block45 (Fin.cases block46 (Fin.cases block47 (Fin.cases block48 (Fin.cases block49 (Fin.cases block50 (Fin.cases block51 (Fin.cases block52 (Fin.cases block53 (Fin.cases block54 (Fin.cases block55 (Fin.cases block56 (Fin.cases block57 (Fin.cases block58 (Fin.cases block59 (Fin.cases block60 (Fin.cases block61 (Fin.cases block62 (Fin.cases block63 (fun b => Fin.elim0 b)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem atMostFourThrough4095 (n : ℕ) (h₂ : 2 ≤ n) (hn : n ≤ 4095) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  have hquot : n / 64 < 64 := by omega
  have hrem : n % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdecomp : n / 64 * 64 + n % 64 = n := by omega
  have hc := certified ⟨n / 64, hquot⟩ ⟨n % 64, hrem⟩
  change Checked (n / 64 * 64 + n % 64) at hc
  rw [hdecomp] at hc
  exact ⟨representation n, hc h₂⟩

end GoldbachFourFinite

#print axioms GoldbachFourFinite.atMostFourThrough4095
