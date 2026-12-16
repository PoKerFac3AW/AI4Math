import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block0 : ∀ i : Fin 64, Verified (0 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 683126113577856896556391212869938149431357703421524156282597991404301599916571539077345647476812201340971015496015672120627610943368154343330342676594688 (i : ℕ) (0 + (i : ℕ)) := by decide
  intro i
  exact witness_sound (check i)

private theorem blocks_0_1 : VerifiedBlocks 0 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block0 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1 : ∀ i : Fin 64, Verified (64 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 159382017979216066337842784652057526916962194851284863965709245179812928297454242575185430739136099438049357724335196532968256610639431569822158227309331 (i : ℕ) (64 + (i : ℕ)) := by decide
  intro i
  exact witness_sound (check i)

private theorem blocks_1_1 : VerifiedBlocks 1 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block1 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2 : ∀ i : Fin 64, Verified (128 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 158558862858958481724682937132848974906025865753249284869095369661644727434925094656959840935186380279150202582900210889946069588271686483495338933159685 (i : ℕ) (128 + (i : ℕ)) := by decide
  intro i
  exact witness_sound (check i)

private theorem blocks_2_1 : VerifiedBlocks 2 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block2 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block3 : ∀ i : Fin 64, Verified (192 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 367645095798168368333888228491915269462381905486218005547382224546343551103021094644425683471091403267021776581968496367257621796986206492118552083235589 (i : ℕ) (192 + (i : ℕ)) := by decide
  intro i
  exact witness_sound (check i)

private theorem blocks_3_1 : VerifiedBlocks 3 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block3 i

private theorem blocks_0_2 : VerifiedBlocks 0 2 :=
  joinBlocks blocks_0_1 blocks_1_1

private theorem blocks_2_2 : VerifiedBlocks 2 2 :=
  joinBlocks blocks_2_1 blocks_3_1

private theorem blocks_0_4 : VerifiedBlocks 0 4 :=
  joinBlocks blocks_0_2 blocks_2_2

private theorem certified : ∀ (j : Fin 4) (i : Fin 64),
    Verified ((j : ℕ) * 64 + (i : ℕ)) :=
  fun j i => by simpa only [Nat.zero_add] using blocks_0_4 j i

private theorem binary (half : ℕ) (h₂ : 2 ≤ half) (hmax : half < 256) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * half := by
  have hquot : half / 64 < 4 := by omega
  have hrem : half % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdecomp : half / 64 * 64 + half % 64 = half := by omega
  have hc := certified ⟨half / 64, hquot⟩ ⟨half % 64, hrem⟩
  change Verified (half / 64 * 64 + half % 64) at hc
  rw [hdecomp] at hc
  exact hc h₂

theorem atMostFourThrough511 (n : ℕ) (h₂ : 2 ≤ n) (hn : n ≤ 511) :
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

#print axioms GoldbachFourPackedFinite.atMostFourThrough511
