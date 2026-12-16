import Mathlib

/-!
Task ID: L-erdos-p411
Node ID: p411_p37_q1319 (5-way split + glue; all 5 child proofs are pre-generated in `outbox/`)
Imports: Mathlib only (standard axioms: propext, Classical.choice, Quot.sound; NO native_decide, NO sorry)

Split plan (for ProofMesh 180s / 8 GiB budget — each child has ~1,482–1,582 surviving primes):
- `p411_p37_q1319_r1`: `74267 ≤ r ≤ 103973`  (1,582 primes) → `outbox/L-erdos-p411__p411_p37_q1319_r1.lean`
- `p411_p37_q1319_r2`: `103974 ≤ r ≤ 133680` (1,527 primes) → `outbox/L-erdos-p411__p411_p37_q1319_r2.lean`
- `p411_p37_q1319_r3`: `133681 ≤ r ≤ 163386` (1,527 primes) → `outbox/L-erdos-p411__p411_p37_q1319_r3.lean`
- `p411_p37_q1319_r4`: `163387 ≤ r ≤ 193093` (1,492 primes) → `outbox/L-erdos-p411__p411_p37_q1319_r4.lean`
- `p411_p37_q1319_r5`: `193094 ≤ r ≤ 222799` (1,482 primes) → `outbox/L-erdos-p411__p411_p37_q1319_r5.lean`
-/

section
namespace ProofMesh.Node_p411_p37_q1319

namespace P411SplitGlue

def ChildR1 : Prop :=
  ∀ p q r : ℕ,
      (74267 ≤ r) →
      (r ≤ 103973) →
      (q = 1319) →
      (q < 1400) →
      (p = 37) →
      p ∈ ({37,47,53,59,67,73,79,83,89} : Finset ℕ) →
      ¬(p = 37 ∧ q = 1297) →
      p < q → q < r → q ≤ 5185 → r ≤ 5038849 →
      (p = 37 → 1297 ≤ q) → (p = 37 → q = 1297 → 1679619 ≤ r) →
      (72 * (p - 1) - 70 * p) * q ≤ 72 * (p - 1) * 4 + 2 →
      70 * p * q < 72 * (p - 1) * (q - 1) →
      (72 * (p - 1) * (q - 1) - 70 * p * q) * r ≤ 72 * (p - 1) * (q - 1) * 3 + 2 →
      let B := 70 * p * q * r
      let C := 72 * (p - 1) * (q - 1) * (r - 1)
      B < C →
      let D := C - B
      let K := C * B + 2 * D
      ∀ u : ℕ, 0 < u → u ∣ K → u * u ≤ K →
        D ∣ u + C → D ∣ K / u + C →
        let x := (u + C) / D
        let y := (K / u + C) / D
        r < x → x < y →
        (∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), t.Prime) →
        (∀ s ∈ ({5,7,p,q,r,x,y} : Finset ℕ),
          ∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), ¬s ∣ t - 1) →
        64 ∣ 35 * p * q * r * x * y + 1 → False
def ChildR2 : Prop :=
  ∀ p q r : ℕ,
      (103974 ≤ r) →
      (r ≤ 133680) →
      (q = 1319) →
      (q < 1400) →
      (p = 37) →
      p ∈ ({37,47,53,59,67,73,79,83,89} : Finset ℕ) →
      ¬(p = 37 ∧ q = 1297) →
      p < q → q < r → q ≤ 5185 → r ≤ 5038849 →
      (p = 37 → 1297 ≤ q) → (p = 37 → q = 1297 → 1679619 ≤ r) →
      (72 * (p - 1) - 70 * p) * q ≤ 72 * (p - 1) * 4 + 2 →
      70 * p * q < 72 * (p - 1) * (q - 1) →
      (72 * (p - 1) * (q - 1) - 70 * p * q) * r ≤ 72 * (p - 1) * (q - 1) * 3 + 2 →
      let B := 70 * p * q * r
      let C := 72 * (p - 1) * (q - 1) * (r - 1)
      B < C →
      let D := C - B
      let K := C * B + 2 * D
      ∀ u : ℕ, 0 < u → u ∣ K → u * u ≤ K →
        D ∣ u + C → D ∣ K / u + C →
        let x := (u + C) / D
        let y := (K / u + C) / D
        r < x → x < y →
        (∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), t.Prime) →
        (∀ s ∈ ({5,7,p,q,r,x,y} : Finset ℕ),
          ∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), ¬s ∣ t - 1) →
        64 ∣ 35 * p * q * r * x * y + 1 → False
def ChildR3 : Prop :=
  ∀ p q r : ℕ,
      (133681 ≤ r) →
      (r ≤ 163386) →
      (q = 1319) →
      (q < 1400) →
      (p = 37) →
      p ∈ ({37,47,53,59,67,73,79,83,89} : Finset ℕ) →
      ¬(p = 37 ∧ q = 1297) →
      p < q → q < r → q ≤ 5185 → r ≤ 5038849 →
      (p = 37 → 1297 ≤ q) → (p = 37 → q = 1297 → 1679619 ≤ r) →
      (72 * (p - 1) - 70 * p) * q ≤ 72 * (p - 1) * 4 + 2 →
      70 * p * q < 72 * (p - 1) * (q - 1) →
      (72 * (p - 1) * (q - 1) - 70 * p * q) * r ≤ 72 * (p - 1) * (q - 1) * 3 + 2 →
      let B := 70 * p * q * r
      let C := 72 * (p - 1) * (q - 1) * (r - 1)
      B < C →
      let D := C - B
      let K := C * B + 2 * D
      ∀ u : ℕ, 0 < u → u ∣ K → u * u ≤ K →
        D ∣ u + C → D ∣ K / u + C →
        let x := (u + C) / D
        let y := (K / u + C) / D
        r < x → x < y →
        (∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), t.Prime) →
        (∀ s ∈ ({5,7,p,q,r,x,y} : Finset ℕ),
          ∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), ¬s ∣ t - 1) →
        64 ∣ 35 * p * q * r * x * y + 1 → False
def ChildR4 : Prop :=
  ∀ p q r : ℕ,
      (163387 ≤ r) →
      (r ≤ 193093) →
      (q = 1319) →
      (q < 1400) →
      (p = 37) →
      p ∈ ({37,47,53,59,67,73,79,83,89} : Finset ℕ) →
      ¬(p = 37 ∧ q = 1297) →
      p < q → q < r → q ≤ 5185 → r ≤ 5038849 →
      (p = 37 → 1297 ≤ q) → (p = 37 → q = 1297 → 1679619 ≤ r) →
      (72 * (p - 1) - 70 * p) * q ≤ 72 * (p - 1) * 4 + 2 →
      70 * p * q < 72 * (p - 1) * (q - 1) →
      (72 * (p - 1) * (q - 1) - 70 * p * q) * r ≤ 72 * (p - 1) * (q - 1) * 3 + 2 →
      let B := 70 * p * q * r
      let C := 72 * (p - 1) * (q - 1) * (r - 1)
      B < C →
      let D := C - B
      let K := C * B + 2 * D
      ∀ u : ℕ, 0 < u → u ∣ K → u * u ≤ K →
        D ∣ u + C → D ∣ K / u + C →
        let x := (u + C) / D
        let y := (K / u + C) / D
        r < x → x < y →
        (∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), t.Prime) →
        (∀ s ∈ ({5,7,p,q,r,x,y} : Finset ℕ),
          ∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), ¬s ∣ t - 1) →
        64 ∣ 35 * p * q * r * x * y + 1 → False
def ChildR5 : Prop :=
  ∀ p q r : ℕ,
      (193094 ≤ r) →
      (r ≤ 222799) →
      (q = 1319) →
      (q < 1400) →
      (p = 37) →
      p ∈ ({37,47,53,59,67,73,79,83,89} : Finset ℕ) →
      ¬(p = 37 ∧ q = 1297) →
      p < q → q < r → q ≤ 5185 → r ≤ 5038849 →
      (p = 37 → 1297 ≤ q) → (p = 37 → q = 1297 → 1679619 ≤ r) →
      (72 * (p - 1) - 70 * p) * q ≤ 72 * (p - 1) * 4 + 2 →
      70 * p * q < 72 * (p - 1) * (q - 1) →
      (72 * (p - 1) * (q - 1) - 70 * p * q) * r ≤ 72 * (p - 1) * (q - 1) * 3 + 2 →
      let B := 70 * p * q * r
      let C := 72 * (p - 1) * (q - 1) * (r - 1)
      B < C →
      let D := C - B
      let K := C * B + 2 * D
      ∀ u : ℕ, 0 < u → u ∣ K → u * u ≤ K →
        D ∣ u + C → D ∣ K / u + C →
        let x := (u + C) / D
        let y := (K / u + C) / D
        r < x → x < y →
        (∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), t.Prime) →
        (∀ s ∈ ({5,7,p,q,r,x,y} : Finset ℕ),
          ∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), ¬s ∣ t - 1) →
        64 ∣ 35 * p * q * r * x * y + 1 → False

theorem goal_of_split
    (h1 : ChildR1) (h2 : ChildR2) (h3 : ChildR3) (h4 : ChildR4) (h5 : ChildR5) :
    ∀ p q r : ℕ,
      (q = 1319) →
      (q < 1400) →
      (p = 37) →
      p ∈ ({37,47,53,59,67,73,79,83,89} : Finset ℕ) →
      ¬(p = 37 ∧ q = 1297) →
      p < q → q < r → q ≤ 5185 → r ≤ 5038849 →
      (p = 37 → 1297 ≤ q) → (p = 37 → q = 1297 → 1679619 ≤ r) →
      (72 * (p - 1) - 70 * p) * q ≤ 72 * (p - 1) * 4 + 2 →
      70 * p * q < 72 * (p - 1) * (q - 1) →
      (72 * (p - 1) * (q - 1) - 70 * p * q) * r ≤ 72 * (p - 1) * (q - 1) * 3 + 2 →
      let B := 70 * p * q * r
      let C := 72 * (p - 1) * (q - 1) * (r - 1)
      B < C →
      let D := C - B
      let K := C * B + 2 * D
      ∀ u : ℕ, 0 < u → u ∣ K → u * u ≤ K →
        D ∣ u + C → D ∣ K / u + C →
        let x := (u + C) / D
        let y := (K / u + C) / D
        r < x → x < y →
        (∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), t.Prime) →
        (∀ s ∈ ({5,7,p,q,r,x,y} : Finset ℕ),
          ∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), ¬s ∣ t - 1) →
        64 ∣ 35 * p * q * r * x * y + 1 → False := by
  intro p q r hq_eq hq_lt hp_eq hp_mem hnot1297 hpq_lt hqr_lt hq_le hr_le
    hq_ge hr_ge h1_ineq h2_ineq h3_ineq B C hBC
  have hr_ge' : 74267 ≤ r := by
    subst hp_eq; subst hq_eq
    dsimp only [B, C] at hBC
    omega
  have hr_le' : r ≤ 222799 := by
    subst hp_eq; subst hq_eq
    omega
  by_cases c1 : r ≤ 103973
  · exact h1 p q r hr_ge' c1 hq_eq hq_lt hp_eq hp_mem hnot1297 hpq_lt hqr_lt hq_le hr_le
      hq_ge hr_ge h1_ineq h2_ineq h3_ineq hBC
  · by_cases c2 : r ≤ 133680
    · exact h2 p q r (by omega) c2 hq_eq hq_lt hp_eq hp_mem hnot1297 hpq_lt hqr_lt hq_le hr_le
        hq_ge hr_ge h1_ineq h2_ineq h3_ineq hBC
    · by_cases c3 : r ≤ 163386
      · exact h3 p q r (by omega) c3 hq_eq hq_lt hp_eq hp_mem hnot1297 hpq_lt hqr_lt hq_le hr_le
          hq_ge hr_ge h1_ineq h2_ineq h3_ineq hBC
      · by_cases c4 : r ≤ 193093
        · exact h4 p q r (by omega) c4 hq_eq hq_lt hp_eq hp_mem hnot1297 hpq_lt hqr_lt hq_le hr_le
            hq_ge hr_ge h1_ineq h2_ineq h3_ineq hBC
        · exact h5 p q r (by omega) hr_le' hq_eq hq_lt hp_eq hp_mem hnot1297 hpq_lt hqr_lt hq_le hr_le
            hq_ge hr_ge h1_ineq h2_ineq h3_ineq hBC

end P411SplitGlue

end ProofMesh.Node_p411_p37_q1319
end
