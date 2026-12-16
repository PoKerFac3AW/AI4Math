import Mathlib

/-!
Task ID: L-erdos-p411
Node ID: p411_p37_q1307_r10 (6-way decomposition glue)
Splits `r ∈ [298800, 461611]` (deduced from the frozen inequality `22 * r ≤ 10155458` at `p = 37, q = 1307`)
into 6 equal ~27,135-integer slices `r10a`..`r10f`.
-/

section
namespace ProofMesh.Node_p411_p37_q1307_r10

def Subgoal_r10a : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 325935) →
      (298800 ≤ r) →
      (q = 1307) →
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
def Subgoal_r10b : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 353071) →
      (325936 ≤ r) →
      (q = 1307) →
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
def Subgoal_r10c : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 380207) →
      (353072 ≤ r) →
      (q = 1307) →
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
def Subgoal_r10d : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 407343) →
      (380208 ≤ r) →
      (q = 1307) →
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
def Subgoal_r10e : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 434479) →
      (407344 ≤ r) →
      (q = 1307) →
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
def Subgoal_r10f : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 461611) →
      (434480 ≤ r) →
      (q = 1307) →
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

theorem goal_of_split6
    (ha : Subgoal_r10a)
    (hb : Subgoal_r10b)
    (hc : Subgoal_r10c)
    (hd : Subgoal_r10d)
    (he : Subgoal_r10e)
    (hf : Subgoal_r10f) :
  ∀ p q r : ℕ,
      (298800 ≤ r) →
      (240204 ≤ r) →
      (q = 1307) →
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
  intro p q r hr298800 hr240204 hq hq_lt hp hp_mem hnot1297 hpq hqr hq_le hr_le
    hq_ge hr_ge h1 h2 h3
  have hr_upper : r ≤ 461611 := by
    subst hp; subst hq; omega
  by_cases hA : r ≤ 325935
  · exact ha p q r hA hr298800 hq hq_lt hp hp_mem hnot1297 hpq hqr hq_le hr_le hq_ge hr_ge h1 h2 h3
  · by_cases hB : r ≤ 353071
    · exact hb p q r hB (by omega) hq hq_lt hp hp_mem hnot1297 hpq hqr hq_le hr_le hq_ge hr_ge h1 h2 h3
    · by_cases hC : r ≤ 380207
      · exact hc p q r hC (by omega) hq hq_lt hp hp_mem hnot1297 hpq hqr hq_le hr_le hq_ge hr_ge h1 h2 h3
      · by_cases hD : r ≤ 407343
        · exact hd p q r hD (by omega) hq hq_lt hp hp_mem hnot1297 hpq hqr hq_le hr_le hq_ge hr_ge h1 h2 h3
        · by_cases hE : r ≤ 434479
          · exact he p q r hE (by omega) hq hq_lt hp hp_mem hnot1297 hpq hqr hq_le hr_le hq_ge hr_ge h1 h2 h3
          · exact hf p q r hr_upper (by omega) hq hq_lt hp hp_mem hnot1297 hpq hqr hq_le hr_le hq_ge hr_ge h1 h2 h3

end ProofMesh.Node_p411_p37_q1307_r10
end
