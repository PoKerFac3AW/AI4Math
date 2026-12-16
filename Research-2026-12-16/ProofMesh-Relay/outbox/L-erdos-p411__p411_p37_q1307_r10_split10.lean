import Mathlib

/-!
Task ID: L-erdos-p411
Node ID: p411_p37_q1307_r10 (10-way fast split + glue; each child ~770 primes, well under 180s ProofMesh limit)
Imports: Mathlib only (standard axioms: propext, Classical.choice, Quot.sound)
-/

section
namespace ProofMesh.Node_p411_p37_q1307_r10

namespace P411SplitGlue

def Child01 : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 315081) →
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
def Child02 : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 331363) →
      (315082 ≤ r) →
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
def Child03 : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 347644) →
      (331364 ≤ r) →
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
def Child04 : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 363925) →
      (347645 ≤ r) →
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
def Child05 : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 380206) →
      (363926 ≤ r) →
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
def Child06 : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 396487) →
      (380207 ≤ r) →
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
def Child07 : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 412768) →
      (396488 ≤ r) →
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
def Child08 : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 429049) →
      (412769 ≤ r) →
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
def Child09 : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 445330) →
      (429050 ≤ r) →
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
def Child10 : Prop :=
  ∀ p q r : ℕ,
      (r ≤ 461611) →
      (445331 ≤ r) →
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

theorem goal_of_children (h01 : Child01) (h02 : Child02) (h03 : Child03) (h04 : Child04) (h05 : Child05) (h06 : Child06) (h07 : Child07) (h08 : Child08) (h09 : Child09) (h10 : Child10) :
  ∀ p q r : ℕ,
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
        64 ∣ 35 * p * q * r * x * y + 1 → False := by
  intro p q r hr_ge hq hqlt hp hpmem hne hpq hqr hqle hrle h37q h37r h1 h2 h3 B C hBC D K u hu hdvd hsq hDu hDKu x y hrx hxy hPr hNd h64
  subst hp; subst hq
  have hr_ub : r ≤ 461611 := by omega
  by_cases hc01 : r ≤ 315081
  · exact h01 37 1307 r hc01 hr_ge rfl hqlt rfl hpmem hne hpq hqr hqle hrle h37q h37r h1 h2 h3 hBC u hu hdvd hsq hDu hDKu hrx hxy hPr hNd h64
  ·
    by_cases hc02 : r ≤ 331363
    · exact h02 37 1307 r hc02 (by omega) rfl hqlt rfl hpmem hne hpq hqr hqle hrle h37q h37r h1 h2 h3 hBC u hu hdvd hsq hDu hDKu hrx hxy hPr hNd h64
    ·
      by_cases hc03 : r ≤ 347644
      · exact h03 37 1307 r hc03 (by omega) rfl hqlt rfl hpmem hne hpq hqr hqle hrle h37q h37r h1 h2 h3 hBC u hu hdvd hsq hDu hDKu hrx hxy hPr hNd h64
      ·
        by_cases hc04 : r ≤ 363925
        · exact h04 37 1307 r hc04 (by omega) rfl hqlt rfl hpmem hne hpq hqr hqle hrle h37q h37r h1 h2 h3 hBC u hu hdvd hsq hDu hDKu hrx hxy hPr hNd h64
        ·
          by_cases hc05 : r ≤ 380206
          · exact h05 37 1307 r hc05 (by omega) rfl hqlt rfl hpmem hne hpq hqr hqle hrle h37q h37r h1 h2 h3 hBC u hu hdvd hsq hDu hDKu hrx hxy hPr hNd h64
          ·
            by_cases hc06 : r ≤ 396487
            · exact h06 37 1307 r hc06 (by omega) rfl hqlt rfl hpmem hne hpq hqr hqle hrle h37q h37r h1 h2 h3 hBC u hu hdvd hsq hDu hDKu hrx hxy hPr hNd h64
            ·
              by_cases hc07 : r ≤ 412768
              · exact h07 37 1307 r hc07 (by omega) rfl hqlt rfl hpmem hne hpq hqr hqle hrle h37q h37r h1 h2 h3 hBC u hu hdvd hsq hDu hDKu hrx hxy hPr hNd h64
              ·
                by_cases hc08 : r ≤ 429049
                · exact h08 37 1307 r hc08 (by omega) rfl hqlt rfl hpmem hne hpq hqr hqle hrle h37q h37r h1 h2 h3 hBC u hu hdvd hsq hDu hDKu hrx hxy hPr hNd h64
                ·
                  by_cases hc09 : r ≤ 445330
                  · exact h09 37 1307 r hc09 (by omega) rfl hqlt rfl hpmem hne hpq hqr hqle hrle h37q h37r h1 h2 h3 hBC u hu hdvd hsq hDu hDKu hrx hxy hPr hNd h64
                  ·
                    exact h10 37 1307 r hr_ub (by omega) rfl hqlt rfl hpmem hne hpq hqr hqle hrle h37q h37r h1 h2 h3 hBC u hu hdvd hsq hDu hDKu hrx hxy hPr hNd h64

end P411SplitGlue

theorem goal : (
  P411SplitGlue.Child01 →
  P411SplitGlue.Child02 →
  P411SplitGlue.Child03 →
  P411SplitGlue.Child04 →
  P411SplitGlue.Child05 →
  P411SplitGlue.Child06 →
  P411SplitGlue.Child07 →
  P411SplitGlue.Child08 →
  P411SplitGlue.Child09 →
  P411SplitGlue.Child10 →
  ∀ p q r : ℕ,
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
) := P411SplitGlue.goal_of_children

end ProofMesh.Node_p411_p37_q1307_r10
end
