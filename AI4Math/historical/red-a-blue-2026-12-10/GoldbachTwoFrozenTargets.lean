import RoughFifthSwitchCore

namespace GoldbachTwoFrozenTargets

/-- 官方题号 `L-goldbach-red-a-rough-fifth-three-factor-after-first-band` 的命题。 -/
def RedARoughFifthThreeFactorAfterFirstBand : Prop := by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let D := fun m : ℕ =>
      ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let P := (Finset.Icc 2 N).filter Nat.Prime
      let B := (P.product (P.product P)).filter (fun i =>
        let u := i.1
        let v := i.2.1
        let w := i.2.2
        let a := u*v
        u < v ∧ v < w ∧ N^10001 < u^50000 ∧ u^4 ≤ N ∧
          N^5 < a^12 ∧ a^2 ≤ N ∧ a.Coprime N ∧ N < 3*a*w ∧ 3*a*w < 2*N)
      let C := (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
      1 < N-p ∧ N < (N-p).minFac^5)
      (∑ i ∈ B,
        let a := i.1*i.2.1
        let p := N-a*i.2.2
        (if p.Prime then (1 : ℝ) else 0) - 2*C₂*D (a*N)/Real.log p)
          ≤ ε*(C.card : ℝ)

/-- 官方题号 `L-goldbach-blue-rough-fifth-small-product-switch` 的命题。 -/
def BlueRoughFifthSmallProductSwitch : Prop := by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let D := fun m : ℕ =>
      ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let P := (Finset.Icc 2 N).filter Nat.Prime
      let B := (P.product (P.product P)).filter (fun i =>
        let u := i.1
        let v := i.2.1
        let w := i.2.2
        let a := u*v
        u < v ∧ v < w ∧ N < u^5 ∧ u^4 ≤ N ∧
          a^12 ≤ N^5 ∧ a.Coprime N ∧ N < 3*a*w ∧ 3*a*w < 2*N)
      let C := (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
      1 < N-p ∧ N < (N-p).minFac^5)
      (∑ i ∈ B,
        let a := i.1*i.2.1
        let p := N-a*i.2.2
        (if p.Prime then (1 : ℝ) else 0) - 2*C₂*D (a*N)/Real.log p)
          ≤ ε*(C.card : ℝ)

end GoldbachTwoFrozenTargets
