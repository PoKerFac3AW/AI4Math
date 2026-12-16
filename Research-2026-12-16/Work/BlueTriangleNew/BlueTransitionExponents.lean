import Mathlib
namespace BlueTransition
theorem margins (a b h δ β r c : ℝ)
    (hd : 0 < δ) (hb : 5*r ≤ 4*β)
    (hc : 100*c ≤ r) (hp : 0 < c) (gap : b + 100*c ≤ 1) (hh : δ ≤ h) (hu : h ≤ 1/45-β)
    (ht' : a+b ≤ 1+r) :
    let d := a+b-1+2*c
    d < a ∧ b+c < 1 ∧
    (22/45 ≤ a → h+d+c+c < 3*(a+b)/20-b/4 ∧ h+d+c+c < a/8) ∧
    (a ≤ 22/45 → 1/4 ≤ a →
       h+c-a+2*d+2*c < 0 ∧ h+c+a-b+2*d+2*c < 0) ∧
    (a ≤ 1/4 → d+2*c < a ∧ d+2*c < b/20 ∧ d+2*c < b/2-a) := by
  dsimp
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · intro h1
    constructor <;> linarith
  · intro h1 h2
    constructor <;> linarith
  · intro h1
    exact ⟨by linarith, by linarith, by linarith⟩
theorem transfer (h u : ℝ) :
    u + min 0 (2*(h-u)) ≤ h ∧
    u/2 + min 0 (2*(h-u)) ≤ h/2 := by
  rcases le_total u h with v|v
  · rw [min_eq_left (by linarith : 0 ≤ 2*(h-u))]
    constructor <;> linarith
  · rw [min_eq_right (by linarith : 2*(h-u) ≤ 0)]
    constructor <;> linarith
end BlueTransition
#print axioms BlueTransition.transfer
#print axioms BlueTransition.margins






