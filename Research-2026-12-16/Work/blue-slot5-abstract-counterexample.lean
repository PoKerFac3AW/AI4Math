import Mathlib.Data.Int.Basic
namespace Blue188Abstract
def q (p r : ℤ × ℤ) : ℤ := (p.1-r.1)^2 + (p.1-r.1)*(p.2-r.2) + (p.2-r.2)^2
def A : List (ℤ × ℤ) := [(0,0),(1,0),(3,0)]
def B : List (ℤ × ℤ) := [(0,-1),(1,-1),(3,-1)]
def C : List (ℤ × ℤ) := [(0,-1),(2,-1),(4,-1)]
def D : List (ℤ × ℤ) := [(-1,0),(0,0),(2,0)]
theorem independent_selection_impossible :
    ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D,
      q a b = 1 ∨ q a c = 1 ∨ q a d = 1 ∨ q b c = 1 ∨ q b d = 1 ∨ q c d = 1 := by
  have h : (A.all fun a => B.all fun b => C.all fun c => D.all fun d =>
      decide (q a b = 1 ∨ q a c = 1 ∨ q a d = 1 ∨ q b c = 1 ∨ q b d = 1 ∨ q c d = 1)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h
-- No common deletion can produce these two exact survivors on their full spans.
theorem incompatible_common_deletion :
    ¬ ∃ keep : ℤ × ℤ → Prop,
      (∀ i : ℤ, 0 ≤ i → i ≤ 3 → ((i,0) ∈ A ↔ keep (i,0))) ∧
      (∀ i : ℤ, -1 ≤ i → i ≤ 2 → ((i,0) ∈ D ↔ keep (i,0))) := by
  rintro ⟨keep,hA,hD⟩
  have ha := (hA 1 (by decide) (by decide)).mp (by decide)
  exact (show ((1,0) : ℤ × ℤ) ∉ D by decide) ((hD 1 (by decide) (by decide)).mpr ha)
#print axioms independent_selection_impossible
#print axioms incompatible_common_deletion
end Blue188Abstract