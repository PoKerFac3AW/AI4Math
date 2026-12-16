import Mathlib

open Finset
namespace BlueCoprimeParity

/-- The coefficient action of (a-V)/(1-V) with a=1/p. -/
def D (a : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  a * f n + (a-1) * ∑ i ∈ range n, f i

theorem step (a : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    D a f (n+1) = D a f n + a * f (n+1) - f n := by
  unfold D
  rw [sum_range_succ]
  ring

def mob (n : ℕ) : ℝ :=
  if n = 0 then 1 else if n = 1 then -1 else 0

theorem mob_action (a : ℝ) (n : ℕ) :
    D a mob n = mob n * (if n = 0 then a else 1) := by
  induction n with
  | zero => simp [D, mob]
  | succ n ih =>
    rw [step, ih]
    cases n <;> simp [mob]

def bare (n : ℕ) : ℝ := (-1)^n

theorem bare_action (a : ℝ) (n : ℕ) :
    D a bare n = bare n * (if Even n then a else 1) := by
  induction n with
  | zero => simp [D, bare]
  | succ n ih =>
    rw [step, ih]
    by_cases h : Even n <;> simp [Nat.even_add_one, h, bare, pow_succ]; ring

def marked (n : ℕ) : ℝ :=
  if n = 0 then 1 else 2 * (-1)^n

theorem marked_action (a : ℝ) (n : ℕ) :
    D a marked n = marked n * (if n = 0 then a else (1+a)/2) := by
  induction n with
  | zero => simp [D, marked]
  | succ n ih =>
    rw [step, ih]
    cases n <;> simp [marked, pow_succ] <;> ring

theorem completion (s : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ d ∈ s.powerset, ∏ p ∈ d, -(a p * b p)) =
      ∏ p ∈ s, (1 - a p * b p) := by
  simp_rw [sub_eq_add_neg]
  symm
  apply Finset.prod_one_add

theorem veto (s : Finset ℕ) (a b : ℕ → ℝ) {p : ℕ} (hp : p ∈ s)
    (ha : a p = 1) (hb : b p = 1) :
    (∑ d ∈ s.powerset, ∏ q ∈ d, -(a q * b q)) = 0 := by
  rw [completion]
  exact Finset.prod_eq_zero hp (by simp [ha, hb])

#print axioms mob_action
#print axioms bare_action
#print axioms marked_action
#print axioms completion
#print axioms veto
end BlueCoprimeParity
