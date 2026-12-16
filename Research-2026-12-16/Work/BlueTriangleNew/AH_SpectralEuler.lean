import Mathlib

/- Finite geometry of AH_ArithmeticDual.Euler.md §4 (indices 0,1,2,3).
   No Euler asymptotic, stationary phase, or AH assertion is assumed or proved. -/
namespace AH_SpectralEuler
noncomputable section
abbrev I := Fin 4
abbrev Point := (I → ℝ) × (I → ℝ)
abbrev Ray := I × I

def σ (i : I) : ℝ := if i.val < 2 then -1 else 1

def move (z : Point) (r : Ray) (t : ℝ) : Point :=
  (fun i => z.1 i + if i = r.1 then t else 0,
   fun j => z.2 j + if j = r.2 then t else 0)

def g₁ (a l : ℝ) (z : Point) : ℝ :=
  a + z.1 0 + z.1 1 - z.2 2 - z.2 3 + 2*(l-1)
def g₂ (b l : ℝ) (z : Point) : ℝ :=
  b + z.2 0 + z.2 1 - z.1 2 - z.1 3 + 2*(l-1)

theorem shift (a b l : ℝ) (z : Point) (r : Ray) (t : ℝ) :
    g₁ a l (move z r t) = g₁ a l z - (σ r.1 + σ r.2)*t/2 ∧
    g₂ b l (move z r t) = g₂ b l z - (σ r.1 + σ r.2)*t/2 := by
  rcases r with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> constructor <;>
    norm_num [g₁, g₂, move, σ] <;> ring

theorem tangent (a b l : ℝ) (z : Point) (r : Ray) (t : ℝ)
    (hr : σ r.1 * σ r.2 = -1) :
    g₁ a l (move z r t) = g₁ a l z ∧ g₂ b l (move z r t) = g₂ b l z := by
  have h : σ r.1 + σ r.2 = 0 := by
    unfold σ at *
    split_ifs at * <;> norm_num at *
  simpa [h] using shift a b l z r t

def diff : List (Ray × ℝ) → (Point → ℝ) → Point → ℝ
  | [], F, z => F z
  | (r,t)::rs, F, z => diff rs F (move z r t) - diff rs F z

/-- All iterated finite differences tangent to the two masks leave them untouched. -/
theorem masks_out (a b l : ℝ) (D₁ D₂ : ℝ → ℝ) (F : Point → ℝ)
    (rs : List (Ray × ℝ)) (h : ∀ e ∈ rs, σ e.1.1 * σ e.1.2 = -1) (z : Point) :
    diff rs (fun w => D₁ (g₁ a l w) * D₂ (g₂ b l w) * F w) z =
      D₁ (g₁ a l z) * D₂ (g₂ b l z) * diff rs F z := by
  induction rs generalizing z with
  | nil => rfl
  | cons e rs ih =>
    rcases e with ⟨r,t⟩
    have ht : ∀ e ∈ rs, σ e.1.1 * σ e.1.2 = -1 :=
      fun e he => h e (List.mem_cons_of_mem _ he)
    obtain ⟨h₁,h₂⟩ := tangent a b l z r t (h (r,t) (by simp))
    simp only [diff, ih ht, h₁, h₂, mul_sub]

/-- Any two surviving points on one same-sign ray are at most 2δ apart. -/
theorem slice_diameter (a l δ t u : ℝ) (z : Point) (r : Ray)
    (hr : σ r.1 * σ r.2 = 1)
    (ht : |g₁ a l (move z r t)| ≤ δ)
    (hu : |g₁ a l (move z r u)| ≤ δ) : |t-u| ≤ 2*δ := by
  rw [(shift a 0 l z r t).1, abs_le] at ht
  rw [(shift a 0 l z r u).1, abs_le] at hu
  have hs : σ r.1 + σ r.2 = 2 ∨ σ r.1 + σ r.2 = -2 := by
    unfold σ at *
    split_ifs at * <;> norm_num at *
  rcases hs with h | h <;> rw [h] at ht hu <;> rw [abs_le] <;>
    constructor <;> linarith
end
end AH_SpectralEuler

#print axioms AH_SpectralEuler.shift
#print axioms AH_SpectralEuler.tangent
#print axioms AH_SpectralEuler.masks_out
#print axioms AH_SpectralEuler.slice_diameter

