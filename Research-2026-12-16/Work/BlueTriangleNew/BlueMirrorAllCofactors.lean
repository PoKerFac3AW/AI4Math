import Mathlib

namespace BlueMirrorAllCofactors

/-- The shortest prefix attaining the threshold overshoots by at most ε. -/
theorem short_prefix (l : List ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (hs : ∀ x ∈ l, x ≤ ε) (a : ℝ) (ha : 0 ≤ a) (ht : a ≤ l.sum) :
    ∃ r s : List ℝ, l = r ++ s ∧ a ≤ r.sum ∧ r.sum ≤ a + ε ∧
      (∀ i : ℕ, i < r.length → (r.take i).sum < a) := by
  induction l generalizing a with
  | nil =>
    simp at ht
    exact ⟨[], [], rfl, by simpa, by simpa using add_nonneg ha he, by simp⟩
  | cons x l ih =>
    rw [List.sum_cons] at ht
    by_cases hz : a = 0
    · exact ⟨[], x :: l, rfl, by simp [hz], by simp [hz, he], by simp⟩
    have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    by_cases hx : a ≤ x
    · have hxe : x ≤ ε := hs x (by simp)
      refine ⟨[x], l, rfl, by simpa, ?_, ?_⟩
      · simp only [List.sum_cons,List.sum_nil,add_zero]
        linarith
      · intro i hi
        simp at hi
        simp [hi,hap]
    · obtain ⟨r, s, hr, h1, h2, hm⟩ :=
        ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)) (a-x)
          (by linarith) (by linarith)
      refine ⟨x :: r, s, by simp [hr], ?_, ?_, ?_⟩
      · rw [List.sum_cons]; linarith
      · rw [List.sum_cons]; linarith
      · intro i hi
        cases i with
        | zero => simpa using hap
        | succ n =>
          have hh := hm n (by simpa using hi)
          rw [List.take_succ_cons,List.sum_cons]
          linarith

/-- R is the lower-endpoint total of the selected bins. Lost large
    primes cost d, lost small ones cost f-d, and R' survives. -/
theorem after_removal (l : List ℝ) (ε b c R R' f d v₀ : ℝ)
    (he : 0 ≤ ε) (hs : ∀ x ∈ l, 0 ≤ x ∧ x ≤ ε)
    (hf : 0 ≤ f) (hR : R ≤ c) (hRc : R' ≤ R) (hbc : b ≤ c)
    (hlost : R - R' ≤ d) (hcut : b ≤ R + l.sum + (f-d))
    (hv : R' ≤ v₀) (hv' : v₀ ≤ R' + ε) :
    ∃ r s : List ℝ, l = r ++ s ∧ b - f ≤ v₀ + r.sum ∧
      v₀ + r.sum ≤ c + 2*ε ∧
      (∀ i : ℕ, i < r.length → (r.take i).sum < max 0 (b-f-R')) := by
  have hn : 0 ≤ l.sum := List.sum_nonneg (fun x hx => (hs x hx).1)
  obtain ⟨r, s, hr, h1, h2, hm⟩ := short_prefix l ε he
    (fun x hx => (hs x hx).2) (max 0 (b-f-R')) (le_max_left _ _)
    (max_le hn (by linarith))
  refine ⟨r, s, hr, ?_, ?_, hm⟩
  · have := le_trans (le_max_right (0:ℝ) (b-f-R')) h1
    linarith
  · rcases le_total 0 (b-f-R') with h | h
    · rw [max_eq_right h] at h2; linarith
    · rw [max_eq_left h] at h2; linarith

theorem margins (θ η f v : ℝ) (hθ : 4/7 ≤ θ) (hθ' : θ < 3/5)
    (he : 0 < η)
    (hv : 2*θ-1+η-f ≤ v) (hv' : v ≤ 2-3*θ-η+2*(η/10)) :
    2*v < θ ∧ 2*θ-f-v < 1 ∧ 3*θ+v < 2 ∧ 4*θ-1+v < 2 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

#print axioms short_prefix
#print axioms after_removal
#print axioms margins
end BlueMirrorAllCofactors