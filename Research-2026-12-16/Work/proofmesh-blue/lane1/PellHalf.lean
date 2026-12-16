import Mathlib

theorem blue368_half_index : ∀ (d : ℤ) (u : Pell.Solution₁ d) (m : ℕ), ∃ z : ℤ,
    let a := u^m
    let L := a.x + (u.x-1)*z
    let R := a.x + (u.x+1)*z
    a.y = u.y*z ∧
    (u^(2*m+1)).x - 1 = (u.x-1)*R^2 ∧
    (u^(2*m+1)).x + 1 = (u.x+1)*L^2 ∧
    (u^(2*m+1)).y = u.y*L*R := by
  intro d u m
  have hd : ∀ j : ℕ, u.y ∣ (u^j).y := by
    intro j
    induction j with
    | zero => simp [Pell.Solution₁.y_one]
    | succ j ih =>
      rw [pow_succ, Pell.Solution₁.y_mul]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)
  obtain ⟨z,hz⟩ := hd m
  refine ⟨z, ?_⟩
  dsimp only
  refine ⟨hz, ?_⟩
  have hu := u.prop
  have hm := (u^m).prop
  rw [hz] at hm
  rw [pow_succ,two_mul,pow_add]
  simp only [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul,hz]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hm + (-u.x*z^2 - z^2 - 2*(u^m).x*z) * hu
  · linear_combination -hm + (-u.x*z^2 + z^2 - 2*(u^m).x*z) * hu
  · linear_combination -(u.y*z^2) * hu
