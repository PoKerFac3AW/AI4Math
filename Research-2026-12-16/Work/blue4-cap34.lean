import Mathlib
theorem blue34_forced_mass : (
∀ a b c q e v S F D : ℕ, q.Prime → q < a → a < b → 0 < v → 0 < F → 0 < D →
  (a*b)^2 ≤ F → S < 2*v → 2*a*(q^4*v) < c → D*c < q*F*S → F ∣ D*q^e →
  4*D^5*q^23*v^2 < (a*b)^8 →
  ∃ k : ℕ, 5 ≤ k ∧ k ≤ e ∧ q^k = Nat.gcd F (q^e) ∧ q^k ∣ F ∧
    a*q^3 < q^k ∧ 4*(a*b)^2*q^23*v^2 < (q^k)^5
) := by
  intro a b c q e v S F D hp hqa hab hv hF hD hprod hS hc hdc hdiv hpow
  have hq := hp.pos
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  let R := Nat.gcd F (q^e)
  have hr : 0 < R := Nat.gcd_pos_of_pos_left _ hF
  have hd : F ∣ D*R := by
    dsimp [R]
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left F D) hdiv
  have hFD := Nat.le_of_dvd (Nat.mul_pos hD hr) hd
  have hlow : a*q^3 < R := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2*q*v*F)
    calc
      2*q*v*F*(a*q^3) = F*(2*a*(q^4*v)) := by ring
      _ < F*c := Nat.mul_lt_mul_of_pos_left hc hF
      _ ≤ D*R*c := Nat.mul_le_mul_right _ hFD
      _ = D*c*R := by ring
      _ < q*F*S*R := Nat.mul_lt_mul_of_pos_right hdc hr
      _ < q*F*(2*v)*R := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hS (Nat.mul_pos hq hF)) hr
      _ = 2*q*v*F*R := by ring
  have hhigh : 4*(a*b)^2*q^23*v^2 < R^5 := by
    apply Nat.lt_of_mul_lt_mul_left (a := (a*b)^8)
    calc
      (a*b)^8*(4*(a*b)^2*q^23*v^2) = 4*((a*b)^2)^5*q^23*v^2 := by ring
      _ ≤ 4*(D*R)^5*q^23*v^2 := by
        have hh := hprod.trans hFD
        gcongr
      _ = 4*D^5*q^23*v^2*R^5 := by ring
      _ < (a*b)^8*R^5 := Nat.mul_lt_mul_of_pos_right hpow (by positivity)
  obtain ⟨k,hke,hk⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right F (q^e))
  have hkr : q^k = R := hk.symm
  have h5 : 5 ≤ k := by
    by_contra! hk5
    have hl : q^k ≤ q^4 := Nat.pow_le_pow_right hq (by omega)
    have hqa' : q^4 ≤ a*q^3 := by
      rw [show q^4 = q*q^3 by ring]
      exact Nat.mul_le_mul_right _ hqa.le
    exact (not_lt_of_ge (hl.trans hqa')) (hkr ▸ hlow)
  refine ⟨k,h5,hke,hkr,?_,?_,?_⟩
  · rw [hkr]; exact Nat.gcd_dvd_left _ _
  · rw [hkr]; exact hlow
  · rw [hkr]; exact hhigh

theorem blue34_split_prime_cube : (
∀ A B q k : ℕ, q.Prime → 5 ≤ k → q^k ∣ A*B →
  q^3 ∣ A ∨ (¬q^3 ∣ A ∧ q^(k-2) ∣ B)
) := by
  intro A B q k hp hk h
  by_cases h3 : q^3 ∣ A
  · exact Or.inl h3
  refine Or.inr ⟨h3, ?_⟩
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right A (q^k))
  have hi2 : i ≤ 2 := by
    by_contra! hgt
    apply h3
    exact (pow_dvd_pow q (show 3 ≤ i by omega)).trans (he ▸ Nat.gcd_dvd_left A (q^k))
  have h0 : q^k ∣ B * Nat.gcd A (q^k) := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (by simpa [mul_comm] using h) (dvd_mul_left _ _)
  rw [he] at h0
  have h1 := h0.trans (Nat.mul_dvd_mul_left B (pow_dvd_pow q hi2))
  rw [show q^k = q^(k-2)*q^2 by rw [← pow_add, Nat.sub_add_cancel (show 2 ≤ k by omega)]] at h1
  exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos 2) h1

