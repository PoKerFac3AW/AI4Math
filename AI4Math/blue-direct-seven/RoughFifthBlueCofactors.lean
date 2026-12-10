import RoughFifthLongProgression

open Finset

namespace RoughFifthSwitch

/-- The complementary factors that can contribute to a nontrivial modulus. -/
def longPrimeCofactors (N m : ℕ) : Finset ℕ :=
  (rowIntegers N m).filter (fun k => 2 ≤ k ∧ k.Coprime N ∧ (N-m*k).Prime)

noncomputable def longCofactorWeight (N m k : ℕ) (cut : ℕ → ℕ → Prop) : ℝ :=
  ∑ uv ∈ switchPairs N cut,
    let a := uv.1*uv.2
    if a ∣ m ∧ a.Coprime ((m/a)*k) then
      Real.log (k : ℝ)/Real.log (((m/a)*k : ℕ) : ℝ) else 0

private theorem central_bounds_of_cofactor {N m k : ℕ} (hm : 0 < m) (hk : k ∈ rowIntegers N m) :
    N < 3*(m*k) ∧ 3*(m*k) < 2*N := by
  have hpos : 0 < 3*m := by positivity
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have hl' := (Nat.div_lt_iff_lt_mul hpos).mp (show N/(3*m) < k from hl)
  have hu' := (Nat.le_div_iff_mul_le hpos).mp hu
  rw [Nat.mul_comm k (3*m),Nat.mul_assoc] at hl' hu'
  omega

theorem longModulusMass_eq_primeCofactors {N m : ℕ} (hm : 1 < m) (cut : ℕ → ℕ → Prop) :
    longModulusMass N cut m = ∑ k ∈ longPrimeCofactors N m, longCofactorWeight N m k cut := by
  rw [longModulusMass_eq_progression N m cut (by omega),longPrimeCofactors,sum_filter]
  apply sum_congr rfl
  intro k hk
  have hk0 : 0 < k := (Nat.zero_lt_succ _).trans_le (mem_Icc.mp hk).1
  by_cases hk1 : k = 1
  · simp [hk1]
  have hk2 : 2 ≤ k := by omega
  by_cases hp : (N-m*k).Prime
  · obtain ⟨hlo,hhi⟩ := central_bounds_of_cofactor (by omega) hk
    have hco := (Nat.coprime_mul_iff_left.mp
      (composite_reflection_coprime hlo hhi (Nat.not_prime_mul (by omega) hk1) hp)).2
    simp [primeIndicator,hp,hk2,hco,longCofactorWeight]
  · simp [primeIndicator,hp]

private theorem odd_cofactor {N m k : ℕ} (hEven : Even N) (hk : k ∈ longPrimeCofactors N m) :
    ¬2 ∣ k := by
  obtain ⟨t,ht⟩ := hEven
  intro hd
  exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hd (by omega : 2 ∣ N))
    (mem_filter.mp hk).2.2.1

/-- If all possible prime cofactors start at s, the entire top interval vanishes. -/
theorem longModulusMass_zero_of_cofactor_floor {N m s : ℕ} (hm : 1 < m)
    (hmin : ∀ k : ℕ, 2 ≤ k → k.Coprime N → s ≤ k) (hsize : 2*N ≤ 3*m*s)
    (cut : ℕ → ℕ → Prop) : longModulusMass N cut m = 0 := by
  rw [longModulusMass_eq_primeCofactors hm]
  apply sum_eq_zero
  intro k hk
  obtain ⟨hr,hk2,hco,_⟩ := mem_filter.mp hk
  have hhi := (central_bounds_of_cofactor (by omega) hr).2
  rw [← Nat.mul_assoc] at hhi
  exact False.elim ((not_lt_of_ge (hsize.trans (Nat.mul_le_mul_left _ (hmin k hk2 hco)))) hhi)

/-- Within the top band of an even input, the only possible complementary factor is 3. -/
theorem longModulusMass_top_three {N m : ℕ} (hm : 1 < m) (hEven : Even N)
    (hband : 2*N ≤ 15*m) (cut : ℕ → ℕ → Prop) :
    longModulusMass N cut m = if 3 ∈ longPrimeCofactors N m then longCofactorWeight N m 3 cut else 0 := by
  rw [longModulusMass_eq_primeCofactors hm]
  have onlyThree (k : ℕ) (hk : k ∈ longPrimeCofactors N m) : k = 3 := by
    obtain ⟨hr,hk2,_⟩ := mem_filter.mp hk
    have hi := (central_bounds_of_cofactor (by omega) hr).2
    have hsmall : k < 5 := by
      by_contra! hn
      have hz := Nat.mul_le_mul_left m hn
      omega
    have hodd := odd_cofactor hEven hk
    omega
  by_cases h : 3 ∈ longPrimeCofactors N m
  · rw [ite_eq_left h,sum_eq_single 3]
    · intro k hk hne
      exact False.elim (hne (onlyThree k hk))
    · exact fun hn => False.elim (hn h)
  · rw [ite_eq_right h]
    exact sum_eq_zero (fun k hk => False.elim (h (onlyThree k hk ▸ hk)))

theorem longModulusMass_even_upper_zero {N m : ℕ} (hm : 1 < m) (hEven : Even N)
    (hsize : 2*N ≤ 9*m) (cut : ℕ → ℕ → Prop) : longModulusMass N cut m = 0 := by
  apply longModulusMass_zero_of_cofactor_floor (s := 3) hm _ (by omega) cut
  intro k hk hco
  obtain ⟨t,ht⟩ := hEven
  have hn : ¬2 ∣ k := fun hd => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hd
    (by omega : 2 ∣ N) hco
  omega

/-- For a Blue modulus above the square root and at most N^(3/5), its
remaining factor d lies strictly between N^(1/12) and the first of the two large primes. -/
theorem blue_superHalf_factor_range {N u v d : ℕ} (hcut : blueCut N u (u*v)) (huv : u < v)
    (hlo : N < ((u*v)*d)^2) (hhi : ((u*v)*d)^5 ≤ N^3) :
    N < d^12 ∧ d^5 < N ∧ d < u := by
  have hprod : 0 < u*v*d := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hlo)
  have hN : 0 < N := Nat.pos_of_ne_zero (fun hz => by
    have h := (pow_pos hprod 5).trans_le hhi
    simp [hz] at h)
  have hu := hcut.1
  have hv := hu.trans (Nat.pow_lt_pow_left huv (by decide : 5 ≠ 0))
  have ha : N^2 < (u*v)^5 := by
    rw [mul_pow,pow_two]
    exact Nat.mul_lt_mul_of_lt_of_le hu hv.le (by omega)
  have hlow : N < d^12 := by
    by_contra! hd
    have h := Nat.mul_le_mul hcut.2.2 hd
    have h' := Nat.pow_lt_pow_left hlo (by decide : 6 ≠ 0)
    rw [← pow_mul,show 2*6 = 12 by decide,mul_pow] at h'
    rw [show N^5*N = N^6 by ring] at h
    omega
  have hupper : d^5 < N := by
    by_contra! hd
    have h := Nat.mul_lt_mul_of_lt_of_le ha hd (hN.trans_le hd)
    rw [show N^2*N = N^3 by ring,← mul_pow] at h
    omega
  exact ⟨hlow,hupper,by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h 5)) (hupper.trans hu)⟩

#print axioms longModulusMass_eq_primeCofactors
#print axioms longModulusMass_top_three
#print axioms longModulusMass_even_upper_zero
#print axioms blue_superHalf_factor_range

end RoughFifthSwitch
