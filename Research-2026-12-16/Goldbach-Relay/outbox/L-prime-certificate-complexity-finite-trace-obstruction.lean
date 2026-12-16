import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

private lemma exists_crt_data :
    ∀ T : Finset ℤ, (∀ t ∈ T, Even t) →
      ∃ q a : ℕ, Odd q ∧ 0 < q ∧ a.Coprime q ∧
        ∀ t ∈ T, ∃ d : ℕ, d.Prime ∧ 2 < d ∧ d ∣ q ∧ (d : ℤ) ∣ (a : ℤ) + 1 - t := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, 1, odd_one, one_pos, Nat.coprime_one_left 1, fun _ ht => (Finset.notMem_empty _ ht).elim⟩
  | @insert t₀ T' ht₀ ih =>
    intro hT
    obtain ⟨q', a', hq'_odd, hq'_pos, ha'_cop, hT'⟩ := ih (fun t ht => hT t (Finset.mem_insert_of_mem ht))
    have ht₀_even : Even t₀ := hT t₀ (Finset.mem_insert_self t₀ T')
    obtain ⟨d₀, hd₀_ge, hd₀_prime⟩ := Nat.exists_infinite_primes (max (max q' 2) (t₀ - 1).natAbs + 1)
    have hq'_lt : q' < d₀ := by omega
    have h2_lt : 2 < d₀ := by omega
    have habs_lt : (t₀ - 1).natAbs < d₀ := by omega
    have hd₀_odd : Odd d₀ := hd₀_prime.odd_of_ne_two (by omega)
    have hcop_qd : q'.Coprime d₀ := by
      rw [Nat.coprime_comm, hd₀_prime.coprime_iff_not_dvd]
      intro hdvd
      have := Nat.le_of_dvd hq'_pos hdvd
      omega
    have ht₀_ne : t₀ - 1 ≠ 0 := by
      rcases ht₀_even with ⟨k, hk⟩
      omega
    have hd₀_not_dvd : ¬ ((d₀ : ℤ) ∣ t₀ - 1) := by
      intro hdvd
      have h1 : d₀ ∣ (t₀ - 1).natAbs := Int.natCast_dvd.mp hdvd
      have h2 : 0 < (t₀ - 1).natAbs := Int.natAbs_pos.mpr ht₀_ne
      have h3 : d₀ ≤ (t₀ - 1).natAbs := Nat.le_of_dvd h2 h1
      omega
    have hd₀_pos_int : (0 : ℤ) < (d₀ : ℤ) := by omega
    let r : ℕ := ((t₀ - 1) % (d₀ : ℤ)).toNat
    have hr_nonneg : 0 ≤ (t₀ - 1) % (d₀ : ℤ) := Int.emod_nonneg _ (by omega)
    have hr_cast : (r : ℤ) = (t₀ - 1) % (d₀ : ℤ) := Int.toNat_of_nonneg hr_nonneg
    have hr_lt : r < d₀ := by
      have hlt : (t₀ - 1) % (d₀ : ℤ) < (d₀ : ℤ) := Int.emod_lt_of_pos _ hd₀_pos_int
      omega
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      apply hd₀_not_dvd
      rw [Int.dvd_iff_emod_eq_zero]
      omega
    have hr_cop : r.Coprime d₀ := by
      rw [Nat.coprime_comm, hd₀_prime.coprime_iff_not_dvd]
      intro hdvd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr_ne0) hdvd
      omega
    let cr := Nat.chineseRemainder hcop_qd a' r
    let a : ℕ := cr.val
    have ha_q' : a ≡ a' [MOD q'] := cr.property.1
    have ha_d₀ : a ≡ r [MOD d₀] := cr.property.2
    have ha_cop_q' : a.Coprime q' := by
      rw [Nat.coprime_iff_gcd_eq_one, ha_q'.gcd_eq]
      exact ha'_cop
    have ha_cop_d₀ : a.Coprime d₀ := by
      rw [Nat.coprime_iff_gcd_eq_one, ha_d₀.gcd_eq]
      exact hr_cop
    refine ⟨q' * d₀, a, hq'_odd.mul hd₀_odd, Nat.mul_pos hq'_pos (by omega), ha_cop_q'.mul_right ha_cop_d₀, ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · refine ⟨d₀, hd₀_prime, h2_lt, dvd_mul_left d₀ q', ?_⟩
      have hmod1 : (a : ℤ) ≡ (r : ℤ) [ZMOD (d₀ : ℤ)] := Int.natCast_modEq_iff.mpr ha_d₀
      have hmod2 : (r : ℤ) ≡ t - 1 [ZMOD (d₀ : ℤ)] := by
        rw [hr_cast]
        exact Int.mod_modEq (t - 1) (d₀ : ℤ)
      have hmod3 : (a : ℤ) ≡ t - 1 [ZMOD (d₀ : ℤ)] := hmod1.trans hmod2
      have hdvd : (d₀ : ℤ) ∣ (a : ℤ) - (t - 1) := Int.modEq_iff_dvd.mp hmod3.symm
      convert hdvd using 1
      ring
    · obtain ⟨d, hd_p, hd_2, hd_q', hd_dvd⟩ := hT' t ht'
      refine ⟨d, hd_p, hd_2, dvd_mul_of_dvd_left hd_q' d₀, ?_⟩
      have ha_d : a ≡ a' [MOD d] := ha_q'.of_dvd hd_q'
      have hmod : (a : ℤ) ≡ (a' : ℤ) [ZMOD (d : ℤ)] := Int.natCast_modEq_iff.mpr ha_d
      have hdvd_aa' : (d : ℤ) ∣ (a : ℤ) - (a' : ℤ) := Int.modEq_iff_dvd.mp hmod.symm
      have hsum : (d : ℤ) ∣ ((a : ℤ) - (a' : ℤ)) + ((a' : ℤ) + 1 - t) := dvd_add hdvd_aa' hd_dvd
      convert hsum using 1
      ring

theorem Conjectures.PrimeCertificateComplexity.FiniteTraceObstruction : (by
  classical
  exact
    ∀ T : Finset ℤ, (∀ t ∈ T, Even t) → ∀ B : ℕ,
     ∃ p : ℕ, p.Prime ∧ max B 3 < p ∧ ∀ t ∈ T, t^2 ≤ 4*(p : ℤ) ∧
     ∃ d e : ℕ, 1 < d ∧ 1 < e ∧ (p : ℤ)+1-t=2*(d : ℤ)*(e : ℤ)) := by
  intro T hT B
  obtain ⟨q, a, hq_odd, hq_pos, ha_cop, hcrt⟩ := exists_crt_data T hT
  let M : ℕ := max (max B 3) (T.sup (fun t => t.natAbs ^ 2 + t.natAbs) + 4 * q + 10)
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq M hq_pos.ne' ha_cop
  refine ⟨p, hp_prime, by omega, ?_⟩
  intro t ht
  have hsup : t.natAbs ^ 2 + t.natAbs ≤ T.sup (fun s => s.natAbs ^ 2 + s.natAbs) :=
    Finset.le_sup (f := fun s : ℤ => s.natAbs ^ 2 + s.natAbs) ht
  have ht_sq : t ^ 2 ≤ 4 * (p : ℤ) := by
    have h1 : t ^ 2 = ((t.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Int.natAbs_sq]
    rw [h1]
    omega
  refine ⟨ht_sq, ?_⟩
  obtain ⟨d, hd_p, hd_2, hd_q, hd_dvd⟩ := hcrt t ht
  have hp_d : p ≡ a [MOD d] := hp_mod.of_dvd hd_q
  have hmod_d : (p : ℤ) ≡ (a : ℤ) [ZMOD (d : ℤ)] := Int.natCast_modEq_iff.mpr hp_d
  have hdvd_pa : (d : ℤ) ∣ (p : ℤ) - (a : ℤ) := Int.modEq_iff_dvd.mp hmod_d.symm
  have hdvd_d : (d : ℤ) ∣ (p : ℤ) + 1 - t := by
    have hsum := dvd_add hdvd_pa hd_dvd
    convert hsum using 1
    ring
  have hdvd_2 : (2 : ℤ) ∣ (p : ℤ) + 1 - t := by
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
    rcases hp_odd with ⟨kp, hkp⟩
    rcases hT t ht with ⟨kt, hkt⟩
    refine ⟨(kp : ℤ) + 1 - kt, ?_⟩
    omega
  have hcop_2d : IsCoprime (2 : ℤ) (d : ℤ) := by
    have hnat : Nat.Coprime 2 d := by
      rw [Nat.coprime_comm, hd_p.coprime_iff_not_dvd]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    exact_mod_cast hnat.isCoprime
  have hdvd_2d : (2 : ℤ) * (d : ℤ) ∣ (p : ℤ) + 1 - t := hcop_2d.mul_dvd hdvd_2 hdvd_d
  obtain ⟨k, hk⟩ := hdvd_2d
  have hd_le_q : d ≤ q := Nat.le_of_dvd hq_pos hd_q
  have ht_le : t ≤ (t.natAbs : ℤ) := Int.le_natAbs
  have hval_gt : 2 * (d : ℤ) * 2 ≤ (p : ℤ) + 1 - t := by
    have : t.natAbs + 4 * q + 10 ≤ M := by omega
    omega
  have hk_ge2 : 2 ≤ k := by nlinarith
  refine ⟨d, k.toNat, by omega, by omega, ?_⟩
  have hk_cast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  rw [hk_cast]
  exact hk
