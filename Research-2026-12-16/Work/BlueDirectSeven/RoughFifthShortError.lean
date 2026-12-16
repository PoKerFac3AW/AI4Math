import RoughFifthShortProgression
import RoughFifthShortAbel

open Finset

namespace RoughFifthSwitch

noncomputable def primePrefixError (N m t : ℕ) : ℝ :=
  (∑ p ∈ (Ioc 0 t).filter (fun p => p % m = N % m), primeLogWeight p) -
    (t : ℝ)/(m.totient : ℝ)

noncomputable def shortPrimeActual (N D : ℕ) (cut : ℕ → ℕ → Prop) : ℝ :=
  ∑ row ∈ shortDivisorRows N D cut, (ArithmeticFunction.moebius row.2 : ℝ) *
    ∑ p ∈ reflectedProgression N (switchModulus row),
      shortPrimeWeight N (row.1.1*row.1.2) row.2 p * primeLogWeight p

noncomputable def shortPrimeModel (N D : ℕ) (cut : ℕ → ℕ → Prop) : ℝ :=
  ∑ row ∈ shortDivisorRows N D cut, (ArithmeticFunction.moebius row.2 : ℝ) *
    ∑ p ∈ Ioc (centralLeft N) (centralRight N),
      shortPrimeWeight N (row.1.1*row.1.2) row.2 p / ((switchModulus row).totient : ℝ)

private theorem primePrefixError_step (N m p : ℕ) (hp : 0 < p) :
    primePrefixError N m p - primePrefixError N m (p-1) =
      (if p % m = N % m then primeLogWeight p else 0) - 1/(m.totient : ℝ) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  unfold primePrefixError
  simp only [Nat.succ_sub_one, sum_filter]
  rw [sum_Ioc_succ_top (Nat.zero_le p)]
  push_cast
  ring

private theorem short_row_sub_model (N m a d : ℕ) :
    (∑ p ∈ reflectedProgression N m, shortPrimeWeight N a d p * primeLogWeight p) -
      (∑ p ∈ Ioc (centralLeft N) (centralRight N), shortPrimeWeight N a d p / (m.totient : ℝ)) =
      ∑ p ∈ Ioc (centralLeft N) (centralRight N), shortPrimeWeight N a d p *
        (primePrefixError N m p - primePrefixError N m (p-1)) := by
  rw [reflectedProgression, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  rw [primePrefixError_step N m p ((Nat.zero_le _).trans_lt (mem_Ioc.mp hp).1)]
  by_cases he : p % m = N % m <;> simp [he, mul_sub, div_eq_mul_inv]

theorem shortDivisorRow_data {N D : ℕ} {cut : ℕ → ℕ → Prop} {row : (ℕ × ℕ) × ℕ}
    (hr : row ∈ shortDivisorRows N D cut) :
    0 < row.1.1*row.1.2 ∧ 0 < row.2 ∧ switchModulus row ≤ D := by
  classical
  obtain ⟨hprod, hD, _⟩ := mem_filter.mp hr
  obtain ⟨hp, hd⟩ := mem_product.mp hprod
  obtain ⟨hprimes, _⟩ := mem_filter.mp hp
  obtain ⟨hu, hv⟩ := mem_product.mp hprimes
  exact ⟨Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos, (mem_Icc.mp hd).1, hD⟩

/-- A summed bound on prefix remainders yields an explicit error for
the actual short divisor sum relative to its progression model. -/
theorem shortPrimeActual_error (N D : ℕ) (cut : ℕ → ℕ → Prop) (B : ℝ)
    (hN : 81 ≤ N) (hD : D^2 ≤ N)
    (hrough : ∀ u a, cut u a → N < u^5) (hB : 0 ≤ B)
    (hPrefix : ∀ t ∈ Icc (centralLeft N) (centralRight N),
      (∑ m ∈ (Icc 1 D).filter (fun m => m.Coprime N), |primePrefixError N m t|) ≤ B) :
    |shortPrimeActual N D cut - shortPrimeModel N D cut| ≤
      (4/Real.log (N : ℝ) + 36/(Real.log (N : ℝ))^2)*B := by
  classical
  let S := shortDivisorRows N D cut
  let L := centralLeft N
  let U := centralRight N
  let ℓ := Real.log (N : ℝ)
  let g := fun (s : (ℕ × ℕ) × ℕ) (p : ℕ) => shortPrimeWeight N (s.1.1*s.1.2) s.2 p
  let E := fun (s : (ℕ × ℕ) × ℕ) => primePrefixError N (switchModulus s)
  let A : ℝ := 2/ℓ
  let V : ℝ := 36/((N : ℝ)*ℓ^2)
  have hℓ : 0 < ℓ := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLU : L < U := by
    dsimp [L, U, centralLeft, centralRight]
    omega
  have hWindow {p : ℕ} (hp : p ∈ Ioc L U) :
      (N : ℝ)/3 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*(N : ℝ)/3 := by
    obtain ⟨hl, hu⟩ := central_mem_iff.mp hp
    have hl' : (N : ℝ) < 3*(p : ℝ) := by exact_mod_cast hl
    have hu' : 3*(p : ℝ) < 2*(N : ℝ) := by exact_mod_cast hu
    constructor <;> linarith only [hl', hu']
  have hG (s : (ℕ × ℕ) × ℕ) (hs : s ∈ S) (p : ℕ) (hp : p ∈ Ioc L U) :
      0 ≤ g s p ∧ g s p ≤ A := by
    obtain ⟨ha, hd, hsD⟩ := shortDivisorRow_data hs
    exact shortPrimeWeight_nonneg_le hN ha hd ((Nat.pow_le_pow_left hsD 2).trans hD)
      (hWindow hp).1 (hWindow hp).2
  have hDiff (s : (ℕ × ℕ) × ℕ) (hs : s ∈ S) (p : ℕ) (hp : p ∈ Ico (L+1) U) :
      0 ≤ g s p-g s (p+1) ∧ g s p-g s (p+1) ≤ V := by
    obtain ⟨ha, hd, hsD⟩ := shortDivisorRow_data hs
    obtain ⟨hL, hU⟩ := mem_Ico.mp hp
    have h0 : p ∈ Ioc L U := mem_Ioc.mpr ⟨by omega, hU.le⟩
    have h1 : p+1 ∈ Ioc L U := mem_Ioc.mpr ⟨by omega, hU⟩
    have h := shortPrimeWeight_difference hN ha hd ((Nat.pow_le_pow_left hsD 2).trans hD)
      (hWindow h0).1 (show (p : ℝ) ≤ ((p+1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ p) (hWindow h1).2
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one, g, V, ℓ] using h
  have hE (p : ℕ) (hp : p ∈ Icc L U) : (∑ s ∈ S, |E s p|) ≤ B := by
    have h := shortDivisorRows_abs_sum_le N D cut (fun s => |E s p|)
      (fun m => |primePrefixError N m p|) hD hrough (fun _ => abs_nonneg _)
      (fun _ _ => by rw [abs_abs])
    exact (le_abs_self _).trans (h.trans (hPrefix p hp))
  have hSplit : shortPrimeActual N D cut - shortPrimeModel N D cut =
      ∑ s ∈ S, (ArithmeticFunction.moebius s.2 : ℝ) *
        ∑ p ∈ Ioc L U, g s p*(E s p-E s (p-1)) := by
    unfold shortPrimeActual shortPrimeModel
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    rw [← mul_sub, short_row_sub_model N (switchModulus s) (s.1.1*s.1.2) s.2]
  rw [hSplit]
  calc
    _ ≤ ∑ s ∈ S, |(ArithmeticFunction.moebius s.2 : ℝ) *
        ∑ p ∈ Ioc L U, g s p*(E s p-E s (p-1))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ S, |∑ p ∈ Ioc L U, g s p*(E s p-E s (p-1))| := by
      apply sum_le_sum
      intro s _
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius s.2 : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := s.2))
      exact mul_le_of_le_one_left (abs_nonneg _) hmu
    _ ≤ (2*A+V*(U-(L+1) : ℕ))*B :=
      sum_abs_weighted_prefix_errors S L U hLU g E A V B (by dsimp [A]; positivity)
        (by dsimp [V]; positivity) hG hDiff hE
    _ ≤ _ := by
      have hUN : U ≤ N := by dsimp [U, centralRight]; omega
      have hLen : ((U-(L+1) : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Nat.sub_le U (L+1)).trans hUN
      apply mul_le_mul_of_nonneg_right _ hB
      calc
        _ ≤ 2*A+V*(N : ℝ) := by
          have hV0 : 0 ≤ V := by dsimp [V]; positivity
          gcongr
        _ = _ := by
          change 2*(2/ℓ)+36/((N : ℝ)*ℓ^2)*(N : ℝ) = 4/ℓ+36/ℓ^2
          field_simp [hN0.ne', hℓ.ne']
          ring

#print axioms shortPrimeActual_error

end RoughFifthSwitch
