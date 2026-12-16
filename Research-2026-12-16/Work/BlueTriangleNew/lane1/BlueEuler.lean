import BlueCoprime
open Finset TriangleSpectrum
open scoped Classical
namespace BlueMobius
noncomputable section

lemma ss_mono (s : Finset ℕ) {M N : ℕ} (h : M ≤ N) : ssSum s M ≤ ssSum s N :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h)
    (fun i _ _ => by unfold ss; split <;> positivity)

lemma ss_euler (s : Finset ℕ) (hs : ∀ a ∈ s, a.Prime) (N : ℕ) :
    ssSum s N * ∏ p ∈ s, (1 - (p:ℝ)⁻¹) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,mul_one]
    by_cases hh : N = 0
    · simp [ssSum, hh]
    have e : ssSum ∅ N = ss ∅ 1 := by
      unfold ssSum
      apply sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,Nat.pos_of_ne_zero hh⟩)
      intro i hi ne
      have hi0 : i ≠ 0 := (show 0 < i from (mem_Icc.mp hi).1).ne'
      have mem : i.minFac ∈ i.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ne,Nat.minFac_dvd i,hi0⟩
      exact ite_eq_right (fun h => notMem_empty _ (h mem))
    simp [e,ss]
  | @insert p s ha ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ a ∈ s, a.Prime := fun a he => hs a (mem_insert_of_mem he)
    have hnon : 0 ≤ ∏ d ∈ s, (1 - (d:ℝ)⁻¹) := by
      refine prod_nonneg fun i hi => ?_
      have h : (1:ℝ) ≤ i := by exact_mod_cast (hs' i hi).one_lt.le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
    have recu := ss_recur s N p hp ha
    have le : ssSum (insert p s) N * (1 - (p:ℝ)⁻¹) ≤ ssSum s N := by
      rw [one_div] at recu
      have e := mul_le_mul_of_nonneg_left (ss_mono (insert p s) (Nat.div_le_self N p))
        (show 0 ≤ (p:ℝ)⁻¹ by positivity)
      linarith
    rw [prod_insert ha, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right le hnon).trans (ih hs')

theorem ss_totient (q N : ℕ) (hq : 0 < q) :
    ssSum q.primeFactors N ≤ (q:ℝ) / q.totient := by
  have ht : (0:ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have eq : (q.totient:ℝ) = (q:ℝ) * ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have e := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa using e
  rw [le_div_iff₀ ht,eq,mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (ss_euler _ (fun p h => (Nat.mem_primeFactors.mp h).1) N)

theorem coeff_totient (N q : ℕ) (hq : 0 < q) (hqN : q ≤ N) :
    (q:ℝ) * ‖coeff N (selbergW N) q‖ ≤ 7 * ((q:ℝ) / q.totient) := by
  apply (coeff_smooth N q hq hqN).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 7)
  simp only [radicalN,Nat.prod_primeFactors_dvd_iff hq.ne']
  exact ss_totient q N hq

theorem coeff_pointwise (N q : ℕ) (hq : 0 < q) (hqN : q ≤ N) :
    ‖coeff N (selbergW N) q‖ ≤ 7 / (q.totient:ℝ) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q by positivity)
  exact (coeff_totient N q hq hqN).trans (le_of_eq (by ring))

end
end BlueMobius
#print axioms BlueMobius.coeff_totient
#print axioms BlueMobius.coeff_pointwise
