import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

theorem blue856_logweight : ∀ N : ℕ, 4 ≤ N → ∀ X : Finset ℕ, (∀ p ∈ X, Nat.Prime p ∧ p ≤ N) →
  (∑ p ∈ X, Real.log (p:ℝ)/(p:ℝ)) ≤ 2*Real.log (N:ℝ) := by
  intro N hN X hX
  let I := Finset.Icc 1 N
  let f := fun (p n : ℕ) => if p ∣ n then Real.log (p:ℝ) else 0
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hrow (p : ℕ) (hp : p ∈ X) :
      (N:ℝ)*(Real.log (p:ℝ)/p) ≤ 2*∑ n ∈ I, f p n := by
    obtain ⟨pr,hle⟩ := hX p hp
    have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
    have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pr.one_le)
    have hfloor : N ≤ 2*(N/p)*p := by
      have hh : p ≤ N/p*p := by
        simpa using Nat.mul_le_mul_right p ((Nat.le_div_iff_mul_le pr.pos).mpr (by simpa using hle) : 1 ≤ N/p)
      have hrem := Nat.mod_lt N pr.pos
      have hsum := Nat.mod_add_div N p
      rw [Nat.mul_comm p] at hsum
      rw [mul_assoc]
      omega
    have hreal : (N:ℝ) ≤ 2*((N/p:ℕ):ℝ)*p := by exact_mod_cast hfloor
    have hs : ((N/p:ℕ):ℝ)*Real.log p ≤ ∑ n ∈ I, f p n := by
      let Y := (Finset.Icc 1 (N/p)).image (fun b => b*p)
      have hy : Y ⊆ I := by
        intro n h
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hb
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos h1 pr.pos, (Nat.le_div_iff_mul_le pr.pos).mp h2⟩
      have he : (∑ n ∈ Y, f p n) = ((N/p:ℕ):ℝ)*Real.log p := by
        unfold Y
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right pr.pos h)]
        simp [f, Nat.card_Icc]
      rw [← he]
      exact Finset.sum_le_sum_of_subset_of_nonneg hy (by intros; unfold f; split <;> positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num))
    rw [← mul_div_assoc, div_le_iff₀ pp]
    linarith only [mul_le_mul_of_nonneg_right hreal hl]
  have hcol (n : ℕ) (hn' : n ∈ I) : (∑ p ∈ X, f p n) ≤ Real.log N := by
    let S := X.filter (fun p => p ∣ n)
    have hmem : ∀ p ∈ S, Nat.Prime p := fun p hp => (hX p (Finset.mem_filter.mp hp).1).1
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn'
    have hd : (∏ p ∈ S, p) ∣ n := by
      have h := Nat.prod_primeFactors_dvd_iff (n := ∏ p ∈ S, p) (k := n) (by omega)
      rw [Nat.primeFactors_prod hmem] at h
      exact h.mpr (fun p hp => Nat.mem_primeFactors.mpr ⟨hmem p hp,(Finset.mem_filter.mp hp).2,by omega⟩)
    have pos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hmem p hp).pos)
    have hh := Real.log_le_log (show (0:ℝ) < ↑(∏ p ∈ S, p) by exact_mod_cast pos)
      (show (↑(∏ p ∈ S, p) : ℝ) ≤ N by exact_mod_cast (Nat.le_of_dvd h1 hd).trans h2)
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (hmem p hp).ne_zero)] at hh
    unfold f
    rw [← Finset.sum_filter]
    exact hh
  apply le_of_mul_le_mul_left _ hn
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h := Finset.sum_le_sum hcol
  simp only [I, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h
  unfold I
  linarith
#print axioms blue856_logweight
