import RoughFifthMoebiusTotient
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset Filter ArithmeticFunction

namespace RoughFifthSwitch

/-- Absolute correction coefficients with the moment weight `n^α`. -/
noncomputable def correctionMomentWeight (N : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  |moebiusTotientCorrection N n| * (n : ℝ)^α

theorem correctionMomentWeight_nonneg (N : ℕ) (α : ℝ) (n : ℕ) :
    0 ≤ correctionMomentWeight N α n := by
  unfold correctionMomentWeight
  positivity

theorem correctionMomentWeight_zero (N : ℕ) (α : ℝ) :
    correctionMomentWeight N α 0 = 0 := by
  simp [correctionMomentWeight]

theorem correctionMomentWeight_one (N : ℕ) (α : ℝ) :
    correctionMomentWeight N α 1 = 1 := by
  simp [correctionMomentWeight, moebiusTotientCorrection_one]

theorem correctionMomentWeight_mul (N : ℕ) (α : ℝ) {a b : ℕ} (h : a.Coprime b) :
    correctionMomentWeight N α (a*b) =
      correctionMomentWeight N α a * correctionMomentWeight N α b := by
  unfold correctionMomentWeight
  rw [(moebiusTotientCorrection_multiplicative N).map_mul_of_coprime h,
    abs_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  ring

noncomputable def correctionPrimeExtra (N : ℕ) (α : ℝ) (p : ℕ) : ℝ :=
  (if p ∣ N then (1 : ℝ) else 1/((p : ℝ)-1))/((p : ℝ)^(1-α)-1)

/-- Geometric local series for the absolute correction moment. -/
theorem correctionMomentWeight_local (N p : ℕ) (hp : p.Prime) (α : ℝ) (hα : α < 1) :
    Summable (fun j : ℕ => correctionMomentWeight N α (p^j)) ∧
    (∑' j : ℕ, correctionMomentWeight N α (p^j)) = 1+correctionPrimeExtra N α p := by
  let x : ℝ := p
  let c : ℝ := if p ∣ N then 1 else 1/(x-1)
  let q : ℝ := x^(α-1)
  let F := fun j : ℕ => correctionMomentWeight N α (p^j)
  have hx : 1 < x := by dsimp [x]; exact_mod_cast hp.one_lt
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hxm : 0 < x-1 := sub_pos.mpr hx
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hx (sub_neg.mpr hα)
  have hqeq : q = x^α/x := by dsimp [q]; rw [Real.rpow_sub hx0, Real.rpow_one]
  have hqinv : q = (x^(1-α))⁻¹ := by
    dsimp [q]
    rw [← Real.rpow_neg hx0.le]
    congr 1
    ring
  have hTail (j : ℕ) : F (j+1) = (c*q)*q^j := by
    change correctionMomentWeight N α (p^(j+1)) = _
    unfold correctionMomentWeight
    rw [moebiusTotientCorrection_primePow N p j hp, hqeq, Nat.cast_pow]
    change |(if p ∣ N then 1/x^(j+1) else -1/(x^(j+1)*(x-1)))| *
      (x^(j+1 : ℕ))^α = (c*(x^α/x))*(x^α/x)^j
    have hPow : (x^(j+1 : ℕ))^α = (x^α)^(j+1 : ℕ) := by
      rw [← Real.rpow_natCast_mul hx0.le, mul_comm, Real.rpow_mul hx0.le, Real.rpow_natCast]
    rw [hPow, mul_assoc, ← pow_succ', div_pow]
    by_cases hd : p ∣ N
    · simp [hd, c, abs_of_pos hx0]
      ring
    · have hden : 0 ≤ x^(j+1 : ℕ)*(x-1) := by positivity
      simp only [c, hd, ite_false, abs_div, abs_neg, abs_one, abs_of_nonneg hden]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
  have hfun : (fun j : ℕ => F (j+1)) = (fun j : ℕ => (c*q)*q^j) := funext hTail
  have hg := summable_geometric_of_lt_one hq0 hq1
  have hF : Summable F := (summable_nat_add_iff (f := F) 1).mp (by
    rw [hfun]
    exact hg.mul_left (c*q))
  have hF0 : F 0 = 1 := by rw [show F 0 = correctionMomentWeight N α 1 from rfl,
    correctionMomentWeight_one]
  have hqTail : q*(1-q)⁻¹ = (x^(1-α)-1)⁻¹ := by
    let y := x^(1-α)
    have hy0 : 0 < y := by dsimp [y]; positivity
    rw [hqinv]
    change y⁻¹*(1-y⁻¹)⁻¹ = (y-1)⁻¹
    have he : 1-y⁻¹ = (y-1)/y := by rw [sub_div, div_self hy0.ne', one_div]
    rw [he, inv_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hy0.ne', one_mul]
  refine ⟨hF, ?_⟩
  change (∑' j, F j) = _
  rw [hF.tsum_eq_zero_add, hF0, hfun, hg.tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1,
    mul_assoc, hqTail]
  rfl

/-- Finite prime-factor products majorize every finite moment sum. -/
theorem correctionMomentWeight_sum_le_primeProduct (N : ℕ) (α : ℝ) (hα : α < 1)
    (s : Finset ℕ) :
    (∑ n ∈ s, correctionMomentWeight N α n) ≤
      ∏ p ∈ (s.sup id+1).primesBelow, (1+correctionPrimeExtra N α p) := by
  classical
  let E := s.sup id+1
  let F := correctionMomentWeight N α
  let S := s.filter (fun n => n ≠ 0)
  have hMem (n : ℕ) (hn : n ∈ S) : n ∈ E.smoothNumbers := by
    obtain ⟨hn₁, hn₂⟩ := mem_filter.mp hn
    exact Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn₂) (Nat.lt_succ_of_le
      (Finset.le_sup (f := id) hn₁))
  let em : {n // n ∈ S} ↪ E.smoothNumbers :=
    ⟨fun n => ⟨n, hMem n n.2⟩, fun a b h => Subtype.ext (congrArg (fun n : E.smoothNumbers => (n : ℕ)) h)⟩
  have hDec := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := F) (correctionMomentWeight_one N α) (correctionMomentWeight_mul N α)
    (fun {p} hp => (correctionMomentWeight_local N p hp α hα).1.congr (fun j =>
      (Real.norm_of_nonneg (correctionMomentWeight_nonneg N α _)).symm)) E
  have hFin : ∑ n ∈ s, F n = ∑ n ∈ S, F n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnot
    by_contra! hn0
    exact hnot (mem_filter.mpr ⟨hn, fun h => hn0 (h ▸ correctionMomentWeight_zero N α)⟩)
  calc
    _ = ∑ n ∈ S.attach.map em, F n := by rw [hFin, sum_map]; exact (sum_attach S F).symm
    _ ≤ ∑' n : E.smoothNumbers, F n :=
      hDec.2.summable.sum_le_tsum _ (by intros; exact correctionMomentWeight_nonneg N α _)
    _ = ∏ p ∈ E.primesBelow, ∑' j, F (p^j) := hDec.2.tsum_eq
    _ = _ := prod_congr rfl (fun p hp =>
      (correctionMomentWeight_local N p (Nat.prime_of_mem_primesBelow hp) α hα).2)

/-- A bound for the sum of the excess local factors controls the global
absolute moment. -/
theorem correctionMomentWeight_of_primeSum_le (N : ℕ) (α B : ℝ) (hα : α < 1)
    (hB : ∀ X : ℕ, (∑ p ∈ X.primesBelow, correctionPrimeExtra N α p) ≤ B) :
    Summable (correctionMomentWeight N α) ∧
      (∑' n, correctionMomentWeight N α n) ≤ Real.exp B := by
  have hNonneg : 0 ≤ correctionMomentWeight N α := correctionMomentWeight_nonneg N α
  have hS (s : Finset ℕ) : (∑ n ∈ s, correctionMomentWeight N α n) ≤ Real.exp B := by
    let P := (s.sup id+1).primesBelow
    calc
      _ ≤ ∏ p ∈ P, (1+correctionPrimeExtra N α p) :=
        correctionMomentWeight_sum_le_primeProduct N α hα s
      _ ≤ ∏ p ∈ P, Real.exp (correctionPrimeExtra N α p) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have hpP := Nat.prime_of_mem_primesBelow hp
          have hX : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
          have hb : 1 < (p : ℝ)^(1-α) := Real.one_lt_rpow hX (sub_pos.mpr hα)
          have hd : 0 < (p : ℝ)-1 := sub_pos.mpr hX
          unfold correctionPrimeExtra
          split_ifs <;> positivity
        · intro p _
          exact (add_comm 1 (correctionPrimeExtra N α p)).le.trans (Real.add_one_le_exp _)
      _ = Real.exp (∑ p ∈ P, correctionPrimeExtra N α p) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (hB _)
  exact ⟨summable_of_sum_le hNonneg hS, Real.tsum_le_of_sum_le hNonneg hS⟩

#print axioms correctionMomentWeight_local
#print axioms correctionMomentWeight_of_primeSum_le

end RoughFifthSwitch
