import BlueHalfRH
import BluePrimeWindow
open Finset BlueCenteredPhysical BlueExactWindow BlueCellAccounting Filter
namespace BlueDiscreteHalf
noncomputable section
set_option maxHeartbeats 1500000

lemma unit_price (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ j m : ℕ,
    B (2^m) j ≤ A * (2:ℝ)^j * (2:ℝ)^m * ((j:ℝ)+1+(2:ℝ)^m) := by
  obtain ⟨C,hc,hcr⟩ := GoldbachShortInterval.RH_discrete_cramer rh
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp BluePrimeWindow.price
  let A := 200000 + 16*C*(2:ℝ)^j₀
  have ha : 0 < A := by unfold A;positivity
  refine ⟨A,ha,?_⟩
  intro j m
  by_cases hj : j₀ ≤ j ∧ m < j
  · have h := hj₀ j hj.1 m hj.2
    unfold BlueShortBudget.cost at h
    rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at h
    refine h.trans ?_
    rw [show 200000*((j:ℝ)+1+(2:ℝ)^m)*2^j*2^m = 200000*(2:ℝ)^j*2^m*((j:ℝ)+1+(2:ℝ)^m) by ring]
    have : 200000 ≤ A := by unfold A; exact le_add_of_nonneg_right (by positivity)
    gcongr
  · have h := (block_cramer j (2^m)).trans (mul_le_mul_of_nonneg_left (hcr (2^(j+1))) (by norm_num))
    push_cast at h
    rw [pow_succ] at h
    have he : (2:ℝ)^j ≤ (2:ℝ)^j₀*2^m := by
      rw [←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ 4*(C*((2:ℝ)^j*2)^2) := h
      _ = (16*C*(2:ℝ)^j) * 2^j := by ring
      _ ≤ (16*C*(2:ℝ)^j) * ((2:ℝ)^j₀*2^m) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = (16*C*(2:ℝ)^j₀) * 2^j * 2^m * 1 := by ring
      _ ≤ _ := by
        have : 16*C*(2:ℝ)^j₀ ≤ A := by unfold A; linarith
        have : (1:ℝ) ≤ (j:ℝ)+1+(2:ℝ)^m := by linarith [show 0 < (2:ℝ)^m by positivity,Nat.cast_nonneg (α:=ℝ) j]
        gcongr

lemma short_price (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ k n m : ℕ, n ≤ 2^k →
      |corr z0 n (2^m) / (2*2^m:ℝ)| ≤ (A*(2:ℝ)^k)*((k:ℝ)+1+(2:ℝ)^m) := by
  obtain ⟨A,ha,h⟩ := unit_price rh
  refine ⟨A,ha,?_⟩
  intro k n m hn
  rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)*2^m),div_le_iff₀ (by positivity)]
  refine (energy_le _ _ _).trans ((block_bound k n (2^m) hn).trans ?_)
  calc
    _ ≤ ∑ j ∈ range (k+1), A*(2:ℝ)^j*2^m*((k:ℝ)+1+2^m) := by
      apply sum_le_sum
      intro j hj
      refine (h j m).trans ?_
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      gcongr
    _ = A*(∑ j ∈ range (k+1), (2:ℝ)^j)*2^m*((k:ℝ)+1+2^m) := by
      rw [←sum_mul,←sum_mul,←mul_sum]
    _ ≤ A*((2:ℝ)^k*2)*2^m*((k:ℝ)+1+2^m) := by
      have hsum := geom_sum_mul (2:ℝ) (k+1)
      rw [pow_succ] at hsum
      have : ∑ j ∈ range (k+1), (2:ℝ)^j ≤ 2^k*2 := by linarith
      gcongr
    _ = _ := by ring

theorem short_smooth (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ k n a : ℕ, n ≤ 2^k → a ≤ k → (2:ℝ)^a ≤ ((k:ℝ)+1)^2 →
    |tri n z0 - smooth z0 n (2^a)/(2:ℝ)^a| ≤ A*(2:ℝ)^k*((k:ℝ)+1)^2 := by
  obtain ⟨A,ha,h⟩ := short_price rh
  refine ⟨3*A,by positivity,?_⟩
  intro k n a hn hka hka'
  change |(∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 (n-i), z0 i*z0 j) - _| ≤ _
  rw [← recover,telescope z0 n a,add_sub_cancel_right]
  have hs : range a ⊆ BlueSeparatedRows.top k := by
    intro i hi
    simp only [mem_range] at hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi.le).trans hka'⟩
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => abs_nonneg _)).trans ?_)
  rw [mul_assoc (3:ℝ) A]
  exact BlueSeparatedRows.upper k _ _ (by positivity) (fun m _ => h k n m hn)
end
end BlueDiscreteHalf
#print axioms BlueDiscreteHalf.short_smooth
