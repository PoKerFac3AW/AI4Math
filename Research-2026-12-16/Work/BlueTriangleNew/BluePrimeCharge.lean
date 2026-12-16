import BluePrimeRow
import BlueSeparatedRows
open ArithmeticFunction Finset BlueExactWindow BlueCenteredPhysical BlueCellAccounting Filter
namespace BluePrimeWindow
noncomputable section
set_option maxHeartbeats 1600000

lemma exchange (N h : ℕ) (hh : h ≤ N) :
    ∑ i ∈ Ico (N+N) (N+N+(N+N)), (err i - err ((i-h:ℕ):ℝ))^2 ≤
    ((N:ℝ)+N)*h^2 + h * ∑ n ∈ Ico N (N+N+(N+N)), charge h n := by
  let U := Ico (N+N) (N+N+(N+N))
  let V := Ico N (N+N+(N+N))
  have hi (i : ℕ) (hi : i ∈ U) :
      (err i - err ((i-h:ℕ):ℝ))^2 ≤ (h:ℝ)^2 +
       ∑ n ∈ V, if i-h < n ∧ n ≤ i then charge h n else 0 := by
    have hu := mem_Ico.mp hi
    rw [← sum_filter,show V.filter (fun n => i-h < n ∧ n ≤ i) = Ioc (i-h) i by
      ext n; simp only [V,mem_filter,mem_Ico,mem_Ioc]; omega]
    exact one_row i h (by omega)
  refine (sum_le_sum hi).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,show U.card = N+N by unfold U;rw [Nat.card_Ico];omega,
    Nat.cast_add,sum_comm,mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro n hn
  have hv := mem_Ico.mp hn
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (charge_nn h n)
  apply Nat.cast_le.mpr
  have hs : U.filter (fun i => i-h < n ∧ n ≤ i) ⊆ Ico n (n+h) := by
    intro i hi
    have := (mem_filter.mp hi).2
    rw [mem_Ico];omega
  exact (card_le_card hs).trans (by rw [Nat.card_Ico];omega)

lemma diag (M : ℕ) (hM : 0 < M) :
    ∑ n ∈ Ico M (M+M), vonMangoldt n ^ 2 ≤
     Real.log (↑(M+M:ℕ)) * ((Real.log 4 + 4) * ↑(M+M:ℕ)) := by
  have hp := Chebyshev.psi_le_const_mul_self (x := ↑(M+M:ℕ)) (by positivity)
  rw [Chebyshev.psi,Nat.floor_natCast] at hp
  have hs : Ico M (M+M) ⊆ Ioc 0 (M+M) := by
    intro n hn
    have := mem_Ico.mp hn;rw [mem_Ioc];omega
  have hsum := (sum_le_sum_of_subset_of_nonneg hs (f := fun n => vonMangoldt n)
    (fun _ _ _ => vonMangoldt_nonneg)).trans hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (Real.log_nonneg (by exact_mod_cast
    (show 1 ≤ M+M by omega))))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have := mem_Ico.mp hn
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ vonMangoldt_nonneg
  exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
    (by exact_mod_cast this.2.le))

lemma dy_charge : ∀ᶠ t : ℕ in atTop, ∀ h : ℕ, h ≤ 2^t →
    ∑ n ∈ Ico (2^t) (2^t+2^t), charge h n ≤
       70000 * (2:ℝ)^t * ((t:ℝ)+1+h) := by
  have ht : Tendsto (fun t : ℕ => (2:ℕ)^t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually BlueShiftSieve.average] with t ha
  intro h hh
  have hc := ha h hh
  have hd := diag (2^t) (by positivity)
  rw [← two_mul,← pow_succ',Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,
    Nat.cast_one,pow_succ (2:ℝ),pow_succ (2:ℕ),mul_two] at hd
  rw [Nat.cast_pow,Nat.cast_ofNat] at hc
  have hl : Real.log 4 + 4 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hh' : ((t:ℝ)+1)*Real.log 2*((Real.log 4 + 4)*((2:ℝ)^t*2)) ≤
      ((t:ℝ)+1)*1*(8*((2:ℝ)^t*2)) := by
    have h0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have h1 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    gcongr
  unfold charge cross
  rw [sum_add_distrib,← mul_sum,sum_comm (s := Ico (2^t) (2^t+2^t)) (t := range h)]
  linarith [hd.trans hh',show 0 ≤ (2:ℝ)^t*t by positivity,
    show 0 ≤ (2:ℝ)^t*h by positivity,show 0 ≤ (2:ℝ)^t by positivity]
#print axioms dy_charge
end
end BluePrimeWindow
