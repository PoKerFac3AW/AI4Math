import BlueMobius
open Finset ArithmeticFunction
namespace BlueMobius
noncomputable section

lemma log_floor (N : ℕ) :
    (∑ d ∈ Icc 1 N, vonMangoldt d * ↑(N/d:ℕ)) = ∑ n ∈ Icc 1 N, Real.log n := by
  calc
    _ = ∑ d ∈ Icc 1 N, ∑ n ∈ Icc 1 N, if d ∣ n then vonMangoldt d else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter,← mult_index N d (mem_Icc.mp hd).1 (fun _ => vonMangoldt d)]
      simp [Nat.card_Icc,mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n h => ?_
      obtain ⟨hn',hnN⟩ := mem_Icc.mp h
      have se : (Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
        ext d
        simp only [mem_filter,mem_Icc,Nat.mem_divisors]
        exact ⟨fun e => ⟨e.2,by omega⟩, fun e =>
          ⟨⟨Nat.pos_of_dvd_of_pos e.1 hn',(Nat.le_of_dvd hn' e.1).trans hnN⟩,e.1⟩⟩
      rw [← sum_filter,se,vonMangoldt_sum]

theorem large_prime_reciprocal (N : ℕ) (hn : 2 ≤ N) :
    (∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ N < p^2), 1/(p:ℝ)) ≤ 4 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < N)
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)*Real.log N by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ N < p^2), 4*(vonMangoldt p * ↑(N/p:ℕ)) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨ha,hb,hc⟩ := mem_filter.mp hp
      have hp' := hb.pos
      have a := Real.log_le_log hn' (show (N:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast hc.le)
      rw [Real.log_pow,Nat.cast_ofNat] at a
      have b : (1:ℝ) ≤ ↑(N/p:ℕ) := by
        exact_mod_cast (Nat.le_div_iff_mul_le hp').mpr (by simpa using (mem_Icc.mp ha).2 : 1*p ≤ N)
      have d : (N:ℝ)/p ≤ 2*↑(N/p:ℕ) := by linarith [(floor_interval N p hp').2]
      rw [vonMangoldt_apply_prime hb]
      have e := mul_le_mul a d (by positivity) (by linarith)
      simp only [div_eq_mul_inv] at e ⊢
      linarith
    _ ≤ 4*(∑ p ∈ Icc 1 N, vonMangoldt p * ↑(N/p:ℕ)) := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
        mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)))
    _ ≤ _ := by
      rw [log_floor]
      have y : (∑ n ∈ Icc 1 N, Real.log n) ≤ ∑ _n ∈ Icc 1 N, Real.log N := by
        refine sum_le_sum fun n h => Real.log_le_log ?_ (Nat.cast_le.mpr (mem_Icc.mp h).2)
        exact_mod_cast (show 0 < n from (mem_Icc.mp h).1)
      simp [Nat.card_Icc] at y
      linarith

theorem shared_reindex (N p : ℕ) (hp : 0 < p) :
    (∑ k ∈ Icc 1 (N/p), (if k=1 then Real.log ((N:ℝ)/p) else vonMangoldt k)^2) =
    ∑ n ∈ Icc 1 N, (if p∣n then if n/p=1 then Real.log ((N:ℝ)/p) else vonMangoldt (n/p) else 0)^2 := by
  let f (n : ℕ) := (if n/p=1 then Real.log ((N:ℝ)/p) else vonMangoldt (n/p))^2
  simpa [f,Nat.mul_div_cancel_left _ hp,sum_filter,ite_pow] using mult_index N p hp f

lemma shared_row (N p : ℕ) (hp : 0 < p) (hpn : p ≤ N) :
    (∑ k ∈ Icc 1 (N/p), (if k=1 then Real.log ((N:ℝ)/p) else vonMangoldt k)^2) ≤
      8*N*Real.log N*(1/(p:ℝ)) := by
  have hn : 0 < N := by omega
  have h1 : (1:ℝ) ≤ (N:ℝ)/p := (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hpn)
  have hl := Real.log_nonneg h1
  have le : (N:ℝ)/p ≤ N := div_le_self (by positivity) (by exact_mod_cast hp)
  have ll := Real.log_le_log (by positivity : (0:ℝ) < (N:ℝ)/p) le
  have lg : 0 ≤ Real.log N := hl.trans ll
  have wsq : Real.log ((N:ℝ)/p)^2 ≤ Real.log N * ((N:ℝ)/p) := by
    rw [sq]
    exact mul_le_mul ll (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (N:ℝ)/p)]) hl lg
  have hr := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) (N/p))
  rw [Chebyshev.psi,Nat.floor_natCast,show Ioc 0 (N/p) = Icc 1 (N/p) by ext;simp;omega] at hr
  have h7 : ∑ a ∈ Icc 1 (N/p), vonMangoldt a ≤ 7*((N:ℝ)/p) :=
    hr.trans (mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
      (floor_interval N p hp).1 (by positivity) (by norm_num))
  calc
    _ ≤ ∑ k ∈ Icc 1 (N/p), ((if k=1 then Real.log ((N:ℝ)/p)^2 else 0) + Real.log N*vonMangoldt k) := by
      refine sum_le_sum fun k hk => ?_
      have z := mem_Icc.mp hk
      have v : vonMangoldt k ≤ Real.log N := vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (show 0<k from z.1)) (Nat.cast_le.mpr (z.2.trans (Nat.div_le_self N p))))
      have u : 0 ≤ vonMangoldt k := vonMangoldt_nonneg
      split
      · exact le_add_of_nonneg_right (mul_nonneg lg u)
      · rw [zero_add,sq];exact mul_le_mul_of_nonneg_right v u
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left (mem_Icc.mpr ⟨le_rfl,(Nat.le_div_iff_mul_le hp).mpr (by simpa using hpn)⟩)]
      have hh := mul_le_mul_of_nonneg_left h7 lg
      simp only [div_eq_mul_inv] at hh wsq ⊢
      linarith

theorem shared_energy (N : ℕ) (hn : 2 ≤ N) :
    (∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ N < p^2),
       ∑ k ∈ Icc 1 (N/p), (if k=1 then Real.log ((N:ℝ)/p) else vonMangoldt k)^2) ≤
       32*N*Real.log N := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < N)
  have w := mul_le_mul_of_nonneg_left (large_prime_reciprocal N hn) (by positivity : 0 ≤ 8*(N:ℝ)*Real.log N)
  rw [mul_sum] at w
  apply le_trans _ (w.trans (le_of_eq (by ring)))
  exact sum_le_sum fun p hp => shared_row N p (mem_filter.mp hp).2.1.pos (mem_Icc.mp (mem_filter.mp hp).1).2
end
end BlueMobius
#print axioms BlueMobius.shared_reindex
#print axioms BlueMobius.shared_energy