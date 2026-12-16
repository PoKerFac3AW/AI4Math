import BlueSelberg
open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
namespace TriangleSpectrum
noncomputable section

lemma weighted_full (Q n : ℕ) (hQ : 0 < Q) (hn : 1 < n) :
    (∑ d ∈ n.divisors, selbergW Q d) = Λ n := by
  have hz : (∑ d ∈ n.divisors, (μ d:ℝ)) = 0 := by
    rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta]
    simp [show n ≠ 1 by omega]
  calc
    _ = ∑ d ∈ n.divisors, ((μ d:ℝ)*Real.log Q - (μ d:ℝ)*ArithmeticFunction.log d) := by
      refine sum_congr rfl fun d hd => ?_
      have hd0 := Nat.pos_of_mem_divisors hd
      rw [selbergW,Real.log_div (by positivity) (by positivity),mul_sub,ArithmeticFunction.log_apply]
    _ = _ := by
      rw [sum_sub_distrib,← sum_mul,hz,zero_mul,ArithmeticFunction.sum_moebius_mul_log_eq]
      ring

lemma truncated_filter (Q n : ℕ) (hn : 0 < n) :
    (Icc 1 Q).filter (fun d => d ∣ n) = n.divisors.filter (fun d => d ≤ Q) := by
  ext d
  simp only [mem_filter,mem_Icc,Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨h.2,hn.ne'⟩,h.1.2⟩, fun h =>
    ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn,h.2⟩,h.1.1⟩⟩

theorem exact_long_tail (Q n : ℕ) (hQ : 0 < Q) (hn : 1 < n) :
    tailR Q n = ∑ d ∈ n.divisors.filter (fun d => Q < d), selbergW Q d := by
  unfold tailR lambdaR
  rw [truncated_filter Q n (by omega),← weighted_full Q n hQ hn]
  have h := sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ Q) (selbergW Q)
  simp only [not_le] at h
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact h.symm)

lemma rough_coprime (Q r m : ℕ) (hr : Q < r.minFac) (hm : 0 < m) (hmQ : m ≤ Q) :
    m.Coprime r := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpr
  exact (not_le.mpr hr) ((Nat.minFac_le_of_dvd hp.two_le hpr).trans ((Nat.le_of_dvd hm hpm).trans hmQ))

lemma small_divisors_of_rough_product (Q r m : ℕ) (hr : Q < r.minFac)
    (hm : 0 < m) (hmQ : m ≤ Q) :
    (Icc 1 Q).filter (fun d => d ∣ m*r) = m.divisors := by
  ext d
  constructor
  · intro hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    obtain ⟨a,b⟩ := mem_Icc.mp hd
    exact Nat.mem_divisors.mpr ⟨(rough_coprime Q r d hr a b).dvd_of_dvd_mul_right h,hm.ne'⟩
  · intro hd
    have ed := Nat.dvd_of_mem_divisors hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hm ed).trans hmQ⟩,
      dvd_mul_of_dvd_left ed _⟩

theorem rough_product_tail (Q r m : ℕ) (hr : Q < r.minFac) (h1 : 1 < r)
    (hm : 1 < m) (hmQ : m ≤ Q) : tailR Q (m*r) = -Λ m := by
  have hpos : 0 < m := by omega
  have rpos : 0 < r := by omega
  have h : Λ (m*r) = 0 := by
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
    intro hh
    have cp := rough_coprime Q r m hr hpos hmQ
    have hd := (cp.isPrimePow_dvd_mul hh).mp (dvd_refl _)
    rcases hd with t|t
    · exact (Nat.not_le.mpr (by nlinarith : m < m*r)) (Nat.le_of_dvd hpos t)
    · exact (Nat.not_le.mpr (by nlinarith : r < m*r)) (Nat.le_of_dvd rpos t)
  rw [tailR,h,lambdaR,small_divisors_of_rough_product Q r m hr hpos hmQ,
    weighted_full Q m (by omega) hm,zero_sub]

theorem rough_product_support (Q r m : ℕ) (hr : Q < r.minFac) (h1 : 1 < r)
    (hm : 1 < m) (hmQ : m ≤ Q) :
    tailR Q (m*r) ≠ 0 ↔ IsPrimePow m := by
  rw [rough_product_tail Q r m hr h1 hm hmQ,neg_ne_zero,ArithmeticFunction.vonMangoldt_ne_zero_iff]

theorem prime_cofactor_tail (Q n p : ℕ) (hp : p.Prime) (hlarge : Q < p) (hpn : p ∣ n)
    (hpn' : p < n) (hnQ : n ≤ Q^2) :
    tailR Q n = -Λ (n/p) := by
  obtain ⟨m, hm⟩ := hpn
  rw [hm,Nat.mul_div_cancel_left _ hp.pos,mul_comm p m]
  have m1 : 1 < m := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have mQ : m ≤ Q := by
    by_contra! h
    rw [sq] at hnQ
    have := Nat.mul_lt_mul_of_lt_of_lt hlarge h
    omega
  exact rough_product_tail Q p m (by simpa [hp.minFac_eq] using hlarge) hp.one_lt m1 mQ

end
end TriangleSpectrum
#print axioms TriangleSpectrum.exact_long_tail
#print axioms TriangleSpectrum.rough_product_support
#print axioms TriangleSpectrum.prime_cofactor_tail
