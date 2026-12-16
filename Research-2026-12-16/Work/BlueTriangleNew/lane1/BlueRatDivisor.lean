import TriangleSpectralModel
open Finset AnalyticNumberTheory.SieveMethods
namespace TriangleSpectrum
noncomputable section

def ratSum (q n : ℕ) := ∑ r ∈ (range q).filter (fun r => r.Coprime q), e ((r/q:ℝ)*n)

lemma fraction_group (d n : ℕ) (hd : 0 < d) :
    (∑ q ∈ d.divisors, ratSum q n) = ∑ r ∈ range d, e ((r/d:ℝ)*n) := by
  rw [← Nat.sum_div_divisors d (fun q => ratSum q n)]
  trans ∑ a ∈ d.divisors, ∑ r ∈ (range d).filter (fun r => d.gcd r = a), e ((r/d:ℝ)*n)
  · refine sum_congr rfl fun a ha => ?_
    have h := Nat.pos_of_mem_divisors ha
    obtain ⟨x,hx⟩ := Nat.dvd_of_mem_divisors ha
    subst d
    rw [Nat.mul_div_cancel_left x h]
    unfold ratSum
    apply sum_bij (fun k _ => a*k)
    · intro k hk
      obtain ⟨t,c⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp t) h),
        by rw [Nat.gcd_mul_left,c.symm.gcd_eq_one,mul_one]⟩
    · intro i _ j _ eq; exact Nat.eq_of_mul_eq_mul_left h eq
    · intro r hr
      obtain ⟨t,c⟩ := mem_filter.mp hr
      have ar : a ∣ r := by rw [← c]; exact Nat.gcd_dvd_right _ _
      obtain ⟨k,rfl⟩ := ar
      rw [Nat.gcd_mul_left,Nat.mul_eq_left h.ne'] at c
      refine ⟨k,mem_filter.mpr ⟨mem_range.mpr ?_,Nat.Coprime.symm c⟩,rfl⟩
      exact (mul_lt_mul_iff_right₀ h).mp (mem_range.mp t)
    · intro k _
      push_cast
      rw [mul_div_mul_left _ _ (by positivity : (a:ℝ) ≠ 0)]
  · exact sum_fiberwise_of_maps_to (fun r _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d r,hd.ne'⟩) _

lemma rat_orth (d n : ℕ) (hd : 0 < d) :
    (∑ q ∈ d.divisors, ratSum q n) = if d ∣ n then (d:ℂ) else 0 := by
  rw [fraction_group d n hd]
  have a (r : ℕ) : e ((r/d:ℝ)*n) = e (↑(n%d)*(r:ℝ)/d) := by
    have eq : (n:ℝ) = ↑(n%d) + (d:ℝ)*↑(n/d:ℕ) := by exact_mod_cast (Nat.mod_add_div n d).symm
    have u : (r/d:ℝ)*n = ↑(n%d)*(r:ℝ)/d + ↑((↑r:ℤ)*Int.ofNat (n/d)) := by
      simp only [Int.cast_mul,Int.cast_natCast,Int.ofNat_eq_natCast]
      have hd' : (d:ℝ) ≠ 0 := by positivity
      nth_rw 1 [eq]
      field_simp
    rw [u,e_add_int]
  simp_rw [a]
  split
  · rename_i h
    simp [Nat.mod_eq_zero_of_dvd h]
  · rename_i h
    exact sum_e_div_prime_eq_zero hd (Nat.pos_of_ne_zero (fun z => h (Nat.dvd_of_mod_eq_zero z))) (Nat.mod_lt _ hd)

def coeff (Q : ℕ) (w : ℕ → ℝ) (q : ℕ) : ℂ :=
  ∑ d ∈ Icc 1 Q, if q ∣ d then (w d:ℂ)/d else 0

theorem divisor_model (Q n : ℕ) (w : ℕ → ℝ) :
    approxW Q (coeff Q w) n = ∑ d ∈ (Icc 1 Q).filter (fun d => d ∣ n), w d := by
  have eq : (∑ p ∈ fareyPairs Q, coeff Q w p.1 * e (fareyFraction p*n)) =
      ∑ q ∈ Icc 1 Q, coeff Q w q * ratSum q n := by
    unfold fareyPairs
    rw [sum_biUnion]
    · refine sum_congr rfl fun q _ => ?_
      rw [sum_image (by intro i _ j _ h; exact (Prod.mk.inj h).2),ratSum,mul_sum]
      rfl
    · intro q _ r _ hqr
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,e⟩ := mem_image.mp hy
      exact hqr (Prod.mk.inj e).1.symm
  rw [approxW,eq]
  simp only [coeff,sum_mul,ite_mul,zero_mul]
  rw [sum_comm,Complex.re_sum,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨ha,hb⟩ := mem_Icc.mp hd
  have f : (Icc 1 Q).filter (fun q => q ∣ d) = d.divisors := by
    ext q
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,by omega⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 ha,(Nat.le_of_dvd ha h.1).trans hb⟩,h.1⟩⟩
  rw [← sum_filter,f,← mul_sum,rat_orth d n ha]
  have dz : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  split
  · rw [div_mul_cancel₀ _ dz,Complex.ofReal_re]
  · simp
end
end TriangleSpectrum
#print axioms TriangleSpectrum.divisor_model
