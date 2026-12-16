import BlueRadMass
import BlueCoprime
open AnalyticNumberTheory.SieveMethods
open Finset TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def radEntry (m q : ℕ) : ℝ := if radicalN m ∣ q then 1/(m:ℝ) else 0
def smoothR (N q : ℕ) : ℝ := ∑ m ∈ Icc 1 N, radEntry m q

lemma multiple_harmonic (N d : ℕ) (hd : 0 < d) :
    (∑ q ∈ (Icc 1 N).filter (fun q => d ∣ q), 1/(q:ℝ)) ≤ (1+Real.log N)/d := by
  have eq : (∑ q ∈ (Icc 1 N).filter (fun q => d ∣ q), 1/(q:ℝ)) =
      ∑ k ∈ Icc 1 (N/d), 1/(k:ℝ)/d := by
    symm
    apply sum_bij (fun k _ => k*d)
    · intro k hk
      obtain ⟨a,b⟩ := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos a hd,(Nat.le_div_iff_mul_le hd).mp b⟩,dvd_mul_left _ _⟩
    · intro i _ j _ he; exact Nat.eq_of_mul_eq_mul_right hd he
    · intro q hq
      obtain ⟨e,⟨k,rfl⟩⟩ := mem_filter.mp hq
      obtain ⟨a,b⟩ := mem_Icc.mp e
      refine ⟨k,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩,mul_comm _ _⟩
      by_contra! h
      rw [show k = 0 by omega, mul_zero] at a
      omega
    · intro k _
      rw [Nat.cast_mul,div_div]
  rw [eq,← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  simp only [one_div]
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_self N d))
    (fun _ _ _ => by positivity)).trans hh

theorem rad_pair (N m n : ℕ) (hN : 1 ≤ N) (hm : 0 < m) (hn : 0 < n) :
    (∑ q ∈ Icc 1 N, (1/(q:ℝ)) * (radEntry m q * radEntry n q)) ≤
      (1+Real.log N) * (radMass m * radMass n) := by
  let d := Nat.lcm (radicalN m) (radicalN n)
  have hd : 0 < d := Nat.lcm_pos (radical_pos m hm) (radical_pos n hn)
  have hd' : (0:ℝ) < d := by positivity
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hrad : Real.sqrt (radicalN m)*Real.sqrt (radicalN n) ≤ (d:ℝ) := by
    rw [← Real.sqrt_mul (by positivity),Real.sqrt_le_iff]
    exact ⟨hd'.le,by
      rw [sq]
      exact_mod_cast Nat.mul_le_mul (Nat.le_of_dvd hd (Nat.dvd_lcm_left _ _))
        (Nat.le_of_dvd hd (Nat.dvd_lcm_right _ _))⟩
  calc
    _ = (∑ q ∈ (Icc 1 N).filter (fun q => d ∣ q), 1/(q:ℝ)) * (1/m * (1/n):ℝ) := by
      rw [sum_mul,sum_filter]
      refine sum_congr rfl fun q _ => ?_
      simp only [d,Nat.lcm_dvd_iff,radEntry]
      split_ifs <;> first | ring1 | grind
    _ ≤ ((1+Real.log N)/d) * (1/m * (1/n):ℝ) :=
      mul_le_mul_of_nonneg_right (multiple_harmonic N d hd) (by positivity)
    _ ≤ _ := by
      have hm' : 0 < (radicalN m:ℝ) := by exact_mod_cast radical_pos m hm
      have hn' : 0 < (radicalN n:ℝ) := by exact_mod_cast radical_pos n hn
      have he := one_div_le_one_div_of_le (by positivity) hrad
      unfold radMass
      convert mul_le_mul_of_nonneg_left he (show 0 ≤ (1+Real.log N)*(1/m)*(1/n) by positivity) using 1 <;> ring

theorem smooth_average (N : ℕ) (hN : 1 ≤ N) :
    (∑ q ∈ Icc 1 N, (1/(q:ℝ)) * smoothR N q ^ 2) ≤ (1+Real.log N) * radCap^2 := by
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hsum : 0 ≤ ∑ m ∈ Icc 1 N, radMass m := sum_nonneg fun m _ => radMass_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum (sum_radMass N) 2)
    (show 0 ≤ 1+Real.log N by positivity))
  simp only [smoothR,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  rw [sum_comm]
  exact sum_le_sum fun n hn => rad_pair N m n hN (mem_Icc.mp hm).1 (mem_Icc.mp hn).1

theorem trueWeight_of_smooth (N : ℕ) (hN : 1 ≤ N)
    (bound : ∀ q : ℕ, 0 < q → q ≤ N → (q:ℝ)*‖coeff N (selbergW N) q‖ ≤
      7 * ∑ m ∈ Icc 1 N, if radicalN m ∣ q then 1/(m:ℝ) else 0) :
    trueWeight N ≤ (49 * radCap^2) * (1+Real.log N) := by
  calc
    _ ≤ 49 * ∑ q ∈ Icc 1 N, (1/(q:ℝ)) * smoothR N q ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨a,b⟩ := mem_Icc.mp hq
      have hq' : (0:ℝ) < q := by exact_mod_cast a
      have h : (q:ℝ)*‖trueCoeff N q‖ ≤ 7 * smoothR N q := bound q a b
      have u := pow_le_pow_left₀ (by positivity) h 2
      field_simp
      nlinarith
    _ ≤ _ := by linarith [smooth_average N hN]

theorem true_weight_bound (N : ℕ) (hN : 1 ≤ N) :
    trueWeight N ≤ (49 * radCap^2) * (1+Real.log N) :=
  trueWeight_of_smooth N hN (BlueMobius.coeff_smooth N)

theorem true_triangle_off (N L : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (a : admissible N L) (hc : 0 ≤ C) (s : SelbergInput C) :
    |tri N raw raw - offTotal N L| ≤
      (24+21888*C+126*(49*radCap^2))*N*(Real.log N)^2 :=
  triangle_off N L C _ hn a hc s (by positivity) (true_weight_bound N (by omega))
end
end TriangleSpectrum
#print axioms TriangleSpectrum.true_weight_bound
#print axioms TriangleSpectrum.true_triangle_off
#print axioms TriangleSpectrum.smooth_average
#print axioms TriangleSpectrum.trueWeight_of_smooth

