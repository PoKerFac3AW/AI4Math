import TriangleSplit
open Finset
namespace TrianglePrimitive
noncomputable section

theorem power_family (t : ℕ) (ht : 4 ≤ t) (v : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h0 : v 0 = 0) (hend : v t = 0) (hv : ∀ i ≤ t, |v i| ≤ 1)
    (hs : (t:ℝ) * (∑ i ∈ range t, (v (i+1)-v i)^2) ≤ C^2) :
    |localPair (t^4) (2*t^4) (t^6) (2*t^6) (t^10) (t^9) (t^8) t (fun i => v (i+1))| ≤
      (9+4*C) * scaleCost (4*t^10) := by
  have grow (k : ℕ) : 4*t^k ≤ t^(k+1) := by rw [pow_succ,mul_comm 4]; exact Nat.mul_le_mul_left _ ht
  have a := grow 1
  have b := grow 2
  have c := grow 3
  have d := grow 4
  have e := grow 5
  have f := grow 6
  have g := grow 7
  have i := grow 8
  have j := grow 9
  have k := grow 10
  have l := grow 11
  norm_num at a b c d e f g i j k l
  apply split_local (t^4) (2*t^4) (t^6) (2*t^6) (t^10) (t^9) (t^8) t (4*t^8) (4*t^12) (4*t^10) v C
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)
    (by omega) (by omega) le_rfl (by omega) (by ring_nf; omega) (by ring_nf; omega)
    (by omega) (by omega) (by omega) (by ring_nf; omega) hC h0 hend hv hs

theorem family_region (t : ℕ) (ht : 4 ≤ t) :
    (∀ p ∈ primeBlock (t^4) (2*t^4), ∀ q ∈ primeBlock (t^6) (2*t^6), t^10 < p*q) ∧
    t^10 < (2*t^6)^2 ∧
    (t^10)^2 < (t^8+min (t^9) (2*t^4)) * (t^8+(2*t^6)^2) * t := by
  have h : 0 < t := by omega
  refine ⟨?_,?_,?_⟩
  · intro p hp q hq
    have a := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have b := (mem_Ioc.mp (mem_filter.mp hq).1).1
    calc
      _ = t^4*t^6 := by ring
      _ < _ := Nat.mul_lt_mul_of_lt_of_lt a b
  · calc
      _ ≤ t^12 := Nat.pow_le_pow_right h (by decide)
      _ < (2*t^6)^2 := by ring_nf; have : 0 < t^12 := pow_pos h 12; omega
  · calc
      _ = t^8 * t^12 * 1 := by ring
      _ < t^8 * t^12 * t := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ ≤ _ := by
        have : t^12 ≤ (2*t^6)^2 := by ring_nf; omega
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right _ _) (this.trans (Nat.le_add_left _ _)))

def arch (t i : ℕ) : ℝ := i * ((t:ℝ)-i) / (t:ℝ)^2

theorem arch_family (t : ℕ) (ht : 4 ≤ t) :
    |localPair (t^4) (2*t^4) (t^6) (2*t^6) (t^10) (t^9) (t^8) t (fun i => arch t (i+1))| ≤
      13 * scaleCost (4*t^10) := by
  have a : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  rw [show (13:ℝ) = 9+4*1 by norm_num]
  apply power_family t ht (arch t) 1 (by norm_num) (by simp [arch]) (by simp [arch])
  · intro i hi
    have b : (i:ℝ) ≤ t := by exact_mod_cast hi
    have c : 0 ≤ (i:ℝ) := by positivity
    unfold arch
    rw [abs_of_nonneg (div_nonneg (mul_nonneg c (sub_nonneg.mpr b)) (sq_nonneg _)),div_le_one (by positivity)]
    nlinarith [sq_nonneg ((t:ℝ)-i)]
  · calc
      _ ≤ (t:ℝ) * ∑ _i ∈ range t, (1/(t:ℝ))^2 := by
        apply mul_le_mul_of_nonneg_left _ a.le
        refine sum_le_sum fun i hi => ?_
        have b : (i:ℝ)+1 ≤ t := by exact_mod_cast (show i+1 ≤ t from mem_range.mp hi)
        have c : 0 ≤ (i:ℝ) := by positivity
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        unfold arch
        push_cast
        rw [abs_le]
        constructor <;> field_simp <;> nlinarith
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp
end
end TrianglePrimitive
#print axioms TrianglePrimitive.power_family
#print axioms TrianglePrimitive.family_region
#print axioms TrianglePrimitive.arch_family
