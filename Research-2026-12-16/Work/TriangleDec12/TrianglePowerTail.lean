import TriangleCrossing
open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

def ppSet (P T : ℕ) := (Ioc P T).filter (fun d => ¬ d.Prime)

theorem pp_mass (C : ℝ) (hc : ∀ x, Chebyshev.psi x - Chebyshev.theta x ≤ C * Real.sqrt x) (T : ℕ) :
    ∑ d ∈ ppSet 0 T, vonMangoldt d ≤ C * Real.sqrt T := by
  have h := hc T
  simp only [Chebyshev.psi,Chebyshev.theta,Nat.floor_natCast] at h
  rw [← sum_filter_add_sum_filter_not (Ioc 0 T) Nat.Prime] at h
  have he : (∑ d ∈ (Ioc 0 T).filter Nat.Prime, vonMangoldt d) =
      ∑ d ∈ (Ioc 0 T).filter Nat.Prime, Real.log d :=
    sum_congr rfl fun d hd => vonMangoldt_apply_prime (mem_filter.mp hd).2
  rw [he,add_sub_cancel_left] at h
  exact h

theorem pp_series (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ x, Chebyshev.psi x - Chebyshev.theta x ≤ C * Real.sqrt x)
    (T R : ℕ) (hr : 0 < R) :
    ∑ d ∈ ppSet (R^2) T, vonMangoldt d / (d:ℝ) ≤ 4*C/R := by
  have r : (0:ℝ) < R := by exact_mod_cast hr
  by_cases ht : T ≤ R^2
  · simp only [ppSet,Ioc_eq_empty_of_le ht,filter_empty,sum_empty]; positivity
  have recB := pp_series C hC hc T (2*R) (by omega)
  rw [← sum_filter_add_sum_filter_not _ (fun d => d ≤ (2*R)^2)]
  have sub : (ppSet (R^2) T).filter (fun d => d ≤ (2*R)^2) ⊆ ppSet 0 ((2*R)^2) := by
    simp only [ppSet,subset_iff,mem_filter,mem_Ioc]; rintro d ⟨⟨⟨a,b⟩,c⟩,e⟩; exact ⟨⟨by omega,e⟩,c⟩
  have eq : (ppSet (R^2) T).filter (fun d => ¬ d ≤ (2*R)^2) = ppSet ((2*R)^2) T := by
    ext d
    have : R^2 ≤ (2*R)^2 := by nlinarith
    simp only [ppSet,mem_filter,mem_Ioc]; constructor
    · rintro ⟨⟨⟨a,b⟩,c⟩,e⟩; exact ⟨⟨by omega,b⟩,c⟩
    · rintro ⟨⟨a,b⟩,c⟩; exact ⟨⟨⟨by omega,b⟩,c⟩,by omega⟩
  rw [eq]
  have z := pp_mass C hc ((2*R)^2)
  push_cast at z recB
  rw [Real.sqrt_sq (by positivity)] at z
  refine (add_le_add (b := C * (2*R) / (R:ℝ)^2) ?_ recB).trans (le_of_eq ?_)
  · calc
      _ ≤ ∑ d ∈ (ppSet (R^2) T).filter (fun d => d ≤ (2*R)^2), vonMangoldt d / (R:ℝ)^2 := by
        refine sum_le_sum fun d hd => div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) ?_
        exact_mod_cast (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1.le
      _ ≤ ∑ d ∈ ppSet 0 ((2*R)^2), vonMangoldt d / (R:ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
      _ ≤ C * (2*R) / (R:ℝ)^2 := by rw [← sum_div]; exact div_le_div_of_nonneg_right z (by positivity)
  · field_simp; ring
termination_by T - R^2
decreasing_by have : R^2 < (2*R)^2 := by nlinarith
              omega
end
end TrianglePrimitive
#print axioms TrianglePrimitive.pp_series

open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

theorem higher_total : ∃ K : ℝ, 0 ≤ K ∧ ∀ T R P : ℕ, 0 < R → R^2 ≤ P →
    ∑ n ∈ Ioc 0 T, higher P n ≤ K*T/R := by
  obtain ⟨C,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC : 0 ≤ C := by simpa using (sub_nonneg.mpr (Chebyshev.theta_le_psi 1)).trans (hc 1)
  refine ⟨4*C,by positivity,?_⟩
  intro T R P hr hp
  calc
    _ ≤ ∑ n ∈ Ioc 0 T, ∑ d ∈ ppSet (R^2) T, vonMangoldt d * hit d n := by
      refine sum_le_sum fun n hn => ?_
      have he : (∑ d ∈ ppSet (R^2) T, vonMangoldt d * hit d n) =
          ∑ d ∈ (ppSet (R^2) T).filter (· ∣ n), vonMangoldt d := by simp [hit,sum_filter]
      rw [he]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
      intro d hd
      obtain ⟨hd,hpr⟩ := mem_filter.mp hd
      obtain ⟨hd,hpd⟩ := mem_filter.mp hd
      obtain ⟨hdv,hlt⟩ := Nat.mem_properDivisors.mp hd
      have := (mem_Ioc.mp hn).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hpr⟩,hdv⟩
    _ = ∑ d ∈ ppSet (R^2) T, vonMangoldt d * ((T/d:ℕ):ℝ) := by rw [sum_comm]; simp_rw [← mul_sum,multiples]
    _ ≤ ∑ d ∈ ppSet (R^2) T, vonMangoldt d / (d:ℝ) * T := by
      refine sum_le_sum fun d hd => ?_
      have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hd).1).1
      rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hd0 : (0:ℝ) < d),mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self T d) vonMangoldt_nonneg
    _ ≤ _ := by
      rw [← sum_mul,show 4*C*(T:ℝ)/R = 4*C/R*T by ring]
      exact mul_le_mul_of_nonneg_right (pp_series C hC hc T R hr) (by positivity)
end
end TrianglePrimitive
#print axioms TrianglePrimitive.higher_total
