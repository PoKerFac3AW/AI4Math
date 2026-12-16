import TriangleDivWeight
open Finset TriangleTail
namespace TrianglePrimitive
noncomputable section

theorem dw_pos (G M : ℕ) : 0 ≤ divWeight G M := sum_nonneg fun d _ => by unfold hit; split <;> positivity

theorem dw_mul (G r M : ℕ) : divWeight G (r*M) ≤ divWeight G r * divWeight G M := by
  let s := (Ioc 0 G).filter (· ∣ r*M)
  let f := fun d : ℕ => (d.gcd r,d/(d.gcd r))
  let F := fun x : ℕ × ℕ => (hit x.1 r / x.1) * (hit x.2 M / x.2)
  have recov (d : ℕ) : (f d).1 * (f d).2 = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d r)
  have inj : Set.InjOn f s := fun a _ b _ h => (recov a).symm.trans ((congrArg (fun x : ℕ × ℕ => x.1*x.2) h).trans (recov b))
  have sub : s.image f ⊆ (Ioc 0 G) ×ˢ (Ioc 0 G) := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Ioc.mp (mem_filter.mp hd).1
    have e := recov d
    have h1 : 0 < (f d).1 := Nat.gcd_pos_of_pos_left r a
    have h2 : 0 < (f d).2 := Nat.div_pos (Nat.le_of_dvd a (Nat.gcd_dvd_left d r)) h1
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨h1,(Nat.le_mul_of_pos_right _ h2).trans (e.le.trans b)⟩,
      mem_Ioc.mpr ⟨h2,(Nat.le_mul_of_pos_left _ h1).trans (e.le.trans b)⟩⟩
  calc
    _ = ∑ d ∈ s, (1:ℝ)/d := by simp [divWeight,s,sum_filter,hit,ite_div]
    _ = ∑ x ∈ s.image f, F x := by
      rw [sum_image inj]
      refine sum_congr rfl fun d hd => ?_
      have h := (mem_filter.mp hd).2
      have h0 := Nat.gcd_pos_of_pos_left r (mem_Ioc.mp (mem_filter.mp hd).1).1
      have dv : (f d).2 ∣ M := by
        apply (Nat.coprime_div_gcd_div_gcd (m:=d) (n:=r) h0).dvd_of_dvd_mul_left
        apply Nat.dvd_of_mul_dvd_mul_right h0
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d r),mul_right_comm,Nat.div_mul_cancel (Nat.gcd_dvd_right d r)]
        exact h
      have dr : (f d).1 ∣ r := Nat.gcd_dvd_right d r
      unfold F hit
      rw [ite_eq_left dr,ite_eq_left dv,div_mul_div_comm,one_mul,← Nat.cast_mul,recov]
    _ ≤ ∑ x ∈ (Ioc 0 G) ×ˢ (Ioc 0 G), F x := sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => by unfold F hit; split_ifs <;> positivity)
    _ = _ := by rw [sum_product]; simp only [F,divWeight,sum_mul_sum]

theorem dw_average (G A H : ℕ) : (∑ m ∈ Ioc A (A+H), divWeight G m) ≤ 2*(H:ℝ)+(1+Real.log G) := by
  have hsq : (∑ d ∈ Ioc 0 G, (1:ℝ)/d/d) ≤ 2 := by
    rw [← Nat.zero_add G,range_row]
    calc
      _ ≤ ∑ i ∈ range G, ((2:ℝ)/((i:ℝ)+1)-2/((i:ℝ)+1+1)) := by
        refine sum_le_sum fun i _ => ?_
        simp only [zero_add,Nat.cast_add,Nat.cast_one]
        field_simp; nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      _ = 2-2/((G:ℝ)+1) := by
        simpa [Nat.cast_add] using sum_range_sub' (fun i : ℕ => (2:ℝ)/((i:ℝ)+1)) G
      _ ≤ _ := sub_le_self _ (by positivity)
  have hh := harmonic_le_one_add_log G
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  unfold divWeight
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ Ioc 0 G, ((H:ℝ)*(1/d/d)+(d:ℝ)⁻¹) := by
      refine sum_le_sum fun d hd => ?_
      have h0 := (mem_Ioc.mp hd).1
      have dr : (0:ℝ) < d := by exact_mod_cast h0
      rw [← sum_div,range_row,interval_hit]
      have h1 : (((A+H)/d-A/d:ℕ):ℝ) ≤ ((H/d:ℕ):ℝ)+1 := by exact_mod_cast (floor_error A H d h0).2
      have h2 : ((H/d:ℕ):ℝ) ≤ (H:ℝ)/d := by rw [le_div_iff₀ dr]; exact_mod_cast Nat.div_mul_le_self H d
      exact (div_le_div_of_nonneg_right (h1.trans (add_le_add_left h2 _)) dr.le).trans (le_of_eq (by ring))
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,mul_comm (2:ℝ)]
      rw [show Ioc 0 G = Icc 1 G by ext; simp; omega] at hsq ⊢
      exact add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity)) hh
end
end TrianglePrimitive
#print axioms TrianglePrimitive.dw_mul
#print axioms TrianglePrimitive.dw_average

