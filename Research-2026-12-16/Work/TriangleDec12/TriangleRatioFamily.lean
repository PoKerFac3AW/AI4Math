import TriangleDivMean
open Finset TriangleTail
namespace TrianglePrimitive
noncomputable section

theorem ratio_one (M T P G r b : ℕ) (w : Row → ℝ)
    (hr : 0 < r) (hb : 0 < b) (ht : 1 ≤ T) (hm : M ≤ T)
    (hw : ∀ x ∈ ratioRows M P G r b, |w x| ≤ 1) :
    |∑ x ∈ ratioRows M P G r b, w x * Real.log x.2.1 * Real.log x.2.2| ≤
      ((r:ℝ)*T)/(P+1)*G*divWeight G (r*M)*Real.log T^2 := by
  have lg := dw_pos G (r*M)
  have lt := Real.log_nonneg (by exact_mod_cast ht : (1:ℝ) ≤ T)
  have div : ((r*M/(P+1):ℕ):ℝ) ≤ ((r:ℝ)*T)/(P+1) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_mul_le_self (r*M) (P+1)).trans (Nat.mul_le_mul_left r hm)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ ratioRows M P G r b, Real.log T^2 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨⟨_,hp,hq⟩,hp',hq',_⟩ := (show (x.1 < M+1 ∧ x.2.1 < M+1 ∧ x.2.2 < M+1) ∧
          x.2.1 ∈ primesAbove P x.1 ∧ x.2.2 ∈ primesAbove P (M-x.1) ∧ _ from by
        simpa only [ratioRows,mem_filter,mem_product,mem_range] using hx)
      have logb (d : ℕ) (hd : d.Prime) (hd' : d < M+1) : |Real.log d| ≤ Real.log T := by
        have h : (1:ℝ) ≤ d := by exact_mod_cast hd.pos
        rw [abs_of_nonneg (Real.log_nonneg h)]
        exact Real.log_le_log (by linarith) (by exact_mod_cast (Nat.le_of_lt_succ hd').trans hm)
      rw [abs_mul,abs_mul,sq]
      exact mul_le_mul (by simpa using mul_le_mul (hw x hx) (logb _ (mem_filter.mp hp').2 hp) (abs_nonneg _) zero_le_one)
        (logb _ (mem_filter.mp hq').2 hq) (abs_nonneg _) lt
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply (ratio_refined M P G r b hr hb).trans
      gcongr


theorem ratio_family (A H T P G R B : ℕ) (w : ℕ → ℕ → ℕ → Row → ℝ)
    (ht : 1 ≤ T) (hs : A+H ≤ T)
    (hw : ∀ r b M x, |w r b M x| ≤ 1) :
    (∑ r ∈ Ioc 0 R, ∑ b ∈ Ioc 0 B, |ratioSum (Ioc A (A+H)) P G r b (w r b)|) ≤
      (R:ℝ)*T/(P+1)*G*Real.log T^2*B*(2*H+(1+Real.log G))*(2*R+(1+Real.log G)) := by
  let C := (R:ℝ)*T/(P+1)*G*Real.log T^2
  have cp : 0 ≤ C := by unfold C; positivity
  have av := dw_average G 0 R
  rw [zero_add] at av
  have avh := dw_average G A H
  have hh := (sum_nonneg (s:=Ioc A (A+H)) (fun m _ => dw_pos G m)).trans avh
  calc
    _ ≤ ∑ r ∈ Ioc 0 R, ∑ _b ∈ Ioc 0 B, ∑ m ∈ Ioc A (A+H), C * divWeight G r * divWeight G m := by
      refine sum_le_sum fun r hr => sum_le_sum fun b hb => ?_
      unfold ratioSum
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun m hm => ?_
      apply (ratio_one m T P G r b (w r b m) (mem_Ioc.mp hr).1 (mem_Ioc.mp hb).1 ht
        ((mem_Ioc.mp hm).2.trans hs) (fun x _ => hw r b m x)).trans
      have hR : (r:ℝ) ≤ R := by exact_mod_cast (mem_Ioc.mp hr).2
      have h0 := dw_pos G (r*m)
      calc
        _ ≤ (R:ℝ)*T/(P+1)*G*(divWeight G r * divWeight G m)*Real.log T^2 := by
          have := dw_mul G r m
          have := dw_pos G r
          have := dw_pos G m
          gcongr
        _ = _ := by unfold C; ring
    _ = C * B * (∑ m ∈ Ioc A (A+H), divWeight G m) * (∑ r ∈ Ioc 0 R, divWeight G r) := by
      simp only [← mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
      conv_rhs => rw [mul_sum]
      apply sum_congr rfl
      intros; ring
    _ ≤ _ := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left avh (by positivity : 0 ≤ C * B)) av
        (sum_nonneg fun m _ => dw_pos G m) (by change 0 ≤ C * B * _; positivity)
end
end TrianglePrimitive
#print axioms TrianglePrimitive.ratio_family


namespace TrianglePrimitive
noncomputable section

theorem family_budget (A H T P G R : ℕ) (w : ℕ → ℕ → ℕ → Row → ℝ)
    (ht : 1 ≤ T) (hg : 1 ≤ G) (hs : A+H ≤ T)
    (hw : ∀ r b M x, |w r b M x| ≤ 1)
    (hh : 1+Real.log G ≤ (H:ℝ)) (hr : 1+Real.log G ≤ (R:ℝ))
    (size : 9*(R:ℝ)^3*G*H*Real.log T ≤ (P:ℝ)+1) :
    (∑ r ∈ Ioc 0 R, ∑ b ∈ Ioc 0 R, |ratioSum (Ioc A (A+H)) P G r b (w r b)|) ≤ (T:ℝ)*Real.log T := by
  have lt := Real.log_nonneg (by exact_mod_cast ht : (1:ℝ) ≤ T)
  have lg := Real.log_nonneg (by exact_mod_cast hg : (1:ℝ) ≤ G)
  apply (ratio_family A H T P G R R w ht hs hw).trans
  calc
    _ ≤ (R:ℝ)*T/(P+1)*G*Real.log T^2*R*(2*H+H)*(2*R+R) := by gcongr
    _ = (9*(R:ℝ)^3*G*H*Real.log T)*(T*Real.log T)/(P+1) := by ring
    _ ≤ ((P:ℝ)+1)*(T*Real.log T)/(P+1) := by gcongr
    _ = _ := by field_simp
end
end TrianglePrimitive
#print axioms TrianglePrimitive.family_budget
