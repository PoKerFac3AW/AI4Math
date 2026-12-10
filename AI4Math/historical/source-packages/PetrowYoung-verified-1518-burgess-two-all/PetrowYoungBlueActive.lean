import PetrowYoungBlueHensel
open Finset Polynomial PetrowYoungLocal PetrowYoungStationary PetrowYoungHensel PetrowYoungMoment
open scoped Classical
namespace PetrowYoungFourth
noncomputable section
set_option maxHeartbeats 720000
/-- The stationary-root budget may discard all nonunits before counting:
essential when numerator and denominator have a common shift. -/
theorem active_budget {m:ℕ} [NeZero m] [NeZero (m^2)] (hm:1<m)
    (χ:DirichletCharacter ℂ (m^2)) (hc:χ.IsPrimitive) (F G:(ZMod (m^2))[X]) :
    ‖∑ x:ZMod (m^2), χ (F.eval x)/χ (G.eval x)‖ ≤
      ((univ.filter fun b:ZMod m => ((F.derivative*G-F*G.derivative).map (red m)).eval b=0 ∧ IsUnit ((F.map (red m)).eval b) ∧ IsUnit ((G.map (red m)).eval b)).card:ℝ)*m := by
  classical
  let W := (F.derivative*G-F*G.derivative).map (red m)
  let f (x:ZMod (m^2)) := χ (F.eval x)/χ (G.eval x)
  let J (b:ZMod m) := univ.filter (fun x : ZMod (m^2) => red m x = b)
  let S (b:ZMod m) := ∑ x ∈ J b, f x
  let B := univ.filter fun b:ZMod m => W.eval b=0 ∧ IsUnit ((F.map (red m)).eval b) ∧ IsUnit ((G.map (red m)).eval b)
  have hsplit : ∑ b:ZMod m, S b = ∑ x, f x := sum_fiberwise _ _ _
  have hcancel b (hb:¬ (W.eval b=0 ∧ IsUnit ((F.map (red m)).eval b) ∧ IsUnit ((G.map (red m)).eval b))) : S b=0 := by
    let u : ZMod (m^2) := b.val
    have hu : red m u=b := by change red m (b.val:ZMod (m^2))=b;rw [map_natCast,ZMod.natCast_zmod_val]
    have same (P:(ZMod (m^2))[X]) (x:ZMod (m^2)) (hx:x∈J b) : IsUnit (P.eval x) ↔ IsUnit (P.eval u) := by
      rw [←unit_red_iff (P.eval x),←unit_red_iff (P.eval u)]
      rw [←Polynomial.eval_map_apply,←Polynomial.eval_map_apply,(mem_filter.mp hx).2,hu]
    by_cases hF : IsUnit (F.eval u)
    · by_cases hG : IsUnit (G.eval u)
      · have hnot : W.eval b≠0 := by
          intro hz;apply hb
          refine ⟨hz,?_,?_⟩
          · rw [←hu,Polynomial.eval_map_apply]; exact (unit_red_iff _).mpr hF
          · rw [←hu,Polynomial.eval_map_apply]; exact (unit_red_iff _).mpr hG
        have hv := vanish_of_W hm χ hc F G u hF hG (by
          rw [←hu] at hnot
          simpa only [W,Polynomial.eval_map_apply,Polynomial.eval_sub,Polynomial.eval_mul] using hnot)
        unfold S J f
        rw [sum_filter]
        simp_rw [←hu,red_eq_iff_mul_eq]
        exact hv
      · apply sum_eq_zero;intro x hx
        simp [f,χ.map_nonunit (fun h => hG ((same G x hx).mp h))]
    · apply sum_eq_zero;intro x hx
      simp [f,χ.map_nonunit (fun h => hF ((same F x hx).mp h))]
  have hm' (b) : ‖S b‖≤(m:ℝ) := by
    calc
      _ ≤ ∑ x∈J b, ‖f x‖ := norm_sum_le _ _
      _ ≤ ∑ _x∈J b, (1:ℝ) := sum_le_sum fun x _ => balanced_norm_le_one χ _ _
      _ = ((J b).card:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_fiber_le b
  have hcut : ∑ b∈B,S b=∑ b:ZMod m,S b := sum_subset (filter_subset ..) <| by
    intro b _ hb
    exact hcancel b (by simpa only [B,mem_filter,mem_univ,true_and] using hb)
  change ‖∑ x, f x‖ ≤ (B.card:ℝ)*m
  rw [←hsplit,←hcut]
  calc
    _ ≤ ∑ b∈B, ‖S b‖ := norm_sum_le _ _
    _ ≤ ∑ _b∈B, (m:ℝ) := sum_le_sum fun b _ => hm' b
    _ = _ := by simp
end
end PetrowYoungFourth
#print axioms PetrowYoungFourth.active_budget
