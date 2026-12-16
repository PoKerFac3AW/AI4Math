import BluePu
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical BlueMobius
namespace TriangleSpectrum
noncomputable section

def groupMass (N X M h p : ℕ) :=
  ∑ u ∈ Icc 1 (N/p), ∑ v ∈ Icc 1 (N/p), |packCv N X M h (p*u) (p*v)|

lemma group_bound (N X M h p : ℕ) (hp : p.Prime) (hs : N < p^2) (hm : 1 ≤ M) (hx : 2*h ≤ X) :
    groupMass N X M h p ≤ (∑ u ∈ Icc 1 (N/p), puCost N p u)^2 * (M*totalCollision p h M) := by
  unfold groupMass
  rw [sq,sum_mul_sum,sum_mul]
  refine sum_le_sum fun u hu => ?_
  rw [sum_mul]
  refine sum_le_sum fun v hv => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (pulse_pair M p h hp.pos hm)
    (by unfold puCost; positivity))
  unfold packCv cv
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul,mul_mul_mul_comm (puCost N p u)]
  exact mul_le_mul (packet_toll N X p u h i hp (mem_Icc.mp hu).1 (ps_coprime _ _ _ hp hs hu) hx)
    (packet_toll N X p v h (M-i) hp (mem_Icc.mp hv).1 (ps_coprime _ _ _ hp hs hv) hx)
    (abs_nonneg _) (mul_nonneg (by unfold puCost; positivity) (pulse_nonneg _ _ _))

theorem orbit_mass (N X M h G : ℕ) (hg : N < G^2) (hs : N^2*h ≤ G^3)
    (hh : 0 < h) (hm : 1 ≤ M) (hmn : M ≤ N) (hx : 2*h ≤ X) :
    (∑ p ∈ bigP N G, groupMass N X M h p) ≤
      3920*Real.exp 6*N*h*(1+Real.log N) := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<h)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ bigP N G, 196*Real.exp 6*N*(totalCollision p h M / p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,prime,ge⟩ := mem_filter.mp hp
      have hp0 := prime.pos
      have hg' := hg.trans_le (Nat.pow_le_pow_left ge 2)
      have hc : 0 ≤ totalCollision p h M :=
        sum_nonneg fun s _ => sum_nonneg fun t _ => add_nonneg (by norm_num) (collision_nonneg _ _ _ _)
      apply (mul_le_mul_of_nonneg_left (group_bound N X M h p prime hg' hm hx)
        (Nat.cast_nonneg h)).trans
      have e := pu_energy N p prime hg'
      have a : ((N:ℝ)^2*h) ≤ (p:ℝ)^3 := by exact_mod_cast hs.trans (Nat.pow_le_pow_left ge 3)
      let A := (∑ u ∈ Icc 1 (N/p), puCost N p u)^2
      have v : (h:ℝ)*A*p ≤ 196*Real.exp 6 := by
        apply le_of_mul_le_mul_right _ (show (0:ℝ)<(p:ℝ)^3 by positivity)
        have w := mul_le_mul_of_nonneg_left a (show 0 ≤ 196*Real.exp 6 by positivity)
        unfold A
        linarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) h)]
      have y := mul_le_mul v (Nat.cast_le.mpr hmn : (M:ℝ) ≤ N)
        (Nat.cast_nonneg _) (by positivity)
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      unfold A at y
      linarith [mul_le_mul_of_nonneg_right y hc]
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (weighted_collision N G h M hg hmn (by omega))
        (by positivity : 0 ≤ 196*Real.exp 6*N)).trans
      exact le_of_eq (by ring)

end
end TriangleSpectrum
#print axioms TriangleSpectrum.orbit_mass
