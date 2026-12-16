import TriangleRatio
open Classical Finset TriangleTail
namespace TrianglePrimitive
noncomputable section
def divWeight (G M : ℕ) : ℝ := ∑ d ∈ Ioc 0 G, hit d M / d
theorem slot_saving (M K G : ℕ) :
    (∑ g ∈ Ioc 0 G, ∑ k ∈ Ioc 0 K, ((slots M k g).card : ℝ)) ≤ (K:ℝ)*G*(divWeight G M) := by
  have dom (k g : ℕ) (hk : k ∈ Ioc 0 K) (hg : g ∈ Ioc 0 G) :
      ((slots M k g).card : ℝ) ≤ ∑ d ∈ Ioc 0 G, ((d:ℝ)*hit d M)*hit d k*hit d g := by
    by_cases hz : (slots M k g).card = 0
    · rw [hz,Nat.cast_zero]; exact sum_nonneg fun d _ => by unfold hit; split_ifs <;> positivity
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨p,hp⟩ := (mem_filter.mp hv).2
    have dv : k.gcd g ∣ M := by
      rw [← hp]; exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    apply le_trans (Nat.cast_le.mpr (slots_bound M k g (mem_Ioc.mp hk).1))
    have h := mem_Ioc.mp hg
    have mem : k.gcd g ∈ Ioc 0 G := mem_Ioc.mpr (show 0 < k.gcd g ∧ k.gcd g ≤ G from
      ⟨Nat.gcd_pos_of_pos_right k h.1,(Nat.le_of_dvd h.1 (Nat.gcd_dvd_right k g)).trans h.2⟩)
    apply le_trans _ (single_le_sum (f:=fun d : ℕ => ((d:ℝ)*hit d M)*hit d k*hit d g) (fun d _ => by unfold hit; split_ifs <;> positivity) mem)
    simp [hit,dv,Nat.gcd_dvd_left,Nat.gcd_dvd_right]
  calc
    _ ≤ ∑ g ∈ Ioc 0 G, ∑ k ∈ Ioc 0 K, ∑ d ∈ Ioc 0 G, ((d:ℝ)*hit d M)*hit d k*hit d g :=
      sum_le_sum fun g hg => sum_le_sum fun k hk => dom k g hk hg
    _ = ∑ d ∈ Ioc 0 G, ((d:ℝ)*hit d M)*((K/d:ℕ):ℝ)*((G/d:ℕ):ℝ) := by
      simp_rw [sum_comm (s:=Ioc 0 K) (t:=Ioc 0 G),← sum_mul,← mul_sum,multiples]
      rw [sum_comm]; simp_rw [← mul_sum,multiples]
    _ ≤ ∑ d ∈ Ioc 0 G, (K:ℝ)*G*(hit d M / d) := by
      refine sum_le_sum fun d hd => ?_
      unfold hit
      split
      · rw [mul_one,one_div,← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast (mem_Ioc.mp hd).1 : (0:ℝ)<d),mul_assoc _ _ (d:ℝ)]
        exact mul_le_mul (by exact_mod_cast Nat.mul_div_le K d) (by exact_mod_cast Nat.div_mul_le_self G d) (by positivity) (by positivity)
      · simp
    _ = _ := by rw [← mul_sum]; rfl
theorem ratio_refined (M P G r b : ℕ) (hr : 0 < r) (hb : 0 < b) : ((ratioRows M P G r b).card:ℝ) ≤
    ((r*M/(P+1):ℕ):ℝ)*G*(divWeight G (r*M)) := by
  let K := r*M/(P+1)
  let S := (Ioc 0 G).sigma fun g => (Ioc 0 K).sigma fun k => slots (r*M) k g
  have sub : Set.MapsTo (ratioCode M r b) (ratioRows M P G r b) S := by
    intro x hx
    obtain ⟨a,b,c,_⟩ := recoverRatio M P G r b hr hb x hx
    exact mem_sigma.mpr ⟨a,mem_sigma.mpr ⟨b,c⟩⟩
  have inj : Set.InjOn (ratioCode M r b) (ratioRows M P G r b) := by
    intro x hx y hy he
    have h := recoverRatio M P G r b hr hb x hx
    dsimp only at h
    rw [he] at h
    obtain ⟨_,bk,_,e,f,t⟩ := h
    obtain ⟨_,_,_,e',f',t'⟩ := recoverRatio M P G r b hr hb y hy
    have ep := Nat.eq_of_mul_eq_mul_left (mem_Ioc.mp bk).1 (Nat.add_right_cancel (e.trans e'.symm))
    rw [ep] at f t
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hr (f.symm.trans f')) (Prod.ext ep (Nat.eq_of_mul_eq_mul_left hr (t.symm.trans t')))
  have hc : (ratioRows M P G r b).card ≤ S.card := card_le_card_of_injOn _ sub inj
  unfold S at hc
  simp only [card_sigma] at hc
  apply le_trans _ (slot_saving (r*M) K G)
  exact_mod_cast hc
end
end TrianglePrimitive
#print axioms TrianglePrimitive.ratio_refined
