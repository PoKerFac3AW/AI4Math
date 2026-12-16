import PetrowYoungBlueOddRootCount
open Finset Polynomial PetrowYoungOddDepth PetrowYoungHensel PetrowYoungBalancedDigit
open scoped Classical
namespace PetrowYoungOddComplete
noncomputable section
set_option maxHeartbeats 1000000
theorem complete {p k:ℕ} [hp:Fact p.Prime] (hk:0<k) (h2:(2:ZMod p)≠0)
    [NeZero (p^k)] [NeZero (p^k*p)] [NeZero ((p^k)^2*p)]
    (χ:DirichletCharacter ℂ ((p^k)^2*p)) (hc:χ.IsPrimitive) (a b c d:ZMod ((p^k)^2*p))
    (hd:let π:=ZMod.castHom (dvd_mul_left p ((p^k)^2)) (ZMod p);π (a+b)≠π (c+d) ∨ π (a*b)≠π (c*d)) :
    ‖∑ x:ZMod ((p^k)^2*p),χ (quad a b x)/χ (quad c d x)‖≤2*Real.sqrt (((p^k)^2*p:ℕ):ℝ):=by
  let s:=p^k
  let M:=s*p
  let Q:=s^2*p
  let R:=ZMod Q
  let ρ:R→+*ZMod s:=ZMod.castHom (show s∣Q from ⟨M,by dsimp [Q,M];ring⟩) _
  let π:=down p k hk
  let θ:R→+*ZMod p:=ZMod.castHom (dvd_mul_left p (s^2)) _
  have comp (x:R):π (ρ x)=θ x:=by
    rw [←ZMod.natCast_zmod_val x,map_natCast,map_natCast,map_natCast]
  have hρ (z:ZMod s):ρ (z.val:R)=z:=by rw [map_natCast,ZMod.natCast_zmod_val]
  let f (x:R):=χ (quad a b x)/χ (quad c d x)
  let S (z:ZMod s):=∑ j:ZMod M,f ((z.val:R)+(s:R)*(j.val:R))
  let T:=univ.filter (fun z:ZMod s=>(W (ρ a) (ρ b) (ρ c) (ρ d)).eval z=0 ∧
    π (quad (ρ a) (ρ b) z)≠0 ∧ π (quad (ρ c) (ρ d) z)≠0)
  have hcount:T.card≤2:=count hk h2 (ρ a) (ρ b) (ρ c) (ρ d) (by
    rcases hd with hd|hd
    · left;change π (ρ a+ρ b)≠π (ρ c+ρ d);rw [←map_add,←map_add,comp,comp];exact hd
    · right;change π (ρ a*ρ b)≠π (ρ c*ρ d);rw [←map_mul,←map_mul,comp,comp];exact hd)
  have hq:Q=p^(2*k+1):=by dsimp [Q,s];rw [←pow_mul,show k*2=2*k by omega];exact (pow_succ p (2*k)).symm
  have hps:p∣s:=dvd_pow_self p hk.ne'
  have h0 (z:ZMod s):ρ (PetrowYoungBalancedDigit.slope a b (z.val:R)*quad c d (z.val:R))-
      ρ (quad a b (z.val:R)*PetrowYoungBalancedDigit.slope c d (z.val:R))=(W (ρ a) (ρ b) (ρ c) (ρ d)).eval z :=by
    simp only [eval_W,quad,PetrowYoungBalancedDigit.slope,map_mul,map_sub,map_ofNat,hρ]
  have hge (z:ZMod s) (c d:R):θ (quad c d (z.val:R))=π (quad (ρ c) (ρ d) z):=by
    rw [←comp];simp only [quad,map_mul,map_sub,hρ]
  have hU (z:ZMod s) (u v:R):IsUnit (quad u v (z.val:R)) ↔ π (quad (ρ u) (ρ v) z)≠0:=by
    rw [unit_reduction hp.out (by omega:0<2*k+1) hq θ,hge]
  have hkill (z:ZMod s) (hz:z∉T):S z=0:=by
    by_cases hf:IsUnit (quad a b (z.val:R))
    · by_cases hg:IsUnit (quad c d (z.val:R))
      · have hne:ρ (PetrowYoungBalancedDigit.slope a b (z.val:R)*quad c d (z.val:R))≠ρ (quad a b (z.val:R)*PetrowYoungBalancedDigit.slope c d (z.val:R)):=by
          intro hh;apply hz;apply mem_filter.mpr;refine ⟨mem_univ _,?_,(hU ..).mp hf,(hU ..).mp hg⟩
          rw [←h0,hh,sub_self]
        exact zero_fiber hp.out (NeZero.pos s) hps χ hc a b c d z.val hf hg hne
      · exact nonunit_fiber hp.out (by omega:0<2*k+1) hq hps χ a b c d z.val (Or.inr hg)
    · exact nonunit_fiber hp.out (by omega:0<2*k+1) hq hps χ a b c d z.val (Or.inl hf)
  have hnorm (z) (hz:z∈T):‖S z‖≤Real.sqrt (Q:ℝ):=by
    obtain ⟨hw,hf,hg⟩:=(mem_filter.mp hz).2
    have eq:=sub_eq_zero.mp ((h0 z).trans hw)
    have eq':θ (PetrowYoungBalancedDigit.slope a b (z.val:R)*quad c d (z.val:R))=θ (quad a b (z.val:R)*PetrowYoungBalancedDigit.slope c d (z.val:R)):=by
      simpa only [comp] using congrArg π eq
    have h:=fiber hp.out (NeZero.pos s) hps χ hc a b c d z.val ((hU ..).mpr hf) ((hU ..).mpr hg) h2 hd eq'
    exact (Real.le_sqrt_of_sq_le h)
  have eq:(∑ z:ZMod s,S z)=∑ x:R,f x:=by
    let e:=digits s M Q (by dsimp [Q,M];ring)
    have h:=Equiv.sum_comp e f
    rw [Fintype.sum_prod_type] at h
    change (∑ z:ZMod s,∑ j:ZMod M,f (((z.val+s*j.val:ℕ):R)))=∑ x:R,f x at h
    simpa only [S,Nat.cast_add,Nat.cast_mul] using h
  have hsub:(∑ z∈T,S z)=∑ z:ZMod s,S z:=sum_subset (subset_univ _) (fun z _ hz=>hkill z hz)
  change ‖∑ x:R,f x‖≤_
  rw [←eq,←hsub]
  calc
    _ ≤ ∑ z∈T,‖S z‖:=norm_sum_le _ _
    _ ≤ ∑ _z∈T,Real.sqrt (Q:ℝ):=sum_le_sum (fun z hz=>hnorm z hz)
    _ = (T.card:ℝ)*Real.sqrt (Q:ℝ):=by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (Real.sqrt_nonneg _)
end
end PetrowYoungOddComplete
#print axioms PetrowYoungOddComplete.complete