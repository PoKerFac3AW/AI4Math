import PetrowYoungBlueStepanovParams
import PetrowYoungBlueFiniteFieldUpper
open Finset Polynomial PetrowYoungField
open scoped Classical
namespace PetrowYoungStepanov
noncomputable section
set_option maxHeartbeats 1100000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
def ratio (b c d x:F):F:=(fpoly b).eval x/(hpoly c d).eval x
lemma point_bound {L m:ℕ} (hcard:Fintype.card F=m*L+1) (hm:0<m) (b c d:F) (z:Fˣ):
    twistCount m (ratio b c d) z≤m*(goodPoints L b c d ((z:F)^L)).card:=by
  let T:=goodPoints L b c d ((z:F)^L)
  let W (x:F):=(univ:Finset Fˣ).filter (fun y:Fˣ=>(z:F)*(y:F)^m=ratio b c d x)
  have hy (x:F) (y:Fˣ) (e:(z:F)*(y:F)^m=ratio b c d x):x∈T:=by
    have hne:ratio b c d x≠0:=e ▸ mul_ne_zero z.ne_zero (pow_ne_zero _ y.ne_zero)
    have hh:(hpoly c d).eval x≠0:=by intro h;apply hne;simp [ratio,h]
    have hf:(fpoly b).eval x≠0:=by intro h;apply hne;simp [ratio,h]
    have ep:((y:F)^m)^L=1:=by
      rw [←pow_mul,show m*L=Fintype.card F-1 by omega]
      exact FiniteField.pow_card_sub_one_eq_one _ y.ne_zero
    have e':(ratio b c d x)^L=(z:F)^L:=by rw [←e,mul_pow,ep,mul_one]
    apply mem_filter.mpr;refine ⟨mem_univ _,by simpa [dpoly] using mul_ne_zero hf hh,?_⟩
    change ((fpoly b).eval x/(hpoly c d).eval x)^L=(z:F)^L at e'
    rw [div_pow] at e';exact (div_eq_iff (pow_ne_zero L hh)).mp e'
  have ub (x:F):(W x).card≤m:=by
    let S:Finset F:=(nthRoots m (ratio b c d x/(z:F))).toFinset
    have h:(W x).card≤S.card:=by
      apply card_le_card_of_injOn (fun v:Fˣ=>(v:F))
      · intro y h;apply Multiset.mem_toFinset.mpr;apply (mem_nthRoots hm).mpr
        apply (eq_div_iff z.ne_zero).mpr;rw [mul_comm];exact (mem_filter.mp h).2
      · intro y _ y' _ hh;exact Units.ext hh
    exact h.trans ((Multiset.toFinset_card_le _).trans (card_nthRoots ..))
  have ez (x:F) (hx:x∉T):(W x).card=0:=by
    rw [card_eq_zero];apply eq_empty_iff_forall_notMem.mpr;intro y hy';exact hx (hy x y (mem_filter.mp hy').2)
  have e:twistCount m (ratio b c d) (z:F)=∑ x:F,(W x).card:=by
    unfold twistCount;apply sum_congr rfl;intro x _;rw [←sum_filter];simp [W]
  rw [e,←sum_subset (subset_univ T) (fun x _ hx=>ez x hx)]
  exact (sum_le_sum (fun x _=>ub x)).trans_eq (by simp [T,mul_comm])

theorem square_twists {p n s L m:ℕ} [Fact p.Prime] [CharP F p]
    (hcard:Fintype.card F=s^2) (eq:s^2=p^n) (he:s^2=m*L+1) (hm:2≤m)
    {b c d:F} (hb:b≠0) (hc:c≠0) (hd:d≠0) (z:Fˣ):
    twistCount m (ratio b c d) z≤s^2+128*m^3*s:=by
  have h:=point_bound (hcard.trans he) (by omega:0<m) b c d z
  by_cases large:16*m^2≤s
  · obtain ⟨B,D,hl,hdq,dim,par⟩:=parameters hm large he
    exact h.trans (par _ (count_twist eq hcard he hl le_rfl hdq dim hb hc hd _))
  · have hN:(goodPoints L b c d ((z:F)^L)).card≤s^2:=by
      have hz:=card_le_card (subset_univ (goodPoints L b c d ((z:F)^L)))
      simpa only [card_univ,hcard] using hz
    apply h.trans ((Nat.mul_le_mul_left m hN).trans ?_)
    have hh:=Nat.mul_le_mul_right (m*s) (show s≤16*m^2 by omega)
    nlinarith only [hh,Nat.zero_le (m^3*s),Nat.zero_le (s^2)]
end
end PetrowYoungStepanov
#print axioms PetrowYoungStepanov.square_twists