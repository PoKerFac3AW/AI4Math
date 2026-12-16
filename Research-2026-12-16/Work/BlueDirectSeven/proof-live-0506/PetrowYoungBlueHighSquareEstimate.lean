import PetrowYoungBlueHighHasseParams
import PetrowYoungBlueFiniteFieldUpper
open Finset Polynomial PetrowYoungField
open scoped Classical
namespace PetrowYoungHigh
noncomputable section
set_option maxHeartbeats 1100000
variable {r:ℕ} {F:Type*} [Field F] [Fintype F] [DecidableEq F]
def ratio (a b:Fin r→F) (x:F):F:=(block a).eval x/(block b).eval x
lemma point_bound {L m:ℕ} (hcard:Fintype.card F=m*L+1) (hm:0<m) (a b:Fin r→F) (z:Fˣ):
    twistCount m (ratio a b) z≤m*(goodPoints L a b ((z:F)^L)).card:=by
  let T:=goodPoints L a b ((z:F)^L)
  let W (x:F):=(univ:Finset Fˣ).filter (fun y:Fˣ=>(z:F)*(y:F)^m=ratio a b x)
  have hy (x:F) (y:Fˣ) (e:(z:F)*(y:F)^m=ratio a b x):x∈T:=by
    have hne:ratio a b x≠0:=e ▸ mul_ne_zero z.ne_zero (pow_ne_zero _ y.ne_zero)
    have hh:(block b).eval x≠0:=by intro h;apply hne;simp [ratio,h]
    have hf:(block a).eval x≠0:=by intro h;apply hne;simp [ratio,h]
    have ep:((y:F)^m)^L=1:=by
      rw [←pow_mul,show m*L=Fintype.card F-1 by omega]
      exact FiniteField.pow_card_sub_one_eq_one _ y.ne_zero
    have e':(ratio a b x)^L=(z:F)^L:=by rw [←e,mul_pow,ep,mul_one]
    apply mem_filter.mpr;refine ⟨mem_univ _,by simpa [tot] using mul_ne_zero hf hh,?_⟩
    change ((block a).eval x/(block b).eval x)^L=(z:F)^L at e'
    rw [div_pow] at e';exact (div_eq_iff (pow_ne_zero L hh)).mp e'
  have ub (x:F):(W x).card≤m:=by
    let S:Finset F:=(nthRoots m (ratio a b x/(z:F))).toFinset
    have h:(W x).card≤S.card:=by
      apply card_le_card_of_injOn (fun v:Fˣ=>(v:F))
      · intro y h;apply Multiset.mem_toFinset.mpr;apply (mem_nthRoots hm).mpr
        apply (eq_div_iff z.ne_zero).mpr;rw [mul_comm];exact (mem_filter.mp h).2
      · intro y _ y' _ hh;exact Units.ext hh
    exact h.trans ((Multiset.toFinset_card_le _).trans (card_nthRoots ..))
  have ez (x:F) (hx:x∉T):(W x).card=0:=by
    rw [card_eq_zero];apply eq_empty_iff_forall_notMem.mpr;intro y hy';exact hx (hy x y (mem_filter.mp hy').2)
  have e:twistCount m (ratio a b) (z:F)=∑ x:F,(W x).card:=by
    unfold twistCount;apply sum_congr rfl;intro x _;rw [←sum_filter];simp [W]
  rw [e,←sum_subset (subset_univ T) (fun x _ hx=>ez x hx)]
  exact (sum_le_sum (fun x _=>ub x)).trans_eq (by simp [T,mul_comm])

def loss (r m:ℕ):ℕ:=(r*m+2)*32*(2*r+1)*m+16*(2*r+1)*m^3
theorem square_twists {p n s L m:ℕ} [Fact p.Prime] [CharP F p]
    (hcard:Fintype.card F=s^2) (eq:s^2=p^n) (he:s^2=m*L+1) (hm:2≤m)
    (a b:Fin r→F) (i:Fin r) (hi:a i=0) (ha:∀j,j≠i→a j≠0) (hb:∀j,b j≠0) (z:Fˣ):
    twistCount m (ratio a b) z≤s^2+loss r m*s:=by
  have h:=point_bound (hcard.trans he) (by omega:0<m) a b z
  by_cases large:16*(2*r+1)*m^2≤s
  · obtain ⟨B,D,hl,hdq,dim,par⟩:=params hm large he
    have H:=h.trans (par _ (count_twist eq hcard he hl le_rfl hdq dim a b i hi ha hb _))
    exact H.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _)
  · have hN:(goodPoints L a b ((z:F)^L)).card≤s^2:=by
      have hz:=card_le_card (subset_univ (goodPoints L a b ((z:F)^L)))
      simpa only [card_univ,hcard] using hz
    apply h.trans ((Nat.mul_le_mul_left m hN).trans ?_)
    have hh:=Nat.mul_le_mul_right (m*s) (show s≤16*(2*r+1)*m^2 by omega)
    have hh':m*s^2≤16*(2*r+1)*m^3*s:=by nlinarith only [hh]
    apply hh'.trans;apply Nat.le_add_left_of_le
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

theorem support (a b:Fin r→F):Fintype.card F≤(univ.filter (fun x:F=>ratio a b x≠0)).card+2*r:=by
  have non (a:Fin r→F):block a≠0:=prod_ne_zero_iff.mpr (fun i _=>X_add_C_ne_zero (a i))
  have nz:tot a b≠0:=mul_ne_zero (non a) (non b)
  let U:=univ.filter (fun x:F=>¬ratio a b x≠0)
  have h:U⊆(tot a b).roots.toFinset:=by
    intro x hx;apply Multiset.mem_toFinset.mpr;apply (mem_roots nz).mpr
    have eq:ratio a b x=0:=not_not.mp (mem_filter.mp hx).2
    change (block a).eval x/(block b).eval x=0 at eq
    rcases div_eq_zero_iff.mp eq with hh|hh <;> simp [IsRoot,tot,hh]
  have card:U.card≤2*r:=(card_le_card h).trans (((Multiset.toFinset_card_le _).trans (card_roots' _)).trans (tot_deg a b))
  have he:=card_filter_add_card_filter_not (s:=univ) (fun x:F=>ratio a b x≠0)
  rw [card_univ] at he;rw [←he];exact Nat.add_le_add_left card _
theorem char_bound {p n s L m:ℕ} [Fact p.Prime] [CharP F p]
    (hcard:Fintype.card F=s^2) (eq:s^2=p^n) (he:s^2=m*L+1) (hm:2≤m)
    (a b:Fin r→F) (i:Fin r) (hi:a i=0) (ha:∀j,j≠i→a j≠0) (hb:∀j,b j≠0)
    (χ:MulChar F ℂ) (hχ:χ≠1) (horder:∀y:Fˣ,χ ((y:F)^m)=1):
    ‖∑x:F,χ (ratio a b x)‖≤(2*(r:ℝ)+loss r m)*s:=by
  have h:=from_upper_twists m (ratio a b) χ hχ horder ((s:ℝ)^2+loss r m*s) (fun z=>by
    exact_mod_cast square_twists hcard eq he hm a b i hi ha hb z)
  have hh:=support a b
  rw [hcard] at hh
  have hh':(s:ℝ)^2≤((univ.filter (fun x:F=>ratio a b x≠0)).card:ℝ)+2*r:=by exact_mod_cast hh
  have hsp:s≠0:=by intro e;subst s;simp at he
  have hs:(1:ℝ)≤s:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hsp
  nlinarith only [h,hh',mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg r)]
end
end PetrowYoungHigh
#print axioms PetrowYoungHigh.char_bound