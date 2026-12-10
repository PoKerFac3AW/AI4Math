import PetrowYoungBlueStepanovSquare
open Finset Polynomial PetrowYoungField
open scoped Classical
namespace PetrowYoungStepanov
noncomputable section
set_option maxHeartbeats 900000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
theorem support (b c d:F):Fintype.card F≤(univ.filter (fun x:F=>ratio b c d x≠0)).card+4:=by
  classical
  let E:Finset F:={0,-b,-c,-d}
  have en:E.card≤4:=by
    unfold E
    calc
      _ ≤ _ := card_insert_le ..
      _ ≤ _ := Nat.add_le_add_right (card_insert_le ..) _
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le ..) _) _
      _ = 4:=by simp
  have hi:(univ.filter (fun x:F=>¬ratio b c d x≠0))⊆E:=by
    intro x hx
    by_contra hn
    simp [E] at hn
    rcases hn with ⟨h0,hb,hc,hd⟩
    have hh:ratio b c d x≠0:=by
      unfold ratio fpoly hpoly
      simp only [eval_mul,eval_add,eval_X,eval_C]
      exact div_ne_zero (mul_ne_zero h0 (by simpa only [ne_eq,add_eq_zero_iff_eq_neg] using hb)) (mul_ne_zero (by simpa only [ne_eq,add_eq_zero_iff_eq_neg] using hc) (by simpa only [ne_eq,add_eq_zero_iff_eq_neg] using hd))
    exact (mem_filter.mp hx).2 hh
  have he:=card_filter_add_card_filter_not (s:=univ) (fun x:F=>ratio b c d x≠0)
  rw [card_univ] at he
  have h:=(card_le_card hi).trans en
  omega

theorem character_sqrt {p n s L m:ℕ} [Fact p.Prime] [CharP F p]
    (hcard:Fintype.card F=s^2) (eq:s^2=p^n) (he:s^2=m*L+1) (hm:2≤m)
    {b c d:F} (hb:b≠0) (hc:c≠0) (hd:d≠0) (χ:MulChar F ℂ) (hχ:χ≠1)
    (horder:∀y:Fˣ,χ ((y:F)^m)=1):
    ‖∑ x:F,χ (ratio b c d x)‖≤(4+128*(m:ℝ)^3)*s:=by
  have h:=from_upper_twists m (ratio b c d) χ hχ horder ((s:ℝ)^2+128*m^3*s) (fun z=>by
    exact_mod_cast square_twists hcard eq he hm hb hc hd z)
  have hh:=support b c d
  rw [hcard] at hh
  have hh':(s:ℝ)^2≤((univ.filter (fun x:F=>ratio b c d x≠0)).card:ℝ)+4:=by exact_mod_cast hh
  have hsp:s≠0:=by intro e;subst s;simp at he
  have hs:(1:ℝ)≤s:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hsp
  linarith
end
end PetrowYoungStepanov
#print axioms PetrowYoungStepanov.character_sqrt