import PetrowYoungBlueGeneralAmplify
open Finset Polynomial PetrowYoungMoment PetrowYoungLocal PetrowYoungFourth PetrowYoungGeneral PetrowYoungBalancedDigit
open scoped Classical
namespace PetrowYoungOddComplete
noncomputable section
set_option maxHeartbeats 780000
theorem shifted_corr {p k B:ℕ} [Fact p.Prime] (hk:0<k) (h2:(2:ZMod p)≠0)
    [NeZero (p^k)] [NeZero (p^k*p)] [NeZero ((p^k)^2*p)] (hB:B≤p)
    (χ:DirichletCharacter ℂ ((p^k)^2*p)) (hc:χ.IsPrimitive) (v:Positions 2→Fin B) (hv:¬exceptional v):
    ‖corrQ χ v‖≤2*Real.sqrt (((p^k)^2*p:ℕ):ℝ):=by
  let Q:=(p^k)^2*p
  let A (j:Fin 2):ZMod Q:=(v (.inl j)).val
  let D (j:Fin 2):ZMod Q:=(v (.inr j)).val
  let π:ZMod Q→+*ZMod p:=ZMod.castHom (dvd_mul_left p ((p^k)^2)) _
  have hd:π (A 0+A 1)≠π (D 0+D 1) ∨ π (A 0*A 1)≠π (D 0*D 1):=by
    by_contra! H;apply reduced_solitary hB v hv
    have h (x y:ZMod p):(X-C x)*(X-C y)=X^2-C (x+y)*X+C (x*y):=by simp;ring
    simp only [shiftedProd,Fin.prod_univ_two,h]
    have h1:=H.1;have h2':=H.2
    simp only [A,D,map_add,map_mul,map_natCast] at h1 h2'
    rw [h1,h2']
  have ht:=complete hk h2 χ hc (A 0) (A 1) (D 0) (D 1) hd
  simpa only [corrQ,sh,shiftedProd,Fin.prod_univ_two,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,quad,A,D] using ht
theorem quartic {p k B:ℕ} [Fact p.Prime] (hk:0<k)
    [NeZero (p^k)] [NeZero (p^k*p)] [NeZero ((p^k)^2*p)] (hB:B≤p)
    (χ:DirichletCharacter ℂ ((p^k)^2*p)) (hc:χ.IsPrimitive):
    (∑ x:ZMod ((p^k)^2*p), ‖∑ j:Fin B,χ (x-sh (p:=(p^k)^2*p) j)‖^4)≤
    2*Real.sqrt (((p^k)^2*p:ℕ):ℝ)*(B:ℝ)^4+16*(B:ℝ)^2*((p^k)^2*p:ℕ):=by
  let Q:=(p^k)^2*p
  apply (momentQ (r:=2) χ).trans
  by_cases hp:p=2
  · have b2:B≤2:=hp ▸ hB
    calc
      _ ≤ ∑ _v:Positions 2→Fin B,(Q:ℝ) :=sum_le_sum (fun v _=>trivialQ χ v)
      _ = (B:ℝ)^4*Q :=by simp [Positions]
      _ ≤ _ := by
        have h:(B:ℝ)^4≤16*(B:ℝ)^2:=by interval_cases B <;> norm_num
        exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg Q)).trans (le_add_of_nonneg_left (by positivity))
  · have h2:(2:ZMod p)≠0:=by
      change ((2:ℕ):ZMod p)≠0;rw [ne_eq,ZMod.natCast_eq_zero_iff];intro hd
      have :=Nat.le_of_dvd (by decide:0<2) hd;have :=(Fact.out:p.Prime).two_le;omega
    let E:=(univ:Finset (Positions 2→Fin B)).filter exceptional
    have he:(∑ v:Positions 2→Fin B, if exceptional v then (Q:ℝ) else 0)=E.card*(Q:ℝ):=by rw [←sum_filter];simp [E]
    have hcard:(E.card:ℝ)≤16*(B:ℝ)^2:=by exact_mod_cast exceptional_count 2 B (by decide)
    calc
      _ ≤ ∑ v:Positions 2→Fin B, (2*Real.sqrt (Q:ℝ)+(if exceptional v then (Q:ℝ) else 0)):=by
        apply sum_le_sum;intro v _
        by_cases hv:exceptional v
        · rw [if_pos hv];exact (trivialQ χ v).trans (le_add_of_nonneg_left (by positivity))
        · rw [if_neg hv,add_zero];exact shifted_corr hk h2 hB χ hc v hv
      _ = (B:ℝ)^4*(2*Real.sqrt (Q:ℝ))+(E.card:ℝ)*Q:=by rw [sum_add_distrib,he];simp [Positions]
      _ ≤ _ := by
        have hh:=mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg Q)
        dsimp only [Q] at *;linarith only [hh]
end
end PetrowYoungOddComplete
#print axioms PetrowYoungOddComplete.quartic