import PetrowYoungBlueCharCRT
import PetrowYoungBlueOddPowerWeights
open Finset Polynomial PetrowYoungGeneral PetrowYoungMoment PetrowYoungWeights PetrowYoungLocal
open scoped Classical
namespace PetrowYoungCRT
noncomputable section
set_option maxHeartbeats 900000
def term {q r B:ℕ} (χ:DirichletCharacter ℂ q) (v:Positions r→Fin B) (x:ZMod q):ℂ:=
  χ (∏ j:Fin r,(x-((v (.inl j)).val:ZMod q)))/χ (∏ j:Fin r,(x-((v (.inr j)).val:ZMod q)))
theorem as_terms {q r B:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (v:Positions r→Fin B):
    corrQ χ v=∑ x:ZMod q,term χ v x:=by
  simp only [corrQ,term,sh,shiftedProd,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
theorem factor {m n r B:ℕ} [NeZero m] [NeZero n] [NeZero (m*n)] (h:m.Coprime n)
    (χ:DirichletCharacter ℂ (m*n)) (v:Positions r→Fin B):
    corrQ χ v=corrQ (leftChar h χ) v*corrQ (rightChar h χ) v:=by
  let e:=ZMod.chineseRemainder h
  let red₁:ZMod (m*n)→+*ZMod m:=(RingHom.fst _ _).comp e.toRingHom
  let red₂:ZMod (m*n)→+*ZMod n:=(RingHom.snd _ _).comp e.toRingHom
  have ht (x:ZMod (m*n)):term χ v x=term (leftChar h χ) v (e x).1*term (rightChar h χ) v (e x).2:=by
    unfold term
    rw [split_apply h χ (∏ j:Fin r,(x-((v (.inl j)).val:ZMod (m*n)))),split_apply h χ (∏ j:Fin r,(x-((v (.inr j)).val:ZMod (m*n))))]
    change (leftChar h χ) (red₁ _) * (rightChar h χ) (red₂ _) / ((leftChar h χ) (red₁ _) * (rightChar h χ) (red₂ _))=
      (leftChar h χ) (∏ j:Fin r,(red₁ x-_)) / (leftChar h χ) (∏ j:Fin r,(red₁ x-_)) * ((rightChar h χ) (∏ j:Fin r,(red₂ x-_)) / (rightChar h χ) (∏ j:Fin r,(red₂ x-_)))
    simp only [map_prod,map_sub,map_natCast];ring
  simp only [as_terms]
  rw [Finset.sum_congr rfl (fun x _=>ht x)]
  let F (z:ZMod m×ZMod n):=term (leftChar h χ) v z.1*term (rightChar h χ) v z.2
  change (∑ x:ZMod (m*n),F (e x))=_
  have he:(∑ x:ZMod (m*n),F (e x))=∑ z:ZMod m×ZMod n,F z:=e.toEquiv.sum_comp F
  rw [he,Fintype.sum_prod_type]
  simp only [F,←mul_sum,←sum_mul]

lemma gcd_weight {m n:ℕ} (h:m.Coprime n) (a:ℕ):m.gcd a*n.gcd a≤(m*n).gcd a:=by
  by_cases ha:a=0
  · simp [ha]
  have hc:(m.gcd a).Coprime (n.gcd a):=h.of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero ha)) (Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)) (hc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)))

def Good (q:ℕ) [NeZero q] (r:ℕ) (K:ℝ):Prop:=
  ∀ (B:ℕ) (χ:DirichletCharacter ℂ q),χ.IsPrimitive → ∀ v:Positions r→Fin B,∀ i,(∀ j,j≠i→v j≠v i)→
    ‖corrQ χ v‖≤K*Real.sqrt (q:ℝ)*(∏ j∈univ.erase i,w q (v i) (v j):ℕ)
theorem good_mul {m n r:ℕ} [NeZero m] [NeZero n] [NeZero (m*n)] (h:m.Coprime n)
    {K L:ℝ} (hK:0≤K) (hL:0≤L) (hm:Good m r K) (hn:Good n r L):Good (m*n) r (K*L):=by
  intro B χ hc v i hi
  obtain ⟨h1,h2⟩:=primitive_factors h χ hc
  have H:=mul_le_mul (hm B (leftChar h χ) h1 v i hi) (hn B (rightChar h χ) h2 v i hi) (norm_nonneg _) (by positivity)
  rw [←norm_mul,←factor] at H
  have hJ:(∏ j∈univ.erase i,w m (v i) (v j))*(∏ j∈univ.erase i,w n (v i) (v j))≤∏ j∈univ.erase i,w (m*n) (v i) (v j):=by
    rw [←prod_mul_distrib];apply prod_le_prod';intro j hj
    simp only [w,if_neg (hi j (mem_erase.mp hj).1)]
    exact gcd_weight h _
  have hcst:0≤(K*L)*Real.sqrt ((m*n:ℕ):ℝ):=by positivity
  apply H.trans
  calc
    _ = (K*L)*Real.sqrt ((m*n:ℕ):ℝ)*(((∏ j∈univ.erase i,w m (v i) (v j))*(∏ j∈univ.erase i,w n (v i) (v j)):ℕ):ℝ):=by
      rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),Nat.cast_mul];ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (by exact_mod_cast hJ) hcst
end
end PetrowYoungCRT
#print axioms PetrowYoungCRT.factor
#print axioms PetrowYoungCRT.good_mul