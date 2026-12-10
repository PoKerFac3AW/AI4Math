import PetrowYoungBlueOddPowerContent
import PetrowYoungBlueAllWeights
open Finset Polynomial PetrowYoungContent PetrowYoungLocal PetrowYoungMoment PetrowYoungWeights PetrowYoungGeneral PetrowYoungBalancedDigit PetrowYoungAllSquare
open scoped Classical
namespace PetrowYoungCoalesced
noncomputable section
set_option maxHeartbeats 850000
private theorem pair_le {I:Type*} [DecidableEq I] [Fintype I] (f:I→ℕ) (i j k:I)
    (hj:j≠i) (hk:k≠i) (hjk:j≠k) (hf:∀t,t≠i→1≤f t) :
    f j*f k≤ ∏ t∈univ.erase i,f t := by
  have hs : ({j,k}:Finset I)⊆univ.erase i := by intro t ht;simp only [mem_insert,mem_singleton] at ht;rcases ht with rfl|rfl <;> simp [hj,hk]
  simpa [hjk] using (Finset.prod_le_prod_of_subset_of_one_le (f:=f) hs (fun t ht _=>hf t (mem_erase.mp ht).1))

theorem marked_odd {p k B:ℕ} [hp:Fact p.Prime] (hk:0<k)
    [NeZero (p^k)] [NeZero (p^k*p)] [NeZero ((p^k)^2*p)]
    (χ:DirichletCharacter ℂ ((p^k)^2*p)) (hc:χ.IsPrimitive) (v:Positions 2→Fin B)
    (i:Positions 2) (hi:∀ j,j≠i→v j≠v i):
    let m:=(p^k)^2*p
    ‖corrQ χ v‖≤48*Real.sqrt (m:ℝ)*(∏ j∈univ.erase i,w m (v i) (v j):ℕ):=by
  let m:=(p^k)^2*p
  have hm:0<m:=NeZero.pos m
  let a:ℕ:=(v (.inl 0)).val
  let b:ℕ:=(v (.inl 1)).val
  let c:ℕ:=(v (.inr 0)).val
  let d:ℕ:=(v (.inr 1)).val
  obtain ⟨g,hg,⟨u,hu⟩,⟨t,ht⟩,h⟩:=odd_content hk χ hc a b c d
  have he:‖corrQ χ v‖≤48*Real.sqrt (m:ℝ)*g:=by
    simpa only [corrQ,sh,shiftedProd,Fin.prod_univ_two,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,quad,a,b,c,d,m,Int.cast_natCast] using h
  have hl (x:ℕ) (hx:((x:ℤ)-a)*((x:ℤ)-b)=0) : (g:ℤ)∣((x:ℤ)-c)*((x:ℤ)-d) := by
    refine ⟨-((x:ℤ)*u+t),?_⟩;linear_combination hx-(x:ℤ)*hu-ht
  have hr (x:ℕ) (hx:((x:ℤ)-c)*((x:ℤ)-d)=0) : (g:ℤ)∣((x:ℤ)-a)*((x:ℤ)-b) := by
    refine ⟨(x:ℤ)*u+t,?_⟩;linear_combination hx+(x:ℤ)*hu+ht
  let f (j:Positions 2):=w m (v i) (v j)
  have ht' (j) (hj:j≠i) : 1≤f j := by
    dsimp [f,w];rw [if_neg (hi j hj)];exact Nat.gcd_pos_of_pos_left _ (by omega)
  have pair (j k:Positions 2) (hj:j≠i) (hk:k≠i) (hjk:j≠k)
      (hmul:(g:ℤ)∣((v i).val-(v j).val:ℤ)*((v i).val-(v k).val:ℤ)) :
      g ≤ ∏ n∈univ.erase i, f n := by
    have h₁:g≤f j*f k := by
      unfold f w;rw [if_neg (hi j hj),if_neg (hi k hk)]
      exact two_gaps (by omega) hg hmul
    exact h₁.trans (pair_le f i j k hj hk hjk ht')
  have hw:g ≤ ∏ n∈univ.erase i, f n := by
    cases i with
    | inl i =>
      apply pair (.inr 0) (.inr 1) (by simp) (by simp) (by decide)
      fin_cases i
      · exact hl a (by simp)
      · exact hl b (by simp)
    | inr i =>
      apply pair (.inl 0) (.inl 1) (by simp) (by simp) (by decide)
      fin_cases i
      · exact hr c (by simp)
      · exact hr d (by simp)
  exact he.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hw) (by positivity))
end
end PetrowYoungCoalesced
#print axioms PetrowYoungCoalesced.marked_odd