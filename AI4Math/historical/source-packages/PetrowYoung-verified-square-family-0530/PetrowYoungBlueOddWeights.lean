import PetrowYoungBlueOddContent
import PetrowYoungBlueWeights
open Finset Polynomial PetrowYoungContent PetrowYoungLocal PetrowYoungMoment PetrowYoungWeights
open scoped Classical
namespace PetrowYoungOddSquare
noncomputable section
set_option maxHeartbeats 850000
private theorem natAbs_dist (x y:ℕ) : ((x:ℤ)-y).natAbs=Nat.dist x y := by
  by_cases h:y≤x
  · rw [←Int.ofNat_sub h,Nat.dist_eq_sub_of_le_right h];simp
  · have h':x≤y:=by omega
    rw [show (x:ℤ)-y= -((y:ℤ)-x) by ring,Int.natAbs_neg,←Int.ofNat_sub h',Nat.dist_eq_sub_of_le h'];simp

theorem two_gaps {m g x y z:ℕ} (hm:0<m) (hgm:g∣m)
    (h:(g:ℤ)∣((x:ℤ)-y)*((x:ℤ)-z)) :
    g≤m.gcd (Nat.dist x y) * m.gcd (Nat.dist x z) := by
  obtain ⟨k,hk⟩:=h
  have hd : g∣Nat.dist x y*Nat.dist x z := by
    refine ⟨k.natAbs,?_⟩
    simpa only [Int.natAbs_mul,natAbs_dist,Int.natAbs_natCast] using congrArg Int.natAbs hk
  have hg : g∣g.gcd (Nat.dist x y)*g.gcd (Nat.dist x z) :=
    dvd_mul_gcd_of_dvd_mul (dvd_gcd_mul_of_dvd_mul hd)
  have ht (a:ℕ) : g.gcd a ∣ m.gcd a :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hgm) (Nat.gcd_dvd_right _ _)
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hm) (Nat.gcd_pos_of_pos_left _ hm))
    (hg.trans (Nat.mul_dvd_mul (ht _) (ht _)))

private theorem pair_le {I:Type*} [DecidableEq I] [Fintype I] (f:I→ℕ) (i j k:I)
    (hj:j≠i) (hk:k≠i) (hjk:j≠k) (hf:∀t,t≠i→1≤f t) :
    f j*f k≤ ∏ t∈univ.erase i,f t := by
  have hs : ({j,k}:Finset I)⊆univ.erase i := by intro t ht;simp only [mem_insert,mem_singleton] at ht;rcases ht with rfl|rfl <;> simp [hj,hk]
  simpa [hjk] using (Finset.prod_le_prod_of_subset_of_one_le (f:=f) hs (fun t ht _=>hf t (mem_erase.mp ht).1))

/-- A single naturally solitary coordinate gives all the needed gcd weights,
even at primes where several shifts coincide modulo high powers. -/
theorem marked_odd {m B:ℕ} [NeZero m] [NeZero (m^2)] (hm:1<m) (hodd:¬2∣m)
    (χ:DirichletCharacter ℂ (m^2)) (hc:χ.IsPrimitive) (v:Positions 2→Fin B)
    (i:Positions 2) (hi:∀ j,j≠i→v j≠v i) :
    ‖corr χ v‖ ≤ (m:ℝ)*3^m.primeFactors.card * (∏ j∈univ.erase i, w m (v i) (v j):ℕ) := by
  let a:ℕ:=(v (.inl 0)).val
  let b:ℕ:=(v (.inl 1)).val
  let c:ℕ:=(v (.inr 0)).val
  let d:ℕ:=(v (.inr 1)).val
  obtain ⟨g,hg,⟨u,hu⟩,⟨t,ht⟩,h⟩:=content_correlation hm hodd χ hc a b c d
  have he:‖corr χ v‖≤(3:ℝ)^m.primeFactors.card*g*m := by
    simpa only [corr,shiftedProd,Fin.prod_univ_two,shift,G,Int.cast_natCast,a,b,c,d] using h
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
  apply he.trans
  calc
    _ = (m:ℝ)*3^m.primeFactors.card*g := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hw) (by positivity)
end
end PetrowYoungOddSquare
#print axioms PetrowYoungOddSquare.marked_odd