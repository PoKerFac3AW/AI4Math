import PetrowYoungBlueParameters
import Mathlib.Data.Nat.Dist
open Finset Function
open scoped Classical
namespace PetrowYoungWeights
noncomputable section

/-- Uniform weighted divisor count on positive differences. -/
theorem gcd_sum {m:ℕ} (hm:m≠0) (B:ℕ) :
    ∑ h∈Icc 1 B, m.gcd h ≤ B*m.divisors.card := by
  classical
  have maps (h) (_ : h∈Icc 1 B) : m.gcd h∈m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hm⟩
  rw [←sum_fiberwise_of_maps_to' maps (fun d:ℕ=>d)]
  calc
    _ ≤ ∑ _d∈m.divisors, B := by
      apply sum_le_sum
      intro d hd
      let S:=(Icc 1 B).filter fun h => m.gcd h=d
      have dvd (h) (hh:h∈S) : d∣h := by rw [←(mem_filter.mp hh).2];exact Nat.gcd_dvd_right _ _
      have d0:=Nat.pos_of_mem_divisors hd
      have hs : S.image (fun h=>h/d) ⊆ Icc 1 (B/d) := by
        intro v hv;obtain ⟨h,hh,rfl⟩:=mem_image.mp hv
        obtain ⟨hl,hu⟩:=mem_Icc.mp (mem_filter.mp hh).1
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl (dvd h hh)) d0,Nat.div_le_div_right hu⟩
      have hi : Set.InjOn (fun h=>h/d) S := by
        intro i hi j hj e
        simpa [Nat.mul_div_cancel' (dvd i hi),Nat.mul_div_cancel' (dvd j hj)] using congrArg (fun k => d*k) e
      have hh:=card_le_card hs
      rw [card_image_iff.mpr hi,Nat.card_Icc,Nat.add_sub_cancel] at hh
      change (∑ _h∈S, d)≤B
      rw [sum_const,smul_eq_mul]
      exact (Nat.mul_le_mul_right d hh).trans (Nat.div_mul_le_self B d)
    _ = _ := by simp [mul_comm]

/-- Shift collision cost, zeroed on the disallowed equality. -/
def w {B:ℕ} (m:ℕ) (a j:Fin B) := if j=a then 0 else m.gcd (Nat.dist a.val j.val)

lemma row {B m:ℕ} (hm:m≠0) (a:Fin B) : (∑ j:Fin B, w m a j) ≤ 2*B*m.divisors.card := by
  classical
  let S:=(univ:Finset (Fin B)).erase a
  let F (j:Fin B) : Bool×ℕ := (decide (a.val≤j.val),Nat.dist a.val j.val)
  let g (v:Bool×ℕ) := m.gcd v.2
  have hf : Injective F := by
    intro j k he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change decide (a.val≤j.val)=decide (a.val≤k.val) at h₁
    change Nat.dist a.val j.val=Nat.dist a.val k.val at h₂
    apply Fin.ext
    by_cases hj:a.val≤j.val
    · have hk:a.val≤k.val := by simpa [hj] using h₁
      rw [Nat.dist_eq_sub_of_le hj,Nat.dist_eq_sub_of_le hk] at h₂;omega
    · have hk:¬a.val≤k.val := by simpa [hj] using h₁
      rw [Nat.dist_eq_sub_of_le_right (by omega),Nat.dist_eq_sub_of_le_right (by omega)] at h₂;omega
  have hs : S.image F ⊆ univ ×ˢ Icc 1 B := by
    intro v hv
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
    have hn := (mem_erase.mp hj).1
    have hh : j.val≠a.val := fun e=>hn (Fin.ext e)
    apply mem_product.mpr ⟨mem_univ _,?_⟩
    dsimp [F]
    by_cases h:a.val≤j.val
    · rw [Nat.dist_eq_sub_of_le h];apply mem_Icc.mpr;have := j.isLt;omega
    · rw [Nat.dist_eq_sub_of_le_right (by omega)];apply mem_Icc.mpr;have := a.isLt;omega
  calc
    _ = ∑ j∈S, w m a j := (sum_erase univ (show w m a a=0 by simp [w])).symm
    _ = ∑ z∈S.image F, g z := by
      rw [sum_image hf.injOn]
      apply sum_congr rfl;intro j hj
      simp [w,(mem_erase.mp hj).1,F,g]
    _ ≤ ∑ z∈(univ:Finset Bool) ×ˢ Icc 1 B, g z := sum_le_sum_of_subset_of_nonneg hs (by simp)
    _ = 2*∑ h∈Icc 1 B, m.gcd h := by rw [sum_product];simp [g,two_mul]
    _ ≤ _ := by rw [mul_assoc 2 B]; exact Nat.mul_le_mul_left _ (gcd_sum hm B)

/-- All 2r-1 differences from a marked solitary coordinate are summed
independently; no assumption that they are coprime to the modulus. -/
theorem marked_sum {I:Type*} [Fintype I] [DecidableEq I] {B m:ℕ} (hm:m≠0) (i:I) :
    (∑ v : I→Fin B, ∏ j∈univ.erase i, w m (v i) (v j)) ≤
      B*(2*B*m.divisors.card)^(Fintype.card I-1) := by
  classical
  let f (a:Fin B) (j:I) (b:Fin B) : ℕ := if j=i then (if b=a then 1 else 0) else w m a b
  have split (v:I→Fin B) : (∏ j∈univ.erase i, w m (v i) (v j)) =
      ∑ a:Fin B, ∏ j:I, f a j (v j) := by
    symm
    rw [Finset.sum_eq_single (v i)]
    · rw [←mul_prod_erase _ _ (mem_univ i)]
      simp only [f,ite_true,one_mul]
      apply prod_congr rfl;intro j hj;simp [(mem_erase.mp hj).1]
    · intro a _ h
      exact prod_eq_zero (mem_univ i) (by simp [f,Ne.symm h])
    · simp
  simp_rw [split]
  rw [sum_comm]
  calc
    _ ≤ ∑ _a:Fin B,(2*B*m.divisors.card)^(Fintype.card I-1) := by
      apply sum_le_sum;intro a _
      rw [←Fintype.prod_sum (f a),←mul_prod_erase _ _ (mem_univ i)]
      simp only [f,ite_true,Finset.sum_ite_eq',Finset.mem_univ,one_mul]
      calc
        _ ≤ ∏ _j∈univ.erase i,(2*B*m.divisors.card) := by
          apply prod_le_prod';intro j hj
          simp only [if_neg (mem_erase.mp hj).1]
          exact row hm a
        _ = _ := by simp
    _ = _ := by simp
end
end PetrowYoungWeights
#print axioms PetrowYoungWeights.marked_sum

