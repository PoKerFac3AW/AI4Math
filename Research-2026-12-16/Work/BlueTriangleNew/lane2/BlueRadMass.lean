import BlueTrueCross
import BlueShadow
open Finset
namespace TriangleSpectrum
noncomputable section

def radMass (n : ℕ) : ℝ := 1 / ((n:ℝ)*Real.sqrt (radicalN n))
def radCap : ℝ :=
  (∑' a : ℕ, 1 / (a:ℝ) ^ ((3:ℝ)/2)) * (∑' b : ℕ, 1 / (b:ℝ)^2)

lemma radMass_nonneg (n : ℕ) : 0 ≤ radMass n := by unfold radMass; positivity
lemma radCap_nonneg : 0 ≤ radCap := by unfold radCap; positivity

theorem sum_radMass (N : ℕ) :
    (∑ n ∈ Icc 1 N, radMass n) ≤ radCap := by
  classical
  let S := Icc 1 N
  have ex (n : ℕ) (hn : n ∈ S) :
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b^2 * a = n ∧ Squarefree a :=
    Nat.sq_mul_squarefree_of_pos (mem_Icc.mp hn).1
  choose! a b hab using ex
  let f := fun n => (a n, b n)
  have inj : Set.InjOn f S := by
    intro i hi j hj e
    obtain ⟨ha,hb⟩ := Prod.mk.inj (show (a i,b i) = (a j,b j) from e)
    rw [← (hab i hi).2.2.1,ha,hb,(hab j hj).2.2.1]
  have sub : S.image f ⊆ S ×ˢ S := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨u,v,w,_⟩ := hab i hi
    have l := (mem_Icc.mp hi).2
    have t : b i ^ 2 * a i ≤ N := w.le.trans l
    have h1 := Nat.le_mul_of_pos_left (a i) (show 0 < b i ^ 2 by positivity)
    have h2 := Nat.le_mul_of_pos_right (b i ^ 2) u
    have h3 : b i ≤ b i ^ 2 := by nlinarith
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨u,by change a i ≤ N; omega⟩,
      mem_Icc.mpr ⟨v,by change b i ≤ N; omega⟩⟩
  let g := fun p : ℕ × ℕ => (1 / (p.1:ℝ)^((3:ℝ)/2)) * (1 / (p.2:ℝ)^2)
  calc
    _ ≤ ∑ n ∈ S, g (f n) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨u,v,w,z⟩ := hab n hn
      have hp : 0 < n := (mem_Icc.mp hn).1
      have hv : a n ∣ n := by exact ⟨b n ^ 2, w.symm.trans (mul_comm _ _)⟩
      have hl : (a n:ℝ) ≤ radicalN n :=
        Nat.cast_le.mpr (Nat.le_of_dvd (radical_pos _ hp) (sf_dvd_radical hp hv z))
      have ha : 0 < (a n:ℝ) := by positivity
      have hr : (a n:ℝ) ^ ((3:ℝ)/2) = (a n:ℝ)*Real.sqrt (a n) := by
        rw [show (3:ℝ)/2 = 1+1/2 by norm_num, Real.rpow_add ha, Real.rpow_one,Real.sqrt_eq_rpow]
      change 1/((n:ℝ)*Real.sqrt (radicalN n)) ≤ 1/(a n:ℝ)^((3:ℝ)/2) * (1/(b n:ℝ)^2)
      rw [hr,div_mul_div_comm,one_mul]
      apply one_div_le_one_div_of_le (by positivity)
      have nt : (n:ℝ) = (b n:ℝ)^2*a n := by exact_mod_cast w.symm
      rw [nt]
      linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) (show 0 ≤ (b n:ℝ)^2*a n by positivity)]
    _ = ∑ p ∈ S.image f, g p := (sum_image inj).symm
    _ ≤ ∑ p ∈ S ×ˢ S, g p :=
      sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by unfold g; positivity)
    _ = (∑ i ∈ S, 1/(i:ℝ)^((3:ℝ)/2)) * (∑ j ∈ S, 1/(j:ℝ)^2) := by
      rw [sum_product,sum_mul_sum]
    _ ≤ radCap := by
      have ha := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)
      have hb := Real.summable_one_div_nat_pow.mpr (by decide : (1:ℕ)<2)
      exact mul_le_mul (ha.sum_le_tsum S (fun _ _ => by positivity))
        (hb.sum_le_tsum S (fun _ _ => by positivity)) (by positivity) (by positivity)

end
end TriangleSpectrum
#print axioms TriangleSpectrum.sum_radMass

