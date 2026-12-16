import BlueHalfCriterion
open Finset PowerSeries ArithmeticFunction
open BlueCenteredPhysical (z0)
namespace BlueDiscreteHalf
noncomputable section
set_option maxHeartbeats 1200000

lemma local_negative (i j : ℕ) :
    -(vonMangoldt i)-vonMangoldt j ≤ seq z0 i * seq z0 j := by
  have hi := vonMangoldt_nonneg (n:=i)
  have hj := vonMangoldt_nonneg (n:=j)
  by_cases h : i=0
  · rw [seq,ite_eq_left h,zero_mul];linarith
  by_cases g : j=0
  · simp only [seq,ite_eq_left g,mul_zero];linarith
  simp only [seq,ite_eq_right h,ite_eq_right g,z0]
  nlinarith

lemma lambda_bound (n : ℕ) :
    ∑ i ∈ range (n+1), vonMangoldt i ≤ 8*(n:ℝ) := by
  have hp := Chebyshev.psi_le_const_mul_self (x:=(n:ℝ)) (by positivity)
  rw [Chebyshev.psi,Nat.floor_natCast] at hp
  have he : range (n+1) = insert 0 (Ioc 0 n) := by ext i;simp
  rw [he,sum_insert (by simp),show vonMangoldt 0 = 0 by simp,zero_add]
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

lemma derivative_lower (n : ℕ) : -(16*(n:ℝ)) ≤ coeff n (F*F) := by
  have hr : (∑ i ∈ range (n+1), vonMangoldt (n-i)) = ∑ i ∈ range (n+1), vonMangoldt i := by
    apply sum_bij' (fun i _ => n-i) (fun i _ => n-i)
    · intro i hi;simp
    · intro i hi;simp
    · intro i hi;simp at hi;omega
    · intro i hi;simp at hi;omega
    · intro i hi;rfl
  rw [ant]
  simp only [F,coeff_mk]
  refine le_trans ?_ (sum_le_sum (s:=range (n+1)) (fun i _ => local_negative i (n-i)))
  rw [sum_sub_distrib,sum_neg_distrib,hr]
  linarith [lambda_bound n]

lemma mono_fee (N : ℕ) :
    MonotoneOn (fun i : ℕ => tri i z0 + 16*(N:ℝ)*i) (Set.Iic N) := by
  intro a ha b hb hab
  change b ≤ N at hb
  change tri a z0 + 16*(N:ℝ)*a ≤ tri b z0 + 16*(N:ℝ)*b
  clear ha
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    refine (ih (by omega)).trans ?_
    rw [tri_eq,tri_eq,rec_sm]
    have h : ((b+1:ℕ):ℝ) ≤ N := Nat.cast_le.mpr hb
    rw [Nat.cast_succ] at h ⊢
    have hd := derivative_lower (b+1)
    rw [Nat.cast_succ] at hd
    linarith

lemma left (n i j : ℕ) (h : i ≤ j) :
    tri (n-j) z0 ≤ tri (n-i) z0 + 16*(n:ℝ)*j := by
  have a := mono_fee n (show n-j ∈ Set.Iic n by exact Nat.sub_le _ _)
    (show n-i ∈ Set.Iic n by exact Nat.sub_le _ _) (show n-j≤n-i by omega)
  have g : ((n-i:ℕ):ℝ) ≤ ((n-j:ℕ):ℝ)+j := by exact_mod_cast (show n-i ≤ n-j+j by omega)
  linarith [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 16*(n:ℝ))]

lemma integral_box (M n : ℕ) :
    (∑ d ∈ range M, tri (n-d) z0) = (M:ℝ) * coeff n (F*F*g 1 * box M) := by
  by_cases hm : M = 0
  · simp [hm]
  rw [mul_comm (F*F*g 1),ant,mul_sum]
  simp only [box,coeff_mk,ite_mul,zero_mul,mul_ite,mul_zero,←sum_filter,
    show (range (n+1)).filter (fun i => i<M) = range (min M (n+1)) by ext k;simp;omega]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (min_le_left M (n+1))) ?_)
  · apply sum_congr rfl
    intro d hd
    rw [←mul_assoc,mul_one_div_cancel (by exact_mod_cast hm : (M:ℝ)≠0),one_mul,tri_eq]
    rfl
  · intro d hd h'
    simp only [mem_range] at hd h'
    simp [show n-d=0 by omega,tri]
end
end BlueDiscreteHalf
#print axioms BlueDiscreteHalf.left
#print axioms BlueDiscreteHalf.integral_box
