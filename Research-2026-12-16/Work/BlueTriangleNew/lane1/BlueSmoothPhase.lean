import BlueNearTotal
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

def smoothX (J : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, X => f X
  | k+1, X => (∑ t ∈ range J, smoothX J f k (X+t))/J

def avgPhase (J : ℕ) (d : ℝ) := block d J / (J:ℂ)

lemma geom_telescope (d : ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Ico a b, e (d*i)) * (1 - e d) = e (d*a)-e (d*b) := by
  rw [sum_mul]
  have g (i : ℕ) : e (d*i)*(1-e d) = e (d*i)-e (d*↑(i+1:ℕ)) := by
    rw [mul_sub,mul_one,← e_add,Nat.cast_succ,mul_add,mul_one]
  simp_rw [g]
  have z := sum_range_add_sum_Ico (fun i : ℕ => e (d*i)-e (d*↑(i+1:ℕ))) hab
  rw [sum_range_sub' (fun i => e (d*i)),sum_range_sub' (fun i => e (d*i))] at z
  exact (eq_sub_of_add_eq' z).trans (by abel)

def factorC (N M h : ℕ) (p r : Fr) :=
  amp (trueCoeff N) h p * amp (trueCoeff N) h r * e (fareyFraction r * M)

def gapC (p r : Fr) := fareyFraction p - fareyFraction r

lemma geom_cell (N X M h : ℕ) (p r : Fr) (hm : 2*X+1 ≤ M)
    (hd : 1-e (gapC p r) ≠ 0) :
    cell N X M h p r = (factorC N M h p r *
      ((e (gapC p r * ((X:ℝ)+1)) - e (gapC p r * ((M:ℝ)-X)))/(1-e (gapC p r)))).re := by
  have hi : X+1 ≤ M-X := by omega
  have g := (eq_div_iff hd).mpr (geom_telescope (gapC p r) (X+1) (M-X) hi)
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : X ≤ M)] at g
  rw [← g,mul_sum,Complex.re_sum,cell]
  have sub : Ico (X+1) (M-X) ⊆ range (M+1) := fun i hi =>
    mem_range.mpr (by have := mem_Ico.mp hi;omega)
  rw [← sum_subset sub (fun i _ ho => by
    simp only [mem_Ico] at ho
    unfold waveC
    split_ifs <;> first | omega | simp)]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  rw [waveC,waveC,ite_eq_left (by omega : X < i),ite_eq_left (by omega : X < M-i),
    factorC,mul_mul_mul_comm,← e_add,mul_assoc (amp _ _ p * amp _ _ r),← e_add,
    Nat.cast_sub (by omega : i ≤ M),gapC]
  ring_nf

set_option maxHeartbeats 1000000 in
theorem smooth_formula (N X M h J k : ℕ) (p r : Fr) (hm : 2*(X+k*J)+1 ≤ M)
    (hd : 1-e (gapC p r) ≠ 0) :
    smoothX J (fun Y => cell N Y M h p r) k X = (factorC N M h p r *
      ((e (gapC p r * ((X:ℝ)+1)) * avgPhase J (gapC p r)^k -
        e (gapC p r * ((M:ℝ)-X)) * avgPhase J (-gapC p r)^k)/(1-e (gapC p r)))).re := by
  induction k generalizing X with
  | zero =>
    simp only [smoothX,pow_zero,mul_one]
    exact geom_cell _ _ _ _ _ _ (by simp at hm;omega) hd
  | succ k ih =>
    rw [Nat.succ_mul k J] at hm
    rw [smoothX]
    let d := gapC p r
    let u := factorC N M h p r
    let A := e (d*((X:ℝ)+1)) * avgPhase J d ^ k
    let B := e (d*((M:ℝ)-X)) * avgPhase J (-d) ^ k
    calc
      _ = (∑ t ∈ range J, (u*((A*e (d*t)-B*e (-d*t))/(1-e d))).re)/(J:ℝ) := by
        congr 1
        refine sum_congr rfl fun t ht => ?_
        have := mem_range.mp ht
        rw [ih (X+t) (by omega),Nat.cast_add]
        unfold A B u d
        rw [show gapC p r * ((X:ℝ)+t+1) = gapC p r*(X+1)+gapC p r*t by ring,
            show gapC p r * ((M:ℝ)-(X+t)) = gapC p r*(M-X)+(-gapC p r)*t by ring,
            e_add,e_add]
        congr 1;ring
      _ = _ := by
        rw [← Complex.re_sum,← mul_sum,← sum_div,sum_sub_distrib,← mul_sum,← mul_sum]
        rw [← Complex.div_ofReal_re,Complex.ofReal_natCast]
        congr 1
        rw [pow_succ,pow_succ]
        unfold A B u d avgPhase block
        ring
end
end BlueMobius
#print axioms BlueMobius.smooth_formula