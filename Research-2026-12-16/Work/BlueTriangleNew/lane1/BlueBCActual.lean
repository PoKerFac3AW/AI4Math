import BlueDetMask
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

def BCphase (q r M i d t : ℕ) (D : ℤ) :=
  e (-(↑(M-d-t:ℕ):ℝ)*D*Nat.gcdA q r/r + (↑(i-d:ℕ):ℝ)*D/(q*r:ℝ))

def BCkernel (q r M h i : ℕ) (D : ℤ) :=
   ∑ d ∈ range h, ∑ t ∈ range h,
    ((BCphase q r M i d t D - BCphase q r M i d (h+t) D) -
     (BCphase q r M i (h+d) t D - BCphase q r M i (h+d) (h+t) D))

lemma BCwave (N X M h i : ℕ) (x y : Fr) (hx : 0 < x.1) (hy : 0 < y.1)
    (hc : x.1.Coprime y.1) (hw : 2*h ≤ X) (hi : X < i) (hj : i < M-X) :
    waveC N X h i x * waveC N X h (M-i) y =
    trueCoeff N x.1 * trueCoeff N y.1 * BCkernel x.1 y.1 M h i (signedDet x y) := by
  have step (d t : ℕ) (hd : d < 2*h) (ht : t < 2*h) :
      e (fareyFraction x*↑(i-d:ℕ))*e (fareyFraction y*↑(M-i-t:ℕ)) =
          BCphase x.1 y.1 M i d t (signedDet x y) := by
    rw [exact_BC x y hx hy hc,← Nat.cast_add,show (i-d)+(M-i-t)=M-d-t by omega]
    rfl
  rw [waveC,waveC,ite_eq_left hi,ite_eq_left (by omega : X < M-i),amp,amp,
    mul_assoc (trueCoeff N x.1),mul_assoc (trueCoeff N y.1),phasor _ h i (by omega),phasor _ h (M-i) (by omega),
    mul_mul_mul_comm (trueCoeff N x.1) _ (trueCoeff N y.1),sum_mul_sum,BCkernel]
  congr 1
  refine sum_congr rfl fun d hd => sum_congr rfl fun t ht => ?_
  have a := mem_range.mp hd
  have b := mem_range.mp ht
  rw [sub_mul,mul_sub,mul_sub,show i-h-d=i-(h+d) by omega,
      show M-i-h-t=M-i-(h+t) by omega,step d t (by omega) (by omega),
      step d (h+t) (by omega) (by omega),step (h+d) t (by omega) (by omega),
      step (h+d) (h+t) (by omega) (by omega)]

def BCentry (N X M h q r : ℕ) (D : ℤ) : ℝ :=
   ∑ i ∈ Ico (X+1) (M-X), (trueCoeff N q * trueCoeff N r * BCkernel q r M h i D).re

theorem BCcell (N X M h : ℕ) (x y : Fr) (hx : 0 < x.1) (hy : 0 < y.1)
    (hc : x.1.Coprime y.1) (hw : 2*h ≤ X) :
    cell N X M h x y = BCentry N X M h x.1 y.1 (signedDet x y) := by
  unfold cell BCentry
  have sub : Ico (X+1) (M-X) ⊆ range (M+1) := fun i hi =>
    mem_range.mpr (by have := mem_Ico.mp hi;omega)
  rw [← sum_subset sub (fun i _ ho => by
    simp only [mem_Ico] at ho
    unfold waveC
    split_ifs <;> first | omega | simp)]
  refine sum_congr rfl fun i h => ?_
  rw [BCwave N X M _ i x y hx hy hc hw (mem_Ico.mp h).1 (mem_Ico.mp h).2]

theorem BCsmoothed (N X M h J l : ℕ) (x y : Fr) (hx : 0 < x.1) (hy : 0 < y.1)
    (hc : x.1.Coprime y.1) (hw : 2*h ≤ X) :
    smoothX J (fun Y => cell N Y M h x y) l X =
    smoothX J (fun Y => BCentry N Y M h x.1 y.1 (signedDet x y)) l X := by
  induction l generalizing X with
  | zero => exact BCcell N X M h x y hx hy hc hw
  | succ l ih =>
    rw [smoothX,smoothX]
    congr 1
    exact sum_congr rfl fun t _ => ih _ (by omega)

end
end BlueMobius
#print axioms BlueMobius.BCsmoothed