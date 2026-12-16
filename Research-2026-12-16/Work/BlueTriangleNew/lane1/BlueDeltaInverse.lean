import BluePrimeSlide
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

def winding (x y : Fr) : ℤ := round (gapC x y)
def signedDet (x y : Fr) : ℤ :=
  (x.2:ℤ)*y.1 - (y.2:ℤ)*x.1 - winding x y*x.1*y.1

def invQ (x y : Fr) : ℤ := Nat.gcdA x.1 y.1

lemma centred_delta (x y : Fr) (hx : 0 < x.1) (hy : 0 < y.1) :
    fareyFraction x = fareyFraction y + (signedDet x y:ℝ) / (x.1*y.1:ℝ) + (winding x y:ℝ) := by
  unfold fareyFraction signedDet
  push_cast
  field_simp;ring

lemma delta_norm (x y : Fr) (hx : 0 < x.1) (hy : 0 < y.1) :
    |(signedDet x y:ℝ)| = distToInt (gapC x y) * (x.1*y.1:ℝ) := by
  have w := centred_delta x y hx hy
  have z : (signedDet x y:ℝ) / (x.1*y.1:ℝ) = gapC x y - round (gapC x y) := by
    unfold winding gapC at *
    linarith
  unfold distToInt
  rw [← z,abs_div,abs_of_pos (by positivity : 0 < (x.1*y.1:ℝ)),div_mul_cancel₀ _ (by positivity)]

lemma det_not_zero {N : ℕ} {x y : Fr} (hx : x ∈ fareyPairs N) (hy : y ∈ fareyPairs N)
    (hne : x ≠ y) : 1 ≤ |(signedDet x y:ℝ)| := by
  have h1 := (mem_Icc.mp (farey_denominator_mem hx)).1
  have h2 := (mem_Icc.mp (farey_denominator_mem hy)).1
  rw [delta_norm x y h1 h2]
  exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < (x.1*y.1:ℝ))).mp (farey_pair_spacing hx hy hne)

def orbOffset (x y : Fr) : ℤ :=
  invQ x y*x.2 + Nat.gcdB x.1 y.1*y.2 - invQ x y*winding x y*x.1

lemma inverse_general (x y : Fr) (hx : 0 < x.1) (hy : 0 < y.1) :
    fareyFraction y =
      (-(signedDet x y:ℝ) * invQ x y / y.1 + orbOffset x y) / (Nat.gcd x.1 y.1:ℝ) := by
  have hg : 0 < Nat.gcd x.1 y.1 := Nat.gcd_pos_of_pos_left _ hx
  have h : (Nat.gcd x.1 y.1:ℝ) = x.1*(invQ x y:ℝ) + y.1*(Nat.gcdB x.1 y.1:ℝ) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab x.1 y.1
  unfold fareyFraction signedDet orbOffset
  push_cast
  field_simp
  linear_combination (y.2:ℝ)*h

lemma inverse_coprime (x y : Fr) (hx : 0 < x.1) (hy : 0 < y.1) (hc : x.1.Coprime y.1) :
    fareyFraction y = -(signedDet x y:ℝ) * invQ x y / y.1 + orbOffset x y := by
  rw [inverse_general x y hx hy,hc.gcd_eq_one,Nat.cast_one,div_one]

theorem exact_BC (x y : Fr) (hx : 0 < x.1) (hy : 0 < y.1) (hc : x.1.Coprime y.1) (i j : ℕ) :
    e (fareyFraction x*i)*e (fareyFraction y*j) =
      e (-((i:ℝ)+j)*signedDet x y*invQ x y/y.1 + i*(signedDet x y:ℝ)/(x.1*y.1:ℝ)) := by
  rw [← e_add,centred_delta x y hx hy,inverse_coprime x y hx hy hc]
  rw [← e_add_int (-((i:ℝ)+j)*signedDet x y*invQ x y/y.1 + i*(signedDet x y:ℝ)/(x.1*y.1:ℝ))
    (orbOffset x y*(i+j:ℤ)+winding x y*i)]
  push_cast;ring_nf

theorem DRZ_size (N M h d t : ℕ) (hh : 12*h ≤ N) (hm : N-2*h ≤ M)
    (hd : d < 2*h) (ht : t < 2*h) (x y : Fr) (hx : x ∈ fareyPairs N) (hy : y ∈ fareyPairs N)
    (hne : x ≠ y) :
    (N:ℝ)/2 ≤ (↑(M-d-t:ℕ):ℝ)*|(signedDet x y:ℝ)| := by
  have z : N ≤ 2*(M-d-t) := by omega
  have u : (N:ℝ) ≤ 2*↑(M-d-t:ℕ) := by exact_mod_cast z
  exact (show (N:ℝ)/2 ≤ ↑(M-d-t:ℕ) by linarith).trans
    (le_mul_of_one_le_right (by positivity) (det_not_zero hx hy hne))

end
end BlueMobius
#print axioms BlueMobius.inverse_general
#print axioms BlueMobius.exact_BC
#print axioms BlueMobius.DRZ_size