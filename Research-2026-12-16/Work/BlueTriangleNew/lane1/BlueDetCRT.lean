import BlueDeltaInverse
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

lemma liftCP {a b : ℕ} (h : a.Coprime b) : IsCoprime (a:ℤ) (b:ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr h

lemma det_dvd (x y : Fr) (hc : x.1.Coprime y.1) :
    IsCoprime (signedDet x y) (x.1:ℤ) ↔ x.2.Coprime x.1 := by
  have cp := liftCP hc.symm
  have e : signedDet x y = (x.2:ℤ)*y.1 + x.1*(-(y.2:ℤ)-winding x y*y.1) := by unfold signedDet;ring
  rw [e]
  constructor
  · intro u
    exact Int.isCoprime_iff_nat_coprime.mp (u.of_add_mul_left_left.of_mul_left_left)
  · intro w
    exact ((liftCP w).mul_left cp).add_mul_left_left _

lemma det_dvd_right (x y : Fr) (hc : x.1.Coprime y.1) :
    IsCoprime (signedDet x y) (y.1:ℤ) ↔ y.2.Coprime y.1 := by
  have cp := liftCP hc
  have e : -signedDet x y = (y.2:ℤ)*x.1 + y.1*(-(x.2:ℤ)+winding x y*x.1) := by unfold signedDet;ring
  rw [← IsCoprime.neg_left_iff,e]
  constructor
  · intro u
    exact Int.isCoprime_iff_nat_coprime.mp (u.of_add_mul_left_left.of_mul_left_left)
  · intro w
    exact ((liftCP w).mul_left cp).add_mul_left_left _

lemma det_unique {q r a b c d : ℕ} (hc : q.Coprime r)
    (ha : a < q) (hb : b < r) (hc' : c < q) (hd : d < r)
    (he : signedDet (q,a) (r,b) = signedDet (q,c) (r,d)) : a = c ∧ b = d := by
  have z := liftCP hc
  simp only [signedDet] at he
  have x : (q:ℤ) ∣ (a:ℤ)-c := by
    apply z.dvd_of_dvd_mul_right
    refine ⟨(b:ℤ)-d+(winding (q,a) (r,b)-winding (q,c) (r,d))*r,?_⟩
    linarith
  have y : (r:ℤ) ∣ (b:ℤ)-d := by
    apply z.symm.dvd_of_dvd_mul_right
    refine ⟨(a:ℤ)-c-(winding (q,a) (r,b)-winding (q,c) (r,d))*q,?_⟩
    linarith
  exact ⟨((Nat.modEq_iff_dvd.mpr x).eq_of_lt_of_lt hc' ha).symm,
    ((Nat.modEq_iff_dvd.mpr y).eq_of_lt_of_lt hd hb).symm⟩

lemma det_exists (q r : ℕ) (D : ℤ) (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r)
    (hD : 2*|D| < (q:ℤ)*r) : ∃ a b : ℕ, a < q ∧ b < r ∧ signedDet (q,a) (r,b) = D := by
  let A := D*Nat.gcdB q r
  let B := -D*Nat.gcdA q r
  let a := (A%(q:ℤ)).toNat
  let b := (B%(r:ℤ)).toNat
  let w := B/(r:ℤ)-A/(q:ℤ)
  have za : 0 ≤ A%(q:ℤ) := Int.emod_nonneg A (by omega)
  have zb : 0 ≤ B%(r:ℤ) := Int.emod_nonneg B (by omega)
  have ha : (a:ℤ) = A%(q:ℤ) := Int.toNat_of_nonneg za
  have hb : (b:ℤ) = B%(r:ℤ) := Int.toNat_of_nonneg zb
  refine ⟨a,b,by have := Int.emod_lt_of_pos A (show (0:ℤ)<q by omega); omega,
    by have := Int.emod_lt_of_pos B (show (0:ℤ)<r by omega); omega,?_⟩
  have bez := Nat.gcd_eq_gcd_ab q r
  rw [hc.gcd_eq_one,Nat.cast_one] at bez
  have id : (a:ℤ)*r-(b:ℤ)*q-w*q*r=D := by
    rw [ha,hb]
    unfold w
    have t : A*r-B*q=D := by unfold A B;linear_combination -(D:ℤ)*bez
    linear_combination (r:ℤ)*Int.emod_add_mul_ediv A (q:ℤ) - (q:ℤ)*Int.emod_add_mul_ediv B (r:ℤ) + t
  have id' : (a:ℝ)*r-(b:ℝ)*q-w*q*r=(D:ℝ) := by exact_mod_cast id
  have z : winding (q,a) (r,b) = w := by
    have v : 2*|(D:ℝ)| < (q:ℝ)*r := by exact_mod_cast hD
    have e : gapC (q,a) (r,b) = D/((q:ℝ)*r)+(w:ℝ) := by
      change (a:ℝ)/q-(b:ℝ)/r=_
      field_simp
      linarith
    rw [winding,e,round_add_intCast]
    have u : |(D:ℝ)/((q:ℝ)*r)| < 1/2 := by
      rw [abs_div,abs_of_pos (by positivity : 0 < (q:ℝ)*r),div_lt_iff₀ (by positivity)]
      linarith
    have k := abs_lt.mp u
    rw [round_eq_zero_iff.mpr ⟨k.1.le,k.2⟩,zero_add]
  rw [signedDet,z]
  exact id

theorem one_pair (q r : ℕ) (D : ℤ) (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r)
    (hD : 2*|D| < (q:ℤ)*r) :
    (∃! t : ℕ × ℕ, t.1 < q ∧ t.2 < r ∧ t.1.Coprime q ∧ t.2.Coprime r ∧
      signedDet (q,t.1) (r,t.2) = D) ↔ IsCoprime D (q:ℤ) ∧ IsCoprime D (r:ℤ) := by
  constructor
  · rintro ⟨⟨a,b⟩,⟨_,_,h1,h2,e⟩,_⟩
    rw [← e]
    exact ⟨(det_dvd (q,a) (r,b) hc).mpr h1,(det_dvd_right (q,a) (r,b) hc).mpr h2⟩
  · obtain ⟨a,b,ha,hb,e⟩ := det_exists q r D hq hr hc hD
    rintro ⟨u,v⟩
    rw [← e] at u v
    refine ⟨(a,b),⟨ha,hb,(det_dvd (q,a) (r,b) hc).mp u,
       (det_dvd_right (q,a) (r,b) hc).mp v,e⟩,?_⟩
    rintro ⟨c,d⟩ ⟨hc',hd,_,_,e'⟩
    obtain ⟨z,t⟩ := det_unique hc hc' hd ha hb (e'.trans e.symm)
    exact Prod.ext z t
end
end BlueMobius
#print axioms BlueMobius.one_pair