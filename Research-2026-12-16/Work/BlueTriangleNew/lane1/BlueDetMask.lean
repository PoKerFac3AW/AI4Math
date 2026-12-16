import BlueDetCRT
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

theorem reduced_gap (x y : Fr) (hx : 0 < x.1) (hy : 0 < y.1) :
    e (gapC x y) = e ((signedDet x y:ℝ) / (x.1*y.1:ℝ)) := by
  unfold gapC
  rw [centred_delta x y hx hy,show fareyFraction y + (signedDet x y:ℝ)/(x.1*y.1:ℝ) +
    (winding x y:ℝ) - fareyFraction y = (signedDet x y:ℝ)/(x.1*y.1:ℝ)+(winding x y:ℝ) by ring,
      e_add_int]

lemma outside_graph (N : ℕ) (x y : Fr) (hx : 0 < x.1) (hy : 0 < y.1)
    (hq : Real.log N * x.1 < (N:ℝ)) (hr : Real.log N * y.1 < (N:ℝ))
    (hd : 2 ≤ |(signedDet x y:ℝ)|) (hn : 0 < N) : ¬localEdge N x y := by
  rintro ⟨a,b⟩
  have z := distToInt_nonneg (gapC x y)
  have s := (delta_norm x y hx hy).symm
  have u : distToInt (gapC x y) * (x.1*y.1:ℝ) ≥ 2 := by rw [s]; exact hd
  have w : distToInt (fareyFraction y-fareyFraction x) = distToInt (gapC x y) := by
    rw [show fareyFraction y-fareyFraction x = -gapC x y by unfold gapC;ring,distToInt_neg]
  have a1 := a.2
  rw [w] at a1
  have a2 : distToInt (gapC x y) * (x.1:ℝ)^2 < 2 := by
    linarith [(div_lt_one (by positivity : 0 < (N:ℝ))).mpr hq]
  have b1 : distToInt (gapC x y) * (y.1:ℝ)^2 ≤ 1 + Real.log N * y.1/N := b.2
  have b2 : distToInt (gapC x y) * (y.1:ℝ)^2 < 2 := by
    linarith [(div_lt_one (by positivity : 0 < (N:ℝ))).mpr hr]
  linarith [mul_nonneg z (sq_nonneg ((x.1:ℝ)-y.1))]

def finalGuard (N P Q T U J : ℕ) (x y : Fr) :=
  (guardDen P Q T U x y ∧ ¬localEdge N x y) ∧ ¬distant J x y

theorem det_block (N P Q T U J q r : ℕ) (D : ℤ) (hq : 0 < q) (hr : 0 < r)
    (hc : q.Coprime r) (hD : 2*|D| < (q:ℤ)*r) (hl : 2 ≤ |D|)
    (hna : 0 < N) (hlq : Real.log N*q < (N:ℝ)) (hlr : Real.log N*r < (N:ℝ))
    (hm : q ∈ Ioc P U) (hm' : r ∈ Ioc P U) (hne : q ≠ r)
    (hb : Q < max q r) (ht : T < q*r) :
    (∃! t : ℕ × ℕ, t.1 < q ∧ t.2 < r ∧ t.1.Coprime q ∧ t.2.Coprime r ∧
      signedDet (q,t.1) (r,t.2) = D ∧ finalGuard N P Q T U J (q,t.1) (r,t.2)) ↔
    IsCoprime D (q:ℤ) ∧ IsCoprime D (r:ℤ) ∧ J*‖1-e ((D:ℝ)/(q*r:ℝ))‖ < 4 := by
  constructor
  · rintro ⟨⟨a,b⟩,⟨_,_,ha,hb',he,hg⟩,_⟩
    have u := hg.2
    unfold distant at u
    rw [reduced_gap (q,a) (r,b) hq hr,he] at u
    refine ⟨?_,?_,lt_of_not_ge u⟩
    · rw [← he]; exact (det_dvd (q,a) (r,b) hc).mpr ha
    · rw [← he]; exact (det_dvd_right (q,a) (r,b) hc).mpr hb'
  · rintro ⟨ca,cb,hi⟩
    obtain ⟨⟨a,b⟩,⟨ha,hb',h1,h2,he⟩,huniq⟩ := (one_pair q r D hq hr hc hD).mpr ⟨ca,cb⟩
    refine ⟨(a,b),⟨ha,hb',h1,h2,he,⟨⟨hm,hm',hne,hb,ht⟩,?_⟩,?_⟩,?_⟩
    · apply outside_graph N (q,a) (r,b) hq hr hlq hlr _ hna
      rw [he]; exact_mod_cast hl
    · unfold distant
      rw [reduced_gap (q,a) (r,b) hq hr,he]
      exact not_le.mpr hi
    · rintro t ⟨h1,h2,h3,h4,h5,_⟩
      exact huniq t ⟨h1,h2,h3,h4,h5⟩
end
end BlueMobius
#print axioms BlueMobius.det_block