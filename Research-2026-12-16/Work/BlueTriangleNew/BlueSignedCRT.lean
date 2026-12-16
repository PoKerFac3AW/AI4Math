import Mathlib

namespace BlueSignedCRT

/-- Section 19, equation (38), with q=p', b=c', n'=d*s.  The witness
z has the two required congruences and the phase equality is exact over
the rationals for this lift, not just modulo one. -/
theorem phase (p q n d s c b u v : ℤ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hd : d ≠ 0) (hs : s ≠ 0)
    (hcop : IsCoprime d (s*p))
    (hu : s*p ∣ 1 - u*d*n*q)
    (hv : d ∣ 1 - v*s*p*q) :
    ∃ z : ℤ, p ∣ n*z-c ∧ q ∣ (d*s)*z-b ∧
      (z:ℚ)/(p*q) = (((c*d*s-b*n)*u : ℤ):ℚ)/(s*p) +
        (b:ℚ)/(d*s*p*q) - (b:ℚ)*v/d := by
  have hw : d*(s*p) ∣ 1-u*d*n*q-v*s*p*q := by
    apply hcop.mul_dvd
    · obtain ⟨a, ha⟩ := hv
      refine ⟨a-u*n*q, ?_⟩
      linear_combination ha
    · obtain ⟨a, ha⟩ := hu
      refine ⟨a-v*q, ?_⟩
      linear_combination ha
  obtain ⟨w, he⟩ := hw
  refine ⟨c*u*d*q+b*p*w, ?_, ?_, ?_⟩
  · refine ⟨n*b*w - c*v*s*q - c*d*s*w, ?_⟩
    linear_combination -c * he
  · refine ⟨c*u*d^2*s-b*u*d*n-b*v*s*p, ?_⟩
    linear_combination -b * he
  · have he' : (1:ℚ)-u*d*n*q-v*s*p*q = (d:ℚ)*(s*p)*w := by
      exact_mod_cast he
    have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp
    have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq
    have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
    have hs' : (s:ℚ) ≠ 0 := by exact_mod_cast hs
    push_cast
    field_simp
    linear_combination -(b:ℚ) * he'

/-- The inverses in the phase formula are genuine Bezout witnesses. -/
theorem lift_phase (p q n d s c b : ℤ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hd : d ≠ 0) (hs : s ≠ 0)
    (h₁ : IsCoprime (d*n*q) (s*p))
    (h₂ : IsCoprime (s*p*q) d) :
    ∃ u v z : ℤ,
      (s*p ∣ 1 - u*d*n*q) ∧ (d ∣ 1 - v*s*p*q) ∧
      (p ∣ n*z-c) ∧ (q ∣ (d*s)*z-b) ∧
      (z:ℚ)/(p*q) = (((c*d*s-b*n)*u : ℤ):ℚ)/(s*p) +
        (b:ℚ)/(d*s*p*q) - (b:ℚ)*v/d := by
  obtain ⟨u,a,hua⟩ := h₁
  obtain ⟨v,r,hvr⟩ := h₂
  have hu : s*p ∣ 1-u*d*n*q := by
    refine ⟨a, ?_⟩
    linear_combination -hua
  have hv : d ∣ 1-v*s*p*q := by
    refine ⟨r, ?_⟩
    linear_combination -hvr
  have hc : IsCoprime d (s*p) := by
    refine ⟨r,v*q, ?_⟩
    linear_combination hvr
  obtain ⟨z,l,m,e⟩ := phase p q n d s c b u v hp hq hd hs hc hu hv
  exact ⟨u,v,z,hu,hv,l,m,e⟩

/-- The equal-quotient criterion in 19a, including negative translates. -/
theorem coincident {N n r t u : ℤ} (hn : n ≠ 0)
    (h : |u*n-t*r| < N)
    (e : (N+t)*r=(N+u)*n) : n=r ∧ t=u := by
  have hmul : N*(r-n)=u*n-t*r := by linear_combination e
  have hd : N ∣ u*n-t*r := ⟨r-n, hmul.symm⟩
  have hz : u*n-t*r=0 := by
    by_contra bad
    have ha : N ∣ |u*n-t*r| := by
      rcases le_total 0 (u*n-t*r) with hpos | hneg
      · rwa [abs_of_nonneg hpos]
      · rwa [abs_of_nonpos hneg, dvd_neg]
    have hle := Int.le_of_dvd (abs_pos.mpr bad) ha
    exact (not_le_of_gt h) hle
  have hN : N ≠ 0 := ne_of_gt ((abs_nonneg _).trans_lt h)
  have he := (mul_eq_zero.mp (hmul.trans hz)).resolve_left hN
  have her := sub_eq_zero.mp he
  subst r
  have ht : (u-t)*n=0 := by linear_combination hz
  exact ⟨rfl,(sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hn)).symm⟩

#print axioms phase
#print axioms lift_phase
#print axioms coincident
end BlueSignedCRT

