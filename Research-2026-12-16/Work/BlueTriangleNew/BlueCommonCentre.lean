import Mathlib

namespace BlueCommonCentre
/-- Common-centre change of variables: for each signed displacement z
there is exactly one sampled nonzero numerator modulo p and an integer
lift of the reduced centre numerator. -/
theorem recover (d p z : ℤ) (hp : 0 < p) (hc : IsCoprime d p)
    (hz : IsCoprime z d) (hn : ¬ p ∣ z) :
    ∃! x : ℤ × ℤ, 0 < x.1 ∧ x.1 < p ∧
      IsCoprime x.2 d ∧ x.1*d - x.2*p = z := by
  obtain ⟨u,v,huv⟩ := hc
  let a := (u*z)%p
  let c := -v*z - d*((u*z)/p)
  have he : a*d-c*p = z := by
    unfold a c
    rw [Int.emod_def]
    linear_combination z*huv
  have ha : 0 ≤ a := Int.emod_nonneg _ hp.ne'
  have hb : a < p := Int.emod_lt_of_pos _ hp
  have hpos : 0 < a := by
    by_contra! h
    have h0 : a = 0 := by omega
    apply hn
    refine ⟨-c, ?_⟩
    rw [← he, h0]
    ring
  have hcd : IsCoprime c d := by
    obtain ⟨s,t,ht⟩ := hz
    refine ⟨-s*p, t+s*a, ?_⟩
    linear_combination ht+s*he
  refine ⟨(a,c), ⟨hpos,hb,hcd,he⟩, ?_⟩
  rintro ⟨b,f⟩ ⟨hb0,hbp,_,hf⟩
  change 0 < b at hb0
  change b < p at hbp
  change b*d-f*p = z at hf
  have hdiv : p ∣ b-a := by
    refine ⟨u*(f-c)+v*(b-a), ?_⟩
    linear_combination u*hf-u*he-(b-a)*huv
  obtain ⟨r,hr⟩ := hdiv
  have hr0 : r = 0 := by
    rcases lt_trichotomy r 0 with h|h|h
    · have h1 := mul_le_mul_of_nonneg_left (show r ≤ -1 by omega) hp.le
      omega
    · exact h
    · have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ r by omega) hp.le
      omega
  rw [hr0,mul_zero] at hr
  have hba : b = a := by omega
  have hfc : f = c := by
    apply mul_right_cancel₀ hp.ne'
    rw [hba] at hf
    linear_combination he-hf
  exact Prod.ext hba hfc
#print axioms recover
end BlueCommonCentre
