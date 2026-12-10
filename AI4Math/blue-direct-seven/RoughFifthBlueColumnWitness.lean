import RoughFifthBlueCommonPrime

open Finset

namespace RoughFifthSwitch

private theorem only_residue {a w w₀ : ℕ} (hw : w < 108917) (hw₀ : w₀ < 108917)
    (hbound : a*w ≤ 268435456) (hd : 108917 ∣ 268435456-a*w)
    (hg : Nat.gcd 108917 a=1) (hc : a*w₀ ≡ 268435456 [MOD 108917]) : w=w₀ :=
  (Nat.ModEq.cancel_left_of_coprime hg (((Nat.modEq_iff_dvd' hbound).mpr hd).trans hc.symm)).eq_of_lt_of_lt hw hw₀

private theorem box_data {N u v w : ℕ} (h : (u,v,w) ∈ switchBox N (blueCut N)) :
    u.Prime ∧ v.Prime ∧ w.Prime ∧ u<v ∧ blueCut N u (u*v) ∧ 3*(u*v)*w < 2*N := by
  classical
  obtain ⟨hP,huv,_,hcut,_,_,hhi⟩ := mem_filter.mp h
  obtain ⟨hu,hvw⟩ := mem_product.mp hP
  obtain ⟨hv,hw⟩ := mem_product.mp hvw
  exact ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,(mem_filter.mp hw).2,huv,hcut,hhi⟩

private theorem fiber_singleton (N r : ℕ) (x : Triple) (hx : x ∈ switchBox N (blueCut N))
    (hd : r ∣ reflected N x)
    (huniq : ∀ t ∈ switchBox N (blueCut N), r ∣ reflected N t → t=x) :
    (switchBox N (blueCut N)).filter (fun t => r ∣ reflected N t) = {x} := by
  classical
  ext t
  constructor
  · intro ht
    exact mem_singleton.mpr (huniq t (mem_filter.mp ht).1 (mem_filter.mp ht).2)
  · intro ht
    rw [mem_singleton.mp ht]
    exact mem_filter.mpr ⟨hx,hd⟩

private theorem fiber_from_prime_rows (N r : ℕ) (x : Triple)
    (hx : x ∈ switchBox N (blueCut N)) (hdx : r ∣ reflected N x)
    (hrow : ∀ u v w : ℕ, u.Prime → v.Prime → w.Prime → u < v →
      blueCut N u (u*v) → 3*(u*v)*w < 2*N → r ∣ N-u*v*w → (u,v,w) = x) :
    (switchBox N (blueCut N)).filter (fun t => r ∣ reflected N t) = {x} := by
  apply fiber_singleton N r x hx hdx
  rintro ⟨u,v,w⟩ ht hd
  obtain ⟨hu,hv,hw,huv,hcut,hhi⟩ := box_data ht
  exact hrow u v w hu hv hw huv hcut hhi hd

private theorem unique_row {u v w : ℕ} (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (huv : u<v) (hcut : blueCut 268435456 u (u*v)) (hhi : 3*(u*v)*w < 2*268435456)
    (hd : 108917 ∣ 268435456-u*v*w) : (u,v,w) = (53,59,47147) := by
    have h49 : 49 ≤ u := by
      by_contra! h
      have lo := hcut.1
      have lim := Nat.pow_le_pow_left (show u≤48 by omega) 5
      omega
    have ha : u*v < 53*62 := by
      by_contra! h
      have lim := (Nat.pow_le_pow_left h 12).trans hcut.2.2
      norm_num at lim
    have hu56 : u ≤ 56 := by
      by_contra! h
      have le := Nat.mul_le_mul (show 57≤u by omega) (show 58≤v by omega)
      omega
    have he : u=53 := by
      interval_cases u <;> first | rfl | exfalso; norm_num at hu
    subst u
    have hv54 : 54 ≤ v := by omega
    have hv61 : v ≤ 61 := by omega
    have hv' : v=59 ∨ v=61 := by
      interval_cases v <;> first | decide | exfalso; norm_num at hv
    rcases hv' with rfl | rfl
    · have hew : w=47147 := only_residue (a:=3127) (by omega) (by decide) (by omega) hd (by decide) (by decide)
      simp [hew]
    · have hew : w=31317 := only_residue (a:=3233) (by omega) (by decide) (by omega) hd (by decide) (by decide)
      subst w
      norm_num at hw

/-- The only original row in the r=108917 column at N=2²⁸. This computes
the fiber by its two possible coefficients a, without enumerating a huge box. -/
theorem blue_concrete_prime_column :
    (switchBox 268435456 (blueCut 268435456)).filter (fun t => 108917 ∣ reflected 268435456 t) =
      {(53,59,47147)} := by
  apply fiber_from_prime_rows 268435456 108917 (53,59,47147)
  · norm_num [switchBox,blueCut]
  · change 108917 ∣ 121006787
    decide
  · exact fun _ _ _ => unique_row

/-- This isolated original column has positive long weight. -/
theorem blue_concrete_column_positive :
    reverseLevel 268435456 = 128 ∧
    (∑ t ∈ (switchBox 268435456 (blueCut 268435456)).filter (fun t => 108917 ∣ reflected 268435456 t),
      reverseTailRow (reflected 268435456 t) (reverseLevel 268435456)) =
      Real.log (108917:ℝ)/Real.log (121006787:ℝ) ∧ 0 < Real.log (108917:ℝ)/Real.log (121006787:ℝ) := by
  have hroot : (268435456:ℝ)^(1/4:ℝ) = 128 := by
    rw [show (268435456:ℝ)=(128:ℝ)^4 by norm_num,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤128)]
    norm_num
  have hD : reverseLevel 268435456=128 := by unfold reverseLevel; push_cast; rw [hroot]; norm_num
  refine ⟨hD,?_,div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))⟩
  rw [blue_concrete_prime_column,sum_singleton,hD]
  change reverseTailRow (11*101*108917) 128 = _
  exact reverse_tail_crossing_triple (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 101)
    (by norm_num : Nat.Prime 108917) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms blue_concrete_prime_column
#print axioms blue_concrete_column_positive

end RoughFifthSwitch
