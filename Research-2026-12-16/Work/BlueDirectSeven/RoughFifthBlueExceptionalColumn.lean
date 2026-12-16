import RoughFifthBlueRectangleCounts

open Finset Filter
namespace RoughFifthSwitch

private theorem original_data {N : ℕ} {t : Triple} (ht : t ∈ switchBox N (blueCut N)) :
    OrderedPrimes t ∧ (t.1*t.2.1).Coprime N ∧ (t.1*t.2.1)^12 ≤ N^5 ∧
      N < 3*(t.1*t.2.1)*t.2.2 ∧ product t < N := by
  classical
  obtain ⟨hm,huv,hvw,hcut,hcop,hlo,hhi⟩ := mem_filter.mp ht
  obtain ⟨hu,hvw'⟩ := mem_product.mp hm
  obtain ⟨hv,hw⟩ := mem_product.mp hvw'
  have hi : 3*product t < 2*N := by simpa only [product,mul_assoc] using hhi
  exact ⟨⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,(mem_filter.mp hw).2,huv,hvw⟩,
    hcop,hcut.2.2,hlo,by omega⟩

theorem blue_third_prime_above_sqrt {N : ℕ} (hN : 3^12 ≤ N) {t : Triple}
    (ht : t ∈ switchBox N (blueCut N)) : N < t.2.2^2 := by
  obtain ⟨_,_,ha,hw,_⟩ := original_data ht
  by_contra! hsmall
  have h : t.2.2^12 ≤ N^6 := by
    rw [show 12 = 2*6 by decide, pow_mul]
    exact Nat.pow_le_pow_left hsmall 6
  have hlt := Nat.pow_lt_pow_left hw (by decide : 12≠0)
  have hbound : (3*(t.1*t.2.1)*t.2.2)^12 ≤ N^12 := calc
    _ = 3^12*((t.1*t.2.1)^12*t.2.2^12) := by ring
    _ ≤ N*(N^5*N^6) := Nat.mul_le_mul hN (Nat.mul_le_mul ha h)
    _ = _ := by ring
  exact hlt.not_ge hbound

/-- If the column prime divides N, it is forced to equal the original third prime. -/
theorem blue_ramified_incidence {N r : ℕ} {t : Triple} (ht : t ∈ switchBox N (blueCut N))
    (hp : r.Prime) (hN : r ∣ N) (hn : r ∣ reflected N t) : r=t.2.2 := by
  obtain ⟨ho,hcop,_,_,hprod⟩ := original_data ht
  have hd := Nat.dvd_sub hN hn
  rw [reflected,Nat.sub_sub_self hprod.le] at hd
  rcases hp.dvd_mul.mp hd with ha | hw
  · exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.one_lt ha hN hcop)
  · exact (Nat.prime_dvd_prime_iff_eq hp ho.2.2.1).mp hw

private theorem same_large_divisor {N r s : ℕ} (hN : 0 < N)
    (hr : r.Prime) (hs : s.Prime) (hrN : r ∣ N) (hsN : s ∣ N)
    (hrbig : N < r^2) (hsbig : N < s^2) : r=s := by
  by_contra hne
  have hc := (Nat.coprime_primes hr hs).mpr hne
  have h := Nat.le_of_dvd hN (hc.mul_dvd_of_dvd_of_dvd hrN hsN)
  rcases le_total r s with hle | hle
  · exact hrbig.not_ge ((show r^2 ≤ r*s by rw [pow_two]; exact Nat.mul_le_mul_left r hle).trans h)
  · exact hsbig.not_ge ((show s^2 ≤ r*s by rw [pow_two]; exact Nat.mul_le_mul_right s hle).trans h)

/-- Over all primes dividing N at once, the actual incidence pairs inject into
the positive integers through √N via m=(N-uvw)/r. -/
theorem blue_ramified_batch_card {N : ℕ} (hN : 3^12 ≤ N) (P : Finset ℕ)
    (hP : ∀ r ∈ P, r.Prime ∧ r ∣ N) {S : Finset Triple} (hS : S ⊆ switchBox N (blueCut N)) :
    (columnIncidences N P S).card ≤ N.sqrt := by
  classical
  let A := columnIncidences N P S
  let co := fun x : ℕ × Triple => reflected N x.2 / x.1
  have hNpos : 0 < N := by omega
  have data (x : ℕ × Triple) (hx : x ∈ A) :
      x.1.Prime ∧ x.1 ∣ N ∧ N < x.1^2 ∧ x.2 ∈ switchBox N (blueCut N) ∧
      co x*x.1 = reflected N x.2 := by
    obtain ⟨hpair,hd⟩ := mem_filter.mp hx
    obtain ⟨hp,hs⟩ := mem_product.mp hpair
    obtain ⟨hprime,hdiv⟩ := hP x.1 hp
    have ht := hS hs
    exact ⟨hprime,hdiv,blue_ramified_incidence ht hprime hdiv hd ▸ blue_third_prime_above_sqrt hN ht,
      ht,Nat.div_mul_cancel hd⟩
  have hinj : Set.InjOn co A := by
    intro x hx y hy hxy
    obtain ⟨hp,hd,hbig,ht,he⟩ := data x hx
    obtain ⟨hp',hd',hbig',ht',he'⟩ := data y hy
    have hr := same_large_divisor hNpos hp hp' hd hd' hbig hbig'
    have hn : reflected N x.2=reflected N y.2 := by rw [← he,← he',hxy,hr]
    obtain ⟨ho,_,_,_,hprod⟩ := original_data ht
    obtain ⟨ho',_,_,_,hprod'⟩ := original_data ht'
    apply Prod.ext hr (product_injOn ho ho' ?_)
    unfold reflected at hn
    omega
  have hsub : A.image co ⊆ Icc 1 N.sqrt := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hd,hbig,ht,he⟩ := data x hx
    have hn : 0 < reflected N x.2 := Nat.sub_pos_of_lt (original_data ht).2.2.2.2
    have hm : 0 < co x := Nat.pos_of_mul_pos_right (he ▸ hn)
    have hmr : co x*x.1 ≤ N := he.le.trans (Nat.sub_le ..)
    have hlt : co x < x.1 := by
      by_contra! hh
      exact hbig.not_ge ((show x.1^2 ≤ co x*x.1 by rw [pow_two]; exact Nat.mul_le_mul_right _ hh).trans hmr)
    exact mem_Icc.mpr ⟨hm,Nat.le_sqrt.mpr ((Nat.mul_le_mul_left (co x) hlt.le).trans hmr)⟩
  calc
    _ = (A.image co).card := (card_image_of_injOn hinj).symm
    _ ≤ (Icc 1 N.sqrt).card := card_le_card hsub
    _ = _ := by simp

#print axioms blue_third_prime_above_sqrt
#print axioms blue_ramified_incidence
#print axioms blue_ramified_batch_card

private theorem column_mass_card {N : ℕ} {P : Finset ℕ} (hP : ∀ r ∈ P, Nat.Prime r)
    {S : Finset Triple} (hS : S ⊆ switchBox N (blueCut N)) :
    0 ≤ ∑ r ∈ P,largePrimeColumn N r S ∧
    (∑ r ∈ P,largePrimeColumn N r S) ≤ ((columnIncidences N P S).card:ℝ) := by
  classical
  let A := columnIncidences N P S
  have he : (∑ r ∈ P,largePrimeColumn N r S) =
      ∑ x ∈ A,Real.log (x.1:ℝ)/Real.log (reflected N x.2:ℝ) := by
    simp [A,columnIncidences,largePrimeColumn,sum_filter,sum_product]
  rw [he]
  refine ⟨sum_nonneg (fun _ _ => div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)),?_⟩
  have hu (x : ℕ × Triple) (hx : x ∈ A) : Real.log (x.1:ℝ)/Real.log (reflected N x.2:ℝ) ≤ 1 := by
    obtain ⟨hpair,hd⟩ := mem_filter.mp hx
    obtain ⟨hr,hs⟩ := mem_product.mp hpair
    have hn : 0 < reflected N x.2 := Nat.sub_pos_of_lt (original_data (hS hs)).2.2.2.2
    have hle := Nat.le_of_dvd hn hd
    have hpos := (hP x.1 hr).one_lt.trans_le hle
    apply (div_le_one (Real.log_pos (by exact_mod_cast hpos))).mpr
    exact Real.log_le_log (by exact_mod_cast (hP x.1 hr).pos) (by exact_mod_cast hle)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s:=A) hu

/-- Both signs together lose at most ε times the official window when all
columns dividing N are removed. Any subset of these columns is allowed. -/
theorem blue_ramified_batch_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ P : Finset ℕ, (∀ r ∈ P, r.Prime ∧ r ∣ N) →
      ∀ T ⊆ switchBox N (blueCut N), ∀ V ⊆ switchBox N (blueCut N),
        |∑ r ∈ P,(largePrimeColumn N r T-largePrimeColumn N r V)| ≤ ε*((roughWindow N).card:ℝ) := by
  obtain ⟨c,hc,hw⟩ := roughWindow_mass_eventually
  filter_upwards [weightedBox_budget_eventually_le (ε*c) (mul_pos hε hc),hw,eventually_ge_atTop (3^12:ℕ)]
    with N hbud hwin hN he P hP T hT V hV
  have bound (S : Finset Triple) (hS : S ⊆ switchBox N (blueCut N)) :
      0 ≤ (∑ r ∈ P,largePrimeColumn N r S) ∧ (∑ r ∈ P,largePrimeColumn N r S) ≤ (N.sqrt:ℝ) := by
    obtain ⟨hlo,hhi⟩ := column_mass_card (fun r hr => (hP r hr).1) hS
    exact ⟨hlo,hhi.trans (by exact_mod_cast blue_ramified_batch_card hN P hP hS)⟩
  have hdiff : |∑ r ∈ P,(largePrimeColumn N r T-largePrimeColumn N r V)| ≤ (N.sqrt:ℝ) := by
    rw [sum_sub_distrib,abs_le]
    obtain ⟨h₁,h₂⟩ := bound T hT
    obtain ⟨h₃,h₄⟩ := bound V hV
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  apply hdiff.trans
  have hlog := Nat.log_pos (b:=2) (by decide) (show 2 ≤ N by omega)
  have hs : N.sqrt ≤ N.sqrt*(Nat.log 2 N + (thirdFactorBound N).sqrt*Nat.log 2 (thirdFactorBound N)) :=
    (Nat.mul_one N.sqrt).symm.le.trans (Nat.mul_le_mul_left _ (by omega))
  apply (Nat.cast_le (α:=ℝ).mpr hs).trans
  apply hbud.trans
  have hden : 0 < (Real.log (N:ℝ))^2 := sq_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1<N by omega)))
  apply (div_le_iff₀ hden).mpr
  linarith only [mul_le_mul_of_nonneg_left (hwin he) hε.le]

#print axioms blue_ramified_batch_negligible

/-- The count estimate still needed in the primitive columns plus the
unaltered signed remainder on the other original rows. -/
noncomputable def coprimeEndpointBalance (N : ℕ) : ℝ :=
  let P := ((Nat.primesLE N).filter (reverseLevel N < ·)).filter (fun r => ¬ r ∣ N)
  let S := afterCloseTwoVisible N
  let T := twoVisibleCrossings N S
  let U := S \ T
  let V := roughNegativeRows N U
  batchEndpoint N P T V + ∑ t ∈ U \ V,reverseTailRow (reflected N t) (reverseLevel N)

theorem blue_frozen_of_coprime_endpoint
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      coprimeEndpointBalance N ≤ ε*((roughWindow N).card:ℝ)) : blueFrozenStatement := by
  classical
  apply blue_frozen_iff_common_prime_balance.mpr
  intro ε hε
  let δ := ε/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [h δ hδ, blue_ramified_batch_negligible δ hδ,
    blue_batch_endpoint_negligible δ hδ] with N hraw hbad hgood he
  let R := (Nat.primesLE N).filter (reverseLevel N < ·)
  let S := afterCloseTwoVisible N
  let T := twoVisibleCrossings N S
  let U := S \ T
  let V := roughNegativeRows N U
  let f := fun r => largePrimeColumn N r T-largePrimeColumn N r V
  let rem := ∑ t ∈ U \ V,reverseTailRow (reflected N t) (reverseLevel N)
  let size := ((roughWindow N).card:ℝ)
  let P := R.filter (fun r => ¬ r ∣ N)
  let B := R.filter (fun r => r ∣ N)
  have hS : S ⊆ switchBox N (blueCut N) := sdiff_subset.trans (sdiff_subset.trans
    (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))))
  have hT : T ⊆ switchBox N (blueCut N) := (filter_subset ..).trans hS
  have hV : V ⊆ switchBox N (blueCut N) := (filter_subset ..).trans (sdiff_subset.trans hS)
  have prime (r : ℕ) (hr : r ∈ R) := Nat.prime_of_mem_primesLE (mem_filter.mp hr).1
  have h₁ : (∑ r ∈ B,f r) ≤ δ*size := (le_abs_self _).trans (hbad he B
    (fun r hr => ⟨prime r (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩) T hT V hV)
  have h₂ : (∑ r ∈ P,f r) ≤ batchEndpoint N P T V + δ*size :=
    hgood he P (fun r hr => prime r (mem_filter.mp hr).1)
  have h₃ : batchEndpoint N P T V + rem ≤ δ*size := hraw he
  have hs : (∑ r ∈ B,f r)+(∑ r ∈ P,f r) = ∑ r ∈ R,f r := sum_filter_add_sum_filter_not ..
  change (∑ r ∈ R,f r)+rem ≤ ε*size
  rw [← hs]
  dsimp only [δ] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

#print axioms blue_frozen_of_coprime_endpoint
end RoughFifthSwitch
