import RoughFifthBlueCrossing
import Conjectures.TwinPrimes.CofactorTwoLinearSieve

open Finset

namespace RoughFifthSwitch

/-- A proof of unusable residue classes for the two affine forms, following
the finite two-form Selberg sieve in Conjectures.TwinPrimes.CofactorTwoLinearSieve.
Here both slopes can vary, and the determinant is the original even N. -/
def switchBadClasses (ℓ a b w r : ℕ) [NeZero ℓ] : Finset (ZMod ℓ) :=
  univ.filter (fun t => ((w:ZMod ℓ)+b*t)*((r:ZMod ℓ)-a*t) = 0)

noncomputable def switchRootCount (d a b w r : ℕ) : ℕ :=
  Nat.card {t : ZMod d // ((w:ZMod d)+b*t)*((r:ZMod d)-a*t) = 0}

private theorem switchRootCount_card (d a b w r : ℕ) [NeZero d] :
    switchRootCount d a b w r = (switchBadClasses d a b w r).card := by
  classical
  rw [switchRootCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private theorem quarter_floor_four_le (N : ℕ) : (reverseLevel N)^4 ≤ N := by
  let x := (N:ℝ)^(1/4:ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx4 : x^4 = (N:ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg ⌊x⌋₊) (Nat.floor_le hx) 4).trans_eq hx4

theorem blue_largest_prime_above_level {N : ℕ} {t : Triple} (ht : t ∈ switchBox N (blueCut N)) :
    reverseLevel N < t.2.2 := by
  classical
  let a := t.1*t.2.1
  obtain ⟨hpr,huv,hvw,_,_,hlo,_⟩ := mem_filter.mp ht
  have hu2 := (mem_filter.mp (mem_product.mp hpr).1).2.two_le
  have h3 : 3 ≤ t.2.2 := by omega
  have hlt : N < t.2.2^4 := lt_of_lt_of_le hlo (calc
    3*a*t.2.2 ≤ t.2.2*(t.2.2*t.2.2)*t.2.2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h3 (Nat.mul_le_mul (huv.le.trans hvw.le) hvw.le))
    _ = _ := by ring)
  by_contra! h
  exact hlt.not_ge ((Nat.pow_le_pow_left h 4).trans (quarter_floor_four_le N))

/-- Primitive line data for any cofactor of the reflection, including
composite cofactors. The two multiplier primes lie below the official level. -/
theorem reflected_multiplier_line {N p q k : ℕ} {t : Triple}
    (ht : t ∈ switchBox N (blueCut N)) (hp : p.Prime) (hq : q.Prime)
    (hpD : p ≤ reverseLevel N) (hqD : q ≤ reverseLevel N) (hnk : reflected N t = p*q*k) :
    let a := t.1*t.2.1
    let b := p*q
    a*t.2.2+b*k = N ∧ a.Coprime b ∧ (a*b).Coprime N := by
  classical
  let a := t.1*t.2.1
  let b := p*q
  obtain ⟨hpr,huv,hvw,_,haN,hlo,hhi⟩ := mem_filter.mp ht
  obtain ⟨hu,hvw'⟩ := mem_product.mp hpr
  obtain ⟨_,hw⟩ := mem_product.mp hvw'
  have hwP := (mem_filter.mp hw).2
  have hprod : a*t.2.2 ≤ N := by
    change 3*a*t.2.2 < 2*N at hhi
    rw [Nat.mul_assoc] at hhi
    omega
  have he : b*k = N-a*t.2.2 := hnk.symm
  have hN : a*t.2.2+b*k = N := by omega
  have habr : a.Coprime (b*k) := by
    apply (Nat.coprime_mul_left_add_right ..).mp
    rwa [hN]
  have hab := (Nat.coprime_mul_iff_right.mp habr).1
  have hDw := blue_largest_prime_above_level ht
  have hbw : b.Coprime t.2.2 := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes hp hwP).mpr (hpD.trans_lt hDw).ne,
     (Nat.coprime_primes hq hwP).mpr (hqD.trans_lt hDw).ne⟩
  have hbN : b.Coprime N := by
    rw [← hN,Nat.coprime_add_mul_left_right]
    exact Nat.coprime_mul_iff_right.mpr ⟨hab.symm,hbw⟩
  exact ⟨hN,hab,Nat.coprime_mul_iff_left.mpr ⟨haN,hbN⟩⟩

/-- On each matched pair, the two coefficients are coprime to one another
and to N. The largest original prime is strictly above the reflected cutoff. -/
theorem crossing_line_data {N : ℕ} {t x : Triple}
    (ht : t ∈ switchBox N (blueCut N)) (hx : x ∈ crossingRepresentations N {t}) :
    let a := t.1*t.2.1
    let b := x.1*x.2.1
    a*t.2.2+b*x.2.2 = N ∧ a.Coprime b ∧ (a*b).Coprime N := by
  classical
  obtain ⟨hm,_,_,_,himg⟩ := mem_filter.mp hx
  obtain ⟨hp,hqr⟩ := mem_product.mp hm
  obtain ⟨hq,_⟩ := mem_product.mp hqr
  obtain ⟨hpD,hpP⟩ := Nat.mem_primesLE.mp hp
  obtain ⟨hqD,hqP⟩ := Nat.mem_primesLE.mp hq
  exact reflected_multiplier_line ht hpP hqP hpD hqD
    (show product x = reflected N t by simpa using himg).symm

private theorem prime_coprime_not_both {ℓ a b : ℕ} (hl : ℓ.Prime) (h : a.Coprime b)
    (ha : (a:ZMod ℓ) = 0) : (b:ZMod ℓ) ≠ 0 := by
  intro hb
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨ℓ,hl,(ZMod.natCast_eq_zero_iff ..).mp ha,(ZMod.natCast_eq_zero_iff ..).mp hb⟩) h

theorem switch_bad_classes_card {ℓ a b w r N : ℕ} (hl : ℓ.Prime) (hN : a*w+b*r=N)
    (hab : a.Coprime b) (habN : (a*b).Coprime N) :
    switchRootCount ℓ a b w r = (if ℓ ∣ a*b*N then 1 else 2) := by
  classical
  let : Fact ℓ.Prime := ⟨hl⟩
  rw [switchRootCount_card]
  have he : (a:ZMod ℓ)*w+b*r = N := by
    simpa only [Nat.cast_add,Nat.cast_mul] using (congrArg (fun k : ℕ => (k:ZMod ℓ)) hN)
  have test : ℓ ∣ a*b*N ↔ (a:ZMod ℓ)=0 ∨ (b:ZMod ℓ)=0 ∨ (N:ZMod ℓ)=0 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_mul, mul_eq_zero,mul_eq_zero,or_assoc]
  simp only [test]
  have hwroot (hb : (b:ZMod ℓ) ≠ 0) (t : ZMod ℓ) :
      (w:ZMod ℓ)+b*t=0 ↔ t = -(w:ZMod ℓ)/b := by
    rw [eq_div_iff hb]
    constructor <;> intro h <;> linear_combination (norm := ring) h
  have hrroot (ha : (a:ZMod ℓ) ≠ 0) (t : ZMod ℓ) :
      (r:ZMod ℓ)-a*t=0 ↔ t = (r:ZMod ℓ)/a := by
    rw [eq_div_iff ha]
    constructor <;> intro h <;> linear_combination (norm := ring) -h
  by_cases ha : (a:ZMod ℓ)=0
  · have hb := prime_coprime_not_both hl hab ha
    have hNnz := prime_coprime_not_both hl (Nat.coprime_mul_iff_left.mp habN).1 ha
    have hr : (r:ZMod ℓ) ≠ 0 := by intro h; simp [ha,h] at he; exact hNnz he.symm
    have hset : switchBadClasses ℓ a b w r = {-(w:ZMod ℓ)/b} := by
      ext t
      simp [switchBadClasses,ha,hr,hwroot hb]
    simp [hset,ha]
  · by_cases hb : (b:ZMod ℓ)=0
    · have hNnz := prime_coprime_not_both hl (Nat.coprime_mul_iff_left.mp habN).2 hb
      have hw : (w:ZMod ℓ) ≠ 0 := by intro h; simp [hb,h] at he; exact hNnz he.symm
      have hset : switchBadClasses ℓ a b w r = {(r:ZMod ℓ)/a} := by
        ext t
        simp [switchBadClasses,hb,hw,hrroot ha]
      simp [hset,hb]
    · have hset : switchBadClasses ℓ a b w r = {-(w:ZMod ℓ)/b,(r:ZMod ℓ)/a} := by
        ext t
        simp [switchBadClasses, mul_eq_zero, hwroot hb,hrroot ha]
      have same : -(w:ZMod ℓ)/b = (r:ZMod ℓ)/a ↔ (N:ZMod ℓ)=0 := by
        rw [div_eq_div_iff hb ha,← he]
        constructor <;> intro h <;> linear_combination (norm := ring) -h
      by_cases hn : (N:ZMod ℓ)=0
      · simp [hset,same.mpr hn,hn]
      · rw [hset,card_pair (fun h => hn (same.mp h))]
        simp [ha,hb,hn]

/-- Local sieve data specialized to actual crossing triples in the official
box. The exceptional primes, including 2 for even N, remove one class. -/
theorem blue_crossing_local_root_count {N ℓ : ℕ} {t x : Triple}
    (ht : t ∈ switchBox N (blueCut N)) (hx : x ∈ crossingRepresentations N {t}) (hl : ℓ.Prime) :
    let a := t.1*t.2.1
    let b := x.1*x.2.1
    switchRootCount ℓ a b t.2.2 x.2.2 = (if ℓ ∣ a*b*N then 1 else 2) := by
  obtain ⟨he,hab,hcop⟩ := crossing_line_data ht hx
  exact switch_bad_classes_card hl he hab hcop

#print axioms crossing_line_data
#print axioms switch_bad_classes_card
#print axioms blue_crossing_local_root_count


open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337

/-- Every solution on the integer line is parametrized uniquely by the
offset t, so consecutive intervals of t are the actual sieve intervals. -/
theorem crossing_line_param {a b : ℕ} (hab : a.Coprime b) (hb : 0 < b)
    {w r w' r' : ℤ} (he : (a:ℤ)*w+b*r=(a:ℤ)*w'+b*r') :
    ∃! t : ℤ, w'=w+b*t ∧ r'=r-a*t := by
  have hdiff : (a:ℤ)*(w'-w) = b*(r-r') := by linarith only [he]
  have hdiv : (b:ℤ) ∣ (a:ℤ)*(w'-w) := ⟨r-r', hdiff⟩
  obtain ⟨t,ht⟩ := (Nat.isCoprime_iff_coprime.mpr hab.symm).dvd_of_dvd_mul_left hdiv
  have hr : r-r' = (a:ℤ)*t := by
    apply mul_left_cancel₀ (by exact_mod_cast hb.ne' : (b:ℤ) ≠ 0)
    rw [← hdiff,ht]
    ring
  refine ⟨t,⟨by linarith only [ht],by linarith only [hr]⟩,?_⟩
  intro s hs
  apply mul_left_cancel₀ (by exact_mod_cast hb.ne' : (b:ℤ) ≠ 0)
  linarith only [hs.1,ht]

private theorem switchRootCount_mul {d e : ℕ} (h : d.Coprime e) (a b w r : ℕ) :
    switchRootCount (d*e) a b w r = switchRootCount d a b w r * switchRootCount e a b w r := by
  classical
  let E := ZMod.chineseRemainder h
  let R := fun m : ℕ => {t : ZMod m // ((w:ZMod m)+b*t)*((r:ZMod m)-a*t)=0}
  have eqv : R (d*e) ≃ R d × R e := by
    apply (Equiv.subtypeEquiv E.toEquiv ?_).trans Equiv.subtypeProdEquivProd
    intro t
    change ((w:ZMod (d*e))+b*t)*((r:ZMod (d*e))-a*t)=0 ↔
      ((w:ZMod d)+b*(E t).1)*((r:ZMod d)-a*(E t).1)=0 ∧
      ((w:ZMod e)+b*(E t).2)*((r:ZMod e)-a*(E t).2)=0
    have hh := E.injective.eq_iff (a:=((w:ZMod (d*e))+b*t)*((r:ZMod (d*e))-a*t)) (b:=0)
    simpa only [map_mul,map_add,map_sub,map_natCast,map_zero,Prod.ext_iff,Prod.fst_mul,Prod.snd_mul,
      Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.fst_natCast,Prod.snd_natCast,
      Prod.fst_zero,Prod.snd_zero] using hh.symm
  change Nat.card (R (d*e)) = Nat.card (R d)*Nat.card (R e)
  rw [Nat.card_congr eqv, Nat.card_prod]

private theorem switchRootCount_prime_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (a b w r : ℕ) :
    switchRootCount (∏ p ∈ s,p) a b w r = ∏ p ∈ s,switchRootCount p a b w r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    rw [switchRootCount_card]
    have h : switchBadClasses 1 a b w r = univ := filter_true_of_mem (fun _ _ => Subsingleton.elim _ _)
    simp [h]
  | @insert p s hp ih =>
    have hpp := hs p (mem_insert_self ..)
    have hps (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s,q) := Nat.Coprime.prod_right (fun q hq =>
      (Nat.coprime_primes hpp (hps q hq)).mpr (fun he => hp (he ▸ hq)))
    rw [prod_insert hp,switchRootCount_mul hcop,ih hps,prod_insert hp]

theorem switch_root_count_eq_goldbach {N a b w r : ℕ} (he : a*w+b*r=N)
    (hab : a.Coprime b) (hcop : (a*b).Coprime N) {d : ℕ} (hd : Squarefree d) :
    switchRootCount d a b w r = goldbachSieveRootCount (a*b*N) d := by
  rw [goldbachSieveRootCount_squarefree _ _ hd]
  calc
    _ = switchRootCount (∏ p ∈ d.primeFactors,p) a b w r := by rw [Nat.prod_primeFactors_of_squarefree hd]
    _ = _ := (switchRootCount_prime_product _ (fun _ hp => Nat.prime_of_mem_primeFactors hp) ..).trans
      (prod_congr rfl (fun p hp => switch_bad_classes_card (Nat.prime_of_mem_primeFactors hp) he hab hcop))

private theorem primitive_line_discrepancy {N d a b w k : ℕ} [NeZero d]
    (he : a*w+b*k=N) (hab : a.Coprime b) (hcop : (a*b).Coprime N)
    (hd : Squarefree d) (s H : ℕ) :
    let roots := goldbachSieveRootCount (a*b*N) d
    |(((Ico s (s+H)).filter (fun j : ℕ => ((w:ZMod d)+b*(j:ZMod d))*
      ((k:ZMod d)-a*(j:ZMod d)) = 0)).card:ℝ) - (H:ℝ)*roots/d| ≤ roots := by
  have hn := (switchRootCount_card d a b w k).symm.trans
    (switch_root_count_eq_goldbach he hab hcop hd)
  have h := zmod_predicate_Ico_discrepancy d
    (fun z => ((w:ZMod d)+(b:ℕ)*z)*((k:ZMod d)-(a:ℕ)*z)=0) s H
  unfold switchBadClasses at hn
  simpa only [hn] using h

/-- In any interval of offsets, the error in counting divisibility by a
squarefree modulus costs at most one copy of its explicit root count. -/
theorem blue_crossing_interval_discrepancy {N d : ℕ} [NeZero d] {t x : Triple}
    (ht : t ∈ switchBox N (blueCut N)) (hx : x ∈ crossingRepresentations N {t})
    (hd : Squarefree d) (s H : ℕ) :
    let a := t.1*t.2.1
    let b := x.1*x.2.1
    let roots := goldbachSieveRootCount (a*b*N) d
    |(((Ico s (s+H)).filter (fun j : ℕ => ((t.2.2:ZMod d)+b*(j:ZMod d))*
      ((x.2.2:ZMod d)-a*(j:ZMod d)) = 0)).card:ℝ) - (H:ℝ)*roots/d| ≤ roots := by
  obtain ⟨he,hab,hcop⟩ := crossing_line_data ht hx
  exact primitive_line_discrepancy he hab hcop hd s H

#print axioms crossing_line_param
#print axioms switch_root_count_eq_goldbach
#print axioms blue_crossing_interval_discrepancy


/-- Sift both forms along the primitive line with any squarefree product P. -/
theorem primitive_squarefree_line_upper {N a b w k : ℕ} (hline : a*w+b*k=N) (hab : a.Coprime b)
    (hcop : (a*b).Coprime N) (hEven : Even N) (s H P z : ℕ) (hP : Squarefree P) (hz : 1 ≤ z)
    (hwindow : ∀ j ∈ Ico s (s+H), a*j ≤ k) :
    (((Ico s (s+H)).filter (fun j => P.Coprime ((w+b*j)*(k-a*j)))).card:ℝ) ≤
      (H:ℝ)/GoldbachSelberg.denominator (a*b*N) P z +
        (z:ℝ)^2*(1+Real.log (z:ℝ))^4 := by
  classical
  let u := a*b*N
  let A := Ico s (s+H)
  let f := fun j : ℕ => (w+b*j)*(k-a*j)
  have hu : 2 ∣ u := (even_iff_two_dvd.mp hEven).trans (dvd_mul_left ..)
  let S := PrimePairSieve.imageSieve A f P hP (goldbachSieveDensity u)
    (goldbachSieveDensity_isMultiplicative u) (fun p hp _ => goldbachSieveDensity_prime_pos u p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one u p hp (fun _ => hu))
  have hA : A.card = H := by simp [A,Nat.card_Ico]
  have hrem (d : ℕ) [NeZero d] (hd : Squarefree d) :
      |S.rem d| ≤ (goldbachSieveRootCount u d : ℝ) := by
    have he : A.filter (fun j => d ∣ f j) =
        A.filter (fun j : ℕ => ((w:ZMod d)+b*(j:ZMod d))*((k:ZMod d)-a*(j:ZMod d))=0) := by
      apply filter_congr
      intro j hj
      rw [← ZMod.natCast_eq_zero_iff]
      have hj' : a*j ≤ k := hwindow j hj
      simp only [f, Nat.cast_sub hj', Nat.cast_mul, Nat.cast_add]
    have hh := primitive_line_discrepancy hline hab hcop hd s H
    change |S.multSum d - goldbachSieveDensity u d * (A.card:ℝ)| ≤ _
    rw [show S.multSum d = ((A.filter (fun j => d ∣ f j)).card:ℝ) from
      PrimePairSieve.imageSieve_multSum ..,hA,he,goldbachSieveDensity_apply]
    rw [div_mul_eq_mul_div, mul_comm (goldbachSieveRootCount u d:ℝ) (H:ℝ)]
    exact hh
  have hnormal : SelbergOptimal.normalizer S z = GoldbachSelberg.denominator u P z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro d _
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have hh := SelbergOptimal.siftedSum_le_log_error S hz (by
    intro m hm n hn
    let : NeZero m := ⟨(Nat.pos_of_mem_divisors hm).ne'⟩
    let : NeZero n := ⟨(Nat.pos_of_mem_divisors hn).ne'⟩
    let : NeZero (m.lcm n) := ⟨Nat.lcm_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    have hmd := Nat.dvd_of_mem_divisors hm
    have hnd := Nat.dvd_of_mem_divisors hn
    refine (hrem _ (hP.squarefree_of_dvd (Nat.lcm_dvd hmd hnd))).trans ?_
    exact_mod_cast (goldbachSieveRootCount_lcm_le u m n).trans (Nat.mul_le_mul
      (goldbachSieveRootCount_le_two_pow u m (hP.squarefree_of_dvd hmd))
      (goldbachSieveRootCount_le_two_pow u n (hP.squarefree_of_dvd hnd))))
  have hs : S.siftedSum = ((A.filter (fun j => P.Coprime (f j))).card:ℝ) :=
    PrimePairSieve.imageSieve_siftedSum ..
  have hmass : S.totalMass = (H:ℝ) := by change (A.card:ℝ) = _; rw [hA]
  simpa only [hs,hmass,hnormal] using hh

/-- The Selberg denominator controls the whole sifted primitive line. The
cofactor can be composite provided it has no prime divisor up to y. -/
theorem primitive_rough_line_upper {N a b w k : ℕ} (hline : a*w+b*k=N) (hab : a.Coprime b)
    (hcop : (a*b).Coprime N) (hEven : Even N) (s H y z : ℕ) (hz : 1 ≤ z)
    (hwindow : ∀ j ∈ Ico s (s+H), a*j ≤ k) :
    (((Ico s (s+H)).filter (fun j => (primorial y).Coprime ((w+b*j)*(k-a*j)))).card:ℝ) ≤
      (H:ℝ)/GoldbachSelberg.denominator (a*b*N) (primorial y) z +
        (z:ℝ)^2*(1+Real.log (z:ℝ))^4 := by
  exact primitive_squarefree_line_upper hline hab hcop hEven s H (primorial y) z (squarefree_primorial y) hz hwindow

#print axioms primitive_rough_line_upper

/-- A finite upper sieve for prime pairs on a matched Blue line. The starting
pair is from the actual boxes. The interval may extend to any offset with
nonnegative reflected cofactor; the denominator is the explicit Goldbach
Selberg sum for a*b*N. -/
theorem blue_crossing_prime_pair_upper {N : ℕ} {t x : Triple}
    (ht : t ∈ switchBox N (blueCut N)) (hx : x ∈ crossingRepresentations N {t})
    (hEven : Even N) (s H y z : ℕ) (hz : 1 ≤ z)
    (hwindow : ∀ j ∈ Ico s (s+H), (t.1*t.2.1)*j ≤ x.2.2) :
    let a := t.1*t.2.1
    let b := x.1*x.2.1
    let P := primorial y
    (((Ico s (s+H)).filter (fun j => (t.2.2+b*j).Prime ∧ (x.2.2-a*j).Prime ∧
       y < t.2.2+b*j ∧ y < x.2.2-a*j)).card : ℝ) ≤
       (H:ℝ)/GoldbachSelberg.denominator (a*b*N) P z + (z:ℝ)^2*(1+Real.log (z:ℝ))^4 := by
  classical
  let a := t.1*t.2.1
  let b := x.1*x.2.1
  let P := primorial y
  obtain ⟨he,hab,hcop⟩ := crossing_line_data ht hx
  refine le_trans ?_ (primitive_rough_line_upper he hab hcop hEven s H y z hz hwindow)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨hj,hw,hr,hyw,hyr⟩ := mem_filter.mp hj
  have cop {q : ℕ} (hp : q.Prime) (h : y < q) : P.Coprime q := by
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hdiv
    have hmem : q ∈ (primorial y).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hdiv,primorial_ne_zero y⟩
    rw [primeFactors_primorial] at hmem
    exact h.not_ge (Nat.mem_primesLE.mp hmem).1
  exact mem_filter.mpr ⟨hj,(cop hw hyw).mul_right (cop hr hyr)⟩

#print axioms blue_crossing_prime_pair_upper


open Filter Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux

private theorem prime_pair_small_cost {A : Finset ℕ} {w r a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hwin : ∀ j ∈ A, a*j ≤ r) (y : ℕ) :
    let pairs := A.filter (fun j => (w+b*j).Prime ∧ (r-a*j).Prime)
    pairs.card ≤ (A.filter (fun j => (w+b*j).Prime ∧ (r-a*j).Prime ∧
      y < w+b*j ∧ y < r-a*j)).card + 2*y := by
  classical
  let L := A.filter (fun j => (w+b*j).Prime ∧ w+b*j ≤ y)
  let R := A.filter (fun j => (r-a*j).Prime ∧ r-a*j ≤ y)
  let T := A.filter (fun j => (w+b*j).Prime ∧ (r-a*j).Prime ∧ y < w+b*j ∧ y < r-a*j)
  have hl : L.card ≤ y := calc
    _ ≤ (Icc 1 y).card := card_le_card_of_injOn (fun j => w+b*j)
      (fun _ hj => mem_Icc.mpr ⟨(mem_filter.mp hj).2.1.pos,(mem_filter.mp hj).2.2⟩)
      (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h))
    _ = _ := by simp
  have hr : R.card ≤ y := calc
    _ ≤ (Icc 1 y).card := by
      apply card_le_card_of_injOn (fun j => r-a*j)
      · intro j hj
        exact mem_Icc.mpr ⟨(mem_filter.mp hj).2.1.pos,(mem_filter.mp hj).2.2⟩
      · intro j hj k hk he
        apply Nat.eq_of_mul_eq_mul_left ha
        have hjr := hwin j (mem_filter.mp hj).1
        have hkr := hwin k (mem_filter.mp hk).1
        change r-a*j = r-a*k at he
        omega
    _ = _ := by simp
  have hsub : A.filter (fun j => (w+b*j).Prime ∧ (r-a*j).Prime) ⊆ T ∪ (L ∪ R) := by
    intro j hj
    obtain ⟨hj,hw,hr⟩ := mem_filter.mp hj
    by_cases hL : y < w+b*j
    · by_cases hR : y < r-a*j
      · exact mem_union_left _ (mem_filter.mpr ⟨hj,hw,hr,hL,hR⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hj,hr,le_of_not_gt hR⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hj,hw,le_of_not_gt hL⟩))
  have hcard := (card_le_card hsub).trans (card_union_le ..)
  have hLR := card_union_le L R
  change _ ≤ T.card+2*y
  omega

theorem primitive_line_main_term_bound {H u y : ℕ} (he' : 2 ∣ u) (hu : 0 < u)
    (hy : 2 ≤ y) (hlog : Real.log (H:ℝ) ≤ 32*Real.log ((y:ℝ)+1)) :
    ((H:ℝ)/GoldbachSelberg.denominator u (primorial y) (y^8))*(Real.log (H:ℝ))^2 ≤
      4096*(H:ℝ)*CentralSelberg.singular u := by
  let L := Real.log (H:ℝ)
  let D := GoldbachSelberg.denominator u (primorial y) (y^8)
  have hz : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  have hD : 0 < D := GoldbachSelberg.denominator_pos u _ he' (squarefree_primorial _) hz
  have hsing := CentralSelberg.singular_one_le u
  have hden : L^2 ≤ 4096*CentralSelberg.singular u*D := by
    have hs := pow_le_pow_left₀ (Real.log_natCast_nonneg H) hlog 2
    have hE := CentralSelberg.euler_mass u y he' hu
    have hcut := CentralSelberg.retained u y he' hy
    change _ ≤ 2*CentralSelberg.singular u*CentralSelberg.mass u y at hE
    change CentralSelberg.mass u y ≤ 2*D at hcut
    dsimp [L]
    nlinarith only [hs,hE,mul_le_mul_of_nonneg_left hcut (a:=CentralSelberg.singular u) (by linarith)]
  calc
    ((H:ℝ)/D)*L^2 ≤ ((H:ℝ)/D)*(4096*CentralSelberg.singular u*D) :=
      mul_le_mul_of_nonneg_left hden (div_nonneg (Nat.cast_nonneg _) hD.le)
    _ = _ := by field_simp

/-- The dyadic-scale upper bound is uniform in both slopes and the chosen
offset. It counts actual prime pairs, including primes below the sieve
cutoff. The local singular factor contains precisely the divisors of abN. -/
theorem blue_crossing_uniform_prime_pair_upper :
    ∀ᶠ H : ℕ in atTop, ∀ {N : ℕ} {t x : Triple},
      t ∈ switchBox N (blueCut N) → x ∈ crossingRepresentations N {t} →
      Even N → ∀ s : ℕ, (∀ j ∈ Ico s (s+H), (t.1*t.2.1)*j ≤ x.2.2) →
      let a := t.1*t.2.1
      let b := x.1*x.2.1
      (((Ico s (s+H)).filter (fun j => (t.2.2+b*j).Prime ∧ (x.2.2-a*j).Prime)).card:ℝ) *
        (Real.log (H:ℝ))^2 ≤ 4114*(H:ℝ)*CentralSelberg.singular (a*b*N) := by
  classical
  filter_upwards [CentralSelberg.scales] with H hscale
  intro N t x ht hx he s hwin
  let a := t.1*t.2.1
  let b := x.1*x.2.1
  let u := a*b*N
  let L := Real.log (H:ℝ)
  obtain ⟨hdata,_,_⟩ := crossing_line_data ht hx
  obtain ⟨hm,_,_,_,_⟩ := mem_filter.mp hx
  obtain ⟨hp,hq'⟩ := mem_product.mp hm
  obtain ⟨hq,hr⟩ := mem_product.mp hq'
  have hb : 0 < b := Nat.mul_pos (Nat.mem_primesLE.mp hp).2.pos (Nat.mem_primesLE.mp hq).2.pos
  obtain ⟨hm',_,_,_,_,_,_⟩ := mem_filter.mp ht
  obtain ⟨hp',hqpr⟩ := mem_product.mp hm'
  obtain ⟨hq'',_⟩ := mem_product.mp hqpr
  have ha : 0 < a := Nat.mul_pos (mem_filter.mp hp').2.pos (mem_filter.mp hq'').2.pos
  have hN : 0 < N := hdata ▸ Nat.add_pos_right _ (Nat.mul_pos hb (Nat.mem_primesLE.mp hr).2.pos)
  have hu : 0 < u := Nat.mul_pos (Nat.mul_pos ha hb) hN
  have he' : 2 ∣ u := (even_iff_two_dvd.mp he).trans (dvd_mul_left ..)
  obtain ⟨y,hy,hlog,herr⟩ := hscale
  have hz : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  let D := GoldbachSelberg.denominator u (primorial y) (y^8)
  have hsing := CentralSelberg.singular_one_le u
  have hfirst := primitive_line_main_term_bound he' hu hy hlog
  change ((H:ℝ)/D)*L^2 ≤ 4096*(H:ℝ)*CentralSelberg.singular u at hfirst
  have hbnd := blue_crossing_prime_pair_upper ht hx he s H y (y^8) hz hwin
  let B := (Ico s (s+H)).filter (fun j => (t.2.2+b*j).Prime ∧ (x.2.2-a*j).Prime)
  let G := (Ico s (s+H)).filter (fun j => (t.2.2+b*j).Prime ∧ (x.2.2-a*j).Prime ∧
    y < t.2.2+b*j ∧ y < x.2.2-a*j)
  have hsmall : (B.card:ℝ) ≤ (G.card:ℝ)+2*(y:ℝ) := by exact_mod_cast prime_pair_small_cost ha hb hwin y
  let E := ((y^8:ℕ):ℝ)^2*(1+Real.log ((y^8:ℕ):ℝ))^4
  change (G.card:ℝ) ≤ (H:ℝ)/D+E at hbnd
  change (E+2*(y:ℝ))*L^2 ≤ 18*(H:ℝ) at herr
  change (B.card:ℝ)*L^2 ≤ 4114*(H:ℝ)*CentralSelberg.singular u
  have hbound := mul_le_mul_of_nonneg_right (show (B.card:ℝ) ≤ (H:ℝ)/D+E+2*(y:ℝ) by
    linarith only [hsmall,hbnd]) (sq_nonneg L)
  linarith only [hbound,hfirst,herr,mul_le_mul_of_nonneg_left hsing (Nat.cast_nonneg (α:=ℝ) H)]

#print axioms blue_crossing_uniform_prime_pair_upper


/-- The actual prime third coordinates occurring in the Blue box with
original multiplier a and reflected multiplier b. -/
noncomputable def crossingFiber (N a b : ℕ) : Finset ℕ := by
  classical
  exact ((switchBox N (blueCut N)).filter (fun t => t.1*t.2.1=a ∧
    ∃ x ∈ crossingRepresentations N {t}, x.1*x.2.1=b)).image (fun t => t.2.2)

private theorem fiber_mem {N a b w : ℕ} (hw : w ∈ crossingFiber N a b) :
    ∃ t ∈ switchBox N (blueCut N), ∃ x ∈ crossingRepresentations N {t},
      t.1*t.2.1=a ∧ x.1*x.2.1=b ∧ t.2.2=w := by
  classical
  obtain ⟨t,ht,he⟩ := mem_image.mp hw
  obtain ⟨ht,ha,x,hx,hb⟩ := mem_filter.mp ht
  exact ⟨t,ht,x,hx,ha,hb,he⟩

theorem reflected_line_sizes {N p q k : ℕ} {t : Triple} (ht : t ∈ switchBox N (blueCut N))
    (hp : p.Prime) (hq : q.Prime) (hpD : p ≤ reverseLevel N) (hqD : q ≤ reverseLevel N)
    (hk : 0 < k) (hnk : reflected N t = p*q*k) :
    let a := t.1*t.2.1
    let b := p*q
    let H := k/a+1
    0 < a ∧ 0 < b ∧ a*b*H ≤ 2*N ∧ N < (3*H)^12 := by
  classical
  let a := t.1*t.2.1
  let b := p*q
  let H := k/a+1
  have he := (reflected_multiplier_line ht hp hq hpD hqD hnk).1
  change a*t.2.2+b*k=N at he
  obtain ⟨hm,_,_,hcut,_,_,hhi⟩ := mem_filter.mp ht
  obtain ⟨hu,hvw⟩ := mem_product.mp hm
  obtain ⟨hv,_⟩ := mem_product.mp hvw
  have ha : 0 < a := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
  have hb : 0 < b := Nat.mul_pos hp.pos hq.pos
  have hN : 0 < N := he ▸ Nat.add_pos_right _ (Nat.mul_pos hb hk)
  have ha12 : a^12 ≤ N^5 := hcut.2.2
  have hb2 : b^2 ≤ N := calc
    _ ≤ (reverseLevel N * reverseLevel N)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul hpD hqD) 2
    _ = (reverseLevel N)^4 := by ring
    _ ≤ _ := quarter_floor_four_le N
  have hab12 : (a*b)^12 ≤ N^11 := calc
    _ = a^12*(b^2)^6 := by ring
    _ ≤ N^5*N^6 := Nat.mul_le_mul ha12 (Nat.pow_le_pow_left hb2 6)
    _ = _ := by ring
  have hab : a*b ≤ N := by
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : 12 ≠ 0)).not_ge
      (hab12.trans (Nat.pow_le_pow_right hN (by decide : 11 ≤ 12)))
  have hbr : b*k ≤ N := by omega
  have hH : a*H ≤ k+a := calc
    _ = (k/a)*a+a := by dsimp [H]; ring
    _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have htop : a*b*H ≤ 2*N := calc
    _ = b*(a*H) := by ring
    _ ≤ b*(k+a) := Nat.mul_le_mul_left b hH
    _ = b*k+a*b := by ring
    _ ≤ _ := by omega
  have hcent : N < 3*(b*k) := by
    change 3*a*t.2.2 < 2*N at hhi
    rw [Nat.mul_assoc] at hhi
    omega
  have hlow : N < (3*H)*(a*b) := calc
    _ < 3*(b*k) := hcent
    _ ≤ 3*(b*(H*a)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (by dsimp [H]; exact ((Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)).le))
    _ = _ := by ring
  have hh : N*N^11 < (3*H)^12*N^11 := calc
    _ = N^12 := by ring
    _ < ((3*H)*(a*b))^12 := Nat.pow_lt_pow_left hlow (by decide : 12 ≠ 0)
    _ = (3*H)^12*(a*b)^12 := mul_pow .. 
    _ ≤ _ := Nat.mul_le_mul_left _ hab12
  exact ⟨ha,hb,htop,(Nat.mul_lt_mul_right (pow_pos hN 11)).mp hh⟩

private theorem crossing_sizes {N : ℕ} {t x : Triple} (ht : t ∈ switchBox N (blueCut N))
    (hx : x ∈ crossingRepresentations N {t}) :
    let a := t.1*t.2.1
    let b := x.1*x.2.1
    let H := x.2.2/a+1
    0 < a ∧ 0 < b ∧ a*b*H ≤ 2*N ∧ N < (3*H)^12 := by
  classical
  obtain ⟨hm,_,_,_,himg⟩ := mem_filter.mp hx
  obtain ⟨hp,hqr⟩ := mem_product.mp hm
  obtain ⟨hq,hr⟩ := mem_product.mp hqr
  obtain ⟨hpD,hpP⟩ := Nat.mem_primesLE.mp hp
  obtain ⟨hqD,hqP⟩ := Nat.mem_primesLE.mp hq
  exact reflected_line_sizes ht hpP hqP hpD hqD (Nat.mem_primesLE.mp hr).2.pos
    (show product x = reflected N t by simpa using himg).symm

private theorem fiber_offsets {N a b : ℕ} {t x : Triple}
    (ht : t ∈ switchBox N (blueCut N)) (hx : x ∈ crossingRepresentations N {t})
    (ha : t.1*t.2.1=a) (hb : x.1*x.2.1=b) (hmin : ∀ w ∈ crossingFiber N a b, t.2.2 ≤ w) :
    let H := x.2.2/a+1
    (crossingFiber N a b).card ≤ ((Ico 0 H).filter (fun j =>
      (t.2.2+b*j).Prime ∧ (x.2.2-a*j).Prime)).card := by
  classical
  let H := x.2.2/a+1
  let T := (Ico 0 H).filter (fun j => (t.2.2+b*j).Prime ∧ (x.2.2-a*j).Prime)
  obtain ⟨he,hcop,_⟩ := crossing_line_data ht hx
  obtain ⟨ha0,hb0,_,_⟩ := crossing_sizes ht hx
  rw [ha,hb] at he hcop
  rw [ha] at ha0
  rw [hb] at hb0
  have hsub : crossingFiber N a b ⊆ T.image (fun j => t.2.2+b*j) := by
    intro w hw
    obtain ⟨t',ht',x',hx',ha',hb',hcoord⟩ := fiber_mem hw
    have he' := (crossing_line_data ht' hx').1
    rw [ha',hb',hcoord] at he'
    have heZ : (a:ℤ)*(t.2.2:ℤ)+b*(x.2.2:ℤ) = (a:ℤ)*(w:ℤ)+b*(x'.2.2:ℤ) := by
      exact_mod_cast he.trans he'.symm
    obtain ⟨j,⟨hwj,hrj⟩,_⟩ := crossing_line_param hcop hb0 heZ
    have hj : 0 ≤ j := by
      by_contra! h
      have hm := mul_neg_of_pos_of_neg (show (0:ℤ)<b by exact_mod_cast hb0) h
      have := (show (t.2.2:ℤ) ≤ w by exact_mod_cast hmin w hw)
      linarith only [this,hm,hwj]
    let i := j.toNat
    have hi : (i:ℤ) = j := Int.toNat_of_nonneg hj
    rw [← hi] at hwj hrj
    have hw' : t.2.2+b*i = w := by exact_mod_cast hwj.symm
    have hr' : x'.2.2 + a*i = x.2.2 := by
      exact_mod_cast (show (x'.2.2:ℤ)+(a:ℤ)*i = x.2.2 by linarith only [hrj])
    have hib : i < H := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha0).mpr (by
      rw [Nat.mul_comm i a]; omega))
    have hrnat : x.2.2-a*i = x'.2.2 := by omega
    have hwp := (mem_filter.mp (mem_product.mp (mem_product.mp (mem_filter.mp ht').1).2).2).2
    have hrp := (Nat.mem_primesLE.mp (mem_product.mp (mem_product.mp (mem_filter.mp hx').1).2).2).2
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,hib⟩,?_,?_⟩,hw'⟩
    · rwa [hw',← hcoord]
    · rwa [hrnat]
  exact (card_le_card hsub).trans card_image_le

/-- Uniform bound in the original N scale for the complete matched fiber
at fixed a=uv, b=pq, including both endpoints and every original w. -/
theorem blue_crossing_full_fiber_bound :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ a b : ℕ,
      ((crossingFiber N a b).card:ℝ)*(a:ℝ)*(b:ℝ)*(Real.log (N:ℝ))^2 ≤
        4739328*(N:ℝ)*CentralSelberg.singular (a*b*N) := by
  classical
  obtain ⟨M,hM⟩ := eventually_atTop.mp blue_crossing_uniform_prime_pair_upper
  filter_upwards [eventually_ge_atTop ((3*(M+3))^12)] with N hN he a b
  by_cases hB : (crossingFiber N a b).Nonempty
  · obtain ⟨t,ht,x,hx,ha,hb,hw⟩ := fiber_mem ((crossingFiber N a b).min'_mem hB)
    let H := x.2.2/a+1
    obtain ⟨ha0,hb0,hAH,hscale⟩ := crossing_sizes ht hx
    rw [ha,hb] at hAH
    rw [ha] at hscale ha0
    rw [hb] at hb0
    change a*b*H ≤ 2*N at hAH
    change N < (3*H)^12 at hscale
    have hMH : M+3 ≤ H := by
      by_contra! h
      have h3 := Nat.mul_le_mul_left 3 h.le
      exact (hN.trans_lt hscale).not_ge (Nat.pow_le_pow_left h3 12)
    have hwin (j) (hj : j ∈ Ico 0 (0+H)) : t.1*t.2.1*j ≤ x.2.2 := by
      rw [ha,Nat.mul_comm]
      apply (Nat.le_div_iff_mul_le ha0).mp
      simpa [H] using (mem_Ico.mp hj).2
    have hpair := hM H (by omega) ht hx he 0 hwin
    have hfiber := fiber_offsets ht hx ha hb (fun w h => hw.symm ▸ (crossingFiber N a b).min'_le w h)
    rw [ha,hb] at hpair
    simp only [zero_add] at hpair
    have hF : ((crossingFiber N a b).card:ℝ)*(Real.log (H:ℝ))^2 ≤
        4114*(H:ℝ)*CentralSelberg.singular (a*b*N) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber) (sq_nonneg _)).trans hpair
    have hpos : 0<N := by
      have : 0 < (3*(M+3))^12 := by positivity
      omega
    have hH : (3:ℝ) ≤ H := by exact_mod_cast (show 3 ≤ H by omega)
    have hlog : Real.log (N:ℝ) ≤ 24*Real.log (H:ℝ) := by
      have hh := Real.log_le_log (by exact_mod_cast hpos : (0:ℝ)<N)
        (show (N:ℝ) ≤ (3*(H:ℝ))^12 by exact_mod_cast hscale.le)
      rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith : (H:ℝ) ≠ 0)] at hh
      have hl := Real.log_le_log (by norm_num : (0:ℝ)<3) hH
      norm_num at hh
      linarith only [hh,hl]
    have hs := pow_le_pow_left₀ (Real.log_natCast_nonneg N) hlog 2
    let S := CentralSelberg.singular (a*b*N)
    have hsg : 0 ≤ S := zero_le_one.trans (CentralSelberg.singular_one_le _)
    have haHb : (a:ℝ)*(b:ℝ)*(H:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hAH
    calc
      _ ≤ ((crossingFiber N a b).card:ℝ)*(a:ℝ)*(b:ℝ)*(24*Real.log (H:ℝ))^2 :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 576*((a:ℝ)*(b:ℝ))*(((crossingFiber N a b).card:ℝ)*(Real.log (H:ℝ))^2) := by ring
      _ ≤ 576*((a:ℝ)*(b:ℝ))*(4114*(H:ℝ)*S) := mul_le_mul_of_nonneg_left hF (by positivity)
      _ = (576*4114*S)*((a:ℝ)*(b:ℝ)*(H:ℝ)) := by ring
      _ ≤ (576*4114*S)*(2*(N:ℝ)) := mul_le_mul_of_nonneg_left haHb (by positivity)
      _ = _ := by dsimp [S]; ring
  · rw [not_nonempty_iff_eq_empty.mp hB,card_empty]
    simp only [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (zero_le_one.trans (CentralSelberg.singular_one_le _))

#print axioms blue_crossing_full_fiber_bound


private theorem singular_eq_official (n : ℕ) : CentralSelberg.singular n = singularFactor n := by
  apply prod_congr rfl
  intro p hp
  have h : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
  field_simp [sub_ne_zero.mpr h.ne']
  ring

private theorem singular_prime_le_two {p : ℕ} (hp : p.Prime) : singularFactor p ≤ 2 := by
  rw [← singular_eq_official, CentralSelberg.singular, hp.primeFactors]
  by_cases h : 2 < p
  · have hh : 1 ≤ (p:ℝ)-2 := by
      have h3 : (3:ℝ) ≤ p := by exact_mod_cast h
      linarith
    simp only [filter_singleton, h, ite_true, prod_singleton]
    linarith only [(div_le_one (by linarith only [hh] : 0 < (p:ℝ)-2)).mpr hh]
  · simp [filter_singleton,h]

theorem reflected_line_singular_le {N p q k : ℕ} {t : Triple} (ht : t ∈ switchBox N (blueCut N))
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqD : q ≤ reverseLevel N)
    (hn : reflected N t=p*q*k) :
    CentralSelberg.singular ((t.1*t.2.1)*(p*q)*N) ≤ 16*singularFactor N := by
  classical
  obtain ⟨_,hab,hcop⟩ := reflected_multiplier_line ht hp hq (hpq.le.trans hqD) hqD hn
  obtain ⟨hm,huv,_,_,_,_,_⟩ := mem_filter.mp ht
  obtain ⟨hu,hvw⟩ := mem_product.mp hm
  obtain ⟨hv,_⟩ := mem_product.mp hvw
  have hpos (m : ℕ) : 0 ≤ singularFactor m :=
    (singular_eq_official m) ▸ (zero_le_one.trans (CentralSelberg.singular_one_le m))
  have htwo {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : p < q) : singularFactor (p*q) ≤ 4 := by
    rw [singularFactor_mul ((Nat.coprime_primes hp hq).mpr hl.ne)]
    exact (mul_le_mul (singular_prime_le_two hp) (singular_prime_le_two hq) (hpos _) (by norm_num)).trans_eq
      (by norm_num : (2:ℝ)*2=4)
  rw [singular_eq_official,singularFactor_mul hcop,singularFactor_mul hab]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul
    (htwo (mem_filter.mp hu).2 (mem_filter.mp hv).2 huv)
    (htwo hp hq hpq)
    (hpos _) (by norm_num)).trans_eq (by norm_num : (4:ℝ)*4 = 16)) (hpos _)

private theorem singular_fiber_le {N a b : ℕ} (hs : (crossingFiber N a b).Nonempty) :
    CentralSelberg.singular (a*b*N) ≤ 16*singularFactor N := by
  classical
  obtain ⟨w,hw⟩ := hs
  obtain ⟨t,ht,x,hx,ha,hb,_⟩ := fiber_mem hw
  obtain ⟨hm,hpq,_,_,he⟩ := mem_filter.mp hx
  obtain ⟨hp,hqr⟩ := mem_product.mp hm
  obtain ⟨hq,_⟩ := mem_product.mp hqr
  subst a
  subst b
  exact reflected_line_singular_le ht (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hq).2
    hpq (Nat.mem_primesLE.mp hq).1 (show product x = reflected N t by simpa using he).symm

/-- A common normalization for simultaneous summation over any sector of
(a,b). In particular, small total reciprocal weight is sufficient for a
sector to be negligible on the official rough-window scale. -/
theorem blue_crossing_sector_bound :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ P : Finset (ℕ × ℕ),
    (∑ i ∈ P, ((crossingFiber N i.1 i.2).card:ℝ))*(Real.log (N:ℝ))^2 ≤
      75829248*(N:ℝ)*singularFactor N*(∑ i ∈ P, 1/((i.1:ℝ)*(i.2:ℝ))) := by
  filter_upwards [blue_crossing_full_fiber_bound] with N hN he P
  rw [sum_mul, mul_sum]
  apply sum_le_sum
  rintro ⟨a,b⟩ _
  dsimp only
  have hpos : 0 ≤ singularFactor N :=
    (singular_eq_official N) ▸ (zero_le_one.trans (CentralSelberg.singular_one_le _))
  by_cases hB : (crossingFiber N a b).Nonempty
  · obtain ⟨w,hw⟩ := hB
    obtain ⟨t,ht,x,hx,ha,hb,_⟩ := fiber_mem hw
    obtain ⟨ha0,hb0,_⟩ := crossing_sizes ht hx
    rw [ha] at ha0
    rw [hb] at hb0
    have hab : 0 < (a:ℝ)*(b:ℝ) := by exact_mod_cast Nat.mul_pos ha0 hb0
    rw [← mul_div_assoc, mul_one]
    apply (le_div_iff₀ hab).mpr
    have hh := (hN he a b).trans (mul_le_mul_of_nonneg_left (singular_fiber_le ⟨w,hw⟩) (by positivity))
    linarith only [hh]
  · rw [not_nonempty_iff_eq_empty.mp hB,card_empty,Nat.cast_zero,zero_mul]
    positivity

#print axioms blue_crossing_sector_bound

end RoughFifthSwitch
