import RoughFifthBlueCrossingCounts

open Filter Finset
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337

namespace RoughFifthSwitch
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.CentralSelberg (index weight wgt rho wgt_pos denominator_as_sum)

private noncomputable def retainedWeight (u z : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ t ∈ A.powerset, if index t ≤ z then weight u t else 0

/-- Extend CentralSelberg.denominator_as_sum to a subset of the sieving primes. -/
private theorem denominator_subset {A : Finset ℕ} {y : ℕ} (hA : A ⊆ Nat.primesLE y)
    (u z : ℕ) : GoldbachSelberg.denominator u (index A) z = retainedWeight u z A := by
  classical
  have prime (t : Finset ℕ) (ht : t ⊆ A) : ∀ p ∈ t, p.Prime :=
    fun p hp => Nat.prime_of_mem_primesLE (hA (ht hp))
  have hAfac := Nat.primeFactors_prod (prime A Subset.rfl)
  have hA0 : 0 < index A := prod_pos (fun p hp => (prime A Subset.rfl p hp).pos)
  have hsq : Squarefree (index A) := (squarefree_primorial y).squarefree_of_dvd
    (prod_dvd_prod_of_subset _ _ id hA)
  have hfac (t) (ht : t ∈ A.powerset) : (index t).primeFactors = t :=
    Nat.primeFactors_prod (prime t (mem_powerset.mp ht))
  have hmap : (index A).divisors = A.powerset.image index := by
    ext d
    constructor
    · intro hd
      have hdiv := Nat.dvd_of_mem_divisors hd
      have hmono := Nat.primeFactors_mono hdiv hA0.ne'
      change d.primeFactors ⊆ (∏ p ∈ A,p).primeFactors at hmono
      rw [hAfac] at hmono
      exact mem_image.mpr ⟨d.primeFactors,mem_powerset.mpr hmono,
        Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdiv)⟩
    · rintro hh
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
      exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ id (mem_powerset.mp ht),hA0.ne'⟩
  unfold GoldbachSelberg.denominator retainedWeight
  rw [hmap, sum_image (fun a ha b hb hh => (hfac a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b hb)))]
  apply sum_congr rfl
  intro t ht
  split_ifs
  · rw [hfac t ht,index,(goldbachSieveDensity_isMultiplicative u).map_prod_of_prime t (prime t (mem_powerset.mp ht))]
    exact prod_mul_distrib.symm
  · rfl

private theorem weight_le_one_of_dvd {u p : ℕ} (hp : p.Prime) (hpu : p ∣ u) : wgt u p ≤ 1 := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hi : 1/(p:ℝ) ≤ 1/2 := (div_le_div_iff₀ hp0 (by norm_num)).mpr (by linarith)
  rw [wgt,rho,goldbachSieveDensity_prime u p hp,ite_eq_left hpu,← div_eq_mul_inv]
  apply (div_le_iff₀ (by linarith : (0:ℝ)<1-1/p)).mpr
  linarith

private theorem erase_loses_at_most_two {u p : ℕ} (hu : 2 ∣ u) (hp : p.Prime) (hd : p ∣ u)
    (z : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a.Prime) :
    retainedWeight u z A ≤ 2*retainedWeight u z (A.erase p) := by
  classical
  let B := A.erase p
  let f := fun t : Finset ℕ => if index t ≤ z then weight u t else 0
  have wn (t) (ht : t ⊆ A) : 0 ≤ weight u t :=
    prod_nonneg (fun a ha => (wgt_pos u hu a (hA a (ht ha))).le)
  have fn (t) (ht : t ⊆ A) : 0 ≤ f t := by dsimp only [f]; split <;> first | exact wn t ht | exact le_rfl
  by_cases hm : p ∈ A
  · have hn : p ∉ B := notMem_erase _ _
    have hsum : retainedWeight u z A = retainedWeight u z B + ∑ t ∈ B.powerset,f (insert p t) := by
      have h := sum_powerset_insert hn f
      rw [show insert p B = A from insert_erase hm] at h
      exact h
    have hterm (t : Finset ℕ) (ht : t ∈ B.powerset) : f (insert p t) ≤ f t := by
      have hB := mem_powerset.mp ht
      have hsub := hB.trans (erase_subset p A)
      have hn' : p ∉ t := fun h => hn (hB h)
      by_cases hz : index (insert p t) ≤ z
      · have he : index (insert p t) = p*index t := prod_insert hn'
        have hz' := (Nat.le_mul_of_pos_left (index t) hp.pos).trans (he ▸ hz)
        dsimp only [f]
        rw [ite_eq_left hz,ite_eq_left hz',weight,prod_insert hn']
        exact (mul_le_mul_of_nonneg_right (weight_le_one_of_dvd hp hd) (wn t hsub)).trans_eq (one_mul _)
      · dsimp only [f]; rw [ite_eq_right hz]; exact fn t hsub
    have hh := sum_le_sum hterm
    change (∑ t ∈ B.powerset,f (insert p t)) ≤ retainedWeight u z B at hh
    change retainedWeight u z A ≤ 2*retainedWeight u z B
    linarith only [hsum,hh]
  · rw [erase_eq_of_notMem hm]
    have hn : 0 ≤ retainedWeight u z A := sum_nonneg (fun t ht => fn t (mem_powerset.mp ht))
    linarith

private def otherPrimes (y p q : ℕ) := ((Nat.primesLE y).erase p).erase q

/-- At most a factor four is lost when p and q are omitted at every sieve
level. Their powers in the reflected cofactor are unrestricted. -/
theorem two_prime_denominator_comparison {u p q : ℕ} (hu : 2 ∣ u) (hp : p.Prime) (hq : q.Prime)
    (hdp : p ∣ u) (hdq : q ∣ u) (y z : ℕ) :
    GoldbachSelberg.denominator u (primorial y) z ≤
      4*GoldbachSelberg.denominator u (index (otherPrimes y p q)) z := by
  let A := Nat.primesLE y
  have h₁ := erase_loses_at_most_two hu hp hdp z A (fun _ => Nat.prime_of_mem_primesLE)
  have h₂ := erase_loses_at_most_two hu hq hdq z (A.erase p)
    (fun _ h => Nat.prime_of_mem_primesLE (mem_erase.mp h).2)
  rw [denominator_as_sum,otherPrimes,
    denominator_subset (y:=y) (A:=(A.erase p).erase q) ((erase_subset ..).trans (erase_subset ..))]
  change retainedWeight u z A ≤ 4*retainedWeight u z ((A.erase p).erase q)
  linarith only [h₁,h₂]

#print axioms two_prime_denominator_comparison

/-- The actual third coordinates of the original prime triples with a=uv
and reflected visible radical pq. Powers of p and q are allowed. -/
noncomputable def twoVisibleFiber (N a p q : ℕ) : Finset ℕ :=
  ((switchBox N (blueCut N)).filter (fun t => t.1*t.2.1=a ∧
    smallPrimeProduct (reflected N t) (reverseLevel N)=p*q)).image (fun t => t.2.2)

private theorem two_fiber_data {N a p q w : ℕ} (hw : w ∈ twoVisibleFiber N a p q) :
    ∃ t ∈ switchBox N (blueCut N), t.1*t.2.1=a ∧ t.2.2=w ∧
      smallPrimeProduct (reflected N t) (reverseLevel N)=p*q ∧
      ∃ k : ℕ, 0<k ∧ reflected N t=p*q*k := by
  classical
  obtain ⟨t,ht,he⟩ := mem_image.mp hw
  obtain ⟨ht,ha,hrad⟩ := mem_filter.mp ht
  obtain ⟨_,_,_,_,_,_,hh⟩ := mem_filter.mp ht
  have hi : 3*product t < 2*N := by simpa only [product,mul_assoc] using hh
  have hn : 0 < reflected N t := by unfold reflected; omega
  have hd : p*q ∣ reflected N t := hrad ▸
    (show smallPrimeProduct (reflected N t) (reverseLevel N) ∣ reflected N t from
      (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _))
  obtain ⟨k,hk⟩ := hd
  exact ⟨t,ht,ha,he,hrad,k, Nat.pos_of_mul_pos_left (hk ▸ hn),hk⟩

private theorem coprime_other_primes {N p q k y : ℕ} {t : Triple} (ht : t ∈ switchBox N (blueCut N))
    (hp : p.Prime) (hq : q.Prime) (hk : 0 < k) (hn : reflected N t=p*q*k)
    (hr : smallPrimeProduct (reflected N t) (reverseLevel N)=p*q) (hy : y ≤ reverseLevel N) :
    (index (otherPrimes y p q)).Coprime (t.2.2*k) := by
  classical
  let B := otherPrimes y p q
  have hB {l} (hl : l ∈ B) : l.Prime ∧ l ≤ reverseLevel N ∧ l ≠ p ∧ l ≠ q := by
    obtain ⟨hql,hm⟩ := mem_erase.mp hl
    obtain ⟨hpl,hm⟩ := mem_erase.mp hm
    obtain ⟨hly,hlp⟩ := Nat.mem_primesLE.mp hm
    exact ⟨hlp,hly.trans hy,hpl,hql⟩
  have hfac : (index B).primeFactors = B := Nat.primeFactors_prod (fun l hl => (hB hl).1)
  have hP : 0 < index B := prod_pos (fun l hl => (hB hl).1.pos)
  have hw := (mem_filter.mp (mem_product.mp (mem_product.mp (mem_filter.mp ht).1).2).2).2
  have hn0 : 0 < reflected N t := hn ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hk
  by_contra hc
  obtain ⟨l,hl,hlP,hld⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hlm : l ∈ (index B).primeFactors := Nat.mem_primeFactors.mpr ⟨hl,hlP,hP.ne'⟩
  rw [hfac] at hlm
  obtain ⟨_,hlD,hlp,hlq⟩ := hB hlm
  rcases hl.dvd_mul.mp hld with h | h
  · exact (hlD.trans_lt (blue_largest_prime_above_level ht)).ne ((Nat.prime_dvd_prime_iff_eq hl hw).mp h)
  · have hdn : l ∣ reflected N t := hn ▸ h.trans (dvd_mul_left k (p*q))
    have hm : l ∈ (reflected N t).primeFactors.filter (· ≤ reverseLevel N) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hl,hdn,hn0.ne'⟩,hlD⟩
    have hdb : l ∣ p*q := hr ▸ Finset.dvd_prod_of_mem (fun l : ℕ => l) hm
    exact (hl.dvd_mul.mp hdb).elim (fun hh => hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp hh))
      (fun hh => hlq ((Nat.prime_dvd_prime_iff_eq hl hq).mp hh))

private theorem two_fiber_sifted {N a p q k y : ℕ} {t : Triple}
    (ht : t ∈ switchBox N (blueCut N)) (ha : t.1*t.2.1=a)
    (hp : p.Prime) (hq : q.Prime) (hpD : p ≤ reverseLevel N) (hqD : q ≤ reverseLevel N)
    (hn : reflected N t=p*q*k) (ha0 : 0<a) (hy : y ≤ reverseLevel N)
    (hmin : ∀ w ∈ twoVisibleFiber N a p q, t.2.2 ≤ w) :
    let b := p*q
    let H := k/a+1
    let P := index (otherPrimes y p q)
    (twoVisibleFiber N a p q).card ≤ ((Ico 0 (0+H)).filter (fun j => P.Coprime
      ((t.2.2+b*j)*(k-a*j)))).card := by
  classical
  let b := p*q
  let H := k/a+1
  let P := index (otherPrimes y p q)
  let T := (Ico 0 (0+H)).filter (fun j => P.Coprime ((t.2.2+b*j)*(k-a*j)))
  obtain ⟨he,hab,_⟩ := reflected_multiplier_line ht hp hq hpD hqD hn
  rw [ha] at he hab
  have hs : twoVisibleFiber N a p q ⊆ T.image (fun j => t.2.2+b*j) := by
    intro w hw
    obtain ⟨t',ht',ha',hw',hr,k',hk',hn'⟩ := two_fiber_data hw
    have he' := (reflected_multiplier_line ht' hp hq hpD hqD hn').1
    rw [ha',hw'] at he'
    have hz : (a:ℤ)*(t.2.2:ℤ)+b*(k:ℤ) = (a:ℤ)*(w:ℤ)+b*(k':ℤ) := by exact_mod_cast he.trans he'.symm
    obtain ⟨j,⟨hwj,hkj⟩,_⟩ := crossing_line_param hab (Nat.mul_pos hp.pos hq.pos) hz
    have hj : 0 ≤ j := by
      by_contra! h
      have hb : (0:ℤ)<b := by exact_mod_cast Nat.mul_pos hp.pos hq.pos
      linarith only [mul_neg_of_pos_of_neg hb h, hwj, show (t.2.2:ℤ) ≤ w by exact_mod_cast hmin w hw]
    let i := j.toNat
    have hi : (i:ℤ) = j := Int.toNat_of_nonneg hj
    rw [← hi] at hwj hkj
    have hew : t.2.2+b*i=w := by exact_mod_cast hwj.symm
    have hek : k'+a*i=k := by exact_mod_cast (show (k':ℤ)+(a:ℤ)*i=k by linarith only [hkj])
    have hiH : i < H := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha0).mpr (by rw [Nat.mul_comm]; omega))
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,by simpa using hiH⟩,?_⟩,hew⟩
    rw [hew,← hw', show k-a*i=k' by omega]
    exact coprime_other_primes ht' hp hq hk' hn' hr hy
  exact (card_le_card hs).trans card_image_le

/-- All original rows at fixed a and two visible primes p,q, including
multiple powers and all admissible large cofactors, on the full N scale. -/
theorem blue_two_visible_full_fiber_bound :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ a p q : ℕ, p.Prime → q.Prime → p < q → q ≤ reverseLevel N →
      ((twoVisibleFiber N a p q).card:ℝ)*(a:ℝ)*((p*q:ℕ):ℝ)*(Real.log (N:ℝ))^2 ≤
        (1152*16402:ℝ)*(N:ℝ)*CentralSelberg.singular (a*(p*q)*N) := by
  classical
  obtain ⟨M,hM⟩ := eventually_atTop.mp blue_sieve_scales
  filter_upwards [eventually_ge_atTop ((3*(M+3))^12)] with N hN he a p q hp hq hpq hqD
  let F := twoVisibleFiber N a p q
  let b := p*q
  let u := a*b*N
  by_cases hs : F.Nonempty
  · obtain ⟨t,ht,ha,hw,_,k,hk,hn⟩ := two_fiber_data (F.min'_mem hs)
    let H := k/a+1
    obtain ⟨ha0,hb0,hAH,hscale⟩ := reflected_line_sizes ht hp hq (hpq.le.trans hqD) hqD hk hn
    rw [ha] at ha0 hAH hscale
    change a*b*H ≤ 2*N at hAH
    change N < (3*H)^12 at hscale
    have hMH : M+3 ≤ H := by
      by_contra! h
      exact (hN.trans_lt hscale).not_ge (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 h.le) 12)
    have hb2 : 2 ≤ b := hp.two_le.trans (Nat.le_mul_of_pos_right p hq.pos)
    have hHN : H ≤ N := by
      have hh : 2*H ≤ a*b*H := Nat.mul_le_mul_right H (hb2.trans (Nat.le_mul_of_pos_left _ ha0))
      omega
    obtain ⟨y,hy,hyD,hlog,herr⟩ := hM H (by omega) N hHN
    let B := otherPrimes y p q
    let P := index B
    let z := y^8
    let Z := GoldbachSelberg.denominator u P z
    let Z₀ := GoldbachSelberg.denominator u (primorial y) z
    let L := Real.log (H:ℝ)
    let E := (z:ℝ)^2*(1+Real.log (z:ℝ))^4
    have hB : B ⊆ Nat.primesLE y := (erase_subset ..).trans (erase_subset ..)
    have hsq : Squarefree P := (squarefree_primorial y).squarefree_of_dvd
      (prod_dvd_prod_of_subset _ _ id hB)
    have hu : 2 ∣ u := (even_iff_two_dvd.mp he).trans (dvd_mul_left ..)
    have hz : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
    have hN0 : 0<N := (show 0<(3*(M+3))^12 by positivity).trans_le hN
    have hu0 : 0<u := Nat.mul_pos (Nat.mul_pos ha0 hb0) hN0
    have hZ := GoldbachSelberg.denominator_pos u P hu hsq hz
    have hZ₀ := GoldbachSelberg.denominator_pos u _ hu (squarefree_primorial y) hz
    have hbu : b ∣ u := (dvd_mul_left b a).trans (dvd_mul_right (a*b) N)
    have hcomp : Z₀ ≤ 4*Z := two_prime_denominator_comparison hu hp hq
      ((dvd_mul_right p q).trans hbu) ((dvd_mul_left q p).trans hbu) y z
    have hfrac : (H:ℝ)/Z ≤ 4*((H:ℝ)/Z₀) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hZ hZ₀).mpr
      linarith only [mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg (α:=ℝ) H)]
    obtain ⟨hline,hab,hcop⟩ := reflected_multiplier_line ht hp hq (hpq.le.trans hqD) hqD hn
    rw [ha] at hline hab hcop
    have hwin (j) (hj : j ∈ Ico 0 (0+H)) : a*j ≤ k := by
      rw [Nat.mul_comm]
      apply (Nat.le_div_iff_mul_le ha0).mp
      simpa [H] using (mem_Ico.mp hj).2
    have hf := two_fiber_sifted ht ha hp hq (hpq.le.trans hqD) hqD hn ha0 hyD
      (fun w hw' => hw.symm ▸ F.min'_le w hw')
    have hcard : (F.card:ℝ) ≤ (H:ℝ)/Z+E := (Nat.cast_le.mpr hf).trans
      (primitive_squarefree_line_upper hline hab hcop he 0 H P z hsq hz hwin)
    have hmain := primitive_line_main_term_bound hu hu0 hy hlog
    change ((H:ℝ)/Z₀)*L^2 ≤ 4096*(H:ℝ)*CentralSelberg.singular u at hmain
    change (E+2*(y:ℝ))*L^2 ≤ 18*(H:ℝ) at herr
    have hE := (mul_le_mul_of_nonneg_right (show E ≤ E+2*(y:ℝ) by linarith only [Nat.cast_nonneg (α:=ℝ) y]) (sq_nonneg L)).trans herr
    have hfactor := CentralSelberg.singular_one_le u
    have hFL : (F.card:ℝ)*L^2 ≤ 16402*(H:ℝ)*CentralSelberg.singular u := by
      linarith only [mul_le_mul_of_nonneg_right hcard (sq_nonneg L),
        mul_le_mul_of_nonneg_right hfrac (sq_nonneg L),hmain,hE,
        mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg (α:=ℝ) H)]
    have h3 : (3:ℝ) ≤ H := by exact_mod_cast (show 3 ≤ H by omega)
    have hlN : Real.log (N:ℝ) ≤ 24*L := by
      have h := Real.log_le_log (by exact_mod_cast hN0 : (0:ℝ)<N)
        (show (N:ℝ) ≤ (3*(H:ℝ))^12 by exact_mod_cast hscale.le)
      rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith : (H:ℝ) ≠ 0)] at h
      norm_num only [Nat.cast_ofNat] at h
      have hh := Real.log_le_log (by norm_num : (0:ℝ)<3) h3
      dsimp [L]; linarith only [h,hh]
    have hsg := zero_le_one.trans hfactor
    have hAH' : (a:ℝ)*(b:ℝ)*(H:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hAH
    calc
      _ ≤ (F.card:ℝ)*(a:ℝ)*(b:ℝ)*(24*L)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlN 2)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg F.card) (Nat.cast_nonneg a)) (Nat.cast_nonneg b))
      _ = 576*((a:ℝ)*(b:ℝ))*((F.card:ℝ)*L^2) := by ring
      _ ≤ 576*((a:ℝ)*(b:ℝ))*(16402*(H:ℝ)*CentralSelberg.singular u) :=
        mul_le_mul_of_nonneg_left hFL (by positivity)
      _ = (576*16402*CentralSelberg.singular u)*((a:ℝ)*(b:ℝ)*(H:ℝ)) := by ring
      _ ≤ (576*16402*CentralSelberg.singular u)*(2*(N:ℝ)) := mul_le_mul_of_nonneg_left hAH' (by positivity)
      _ = _ := by ring
  · change (F.card:ℝ)*(a:ℝ)*(b:ℝ)*_ ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
    simp only [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (zero_le_one.trans (CentralSelberg.singular_one_le _))

#print axioms blue_two_visible_full_fiber_bound

private theorem box_ordered {N : ℕ} {t : Triple} (ht : t ∈ switchBox N (blueCut N)) : OrderedPrimes t := by
  classical
  obtain ⟨hm,huv,hvw,_⟩ := mem_filter.mp ht
  obtain ⟨hu,hqr⟩ := mem_product.mp hm
  obtain ⟨hv,hw⟩ := mem_product.mp hqr
  exact ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,(mem_filter.mp hw).2,huv,hvw⟩

theorem two_visible_sector_card :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ S ⊆ switchBox N (blueCut N), ∀ P : Finset (ℕ × ℕ),
      (∀ t ∈ S, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ reverseLevel N ∧
        smallPrimeProduct (reflected N t) (reverseLevel N)=p*q ∧ (t.1*t.2.1,p*q) ∈ P) →
      (S.card:ℝ) ≤ (16*1152*16402)*(∑ i ∈ P,1/((i.1:ℝ)*(i.2:ℝ)))*blueSingularScale N := by
  classical
  filter_upwards [blue_two_visible_full_fiber_bound,eventually_ge_atTop (2:ℕ)] with N hb hN he S hS P hP
  let D := reverseLevel N
  let key := fun t : Triple => (t.1*t.2.1, smallPrimeProduct (reflected N t) D)
  let T := fun i : ℕ × ℕ => S.filter fun t => key t = i
  let K : ℝ := 16*1152*16402
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hsing : 0 ≤ singularFactor N := by
    apply prod_nonneg
    intro p hp
    have hh : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  have hsg : 0 ≤ blueSingularScale N := by unfold blueSingularScale; positivity
  have hcov : S ⊆ P.biUnion T := by
    intro t ht
    obtain ⟨p,q,_,_,_,_,hr,hm⟩ := hP t ht
    change smallPrimeProduct (reflected N t) D=p*q at hr
    exact mem_biUnion.mpr ⟨_,hm,mem_filter.mpr ⟨ht,Prod.ext rfl hr⟩⟩
  have hcell (i : ℕ × ℕ) : ((T i).card:ℝ) ≤ (K*blueSingularScale N)*(1/((i.1:ℝ)*(i.2:ℝ))) := by
    rcases i with ⟨a,b⟩
    by_cases hs : (T (a,b)).Nonempty
    · obtain ⟨t,ht⟩ := hs
      obtain ⟨htS,htag⟩ := mem_filter.mp ht
      obtain ⟨p,q,hp,hq,hpq,hqD,hrad,_⟩ := hP t htS
      have ha : t.1*t.2.1=a := congrArg Prod.fst htag
      have hradb : smallPrimeProduct (reflected N t) D=b := congrArg Prod.snd htag
      have hb' : b=p*q := hradb.symm.trans hrad
      rw [hb'] at ⊢
      have hc : (T (a,p*q)).card ≤ (twoVisibleFiber N a p q).card := by
        apply card_le_card_of_injOn (fun u : Triple => u.2.2)
        · intro u hu
          obtain ⟨huS,hu⟩ := mem_filter.mp hu
          exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hS huS,congrArg Prod.fst hu,congrArg Prod.snd hu⟩,rfl⟩
        · intro u hu v hv hew
          obtain ⟨huS,hu⟩ := mem_filter.mp hu
          obtain ⟨hvS,hv⟩ := mem_filter.mp hv
          apply product_injOn (box_ordered (hS huS)) (box_ordered (hS hvS))
          have huv : u.1*u.2.1=v.1*v.2.1 := congrArg Prod.fst (hu.trans hv.symm)
          exact congrArg₂ Nat.mul huv hew
      have hw : t.2.2 ∈ twoVisibleFiber N a p q := mem_image.mpr
        ⟨t,mem_filter.mpr ⟨hS htS,ha,hrad⟩,rfl⟩
      obtain ⟨s,hs,has,_,_,k,_,hnk⟩ := two_fiber_data hw
      have hfac := reflected_line_singular_le hs hp hq hpq hqD hnk
      rw [has] at hfac
      have ha0 : 0 < (a:ℝ) := by
        rw [← ha]
        exact_mod_cast Nat.mul_pos (box_ordered (hS htS)).1.pos (box_ordered (hS htS)).2.1.pos
      have hb0 : 0 < ((p*q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hp.pos hq.pos
      have hraw := (hb he a p q hp hq hpq hqD).trans (mul_le_mul_of_nonneg_left hfac (by positivity))
      change ((T (a,p*q)).card:ℝ) ≤ (K*blueSingularScale N)*(1/((a:ℝ)*((p*q:ℕ):ℝ)))
      rw [mul_one_div]
      apply (le_div_iff₀ (mul_pos ha0 hb0)).mpr
      unfold blueSingularScale
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
      have hcast : ((T (a,p*q)).card:ℝ) ≤ ((twoVisibleFiber N a p q).card:ℝ) := by exact_mod_cast hc
      calc
        _ ≤ ((twoVisibleFiber N a p q).card:ℝ)*((a:ℝ)*((p*q:ℕ):ℝ))*(Real.log (N:ℝ))^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcast (mul_pos ha0 hb0).le) (sq_nonneg _)
        _ = _ := by rw [← mul_assoc ((twoVisibleFiber N a p q).card:ℝ)]
        _ ≤ _ := hraw.trans_eq (by dsimp [K]; ring)
    · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num [K]) hsg) (by positivity)
  have hc : S.card ≤ ∑ i ∈ P,(T i).card := (card_le_card hcov).trans card_biUnion_le
  calc
    (S.card:ℝ) ≤ ∑ i ∈ P,((T i).card:ℝ) := by exact_mod_cast hc
    _ ≤ _ := sum_le_sum (fun i _ => hcell i)
    _ = _ := by rw [← mul_sum]; ring

noncomputable def smallTwoVisibleRows (N : ℕ) (S : Finset Triple) : Finset Triple := by
  classical
  let D := reverseLevel N
  exact S.filter (fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ D ∧ D < p*q ∧
    p ≤ smallPrimeLimit D ∧ smallPrimeProduct (reflected N t) D=p*q)

/-- Complete actual small-p two-visible population, uniformly on subboxes.
There is no restriction on multiplicities or on the number of large factors. -/
theorem blue_small_two_visible_card_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ S ⊆ switchBox N (blueCut N),
      ((smallTwoVisibleRows N S).card:ℝ) ≤ ε*((roughWindow N).card:ℝ) := by
  classical
  let K : ℝ := 16*1152*16402
  filter_upwards [two_visible_sector_card,blue_small_multiplier_cover K ε (by norm_num [K]) hε]
    with N hb hcover he S hS
  obtain ⟨P,hP,hrec⟩ := hcover he
  refine (hb he (smallTwoVisibleRows N S) ((filter_subset ..).trans hS) P ?_).trans hrec
  intro t ht
  obtain ⟨ht,p,q,hp,hq,hpq,hqD,hcross,hy,hm⟩ := mem_filter.mp ht
  exact ⟨p,q,hp,hq,hpq,hqD,hm,hP t (hS ht) p q hp hq hy hqD hcross⟩

private theorem two_visible_crossing_unit {N p q : ℕ} {t : Triple} (ht : t ∈ switchBox N (blueCut N))
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqD : q ≤ reverseLevel N)
    (hcross : reverseLevel N < p*q) (hr : smallPrimeProduct (reflected N t) (reverseLevel N) = p*q) :
    0 ≤ reverseTailRow (reflected N t) (reverseLevel N) ∧ reverseTailRow (reflected N t) (reverseLevel N) ≤ 1 := by
  classical
  obtain ⟨_,_,_,_,_,_,hi⟩ := mem_filter.mp ht
  have hcent : 3*product t < 2*N := by simpa only [product,mul_assoc] using hi
  let n := reflected N t
  have hn : 0 < n := by dsimp [n,reflected]; omega
  have hd : p*q ∣ n := hr ▸ (show smallPrimeProduct n (reverseLevel N) ∣ n from
    (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n))
  have hn1 := (hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hq.pos)).trans_le (Nat.le_of_dvd hn hd)
  have hw := long_divisor_row_two_primes hn1 hp hq hpq.ne (hpq.le.trans hqD) hqD hcross hr
  change reverseTailRow n (reverseLevel N) = _ at hw
  rw [hw]
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn1)
  obtain ⟨k,hk⟩ := hd
  have hbk : n/(p*q)=k := by rw [hk,Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hq.pos)]
  have hkpos := Nat.pos_of_mul_pos_left (hk ▸ hn)
  rw [hbk]
  exact ⟨div_nonneg (Real.log_natCast_nonneg _) hl.le,(div_le_one hl).mpr
    (Real.log_le_log (by exact_mod_cast hkpos)
      (by exact_mod_cast (show k ≤ n from hk ▸ Nat.le_mul_of_pos_left _ (Nat.mul_pos hp.pos hq.pos))))⟩

noncomputable def afterSmallTwoVisible (N : ℕ) := afterProductEdges N \ smallTwoVisibleRows N (afterProductEdges N)

theorem blue_frozen_iff_after_small_two_visible :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ afterSmallTwoVisible N, reverseTailRow (reflected N t) (reverseLevel N)) ≤ ε*((roughWindow N).card:ℝ) := by
  classical
  apply blue_frozen_iff_after_product_edges.trans
  let S := afterProductEdges
  let V := fun N => smallTwoVisibleRows N (S N)
  let F := fun N t => reverseTailRow (reflected N t) (reverseLevel N)
  have hS (N) : S N ⊆ switchBox N (blueCut N) :=
    sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))
  have hsum (N) : (∑ t ∈ afterSmallTwoVisible N,F N t) + ∑ t ∈ V N,F N t = ∑ t ∈ S N,F N t :=
    sum_sdiff (filter_subset ..)
  have hw (N) : 0 ≤ ∑ t ∈ V N,F N t ∧ (∑ t ∈ V N,F N t) ≤ ((V N).card:ℝ) := by
    have bounds (t : Triple) (ht : t ∈ V N) : 0 ≤ F N t ∧ F N t ≤ 1 := by
      obtain ⟨ht,p,q,hp,hq,hpq,hqD,hcross,_,hr⟩ := mem_filter.mp ht
      exact two_visible_crossing_unit (hS N ht) hp hq hpq hqD hcross hr
    refine ⟨sum_nonneg (fun t ht => (bounds t ht).1),?_⟩
    calc
      _ ≤ ∑ _ ∈ V N,(1:ℝ) := sum_le_sum (fun t ht => (bounds t ht).2)
      _ = _ := by simp
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with N hf he
    linarith only [hf he,hsum N,(hw N).1]
  · intro h ε hε
    filter_upwards [h (ε/2) (half_pos hε),blue_small_two_visible_card_negligible (ε/2) (half_pos hε)]
      with N hf hg he
    linarith only [hf he,hg he _ (hS N),hsum N,(hw N).2]

#print axioms two_visible_sector_card
#print axioms blue_small_two_visible_card_negligible
#print axioms blue_frozen_iff_after_small_two_visible

/-- Crossing rows with exactly two distinct visible primes, at a
subpolynomial multiplicative distance from each other. -/
noncomputable def closeTwoVisibleRows (N : ℕ) (S : Finset Triple) : Finset Triple := by
  classical
  let D := reverseLevel N
  exact S.filter fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ D ∧
    D < p*q ∧ q ≤ p*smallPrimeLimit D ∧ smallPrimeProduct (reflected N t) D = p*q

theorem blue_close_two_visible_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ S ⊆ switchBox N (blueCut N),
      let T := closeTwoVisibleRows N S
      let A := ∑ t ∈ T, reverseTailRow (reflected N t) (reverseLevel N)
      0 ≤ A ∧ A ≤ (T.card:ℝ) ∧ (T.card:ℝ) ≤ ε*((roughWindow N).card:ℝ) := by
  classical
  let K : ℝ := 16*1152*16402
  filter_upwards [two_visible_sector_card,blue_close_multiplier_cover_negligible K ε (by norm_num [K]) hε]
    with N hsector hcover he S hS
  let T := closeTwoVisibleRows N S
  let F := fun t => reverseTailRow (reflected N t) (reverseLevel N)
  obtain ⟨P,hP,hrec⟩ := hcover he
  have hw (t) (ht : t ∈ T) : 0 ≤ F t ∧ F t ≤ 1 := by
    obtain ⟨ht,p,q,hp,hq,hpq,hqd,hcross,_,hrad⟩ := mem_filter.mp ht
    exact two_visible_crossing_unit (hS ht) hp hq hpq hqd hcross hrad
  refine ⟨sum_nonneg (fun t ht => (hw t ht).1),?_,?_⟩
  · simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s:=T) (g:=fun _ => (1:ℝ)) (fun t ht => (hw t ht).2))
  · refine (hsector he T ((filter_subset ..).trans hS) P ?_).trans hrec
    intro t ht
    obtain ⟨ht,p,q,hp,hq,hpq,hqd,hcross,hclose,hrad⟩ := mem_filter.mp ht
    exact ⟨p,q,hp,hq,hpq,hqd,hrad,hP t (hS ht) p q hp hq hpq hqd hcross hclose⟩

theorem blue_frozen_iff_after_close_two_visible :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      let S := afterSmallTwoVisible N
      (∑ t ∈ S \ closeTwoVisibleRows N S, reverseTailRow (reflected N t) (reverseLevel N))
        ≤ ε*((roughWindow N).card:ℝ) := by
  classical
  apply blue_frozen_iff_after_small_two_visible.trans
  let S := afterSmallTwoVisible
  let T := fun N => closeTwoVisibleRows N (S N)
  let F := fun N t => reverseTailRow (reflected N t) (reverseLevel N)
  have hS (N) : S N ⊆ switchBox N (blueCut N) :=
    sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset)))
  have hs (N) : (∑ t ∈ S N \ T N,F N t) + ∑ t ∈ T N,F N t = ∑ t ∈ S N,F N t :=
    sum_sdiff (filter_subset ..)
  constructor
  · intro h ε hε
    filter_upwards [h ε hε,blue_close_two_visible_negligible ε hε] with N hfull hband he
    linarith only [hs N,hfull he,(hband he (S N) (hS N)).1]
  · intro h ε hε
    filter_upwards [h (ε/2) (half_pos hε),blue_close_two_visible_negligible (ε/2) (half_pos hε)]
      with N hrest hband he
    have hb := hband he (S N) (hS N)
    linarith only [hs N,hrest he,hb.2.1.trans hb.2.2]

#print axioms blue_close_two_visible_negligible
#print axioms blue_frozen_iff_after_close_two_visible

end RoughFifthSwitch
