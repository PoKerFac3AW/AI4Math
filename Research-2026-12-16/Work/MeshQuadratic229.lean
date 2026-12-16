import Mathlib

open Finset ArithmeticFunction

namespace MeshQuadratic229

def rootSet (p : ℕ) := (range p).filter (fun r => p ∣ 4*r^2+1)

def quotients (n p r : ℕ) :=
  (range (2*n/p+1)).filter
    (fun t => n < p*t+r ∧ p*t+r ≤ 2*n ∧ p ≤ 2*(p*t+r))

def inputs (n p : ℕ) :=
  (Ioc n (2*n)).filter (fun m => p ∣ 4*m^2+1 ∧ p ≤ 2*m)

theorem cofactor_formula {p r t : ℕ} (hp : 0 < p) (hr : p ∣ 4*r^2+1) :
    (4*(p*t+r)^2+1)/p = 4*p*t^2+8*r*t+(4*r^2+1)/p := by
  have h₁ := Nat.div_mul_cancel hr
  apply (Nat.div_eq_of_eq_mul_left hp)
  calc
    4*(p*t+r)^2+1 = p*(4*p*t^2+8*r*t)+(4*r^2+1) := by ring
    _ = (4*p*t^2+8*r*t+(4*r^2+1)/p)*p := by
      rw [add_mul,h₁]
      rw [Nat.mul_comm p]

private theorem dvd_remainder {p m : ℕ} : p ∣ 4*m^2+1 ↔ p ∣ 4*(Nat.mod m p)^2+1 := by
  have hm : Nat.mod m p ≡ m [MOD p] := by
    change (m % p) % p = m % p
    exact Nat.mod_mod m p
  have h := ((hm.pow 2).mul_left 4).add_right 1
  exact ⟨fun hd => Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr hd)),
    fun hd => Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))⟩

theorem rearrange_cofactor_mass (n p : ℕ) (hp : 0 < p) :
    (∑ r ∈ rootSet p, ∑ t ∈ quotients n p r,
      vonMangoldt (4*p*t^2+8*r*t+(4*r^2+1)/p)) =
      ∑ m ∈ inputs n p, vonMangoldt ((4*m^2+1)/p) := by
  classical
  let S := (rootSet p).sigma (quotients n p)
  rw [sum_sigma' (rootSet p) (quotients n p)
    (fun r t => vonMangoldt (4*p*t^2+8*r*t+(4*r^2+1)/p))]
  refine sum_bij (s:=S) (fun a _ => p*a.2+a.1) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hr,ht⟩ := mem_sigma.mp ha
    obtain ⟨_,hroot⟩ := mem_filter.mp hr
    obtain ⟨_,hlo,hhi,hpmax⟩ := mem_filter.mp ht
    have hd : p ∣ 4*(p*a.2+a.1)^2+1 := by
      rw [show 4*(p*a.2+a.1)^2+1 = p*(4*p*a.2^2+8*a.1*a.2)+(4*a.1^2+1) by ring]
      exact dvd_add (dvd_mul_right _ _) hroot
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,hd,hpmax⟩
  · intro a ha b hb he
    have ha' := mem_range.mp (mem_filter.mp (mem_sigma.mp ha).1).1
    have hb' := mem_range.mp (mem_filter.mp (mem_sigma.mp hb).1).1
    have hr : a.1=b.1 := by
      have h := congrArg (· % p) he
      simpa [Nat.add_mod, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using h
    have hq : a.2=b.2 := by
      rw [hr] at he
      exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel he)
    cases a
    cases b
    congr
  · intro m hm
    obtain ⟨hmI,hdiv,hpmax⟩ := mem_filter.mp hm
    obtain ⟨hmlo,hmhi⟩ := mem_Ioc.mp hmI
    have he : p*(m/p)+Nat.mod m p = m := by
      change p*(m/p)+m % p = m
      simpa [Nat.add_comm] using Nat.mod_add_div m p
    refine ⟨⟨Nat.mod m p,m/p⟩, mem_sigma.mpr ⟨?_,?_⟩,he⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),dvd_remainder.mp hdiv⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmhi)),
        by rw [he]; exact ⟨hmlo,hmhi,hpmax⟩⟩
  · intro a ha
    rw [cofactor_formula hp (mem_filter.mp (mem_sigma.mp ha).1).2]

theorem cofactor_at_least_twice {p m : ℕ}
    (hpm : p ≤ 2*m) (hd : p ∣ 4*m^2+1) : 2*m < (4*m^2+1)/p := by
  by_contra! h
  have hdiv := Nat.div_mul_cancel hd
  have hh := (Nat.mul_le_mul h hpm)
  rw [hdiv] at hh
  nlinarith only [hh]

/-- On the multiples of 229, a nonresidue smaller factor excludes squares
among the larger cofactors. -/
theorem cofactor_nonsquare_on_progression {m p : ℕ}
    (hm : 229 ∣ m) (hd : p ∣ 4*m^2+1)
    (hp : ¬ ∃ a ∈ range 229, a^2 % 229 = p % 229) :
    ¬ ∃ x : ℕ, (4*m^2+1)/p = x^2 := by
  rintro ⟨x,hx⟩
  obtain ⟨k,rfl⟩ := hm
  have hprod := Nat.div_mul_cancel hd
  rw [hx] at hprod
  apply hp
  refine ⟨(p*x)%229,mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  rw [Nat.pow_mod ((p*x)%229),Nat.mod_mod,← Nat.pow_mod]
  rw [show (p*x)^2 = (4*(229*k)^2+1)*p by rw [← hprod]; ring]
  have hm' : (4*(229*k)^2+1) ≡ 1 [MOD 229] := by
    simp [Nat.ModEq,Nat.add_mod,Nat.mul_mod,pow_two]
  simpa [Nat.ModEq] using hm'.mul_right p

/-- The larger prime-power cofactor determines the original argument
uniquely in the lower half of its residue interval. -/
theorem unique_large_prime_power_input {l k m r : ℕ} (hl : l.Prime) (hk : 0 < k)
    (hm : 2*m < l^k) (hr : 2*r < l^k)
    (hmD : l^k ∣ 4*m^2+1) (hrD : l^k ∣ 4*r^2+1) : m = r := by
  wlog hle : m ≤ r generalizing m r
  · exact (this hr hm hrD hmD (by omega)).symm
  by_contra hne
  have hlt : m < r := lt_of_le_of_ne hle hne
  have hlm : l ∣ 4*m^2+1 := (dvd_pow_self l hk.ne').trans hmD
  have hnotm : ¬l ∣ m := by
    intro h
    have he : l ∣ 4*m^2 := dvd_mul_of_dvd_right (h.trans (dvd_pow_self m (by decide))) 4
    exact hl.not_dvd_one ((Nat.dvd_add_iff_right he).mpr hlm)
  have hnot2 : ¬l ∣ 2 := by
    intro h
    have he : l ∣ 4*m^2 := h.trans (by exact ⟨2*m^2, by ring⟩)
    exact hl.not_dvd_one ((Nat.dvd_add_iff_right he).mpr hlm)
  have hnot4 : ¬l ∣ 4 := by
    intro h
    exact hnot2 (hl.dvd_of_dvd_pow (show l ∣ 2^2 from h))
  have he : (4*r^2+1) - (4*m^2+1) = 4*((r-m)*(r+m)) := by
    have ha := Nat.sub_add_cancel hle
    have hb : 4*((r-m)*(r+m)) + (4*m^2+1) = 4*r^2+1 := by
      have hx : r = (r-m)+m := ha.symm
      conv_rhs => rw [hx]
      conv_lhs => rw [show r+m = (r-m)+2*m by omega]
      ring
    omega
  have hprod : l^k ∣ (r-m)*(r+m) := by
    have hdif := Nat.dvd_sub hrD hmD
    rw [he] at hdif
    exact ((hl.coprime_iff_not_dvd.mpr hnot4).pow_left k).dvd_of_dvd_mul_left hdif
  by_cases hdif : l ∣ r-m
  · have hnosum : ¬l ∣ r+m := by
      intro hsum
      have hh := Nat.dvd_sub hsum hdif
      have heq : r+m-(r-m)=2*m := by omega
      rw [heq] at hh
      exact hnotm ((hl.dvd_mul.mp hh).resolve_left hnot2)
    have hb := Nat.le_of_dvd (show 0 < r-m by omega)
      (((hl.coprime_iff_not_dvd.mpr hnosum).pow_left k).dvd_of_dvd_mul_right hprod)
    omega
  · have hb := Nat.le_of_dvd (show 0 < r+m by omega)
      (((hl.coprime_iff_not_dvd.mpr hdif).pow_left k).dvd_of_dvd_mul_left hprod)
    omega

#print axioms rearrange_cofactor_mass
#print axioms cofactor_at_least_twice
#print axioms cofactor_nonsquare_on_progression
#print axioms unique_large_prime_power_input

/-- For arguments in the dyadic interval and a selected smaller factor,
the contribution with cofactor a prime power of exponent at least three
is bounded by the number of such powers, with no extra multiplicity. -/
theorem higher_power_mass_le (n : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ a ∈ S, 0 < a.1 ∧ a.1 ≤ 2*a.2 ∧ a.2 ≤ 2*n ∧
      a.1 ∣ 4*a.2^2+1 ∧ ∃ l k : ℕ, l.Prime ∧ 3 ≤ k ∧ (4*a.2^2+1)/a.1 = l^k) :
    (∑ a ∈ S, vonMangoldt ((4*a.2^2+1)/a.1)) ≤
      ((Nat.nthRoot 3 (16*n^2+1) * Nat.log 2 (16*n^2+1) : ℕ) : ℝ) *
        Real.log ((16*n^2+1:ℕ):ℝ) := by
  classical
  let M := 16*n^2+1
  let f := fun a : ℕ × ℕ => (4*a.2^2+1)/a.1
  have hf (a : ℕ × ℕ) (ha : a ∈ S) : f a ≤ M := by
    obtain ⟨_,_,hm,_,_⟩ := hS a ha
    have hsq := Nat.pow_le_pow_left hm 2
    apply (Nat.div_le_self _ _).trans
    dsimp only [M]
    nlinarith only [hsq]
  have hi : Set.InjOn f S := by
    rintro ⟨p,m⟩ ha ⟨q,r⟩ hb he
    obtain ⟨hp,hpm,_,hd,l,k,hl,hk,hpow⟩ := hS (p,m) ha
    obtain ⟨_,hqr,_,hd',_⟩ := hS (q,r) hb
    change (4*m^2+1)/p = (4*r^2+1)/q at he
    change (4*m^2+1)/p = l^k at hpow
    have hpow' := he.symm.trans hpow
    have hm := cofactor_at_least_twice hpm hd
    have hr := cofactor_at_least_twice hqr hd'
    rw [hpow] at hm
    rw [hpow'] at hr
    have hmul := Nat.div_mul_cancel hd
    have hmul' := Nat.div_mul_cancel hd'
    rw [hpow] at hmul
    rw [hpow'] at hmul'
    have hmr := unique_large_prime_power_input hl (by omega) hm hr
      (hmul ▸ dvd_mul_right _ _) (hmul' ▸ dvd_mul_right _ _)
    change m = r at hmr
    subst r
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos _) (hmul.trans hmul'.symm)) rfl
  let B := (Icc 1 (Nat.nthRoot 3 M) ×ˢ Icc 1 (Nat.log 2 M)).image
    (fun lk : ℕ × ℕ => lk.1^lk.2)
  have hsub : S.image f ⊆ B := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨_,_,_,_,l,k,hl,hk,he⟩ := hS a ha
    change f a = l^k at he
    have hmax := hf a ha
    rw [he] at hmax
    have hlM := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
      ((Nat.pow_le_pow_right hl.pos hk).trans hmax)
    have hkM := Nat.le_log_of_pow_le Nat.one_lt_two
      ((Nat.pow_le_pow_left hl.two_le k).trans hmax)
    exact mem_image.mpr ⟨(l,k),mem_product.mpr
      ⟨mem_Icc.mpr ⟨hl.one_le,hlM⟩,mem_Icc.mpr ⟨by omega,hkM⟩⟩,he.symm⟩
  have hc : S.card ≤ Nat.nthRoot 3 M * Nat.log 2 M := by
    rw [← card_image_of_injOn hi]
    exact (card_le_card hsub).trans (card_image_le.trans (by simp [Nat.card_Icc]))
  calc
    _ ≤ ∑ _a ∈ S, Real.log (M:ℝ) := by
      apply sum_le_sum
      intro a ha
      change vonMangoldt (f a) ≤ _
      obtain ⟨_,_,_,_,l,k,hl,_,he⟩ := hS a ha
      change f a = l^k at he
      exact vonMangoldt_le_log.trans (Real.log_le_log
        (by exact_mod_cast (he ▸ pow_pos hl.pos k : 0 < f a)) (by exact_mod_cast hf a ha))
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.log_natCast_nonneg M)

#print axioms higher_power_mass_le

theorem nonsquare_mass_le_prime_mass_add_error (n : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ a ∈ S, 0 < a.1 ∧ a.1 ≤ 2*a.2 ∧ a.2 ≤ 2*n ∧
      a.1 ∣ 4*a.2^2+1 ∧ ¬ ∃ x : ℕ, (4*a.2^2+1)/a.1 = x^2) :
    let f := fun a : ℕ × ℕ => (4*a.2^2+1)/a.1
    (∑ a ∈ S, vonMangoldt (f a)) ≤
      (∑ a ∈ S.filter (fun a => (f a).Prime), Real.log (f a : ℝ)) +
        ((Nat.nthRoot 3 (16*n^2+1) * Nat.log 2 (16*n^2+1) : ℕ) : ℝ) *
          Real.log ((16*n^2+1:ℕ):ℝ) := by
  classical
  dsimp only
  let f := fun a : ℕ × ℕ => (4*a.2^2+1)/a.1
  let P := S.filter (fun a => (f a).Prime)
  let H := S.filter (fun a => ∃ l k : ℕ, l.Prime ∧ 3 ≤ k ∧ f a = l^k)
  have hsubset : P ∪ H ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hzero (a : ℕ × ℕ) (ha : a ∈ S) (hout : a ∉ P ∪ H) :
      vonMangoldt (f a) = 0 := by
    apply vonMangoldt_eq_zero_iff.mpr
    intro hpp
    obtain ⟨l,k,hl,hk,he⟩ := (isPrimePow_nat_iff (f a)).mp hpp
    by_cases h3 : 3 ≤ k
    · exact hout (mem_union.mpr (Or.inr (mem_filter.mpr ⟨ha,l,k,hl,h3,he.symm⟩)))
    have hk' : k=1 ∨ k=2 := by omega
    rcases hk' with rfl | rfl
    · have hp' : (f a).Prime := by simpa [← he] using hl
      exact hout (mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha,hp'⟩)))
    · exact (hS a ha).2.2.2.2 ⟨l,he.symm⟩
  have hh := higher_power_mass_le n H (fun a ha => by
    obtain ⟨haS,hpow⟩ := mem_filter.mp ha
    obtain ⟨hp,hpm,hm,hd,_⟩ := hS a haS
    exact ⟨hp,hpm,hm,hd,hpow⟩)
  have hp : (∑ a ∈ P, vonMangoldt (f a)) = ∑ a ∈ P, Real.log (f a : ℝ) := by
    exact sum_congr rfl (fun a ha => vonMangoldt_apply_prime (mem_filter.mp ha).2)
  change _ ≤ (∑ a ∈ P, Real.log (f a : ℝ)) + _
  calc
    _ = ∑ a ∈ P ∪ H, vonMangoldt (f a) := (sum_subset hsubset hzero).symm
    _ ≤ (∑ a ∈ P, vonMangoldt (f a)) + ∑ a ∈ H, vonMangoldt (f a) := by
      have h := sum_union_inter (s₁ := P) (s₂ := H) (f := fun a => vonMangoldt (f a))
      have h0 : 0 ≤ ∑ a ∈ P ∩ H, vonMangoldt (f a) :=
        sum_nonneg (fun _ _ => vonMangoldt_nonneg)
      linarith only [h,h0]
    _ ≤ _ := by rw [hp]; exact add_le_add le_rfl hh

#print axioms nonsquare_mass_le_prime_mass_add_error

open Filter in
theorem higher_power_error_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let M := 16*n^2+1
      ((Nat.nthRoot 3 M * Nat.log 2 M : ℕ) : ℝ) * Real.log (M:ℝ) ≤ ε*n := by
  let M (n : ℕ) : ℕ := 16*n^2+1
  have hM : Tendsto (fun n : ℕ => (M n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    dsimp [M]
    exact_mod_cast (show n ≤ 16*n^2+1 by nlinarith [Nat.le_mul_self n])
  have hlog := hM.eventually
    ((isLittleO_log_rpow_rpow_atTop (2:ℝ)
      (by norm_num : (0:ℝ)<1/6)).bound (by positivity : 0 < ε/10))
  filter_upwards [hlog,eventually_ge_atTop (1:ℕ)] with n hlog hn
  let x := (M n : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hL : 0 ≤ Real.log x := Real.log_natCast_nonneg _
  change ‖Real.log x ^ (2:ℝ)‖ ≤ (ε/10)*‖x^(1/6:ℝ)‖ at hlog
  rw [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx _)] at hlog
  have hroot : (Nat.nthRoot 3 (M n):ℝ) ≤ x^(1/3:ℝ) := by
    let u := (Nat.nthRoot 3 (M n):ℝ)
    have hu : 0 ≤ u := Nat.cast_nonneg _
    have hpow : u^3 ≤ x := by
      dsimp only [u,x]
      exact_mod_cast (Nat.pow_nthRoot_le (Or.inl (by decide : 3 ≠ 0)) :
        Nat.nthRoot 3 (M n)^3 ≤ M n)
    have h := Real.rpow_le_rpow (pow_nonneg hu 3) hpow (by norm_num : (0:ℝ) ≤ 1/3)
    rw [← Real.rpow_natCast,← Real.rpow_mul hu] at h
    norm_num at h
    exact h
  have hlog₂ : (Nat.log 2 (M n):ℝ) ≤ 2*Real.log x := by
    have h := Real.natLog_le_logb (M n) 2
    change (Nat.log 2 (M n):ℝ) ≤ Real.log x / Real.log 2 at h
    have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have h₂' : (1/2:ℝ) ≤ Real.log 2 := by norm_num at h₂ ⊢; linarith only [h₂]
    have hh := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp h
    linarith only [hh,mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg (Nat.log 2 (M n)))]
  have hxupper : x ≤ (5*(n:ℝ))^2 := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    dsimp [x,M]
    push_cast
    nlinarith only [hn',sq_nonneg ((n:ℝ)-1)]
  have hsqrt : x^(1/2:ℝ) ≤ 5*(n:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hxupper).trans_eq (Real.sqrt_sq (by positivity))
  change ((Nat.nthRoot 3 (M n):ℕ)*Nat.log 2 (M n):ℕ).cast * Real.log x ≤ _
  push_cast
  calc
    _ ≤ (x^(1/3:ℝ))*(2*Real.log x)*Real.log x := by
      gcongr
    _ = (2*x^(1/3:ℝ))*Real.log x^2 := by ring
    _ ≤ (2*x^(1/3:ℝ))*((ε/10)*x^(1/6:ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (ε/5)*(x^(1/3:ℝ)*x^(1/6:ℝ)) := by ring
    _ = (ε/5)*x^(1/2:ℝ) := by
      rw [← Real.rpow_add' hx (by norm_num : (1/3:ℝ) + 1/6 ≠ 0)]
      norm_num
    _ ≤ ε*n := by
      have h := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ ε/5)
      linarith only [h]

#print axioms higher_power_error_eventually_le

open Filter in
theorem progression_mass_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (ℕ × ℕ),
      (∀ a ∈ S, 0 < a.1 ∧ a.1 ≤ 2*a.2 ∧ a.2 ≤ 2*n ∧
        a.1 ∣ 4*a.2^2+1 ∧ 229 ∣ a.2 ∧
        ¬ ∃ b ∈ range 229, b^2 % 229 = a.1 % 229) →
      let f := fun a : ℕ × ℕ => (4*a.2^2+1)/a.1
      (∑ a ∈ S, vonMangoldt (f a)) ≤
        (∑ a ∈ S.filter (fun a => (f a).Prime), Real.log (f a:ℝ)) + ε*n := by
  filter_upwards [higher_power_error_eventually_le ε hε] with n hn
  intro S hS
  have h := nonsquare_mass_le_prime_mass_add_error n S (fun a ha => by
    obtain ⟨hp,hpm,hm,hd,hmod,hnr⟩ := hS a ha
    exact ⟨hp,hpm,hm,hd,cofactor_nonsquare_on_progression hmod hd hnr⟩)
  exact h.trans (add_le_add le_rfl hn)

#print axioms progression_mass_eventually_le
end MeshQuadratic229
