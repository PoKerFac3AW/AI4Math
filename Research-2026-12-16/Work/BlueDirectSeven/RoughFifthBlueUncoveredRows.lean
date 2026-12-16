import RoughFifthBlueAdjustedLong
import Mathlib.NumberTheory.Bertrand

open Finset

namespace RoughFifthSwitch

private theorem absorb {t c i j : ℕ} (ht : 1 ≤ t) (hc : c ≤ t) (hij : i < j) :
    c*t^i ≤ t^j := calc
  _ ≤ t^i*t := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hc
  _ = t^(i+1) := (pow_succ ..).symm
  _ ≤ _ := Nat.pow_le_pow_right ht hij

private theorem quarter_in {N q : ℕ} (h : q^4 ≤ N) : q ≤ reverseLevel N := by
  apply Nat.le_floor
  rw [one_div,Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num),
    Real.rpow_ofNat]
  exact_mod_cast h

private theorem root_lt {N s k : ℕ} (hk : 0 < k) (h : N < s^k) :
    (N:ℝ)^(1/(k:ℝ)) < s := by
  rw [one_div,Real.rpow_inv_lt_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hk),
    Real.rpow_natCast]
  exact_mod_cast h

private theorem beyond {N s : ℕ} (h : N < s^4) : reverseLevel N < s := by
  exact (Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr (root_lt (by decide) h)

/-- Arbitrarily large even N have a genuine Blue row which survives every
allowed small-prime adjustment with weight at least 1/3. -/
theorem blue_arbitrarily_large_uncovered_rows (H : ℕ) :
    ∃ N : ℕ, H ≤ N ∧ Even N ∧ ∃ t ∈ switchBox N (blueCut N),
      ∀ (Y : ℕ), (Y:ℝ) ≤ (N:ℝ)^(1/100:ℝ) → ∀ c : ℕ → ℝ,
        (1:ℝ)/3 ≤ (1-∑ s ∈ (Nat.primesLE Y).filter (· ∣ reflected N t), c s)*
          reverseTailRow (reflected N t) (reverseLevel N) := by
  classical
  let z := max H (8^12+65537)
  have hzH : H ≤ z := le_max_left .. 
  have hzC : 8^12+65537 ≤ z := le_max_right ..
  have hz : 1 ≤ z := by omega
  have hx : 1 ≤ z^10 := Nat.one_le_pow _ _ hz
  have hzX : z ≤ z^10 := Nat.le_self_pow (by decide) _
  obtain ⟨u,hu,hxu,hu2⟩ := Nat.exists_prime_lt_and_le_two_mul (z^10) (by omega)
  obtain ⟨v,hv,huv',hv4'⟩ := Nat.exists_prime_lt_and_le_two_mul (2*z^10) (by omega)
  obtain ⟨p,hp,hvp',hp8'⟩ := Nat.exists_prime_lt_and_le_two_mul (4*z^10) (by omega)
  obtain ⟨q,hq,hpq',hq16'⟩ := Nat.exists_prime_lt_and_le_two_mul (8*z^10) (by omega)
  obtain ⟨w,hw,hzw,hw2⟩ := Nat.exists_prime_lt_and_le_two_mul (z^29) (by positivity)
  have huv : u < v := by omega
  have hvp : v < p := by omega
  have hpq : p < q := by omega
  have hv4 : v ≤ 4*z^10 := by omega
  have hp8 : p ≤ 8*z^10 := by omega
  have hq16 : q ≤ 16*z^10 := by omega
  have hmid : 16*z^10 ≤ z^27 := absorb hz (by omega) (by decide)
  have hvw : v < w := by have h := Nat.pow_le_pow_right hz (by decide : 27 ≤ 29); omega
  let A := u*v*w
  let b := p*q
  have hlo : z^49 ≤ A := calc
    _ = z^10*z^10*z^29 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hxu.le (hxu.trans huv).le) hzw.le
  have ha : u*v ≤ 8*z^20 := calc
    _ ≤ (2*z^10)*(4*z^10) := Nat.mul_le_mul hu2 hv4
    _ = _ := by ring
  have hhi : A ≤ 16*z^49 := calc
    _ ≤ (8*z^20)*(2*z^29) := Nat.mul_le_mul ha hw2
    _ = _ := by ring
  have hb : b ≤ 128*z^20 := calc
    _ ≤ (8*z^10)*(16*z^10) := Nat.mul_le_mul hp8 hq16
    _ = _ := by ring
  have hbpos : 0 < b := Nat.mul_pos hp.pos hq.pos
  have hprod : z^27*b < A := calc
    _ ≤ z^27*(128*z^20) := Nat.mul_le_mul_left _ hb
    _ = 128*z^47 := by ring
    _ ≤ z^48 := absorb hz (by omega) (by decide)
    _ < z^49 := Nat.pow_lt_pow_right (by omega) (by decide)
    _ ≤ _ := hlo
  let k := (A-1)/b
  have hk : z^27 ≤ k := (Nat.le_div_iff_mul_le hbpos).mpr (by omega)
  have hkpos : 0 < k := (pow_pos (by omega : 0 < z) 27).trans_le hk
  obtain ⟨r,hr,hkr,hr2⟩ := Nat.exists_prime_lt_and_le_two_mul k hkpos.ne'
  have hqr : q < r := by omega
  have hkb := Nat.div_mul_le_self (A-1) b
  have hnear : A ≤ b*r := by
    have h := (Nat.div_lt_iff_lt_mul hbpos).mp hkr
    rw [mul_comm r b] at h
    omega
  have hnear' : b*r < 2*A := calc
    _ ≤ b*(2*k) := Nat.mul_le_mul_left _ hr2
    _ = 2*((A-1)/b*b) := by dsimp [k]; ring
    _ ≤ 2*(A-1) := Nat.mul_le_mul_left _ hkb
    _ < _ := by have : 0 < A := Nat.mul_pos (Nat.mul_pos hu.pos hv.pos) hw.pos; omega
  let N := A+b*r
  have hAN : A ≤ N := Nat.le_add_right .. 
  have hNhi : N ≤ 48*z^49 := by dsimp [N]; omega
  have hN50 : N < z^50 := calc
    _ ≤ 48*z^49 := hNhi
    _ < z^49*z := by rw [mul_comm (z^49) z]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = _ := (pow_succ ..).symm
  have hN5 : N < u^5 := hN50.trans_le (show z^50 ≤ u^5 by
    rw [show z^50 = (z^10)^5 by ring]; exact Nat.pow_le_pow_left hxu.le _)
  have hU4 : u^4 ≤ N := calc
    _ ≤ (2*z^10)^4 := Nat.pow_le_pow_left hu2 _
    _ = 16*z^40 := by ring
    _ ≤ z^49 := absorb hz (by omega) (by decide)
    _ ≤ _ := hlo.trans hAN
  have hcut : (u*v)^12 ≤ N^5 := calc
    _ ≤ (8*z^20)^12 := Nat.pow_le_pow_left ha _
    _ = 8^12*z^240 := by ring
    _ ≤ z^245 := absorb hz (by omega) (by decide)
    _ = (z^49)^5 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (hlo.trans hAN) _
  have hqD : q ≤ reverseLevel N := quarter_in (calc
    q^4 ≤ (16*z^10)^4 := Nat.pow_le_pow_left hq16 _
    _ = 65536*z^40 := by ring
    _ ≤ z^49 := absorb hz (by omega) (by decide)
    _ ≤ _ := hlo.trans hAN)
  have hDr : reverseLevel N < r := beyond (hN50.trans_le (calc
    z^50 ≤ z^108 := Nat.pow_le_pow_right hz (by decide)
    _ = (z^27)^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (hk.trans hkr.le) _))
  have hxb : z^20 ≤ b := by
    rw [show z^20 = z^10*z^10 by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hcross : reverseLevel N < p*q := beyond (hN50.trans_le (calc
    z^50 ≤ z^80 := Nat.pow_le_pow_right hz (by decide)
    _ = (z^20)^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hxb _))
  have hnOdd (j : ℕ) (hj : j.Prime) (hjx : z^10 < j) : Odd j := hj.odd_of_ne_two (by omega)
  have he : Even N := Odd.add_odd (((hnOdd _ hu hxu).mul (hnOdd _ hv (by omega))).mul
    (hnOdd _ hw (by omega))) (((hnOdd _ hp (by omega)).mul (hnOdd _ hq (by omega))).mul (hnOdd _ hr (by omega)))
  have hcop (s : ℕ) (hs : s.Prime) (hsp : s < p) : s.Coprime (b*r) :=
    Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_primes hs hp).mpr hsp.ne,(Nat.coprime_primes hs hq).mpr (hsp.trans hpq).ne⟩,
      (Nat.coprime_primes hs hr).mpr ((hsp.trans hpq).trans hqr).ne⟩
  have hc : (u*v).Coprime N := (Nat.coprime_mul_left_add_right (u*v) (b*r) w).mpr
    (Nat.coprime_mul_iff_left.mpr ⟨hcop _ hu (huv.trans hvp),hcop _ hv hvp⟩)
  have hwN := (Nat.le_mul_of_pos_left w (Nat.mul_pos hu.pos hv.pos)).trans hAN
  have hbox : (u,v,w) ∈ switchBox N (blueCut N) := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hu.two_le,(huv.trans hvw).le.trans hwN⟩,hu⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hv.two_le,hvw.le.trans hwN⟩,hv⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hw.two_le,hwN⟩,hw⟩⟩⟩,huv,hvw,⟨hN5,hU4,hcut⟩,hc,?_,?_⟩
    · change N < 3*(u*v)*w; rw [mul_assoc]; change N < 3*A; dsimp [N]; omega
    · change 3*(u*v)*w < 2*N; rw [mul_assoc]; change 3*A < 2*N; dsimp [N]; omega
  refine ⟨N,hzH.trans ((Nat.le_self_pow (by decide : 49 ≠ 0) z).trans (hlo.trans hAN)),he,(u,v,w),hbox,?_⟩
  intro Y hY c
  have hp100 : N < p^100 := hN50.trans_le (calc
    z^50 ≤ z^1000 := Nat.pow_le_pow_right hz (by decide)
    _ = (z^10)^100 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _)
  have hsmall : (N:ℝ)^(1/100:ℝ) < p := root_lt (by decide) hp100
  have hy : Y < p := by exact_mod_cast hY.trans_lt hsmall
  have href : reflected N (u,v,w) = p*q*r := by change A+b*r-A=b*r; omega
  rw [href]
  obtain ⟨heq,hl⟩ := blue_uncovered_crossing_weight hp hq hr hy hpq hqD hDr hcross c
  exact hl.trans_eq heq.symm

#print axioms blue_arbitrarily_large_uncovered_rows

end RoughFifthSwitch
