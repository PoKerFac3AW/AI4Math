import Mathlib
open scoped BigOperators
open Finset

def pmR3c (n i : ℕ) : ℝ := 2 * (i : ℝ) + 1 - (n : ℝ)

theorem pmR3Moment2Aux (z : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (z + 2*(i:ℝ))^2 =
      (n:ℝ)*z^2 + 2*(n:ℝ)*((n:ℝ)-1)*z +
        (2/3)*(n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem pmR3Moment4Aux (z : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (z + 2*(i:ℝ))^4 =
      (n:ℝ)*z^4 + 4*(n:ℝ)*((n:ℝ)-1)*z^3 +
      4*(n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1)*z^2 +
      8*(n:ℝ)^2*((n:ℝ)-1)^2*z +
      (8/15)*(n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1)*(3*(n:ℝ)^2-3*(n:ℝ)-1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem pmR3Moment2 (n : ℕ) :
    ∑ i ∈ range n, (pmR3c n i)^2 = (n:ℝ)*((n:ℝ)^2-1)/3 := by
  calc
    _ = ∑ i ∈ range n, ((1-(n:ℝ))+2*(i:ℝ))^2 := by
      apply sum_congr rfl
      intro i hi
      unfold pmR3c
      ring
    _ = _ := by rw [pmR3Moment2Aux]; ring

theorem pmR3Moment4 (n : ℕ) :
    ∑ i ∈ range n, (pmR3c n i)^4 = (n:ℝ)*((n:ℝ)^2-1)*(3*(n:ℝ)^2-7)/15 := by
  calc
    _ = ∑ i ∈ range n, ((1-(n:ℝ))+2*(i:ℝ))^4 := by
      apply sum_congr rfl
      intro i hi
      unfold pmR3c
      ring
    _ = _ := by rw [pmR3Moment4Aux]; ring

theorem pmR3cBound {n i : ℕ} (hi : i < n) : |pmR3c n i| ≤ (n:ℝ) := by
  have h : (i:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (show i+1 ≤ n by omega)
  have hi0 : 0 ≤ (i:ℝ) := by positivity
  rw [pmR3c, abs_le]
  constructor <;> linarith

theorem pmR3cReflect {n i : ℕ} (hi : i < n) :
    pmR3c n (n-1-i) = -pmR3c n i := by
  have h : (n-1-i)+i+1=n := by omega
  have hr : ((n-1-i:ℕ):ℝ)+(i:ℝ)+1=(n:ℝ) := by exact_mod_cast h
  unfold pmR3c
  linarith

theorem pmR3LogTaylor2 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    |Real.log (1-t) + t + t^2/2| ≤ 2*t^3 := by
  have h0 : |t| < 1 := by rw [abs_of_nonneg ht]; linarith
  have h := Real.abs_log_sub_add_sum_range_le h0 2
  norm_num [Finset.sum_range_succ, abs_of_nonneg ht] at h
  have h' : t^3 / (1-t) ≤ 2*t^3 := by
    apply (div_le_iff₀ (show 0 < 1-t by linarith)).2
    nlinarith [mul_nonneg (show 0 ≤ t^3 by positivity) (show 0 ≤ 1-2*t by linarith)]
  convert h.trans h' using 1
  congr 1
  ring


noncomputable def pmR3LogSum (n : ℕ) (x s : ℝ) : ℝ :=
  ∑ i ∈ range n, Real.log (x+s*pmR3c n i)

theorem pmR3LogCentered (n : ℕ) (x s : ℝ) (hx : 0 < x)
    (hshift : ∀ i < n, |s*pmR3c n i| < x) :
    pmR3LogSum n x s =
      (n:ℝ)*Real.log x +
      (∑ i ∈ range n, Real.log (1-(s*pmR3c n i/x)^2))/2 := by
  have hre : (∑ i ∈ range n, Real.log (x-s*pmR3c n i)) = pmR3LogSum n x s := by
    rw [pmR3LogSum, ← sum_range_reflect (fun i => Real.log (x+s*pmR3c n i)) n]
    refine sum_congr rfl ?_
    intro i hi
    rw [pmR3cReflect (mem_range.mp hi)]
    congr 1
    ring
  have hterm : ∀ i < n,
      Real.log (x+s*pmR3c n i) + Real.log (x-s*pmR3c n i) =
        2*Real.log x + Real.log (1-(s*pmR3c n i/x)^2) := by
    intro i hi
    let y := s*pmR3c n i
    have hxy := abs_lt.mp (hshift i hi)
    have h1 : 0 < x+y := by dsimp [y]; linarith [hxy.1]
    have h2 : 0 < x-y := by dsimp [y]; linarith [hxy.2]
    change Real.log (x+y) + Real.log (x-y) = _
    have he : (x+y)*(x-y) = x^2*(1-(y/x)^2) := by field_simp; ring
    have h3 : 0 < 1-(y/x)^2 := by
      have hh : |y/x| < 1 := by
        rw [abs_div, abs_of_pos hx, div_lt_iff₀ hx, one_mul]
        exact hshift i hi
      nlinarith [(abs_lt.mp hh).1,(abs_lt.mp hh).2,
        mul_pos (show 0 < 1+y/x by linarith [(abs_lt.mp hh).1])
          (show 0 < 1-y/x by linarith [(abs_lt.mp hh).2])]
    rw [← Real.log_mul h1.ne' h2.ne', he, Real.log_mul (pow_ne_zero _ hx.ne') h3.ne', Real.log_pow]
    norm_num [y]
  have hf : 2*pmR3LogSum n x s =
      2*(n:ℝ)*Real.log x + ∑ i ∈ range n, Real.log (1-(s*pmR3c n i/x)^2) := by
    calc
      _ = pmR3LogSum n x s + (∑ i ∈ range n, Real.log (x-s*pmR3c n i)) := by rw [hre]; ring
      _ = ∑ i ∈ range n, (Real.log (x+s*pmR3c n i)+Real.log (x-s*pmR3c n i)) := by rw [pmR3LogSum,sum_add_distrib]
      _ = ∑ i ∈ range n, (2*Real.log x + Real.log (1-(s*pmR3c n i/x)^2)) := by
        exact sum_congr rfl fun i hi => hterm i (mem_range.mp hi)
      _ = _ := by simp [sum_add_distrib]; ring
  linarith


theorem pmR3LogSmall {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    |Real.log (1-t)| ≤ 2*t := by
  have hpos : 0 < 1-t := by linarith
  have hu := Real.log_le_sub_one_of_pos hpos
  have hl := Real.one_sub_inv_le_log_of_pos hpos
  have h' : -2*t ≤ 1 - (1-t)⁻¹ := by
    have hh : 1/(1-t) ≤ 1+2*t := by
      apply (div_le_iff₀ hpos).2
      nlinarith [mul_nonneg ht (show 0 ≤ 1-2*t by linarith)]
    rw [← one_div]
    linarith
  rw [abs_le]
  constructor <;> linarith

theorem pmR3AbsRatio (x y M : ℝ) (hx : 0 < x) (_hM : 0 ≤ M)
    (h : |y| ≤ M) (h2 : 2*M ≤ x) :
    |y/x| ≤ M/x ∧ (y/x)^2 ≤ 1/2 := by
  have hA : |y/x| ≤ M/x := by rw [abs_div, abs_of_pos hx]; exact div_le_div_of_nonneg_right h hx.le
  have hb : M/x ≤ 1/2 := (div_le_iff₀ hx).2 (by linarith)
  have hl := abs_le.mp (hA.trans hb)
  constructor
  · exact hA
  · nlinarith [mul_nonneg (show 0 ≤ 1/2+y/x by linarith [hl.1])
                          (show 0 ≤ 1/2-y/x by linarith [hl.2])]

theorem pmR3LogApprox (n : ℕ) (x s M : ℝ) (hx : 0 < x) (hM : 0 ≤ M) (h2 : 2*M ≤ x)
    (hs : ∀ i < n, |s*pmR3c n i| ≤ M) :
    |pmR3LogSum n x s - (n:ℝ)*Real.log x +
       s^2*(∑ i ∈ range n, (pmR3c n i)^2)/(2*x^2) +
       s^4*(∑ i ∈ range n, (pmR3c n i)^4)/(4*x^4)| ≤ (n:ℝ)*(M/x)^6 := by
  let w (i : ℕ) : ℝ := s*pmR3c n i/x
  let E (i : ℕ) : ℝ := Real.log (1-(w i)^2)+(w i)^2+(w i)^4/2
  have hstrict : ∀ i < n, |s*pmR3c n i| < x := by
    intro i hi
    linarith [hs i hi]
  have hpoint : ∀ i < n, |E i| ≤ 2*(M/x)^6 := by
    intro i hi
    obtain ⟨hA,hB⟩ := pmR3AbsRatio x (s*pmR3c n i) M hx hM (hs i hi) h2
    have ht := pmR3LogTaylor2 (show 0 ≤ (w i)^2 by positivity) hB
    have hpow : |w i|^6 ≤ (M/x)^6 := pow_le_pow_left₀ (abs_nonneg _) hA 6
    have hE : |E i| ≤ 2*|w i|^6 := by
      calc
        _ = |Real.log (1-(w i)^2)+(w i)^2+((w i)^2)^2/2| := by unfold E; congr 1; ring
        _ ≤ 2*((w i)^2)^3 := ht
        _ = _ := by rw [← pow_mul, show 2*3=6 by decide, ← abs_pow, abs_of_nonneg (by positivity : 0≤(w i)^6)]
    linarith
  have hsum := (Finset.abs_sum_le_sum_abs E (range n)).trans
      (Finset.sum_le_sum (fun i hi => hpoint i (mem_range.mp hi)))
  have hs2 : ∑ i ∈ range n,(w i)^2 = (s^2/x^2)*(∑ i ∈ range n,(pmR3c n i)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    unfold w
    ring
  have hs4 : ∑ i ∈ range n,(w i)^4 = (s^4/x^4)*(∑ i ∈ range n,(pmR3c n i)^4) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    unfold w
    ring
  have heq : pmR3LogSum n x s - (n:ℝ)*Real.log x +
       s^2*(∑ i ∈ range n, (pmR3c n i)^2)/(2*x^2) +
       s^4*(∑ i ∈ range n, (pmR3c n i)^4)/(4*x^4) =
       (∑ i ∈ range n, E i)/2 := by
    rw [pmR3LogCentered n x s hx hstrict]
    unfold E
    rw [sum_add_distrib, sum_add_distrib, ← Finset.sum_div, hs2, hs4]
    change (n:ℝ)*Real.log x + (∑ i ∈ range n,Real.log (1-(w i)^2))/2
      - (n:ℝ)*Real.log x + _ + _ = _
    ring
  rw [heq, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  linarith

theorem pmR3LogCoarse (n : ℕ) (x s M : ℝ) (hx : 0 < x) (hM : 0 ≤ M) (h2 : 2*M ≤ x)
    (hs : ∀ i < n, |s*pmR3c n i| ≤ M) :
    |pmR3LogSum n x s - (n:ℝ)*Real.log x| ≤ (n:ℝ)*(M/x)^2 := by
  let E (i : ℕ) : ℝ := Real.log (1-(s*pmR3c n i/x)^2)
  have hstrict : ∀ i < n, |s*pmR3c n i| < x := by
    intro i hi
    linarith [hs i hi]
  have hpoint : ∀ i < n, |E i| ≤ 2*(M/x)^2 := by
    intro i hi
    obtain ⟨hA,hB⟩ := pmR3AbsRatio x (s*pmR3c n i) M hx hM (hs i hi) h2
    have ht := pmR3LogSmall (show 0 ≤ (s*pmR3c n i/x)^2 by positivity) hB
    have hp := pow_le_pow_left₀ (abs_nonneg _) hA 2
    have ht' : |E i| ≤ 2*(s*pmR3c n i/x)^2 := ht
    rw [sq_abs] at hp
    linarith
  have hh := (Finset.abs_sum_le_sum_abs E (range n)).trans
    (Finset.sum_le_sum (fun i hi => hpoint i (mem_range.mp hi)))
  rw [pmR3LogCentered n x s hx hstrict, add_sub_cancel_left, abs_div,
    abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  change |∑ i ∈ range n, E i|/2 ≤ _
  simp only [sum_const, card_range, nsmul_eq_mul] at hh
  linarith


theorem pmR3CoefficientBounds (L : ℝ) (hL : 2 ≤ L) :
    L^5 ≤ 9*L*(9*L^2-1)*(L^2-1)/40 ∧ 9*L*(9*L^2-1)*(L^2-1)/40 ≤ 3*L^5 := by
  have hL0 : 0 ≤ L := by linarith
  have hL2 : 4 ≤ L^2 := by nlinarith [mul_nonneg (show 0≤L-2 by linarith) (show 0≤L+2 by linarith)]
  constructor
  · have ha : 8*L^2 ≤ 9*L^2-1 := by linarith
    have hb : (3/4)*L^2 ≤ L^2-1 := by linarith
    have hc := mul_le_mul ha hb (by positivity : 0≤(3/4)*L^2) (by linarith : 0≤9*L^2-1)
    have hd := mul_le_mul_of_nonneg_left hc (by positivity : 0≤9*L)
    nlinarith only [hd,show 0≤L^5 by positivity]
  · have hc := mul_le_mul (show 9*L^2-1≤9*L^2 by linarith) (show L^2-1≤L^2 by linarith)
      (by linarith : 0≤L^2-1) (by positivity : 0≤9*L^2)
    have hd := mul_le_mul_of_nonneg_left hc (by positivity : 0≤9*L)
    nlinarith only [hd,show 0≤L^5 by positivity]

set_option maxHeartbeats 400000 in
theorem pmR3QuantitativeGap (n : ℕ) (X : ℝ) (hN : 2 ≤ n)
    (hLarge : 1000*(n:ℝ)^6 ≤ X) :
    let L : ℝ := n
    let K := (9*L^2-1)/2
    let H := X^3-K*X
    X^3/2 ≤ H ∧ 8*L+1 < H ∧
    -4*L^5/X^4 < pmR3LogSum (3*n) X 1 - pmR3LogSum n H 4 ∧
    pmR3LogSum (3*n) X 1 - pmR3LogSum n H 4 < 0 := by
  dsimp only
  let L : ℝ := n
  let K := (9*L^2-1)/2
  let H := X^3-K*X
  let D := 9*L*(9*L^2-1)*(L^2-1)/40
  change X^3/2 ≤ H ∧ 8*L+1 < H ∧
    -4*L^5/X^4 < pmR3LogSum (3*n) X 1 - pmR3LogSum n H 4 ∧
    pmR3LogSum (3*n) X 1 - pmR3LogSum n H 4 < 0
  have hL : 2 ≤ L := by change (2:ℝ) ≤ (n:ℝ); exact_mod_cast hN
  have hL0 : 0 < L := by linarith
  have hL4 : L^4 ≤ L^6 := pow_le_pow_right₀ (by linarith) (by decide)
  have hL1 : L ≤ L^4 := by
    simpa using (pow_le_pow_right₀ (a:=L) (by linarith) (show 1≤4 by decide))
  have hX4 : 1000*L^4 ≤ X := by linarith
  have hXL : 1000*L ≤ X := by linarith
  have hX : 0 < X := by linarith
  have hXsq : (1000*L)^2 ≤ X^2 :=
    pow_le_pow_left₀ (by positivity) hXL 2
  have hX3 : (1000*L)^3 ≤ X^3 :=
    pow_le_pow_left₀ (by positivity) hXL 3
  have hL3 : L ≤ L^3 := by
    simpa using (pow_le_pow_right₀ (a:=L) (by linarith) (show 1≤3 by decide))
  have hK0 : 0 ≤ K := by dsimp [K]; nlinarith
  have hK : K ≤ (9/2)*L^2 := by dsimp [K]; linarith
  have hHalf : K ≤ X^2/2 := by nlinarith
  have hHhalf : X^3/2 ≤ H := by
    dsimp [H]
    nlinarith [mul_le_mul_of_nonneg_right hHalf hX.le]
  have hH : 8*L+1 < H := by nlinarith
  have hH0 : 0 < H := by linarith
  have h1aux := pmR3LogApprox (3*n) X 1 (3*L) hX (by positivity) (by linarith)
      (fun i hi => by
        have hh := pmR3cBound hi
        simpa [Nat.cast_mul, L] using hh)
  rw [pmR3Moment2,pmR3Moment4] at h1aux
  push_cast at h1aux
  have h1 : |pmR3LogSum (3*n) X 1 - 3*L*Real.log X +
      L*K/X^2 + (3*L*((3*L)^2-1)*(3*(3*L)^2-7)/60)/X^4| ≤ 2187*L^7/X^6 := by
    convert h1aux using 1 <;> dsimp [L,K] <;> (try congr 1) <;> ring
  have ht0 : 0 ≤ K/X^2 := by positivity
  have ht : K/X^2 ≤ 1/2 := (div_le_iff₀ (by positivity : 0<X^2)).2 (by linarith)
  have hshapeH : H = X^3*(1-K/X^2) := by
    dsimp [H]
    field_simp
  have hLogH : Real.log H = 3*Real.log X + Real.log (1-K/X^2) := by
    rw [hshapeH, Real.log_mul (by positivity : X^3 ≠ 0) (by linarith : 1-K/X^2 ≠ 0), Real.log_pow]
    norm_num
  have h2aux := pmR3LogTaylor2 ht0 ht
  have hK3 : K^3 ≤ ((9/2)*L^2)^3 := pow_le_pow_left₀ hK0 hK 3
  have h2 : |L*Real.log H - 3*L*Real.log X + L*K/X^2 + (L*K^2/2)/X^4| ≤ 183*L^7/X^6 := by
    have ha : L * |Real.log (1-K/X^2)+K/X^2+(K/X^2)^2/2| ≤ L*(2*(K/X^2)^3) :=
      mul_le_mul_of_nonneg_left h2aux hL0.le
    have hb : L*(2*(K/X^2)^3) ≤ 183*L^7/X^6 := by
      calc
        _ = (2*L*K^3)/X^6 := by ring
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hK3 hL0.le]
    calc
      _ = |L*(Real.log (1-K/X^2)+K/X^2+(K/X^2)^2/2)| := by
        rw [hLogH]
        congr 1
        ring
      _ = L * |Real.log (1-K/X^2)+K/X^2+(K/X^2)^2/2| := by rw [abs_mul, abs_of_pos hL0]
      _ ≤ _ := ha.trans hb
  have h3aux := pmR3LogCoarse n H 4 (4*L) hH0 (by positivity) (by linarith)
      (fun i hi => by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
        exact mul_le_mul_of_nonneg_left (pmR3cBound hi) (by norm_num))
  have hH2 : (X^3/2)^2 ≤ H^2 := pow_le_pow_left₀ (by positivity) hHhalf 2
  have h3 : |pmR3LogSum n H 4 - L*Real.log H| ≤ 64*L^3/X^6 := by
    refine h3aux.trans ?_
    calc
      L*(4*L/H)^2 = (16*L^3)/H^2 := by ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity : 0<H^2) (by positivity : 0<X^6)).2
        have hb : X^6 ≤ 4*H^2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0≤16*L^3)]
  have hE : |pmR3LogSum (3*n) X 1 - pmR3LogSum n H 4 + D/X^4| ≤
      (2187*L^7/X^6 + 183*L^7/X^6) + 64*L^3/X^6 := by
    let A := pmR3LogSum (3*n) X 1 - 3*L*Real.log X +
      L*K/X^2 + (3*L*((3*L)^2-1)*(3*(3*L)^2-7)/60)/X^4
    let B := L*Real.log H - 3*L*Real.log X + L*K/X^2 + (L*K^2/2)/X^4
    let C := pmR3LogSum n H 4 - L*Real.log H
    have hEq : pmR3LogSum (3*n) X 1 - pmR3LogSum n H 4 + D/X^4 = (A-B)-C := by
      dsimp [A,B,C,D,K]
      ring
    rw [hEq]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
  have hL37 : L^3 ≤ L^7 := pow_le_pow_right₀ (by linarith) (by decide)
  have hEcap : (2187*L^7/X^6 + 183*L^7/X^6) + 64*L^3/X^6 ≤ L^5/(4*X^4) := by
    calc
      _ ≤ (2187*L^7/X^6 + 183*L^7/X^6) + 64*L^7/X^6 := by
        exact add_le_add (le_refl _) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL37
          (by norm_num : (0:ℝ)≤64)) (by positivity : 0≤X^6))
      _ = 2434*(L^7/X^6) := by ring
      _ ≤ 2500*(L^7/X^6) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2500*L^7/X^6 := by ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity : 0<X^6) (by positivity : 0<4*X^4)).2
        have hq : 10000*L^2 ≤ X^2 := by nlinarith only [hXsq, sq_nonneg L]
        calc
          _ = (10000*L^2)*(L^5*X^4) := by ring
          _ ≤ X^2*(L^5*X^4) := mul_le_mul_of_nonneg_right hq (by positivity)
          _ = _ := by ring
  obtain ⟨hDlo,hDhi⟩ := pmR3CoefficientBounds L hL
  change L^5 ≤ D at hDlo
  change D ≤ 3*L^5 at hDhi
  have hE' := abs_le.mp (hE.trans hEcap)
  have hDl := div_le_div_of_nonneg_right hDlo (by positivity : 0≤X^4)
  have hDh := div_le_div_of_nonneg_right hDhi (by positivity : 0≤X^4)
  have hf : L^5/(4*X^4) = (L^5/X^4)/4 := by ring
  rw [hf] at hE'
  have hf0 : 0<L^5/X^4 := by positivity
  have hf1 : -4*L^5/X^4 = -4*(L^5/X^4) := by ring
  have hh : (3*L^5)/X^4 = 3*(L^5/X^4) := by ring
  rw [hh] at hDh
  refine ⟨hHhalf,hH,?_⟩
  constructor <;> linarith only [hE'.1,hE'.2,hDl,hDh,hf0,hf1]


theorem pmR3ProdBridge (a n : ℕ) (s : ℝ) :
    (∏ i ∈ range n, (s*(2*(a:ℝ)+(n:ℝ)+1)+s*pmR3c n i)) =
      (2*s)^n * (↑((a+1).ascFactorial n) : ℝ) := by
  calc
    _ = ∏ i ∈ range n, (2*s)*((a:ℝ)+1+(i:ℝ)) := by
      exact prod_congr rfl (fun i _ => by unfold pmR3c; ring)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_range, Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_one]

theorem pmR3CrossProduct (a b l d : ℕ)
    (he : (b+l).choose l = (a+(l+d)).choose (l+d) * (l+1).ascFactorial d) :
    (b+1).ascFactorial l = (a+1).ascFactorial (l+d) := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose b l, he, Nat.ascFactorial_eq_factorial_mul_choose a (l+d)]
  rw [← Nat.factorial_mul_ascFactorial l d]
  ac_rfl

theorem pmR3LogEquation (a b l : ℕ)
    (he : (b+l).choose l = (a+(l+2*l)).choose (l+2*l) * (l+1).ascFactorial (2*l)) :
    pmR3LogSum (3*l) (2*(a:ℝ)+3*(l:ℝ)+1) 1 =
    pmR3LogSum l (4*(2*(b:ℝ)+(l:ℝ)+1)) 4 := by
  have hab := pmR3CrossProduct a b l (2*l) he
  rw [show l+2*l=3*l by omega] at hab
  have hp1 := pmR3ProdBridge a (3*l) 1
  have hp2 := pmR3ProdBridge b l 4
  norm_num at hp1 hp2
  rw [hab] at hp2
  have hh : (2:ℝ)^(3*l) = (8:ℝ)^l := by rw [pow_mul]; norm_num
  rw [hh] at hp1
  have hl : ∀ i ∈ range (3*l), 2*(a:ℝ)+3*(l:ℝ)+1 + 1*pmR3c (3*l) i ≠ 0 := by
    intro i _
    unfold pmR3c
    push_cast
    have ha : 0 ≤ (a:ℝ) := by positivity
    have hi : 0 ≤ (i:ℝ) := by positivity
    linarith
  have hr : ∀ i ∈ range l, 4*(2*(b:ℝ)+(l:ℝ)+1) + 4*pmR3c l i ≠ 0 := by
    intro i _
    unfold pmR3c
    have hb : 0 ≤ (b:ℝ) := by positivity
    have hi : 0 ≤ (i:ℝ) := by positivity
    linarith
  rw [pmR3LogSum,pmR3LogSum,← Real.log_prod hl,← Real.log_prod hr]
  simpa [Nat.cast_mul] using congrArg Real.log (hp1.trans hp2.symm)

theorem pmR3PowerBase (l k : ℕ) (hk : 10 ≤ k) (hl : k = Nat.log 2 l)
    (hl' : l ≠ 0) : 4*(10+6*(k+1))+9 ≤ l := by
  have haux : ∀ j : ℕ, 4*(10+6*(10+j+1))+9 ≤ 2^(10+j) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 10+(j+1)=10+j+1 by omega, pow_succ]
      omega
  have hh := haux (k-10)
  rw [show 10+(k-10)=k by omega] at hh
  exact hh.trans (hl ▸ Nat.pow_log_le_self 2 hl')

theorem pmR3HugeStart (a l : ℕ) (hl : 1024 ≤ l)
    (hg : l ≤ 4*(Nat.log 2 (a+(l+2*l))+2)+1) :
    (1000:ℝ)*(l:ℝ)^6 ≤ 2*(a:ℝ)+3*(l:ℝ)+1 := by
  let k := Nat.log 2 l
  have hk : 10 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hl)
  have hh := pmR3PowerBase l k hk rfl (by omega)
  have hAlog : 10+6*(k+1) ≤ Nat.log 2 (a+(l+2*l)) := by omega
  have hpow := Nat.pow_le_of_le_log (by omega : a+(l+2*l) ≠ 0) hAlog
  have hu : l ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hv : 1000*l^6 ≤ 2^(10+6*(k+1)) := calc
    _ ≤ 2^10 * (2^(k+1))^6 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hu _)
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm (k+1) 6]
  have hz : (1000:ℝ)*(l:ℝ)^6 ≤ ((a+(l+2*l):ℕ):ℝ) := by
    exact_mod_cast hv.trans hpow
  push_cast at hz
  linarith [show 0 ≤ (a:ℝ) by positivity]


theorem pmR3ShiftHalf (n : ℕ) (X H : ℝ) (hX : 0<X)
    (hH : 8*(n:ℝ)+1 < H) (hu : H ≤ X^3) (_hr : 4*(n:ℝ) ≤ X^3) :
    (n:ℝ)/(4*X^3) ≤ pmR3LogSum n H 4-pmR3LogSum n (H-1/2) 4 := by
  rw [pmR3LogSum,pmR3LogSum, ← sum_sub_distrib]
  have hpoint : ∀ i ∈ range n,
       1/(4*X^3) ≤ Real.log (H+4*pmR3c n i) - Real.log (H-1/2+4*pmR3c n i) := by
    intro i hi
    let U := H+4*pmR3c n i
    have hc := abs_le.mp (pmR3cBound (mem_range.mp hi))
    have hU : 0 < U := by dsimp [U]; linarith [hc.1]
    have hU' : 0 < U-1/2 := by dsimp [U]; linarith [hc.1]
    have hUp : U≤2*X^3 := by dsimp [U]; linarith [hc.2]
    have hpos : 0 < 1-(1/2)/U := (sub_pos.mpr ((div_lt_one hU).2 (by linarith)))
    have hEq : Real.log (U-1/2) = Real.log U + Real.log (1-(1/2)/U) := by
      rw [← Real.log_mul hU.ne' hpos.ne']
      congr 1
      field_simp
    rw [show H-1/2+4*pmR3c n i = U-1/2 by dsimp [U]; ring]
    change 1/(4*X^3) ≤ Real.log U-Real.log (U-1/2)
    rw [hEq]
    have hL := Real.log_le_sub_one_of_pos hpos
    have hQ : 1/(4*X^3) ≤ (1/2)/U := by
      apply (div_le_div_iff₀ (by positivity) hU).2
      linarith
    linarith
  calc
    _ = ∑ _i ∈ range n, (1/(4*X^3) : ℝ) := by simp; ring
    _ ≤ _ := sum_le_sum hpoint

theorem pmR3Monotone (n : ℕ) {x y : ℝ} (hx : 4*(n:ℝ)<x) (hxy : x≤y) :
    pmR3LogSum n x 4 ≤ pmR3LogSum n y 4 := by
  rw [pmR3LogSum,pmR3LogSum]
  apply sum_le_sum
  intro i hi
  have hc := (abs_le.mp (pmR3cBound (mem_range.mp hi))).1
  apply Real.log_le_log (by linarith)
  linarith

theorem pmR3HalfGap (u v : ℤ) (H Z : ℝ) (hu : (u:ℝ) = 2*H) (hv : (v:ℝ)=Z)
    (hlo : H-1/2 < Z) (hhi : Z < H) : False := by
  have h1 : ((u:ℝ)-1) < 2*(v:ℝ) := by linarith
  have h2 : 2*(v:ℝ) < (u:ℝ) := by linarith
  have hz1 : u-1 < 2*v := by exact_mod_cast h1
  have hz2 : 2*v < u := by exact_mod_cast h2
  omega


theorem pmR3FromQuantitativeGap (a b n : ℕ)
    (hN : 1024 ≤ n)
    (hg : n ≤ 4*(Nat.log 2 (a+(n+2*n))+2)+1)
    (he : (b+n).choose n = (a+(n+2*n)).choose (n+2*n) * (n+1).ascFactorial (2*n))
    (hgap : ∀ (n : ℕ) (X : ℝ), 2 ≤ n → 1000*(n:ℝ)^6 ≤ X →
      let L : ℝ := n
      let K := (9*L^2-1)/2
      let H := X^3-K*X
      X^3/2 ≤ H ∧ 8*L+1 < H ∧
      -4*L^5/X^4 < pmR3LogSum (3*n) X 1 - pmR3LogSum n H 4 ∧
      pmR3LogSum (3*n) X 1 - pmR3LogSum n H 4 < 0) : False := by
  let L : ℝ := n
  let X : ℝ := 2*(a:ℝ)+3*(n:ℝ)+1
  let Z : ℝ := 4*(2*(b:ℝ)+(n:ℝ)+1)
  let H := X^3 - ((9*L^2-1)/2)*X
  have hn : 2 ≤ n := by omega
  have hL : 2 ≤ L := by change (2:ℝ) ≤ (n:ℝ); exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hLarge : 1000*L^6 ≤ X := pmR3HugeStart a n hN hg
  obtain ⟨hhalf,hH,hlo,hhi⟩ := hgap n X hn hLarge
  change X^3/2 ≤ H at hhalf
  change 8*L+1 < H at hH
  have hEq : pmR3LogSum (3*n) X 1 = pmR3LogSum n Z 4 :=
    pmR3LogEquation a b n he
  have hL4 : L^4 ≤ L^6 := pow_le_pow_right₀ (by linarith) (by decide)
  have hL1 : L ≤ L^4 := by
    simpa using (pow_le_pow_right₀ (a:=L) (by linarith) (show 1≤4 by decide))
  have hXL4 : 1000*L^4 ≤ X := by linarith
  have hXL : 1000*L ≤ X := by linarith
  have hX : 0 < X := by linarith
  have hX4 : 4*L ≤ X^3 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 1000*L by positivity) hXL 3
    have hb : L ≤ L^3 := by
      simpa using (pow_le_pow_right₀ (a:=L) (by linarith) (show 1≤3 by decide))
    nlinarith
  have hHu : H ≤ X^3 := by
    dsimp [H]
    have hK : 0 ≤ (9*L^2-1)/2 := by nlinarith
    nlinarith [mul_nonneg hK hX.le]
  have hZ : 4*L < Z := by dsimp [Z,L]; linarith [show 0≤(b:ℝ) by positivity]
  have hH' : 4*L < H := by linarith
  have hHH : L/(4*X^3) ≤ pmR3LogSum n H 4 - pmR3LogSum n (H-1/2) 4 :=
    pmR3ShiftHalf n X H hX hH hHu hX4
  have hR : 4*L^5/X^4 < L/(4*X^3) := by
    apply (div_lt_div_iff₀ (by positivity : 0<X^4) (by positivity : 0<4*X^3)).2
    have hXl : 16*L^4 < X := by nlinarith [show 0<L^4 by positivity]
    nlinarith [mul_lt_mul_of_pos_right hXl (by positivity : 0<L*X^3)]
  have hlo' : H-1/2 < Z := by
    by_contra! h
    have hh := pmR3Monotone n hZ h
    have hlo' : -(4*L^5/X^4) < pmR3LogSum (3*n) X 1 - pmR3LogSum n H 4 := by
      convert hlo using 1; ring
    linarith only [hEq,hHH,hR,hh,hlo']
  have hhi' : Z < H := by
    by_contra! h
    have hh := pmR3Monotone n hH' h
    change pmR3LogSum (3*n) X 1 - pmR3LogSum n H 4 < 0 at hhi
    linarith
  let xI : ℤ := 2*(a:ℤ)+3*(n:ℤ)+1
  let zI : ℤ := 4*(2*(b:ℤ)+(n:ℤ)+1)
  let uI : ℤ := 2*xI^3-(9*(n:ℤ)^2-1)*xI
  have hu : (uI:ℝ)=2*H := by
    dsimp [uI,xI,H,X,L]
    push_cast
    ring
  have hv : (zI:ℝ)=Z := by dsimp [zI,Z]; push_cast; rfl
  exact pmR3HalfGap uI zI H Z hu hv hlo' hhi'


theorem pm388RatioThreeFrozenBound (a b l d : ℕ)
    (hd : d=2*l)
    (hg : l ≤ 4*(Nat.log 2 (a+(l+d))+2)+1)
    (he : (b+l).choose l = (a+(l+d)).choose (l+d) * (l+1).ascFactorial d) :
    d ≤ 2046 := by
  subst d
  by_contra! h
  have hn : 1024 ≤ l := by omega
  exact pmR3FromQuantitativeGap a b l hn hg he pmR3QuantitativeGap


theorem pm388FarFactorialDivides (a b l d : ℕ)
    (he : (b+l).choose l = (a+(l+d)).choose (l+d) * (l+1).ascFactorial d) :
    d.factorial ∣ (b+l).choose l := by
  rw [he, Nat.ascFactorial_eq_factorial_mul_choose]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem pm388FarAllFactorialVal (a b l d p : ℕ)
    (he : (b+l).choose l = (a+(l+d)).choose (l+d) * (l+1).ascFactorial d) :
    d.factorial.factorization p ≤ Nat.log p (b+l) := by
  have hd := pm388FarFactorialDivides a b l d he
  have hc : (b+l).choose l ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  exact (Nat.factorization_le_factorization_of_dvd_right hd d.factorial_ne_zero hc).trans
    Nat.factorization_choose_le_log




theorem pm388FarCrossProduct (a b l d : ℕ)
    (he : (b+l).choose l = (a+(l+d)).choose (l+d) * (l+1).ascFactorial d) :
    (b+1).ascFactorial l = (a+1).ascFactorial (l+d) := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose b l, he, Nat.ascFactorial_eq_factorial_mul_choose a (l+d)]
  rw [← Nat.factorial_mul_ascFactorial l d]
  ac_rfl

theorem pm388FarAscUpper (x n : ℕ) :
    x.ascFactorial n ≤ (x+n-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ, pow_succ']
    rw [show x+(n+1)-1=x+n by omega]
    apply Nat.mul_le_mul_left
    exact ih.trans (Nat.pow_le_pow_left (by omega) _)



theorem pm388FactorialTwoAlmostD (d : ℕ) :
    d ≤ d.factorial.factorization 2 + Nat.log 2 d + 1 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hs : d < 2
    · omega
    let u := d/2
    have hu0 : u ≠ 0 := by dsimp [u]; omega
    have hu : u < d := by dsimp [u]; omega
    have hd : 2*u ≤ d := by dsimp [u]; omega
    have hval := Nat.factorization_le_factorization_of_dvd_right
      (a:=2) (Nat.factorial_dvd_factorial hd)
      (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    rw [Nat.factorization_factorial_mul Nat.prime_two] at hval
    have hlg : Nat.log 2 u + 1 ≤ Nat.log 2 d := by
      rw [← Nat.log_mul_base (by decide : 1 < 2) hu0]
      exact Nat.log_mono_right (by omega)
    have hh := ih u hu
    have hq : d ≤ 2*u + 1 := by dsimp [u]; omega
    omega

theorem pm388FarAlmostDLog (a b l d : ℕ)
    (he : (b+l).choose l = (a+(l+d)).choose (l+d) * (l+1).ascFactorial d) :
    d ≤ Nat.log 2 (b+l) + Nat.log 2 d + 1 :=
  (pm388FactorialTwoAlmostD d).trans
    (Nat.add_le_add_right
      (Nat.add_le_add_right (pm388FarAllFactorialVal a b l d 2 he) _) _)


theorem pm388FarAnyValLowerStart (a b l d m : ℕ) (hl : 0 < l) (hab : a+(l+d)≤b)
    (hM : m ≤ Nat.log 2 (b+l))
    (he : (b+l).choose l = (a+(l+d)).choose (l+d) * (l+1).ascFactorial d) :
    (m-1)*l <
       (Nat.log 2 (a+(l+d))+1)*(l+d) := by
  let A := a+(l+d)
  have hpow : 2 ^ m ≤ b+l := Nat.pow_le_of_le_log (by omega) hM
  have hx : 2 ^ (m-1) ≤ b+1 := by
    by_cases hm : m=0
    · simp [hm]
    · rw [show m=(m-1)+1 by omega, pow_succ] at hpow
      omega
  have hp : (2 ^ (m-1)) ^ l ≤ A^(l+d) := calc
    _ ≤ (b+1)^l := Nat.pow_le_pow_left hx _
    _ ≤ (b+1).ascFactorial l := Nat.pow_succ_le_ascFactorial (b+1) l
    _ = (a+1).ascFactorial (l+d) := pm388FarCrossProduct a b l d he
    _ ≤ _ := by simpa [A, show a+1+(l+d)-1=A by dsimp [A]; omega] using pm388FarAscUpper (a+1) (l+d)
  have hstrict : A^(l+d) < (2^(Nat.log 2 A+1))^(l+d) :=
    Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) A) (by omega)
  rw [← pow_mul] at hp hstrict
  change (m-1)*l < (Nat.log 2 A+1)*(l+d)
  by_contra! hfail
  exact (not_le_of_gt (hp.trans_lt hstrict)) (Nat.pow_le_pow_right (by decide) hfail)

theorem pm388FarNearHalfNecessary (a b l d : ℕ)
    (hl : 0 < l) (hab : a+(l+d)≤b)
    (he : (b+l).choose l = (a+(l+d)).choose (l+d) * (l+1).ascFactorial d) :
    (d - Nat.log 2 d - 2)*l < (Nat.log 2 (a+(l+d))+1)*(l+d) := by
  have H := pm388FarAlmostDLog a b l d he
  have H' : d - Nat.log 2 d - 1 ≤ Nat.log 2 (b+l) := by omega
  have h := pm388FarAnyValLowerStart a b l d (d - Nat.log 2 d - 1) hl hab H' he
  rwa [show d - Nat.log 2 d - 1 - 1 = d - Nat.log 2 d - 2 by omega] at h



theorem pm388FarLowLogTwoFifths (a b l d : ℕ) (hl : 0 < l) (hld : l ≤ d)
    (hab : a+(l+d)≤b)
    (he : (b+l).choose l = (a+(l+d)).choose (l+d) * (l+1).ascFactorial d)
    (hd : d ≤ l^2) (hsm : 5 * Nat.log 2 (a+(l+d)) ≤ 2*l) :
    l < 128 := by
  let M := Nat.log 2 (a+(l+d))
  let k := Nat.log 2 l
  let r := Nat.log 2 d
  let t := d-r-2
  have hg := pm388FarNearHalfNecessary a b l d hl hab he
  change t*l < (M+1)*(l+d) at hg
  by_contra! hbad
  have hk : 7 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hbad)
  have hkpow : 10*k+25 ≤ 2^k := by
    have haux : ∀ j : ℕ, 10*(7+j)+25 ≤ 2^(7+j) := by
      intro j
      induction j with
      | zero => decide
      | succ j ih =>
        rw [show 7+(j+1)=7+j+1 by omega, pow_succ]
        omega
    have hh := haux (k-7)
    rwa [show 7+(k-7)=k by omega] at hh
  have hkl : 10*k+25 ≤ l := hkpow.trans (Nat.pow_log_le_self 2 (by omega))
  have hrl : r ≤ 2*k+1 := by
    have hx : l^2 < (2^(k+1))^2 :=
      Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) l) (by decide)
    rw [← pow_mul] at hx
    have hh := Nat.pow_le_of_le_log (by omega : d≠0) (le_refl (Nat.log 2 d))
    have hy : 2^r < 2^((k+1)*2) := hh.trans_lt (hd.trans_lt hx)
    by_contra! hf
    exact (not_le_of_gt hy) (Nat.pow_le_pow_right (by decide) (by omega))
  have ht : d ≤ t+2*k+3 := by dsimp [t]; omega
  have hM : 5*(M+1) ≤ 2*l+5 := by change 5*M ≤ 2*l at hsm; omega
  have h1 := Nat.mul_le_mul_right l ht
  have h2 := Nat.mul_le_mul_right (l+d) hM
  zify at h1 h2 hg hld hkl hbad
  have h3 : 0 ≤ (3*(l:ℤ)-5)*((d:ℤ)-l) :=
    mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (l:ℤ)*((l:ℤ)-10*(k:ℤ)-25) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith only [h1,h2,hg,h3,h4]


theorem pm388FarReadyGood : ∃ B : ℕ, ∀ a b l d : ℕ, 3 < l → 0 < d → l < d →
      a+(l+d)≤b → l≤4*(Nat.log 2 (a+(l+d))+2)+1 →
      (∀ p : ℕ, p.Prime → d/p ≤ Nat.log p (b+l)) →
      (b+l).choose l = (a+(l+d)).choose (l+d) * (l+1).ascFactorial d →
      d≤l^2 → (d=2*l ∨ 5*Nat.log 2 (a+(l+d))≤2*l) → d≤B := by
  refine ⟨16129, ?_⟩
  intro a b l d hl _hd hld hab hlog _hvp he hcap hgood
  rcases hgood with hr | hs
  · exact (pm388RatioThreeFrozenBound a b l d hr hlog he).trans (by decide)
  · have hb := pm388FarLowLogTwoFifths a b l d (by omega) (by omega) hab he hcap hs
    exact hcap.trans (Nat.pow_le_pow_left (show l≤127 by omega) 2)

theorem pm388FarReadyGlue
    (hgood : ∃ B : ℕ, ∀ a b l d : ℕ, 3 < l → 0 < d → l < d →
      a+(l+d)≤b → l≤4*(Nat.log 2 (a+(l+d))+2)+1 →
      (∀ p : ℕ, p.Prime → d/p ≤ Nat.log p (b+l)) →
      (b+l).choose l = (a+(l+d)).choose (l+d) * (l+1).ascFactorial d →
      d≤l^2 → (d=2*l ∨ 5*Nat.log 2 (a+(l+d))≤2*l) → d≤B)
    (hbad : ∃ B : ℕ, ∀ a b l d : ℕ, 3 < l → 0 < d → l < d →
      a+(l+d)≤b → l≤4*(Nat.log 2 (a+(l+d))+2)+1 →
      (∀ p : ℕ, p.Prime → d/p ≤ Nat.log p (b+l)) →
      (b+l).choose l = (a+(l+d)).choose (l+d) * (l+1).ascFactorial d →
      d≤l^2 → (d≠2*l ∧ 2*l<5*Nat.log 2 (a+(l+d))) → d≤B) :
    ∃ B : ℕ, ∀ a b l d : ℕ, 3 < l → 0 < d → l < d →
      a+(l+d)≤b → l≤4*(Nat.log 2 (a+(l+d))+2)+1 →
      (∀ p : ℕ, p.Prime → d/p ≤ Nat.log p (b+l)) →
      (b+l).choose l = (a+(l+d)).choose (l+d) * (l+1).ascFactorial d →
      d≤l^2 → d≤B := by
  obtain ⟨A,hA⟩ := hgood
  obtain ⟨C,hC⟩ := hbad
  refine ⟨max A C, ?_⟩
  intro a b l d hl hd hld hab hlog hvp he hcap
  by_cases h : d=2*l ∨ 5*Nat.log 2 (a+(l+d))≤2*l
  · exact (hA a b l d hl hd hld hab hlog hvp he hcap h).trans (Nat.le_max_left _ _)
  · have hrest : d≠2*l ∧ 2*l<5*Nat.log 2 (a+(l+d)) := by
      constructor
      · intro hr
        exact h (Or.inl hr)
      · by_contra! hn
        exact h (Or.inr hn)
    exact (hC a b l d hl hd hld hab hlog hvp he hcap hrest).trans (Nat.le_max_right _ _)


#print axioms pm388FarReadyGood
#print axioms pm388FarReadyGlue
