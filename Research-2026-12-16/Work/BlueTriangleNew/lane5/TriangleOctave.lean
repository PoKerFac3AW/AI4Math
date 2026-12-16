import Mathlib
open Finset MeasureTheory
namespace TriangleSharp
noncomputable section

def err (i : ℕ) := Chebyshev.psi i - (i:ℝ)
def Jbound (C : ℝ) : Prop := ∀ M h : ℕ, 0 < h → h ≤ M →
    (∑ j ∈ range M, (err (j+h)-err j)^2) ≤ C*M*h*(1+Real.log (M/h:ℝ))^2

def deltaPsi (h : ℕ) (x : ℝ) := (Chebyshev.psi (x+h) - Chebyshev.psi x - h)^2

def SelbergInput (C : ℝ) : Prop := ∀ M h : ℕ, 0 < h → h ≤ M →
    (∫ x in (0:ℝ)..M, deltaPsi h x) ≤ C*M*h*(1+Real.log (M/h:ℝ))^2

lemma delta_const (i h : ℕ) :
    Set.EqOn (deltaPsi h) (fun _ => (err (i+h)-err i)^2) (Set.uIoo (i:ℝ) (↑(i+1:ℕ):ℝ)) := by
  rw [Set.uIoo_of_le (by exact_mod_cast Nat.le_succ i)]
  intro x hx
  obtain ⟨hl,hr⟩ := hx
  push_cast at hr
  have a : ⌊x⌋₊ = i := Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α:=ℝ) i] : 0 ≤ x) |>.mpr ⟨hl.le,hr⟩
  have b : ⌊x+(h:ℝ)⌋₊ = i+h := by
    rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) h] : 0 ≤ x+(h:ℝ))]
    push_cast; constructor <;> linarith
  simp only [deltaPsi,err,Chebyshev.psi,a,b,Nat.floor_natCast]
  push_cast; ring

theorem integral_J (M h : ℕ) :
    (∫ x in (0:ℝ)..M, deltaPsi h x) = ∑ i ∈ range M, (err (i+h)-err i)^2 := by
  have e := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun i : ℕ => (i:ℝ)) (μ:=volume) (n:=M) (f:=deltaPsi h)
    (fun i _ => (intervalIntegrable_const (c:=(err (i+h)-err i)^2)).congr_uIoo (delta_const i h).symm)
  rw [Nat.cast_zero] at e
  rw [← e]
  refine sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_congr_uIoo (delta_const i h),intervalIntegral.integral_const]
  simp

theorem from_integral (C : ℝ) (s : SelbergInput C) : Jbound C := by
  intro M h hh hm
  rw [← integral_J]; exact s M h hh hm


end
end TriangleSharp

-- New theorems. The preceding definitions and integral discretization are taken from the original project.
open Finset
namespace BlueDyadic
open TriangleSharp
noncomputable section

def J (m h : ℕ) : ℝ := ∑ i ∈ range m, (err (i+h)-err i)^2

def DyadicInput (C : ℝ) : Prop :=
  ∀ k d : ℕ, d ≤ k → J (2^k) (2^d) ≤
    C * (2:ℝ)^k * (2:ℝ)^d * (1+Real.log ((2:ℝ)^k / (2:ℝ)^d))^2

def w (T h : ℕ) : ℝ := h * (32+Real.log ((T:ℝ)/h))^2

lemma log_sq (x : ℝ) (hx : 1 ≤ x) : (Real.log x)^2 ≤ 4*x := by
  have hp : 0 < x := by linarith
  have a := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hp)
  rw [Real.log_sqrt hp.le] at a
  have s : Real.log x ≤ 2*Real.sqrt x := by linarith
  nlinarith [pow_le_pow_left₀ (Real.log_nonneg hx) s 2, Real.sq_sqrt hp.le]

lemma spread (T h r : ℕ) (hh : 0 < h) (ht : h ≤ T) (hr : r ≤ h) :
    w T r ≤ (5/4)*(r:ℝ)*(32+Real.log ((T:ℝ)/h))^2 + 20*h := by
  by_cases z : r = 0
  · simp [w,z]
  have rp : 0 < (r:ℝ) := by positivity
  have hp : 0 < (h:ℝ) := by positivity
  have tp : 0 < (T:ℝ) := by exact_mod_cast lt_of_lt_of_le hh ht
  have a := log_sq ((h:ℝ)/r) ((one_le_div rp).mpr (by exact_mod_cast hr))
  have b : (r:ℝ) * Real.log ((h:ℝ)/r)^2 ≤ 4*h := by
    apply (mul_le_mul_of_nonneg_left a rp.le).trans
    exact le_of_eq (by field_simp)
  unfold w
  rw [show (T:ℝ)/r=(T/h)*(h/r) by field_simp,Real.log_mul (by positivity) (by positivity)]
  have q := mul_nonneg rp.le (sq_nonneg (32 + Real.log ((T:ℝ)/h) - 4*Real.log ((h:ℝ)/r)))
  linarith

lemma reserve (T h : ℕ) (hh : 0 < h) (ht : h ≤ T) :
    1024*(h:ℝ) ≤ w T h := by
  have p := Real.log_nonneg ((one_le_div (by positivity : 0<(h:ℝ))).mpr (by exact_mod_cast ht : (h:ℝ) ≤ T))
  have q : 1024 ≤ (32 + Real.log ((T:ℝ)/h))^2 := by nlinarith
  unfold w
  linarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) h)]

lemma half_cost (T h r : ℕ) (hh : 0 < h) (ht : h ≤ T) (hr : 2*r ≤ h) :
    w T r ≤ 2/3*w T h := by
  have q := spread T h r hh ht (by omega)
  have a := reserve T h hh ht
  have b := mul_le_mul_of_nonneg_right (show 2*(r:ℝ) ≤ h by exact_mod_cast hr)
    (sq_nonneg (32+Real.log ((T:ℝ)/h)))
  unfold w at *
  linarith

lemma whole_cost (T h r : ℕ) (hh : 0 < h) (ht : h ≤ T) (hr : r ≤ h) :
    w T r ≤ 2*w T h := by
  have q := spread T h r hh ht hr
  have a := reserve T h hh ht
  have b := mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ h by exact_mod_cast hr)
    (sq_nonneg (32+Real.log ((T:ℝ)/h)))
  unfold w at *
  linarith

lemma split (m T r d : ℕ) (ht : r + m ≤ T) :
    J m (r+d) ≤ 5/4 * J m r + 5 * J T d := by
  have sh : (∑ i ∈ range m, (err (r+i+d)-err (r+i))^2) ≤ J T d := by
    let f := fun i => (err (i+d) - err i)^2
    have a := sum_le_sum_of_subset_of_nonneg (f:=f) (range_mono ht)
      (fun _ _ _ => sq_nonneg _)
    rw [sum_range_add] at a
    exact le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)) a
  apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left sh (by norm_num : (0:ℝ) ≤ 5)))
  unfold J
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.add_comm r i,← Nat.add_assoc]
  nlinarith [sq_nonneg ((err (i+r)-err i) - 4*(err (i+r+d)-err (i+r)))]

lemma on_grid (C : ℝ) (hc : 0 ≤ C) (s : DyadicInput C)
    (k d : ℕ) (hd : d ≤ k) :
    J (2^k) (2^d) ≤ C * ((2^k:ℕ):ℝ) * w (2^k) (2^d) := by
  apply (s k d hd).trans
  unfold w
  push_cast
  rw [← mul_assoc]
  have q := Real.log_nonneg ((one_le_div (by positivity : 0 < (2:ℝ)^d)).mpr
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith

lemma all_windows (C : ℝ) (hc : 0 ≤ C) (s : DyadicInput C)
    (k m h : ℕ) (fit : h+m ≤ 2^k) :
    J m h ≤ 60 * C * ((2^k:ℕ):ℝ) * w (2^k) h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases z : h=0
    · simp [J,w,z]
    have hh : 0<h := by omega
    let d := Nat.log 2 h
    have a : 2^d ≤ h := Nat.pow_log_le_self 2 z
    have b : h < 2^d * 2 := by
      rw [← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have hk : d ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    let r := h-2^d
    have hr : r<h := by unfold r; omega
    have e : h=r+2^d := by unfold r; omega
    have h₁ := ih r hr (by omega)
    have h₂ := on_grid C hc s k d hk
    have a₁ := half_cost (2^k) h r hh (by omega) (by omega)
    have a₂ := whole_cost (2^k) h (2^d) hh (by omega) a
    have p : 0 ≤ C * ((2^k:ℕ):ℝ) := by positivity
    calc
      J m h = J m (r+2^d) := by rw [←e]
      _ ≤ _ := (split m (2^k) r (2^d) (by omega)).trans (add_le_add
        (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 5/4))
        (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 5)))
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left a₁ p, mul_le_mul_of_nonneg_left a₂ p]

lemma dyadic_to_full (C : ℝ) (hc : 0 ≤ C) (s : DyadicInput C) :
    SelbergInput (311040*C) := by
  intro M h hh hm
  rw [integral_J]
  have hp : 0 < M := by omega
  let k := Nat.log 2 M + 2
  have lower : h+M ≤ 2^k := by
    have a : M < 2^(Nat.log 2 M+1) := Nat.lt_pow_succ_log_self (by decide) _
    change h+M ≤ 2^(Nat.log 2 M+1+1)
    rw [pow_succ]; omega
  have upper : 2^k ≤ 4*M := by
    have a : 2^(Nat.log 2 M) ≤ M := Nat.pow_log_le_self 2 (by omega)
    unfold k; rw [pow_add]; norm_num; omega
  apply (all_windows C hc s k M h lower).trans
  have u : ((2^k:ℕ):ℝ) ≤ 4*M := by exact_mod_cast upper
  have l : (h:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (show h ≤ 2^k by omega)
  have a := Real.log_nonneg ((one_le_div (by positivity : 0 < (h:ℝ))).mpr l)
  have b := Real.log_nonneg ((one_le_div (by positivity : 0 < (h:ℝ))).mpr (by exact_mod_cast hm : (h:ℝ) ≤ M))
  have d : Real.log (((2^k:ℕ):ℝ)/h) ≤ Real.log 4 + Real.log ((M:ℝ)/h) := by
    rw [← Real.log_mul (by norm_num) (by positivity), ← mul_div_assoc]
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right u (by positivity))
  have r : 32 + Real.log (((2^k:ℕ):ℝ)/h) ≤ 36*(1+Real.log ((M:ℝ)/h)) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  unfold w
  calc
    _ ≤ 60*C*(4*M)*(h*(36*(1+Real.log ((M:ℝ)/h)))^2) := by
      gcongr
    _ = _ := by ring

/-- Integer-specialized Saffari–Vaughan estimate as quoted in Goldston–Yang,
    Lemma 6, (6.4).  This is an explicit hypothesis, not a local proof from RH. -/
def GoldstonYang64 (C : ℝ) : Prop := ∀ M h : ℕ, 0 < h → h ≤ M →
    (∫ x in (0:ℝ)..M, deltaPsi h x) ≤ C*M*h*(Real.log (2*M/h:ℝ))^2

theorem gy64_to_selberg (C : ℝ) (hc : 0 ≤ C) (g : GoldstonYang64 C) :
    SelbergInput C := by
  intro M h hh hm
  apply (g M h hh hm).trans
  have hp : 0<M := by omega
  have a := Real.log_nonneg ((one_le_div (by positivity : 0 < (h:ℝ))).mpr
    (by exact_mod_cast hm : (h:ℝ) ≤ M))
  rw [mul_div_assoc,Real.log_mul (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (add_nonneg (Real.log_nonneg (by norm_num)) a)
    (add_le_add (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]) le_rfl) _

theorem gy64_grid (C : ℝ) (hc : 0 ≤ C) (g : GoldstonYang64 C) : DyadicInput C := by
  intro k d hd
  simpa only [J, Nat.cast_pow, Nat.cast_ofNat] using
    (from_integral C (gy64_to_selberg C hc g) (2^k) (2^d) (by positivity)
      (Nat.pow_le_pow_right (by decide) hd))

theorem selberg_grid_iff :
    (∃ C, 0 ≤ C ∧ SelbergInput C) ↔ (∃ C, 0 ≤ C ∧ DyadicInput C) := by
  constructor
  · rintro ⟨C,hc,s⟩
    refine ⟨C,hc,?_⟩
    intro k d hd
    simpa only [J,Nat.cast_pow,Nat.cast_ofNat] using
      (from_integral C s (2^k) (2^d) (by positivity) (Nat.pow_le_pow_right (by decide) hd))
  · rintro ⟨C,hc,s⟩
    exact ⟨311040*C, by positivity, dyadic_to_full C hc s⟩

end
end BlueDyadic
#print axioms BlueDyadic.dyadic_to_full
#print axioms BlueDyadic.gy64_grid
#print axioms BlueDyadic.selberg_grid_iff

namespace BlueDyadic
open Finset TriangleSharp
noncomputable section
-- The next two baseline lemmas are taken from BlueCenteredPhysical.lean.
def z0 (a : ℕ) := ArithmeticFunction.vonMangoldt a - (1:ℝ)
lemma log_lower (N : ℕ) (hn : 2≤N) : 1/2 ≤ Real.log N := by
  have he : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hm := Real.log_le_log (by norm_num) he
  linarith [Real.log_two_gt_d9]

lemma cheb (N : ℕ) (hn : 2 ≤ N) : (∑ a ∈ Icc 1 N, z0 a ^ 2) ≤ 10*N*Real.log N := by
  have hp := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) N)
  unfold Chebyshev.psi at hp
  rw [Nat.floor_natCast, show Ioc 0 N = Icc 1 N by ext n; simp; omega] at hp
  have hlog := log_lower N hn
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  calc
    _ ≤ ∑ a ∈ Icc 1 N, (Real.log N * ArithmeticFunction.vonMangoldt a + 1) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hal,hah⟩ := mem_Icc.mp ha
      have h1 : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
      have h2 : ArithmeticFunction.vonMangoldt a ≤ Real.log N :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log h1 (by exact_mod_cast hah))
      have h0 := ArithmeticFunction.vonMangoldt_nonneg (n:=a)
      unfold z0
      nlinarith
    _ = Real.log N * (∑ a ∈ Icc 1 N, ArithmeticFunction.vonMangoldt a) + N := by
      rw [sum_add_distrib,←mul_sum,sum_const,Nat.card_Icc]
      simp
    _ ≤ Real.log N * ((Real.log 4 + 4)*N) + N := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left hp (by linarith)) _
    _ ≤ 10*N*Real.log N := by
      have hl := mul_le_mul_of_nonneg_right h4 (show 0≤(N:ℝ)*Real.log N from mul_nonneg (by positivity) (by linarith))
      nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) N)]

-- The following endpoint proof is new.
lemma err_step (i : ℕ) : err (i+1) - err i = z0 (i+1) := by
  simp only [err, Chebyshev.psi, Nat.floor_natCast, z0]
  rw [sum_Ioc_succ_top (Nat.zero_le _)]
  push_cast
  ring

lemma J_short_raw (M h : ℕ) (hh : 0 < h) (hm : h ≤ M) :
    J M h ≤ h * (h * (10*((2*M:ℕ):ℝ)*Real.log ((2*M:ℕ):ℝ))) := by
  have a (i : ℕ) :
      (err (i+h)-err i)^2 ≤ h * ∑ j ∈ range h, z0 (i+j+1)^2 := by
    have t : err (i+h)-err i = ∑ j ∈ range h, z0 (i+j+1) := by
      simpa only [Nat.add_zero, ← Nat.add_assoc, err_step] using
        (sum_range_sub (fun k => err (i+k)) h).symm
    rw [t]
    have b := sum_mul_sq_le_sq_mul_sq (range h) (fun _ => (1:ℝ)) (fun j => z0 (i+j+1))
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_range] using b
  unfold J
  apply (sum_le_sum fun i _ => a i).trans
  rw [←mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _j ∈ range h, 10*((2*M:ℕ):ℝ)*Real.log ((2*M:ℕ):ℝ) := by
      refine sum_le_sum fun j hj => ?_
      have jh := mem_range.mp hj
      apply le_trans _ (cheb (2*M) (by omega))
      have b : (∑ i ∈ range M, z0 (i+j+1)^2) =
          ∑ a ∈ Ioc j (j+M), z0 a^2 := by
        refine sum_bij (fun i _ => i+j+1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi; simp only [mem_range,mem_Ioc] at *; omega
        · intro i hi l hl hi'; omega
        · intro i hi; simp only [mem_Ioc] at hi
          exact ⟨i-j-1, mem_range.mpr (by omega), by omega⟩
      rw [b]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro i hi
      simp only [mem_Icc, mem_Ioc] at *
      omega
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem short_bound (M h : ℕ) (hh : 0 < h) (hm : h ≤ M)
    (short : (h:ℝ) ≤ 1+Real.log ((M:ℝ)/h)) :
    J M h ≤ 40*M*h*(1+Real.log ((M:ℝ)/h))^2 := by
  have mp : 0 < M := by omega
  have ml : Real.log (((2*M:ℕ):ℝ)) ≤ 2*(1+Real.log ((M:ℝ)/h)) := by
    push_cast
    rw [Real.log_div (by positivity) (by positivity)] at short ⊢
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (h:ℝ)),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  apply (J_short_raw M h hh hm).trans
  have ml0 := Real.log_nonneg (show (1:ℝ) ≤ ((2*M:ℕ):ℝ) by exact_mod_cast (show 1 ≤ 2*M by omega))
  have p := mul_le_mul short ml ml0 (by linarith [Nat.cast_nonneg (α:=ℝ) h])
  have q := mul_le_mul_of_nonneg_left p (show 0 ≤ 20*(M:ℝ)*h by positivity)
  push_cast at *
  linarith

def LongGrid (C : ℝ) : Prop :=
  ∀ k d : ℕ, d ≤ k → 1+Real.log ((2:ℝ)^k / (2:ℝ)^d) < (2:ℝ)^d →
    J (2^k) (2^d) ≤ C * (2:ℝ)^k * (2:ℝ)^d * (1+Real.log ((2:ℝ)^k / (2:ℝ)^d))^2

theorem reduced_grid_iff :
    (∃ C, 0 ≤ C ∧ SelbergInput C) ↔ (∃ C, 0 ≤ C ∧ LongGrid C) := by
  rw [selberg_grid_iff]
  constructor
  · rintro ⟨C,hc,g⟩
    exact ⟨C,hc,fun k d hd _ => g k d hd⟩
  · rintro ⟨C,hc,g⟩
    refine ⟨C+40,by positivity,?_⟩
    intro k d hd
    by_cases e : 1+Real.log ((2:ℝ)^k / (2:ℝ)^d) < (2:ℝ)^d
    · apply (g k d hd e).trans
      gcongr; linarith
    · have p := short_bound (2^k) (2^d) (by positivity) (Nat.pow_le_pow_right (by decide) hd)
        (by push_cast; exact not_lt.mp e)
      push_cast at p
      apply p.trans
      gcongr; linarith

end
end BlueDyadic
#print axioms BlueDyadic.short_bound
#print axioms BlueDyadic.reduced_grid_iff

namespace BlueDyadic
open Finset TriangleSharp
noncomputable section

-- A single octave of lengths, never using the test length h itself.
def octave (M h : ℕ) : ℝ := ∑ t ∈ Ico (2*h) (4*h), J (4*M) t

lemma recover_pair (M h t : ℕ) (hm : h ≤ M) :
    J M h ≤ 2*J (4*M) t + 2*J (4*M) (h+t) := by
  let f := fun i => (err (i+t)-err i)^2
  have sh : (∑ i ∈ range M, (err (h+i+t)-err (h+i))^2) ≤ J (4*M) t := by
    have a := sum_le_sum_of_subset_of_nonneg (f:=f)
      (range_mono (by omega : h+M ≤ 4*M)) (fun _ _ _ => sq_nonneg _)
    rw [sum_range_add] at a
    exact le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)) a
  have dir : J M (h+t) ≤ J (4*M) (h+t) := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : M ≤ 4*M)) (fun _ _ _ => sq_nonneg _)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left sh (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left dir (by norm_num : (0:ℝ) ≤ 2)))
  unfold J
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.add_comm h i,←Nat.add_assoc]
  nlinarith [sq_nonneg (2*err (i+h+t)-err (i+h)-err i)]

theorem recover_octave (M h : ℕ) (hm : h ≤ M) : h * J M h ≤ 2*octave M h := by
  have b := sum_le_sum (s:=Ico (2*h) (3*h)) (fun t _ => recover_pair M h t hm)
  rw [sum_const, Nat.card_Ico, show 3*h-2*h=h by omega, nsmul_eq_mul,
    sum_add_distrib,←mul_sum,←mul_sum] at b
  have shift : (∑ t ∈ Ico (2*h) (3*h), J (4*M) (h+t)) =
      ∑ t ∈ Ico (3*h) (4*h), J (4*M) t := by
    refine sum_bij (fun t _ => h+t) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht; simp only [mem_Ico] at *; omega
    · intro i hi j hj e; omega
    · intro i hi; simp only [mem_Ico] at hi
      exact ⟨i-h, mem_Ico.mpr (by omega), by omega⟩
  rw [shift, ←mul_add, sum_Ico_consecutive _ (by omega : 2*h ≤ 3*h) (by omega : 3*h ≤ 4*h)] at b
  exact b

def OctaveInput (C : ℝ) : Prop :=
  ∀ k d : ℕ, d ≤ k → 1+Real.log ((2:ℝ)^k / (2:ℝ)^d) < (2:ℝ)^d →
    octave (2^k) (2^d) ≤ C * (2:ℝ)^k * ((2:ℝ)^d)^2 * (1+Real.log ((2:ℝ)^k / (2:ℝ)^d))^2

theorem octave_grid_iff :
    (∃ C, 0 ≤ C ∧ SelbergInput C) ↔ (∃ C, 0 ≤ C ∧ OctaveInput C) := by
  constructor
  · rintro ⟨C,hc,s⟩
    refine ⟨128*C,by positivity,?_⟩
    intro k d hd _
    have bound (M h : ℕ) (hh : 0<h) (hm : h ≤ M) :
        octave M h ≤ 128*C*M*(h:ℝ)^2*(1+Real.log ((M:ℝ)/h))^2 := by
      have mp : 0 < M := by omega
      unfold octave
      calc
        _ ≤ ∑ _t ∈ Ico (2*h) (4*h), C*(4*(M:ℝ))*(4*(h:ℝ))*(2*(1+Real.log ((M:ℝ)/h)))^2 := by
          refine sum_le_sum fun t ht => ?_
          obtain ⟨l,r⟩ := mem_Ico.mp ht
          apply (from_integral C s (4*M) t (by omega) (by omega)).trans
          push_cast
          have tp : 0<t := by omega
          have a := Real.log_nonneg ((one_le_div (by positivity : 0 < (h:ℝ))).mpr
            (by exact_mod_cast hm : (h:ℝ) ≤ M))
          have b := Real.log_nonneg ((one_le_div (by positivity : 0 < (t:ℝ))).mpr
            (by exact_mod_cast (show t ≤ 4*M by omega) : (t:ℝ) ≤ 4*M))
          have q : Real.log (4*(M:ℝ)/t) ≤ Real.log 2 + Real.log ((M:ℝ)/h) := by
            rw [← Real.log_mul (by norm_num) (by positivity), ← mul_div_assoc]
            apply Real.log_le_log (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_left (show 2*(h:ℝ) ≤ t by exact_mod_cast l)
              (Nat.cast_nonneg (α:=ℝ) M)]
          have z : 1 + Real.log (4*(M:ℝ)/t) ≤ 2*(1+Real.log ((M:ℝ)/h)) := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
          have r' : (t:ℝ) ≤ 4*h := by exact_mod_cast r.le
          gcongr
        _ = _ := by
          rw [sum_const,Nat.card_Ico,show 4*h-2*h=2*h by omega,nsmul_eq_mul]
          push_cast; ring
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      bound (2^k) (2^d) (by positivity) (Nat.pow_le_pow_right (by decide) hd)
  · rintro ⟨C,hc,g⟩
    apply reduced_grid_iff.mpr
    refine ⟨2*C,by positivity,?_⟩
    intro k d hd h
    have b := recover_octave (2^k) (2^d) (Nat.pow_le_pow_right (by decide) hd)
    push_cast at b
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^d)
    exact b.trans ((mul_le_mul_of_nonneg_left (g k d hd h) (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_of_eq (by ring)))

end
end BlueDyadic
#print axioms BlueDyadic.recover_octave
#print axioms BlueDyadic.octave_grid_iff

