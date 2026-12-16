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

