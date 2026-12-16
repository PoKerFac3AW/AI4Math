import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
noncomputable section
namespace BlueSaw
open Finset Real
variable {M N : ℕ} {w : ℂ}

def kern (M : ℕ) (w : ℂ) (r : ℕ) :=
  ∑ k ∈ Ico 1 M, (w^k)^r / (1-w^k)

lemma notone (hw : IsPrimitiveRoot w M) {k : ℕ} (hk : k ∈ Ico 1 M) : w^k≠1 := by
  obtain ⟨hk,hk'⟩ := mem_Ico.mp hk
  exact fun h => (Nat.le_of_dvd hk ((hw.pow_eq_one_iff_dvd _).mp h)).not_gt hk'

lemma initial (hw : IsPrimitiveRoot w M) (hm : 1 ≤ M) :
    kern M w 0 = ((M:ℂ)-1)/2 := by
  let f (k : ℕ) : ℂ := 1/(1-w^k)
  have hv : (∑ k ∈ Ico 1 M, f (M-k)) = ∑ k ∈ Ico 1 M, f k := by
    apply sum_bij' (fun k _ => M-k) (fun k _ => M-k)
    all_goals simp only [mem_Ico]; intros; first | omega | trivial
  have hsum : (∑ k ∈ Ico 1 M, (f k + f (M-k))) = ∑ _k ∈ Ico 1 M, (1:ℂ) := by
    refine sum_congr rfl ?_
    intro k hk
    have hk' := mem_Ico.mp hk
    have hu := sub_ne_zero.mpr (Ne.symm (notone hw hk))
    have hv' := sub_ne_zero.mpr (Ne.symm (notone hw (show M-k ∈ Ico 1 M by rw [mem_Ico];omega)))
    have ht : w^k * w^(M-k) = 1 := by rw [←pow_add,Nat.add_sub_of_le hk'.2.le,hw.pow_eq_one]
    unfold f
    field_simp
    linear_combination -ht
  rw [sum_add_distrib,hv,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,Nat.cast_sub hm,Nat.cast_one] at hsum
  simp only [kern,pow_zero]
  unfold f at hsum
  linear_combination hsum/2

lemma step (hw : IsPrimitiveRoot w M) (hm : 1 ≤ M) (r : ℕ) :
    kern M w (r+1) - kern M w r = 1 - if M ∣ r then (M:ℂ) else 0 := by
  have h : kern M w (r+1) - kern M w r = -∑ k ∈ Ico 1 M, (w^r)^k := by
    unfold kern
    rw [←sum_sub_distrib,←sum_neg_distrib]
    refine sum_congr rfl ?_
    intro k hk
    have hh := sub_ne_zero.mpr (Ne.symm (notone hw hk))
    rw [pow_succ,←pow_mul,←pow_mul,mul_comm r k]
    field_simp
    ring
  rw [h,sum_Ico_eq_sub _ hm]
  by_cases hdiv : M ∣ r
  · rw [ite_eq_left hdiv,(hw.pow_eq_one_iff_dvd _).mpr hdiv]
    simp
  · have hn : w^r ≠ 1 := fun h => hdiv ((hw.pow_eq_one_iff_dvd _).mp h)
    have ht : (w^r)^M = 1 := by rw [←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow]
    rw [ite_eq_right hdiv,geom_sum_eq hn,ht]
    simp

lemma values (hw : IsPrimitiveRoot w M) {r : ℕ} (hr : 1 ≤ r) (hle : r ≤ M) :
    kern M w r = (r:ℂ) - ((M:ℂ)+1)/2 := by
  induction r, hr using Nat.le_induction with
  | base =>
    have h := step hw hle 0
    simp only [dvd_zero,↓reduceIte,zero_add,initial hw hle] at h
    push_cast
    linear_combination h
  | succ r hr ih =>
    have hd : ¬ M ∣ r := fun h => (Nat.le_of_dvd hr h).not_gt hle
    have hh := step hw (by omega) r
    rw [ite_eq_right hd,ih (by omega)] at hh
    push_cast
    linear_combination hh

lemma alt (hw : IsPrimitiveRoot w (2*N)) (hN : 1 ≤ N) {r : ℕ} (hr : r ≤ 2*N+1) :
    (∑ k ∈ Ico 1 (2*N), (-1:ℂ)^k * (w^k)^r / (1-w^k)) =
    (r:ℂ) - 1/2 - if r ≤ N then 0 else 2*(N:ℂ) := by
  have hN' : w^N = -1 := by
    have hs : (w^N)^2 = 1 := by rw [←pow_mul,mul_comm,hw.pow_eq_one]
    exact (sq_eq_one_iff.mp hs).resolve_left (notone hw (by rw [mem_Ico];omega))
  have he : (∑ k ∈ Ico 1 (2*N), (-1:ℂ)^k * (w^k)^r / (1-w^k)) = kern (2*N) w (N+r) := by
    refine sum_congr rfl ?_
    intro k hk
    rw [←hN',pow_add,←pow_mul,←pow_mul,mul_comm N k,pow_mul w k N]
  rw [he]
  by_cases h : r ≤ N
  · rw [ite_eq_left h, values hw (by omega) (by omega)]
    push_cast
    ring
  · have hh : kern (2*N) w (N+r) = kern (2*N) w (r-N) := by
      refine sum_congr rfl ?_
      intro k hk
      rw [show N+r = 2*N+(r-N) by omega,pow_add,← pow_mul,mul_comm k (2*N),pow_mul,hw.pow_eq_one,one_pow,one_mul]
    rw [hh,ite_eq_right h,values hw (by omega) (by omega),Nat.cast_sub (by omega : N ≤ r)]
    push_cast
    ring

def spec (N : ℕ) (w : ℂ) (z : ℕ → ℂ) (k : ℕ) := ∑ a ∈ Icc 1 N, z a * (w^k)^a
def weight (N a : ℕ) : ℂ := (N:ℂ) - a + 1/4
def freq (N : ℕ) (w : ℂ) (z : ℕ → ℂ) :=
  ∑ k ∈ Ico 1 (2*N), (-1:ℂ)^k * (spec N w z k)^2 / (1-w^k)

lemma expand (N : ℕ) (w : ℂ) (z : ℕ → ℂ) :
    freq N w z = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, z a * z b *
      ∑ k ∈ Ico 1 (2*N), (-1:ℂ)^k * (w^k)^(a+b) / (1-w^k) := by
  have e (k : ℕ) : (-1:ℂ)^k * (spec N w z k)^2 / (1-w^k) =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, z a * z b * ((-1:ℂ)^k * (w^k)^(a+b) / (1-w^k)) := by
    unfold spec
    rw [sq,sum_mul]
    simp only [mul_sum,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    rw [pow_add]
    ring
  unfold freq
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a ha
  rw [sum_comm]
  simp only [mul_sum]

lemma weights (N : ℕ) (z : ℕ → ℂ) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, z a * z b * (weight N a + weight N b)) =
      2 * ((∑ a ∈ Icc 1 N, z a) * ∑ a ∈ Icc 1 N, z a * weight N a) := by
  simp only [mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun a b => z a * z b * weight N a),two_mul,sum_mul]
  simp only [mul_sum]
  congr 1
  all_goals
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    ring

theorem triangle (hw : IsPrimitiveRoot w (2*N)) (hN : 1 ≤ N) (z : ℕ → ℂ) :
    2*(N:ℂ)*(∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b) =
      2 * ((∑ a ∈ Icc 1 N, z a) * ∑ a ∈ Icc 1 N, z a * weight N a) + freq N w z := by
  rw [← weights,expand,←sum_add_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro a ha
  have ha' := (mem_Icc.mp ha).2
  have hf : Icc 1 (N-a) = (Icc 1 N).filter (fun b => a+b≤N) := by
    ext b
    simp only [mem_filter,mem_Icc]
    omega
  rw [hf,sum_filter,mul_sum,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro b hb
  have hb' := (mem_Icc.mp hb).2
  rw [alt hw hN (by omega)]
  unfold weight
  by_cases h : a+b≤N
  · rw [ite_eq_left h,ite_eq_left h]
    push_cast
    ring
  · rw [ite_eq_right h,ite_eq_right h]
    push_cast
    ring
#print axioms triangle

def oddFreq (N : ℕ) (w : ℂ) (z : ℕ → ℂ) :=
  ∑ k ∈ Ico 1 (2*N), (-1:ℂ)^k * (spec N w z k)^2 * ((1+w^k)/(2*(1-w^k)))

lemma oddValue (hw : IsPrimitiveRoot w (2*N)) (hN : 1 ≤ N) {r : ℕ} (hr : r ≤ 2*N) :
    (∑ k ∈ Ico 1 (2*N), (-1:ℂ)^k * (w^k)^r * ((1+w^k)/(2*(1-w^k)))) =
    (r:ℂ) - (if r ≤ N then 0 else 2*(N:ℂ)) - (if r=N then (N:ℂ) else 0) := by
  have e (k : ℕ) : (-1:ℂ)^k * (w^k)^r * ((1+w^k)/(2*(1-w^k))) =
      (1/2 : ℂ) * ((-1:ℂ)^k * (w^k)^r / (1-w^k) + (-1:ℂ)^k * (w^k)^(r+1) / (1-w^k)) := by
    simp only [pow_succ,div_eq_mul_inv,mul_inv_rev]; ring
  simp_rw [e]
  rw [←mul_sum,sum_add_distrib,alt hw hN (by omega),alt hw hN (by omega)]
  push_cast
  split_ifs <;> first | omega | ring

lemma oddExpand (N : ℕ) (w : ℂ) (z : ℕ → ℂ) :
    oddFreq N w z = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, z a * z b *
      ∑ k ∈ Ico 1 (2*N), (-1:ℂ)^k * (w^k)^(a+b) * ((1+w^k)/(2*(1-w^k))) := by
  have e (k : ℕ) : (-1:ℂ)^k * (spec N w z k)^2 * ((1+w^k)/(2*(1-w^k))) =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, z a * z b * ((-1:ℂ)^k * (w^k)^(a+b) * ((1+w^k)/(2*(1-w^k)))) := by
    unfold spec
    rw [sq,sum_mul]
    simp only [mul_sum,sum_mul]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    rw [pow_add]
    ring
  unfold oddFreq
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a ha
  rw [sum_comm]
  simp only [mul_sum]

def edge (N : ℕ) (z : ℕ → ℂ) :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a+b=N then z a*z b else 0
def ces (N : ℕ) (z : ℕ → ℂ) := ∑ a ∈ Icc 1 N, z a * ((N:ℂ)-a)

lemma cesWeights (N : ℕ) (z : ℕ → ℂ) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, z a * z b * (((N:ℂ)-a) + ((N:ℂ)-b))) =
      2 * ((∑ a ∈ Icc 1 N, z a) * ces N z) := by
  unfold ces
  simp only [mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun a b => z a * z b * ((N:ℂ)-a)),two_mul,sum_mul]
  simp only [mul_sum]
  congr 1
  all_goals
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    ring

theorem oddTriangle (hw : IsPrimitiveRoot w (2*N)) (hN : 1 ≤ N) (z : ℕ → ℂ) :
    2*(N:ℂ)*(∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b) =
      2 * ((∑ a ∈ Icc 1 N, z a) * ces N z) + (N:ℂ) * edge N z + oddFreq N w z := by
  unfold edge
  rw [← cesWeights,oddExpand,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro a ha
  have ha' := (mem_Icc.mp ha).2
  have hf : Icc 1 (N-a) = (Icc 1 N).filter (fun b => a+b≤N) := by
    ext b
    simp only [mem_filter,mem_Icc]
    omega
  rw [hf,sum_filter,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro b hb
  have hb' := (mem_Icc.mp hb).2
  rw [oddValue hw hN (by omega)]
  push_cast
  split_ifs <;> first | omega | ring
#print axioms oddTriangle

lemma projector {u : ℂ} (hu : ‖u‖=1) (A : ℂ) :
    (A*((1+u)/(2*(1-u)))).re = - A.im * u.im / Complex.normSq (1-u) := by
  have he : (1+u)/(2*(1-u)) = ((1+u)/(1-u))/2 := by simp only [div_eq_mul_inv,mul_inv_rev];ring
  have hh : u.re*u.re+u.im*u.im = 1 := by
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,hu,one_pow]
  have h1 : ((1+u)/(1-u)).re = 0 := by
    rw [Complex.div_re,←add_div]
    suffices (1+u).re * (1-u).re + (1+u).im * (1-u).im = 0 by rw [this,zero_div]
    simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    linear_combination -hh
  have h2 : ((1+u)/(1-u)).im = 2*u.im / Complex.normSq (1-u) := by
    rw [Complex.div_im,←sub_div]
    simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  rw [he,Complex.mul_re, Complex.div_re,Complex.div_im _ 2,h1,h2]
  norm_num [Complex.normSq_apply]
  ring

lemma projection (hw : IsPrimitiveRoot w (2*N)) (hN : 1 ≤ N) (z : ℕ → ℂ) :
    (oddFreq N w z).re = ∑ k ∈ Ico 1 (2*N),
      (-(-1:ℝ)^k) * ((spec N w z k)^2).im * (w^k).im / Complex.normSq (1-w^k) := by
  unfold oddFreq
  rw [Complex.re_sum]
  refine sum_congr rfl ?_
  intro k hk
  have hh : ‖w^k‖=1 := by rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one hw.pow_eq_one (by omega),one_pow]
  rw [projector hh,show (-1:ℂ)^k = (((-1:ℝ)^k:ℝ):ℂ) by push_cast;rfl,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring
#print axioms projection

lemma sumSucc (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Icc 1 (n+1), f k) = (∑ k ∈ Icc 1 n, f k) + f (n+1) := by
  rw [show Icc 1 (n+1) = insert (n+1) (Icc 1 n) by ext; simp; omega,
    sum_insert (by simp),add_comm]

lemma prefixAbel (a b : ℕ → ℝ) (B : ℝ)
    (hs : ∀ k ∈ Icc 1 N, |∑ j ∈ Icc 1 k, a j| ≤ B*k)
    (hb : ∀ k ∈ Icc 1 N, 0 ≤ b k)
    (hm : ∀ k ∈ Icc 1 N, ∀ j ∈ Icc 1 N, k ≤ j → b j ≤ b k) :
    |∑ k ∈ Icc 1 N, a k * b k| ≤ B * ∑ k ∈ Icc 1 N, b k := by
  have aux (n : ℕ) (hn : n ≤ N) (t : ℝ) (ht : ∀ k ∈ Icc 1 n, t ≤ b k) :
      |∑ k ∈ Icc 1 n, a k * (b k-t)| ≤ B*((∑ k ∈ Icc 1 n, b k) - n*t) := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      have h : n+1 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega,hn⟩
      have hle := ht (n+1) (by simp)
      have hh := ih (by omega) (b (n+1)) (by
        intro k hk
        obtain ⟨h1,h2⟩ := mem_Icc.mp hk
        exact hm k (mem_Icc.mpr ⟨h1,by omega⟩) _ h (by omega))
      have he : (∑ k ∈ Icc 1 (n+1), a k * (b k-t)) =
          (∑ k ∈ Icc 1 n, a k * (b k-b (n+1))) +
            (∑ k ∈ Icc 1 (n+1), a k)*(b (n+1)-t) := by
        rw [sumSucc,sumSucc a,add_mul,←add_assoc]
        simp only [sum_mul,←sum_add_distrib]
        congr 1
        apply sum_congr rfl
        intros;ring
      rw [he,sumSucc b]
      have hp := mul_le_mul_of_nonneg_right (hs _ h) (sub_nonneg.mpr hle)
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hle)]
      push_cast at hp ⊢
      exact (add_le_add hh hp).trans (le_of_eq (by ring))
  simpa using aux N le_rfl 0 hb

def theta (N k : ℕ) : ℝ := π*k/(2*N)
def cwt (N k : ℕ) := cos (theta N k)/(2*sin (theta N k))

lemma theta_bounds {k} (hk : k ∈ Icc 1 N) : 0 < theta N k ∧ theta N k ≤ π/2 := by
  obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
  have hn : 0 < N := by omega
  unfold theta
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk' : (k:ℝ) ≤ N) pi_pos.le]

lemma cwtBounds {k} (hk : k ∈ Icc 1 N) :
    0 ≤ cwt N k ∧ cwt N k ≤ (N:ℝ) * (k:ℝ)⁻¹ := by
  obtain ⟨ht,ht'⟩ := theta_bounds hk
  have hp := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have hq := cos_nonneg_of_mem_Icc (show theta N k ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],ht'⟩)
  unfold cwt
  refine ⟨by positivity,?_⟩
  obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
  have hn : 0 < N := by omega
  have h : (k:ℝ)/N ≤ sin (theta N k) := by
    convert mul_le_sin ht.le ht' using 1
    unfold theta
    field_simp
  rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have hs := (div_le_iff₀ (by positivity : (0:ℝ)<N)).mp h
  nlinarith [mul_le_mul_of_nonneg_right (cos_le_one (theta N k)) (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

lemma cwtAnti (k : ℕ) (hk : k ∈ Icc 1 N) (j : ℕ) (hj : j ∈ Icc 1 N) (hkj : k ≤ j) :
    cwt N j ≤ cwt N k := by
  obtain ⟨hx,hx'⟩ := theta_bounds hk
  obtain ⟨hy,hy'⟩ := theta_bounds hj
  have hxy : theta N k ≤ theta N j := by
    unfold theta
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hkj) pi_pos.le) (by positivity)
  have h1 := cos_le_cos_of_nonneg_of_le_pi hx.le (by linarith [pi_pos]) hxy
  have h2 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hy' hxy
  have h3 := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have h4 := sin_pos_of_pos_of_lt_pi hy (by linarith [pi_pos])
  have h5 := cos_nonneg_of_mem_Icc (show theta N k ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hx'⟩)
  unfold cwt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul h1 (by linarith) (by positivity) h5

lemma cwtAbel (a : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ k ∈ Icc 1 N, |∑ j ∈ Icc 1 k, a j| ≤ B*k) :
    |∑ k ∈ Icc 1 N, a k * cwt N k| ≤ B*((N:ℝ)*(1+log N)) := by
  refine (prefixAbel a (cwt N) B hs (fun k h => (cwtBounds h).1) cwtAnti).trans ?_
  apply mul_le_mul_of_nonneg_left _ hB
  refine (sum_le_sum (fun i hi => (cwtBounds hi).2)).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log N

def root (N : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / (↑(2*N : ℕ):ℂ))

lemma root_weight (N k : ℕ) :
    (root N ^ k).im / Complex.normSq (1-root N ^ k) = cwt N k := by
  have he : root N ^ k = Complex.exp (((2 * theta N k:ℝ):ℂ)*Complex.I) := by
    unfold root theta
    rw [←Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [he, Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,sin_two_mul,cos_two_mul']
  have normid (x : ℝ) : (1 - (cos x ^ 2 - sin x ^ 2)) * (1 - (cos x ^ 2 - sin x ^ 2)) + (0 - 2 * sin x * cos x) * (0 - 2 * sin x * cos x) = 4*sin x ^ 2 := by
    linear_combination (cos x ^ 2 + sin x ^ 2 - 1) * (sin_sq_add_cos_sq x)
  rw [normid]
  unfold cwt
  by_cases h : sin (theta N k) = 0
  · simp [h]
  field_simp
  ring

lemma cwt_flip (hN : 1≤N) {k} (hk : k ≤ 2*N) :
    cwt N (2*N-k) = -cwt N k := by
  have h : theta N (2*N-k) = π - theta N k := by
    unfold theta
    rw [Nat.cast_sub hk]
    push_cast
    field_simp
  unfold cwt
  rw [h,sin_pi_sub,cos_pi_sub,neg_div]

lemma foldPair (hN : 1≤N) (f : ℕ → ℝ) :
    (∑ k ∈ Ico 1 (2*N), f k * cwt N k) =
      ∑ k ∈ Icc 1 N, (f k - f (2*N-k)) * cwt N k := by
  have hhalf : cwt N N = 0 := by
    have hh := cwt_flip hN (show N ≤ 2*N by omega)
    rw [show 2*N-N=N by omega] at hh
    linarith
  have e : (∑ k ∈ Ico N (2*N), f k * cwt N k) =
      ∑ k ∈ Icc 1 N, -(f (2*N-k)*cwt N k) := by
    symm
    apply sum_bij' (fun k _ => 2*N-k) (fun k _ => 2*N-k)
    · intro k hk;rw [mem_Ico];rw [mem_Icc] at hk;omega
    · intro k hk;rw [mem_Icc];rw [mem_Ico] at hk;omega
    · intro k hk;rw [mem_Icc] at hk;omega
    · intro k hk;rw [mem_Ico] at hk;omega
    · intro k hk; rw [mem_Icc] at hk
      rw [cwt_flip hN (by omega),mul_neg]
  have el : (∑ k ∈ Ico 1 N, f k * cwt N k) = ∑ k ∈ Icc 1 N, f k * cwt N k := by
    rw [show Icc 1 N = insert N (Ico 1 N) by ext; simp; omega,sum_insert (by simp),hhalf,mul_zero,zero_add]
  rw [←sum_Ico_consecutive _ hN (by omega : N ≤ 2*N),e,el]
  simp only [sub_mul,sum_sub_distrib,sum_neg_distrib]
  rw [sub_eq_add_neg]

lemma prim (hN : 1 ≤ N) : IsPrimitiveRoot (root N) (2*N) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

def pulse (N : ℕ) (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  (-(-1:ℝ)^k) * ((spec N (root N) (fun n => z n) k)^2).im

open scoped ComplexConjugate in
lemma pulseFlip (hN : 1 ≤ N) (z : ℕ → ℝ) {k : ℕ} (hk : k ≤ 2*N) :
    pulse N z (2*N-k) = -pulse N z k := by
  let u := root N
  have ht : u^(2*N-k) = conj (u^k) := by
    have hn : ‖u^k‖ = 1 := by
      rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one (prim hN).pow_eq_one (by omega),one_pow]
    have hnz : u^k ≠ 0 := by intro h; simp [h] at hn
    apply mul_right_cancel₀ hnz
    rw [←pow_add,Nat.sub_add_cancel hk,(prim hN).pow_eq_one,Complex.conj_mul',hn,Complex.ofReal_one,one_pow]
  have he : spec N u (fun n => z n) (2*N-k) = conj (spec N u (fun n => z n) k) := by
    simp only [spec,ht,map_sum,map_mul,map_pow,Complex.conj_ofReal]
  have hh : (-1:ℝ)^(2*N-k) = (-1:ℝ)^k := by
    apply mul_right_cancel₀ (by exact pow_ne_zero k (by norm_num : (-1:ℝ)≠0) : (-1:ℝ)^k≠0)
    rw [←pow_add,Nat.sub_add_cancel hk,pow_mul,← pow_add,←two_mul,pow_mul]
    norm_num
  unfold pulse
  rw [hh,he,←map_pow,Complex.conj_im]
  ring

lemma oddAbel (hN : 1 ≤ N) (z : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ k ∈ Icc 1 N, |∑ j ∈ Icc 1 k, pulse N z j| ≤ B*k) :
    |(oddFreq N (root N) (fun n => z n)).re| ≤ 2 * (B*((N:ℝ)*(1+log N))) := by
  have e : (oddFreq N (root N) (fun n => z n)).re =
      ∑ k ∈ Ico 1 (2*N), pulse N z k * cwt N k := by
    rw [projection (prim hN) hN]
    refine sum_congr rfl ?_
    intro k hk
    unfold pulse
    rw [←root_weight]
    ring
  have e2 : (∑ k ∈ Ico 1 (2*N), pulse N z k * cwt N k) =
      2 * ∑ k ∈ Icc 1 N, pulse N z k * cwt N k := by
    rw [foldPair hN,mul_sum]
    refine sum_congr rfl ?_
    intro k hk
    rw [pulseFlip hN z (by rw [mem_Icc] at hk;omega)]
    ring
  rw [e,e2,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact mul_le_mul_of_nonneg_left (cwtAbel _ B hB hs) (by norm_num)
#print axioms oddAbel

open ArithmeticFunction
theorem edge_bound {N : ℕ} (hN : 2 ≤ N) (z : ℕ → ℂ)
    (hz : ∀ a ∈ Icc 1 N, ‖z a‖ ≤ vonMangoldt a + 1) :
    ‖edge N z‖ ≤ (Real.log 4 + 5) * N * (Real.log N + 1) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog := Real.log_nonneg hn
  have hs : ∑ a ∈ Icc 1 N, vonMangoldt a ≤ (Real.log 4 + 4) * (N:ℝ) := by
    have hh := Chebyshev.psi_le_const_mul_self (show (0:ℝ) ≤ N by positivity)
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at hh
    exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
      (fun _ _ _ => vonMangoldt_nonneg)).trans hh
  unfold edge
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ Icc 1 N, (vonMangoldt a + 1) * (Real.log N + 1) := by
      refine sum_le_sum fun a ha => ?_
      by_cases h : N-a = 0
      · rw [sum_eq_zero (by intro b hb; have := (mem_Icc.mp hb).1; rw [ite_eq_right (by omega)]), norm_zero]; positivity
      rw [sum_eq_single_of_mem (N-a) (mem_Icc.mpr (by omega))]
      · split
        · rename_i he
          rw [norm_mul]
          have hb : N-a ∈ Icc 1 N := mem_Icc.mpr (by omega)
          refine mul_le_mul (hz a ha) ((hz _ hb).trans (add_le_add ?_ le_rfl)) (norm_nonneg _) (by positivity)
          exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast Nat.sub_le N a))
        · rw [norm_zero]; positivity
      · intro b hb ne; rw [ite_eq_right (by omega)]

    _ ≤ _ := by
      rw [←sum_mul, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
theorem edge_vonMangoldt {N : ℕ} (hN : 2 ≤ N) :
    ‖edge N (fun a => ((vonMangoldt a - 1 : ℝ) : ℂ))‖ ≤
      (Real.log 4 + 5) * N * (Real.log N + 1) := by
  apply edge_bound hN
  intro a _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [vonMangoldt_nonneg (n := a)]
#print axioms edge_vonMangoldt
def cen (a : ℕ) : ℝ := ArithmeticFunction.vonMangoldt a - 1
def cenC (a : ℕ) : ℂ := cen a

theorem oddFinish
    (h : RiemannHypothesis → ∃ A B D : ℝ, 0 < A ∧ 0 < B ∧ 0 < D ∧
      ∀ N : ℕ, 2 ≤ N →
        ‖∑ a ∈ Icc 1 N, cenC a‖ ≤ A * Real.sqrt N * Real.log N ^ 2 ∧
        ‖ces N cenC‖ ≤ B * N * Real.sqrt N ∧
        ∀ k ∈ Icc 1 N, |∑ j ∈ Icc 1 k, pulse N cen j| ≤ D*N*Real.log N*k) :
    let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ)
    RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b| ≤ C*(N : ℝ)*(Real.log (N : ℝ))^2 := by
  intro z hr
  obtain ⟨A,B,D,hA,hB,hD,hp⟩ := h hr
  let E := Real.log 4 + 5
  have he : 0 < E := by unfold E; linarith [Real.log_pos (by norm_num : (1:ℝ)<4)]
  refine ⟨A*B+3*E+3*D, by positivity, ?_⟩
  intro N hN
  obtain ⟨ha,hb,hd⟩ := hp N hN
  have htwo : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ) := by linarith
  have hl : 1/2 ≤ Real.log N := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at ht
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) htwo]
  have hl' : 0 < Real.log N := by linarith
  have hbnd : |(oddFreq N (root N) cenC).re| ≤ 6*D*(N:ℝ)^2*(Real.log N)^2 := by
    refine (oddAbel (by omega : 1 ≤ N) cen (D*N*Real.log N) (by positivity) hd).trans ?_
    have hh := mul_le_mul_of_nonneg_left (show 1+Real.log N ≤ 3*Real.log N by linarith)
      (show 0 ≤ 2*D*(N:ℝ)^2*Real.log N by positivity)
    linarith
  have hedge : |((N:ℂ) * edge N cenC).re| ≤ 6*E*(N:ℝ)^2*(Real.log N)^2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_natCast]
    have h3 : Real.log N+1 ≤ 6*(Real.log N)^2 := by nlinarith
    have hh : ‖edge N cenC‖ ≤ E*N*(Real.log N + 1) := edge_vonMangoldt hN
    refine (mul_le_mul_of_nonneg_left hh hpos.le).trans ?_
    linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ E*(N:ℝ)^2 by positivity)]
  have hmain : |(2 * ((∑ a ∈ Icc 1 N, cenC a) * ces N cenC)).re| ≤ 2*A*B*(N:ℝ)^2*(Real.log N)^2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul ha hb (norm_nonneg _) (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    exact le_of_eq (by linear_combination 2*A*B*N*Real.log N^2 * Real.sq_sqrt hpos.le)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*N by positivity)
  have eid : 2*(N:ℝ)*|∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b| =
      |(2*(N:ℂ)*(∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), cenC a * cenC b)).re| := by
    have hh : 2*(N:ℂ)*(∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), cenC a * cenC b) =
        ((2*(N:ℝ)*(∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat, cenC, cen, z]
    rw [hh,Complex.ofReal_re,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*N)]
  rw [eid,oddTriangle (prim (by omega : 1 ≤ N)) (by omega),Complex.add_re,Complex.add_re]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hmain hedge)) hbnd).trans ?_)
  exact le_of_eq (by ring)
#print axioms oddFinish
end BlueSaw

