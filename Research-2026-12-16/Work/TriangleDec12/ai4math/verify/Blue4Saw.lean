import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
noncomputable section
namespace BlueSaw
open Finset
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

