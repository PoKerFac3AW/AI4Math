import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Finset
namespace BlueCenteredPhysical
noncomputable section
def win (z : ℕ → ℝ) (N h i : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 N, if a ≤ i ∧ i < a+h then z a else 0
def energy (z : ℕ → ℝ) (N h : ℕ) : ℝ :=
  ∑ i ∈ range (N+1), win z N h i ^ 2
def smooth (z : ℕ → ℝ) (N h : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, (min h (N+1-a-b) : ℕ) * (z a * z b)
def corr (z : ℕ → ℝ) (N h : ℕ) : ℝ :=
  ∑ i ∈ range (N+1), win z N h i * win z N h (N-i)

lemma window_card (N a b h : ℕ) :
    (((range (N+1)).filter (fun i => (a≤ i ∧ i < a+h) ∧ (b≤N-i ∧ N-i < b+h) ∧ i+b≤N)).card : ℝ) =
    2 * (min h (N+1-a-b) : ℕ) - (min (2*h) (N+1-a-b) : ℕ) := by
  have he : ((range (N+1)).filter (fun i => (a≤ i ∧ i < a+h) ∧ (b≤N-i ∧ N-i < b+h) ∧ i+b≤N)).card =
      (Ico (N+1-a-b-h) (min h (N+1-a-b))).card := by
    apply card_bij (fun i _ => i-a)
    · intro i hi
      simp only [mem_filter,mem_range,mem_Ico] at *
      omega
    · intro i hi j hj h
      simp only [mem_filter,mem_range] at hi hj
      omega
    · intro j hj
      refine ⟨j+a,?_,by omega⟩
      simp only [mem_filter,mem_range,mem_Ico] at *
      omega
  rw [he,Nat.card_Ico]
  have eq : min h (N+1-a-b) - (N+1-a-b-h) + min (2*h) (N+1-a-b) = 2 * min h (N+1-a-b) := by omega
  apply eq_sub_iff_add_eq.mpr
  exact_mod_cast eq

lemma reflect (z : ℕ → ℝ) (N h : ℕ) :
    corr z N h = 2*smooth z N h - smooth z N (2*h) := by
  unfold corr win smooth
  simp only [sum_mul_sum]
  rw [sum_comm]
  simp only [mul_sum, ←sum_sub_distrib]
  refine sum_congr rfl ?_
  intro a ha
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro b hb
  have aux (i : ℕ) (hi : i ∈ range (N+1)) :
      (if a≤ i ∧ i < a+h then z a else 0) * (if b≤N-i ∧ N-i < b+h then z b else 0) =
      if (a≤ i ∧ i < a+h) ∧ (b≤N-i ∧ N-i < b+h) ∧ i+b≤N then z a*z b else 0 := by
    have hi' := mem_range.mp hi
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl aux, ← sum_filter, sum_const, nsmul_eq_mul, window_card]
  ring

lemma energy_le (z : ℕ → ℝ) (N h : ℕ) : |corr z N h| ≤ energy z N h := by
  have eq : ∑ i ∈ range (N+1), win z N h (N-i)^2 = energy z N h := by
    unfold energy
    apply sum_bij (fun i _ => N-i)
    · intro i hi; simp only [mem_range] at *; omega
    · intro i hi j hj hij; simp only [mem_range] at *; omega
    · intro i hi
      refine ⟨N-i,?_,?_⟩ <;> simp only [mem_range] at * <;> omega
    · intro i _; rfl
  calc
    _ ≤ ∑ i ∈ range (N+1), |win z N h i * win z N h (N-i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (N+1), (win z N h i ^ 2 + win z N h (N-i)^2) / 2 := by
      apply sum_le_sum
      intro i hi
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (win z N h i+win z N h (N-i))],
        by nlinarith [sq_nonneg (win z N h i-win z N h (N-i))]⟩
    _ = energy z N h := by rw [←sum_div,sum_add_distrib,eq]; unfold energy; ring
lemma recover (z : ℕ → ℝ) (N : ℕ) :
    smooth z N 1 = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b := by
  unfold smooth
  refine sum_congr rfl ?_
  intro a ha
  have he : Icc 1 (N-a) = (Icc 1 N).filter (fun b => b≤N-a) := by
    ext b; simp only [mem_filter,mem_Icc]; omega
  rw [he,sum_filter]
  refine sum_congr rfl ?_
  intro b hb
  have hlo := (mem_Icc.mp hb).1
  split
  · rw [show min 1 (N+1-a-b) = 1 by omega]; simp
  · rw [show min 1 (N+1-a-b) = 0 by omega]; simp

lemma telescope (z : ℕ → ℝ) (N L : ℕ) :
    smooth z N 1 = (∑ k ∈ range L, corr z N (2^k) / (2*2^k:ℝ)) +
     smooth z N (2^L) / (2^L:ℝ) := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,add_assoc,ih]
    congr 1
    rw [reflect,pow_succ',pow_succ']
    field_simp
    ring
lemma tail_eq (z : ℕ → ℝ) {N h : ℕ} (hh : N≤h) :
    corr z N h = smooth z N h := by
  have eq : smooth z N (2*h) = smooth z N h := by
    unfold smooth
    refine sum_congr rfl ?_
    intro a ha
    refine sum_congr rfl ?_
    intro b hb
    have hl := (mem_Icc.mp ha).1
    rw [show min (2*h) (N+1-a-b) = min h (N+1-a-b) by omega]
  rw [reflect,eq]
  ring
theorem bound (z : ℕ → ℝ) (N L : ℕ) (h : N ≤ 2^L) :
    |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a*z b| ≤
      ∑ k ∈ range (L+1), energy z N (2^k) / (2^k:ℝ) := by
  rw [←recover, telescope z N L, ←tail_eq z h,sum_range_succ]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro k hk
    rw [abs_div,abs_of_pos (show 0<(2*2^k:ℝ) by positivity)]
    exact div_le_div₀ ((abs_nonneg _).trans (energy_le _ _ _)) (energy_le _ _ _)
        (by positivity) (by linarith [show 0<(2^k:ℝ) by positivity])
  · rw [abs_div,abs_of_pos (show 0<(2^L:ℝ) by positivity)]
    exact div_le_div_of_nonneg_right (energy_le _ _ _) (by positivity)
theorem rh_reduction :
    let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1:ℝ)
    (RiemannHypothesis → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∃ L : ℕ, N ≤ 2^L ∧
       (∑ k ∈ range (L+1), energy z N (2^k) / (2^k:ℝ)) ≤ C * N * (Real.log N)^2) →
    RiemannHypothesis → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N →
       |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a*z b| ≤ C*N*(Real.log N)^2 := by
  intro z h rh
  obtain ⟨C,hc,hN⟩ := h rh
  refine ⟨C,hc,?_⟩
  intro N hn
  obtain ⟨L,hL,he⟩ := hN N hn
  exact (bound z N L hL).trans he

def z0 (a : ℕ) := ArithmeticFunction.vonMangoldt a - (1:ℝ)
def diagE (z : ℕ → ℝ) (N h : ℕ) := ∑ i ∈ range (N+1), win (fun a => z a ^ 2) N h i
def offE (z : ℕ → ℝ) (N h : ℕ) := energy z N h - diagE z N h
lemma diag_bound (z : ℕ → ℝ) (N h : ℕ) : diagE z N h ≤ h * (∑ a ∈ Icc 1 N, z a^2) := by
  unfold diagE win
  rw [sum_comm,mul_sum]
  refine sum_le_sum ?_
  intro a ha
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hs : (range (N+1)).filter (fun i => a ≤ i ∧ i<a+h) ⊆ Ico a (a+h) :=
    fun i hi => mem_Ico.mpr (mem_filter.mp hi).2
  have hc := card_le_card hs
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
  exact_mod_cast hc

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
lemma layers (N : ℕ) (hn : 2 ≤ N) : (Nat.clog 2 N : ℝ)+1 ≤ 6*Real.log N := by
  have ht : (2:ℝ)^(Nat.clog 2 N-1) < (N:ℝ) := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 (show 1<N by omega)
  have h := Real.log_le_log (by positivity) ht.le
  rw [Real.log_pow] at h
  have hle : (Nat.clog 2 N : ℝ) ≤ ((Nat.clog 2 N-1:ℕ):ℝ) + 1 := by
    exact_mod_cast (show Nat.clog 2 N ≤ Nat.clog 2 N-1+1 by omega)
  nlinarith [log_lower 2 le_rfl,log_lower N hn, Nat.cast_nonneg (α:=ℝ) (Nat.clog 2 N-1)]

theorem budget_diag (N : ℕ) (hn : 2≤N) :
    (∑ k ∈ range (Nat.clog 2 N+1), energy z0 N (2^k)/(2^k:ℝ)) ≤
    (∑ k ∈ range (Nat.clog 2 N+1), offE z0 N (2^k)/(2^k:ℝ)) + 60*N*(Real.log N)^2 := by
  rw [← sub_le_iff_le_add', ←sum_sub_distrib]
  calc
    _ ≤ ∑ _k ∈ range (Nat.clog 2 N+1), 10*(N:ℝ)*Real.log N := by
      refine sum_le_sum ?_
      intro k hk
      unfold offE
      rw [← sub_div,sub_sub_cancel]
      apply (div_le_iff₀ (by positivity : (0:ℝ)<2^k)).mpr
      have hd := diag_bound z0 N (2^k)
      push_cast at hd
      rw [mul_comm (10*N*Real.log N)]
      exact hd.trans (mul_le_mul_of_nonneg_left (cheb N hn) (by positivity))
    _ ≤ 60*N*(Real.log N)^2 := by
      rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      have hlog := log_lower N hn
      have hx := mul_le_mul_of_nonneg_right (layers N hn)
        (show 0≤10*(N:ℝ)*Real.log N from mul_nonneg (by positivity) (by linarith))
      linarith

theorem signed (N : ℕ) (hn : 2≤N) :
    |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z0 a*z0 b| ≤
    (∑ k ∈ range (Nat.clog 2 N+1), offE z0 N (2^k)/(2^k:ℝ)) + 60*N*(Real.log N)^2 := by
  apply (bound z0 N (Nat.clog 2 N) (Nat.le_pow_clog (by decide) N)).trans
  exact budget_diag N hn

lemma trivE (z : ℕ → ℝ) (N h : ℕ) : energy z N h ≤ h * diagE z N h := by
  unfold diagE energy win
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i hi
  rw [←sum_filter, ←sum_filter]
  let S := (Icc 1 N).filter (fun a => a ≤ i ∧ i<a+h)
  have hs : S ⊆ Ioc (i-h) i := by
    intro a ha
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    have h0 := (mem_Icc.mp h1).1
    exact mem_Ioc.mpr ⟨by omega,h2.1⟩
  have hc : S.card≤h := (card_le_card hs).trans (by rw [Nat.card_Ioc]; omega)
  have he := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) z
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sum_nonneg (fun _ _ => sq_nonneg _)))

lemma low (N K : ℕ) (hn : 2≤N) (hk : (2:ℝ)^K ≤ 2*Real.log N) :
    (∑ k ∈ range K, energy z0 N (2^k)/(2^k:ℝ)) ≤ 20*N*(Real.log N)^2 := by
  have hl := log_lower N hn
  calc
    _ ≤ ∑ k ∈ range K, (2:ℝ)^k * (10*N*Real.log N) := by
      refine sum_le_sum ?_
      intro k _
      have ht := trivE z0 N (2^k)
      have hd := diag_bound z0 N (2^k)
      push_cast at ht hd
      apply (div_le_iff₀ (by positivity : (0:ℝ)<2^k)).mpr
      rw [mul_comm _ ((2:ℝ)^k)]
      exact ht.trans (mul_le_mul_of_nonneg_left (hd.trans
        (mul_le_mul_of_nonneg_left (cheb N hn) (by positivity))) (by positivity))
    _ ≤ 20*N*(Real.log N)^2 := by
      rw [←sum_mul,geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
      norm_num
      have h0 : 0≤10*(N:ℝ)*Real.log N := mul_nonneg (by positivity) (by linarith)
      linarith [mul_le_mul_of_nonneg_right hk h0]
theorem budget_all (N K : ℕ) (hn : 2≤N) (hk : (2:ℝ)^K ≤ 2*Real.log N) (hle : K ≤ Nat.clog 2 N + 1) :
    (∑ k ∈ range (Nat.clog 2 N+1), energy z0 N (2^k)/(2^k:ℝ)) ≤
     (∑ k ∈ Ico K (Nat.clog 2 N+1), offE z0 N (2^k)/(2^k:ℝ)) + 80*N*(Real.log N)^2 := by
  have hs := budget_diag N hn
  have he : (∑ k ∈ range K, offE z0 N (2^k)/(2^k:ℝ)) ≤ 20*N*(Real.log N)^2 := by
    apply le_trans _ (low N K hn hk)
    apply sum_le_sum
    intro k _
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold offE
    apply sub_le_self
    unfold diagE win
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro a _
    split <;> positivity
  rw [←sum_range_add_sum_Ico (fun k => offE z0 N (2^k)/(2^k:ℝ)) hle] at hs
  linarith

theorem reduced (N K : ℕ) (hn : 2≤N) (hk : (2:ℝ)^K ≤ 2*Real.log N) (hle : K ≤ Nat.clog 2 N + 1) :
    |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z0 a*z0 b| ≤
     (∑ k ∈ Ico K (Nat.clog 2 N+1), offE z0 N (2^k)/(2^k:ℝ)) + 80*N*(Real.log N)^2 := by
  exact (bound z0 N _ (Nat.le_pow_clog (by decide) N)).trans (budget_all N K hn hk hle)

def coeff (N h a b : ℕ) : ℕ := min (N+1) (min a b+h) - max a b
theorem pair_off (z : ℕ → ℝ) (N h : ℕ) :
    offE z N h = ∑ a ∈ Icc 1 N, ∑ b ∈ (Icc 1 N).erase a, (coeff N h a b : ℝ) * (z a*z b) := by
  let S := Icc 1 N
  let f (i a : ℕ) := if a ≤ i ∧ i < a+h then z a else 0
  have g (i : ℕ) :
      win z N h i^2 - win (fun a => z a ^ 2) N h i =
      ∑ a ∈ S, ∑ b ∈ S.erase a, f i a * f i b := by
    have e : win (fun a => z a^2) N h i = ∑ a ∈ S, f i a * f i a := by
      apply sum_congr rfl
      intro a _
      unfold f; split <;> ring
    rw [e, show win z N h i = ∑ a ∈ S, f i a by rfl, sq,sum_mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro a ha
    exact (sum_erase_eq_sub (f := fun b => f i a * f i b) ha).symm
  unfold offE energy diagE
  rw [←sum_sub_distrib]
  simp_rw [g]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro b _
  have he : ((range (N+1)).filter (fun i => (a ≤ i ∧ i < a+h) ∧ (b ≤ i ∧ i < b+h))) =
      Ico (max a b) (min (N+1) (min a b+h)) := by
    ext i; simp only [mem_range,mem_filter,mem_Ico]; omega
  have hf (i : ℕ) (_hi : i∈range (N+1)) :
      f i a * f i b = if (a ≤ i ∧ i < a+h) ∧ (b ≤ i ∧ i < b+h) then z a*z b else 0 := by
    unfold f; split_ifs <;> first | omega | ring
  rw [sum_congr rfl hf,←sum_filter,he,sum_const,nsmul_eq_mul,Nat.card_Ico]
  rfl

def signedBudget (N K : ℕ) : ℝ :=
  ∑ k ∈ Ico K (Nat.clog 2 N + 1),
    (∑ a ∈ Icc 1 N, ∑ b ∈ (Icc 1 N).erase a,
      (coeff N (2^k) a b : ℝ) * (z0 a * z0 b))/(2^k:ℝ)

theorem final_reduction
    (hm : RiemannHypothesis → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∃ K : ℕ,
       (2:ℝ)^K ≤ 2*Real.log N ∧ K ≤ Nat.clog 2 N + 1 ∧
       signedBudget N K ≤ C*N*(Real.log N)^2) :
    let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1:ℝ)
    RiemannHypothesis → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N →
       |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a*z b| ≤ C*N*(Real.log N)^2 := by
  intro z rh
  obtain ⟨C,hc,hN⟩ := hm rh
  refine ⟨C+80,by positivity,?_⟩
  intro N hn
  obtain ⟨K,hk,hle,hb⟩ := hN N hn
  have h := reduced N K hn hk hle
  simp_rw [pair_off] at h
  unfold signedBudget at hb
  exact h.trans (by linarith)

def endpoint (z : ℕ → ℝ) (N h : ℕ) := ∑ a ∈ Icc 1 N, (min h (N+1-a) : ℕ) * z a
def test (z : ℕ → ℝ) (N h : ℕ) :=
  ∑ i ∈ range (N+1), if N-i<h then win z N h i else 0
theorem test_eval (z : ℕ → ℝ) (N h : ℕ) :
    test z N h = 2*endpoint z N h - endpoint z N (2*h) := by
  unfold test endpoint win
  rw [←sum_filter,sum_comm,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl ?_
  intro a ha
  rw [←sum_filter,filter_filter,sum_const,nsmul_eq_mul]
  have he : ((range (N+1)).filter fun i => N-i<h ∧ a ≤ i ∧ i < a+h) =
      ((range (N+1)).filter fun i => (a≤ i ∧ i < a+h) ∧ (0≤N-i ∧ N-i < 0+h) ∧ i+0≤N) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he,window_card]; simp only [Nat.sub_zero]; ring

lemma test_upper (z : ℕ → ℝ) (N h : ℕ) (x : ℝ) :
    2*x*test z N h ≤ energy z N h + h*x^2 := by
  let S := (range (N+1)).filter (fun i => N-i<h)
  have hs : S.card ≤ h := by
    have sub : S ⊆ Ico (N+1-h) (N+1) := by
      intro i hi
      obtain ⟨hu,hl⟩ := mem_filter.mp hi
      rw [mem_range] at hu
      exact mem_Ico.mpr ⟨by omega,hu⟩
    exact (card_le_card sub).trans (by rw [Nat.card_Ico]; omega)
  unfold test energy
  rw [←sum_filter,mul_sum]
  calc
    _ ≤ ∑ i ∈ S, (win z N h i^2 + x^2) :=
      sum_le_sum (fun i _ => by nlinarith [sq_nonneg (win z N h i-x)])
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _))

theorem pnt_bound (z : ℕ → ℝ) (N L : ℕ) (h : N ≤ 2^L) :
    (∑ a ∈ Icc 1 N, z a)^2 ≤ ((L:ℝ)+1) *
      ∑ k ∈ range (L+1), energy z N (2^k)/(2^k:ℝ) := by
  have tel (l : ℕ) : endpoint z N 1 =
      (∑ k ∈ range l, test z N (2^k)/(2*2^k:ℝ)) + endpoint z N (2^l)/(2^l:ℝ) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,add_assoc,ih]
      congr 1
      rw [test_eval,pow_succ',pow_succ']
      field_simp
      ring
  have he : endpoint z N 1 = ∑ a ∈ Icc 1 N, z a := by
    refine sum_congr rfl ?_
    intro a ha
    have hi := (mem_Icc.mp ha).2
    rw [show min 1 (N+1-a)=1 by omega]
    simp
  have ht : test z N (2^L) = endpoint z N (2^L) := by
    have eq : endpoint z N (2*2^L) = endpoint z N (2^L) := by
      refine sum_congr rfl ?_
      intro a ha
      have hi := (mem_Icc.mp ha).1
      rw [show min (2*2^L) (N+1-a) = min (2^L) (N+1-a) by omega]
    rw [test_eval,eq]
    ring
  have HH (x : ℝ) : 2*x*(∑ a ∈ Icc 1 N, z a) ≤
      (∑ k ∈ range (L+1), energy z N (2^k)/(2^k:ℝ)) + ((L:ℝ)+1)*x^2 := by
    have hl (k : ℕ) :
        2*x * (test z N (2^k)/(2^k:ℝ)) ≤ energy z N (2^k)/(2^k:ℝ) + x^2 := by
      rw [←mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ)<2^k),add_mul,div_mul_cancel₀ _ (by positivity)]
      have u := test_upper z N (2^k) x
      push_cast at u
      linarith
    rw [←he,tel L,←ht,mul_add,mul_sum,sum_range_succ (n:=L) (f:=fun k=>energy z N (2^k)/(2^k:ℝ))]
    have left : (∑ k ∈ range L, 2*x * (test z N (2^k)/(2*2^k:ℝ))) ≤
        ∑ k ∈ range L, (energy z N (2^k)/(2^k:ℝ) + x^2) := by
      apply sum_le_sum
      intro k _
      have ep : 0≤energy z N (2^k)/(2^k:ℝ) := div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
      rw [show test z N (2^k)/(2*2^k:ℝ) = test z N (2^k)/(2^k:ℝ)/2 by ring]
      nlinarith [hl k,sq_nonneg x]
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at left
    linarith [hl L]
  have q := HH ((∑ a ∈ Icc 1 N, z a)/((L:ℝ)+1))
  field_simp at q
  nlinarith

theorem pnt_obstruction (N : ℕ) (hn : 2 ≤ N) :
    (Chebyshev.psi N - N)^2 ≤ 6 * Real.log N *
      ∑ k ∈ range (Nat.clog 2 N+1), energy z0 N (2^k)/(2^k:ℝ) := by
  have he : Chebyshev.psi N - N = ∑ a ∈ Icc 1 N, z0 a := by
    unfold z0 Chebyshev.psi
    rw [Nat.floor_natCast,show Ioc 0 N = Icc 1 N by ext i; simp; omega,
      sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc]
    simp
  rw [he]
  apply (pnt_bound z0 N _ (Nat.le_pow_clog (by decide) N)).trans
  apply mul_le_mul_of_nonneg_right (layers N hn)
  exact sum_nonneg fun _ _ => div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)

theorem signed_obstruction (N K : ℕ) (hn : 2≤N) (hk : (2:ℝ)^K ≤ 2*Real.log N)
    (hle : K ≤ Nat.clog 2 N + 1) {C : ℝ} (h : signedBudget N K ≤ C*N*(Real.log N)^2) :
    (Chebyshev.psi N - N)^2 ≤ 6*(C+80)*N*(Real.log N)^3 := by
  have hb := budget_all N K hn hk hle
  simp_rw [pair_off] at hb
  unfold signedBudget at h
  have hp : 0 ≤ 6*Real.log N := by linarith [log_lower N hn]
  exact (pnt_obstruction N hn).trans ((mul_le_mul_of_nonneg_left hb hp).trans
    (by linarith [mul_le_mul_of_nonneg_left h hp]))
#print axioms final_reduction
#print axioms signed_obstruction
end
end BlueCenteredPhysical

