import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Finset ArithmeticFunction
noncomputable section
namespace BlueCut

def z (n : ℕ) : ℝ := vonMangoldt n - 1

def tri (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b

def riesz (N : ℕ) : ℝ := ∑ j ∈ range N, tri j

def width (N : ℕ) : ℕ := ⌊Real.log (N:ℝ)⌋₊ + 1

def avg (N : ℕ) : ℝ :=
  (riesz (N+1) - riesz (N+1-width N)) / (width N:ℝ)

theorem diag (n : ℕ) :
    tri (n+1) = tri n + ∑ a ∈ Icc 1 n, z a * z (n+1-a) := by
  unfold tri
  rw [sum_Icc_succ_top (show 1 ≤ n+1 by omega)]
  simp only [Nat.sub_self, Icc_eq_empty_of_lt (show 0 < (1:ℕ) by decide), sum_empty, add_zero]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨_,ha⟩ := mem_Icc.mp ha
  rw [show n+1-a=n-a+1 by omega, sum_Icc_succ_top (show 1 ≤ n-a+1 by omega)]

theorem log_lower (N : ℕ) (h : 2 ≤ N) : (1/2:ℝ) ≤ Real.log N := by
  have hh : (2:ℝ) ≤ N := by exact_mod_cast h
  have t := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at t
  exact le_trans (by linarith : (1/2:ℝ) ≤ Real.log 2)
    (Real.log_le_log (by norm_num) hh)

theorem energy (N : ℕ) (h : 2 ≤ N) :
    ∑ a ∈ Icc 1 N, (z a)^2 ≤ 9 * (N:ℝ) * Real.log N := by
  have hlog := log_lower N h
  have hN : (0:ℝ) ≤ N := by positivity
  have hpsi := Chebyshev.psi_le_const_mul_self hN
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at hpsi
  have hv : ∑ a ∈ Icc 1 N, vonMangoldt a ≤ 7 * (N:ℝ) := by
    apply le_trans _ (le_trans hpsi _)
    · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
        (fun _ _ _ => vonMangoldt_nonneg)
    · exact mul_le_mul_of_nonneg_right
        (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]) hN
  calc
    _ ≤ ∑ a ∈ Icc 1 N, (Real.log N * vonMangoldt a + 1) := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨ha,ha'⟩ := mem_Icc.mp ha
      have v : vonMangoldt a ≤ Real.log N :=
        vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast ha'))
      have p : 0 ≤ vonMangoldt a := vonMangoldt_nonneg
      unfold z
      nlinarith [mul_le_mul_of_nonneg_right v p]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ Real.log N by linarith)]

theorem one_step (N n : ℕ) (h : 2 ≤ N) (hn : n ≤ N) :
    |tri (n+1) - tri n| ≤ 9 * (N:ℝ) * Real.log N := by
  rw [diag, add_sub_cancel_left]
  have rev : ∑ a ∈ Icc 1 n, z (n+1-a)^2 = ∑ a ∈ Icc 1 n, z a^2 := by
    apply sum_bij (fun a _ => n+1-a)
    · intro a ha; simp only [mem_Icc] at *; omega
    · intro a ha b hb hab; simp only [mem_Icc] at *; omega
    · intro b hb; refine ⟨n+1-b, ?_, ?_⟩ <;> simp only [mem_Icc] at * <;> omega
    · intros; rfl
  have en : ∑ a ∈ Icc 1 n, z a^2 ≤ 9 * (N:ℝ) * Real.log N :=
    le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hn)
      (fun _ _ _ => sq_nonneg _)) (energy N h)
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ a ∈ Icc 1 n, ((z a)^2 + z (n+1-a)^2) / 2 := by
      refine sum_le_sum fun a _ => ?_
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (z a + z (n+1-a))],
        by nlinarith [sq_nonneg (z a - z (n+1-a))]⟩
    _ ≤ _ := by rw [← sum_div, sum_add_distrib, rev]; linarith

theorem near (N i : ℕ) (h : 2 ≤ N) (hi : i ≤ N) :
    |tri N - tri (N-i)| ≤ i * (9 * (N:ℝ) * Real.log N) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs := one_step N (N-(i+1)) h (by omega)
    rw [show N-(i+1)+1=N-i by omega] at hs
    have ht := abs_sub_le (tri N) (tri (N-i)) (tri (N-(i+1)))
    push_cast
    linarith [ih (by omega)]

theorem avg_sum (N : ℕ) (h : 2 ≤ N) :
    riesz (N+1) - riesz (N+1-width N) = ∑ i ∈ range (width N), tri (N-i) := by
  have hw : width N ≤ N+1 := Nat.succ_le_succ <|
    Nat.floor_le_of_le (by linarith [Real.log_le_sub_one_of_pos (show 0 < (N:ℝ) by exact_mod_cast (show 0 < N by omega))])
  have ht := sum_range_sub' (fun i => riesz (N+1-i)) (width N)
  simp only [Nat.sub_zero] at ht
  rw [← ht]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show N+1-i=N-i+1 by omega, show N+1-(i+1)=N-i by omega]
  unfold riesz
  rw [sum_range_succ, add_sub_cancel_left]

theorem cutoff (N : ℕ) (h : 2 ≤ N) :
    |tri N - avg N| ≤ 9 * (N:ℝ) * (Real.log N)^2 := by
  have hp : (0:ℝ) < width N := by exact_mod_cast (show 0 < width N by unfold width; omega)
  have hlog : 0 ≤ Real.log N := by linarith [log_lower N h]
  have he : (tri N - avg N) * (width N:ℝ) =
      ∑ i ∈ range (width N), (tri N - tri (N-i)) := by
    unfold avg
    rw [sub_mul, div_mul_cancel₀ _ hp.ne', avg_sum N h, sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul, mul_comm (tri N)]
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp, ← abs_mul, he, abs_of_pos hp]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _i ∈ range (width N), 9 * (N:ℝ) * (Real.log N)^2 := by
      refine sum_le_sum fun i hi => ?_
      have hik : i ≤ ⌊Real.log N⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hir : (i:ℝ) ≤ Real.log N :=
        (show (i:ℝ) ≤ (⌊Real.log N⌋₊:ℝ) by exact_mod_cast hik).trans (Nat.floor_le hlog)
      have hiN : i ≤ N := by
        exact_mod_cast (show (i:ℝ) ≤ N by linarith [Real.log_le_sub_one_of_pos (show 0 < (N:ℝ) by exact_mod_cast (show 0 < N by omega))])
      refine (near N i h hiN).trans ?_
      exact (mul_le_mul_of_nonneg_right hir (by positivity : 0 ≤ 9 * (N:ℝ) * Real.log N)).trans
        (by right; ring)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem box (X N : ℕ) (hx : X ≤ N) :
    tri X = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a+b ≤ X then z a*z b else 0 := by
  have ext : tri X = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (X-a), z a*z b := by
    unfold tri
    refine sum_subset (Icc_subset_Icc le_rfl hx) ?_
    intro a ha ha'
    simp only [mem_Icc] at ha ha'
    rw [show X-a=0 by omega, Icc_eq_empty_of_lt (by decide : 0 < (1:ℕ)), sum_empty]
  rw [ext]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter]
  have sets : (Icc 1 N).filter (fun b => a+b ≤ X) = Icc 1 (X-a) := by
    ext b
    simp only [mem_filter, mem_Icc]
    omega
  rw [sets]

theorem weighted (N X : ℕ) (hx : X ≤ N) :
    riesz X = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ((X-(a+b):ℕ):ℝ)*(z a * z b) := by
  induction X with
  | zero => simp [riesz]
  | succ X ih =>
    rw [show riesz (X+1) = riesz X + tri X by unfold riesz; rw [sum_range_succ],
        ih (by omega), box X N (by omega), ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases hab : a + b ≤ X
    · rw [ite_eq_left hab, show X+1-(a+b)=X-(a+b)+1 by omega]
      push_cast
      ring
    · rw [ite_eq_right hab, show X+1-(a+b)=0 by omega, show X-(a+b)=0 by omega]
      simp

theorem transfer
    (input : RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |avg N| ≤ C * (N:ℝ) * (Real.log N)^2) :
    let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ)
    RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), z a * z b| ≤
        C*(N : ℝ)*(Real.log (N : ℝ))^2 := by
  intro _ rh
  obtain ⟨C, hC, hc⟩ := input rh
  refine ⟨C+9, by positivity, fun N hN => ?_⟩
  change |tri N| ≤ _
  have hs := abs_sub_le (tri N) (avg N) 0
  rw [sub_zero, sub_zero] at hs
  linarith [hc N hN, cutoff N hN]

end BlueCut
#print axioms BlueCut.cutoff
#print axioms BlueCut.weighted
#print axioms BlueCut.transfer

