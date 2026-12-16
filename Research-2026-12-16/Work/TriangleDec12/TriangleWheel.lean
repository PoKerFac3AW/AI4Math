import BlueCut
import Mathlib.Data.Nat.Totient
open Finset ArithmeticFunction
noncomputable section
namespace BlueCut

def cost (N q w : ℕ) : ℝ :=
  w * (Real.log q + 1) + ((q.totient * (w / q + 1) : ℕ) : ℝ) * Real.log N

theorem wheel_row (N q w k : ℕ) (hq : 0 < q) (hN : 2 ≤ N)
    (s : Finset ℕ) (hs : s ⊆ Ico k (k+w)) (hn : s ⊆ Icc 1 N) :
    ∑ n ∈ s, |z n| ≤ cost N q w := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq)
  have hL := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have hc : (s.filter q.Coprime).card ≤ q.totient * (w/q+1) :=
    (card_le_card (filter_subset_filter _ hs)).trans (Nat.Ico_filter_coprime_le k w hq.ne')
  have hw : s.card ≤ w := by simpa using card_le_card hs
  calc
    _ ≤ ∑ n ∈ s, (Real.log q + 1 + if q.Coprime n then Real.log N else 0) := by
      refine sum_le_sum fun n h => ?_
      obtain ⟨hn1,hn2⟩ := mem_Icc.mp (hn h)
      have hv : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
      unfold z
      split_ifs with hp
      · have hb : vonMangoldt n ≤ Real.log N := vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hn2))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hg := Nat.gcd_pos_of_pos_left n hq
        change Nat.gcd q n ≠ 1 at hp
        have hm := (Nat.minFac_le_of_dvd (by omega : 2 ≤ Nat.gcd q n)
          (Nat.gcd_dvd_right q n)).trans (Nat.le_of_dvd hq (Nat.gcd_dvd_left q n))
        have hb : vonMangoldt n ≤ Real.log q := by
          rw [vonMangoldt_apply]
          split
          · exact Real.log_le_log (by exact_mod_cast Nat.minFac_pos n) (by exact_mod_cast hm)
          · exact hl
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (by positivity))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hL)

theorem wheel_strip (N q w i : ℕ) (hq : 0 < q) (hN : 2 ≤ N) (hi : i ≤ w) :
    |tri N - tri (N-i)| ≤ 8 * (N:ℝ) * cost N q w := by
  have hn : (0:ℝ) ≤ N := by positivity
  have hp := Chebyshev.psi_le_const_mul_self hn
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at hp
  have hv : ∑ a ∈ Icc 1 N, vonMangoldt a ≤ 7 * (N:ℝ) := by
    apply le_trans _ (le_trans hp _)
    · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
        (fun _ _ _ => vonMangoldt_nonneg)
    · exact mul_le_mul_of_nonneg_right
        (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]) hn
  have hz : ∑ a ∈ Icc 1 N, |z a| ≤ 8 * (N:ℝ) := by
    calc
      _ ≤ ∑ a ∈ Icc 1 N, (vonMangoldt a + 1) := by
        refine sum_le_sum fun a _ => ?_
        unfold z
        have h : 0 ≤ vonMangoldt a := vonMangoldt_nonneg
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ ≤ _ := by simp only [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
                    nsmul_eq_mul]; linarith
  rw [box N N le_rfl, box (N-i) N (by omega), ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hz (show 0 ≤ cost N q w by
    unfold cost
    have := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq)
    have := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
    positivity))
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  let s := (Icc 1 N).filter (fun b => N-i < a+b ∧ a+b ≤ N)
  have hs : s ⊆ Ico (N-i-a+1) (N-i-a+1+w) := by
    intro b hb
    simp only [s, mem_filter, mem_Icc, mem_Ico] at *
    omega
  rw [← sum_sub_distrib]
  have he : (∑ b ∈ Icc 1 N, ((if a+b ≤ N then z a*z b else 0) -
      (if a+b ≤ N-i then z a*z b else 0))) = z a * ∑ b ∈ s, z b := by
    unfold s
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    split_ifs <;> first | omega | ring
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (wheel_row N q w _ hq hN s hs (filter_subset _ _))) (abs_nonneg _)

def smooth (N w : ℕ) : ℝ := (riesz (N+1) - riesz (N+1-w)) / (w:ℝ)

theorem wheel_cut (N q w : ℕ) (hq : 0 < q) (hN : 2 ≤ N) (hw : 0 < w)
    (hwN : w ≤ N+1) : |tri N - smooth N w| ≤ 8 * (N:ℝ) * cost N q w := by
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  have ht := sum_range_sub' (fun i => riesz (N+1-i)) w
  simp only [Nat.sub_zero] at ht
  have hs : riesz (N+1) - riesz (N+1-w) = ∑ i ∈ range w, tri (N-i) := by
    rw [← ht]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show N+1-i=N-i+1 by omega, show N+1-(i+1)=N-i by omega]
    unfold riesz
    rw [sum_range_succ, add_sub_cancel_left]
  have he : (tri N - smooth N w) * (w:ℝ) = ∑ i ∈ range w, (tri N - tri (N-i)) := by
    unfold smooth
    rw [sub_mul, div_mul_cancel₀ _ hp.ne', hs, sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul, mul_comm (tri N)]
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp, ← abs_mul, he, abs_of_pos hp]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range w, 8 * (N:ℝ) * cost N q w :=
      sum_le_sum fun i hi => wheel_strip N q w i hq hN (mem_range.mp hi).le
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem wheel_transfer (q w : ℕ → ℕ) (B : ℝ) (hb : 0 ≤ B)
    (params : ∀ N : ℕ, 2 ≤ N → 0 < q N ∧ 0 < w N ∧ w N ≤ N+1 ∧
      cost N (q N) (w N) ≤ B * (Real.log N)^2)
    (input : RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |smooth N (w N)| ≤ C * (N:ℝ) * (Real.log N)^2) :
    let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ)
    RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b| ≤ C*(N:ℝ)*(Real.log N)^2 := by
  intro _ rh
  obtain ⟨C,hC,hc⟩ := input rh
  refine ⟨C+8*B, by positivity, fun N hN => ?_⟩
  change |tri N| ≤ _
  obtain ⟨hq,hw,hwN,hcost⟩ := params N hN
  have he := (wheel_cut N (q N) (w N) hq hN hw hwN).trans
    (mul_le_mul_of_nonneg_left hcost (by positivity))
  have hs := abs_sub_le (tri N) (smooth N (w N)) 0
  rw [sub_zero, sub_zero] at hs
  linarith [hc N hN]

def wheelWidth (N q : ℕ) := min (N+1) (q * (⌊Real.log N⌋₊ / q.totient))

theorem wheel_choice (N q : ℕ) (hq : 0 < q) (h : (q:ℝ)^2 ≤ Real.log N) :
    0 < wheelWidth N q ∧ wheelWidth N q ≤ N+1 ∧
    cost N q (wheelWidth N q) ≤ 3 * (Real.log N)^2 := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hL : (q:ℝ) ≤ Real.log N := by nlinarith
  have ht := Nat.totient_le q
  have htf := ht.trans (Nat.le_floor hL)
  have hp := Nat.totient_pos.mpr hq
  have hw : 0 < wheelWidth N q := lt_min (Nat.succ_pos _)
    (Nat.mul_pos hq (Nat.div_pos htf hp))
  refine ⟨hw, min_le_left _ _, ?_⟩
  let m := ⌊Real.log N⌋₊ / q.totient
  have hwm : wheelWidth N q ≤ q*m := min_le_right _ _
  have hd : wheelWidth N q / q ≤ m := by
    have hdiv : wheelWidth N q / q ≤ q*m / q := Nat.div_le_div_right hwm
    rwa [Nat.mul_div_cancel_left _ hq] at hdiv
  have hc : q.totient * (wheelWidth N q / q + 1) ≤ ⌊Real.log N⌋₊ + ⌊Real.log N⌋₊ := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add ((Nat.mul_le_mul_left _ hd).trans (Nat.mul_div_le _ _)) htf
  have h0 : 0 ≤ Real.log N := by linarith
  have hf := Nat.floor_le h0
  have hcr : ((q.totient * (wheelWidth N q / q + 1) : ℕ):ℝ) ≤ Real.log N + Real.log N :=
    le_trans (by exact_mod_cast hc : _ ≤ (⌊Real.log N⌋₊:ℝ) + (⌊Real.log N⌋₊:ℝ))
      (add_le_add hf hf)
  have hwr : (wheelWidth N q : ℝ) ≤ q * Real.log N := by
    have h' := hwm.trans (Nat.mul_le_mul_left q (Nat.div_le_self ⌊Real.log N⌋₊ q.totient))
    exact (show (wheelWidth N q:ℝ) ≤ (q:ℝ) * (⌊Real.log N⌋₊:ℝ) by exact_mod_cast h').trans
      (mul_le_mul_of_nonneg_left hf (by positivity))
  have hl : Real.log q + 1 ≤ (q:ℝ) := by linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < q)]
  unfold cost
  calc
    _ ≤ (q * Real.log N) * q + (Real.log N + Real.log N) * Real.log N := by
      exact add_le_add (mul_le_mul hwr hl (by have := Real.log_nonneg hq1; positivity) (by positivity))
        (mul_le_mul_of_nonneg_right hcr h0)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h h0]

theorem wheel_explicit (N q : ℕ) (hN : 2 ≤ N) (hq : 0 < q) (h : (q:ℝ)^2 ≤ Real.log N) :
    |tri N - smooth N (wheelWidth N q)| ≤ 24 * (N:ℝ) * (Real.log N)^2 := by
  obtain ⟨hw,hwN,hc⟩ := wheel_choice N q hq h
  exact (wheel_cut N q _ hq hN hw hwN).trans
    ((mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 8 * (N:ℝ))).trans_eq (by ring))

end BlueCut
#print axioms BlueCut.wheel_explicit
#print axioms BlueCut.wheel_choice
#print axioms BlueCut.wheel_cut
#print axioms BlueCut.wheel_transfer
#print axioms BlueCut.wheel_row
#print axioms BlueCut.wheel_strip
