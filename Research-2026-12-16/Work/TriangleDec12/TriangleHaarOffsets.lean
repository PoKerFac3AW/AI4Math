import TriangleHaarIff
open Finset ArithmeticFunction
namespace TriangleSharp
noncomputable section

def tap (X h i d : ℕ) : ℝ :=
  if X < i then (if d < h then primeW 0 (i-d) else -primeW 0 (i-d)) else 0

lemma tap_sum (X h i : ℕ) (hh : 2*h ≤ X) :
    keepH X h i = ∑ d ∈ range (2*h), tap X h i d := by
  by_cases hi : X < i
  · rw [adjacent X h i hi hh,← sum_range_add_sum_Ico _ (show h ≤ 2*h by omega)]
    have a : (∑ d ∈ range h, tap X h i d) = ∑ p ∈ Ioc (i-h) i, primeW 0 p := by
      apply sum_bij (fun d _ => i-d)
      · intro d hd; simp only [mem_range,mem_Ioc] at *; omega
      · intro d hd e he eq; simp only [mem_range] at *; omega
      · intro p hp; refine ⟨i-p,?_,?_⟩ <;> simp only [mem_range,mem_Ioc] at * <;> omega
      · intro d hd; simp [tap,hi,mem_range.mp hd]
    have b : (∑ d ∈ Ico h (2*h), tap X h i d) = ∑ p ∈ Ioc (i-2*h) (i-h), -primeW 0 p := by
      apply sum_bij (fun d _ => i-d)
      · intro d hd; simp only [mem_Ico,mem_Ioc] at *; omega
      · intro d hd e he eq; simp only [mem_Ico] at *; omega
      · intro p hp; refine ⟨i-p,?_,?_⟩ <;> simp only [mem_Ico,mem_Ioc] at * <;> omega
      · intro d hd; simp [tap,hi,not_lt.mpr (mem_Ico.mp hd).1]
    rw [a,b,sum_neg_distrib,sub_eq_add_neg]
  · simp [tap,hi,keepH]

def active (X M : ℕ) := (range (M+1)).filter (fun i => X < i ∧ X < M-i)
def strip (X M d e : ℕ) (S : ℕ → Finset ℕ) :=
  (active X M).filter (fun i => i-d ∈ S (M-d-e))
def away (X M h : ℕ) (S : ℕ → Finset ℕ) :=
  ∑ d ∈ range (2*h), ∑ e ∈ range (2*h),
    ∑ i ∈ active X M \ strip X M d e S, tap X h i d * tap X h (M-i) e

lemma tap_bound (X h i d N : ℕ) (hi : X < i) (hd : d < X) (hn : i ≤ N) :
    |tap X h i d| ≤ Real.log N := by
  have v : vonMangoldt (i-d) ≤ Real.log N := vonMangoldt_le_log.trans (Real.log_le_log
    (by exact_mod_cast (show 0 < i-d by omega)) (by exact_mod_cast (show i-d ≤ N by omega)))
  have u : 0 ≤ vonMangoldt (i-d) := vonMangoldt_nonneg
  have l := u.trans v
  unfold tap primeW core
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma expand_kp (X M h : ℕ) (hh : 2*h ≤ X) :
    kp X M h = ∑ d ∈ range (2*h), ∑ e ∈ range (2*h),
      ∑ i ∈ active X M, tap X h i d * tap X h (M-i) e := by
  have a : kp X M h = ∑ i ∈ active X M, keepH X h i * keepH X h (M-i) := by
    unfold kp cv active
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold keepH
    split_ifs <;> first | ring1 | omega
  rw [a]
  simp_rw [tap_sum X h _ hh,sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma strip_card (X M d e : ℕ) (S : ℕ → Finset ℕ) (hd : d < X) :
    (strip X M d e S).card ≤ (S (M-d-e)).card := by
  apply card_le_card_of_injOn (fun i => i-d)
  · exact fun _ hi => (mem_filter.mp hi).2
  · intro a ha b hb eq
    have h1 := (mem_filter.mp (mem_filter.mp ha).1).2.1
    have h2 := (mem_filter.mp (mem_filter.mp hb).1).2.1
    change a-d=b-d at eq
    omega
end
end TriangleSharp
#print axioms TriangleSharp.expand_kp
#print axioms TriangleSharp.strip_card
