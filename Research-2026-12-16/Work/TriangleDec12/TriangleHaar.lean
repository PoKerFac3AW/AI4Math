import TriangleFixedMid
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def boxW (f : ℕ → ℝ) (h i : ℕ) := win f i h i
def haar (f : ℕ → ℝ) (h i : ℕ) := boxW f h i - boxW f h (i-h)
def cv (a b : ℕ → ℝ) (M : ℕ) := ∑ i ∈ range (M+1), a i * b (M-i)
def hc (f : ℕ → ℝ) (M h : ℕ) := cv (haar f h) (haar f h) M

lemma box_eq (f : ℕ → ℝ) (M h i : ℕ) (hi : i ≤ M) : win f M h i = boxW f h i := by
  symm
  unfold boxW win
  refine sum_subset (Icc_subset_Icc le_rfl hi) fun a ha hb => ?_
  simp only [mem_Icc] at ha hb
  exact ite_eq_right (by omega)

lemma cv_box (f : ℕ → ℝ) (M h : ℕ) : cv (boxW f h) (boxW f h) M = corr f M h := by
  unfold cv corr
  refine sum_congr rfl fun i hi => ?_
  rw [box_eq f M h i (Nat.le_of_lt_succ (mem_range.mp hi)),box_eq f M h _ (Nat.sub_le _ _)]

lemma cv_swap (a b : ℕ → ℝ) (M : ℕ) : cv a b M = cv b a M := by
  unfold cv
  apply sum_bij (fun i _ => M-i)
  · intro i hi; simp
  · intro i hi j hj hij; simp only [mem_range] at *; omega
  · intro i hi; refine ⟨M-i,?_,?_⟩ <;> simp only [mem_range] at * <;> omega
  · intro i hi
    have := mem_range.mp hi
    rw [show M-(M-i)=i by omega,mul_comm]

lemma cv_shift (a b : ℕ → ℝ) (M h : ℕ) (hb : b 0 = 0) :
    cv a (fun i => b (i-h)) M = cv a b (M-h) := by
  unfold cv
  symm
  calc
    _ = ∑ i ∈ range (M-h+1), a i * b (M-i-h) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show M-i-h=M-h-i by omega]
    _ = _ := by
      refine sum_subset (range_mono (by omega)) ?_
      intro i hi hn
      simp only [mem_range] at hn
      rw [show M-i-h=0 by omega,hb,mul_zero]

lemma hc_eq (f : ℕ → ℝ) (M h : ℕ) :
    hc f M h = corr f M h - 2*corr f (M-h) h + corr f (M-2*h) h := by
  let a := boxW f h
  let b := fun i => a (i-h)
  have z : a 0 = 0 := by simp [a,boxW,win]
  have e : hc f M h = cv a a M - cv a b M - cv b a M + cv b b M := by
    unfold hc cv haar b a
    simp only [sub_mul,mul_sub,sum_sub_distrib]; ring
  have r : cv b b M = cv a a (M-2*h) := by
    rw [show cv b b M = cv b a (M-h) from cv_shift b a M h z,cv_swap,
      show cv a b (M-h) = cv a a (M-h-h) from cv_shift a a _ h z,show M-h-h=M-2*h by omega]
  rw [e,r,cv_swap b a,show cv a b M = cv a a (M-h) from cv_shift _ _ _ _ z]
  unfold a
  simp only [cv_box]; ring

def cubic (N h : ℕ) :=
  (11*accum N - 18*accum (N-h) + 9*accum (N-2*h) - 2*accum (N-3*h))/(6*h)
def hband (f : ℕ → ℝ) (N h : ℕ) :=
  (11*hc f N h + 8*hc f (N-h) h + 2*hc f (N-2*h) h)/(12*h)

theorem cubic_double (N h : ℕ) :
    cubic N h = hband raw N h + cubic N (2*h) := by
  unfold cubic hband
  simp only [hc_eq,reflect,smooth_eq,Nat.sub_sub]
  push_cast
  by_cases e : h = 0
  · simp [e]
  field_simp
  ring_nf

theorem cubic_series (N L : ℕ) :
    cubic N 1 = (∑ k ∈ range L, hband raw N (2^k)) + cubic N (2^L) := by
  induction L with
  | zero => simp
  | succ k ih => rw [sum_range_succ,add_assoc,ih,pow_succ',← cubic_double]
end
end TriangleSharp
#print axioms TriangleSharp.cubic_series
