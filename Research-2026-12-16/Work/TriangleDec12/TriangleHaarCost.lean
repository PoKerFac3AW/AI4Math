import TriangleHaarEnergy
import TriangleCubicEnds
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

lemma cv_young (a b : ℕ → ℝ) (M : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    2*u*|cv a b M| ≤ power2 a M + u^2*power2 b M := by
  have rev : (∑ i ∈ range (M+1), b (M-i)^2) = power2 b M := by
    unfold power2
    apply sum_bij (fun i _ => M-i)
    · intro i hi; simp
    · intro i hi j hj hij; simp only [mem_range] at *; omega
    · intro i hi; refine ⟨M-i,?_,?_⟩ <;> simp only [mem_range] at * <;> omega
    · intros; rfl
  unfold cv
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ 2*u)).trans
  rw [← rev,power2,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul]
  nlinarith [sq_nonneg (|a i|-u*|b (M-i)|),sq_abs (a i),congrArg (fun x => u^2*x) (sq_abs (b (M-i)))]

def hcost (N X h : ℕ) (u : ℝ) :=
  4*energy raw N h + 8*u^2*(energy raw X h + energy (tailLoss 0) N h)

def kp (X M h : ℕ) := cv (keepH X h) (keepH X h) M

lemma kp_cost (N X M h : ℕ) (u : ℝ) (hu : 1 ≤ u) (hm : M ≤ N) :
    u*|hc raw M h - kp X M h| ≤ hcost N X h u := by
  let a := haar raw h
  let b := lostH X h
  have e : hc raw M h - kp X M h = 2*cv a b M - cv b b M := by
    have w : keepH X h = fun i => a i - b i := by funext; unfold b lostH a; ring
    unfold kp hc
    rw [w]
    change cv a a M - _ = _
    have v := cv_swap a b M
    unfold cv at *
    simp only [sub_mul,mul_sub,sum_sub_distrib]
    linarith
  have hp : 0 ≤ u := by linarith
  have r : |cv b b M| ≤ power2 b M := by
    have := cv_young b b M 1 (by norm_num)
    linarith
  have s : u*|cv b b M| ≤ u^2*power2 b M :=
    mul_le_mul (by nlinarith) r (abs_nonneg _) (sq_nonneg _)
  rw [e]
  have v := mul_le_mul_of_nonneg_left (abs_sub (2*cv a b M) (cv b b M)) hp
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at v
  have p : power2 a M ≤ 4*energy raw N h := (power_mono _ hm).trans (power_haar _ _ _)
  have q : power2 b M ≤ 4*energy raw X h + 4*energy (tailLoss 0) N h :=
    (power_mono _ hm).trans (lost_power _ _ _)
  unfold hcost
  linarith [cv_young a b M u hp,mul_le_mul_of_nonneg_left q (sq_nonneg u)]

def primeHBand (N X h : ℕ) :=
  (11*kp X N h + 8*kp X (N-h) h + 2*kp X (N-2*h) h)/(12*h)

lemma hband_cost (N X h : ℕ) (u : ℝ) (hu : 1 ≤ u) (hh : 0 < h) :
    u*|hband raw N h - primeHBand N X h| ≤ 2*hcost N X h u / h := by
  have hp : 0 < u := by linarith
  have b (M : ℕ) (hm : M ≤ N) := kp_cost N X M h u hu hm
  have c (M : ℕ) (hm : M ≤ N) : |u*(hc raw M h - kp X M h)| ≤ hcost N X h u := by
    rw [abs_mul,abs_of_pos hp]; exact b M hm
  have a := abs_le.mp (c N le_rfl)
  have d := abs_le.mp (c (N-h) (Nat.sub_le _ _))
  have e := abs_le.mp (c (N-2*h) (Nat.sub_le _ _))
  unfold hband primeHBand
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<12*h),← mul_div_assoc,
    ← abs_of_pos hp,← abs_mul,abs_of_pos hp]
  field_simp
  rw [abs_le]; constructor <;> linarith

end
end TriangleSharp
#print axioms TriangleSharp.hband_cost
