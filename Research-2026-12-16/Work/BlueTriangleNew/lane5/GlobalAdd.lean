import LocalAdd
import BlueCramer
open Finset
namespace BlueGrid
noncomputable section
def R (i : ℕ) : ℝ := Chebyshev.psi i - (i:ℝ)
lemma D_eq (i h : ℕ) : D i h = (R (i+h)-R i)^2 := by
  unfold D R
  rw [Nat.cast_add]
  ring

lemma cramer_D {C : ℝ} (cr : ∀ m : ℕ, (∑ i ∈ range m, (R i)^2) ≤ C*m^2)
    (M h : ℕ) (hm : h ≤ M) : (∑ i ∈ range M, D i h) ≤ 10*C*M^2 := by
  have a : (∑ i ∈ range M, (R (i+h))^2) ≤ C*(↑(2*M:ℕ):ℝ)^2 := by
    have z := sum_le_sum_of_subset_of_nonneg (f:=fun i => (R i)^2)
      (range_mono (by omega : h+M ≤ 2*M)) (fun _ _ _ => sq_nonneg _)
    rw [sum_range_add] at z
    simpa only [Nat.add_comm h] using
      (le_trans (le_add_of_nonneg_left (sum_nonneg fun i (_ : i ∈ range h) => sq_nonneg (R i))) (z.trans (cr _)))
  push_cast at a
  calc
    _ ≤ ∑ i ∈ range M, (2*(R (i+h))^2+2*(R i)^2) := by
      refine sum_le_sum fun i _ => ?_
      rw [D_eq]
      nlinarith [sq_nonneg (R (i+h)+R i)]
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      linarith [cr M]

theorem RH_all_D (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ M h : ℕ, 0 < h → h ≤ M →
      (∑ i ∈ range M, D i h) ≤ K*M*h*(1+Real.log ((M:ℝ)/h))^2 := by
  obtain ⟨C,hc,cr⟩ := GoldbachShortInterval.RH_discrete_cramer rh
  let K : ℝ := 30000000000000000000*C+244000000000
  have kp : 0 < K := by unfold K; positivity
  refine ⟨K,kp,?_⟩
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro h hh hm
    let m := (M+1)/2
    have hv : 0 < (h:ℝ) := by positivity
    have lp := Real.log_nonneg ((one_le_div hv).mpr (by exact_mod_cast hm : (h:ℝ) ≤ M))
    by_cases big : 1100000000000000000 ≤ m ∧ 100000000000000*h ≤ m
    · have mlt : m < M := by omega
      have hle : h ≤ m := by omega
      have ll := Real.log_nonneg ((one_le_div hv).mpr (by exact_mod_cast hle : (h:ℝ) ≤ m))
      have le : Real.log ((m:ℝ)/h) ≤ Real.log ((M:ℝ)/h) := by
        have mp : 0 < m := by omega
        exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast mlt.le) hv.le)
      have e : (K+122000000000)*m ≤ K*M := by
        have u : 3*(m:ℝ) ≤ 2*M := by exact_mod_cast (show 3*m ≤ 2*M by omega)
        have w : 244000000000 ≤ K := by unfold K; linarith
        linarith [mul_le_mul_of_nonneg_left u kp.le, mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) m)]
      rw [←sum_range_add_sum_Ico _ mlt.le]
      have sub : (∑ i ∈ Ico m M, D i h) ≤ ∑ i ∈ Ico m (2*m), D i h :=
        sum_le_sum_of_subset_of_nonneg (by intro i hi; simp only [mem_Ico] at *; omega)
          (fun _ _ _ => sq_nonneg _)
      apply (add_le_add (ih m mlt h hh hle) (sub.trans (RH_add_local rh m h big.1 hh big.2))).trans
      rw [←add_mul,←add_mul,←add_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right e hv.le)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _) (by positivity)
    · have bound : (M:ℝ) ≤ 3000000000000000000*h := by
        exact_mod_cast (show M ≤ 3000000000000000000*h by omega)
      apply (cramer_D cr M h hm).trans
      apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ K*M*h)
        (one_le_pow₀ (by linarith : 1 ≤ 1+Real.log ((M:ℝ)/h)) (n:=2)))
      unfold K
      linarith [mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ C*M), mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) hv.le]
end
end BlueGrid
#print axioms BlueGrid.RH_all_D

