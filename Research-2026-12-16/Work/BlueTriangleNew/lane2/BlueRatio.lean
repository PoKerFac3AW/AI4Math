import BlueCore
open Finset TriangleSharp BlueCenteredPhysical ArithmeticFunction
namespace TriangleSpectrum
noncomputable section

def primeRatio (N n : ℕ) := Real.log ((N:ℝ)/n)/Real.log n

def shellΛ (N n : ℕ) : ℝ :=
  if N/2 < n then primeRatio N n * vonMangoldt n else 0

lemma primeRatio_spec (N n : ℕ) (hn : 16 ≤ N) (lo : N/2 < n) (hi : n ≤ N) :
    0 ≤ primeRatio N n ∧ primeRatio N n ≤ 1 ∧
      primeRatio N n * Real.log n ≤ 1 ∧ primeRatio N n * Real.log N ≤ 2 := by
  have np : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have nn : (0:ℝ) < n := by linarith
  have lg := Real.log_pos np
  have nr : (1:ℝ) ≤ N/n := (one_le_div nn).mpr (Nat.cast_le.mpr hi)
  have rr : (N:ℝ)/n ≤ 2 := (div_le_iff₀ nn).mpr (by exact_mod_cast (show N ≤ 2*n by omega))
  have lv := Real.log_nonneg nr
  have lu : Real.log ((N:ℝ)/n) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < (N:ℝ)/n)]
  have le : Real.log ((N:ℝ)/n) ≤ Real.log n :=
    Real.log_le_log (by linarith) (rr.trans (by exact_mod_cast (show 2 ≤ n by omega)))
  have h : 0 ≤ primeRatio N n := div_nonneg lv lg.le
  have w : primeRatio N n * Real.log n = Real.log ((N:ℝ)/n) :=
    div_mul_cancel₀ _ lg.ne'
  have t : primeRatio N n ≤ 1 := (div_le_iff₀ lg).mpr (by simpa)
  refine ⟨h,t,w.le.trans lu,?_⟩
  rw [Real.log_div (by positivity) nn.ne'] at le
  linarith [mul_le_mul_of_nonneg_left le h]

lemma shell_single (N n : ℕ) (hn : 16 ≤ N) (hi : n ≤ N) : |shellΛ N n| ≤ 1 := by
  unfold shellΛ
  split
  · rename_i lo
    obtain ⟨a,b,c,d⟩ := primeRatio_spec N n hn lo hi
    rw [abs_of_nonneg (mul_nonneg a vonMangoldt_nonneg)]
    exact (mul_le_mul_of_nonneg_left vonMangoldt_le_log a).trans c
  · norm_num

lemma log_inc (N h i j : ℕ) (hn : 16 ≤ N) (lo : N/2 < j)
    (ji : j ≤ i) (hi : i ≤ N) (hj : i ≤ j+2*h) :
    |shellΛ N j - primeRatio N i * vonMangoldt j| ≤ 8*h/(N:ℝ) := by
  obtain ⟨a,b,c,d⟩ := primeRatio_spec N i hn (by omega) hi
  have hp : (0:ℝ) < N := by positivity
  have ip : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have jp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have lj : 0 < Real.log j := Real.log_pos (by exact_mod_cast (show 1 < j by omega))
  have li : 0 < Real.log i := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
  have eq (k : ℕ) (kp : (0:ℝ) < k) (lk : 0 < Real.log k) :
      primeRatio N k * Real.log k = Real.log N - Real.log k := by
    rw [primeRatio,div_mul_cancel₀ _ lk.ne',Real.log_div hp.ne' kp.ne']
  have u : (primeRatio N j - primeRatio N i) * Real.log j =
      (1+primeRatio N i) * (Real.log i - Real.log j) := by
    linarith [eq i ip li,eq j jp lj]
  have l : 0 ≤ Real.log i - Real.log j := sub_nonneg.mpr (Real.log_le_log jp (Nat.cast_le.mpr ji))
  have v : 0 ≤ primeRatio N j - primeRatio N i :=
    nonneg_of_mul_nonneg_left (show 0 ≤ _ by rw [u];positivity) lj
  rw [shellΛ,ite_eq_left lo,← sub_mul,abs_of_nonneg (mul_nonneg v vonMangoldt_nonneg)]
  apply (mul_le_mul_of_nonneg_left vonMangoldt_le_log v).trans
  rw [u]
  apply (mul_le_mul_of_nonneg_right (by linarith : 1+primeRatio N i ≤ 2) l).trans
  have x := Real.log_le_sub_one_of_pos (div_pos ip jp)
  rw [Real.log_div ip.ne' jp.ne'] at x
  apply (mul_le_mul_of_nonneg_left x (by norm_num : (0:ℝ)≤2)).trans
  have z : (i:ℝ) ≤ j+2*h := by exact_mod_cast hj
  have y : (N:ℝ) ≤ 2*j := by exact_mod_cast (show N ≤ 2*j by omega)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right z hp.le, mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (α:=ℝ) h)]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.log_inc
