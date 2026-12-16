import BlueApexRH
open Finset TriangleSharp BlueCenteredPhysical ArithmeticFunction
namespace TriangleSpectrum
noncomputable section

def ramp (N i : ℕ) := min 1 (max 0 (4*(i:ℝ)/N - 2))
def rampΛ (N i : ℕ) := ramp N i * shellΛ N i
def slope (N i : ℕ) := ramp N i * primeRatio N i

lemma ramp_ok (N i : ℕ) : 0 ≤ ramp N i ∧ ramp N i ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma ramp_top (N i : ℕ) (hn : 0 < N) (ht : 3*N ≤ 4*i) : ramp N i = 1 := by
  unfold ramp
  rw [min_eq_left]
  apply le_trans _ (le_max_right _ _)
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
  linarith [show 3*(N:ℝ) ≤ 4*i by exact_mod_cast ht]

lemma ramp_bottom (N i : ℕ) (hn : 0 < N) (ht : i ≤ N/2) : ramp N i = 0 := by
  have a : 4*(i:ℝ)/N - 2 ≤ 0 := by
    rw [sub_nonpos,div_le_iff₀ (by positivity)]
    exact_mod_cast (show 4*i ≤ 2*N by omega)
  simp [ramp,a]

lemma ramp_gap (N h i j : ℕ) (hn : 16 ≤ N) (ji : j ≤ i) (hj : i ≤ j+2*h) :
    |ramp N i - ramp N j| ≤ 8*h/(N:ℝ) := by
  have v : 4*(j:ℝ)/N - 2 ≤ 4*(i:ℝ)/N - 2 := by gcongr
  have w : 4*(i:ℝ)/N - 2 - (4*(j:ℝ)/N - 2) ≤ 8*h/(N:ℝ) := by
    field_simp
    linarith [show (i:ℝ) ≤ j+2*h by exact_mod_cast hj]
  have s : 0 ≤ 8*h/(N:ℝ) := by positivity
  unfold ramp
  rw [abs_le]
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith

lemma ramp_err (N h i j : ℕ) (hn : 16 ≤ N) (lo : N/2 < i)
    (ji : j ≤ i) (hi : i ≤ N) (hj : i ≤ j+2*h) :
    |rampΛ N j - slope N i * vonMangoldt j| ≤ 16*h/(N:ℝ) := by
  have w := ramp_gap N h i j hn ji hj
  have nr : 0 ≤ 8*h/(N:ℝ) := by positivity
  by_cases t : N/2 < j
  · have u := log_inc N h i j hn t ji hi hj
    have a := shell_single N j hn (ji.trans hi)
    have b := ramp_ok N i
    rw [rampΛ,slope,show ramp N j * shellΛ N j - ramp N i * primeRatio N i * vonMangoldt j =
      ramp N i*(shellΛ N j - primeRatio N i * vonMangoldt j) -
      (ramp N i-ramp N j)*shellΛ N j by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg b.1]
    apply (add_le_add (mul_le_mul b.2 u (abs_nonneg _) zero_le_one)
      (mul_le_mul w a (abs_nonneg _) nr)).trans
    exact le_of_eq (by ring)
  · have v := ramp_bottom N j (by omega) (by omega)
    rw [v,sub_zero,abs_of_nonneg (ramp_ok N i).1] at w
    obtain ⟨a,_,b,_⟩ := primeRatio_spec N i hn lo hi
    have q : primeRatio N i * vonMangoldt j ≤ 1 := by
      by_cases z : j=0
      · simp [z]
      exact (mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans
        (Real.log_le_log (by positivity) (Nat.cast_le.mpr ji))) a).trans b
    rw [rampΛ,v,zero_mul,zero_sub,abs_neg,slope,mul_assoc,
      abs_of_nonneg (mul_nonneg (ramp_ok N i).1 (mul_nonneg a vonMangoldt_nonneg))]
    apply (mul_le_mul w q (mul_nonneg a vonMangoldt_nonneg) nr).trans
    rw [mul_one]
    gcongr;norm_num

lemma ramp_normal (N h i : ℕ) (hn : 16 ≤ N)
    (hi : N/2 < i) (h2 : 2*h ≤ i) (hiN : i ≤ N) :
    |haar (rampΛ N) h i - slope N i * haar raw h i| ≤ 32*(h:ℝ)^2/N := by
  rw [haar_offsets' _ _ _ (by omega),haar_offsets' _ _ _ (by omega),mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ range h, (32:ℝ)*h/N := by
      refine sum_le_sum fun d hd => ?_
      have := mem_range.mp hd
      have a := abs_le.mp (ramp_err N h i (i-d) hn (by omega) (by omega) hiN (by omega))
      have b := abs_le.mp (ramp_err N h i (i-h-d) hn (by omega) (by omega) hiN (by omega))
      unfold raw
      simp only [div_eq_mul_inv] at a b ⊢
      rw [abs_le]; constructor <;> linarith
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc]
      exact le_of_eq (by ring)


end
end TriangleSpectrum
#print axioms TriangleSpectrum.ramp_normal
