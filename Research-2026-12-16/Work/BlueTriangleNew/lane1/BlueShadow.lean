import BlueRoughTail
open Finset
open scoped ArithmeticFunction.Moebius
namespace TriangleSpectrum
noncomputable section

def radicalN (n : ℕ) := ∏ p ∈ n.primeFactors, p

lemma radical_pos (n : ℕ) (hn : 0 < n) : 0 < radicalN n :=
  Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd n) hn

lemma sf_dvd_radical {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (hs : Squarefree d) :
    d ∣ radicalN n := by
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hn.ne')

lemma radical_long (Q n : ℕ) (hQ : 0 < Q) (hn : 1 < n) :
    tailR Q n = ∑ d ∈ (radicalN n).divisors.filter (fun d => Q < d), selbergW Q d := by
  rw [exact_long_tail Q n hQ hn]
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨hm,hqd⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨dvd_trans (Nat.dvd_of_mem_divisors hm) (Nat.prod_primeFactors_dvd n),by omega⟩,hqd⟩
  · intro d hd hnot
    obtain ⟨hm,hqd⟩ := mem_filter.mp hd
    have hsf : ¬ Squarefree d := by
      intro h
      apply hnot
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨sf_dvd_radical (by omega) (Nat.dvd_of_mem_divisors hm) h,(radical_pos n (by omega)).ne'⟩,hqd⟩
    simp [selbergW, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

lemma mu_complement {R m : ℕ} (hR : Squarefree R) (hm : m ∣ R) :
    (μ (R/m):ℝ) = (μ R:ℝ) * (μ m:ℝ) := by
  have prod : R/m*m = R := Nat.div_mul_cancel hm
  have cp : (R/m).Coprime m := Nat.coprime_of_squarefree_mul (by rw [prod]; exact hR)
  have hsq := ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hR.squarefree_of_dvd hm)
  have e := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime cp
  rw [prod] at e
  have z : μ (R/m) = μ R * μ m := by
    rw [e,mul_assoc,← sq (μ m),hsq,mul_one]
  exact_mod_cast z

def dualR (Q R : ℕ) : ℝ :=
  ∑ m ∈ R.divisors.filter (fun m => Q*m < R),
    (μ m:ℝ) * Real.log ((R:ℝ)/(Q*m))

theorem shadow (Q n : ℕ) (hQ : 0 < Q) (hn : 1 < n) :
    tailR Q n = -(μ (radicalN n):ℝ) * dualR Q (radicalN n) := by
  let R := radicalN n
  have hR : 0 < R := radical_pos n (by omega)
  have hs : Squarefree R := Nat.squarefree_prod_primeFactors _
  rw [radical_long Q n hQ hn]
  change (∑ d ∈ R.divisors.filter (fun d => Q < d), selbergW Q d) = -(μ R:ℝ)*dualR Q R
  rw [sum_filter,← Nat.sum_div_divisors R (fun d => if Q < d then selbergW Q d else 0),
    dualR,sum_filter,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have dv := Nat.dvd_of_mem_divisors hm
  have hm0 := Nat.pos_of_mem_divisors hm
  have iff0 : Q < R/m ↔ Q*m < R := by
    conv_rhs => rhs; rw [← Nat.div_mul_cancel dv]
    exact (mul_lt_mul_iff_left₀ hm0).symm
  simp only [iff0]
  split
  · have hlog : Real.log ((Q:ℝ) / ↑(R/m:ℕ)) = -Real.log ((R:ℝ)/(Q*m)) := by
      rw [Nat.cast_div dv (by positivity : (m:ℝ) ≠ 0),← Real.log_inv]
      congr 1
      field_simp
    rw [selbergW,mu_complement hs dv,hlog]
    ring
  · simp

theorem tail_vanish_radical (Q n : ℕ) (hQ : 0 < Q) (hn : 1 < n) (h : radicalN n ≤ Q) :
    tailR Q n = 0 := by
  rw [radical_long Q n hQ hn]
  apply sum_eq_zero
  intro d hd
  have := (Nat.le_of_dvd (radical_pos n (by omega)) (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).trans h
  exact False.elim (not_lt.mpr this (mem_filter.mp hd).2)

theorem first_shell (Q n : ℕ) (hQ : 0 < Q) (hn : 1 < n)
    (low : Q < radicalN n) (high : radicalN n ≤ 2*Q) :
    tailR Q n = -(μ (radicalN n):ℝ) * Real.log ((radicalN n:ℝ)/Q) := by
  rw [shadow Q n hQ hn,dualR]
  have eq : ((radicalN n).divisors.filter (fun m => Q*m < radicalN n)) = {1} := by
    ext m
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hm,e⟩
      have := Nat.pos_of_mem_divisors hm
      by_contra h
      have hh := Nat.mul_le_mul_left Q (show 2 ≤ m by omega)
      nlinarith
    · rintro rfl
      exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _,(radical_pos n (by omega)).ne'⟩,by simpa using low⟩
  rw [eq,sum_singleton]
  simp

end
end TriangleSpectrum
#print axioms TriangleSpectrum.shadow
#print axioms TriangleSpectrum.tail_vanish_radical
#print axioms TriangleSpectrum.first_shell
