import TriangleMean
open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

def wbox (w f : ℕ → ℝ) (H x : ℕ) := ∑ i ∈ range H, w i * f (x+i)

def wcoef (w A : ℕ → ℝ) (M B N H p : ℕ) :=
  ∑ i ∈ range H, w i * dev A M B p ((N+i)%p)

theorem wcoef_sq (w A : ℕ → ℝ) (M B N H p : ℕ) (hp : H ≤ p) (hp0 : 0 < p) :
    wcoef w A M B N H p ^ 2 ≤ (∑ i ∈ range H, w i ^ 2) * ∑ r ∈ range p, dev A M B p r ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (range H) w (fun i => dev A M B p ((N+i)%p))
  exact h.trans (mul_le_mul_of_nonneg_left (scan (dev A M B p) p H hp0 (fun i => N+i) (by intros; omega)) (by positivity))

theorem wexpand (w A : ℕ → ℝ) (M B N H P Q : ℕ) (hn : M+B+Q < N) (hp : P ≤ Q) :
    (∑ n ∈ Ioc M (M+B), A n * wbox w (fluct P Q) H (N-n)) =
      ∑ p ∈ primeBlock P Q, vonMangoldt p * wcoef w A M B N H p := by
  unfold wbox wcoef
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := primeBlock P Q)]
  refine sum_congr rfl fun i _ => ?_
  have he (n : ℕ) (h : n ∈ Ioc M (M+B)) : A n * fluct P Q (N-n+i) =
      ∑ p ∈ primeBlock P Q, vonMangoldt p * (A n * hit p (N+i-n) - A n / (p:ℝ)) := by
    have := (mem_Ioc.mp h).2
    rw [fluct_eq P Q _ hp (by omega),mul_sum,show N-n+i=N+i-n by omega]
    exact sum_congr rfl fun p _ => by ring
  simp_rw [mul_left_comm (A _) (w i),mul_left_comm (vonMangoldt _) (w i)]
  rw [← mul_sum,← mul_sum,sum_congr rfl he,sum_comm]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum,sum_sub_distrib,window_hit A M B p (N+i) (by omega),← sum_div,add_sub_cancel_right]

theorem wsieve (w A : ℕ → ℝ) (M B N H P Q : ℕ) (hn : M+B+Q < N) (hp : P ≤ Q)
    (hB : 1 ≤ B) (hQ : 1 ≤ Q) (hh : H ≤ P+1) :
    (∑ n ∈ Ioc M (M+B), A n * wbox w (fluct P Q) H (N-n))^2 ≤
      (∑ p ∈ primeBlock P Q, vonMangoldt p ^ 2 / (p:ℝ)) *
      ((∑ i ∈ range H, w i ^ 2) * (((B:ℝ)-1+(Q:ℝ)^2) * ∑ n ∈ Ioc M (M+B), A n ^ 2)) := by
  rw [wexpand w A M B N H P Q hn hp]
  let s := primeBlock P Q
  have hs := block_sub P Q
  let R := wcoef w A M B N H
  let u := fun p : ℕ => vonMangoldt p / Real.sqrt p
  let v := fun p : ℕ => Real.sqrt p * R p
  have pos (p : ℕ) (hp : p ∈ s) : 0 < (p:ℝ) := by
    exact_mod_cast (mem_filter.mp (hs hp)).2.pos
  have he : (∑ p ∈ primeBlock P Q, vonMangoldt p * R p) = ∑ p ∈ s, u p * v p := by
    refine sum_congr rfl fun p hp => ?_
    dsimp [u,v]
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (pos p hp)).ne']
  change (∑ p ∈ primeBlock P Q, vonMangoldt p * R p)^2 ≤ _
  have hu : (∑ p ∈ s, u p ^ 2) = ∑ p ∈ s, vonMangoldt p ^ 2 / (p:ℝ) := by
    simp [u,div_pow,Real.sq_sqrt]
  rw [he]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  rw [hu]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => by positivity)
  have hv := (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
    mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sum_nonneg (s := range p) (fun r _ => sq_nonneg (dev A M B p r))))).trans
    (variance A M B Q hB hQ)
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  dsimp [v,R]
  rw [mul_pow,Real.sq_sqrt (pos p hp).le]
  apply (mul_le_mul_of_nonneg_left (wcoef_sq w A M B N H p (by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega)
    (mem_filter.mp (hs hp)).2.pos) (pos p hp).le).trans
  exact le_of_eq (by ring)


theorem wenergy (w : ℕ → ℝ) (M B N H P Q : ℕ) (hn : M+B+Q < N) (hp : P ≤ Q)
    (hb : 1 ≤ B) (hq : 1 ≤ Q) (hh : H ≤ P+1) (hd : Q ≤ 2*P) :
    (∑ n ∈ Ioc M (M+B), wbox w (fluct P Q) H (N-n) ^ 2) ≤
      2 * Real.log 4 * Real.log Q * (∑ i ∈ range H, w i ^ 2) * ((B:ℝ)-1+(Q:ℝ)^2) := by
  let A := fun n => wbox w (fluct P Q) H (N-n)
  have ht := wsieve w A M B N H P Q hn hp hb hq hh
  change (∑ n ∈ Ioc M (M+B), A n * A n)^2 ≤ _ at ht
  simp only [← sq] at ht
  have hb' : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
  have lq := Real.log_nonneg (show (1:ℝ) ≤ Q by exact_mod_cast hq)
  change (∑ n ∈ Ioc M (M+B), A n ^ 2) ≤ _
  rcases (sum_nonneg (s := Ioc M (M+B)) (fun n _ => sq_nonneg (A n))).eq_or_lt with hz|hz
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_right _ hz
  rw [← sq]
  apply ht.trans
  apply le_trans (mul_le_mul_of_nonneg_right (block_cost P Q hq hd) (by positivity))
  exact le_of_eq (by ring)
end
end TrianglePrimitive
#print axioms TrianglePrimitive.wenergy

