import TriangleWave
open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

def fluct (P Q n : ℕ) := strip P Q n - ∑ p ∈ primeBlock P Q, vonMangoldt p / (p:ℝ)

def boxSum (f : ℕ → ℝ) (H x : ℕ) := ∑ i ∈ range H, f (x+i)

theorem fluct_eq (P Q n : ℕ) (hp : P ≤ Q) (hn : Q < n) :
    fluct P Q n = ∑ p ∈ primeBlock P Q, vonMangoldt p * (hit p n - 1/(p:ℝ)) := by
  unfold fluct strip
  rw [block_eq P Q n hp hn,primeLayer,← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by ring

def coefBox (A : ℕ → ℝ) (M B N H p : ℕ) :=
  ∑ i ∈ range H, dev A M B p ((N+i)%p)

theorem coef_sq (A : ℕ → ℝ) (M B N H p : ℕ) (hp : H ≤ p) (hp0 : 0 < p) :
    coefBox A M B N H p ^ 2 ≤ (H:ℝ) * ∑ r ∈ range p, dev A M B p r ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1:ℝ)) (fun i => dev A M B p ((N+i)%p))
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (scan (dev A M B p) p H hp0 (fun i => N+i) (by intros; omega)) (by positivity))

theorem box_expand (A : ℕ → ℝ) (M B N H P Q : ℕ) (hn : M+B+Q < N) (hp : P ≤ Q) :
    (∑ n ∈ Ioc M (M+B), A n * boxSum (fluct P Q) H (N-n)) =
      ∑ p ∈ primeBlock P Q, vonMangoldt p * coefBox A M B N H p := by
  unfold boxSum coefBox
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := primeBlock P Q)]
  refine sum_congr rfl fun i _ => ?_
  have he (n : ℕ) (h : n ∈ Ioc M (M+B)) : A n * fluct P Q (N-n+i) =
      ∑ p ∈ primeBlock P Q, vonMangoldt p * (A n * hit p (N+i-n) - A n / (p:ℝ)) := by
    have := (mem_Ioc.mp h).2
    rw [fluct_eq P Q _ hp (by omega),mul_sum,show N-n+i=N+i-n by omega]
    exact sum_congr rfl fun p _ => by ring
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum,sum_sub_distrib,window_hit A M B p (N+i) (by omega),← sum_div,add_sub_cancel_right]

theorem box_sieve (A : ℕ → ℝ) (M B N H P Q : ℕ) (hn : M+B+Q < N) (hp : P ≤ Q)
    (hB : 1 ≤ B) (hQ : 1 ≤ Q) (hh : H ≤ P+1) :
    (∑ n ∈ Ioc M (M+B), A n * boxSum (fluct P Q) H (N-n))^2 ≤
      (∑ p ∈ primeBlock P Q, vonMangoldt p ^ 2 / (p:ℝ)) *
      ((H:ℝ) * (((B:ℝ)-1+(Q:ℝ)^2) * ∑ n ∈ Ioc M (M+B), A n ^ 2)) := by
  rw [box_expand A M B N H P Q hn hp]
  let s := primeBlock P Q
  have hs := block_sub P Q
  let R := coefBox A M B N H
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
  apply (mul_le_mul_of_nonneg_left (coef_sq A M B N H p (by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega)
    (mem_filter.mp (hs hp)).2.pos) (pos p hp).le).trans
  exact le_of_eq (by ring)

def baseline (D E P Q N M B H : ℕ) (v : ℕ → ℝ) :=
  (∑ p ∈ primeBlock D E, vonMangoldt p / (p:ℝ)) * ∑ n ∈ Ioc M (M+B), ripple P Q H v (N-n)

theorem box_transport (D E P Q N M B H : ℕ) (v : ℕ → ℝ) :
    (∑ i ∈ range H, (localPair D E P Q (N+i) (M+i) B H v - baseline D E P Q N M B H v)) =
    ∑ n ∈ Ioc M (M+B), ripple P Q H v (N-n) * boxSum (fluct D E) H n := by
  simp only [boxSum,mul_sum]
  rw [sum_comm (s := Ioc M (M+B))]
  refine sum_congr rfl fun i _ => ?_
  have he : localPair D E P Q (N+i) (M+i) B H v =
      ∑ n ∈ Ioc M (M+B), strip D E (n+i) * ripple P Q H v (N-n) := by
    symm
    unfold localPair
    refine sum_bij (fun n _ => n+i) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Ioc] at *; omega
    · intro j _ k _ he; omega
    · intro j hj; refine ⟨j-i,?_,?_⟩ <;> simp only [mem_Ioc] at * <;> omega
    · intro j _; rw [Nat.add_sub_add_right]; rfl
  rw [he,baseline,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by unfold fluct; ring

theorem box_forward (A : ℕ → ℝ) (M B H D E : ℕ) (hm : E ≤ M) (hd : D ≤ E)
    (hb : 1 ≤ B) (he : 1 ≤ E) (hh : H ≤ D+1) (hed : E ≤ 2*D) :
    (∑ n ∈ Ioc M (M+B), A n * boxSum (fluct D E) H n)^2 ≤
      (2 * Real.log 4 * Real.log E) *
      ((H:ℝ) * (((B:ℝ)-1+(E:ℝ)^2) * ∑ n ∈ Ioc M (M+B), A n ^ 2)) := by
  let T := M+M+B+1
  have reflect (f : ℕ → ℝ) : (∑ n ∈ Ioc M (M+B), f n) = ∑ n ∈ Ioc M (M+B), f (T-n) := by
    refine sum_bij (fun n _ => T-n) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_Ioc,T] at *; omega
    · intro i hi j hj he; simp only [mem_Ioc,T] at *; omega
    · intro j hj; refine ⟨T-j,?_,?_⟩ <;> simp only [mem_Ioc,T] at * <;> omega
    · intro i hi; rw [Nat.sub_sub_self (show i ≤ T by have := (mem_Ioc.mp hi).2; unfold T; omega)]
  rw [reflect (fun n => A n * boxSum (fluct D E) H n),reflect (fun n => A n ^ 2)]
  apply (box_sieve (fun n => A (T-n)) M B T H D E (by unfold T; omega) hd hb he hh).trans
  have hb0 : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
  exact mul_le_mul_of_nonneg_right (block_cost D E he hed) (by positivity)

theorem mean_long (D E P Q N M B H : ℕ) (v : ℕ → ℝ)
    (hm : E ≤ M) (hn : M+B+H+Q < N) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hq : 1 ≤ Q) (hp : P ≤ Q) (hqp : Q ≤ 2*P) (hr : H ≤ P+1)
    (hv : (∑ i ∈ range H, v i ^ 2) ≤ (H:ℝ)) (hes : E^2 ≤ N) (hqs : Q^2 ≤ N) :
    |(∑ i ∈ range H, (localPair D E P Q (N+i) (M+i) B H v - baseline D E P Q N M B H v)) / (H:ℝ)| ≤
      8 * Real.log 4 * Real.log N * N := by
  rw [box_transport,abs_div,Nat.abs_cast,div_le_iff₀ (by exact_mod_cast hh : (0:ℝ) < H)]
  have hn0 := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have he0 : (1:ℝ) ≤ E := by exact_mod_cast he
  have hq0 : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have leE := Real.log_le_log (by linarith : (0:ℝ) < E) (by exact_mod_cast (show E ≤ N by omega) : (E:ℝ) ≤ N)
  have leQ := Real.log_le_log (by linarith : (0:ℝ) < Q) (by exact_mod_cast (show Q ≤ N by omega) : (Q:ℝ) ≤ N)
  have lE := Real.log_nonneg he0
  have lQ := Real.log_nonneg hq0
  have hb0 : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
  have b : (B:ℝ) ≤ N := by exact_mod_cast (show B ≤ N by omega)
  have e : (E:ℝ)^2 ≤ N := by exact_mod_cast hes
  have q : (Q:ℝ)^2 ≤ N := by exact_mod_cast hqs
  have h1 : (B:ℝ)-1+(E:ℝ)^2 ≤ 2*N := by linarith
  have h2 : (B:ℝ)-1+(Q:ℝ)^2 ≤ 2*N := by linarith
  have h3 := reverse_energy v M B N H P Q hn hb hq hp hqp hr
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (box_forward (fun n => ripple P Q H v (N-n)) M B H D E hm hd hb he hl hed).trans
  calc
    _ ≤ (2 * Real.log 4 * Real.log N) * ((H:ℝ) * (2*N *
        (8 * Real.log 4 * Real.log N * H * (2*N)))) := by
      have h4 : (∑ n ∈ Ioc M (M+B), ripple P Q H v (N-n)^2) ≤
          8 * Real.log 4 * Real.log N * H * (2*N) := by apply h3.trans; gcongr
      gcongr
    _ = _ := by ring
end
end TrianglePrimitive
#print axioms TrianglePrimitive.box_sieve
#print axioms TrianglePrimitive.mean_long
