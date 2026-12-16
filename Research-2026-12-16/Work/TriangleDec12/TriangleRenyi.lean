import TriangleCRT
import RenyiLib
open Finset ArithmeticFunction AnalyticNumberTheory.SieveMethods
namespace TrianglePrimitive
noncomputable section

def dev (A : ℕ → ℝ) (M B p r : ℕ) : ℝ :=
  (∑ n ∈ (Ioc M (M+B)).filter (fun n => n ≡ r [MOD p]), A n) -
    (∑ n ∈ Ioc M (M+B), A n) / p

theorem variance (A : ℕ → ℝ) (M B Q : ℕ) (hB : 1 ≤ B) (hQ : 1 ≤ Q) :
    ∑ p ∈ (Icc 1 Q).filter Nat.Prime, (p:ℝ) * ∑ r ∈ range p, dev A M B p r ^ 2 ≤
    ((B:ℝ)-1+(Q:ℝ)^2) * ∑ n ∈ Ioc M (M+B), A n ^ 2 := by
  have h := renyi_prime_variance_large_sieve (fun n => (A n : ℂ)) M hB hQ
  unfold residueSum at h
  simp only [← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_div,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  exact h

theorem window_hit (A : ℕ → ℝ) (M B p X : ℕ) (h : M+B ≤ X) :
    (∑ n ∈ Ioc M (M+B), A n * hit p (X-n)) = dev A M B p (X%p) +
    (∑ n ∈ Ioc M (M+B), A n) / p := by
  unfold dev
  rw [sub_add_cancel,sum_filter]
  refine sum_congr rfl fun n hn => ?_
  have he : n ≡ X%p [MOD p] ↔ p ∣ X-n := by
    rw [← Nat.modEq_iff_dvd' ((mem_Ioc.mp hn).2.trans h)]
    simp only [Nat.ModEq,Nat.mod_mod]
  simp [hit,he]

theorem scan (f : ℕ → ℝ) (p H : ℕ) (hp : 0 < p) (x : ℕ → ℕ)
    (hx : ∀ i < H, ∀ j < H, i < j → x i < x j ∧ x j - x i < p) :
    (∑ i ∈ range H, f (x i % p) ^ 2) ≤ ∑ r ∈ range p, f r ^ 2 := by
  let g := fun i => x i % p
  have ne (i j : ℕ) (hi : i < H) (hj : j < H) (hij : i < j) : g i ≠ g j := by
    obtain ⟨a,b⟩ := hx i hi j hj hij
    intro he
    exact (not_le.mpr b) (Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' a.le).mp he))
  have inj : Set.InjOn g (range H) := by
    intro i hi j hj he
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact (ne i j a b h he).elim
    · exact h
    · exact (ne j i b a h he.symm).elim
  have sub : (range H).image g ⊆ range p := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ hp)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ => sq_nonneg (f r)))
  rw [sum_image inj]

def response (A w : ℕ → ℝ) (M B N H p : ℕ) :=
  ∑ n ∈ Ioc M (M+B), A n * osc (N-n) H w (hit p)

theorem response_sq (A w : ℕ → ℝ) (M B N H p : ℕ) (hn : M+B+H ≤ N) (hp : H ≤ p) (hp0 : 0 < p) :
    response A w M B N H p ^ 2 ≤ (∑ i ∈ range H, w i ^ 2) *
      (4 * ∑ r ∈ range p, dev A M B p r ^ 2) := by
  let f := dev A M B p
  let x := fun i => (N+i+1)%p
  let y := fun i => (N-(i+1))%p
  have eq : response A w M B N H p = ∑ i ∈ range H, w i * (f (x i) - f (y i)) := by
    unfold response osc
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have a := window_hit A M B p (N+i+1) (by omega)
    have b := window_hit A M B p (N-(i+1)) (by omega)
    dsimp [f,x,y]
    rw [← add_sub_add_right_eq_sub _ _ ((∑ n ∈ Ioc M (M+B), A n) / (p:ℝ)),← a,← b,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun n h => ?_
    have := (mem_Ioc.mp h).2
    rw [show N-n+i+1 = N+i+1-n by omega,show N-n-(i+1) = N-(i+1)-n by omega]
    ring
  rw [eq]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hu := scan f p H hp0 (fun i => N+i+1) (by intros; omega)
  have hv := scan f p H hp0 (fun i => N-H+i) (by intros; omega)
  rw [← sum_range_reflect] at hv
  have hv' : (∑ i ∈ range H, f (y i)^2) ≤ ∑ r ∈ range p, f r ^ 2 := by
    refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) hv
    have := mem_range.mp hi
    dsimp [y]
    congr 3 <;> omega
  calc
    _ ≤ ∑ i ∈ range H, (2 * f (x i)^2 + 2 * f (y i)^2) := by
      refine sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (f (x i) + f (y i))]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      change (∑ i ∈ range H, f (x i)^2) ≤ _ at hu
      change _ ≤ 4 * ∑ r ∈ range p, f r ^ 2
      linarith

theorem sieve_window (A w : ℕ → ℝ) (M B N H Q : ℕ) (s : Finset ℕ)
    (hn : M+B+H ≤ N) (hb : 1 ≤ B) (hq : 1 ≤ Q)
    (hs : s ⊆ (Icc 1 Q).filter Nat.Prime) (hh : ∀ p ∈ s, H ≤ p) :
    (∑ n ∈ Ioc M (M+B), A n * osc (N-n) H w (primeLayer s))^2 ≤
      (∑ p ∈ s, vonMangoldt p ^ 2 / (p:ℝ)) *
      (4 * (∑ i ∈ range H, w i ^ 2) * (((B:ℝ)-1+(Q:ℝ)^2) * ∑ n ∈ Ioc M (M+B), A n ^ 2)) := by
  let R := response A w M B N H
  let u := fun p : ℕ => vonMangoldt p / Real.sqrt p
  let v := fun p : ℕ => Real.sqrt p * R p
  have pos (p : ℕ) (hp : p ∈ s) : 0 < (p:ℝ) := by
    exact_mod_cast (mem_filter.mp (hs hp)).2.pos
  have he : (∑ n ∈ Ioc M (M+B), A n * osc (N-n) H w (primeLayer s)) = ∑ p ∈ s, u p * v p := by
    unfold primeLayer
    simp_rw [osc_sum _ _ _ s (fun d => vonMangoldt d) hit,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    dsimp [u,v,R,response]
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (pos p hp)).ne',mul_sum]
    exact sum_congr rfl fun n _ => by ring
  have hu : (∑ p ∈ s, u p ^ 2) = ∑ p ∈ s, vonMangoldt p ^ 2 / (p:ℝ) := by
    simp [u,div_pow,Real.sq_sqrt]
  rw [he]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  rw [hu]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => by positivity)
  have hv := (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
    mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sum_nonneg (s := range p) (fun r _ => sq_nonneg (dev A M B p r))))).trans
    (variance A M B Q hb hq)
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  dsimp [v,R]
  rw [mul_pow,Real.sq_sqrt (pos p hp).le]
  apply (mul_le_mul_of_nonneg_left (response_sq A w M B N H p hn (hh p hp)
    (mem_filter.mp (hs hp)).2.pos) (pos p hp).le).trans
  exact le_of_eq (by ring)
end
end TrianglePrimitive
#print axioms TrianglePrimitive.variance
#print axioms TrianglePrimitive.response_sq
#print axioms TrianglePrimitive.sieve_window
