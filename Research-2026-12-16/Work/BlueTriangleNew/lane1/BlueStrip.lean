import BluePrefixPower
import BlueHaarDyadic
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section
def rectangle (N X Q h M : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ∑ r ∈ Ioc Q N,
    cv (clippedPacket N X q h) (clippedPacket N X r h) M

lemma prefix_sum (N X Q h i : ℕ) :
    (∑ q ∈ Icc 1 Q, clippedPacket N X q h i) = cut X Q h (trueCoeff N) i := by
  by_cases t : X < i
  · simp only [clippedPacket,cut,ite_eq_left t,← Complex.re_sum]
    congr 1
    symm
    unfold signal fareyPairs
    rw [sum_biUnion]
    · refine sum_congr rfl fun q hq => ?_
      rw [sum_image (fun a _ b _ he => (Prod.mk.inj he).2),sum_filter]
      unfold packet
      refine sum_congr rfl fun a _ => ?_
      simp only [numerator,amp,fareyFraction,ite_mul,zero_mul]
      rw [div_mul_eq_mul_div, mul_comm (a:ℝ)]
    · intro q _ r _ hqr
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      obtain ⟨b,_,he⟩ := mem_image.mp hy
      exact hqr (Prod.mk.inj he).1.symm
  · simp [clippedPacket,cut,t]

lemma rectangle_identity (N X Q h M : ℕ) (hn : 0 < N) (hq : Q ≤ N)
    (hx : 2*h+1 ≤ X) (hm : M ≤ N) :
    rectangle N X Q h M =
      cv (rawClipped X h) (cut X Q h (trueCoeff N)) M -
      cv (cut X Q h (trueCoeff N)) (cut X Q h (trueCoeff N)) M := by
  rw [cv_swap (rawClipped X h)]
  unfold rectangle cv
  rw [← sum_sub_distrib]
  symm
  calc
    _ = ∑ i ∈ range (M+1), ∑ q ∈ Icc 1 Q, ∑ r ∈ Ioc Q N,
        clippedPacket N X q h i * clippedPacket N X r h (M-i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_sub,raw_exact_packets N X h (M-i) hn hx ((Nat.sub_le _ _).trans hm)]
      have u : Icc 1 N = Icc 1 Q ∪ Ioc Q N := by
        ext x; simp only [mem_union,mem_Icc,mem_Ioc]; omega
      have d : Disjoint (Icc 1 Q) (Ioc Q N) := by
        apply disjoint_left.mpr
        intro x a b
        exact (not_lt.mpr (mem_Icc.mp a).2) (mem_Ioc.mp b).1
      rw [u,sum_union d,prefix_sum,add_sub_cancel_left,← prefix_sum N X Q h i,sum_mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_comm]

lemma young_scaled (A B : ℕ → ℝ) (M N : ℕ) (hm : M ≤ N) (h y : ℝ) (hh : 0 < h) (hy : 0 < y) :
    |cv A B M - cv B B M|/h ≤ y*(power2 A N / h^2) + power2 B N/y + power2 B N/h := by
  have u := (cv_young A B M (h/y) (by positivity)).trans
    (add_le_add (power_mono A hm) (mul_le_mul_of_nonneg_left (power_mono B hm) (sq_nonneg _)))
  have v : |cv B B M| ≤ power2 B N := by
    linarith [cv_young B B M 1 (by norm_num),power_mono B hm]
  apply (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add le_rfl v)) hh.le).trans
  rw [add_div]
  refine add_le_add ?_ le_rfl
  field_simp at u ⊢
  nlinarith [mul_nonneg (mul_nonneg hh.le hy.le) (abs_nonneg (cv A B M))]

lemma reciprocal_two (L : ℕ) : (∑ k ∈ range L, 1/((2:ℝ)^k)) ≤ 2 := by
  suffices (∑ k ∈ range L, 1/((2:ℝ)^k)) = 2-2/((2:ℝ)^L) from this.le.trans (sub_le_self _ (by positivity))
  induction L with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem rectangle_total (N X Q L : ℕ) (M : ℕ → ℕ) (hn : 2 ≤ N)
    (hq : 1 ≤ Q) (hs : Q^2 ≤ N) (hlog : (Q:ℝ) ≤ (Real.log N)^2)
    (hl : (L:ℝ) ≤ 6*Real.log N) (hx : ∀ k < L, 2*2^k+1 ≤ X) (hm : ∀ k < L, M k ≤ N) :
    (∑ k ∈ range L, |rectangle N X Q (2^k) (M k)| / ((2:ℝ)^k)) ≤
      (40+3136*Real.exp 6)*N*(Real.log N)^2 := by
  have hy : 0 < Real.log N := by linarith [log_lower N hn]
  let P := 392 * Real.exp 6 * N * (Real.log N)^2
  have hp : 0 ≤ P := by unfold P; positivity
  calc
    _ ≤ ∑ k ∈ range L, (Real.log N * (power2 (rawClipped X (2^k)) N / ((2:ℝ)^k)^2) +
         P / Real.log N + P * (1 / ((2:ℝ)^k))) := by
      refine sum_le_sum fun k hk => ?_
      have kl := mem_range.mp hk
      rw [rectangle_identity N X Q _ _ (by omega) (by nlinarith) (hx k kl) (hm k kl),← mul_div_assoc P,mul_one]
      have b : power2 (cut X Q (2^k) (trueCoeff N)) N ≤ P :=
        (prefix_power _ _ _ _ hq hs).trans (mul_le_mul_of_nonneg_left hlog (by positivity))
      apply (young_scaled _ _ _ _ (hm k kl) ((2:ℝ)^k) _ (by positivity) hy).trans
      exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right b hy.le))
        (div_le_div_of_nonneg_right b (by positivity))
    _ ≤ Real.log N * (40*N*Real.log N) + (6*Real.log N)*(P / Real.log N) + P*2 := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_range,nsmul_eq_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (haar_dyadic N X L hn) hy.le)
        (mul_le_mul_of_nonneg_right hl (div_nonneg hp hy.le))) (mul_le_mul_of_nonneg_left (reciprocal_two L) hp)
    _ = _ := by unfold P; field_simp; ring
end
end BlueMobius
#print axioms BlueMobius.rectangle_identity
#print axioms BlueMobius.rectangle_total