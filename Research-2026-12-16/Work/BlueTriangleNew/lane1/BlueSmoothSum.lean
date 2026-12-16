import BlueDistant
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section
open scoped Classical

lemma farey_size (N : ℕ) : (fareyPairs N).card ≤ N^2 := by
  have sub : fareyPairs N ⊆ (Icc 1 N) ×ˢ range N := by
    intro p hp
    obtain ⟨q,hq,ha⟩ := mem_biUnion.mp hp
    obtain ⟨a,h,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨hq,range_mono (mem_Icc.mp hq).2 (mem_filter.mp h).1⟩
  apply (card_le_card sub).trans
  simp [card_product,Nat.card_Icc,sq]

lemma all_amp_cost (N h : ℕ) (hn : 2 ≤ N) :
    (∑ p ∈ fareyPairs N, ∑ r ∈ fareyPairs N, A N h p * A N h r) ≤
    (N:ℝ)^2 * (3430 * Real.exp 6 * h * Real.log N) := by
  have hl : 0 ≤ Real.log N := by linarith [log_lower N hn]
  have b : (∑ p ∈ fareyPairs N, A N h p ^2) ≤ 3430 * Real.exp 6 * h * Real.log N := by
    apply le_trans _ (nearEnergy N h hn)
    refine sum_le_sum fun p _ => le_mul_of_one_le_left (sq_nonneg _) ?_
    unfold costFactor
    exact (show (1:ℝ) ≤ 9 by norm_num).trans (le_add_of_nonneg_right (by positivity))
  simp_rw [← mul_sum]
  rw [← sum_mul,← sq]
  apply le_trans _ (mul_le_mul (by exact_mod_cast farey_size N : ((fareyPairs N).card:ℝ) ≤ (N:ℝ)^2) b
    (by positivity) (by positivity))
  simpa using sum_mul_sq_le_sq_mul_sq (fareyPairs N) (fun _ => (1:ℝ)) (A N h)

lemma smooth_sum {ι : Type*} (J k X : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    smoothX J (fun Y => ∑ i ∈ s, f i Y) k X = ∑ i ∈ s, smoothX J (f i) k X := by
  induction k generalizing X with
  | zero => simp [smoothX]
  | succ k ih =>
    simp only [smoothX,ih]
    rw [sum_comm,sum_div]

def residual (N M h J k X : ℕ) (g : Fr → Fr → Prop) :=
  ∑ p ∈ fareyPairs N, ∑ r ∈ fareyPairs N, if g p r ∧ ¬distant J p r then
    smoothX J (fun Y => cell N Y M h p r) k X else 0

theorem distant_sum (N M h J k X : ℕ) (g : Fr → Fr → Prop)
    (hn : 2 ≤ N) (hm : 2*(X+k*J)+1 ≤ M) (hj : 0 < J) (hjN : J ≤ N) (hk : N^2 ≤ 2^k) :
    |smoothX J (fun Y => freq N Y M h g) k X - residual N M h J k X g| ≤
      3430 * Real.exp 6 * N * h * Real.log N := by
  have zero (x l : ℕ) : smoothX J (fun _ => 0) l x = 0 := by
    induction l generalizing x with
    | zero => rfl
    | succ l ih => simp [smoothX,ih]
  have z : smoothX J (fun Y => freq N Y M h g) k X =
      ∑ p ∈ fareyPairs N, ∑ r ∈ fareyPairs N, if g p r then
        smoothX J (fun Y => cell N Y M h p r) k X else 0 := by
    unfold freq
    rw [smooth_sum J k X _ (fun p Y => ∑ r ∈ fareyPairs N, if g p r then cell N Y M h p r else 0)]
    refine sum_congr rfl fun p _ => ?_
    rw [smooth_sum J k X _ (fun r Y => if g p r then cell N Y M h p r else 0)]
    refine sum_congr rfl fun r _ => ?_
    by_cases b : g p r <;> simp [b,zero]
  rw [z,residual,← sum_sub_distrib]
  calc
    _ ≤ ((J:ℝ)*(1/2:ℝ)^k) * ∑ p ∈ fareyPairs N, ∑ r ∈ fareyPairs N, A N h p * A N h r := by
      rw [mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun p _ => ?_
      rw [← sum_sub_distrib,mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun r _ => ?_
      by_cases a : g p r
      · by_cases b : distant J p r
        · simpa [a,b] using distant_decay N X M h J k p r hm hj b
        · simp [a,b];unfold A;positivity
      · simp [a];unfold A;positivity
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (all_amp_cost N h hn) (by positivity : (0:ℝ) ≤ J*(1/2:ℝ)^k)).trans
      rw [← mul_assoc]
      have hl : 0 ≤ Real.log N := by linarith [log_lower N hn]
      have y : (1/2:ℝ)^k * N^2 ≤ 1 := by
        rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
        exact_mod_cast hk
      have v : (J:ℝ)*(1/2:ℝ)^k*N^2 ≤ N := by
        rw [mul_assoc]
        exact (mul_le_of_le_one_right (by positivity) y).trans (Nat.cast_le.mpr hjN)
      apply (mul_le_mul_of_nonneg_right v (by positivity : (0:ℝ) ≤ 3430 * Real.exp 6 * h * Real.log N)).trans
      exact le_of_eq (by ring)
end
end BlueMobius
#print axioms BlueMobius.distant_sum