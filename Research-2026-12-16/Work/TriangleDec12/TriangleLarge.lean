import TrianglePrimitive
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.DivisorBound
open Finset ArithmeticFunction
namespace TrianglePrimitive
noncomputable section

theorem reduced_bound (P x d X : ℕ) (hx : 0 < x) (hl : x ≤ X) (hd : 1 < d) :
    |reduced P x d| ≤ Real.log X := by
  rw [← restrict_slice P x d hx hd]
  unfold slice
  rw [← sum_filter, abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  apply le_trans _ (Real.log_le_log (by exact_mod_cast hx : (0:ℝ) < x) (by exact_mod_cast hl))
  rw [← vonMangoldt_sum]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro a ha
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (mem_filter.mp (mem_filter.mp ha).1).1).1,hx.ne'⟩

def row (P X d : ℕ) (K : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 (X-1), K n * (reduced P n d * reduced P (X-n) d)

theorem row_bound (P X d : ℕ) (hd : 1 < d) (K : ℕ → ℝ)
    (hk : ∀ n ∈ Icc 1 (X-1), |K n| ≤ 1) :
    (d:ℝ) * |row P X d K| ≤ X * (Real.log X)^2 := by
  let S := (Icc 1 (X-1)).filter fun n => d ∣ n
  have hc : S.card ≤ X/d := by
    rw [← Nat.card_multiples']
    apply card_le_card
    intro n hn
    simp only [S,mem_filter,mem_Icc,mem_range] at *
    exact ⟨by omega,by omega,hn.2⟩
  have he : row P X d K = ∑ n ∈ S, K n * (reduced P n d * reduced P (X-n) d) := by
    unfold row S
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : d ∣ n <;> simp [reduced,h]
  have hb : |row P X d K| ≤ S.card * (Real.log X)^2 := by
    rw [he]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun n hn => ?_
    have hh := (mem_filter.mp hn).1
    obtain ⟨h1,h2⟩ := mem_Icc.mp hh
    rw [abs_mul,abs_mul,sq]
    apply (mul_le_of_le_one_left (by positivity) (hk n hh)).trans
    exact mul_le_mul (reduced_bound P n d X h1 (by omega) hd)
      (reduced_bound P (X-n) d X (by omega) (by omega) hd) (abs_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))
  have hdx : d*S.card ≤ X := (Nat.mul_le_mul_left d hc).trans (Nat.mul_div_le X d)
  apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdx) (sq_nonneg _)

def large (P X D : ℕ) (K : ℕ → ℝ) : ℝ :=
  ∑ d ∈ X.divisors.filter (D ≤ ·), (moebius d : ℝ) * row P X d K

theorem large_bound (P X D : ℕ) (hD : 1 < D) (K : ℕ → ℝ)
    (hk : ∀ n ∈ Icc 1 (X-1), |K n| ≤ 1) :
    (D:ℝ) * |large P X D K| ≤ (X.divisors.card:ℝ) * (X * (Real.log X)^2) := by
  unfold large
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg D)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _d ∈ X.divisors.filter (D ≤ ·), (X:ℝ) * (Real.log X)^2 := by
      refine sum_le_sum fun d hd => ?_
      have h := (mem_filter.mp hd).2
      rw [abs_mul, ← mul_assoc]
      apply le_trans _ (row_bound P X d (hD.trans_le h) K hk)
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply le_trans _ (Nat.cast_le.mpr h)
      rcases moebius_eq_or d with he|he|he <;> simp [he]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem power_bound (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ P X D : ℕ, 0 < X → 1 < D → ∀ K : ℕ → ℝ,
    (∀ n ∈ Icc 1 (X-1), |K n| ≤ 1) →
    (D:ℝ) * |large P X D K| ≤ C * (X:ℝ)^ε * (X * (Real.log X)^2) := by
  obtain ⟨C,hc,hb⟩ := GouDivisorBound.count_bound hε
  exact ⟨C,hc,fun P X D hx hd K hk => (large_bound P X D hd K hk).trans
    (mul_le_mul_of_nonneg_right (hb X hx) (by positivity))⟩

theorem band (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ P B D : ℕ, 1 < D → ∀ w : ℕ → ℝ, ∀ K : ℕ → ℕ → ℝ,
    (∀ X ∈ Icc 1 B, ∀ n ∈ Icc 1 (X-1), |K X n| ≤ 1) →
    (∑ X ∈ Icc 1 B, |w X|) * (B:ℝ)^ε * Real.log B ≤ D →
    |∑ X ∈ Icc 1 B, w X * large P X D (K X)| ≤ C * B * Real.log B := by
  obtain ⟨C,hc,hb⟩ := power_bound ε hε
  refine ⟨C,hc,?_⟩
  intro P B D hd w K hk hw
  have hl : 0 ≤ Real.log B := by
    by_cases h : B = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D by exact_mod_cast (show 0 < D by omega))
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg D)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ X ∈ Icc 1 B, |w X| * (C * (B:ℝ)^ε * (B * (Real.log B)^2)) := by
      refine sum_le_sum fun X hX => ?_
      obtain ⟨hx,hxb⟩ := mem_Icc.mp hX
      have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
      have hxb' : (X:ℝ) ≤ B := by exact_mod_cast hxb
      rw [abs_mul,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (hb P X D hx hd _ (hk X hX)).trans
      have hlx := Real.log_nonneg hx'
      have hlog := Real.log_le_log (by linarith : (0:ℝ) < X) hxb'
      have hr := Real.rpow_le_rpow (Nat.cast_nonneg X) hxb' hε.le
      gcongr
    _ = ((∑ X ∈ Icc 1 B, |w X|) * (B:ℝ)^ε * Real.log B) * (C * B * Real.log B) := by
      rw [← sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)

def residue (P X D : ℕ) (K : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Icc 1 (X-1), K n * primitive P n (X-n)) -
    ∑ d ∈ X.divisors.filter (fun d => 2 ≤ d ∧ d < D), (moebius d : ℝ) * row P X d K

def fullRow (P X : ℕ) (K : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 (X-1), K n * (mass P n * mass P (X-n))

theorem reconnect (P X D : ℕ) (hX : 0 < X) (hd : 1 < D) (K : ℕ → ℝ) :
    fullRow P X K = residue P X D K - large P X D K := by
  let f := fun d => (moebius d : ℝ) * row P X d K
  have he : (∑ d ∈ Icc 2 X, f d) = (∑ d ∈ X.divisors.filter (fun d => 2 ≤ d ∧ d < D), f d) +
      ∑ d ∈ X.divisors.filter (D ≤ ·), f d := by
    rw [← sum_union (by
      refine disjoint_left.mpr fun d h k => ?_
      exact (mem_filter.mp h).2.2.not_ge (mem_filter.mp k).2)]
    symm
    apply sum_subset
    · intro d h
      simp only [mem_union,mem_filter,Nat.mem_divisors] at h
      rcases h with ⟨⟨h,_⟩,ha,_⟩ | ⟨⟨h,_⟩,ha⟩ <;>
        exact mem_Icc.mpr ⟨by omega,Nat.le_of_dvd hX h⟩
    · intro d h k
      have hd' := (mem_Icc.mp h).1
      have hnd : ¬d ∣ X := by
        intro ha
        apply k
        simp only [mem_union,mem_filter,Nat.mem_divisors,ha,hX.ne',ne_eq,not_false_eq_true,true_and]
        omega
      have hz : row P X d K = 0 := by
        refine sum_eq_zero fun n hn => ?_
        obtain ⟨h1,h2⟩ := mem_Icc.mp hn
        apply mul_eq_zero_of_right
        by_contra hu
        have hs := (support P n (X-n) d h1 (by omega) hd' hu).1
        rw [Nat.add_sub_of_le (by omega : n ≤ X)] at hs
        exact hnd hs
      simp [f,hz]
  unfold residue large fullRow
  rw [sub_sub, ← he]
  unfold f row
  simp only [mul_sum]
  rw [sum_comm (s := Icc 2 X), ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  rw [split_pair P n (X-n) X h1 (by omega) (by omega), mul_sub,mul_sum]
  congr 1
  exact sum_congr rfl fun d _ => by ring

theorem truncate (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ P B D : ℕ, 1 < D → ∀ w : ℕ → ℝ, ∀ K : ℕ → ℕ → ℝ,
    (∀ X ∈ Icc 1 B, ∀ n ∈ Icc 1 (X-1), |K X n| ≤ 1) →
    (∑ X ∈ Icc 1 B, |w X|) * (B:ℝ)^ε * Real.log B ≤ D →
    |(∑ X ∈ Icc 1 B, w X * fullRow P X (K X)) -
      (∑ X ∈ Icc 1 B, w X * residue P X D (K X))| ≤ C * B * Real.log B := by
  obtain ⟨C,hc,hb⟩ := band ε hε
  refine ⟨C,hc,?_⟩
  intro P B D hd w K hk hw
  rw [abs_sub_comm, ← sum_sub_distrib]
  apply le_trans _ (hb P B D hd w K hk hw)
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun X hX => ?_
  rw [reconnect P X D (mem_Icc.mp hX).1 hd]
  ring

end
end TrianglePrimitive
#print axioms TrianglePrimitive.reduced_bound
#print axioms TrianglePrimitive.row_bound
#print axioms TrianglePrimitive.large_bound
#print axioms TrianglePrimitive.power_bound
#print axioms TrianglePrimitive.band
#print axioms TrianglePrimitive.reconnect
#print axioms TrianglePrimitive.truncate
