import TriangleLarge
open Finset ArithmeticFunction
namespace TrianglePrimitive
noncomputable section

def threshold (P p : ℕ) := p ^ (Nat.log p P + 1)
def bad (P X : ℕ) := X.primeFactors.biUnion fun p =>
  (Icc 1 (X-1)).filter fun n => threshold P p ∣ n

theorem bad_count (P X : ℕ) : (bad P X).card ≤ X.primeFactors.card * (X/(P+1)) := by
  unfold bad
  apply card_biUnion_le.trans
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  have ht : P < threshold P p := Nat.lt_pow_succ_log_self (Nat.prime_of_mem_primeFactors hp).one_lt P
  apply le_trans _ (Nat.div_le_div_left ht (by omega : 0 < P+1) : X / threshold P p ≤ X/(P+1))
  rw [← Nat.card_multiples']
  apply card_le_card
  intro n hn
  simp only [mem_filter,mem_Icc,mem_range] at *
  exact ⟨by omega,by omega,hn.2⟩

theorem forced (P X n a p : ℕ) (hn : n ∈ Icc 1 (X-1)) (hp : p ∈ X.primeFactors)
    (hd : p ∣ n) (ha : a ∈ labels P n) (hv : vonMangoldt a ≠ 0)
    (hok : n ∉ bad P X) : p ∣ n/a := by
  have hpa := Nat.prime_of_mem_primeFactors hp
  have had := (Nat.mem_properDivisors.mp (mem_filter.mp ha).1).1
  have he : p ∣ a * (n/a) := by rwa [Nat.mul_div_cancel' had]
  rcases hpa.dvd_mul.mp he with h|h
  · have hh : IsPrimePow a := by by_contra hh; simp [vonMangoldt_apply,hh] at hv
    obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hh
    have ep := (Nat.prime_dvd_prime_iff_eq hpa hq).mp (hpa.dvd_of_dvd_pow h)
    subst q
    have he' := Nat.log_lt_of_lt_pow' hk.ne' (mem_filter.mp ha).2
    exact False.elim (hok (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hn,
      dvd_trans (pow_dvd_pow p he') had⟩⟩))
  · exact h

def clean (P n m : ℕ) : ℝ := if n.Coprime m then mass P n * mass P m else 0

theorem clean_eq (P X n : ℕ) (hn : n ∈ Icc 1 (X-1)) (hl : n ∉ bad P X)
    (hr : X-n ∉ bad P X) : primitive P n (X-n) = clean P n (X-n) := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  unfold clean primitive
  split
  · rename_i hc
    unfold mass
    rw [sum_mul_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ite_eq_left ?_
    exact hc.of_dvd (Nat.div_dvd_of_dvd (Nat.mem_properDivisors.mp (mem_filter.mp ha).1).1)
      (Nat.div_dvd_of_dvd (Nat.mem_properDivisors.mp (mem_filter.mp hb).1).1)
  · rename_i hc
    obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hx : p ∈ X.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,by
      simpa [Nat.add_sub_of_le (by omega : n ≤ X)] using dvd_add hd he,by omega⟩
    refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
    by_cases va : vonMangoldt a = 0
    · simp [va]
    by_cases vb : vonMangoldt b = 0
    · simp [vb]
    exact ite_eq_right (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,forced P X n a p hn hx hd ha va hl,
      forced P X (X-n) b p (mem_Icc.mpr (by omega)) hx he hb vb hr⟩)

theorem envelope (P n m X : ℕ) (hn : 0 < n) (hm : 0 < m) (hl : n ≤ X) (hr : m ≤ X) :
    |primitive P n m - clean P n m| ≤ (Real.log X)^2 := by
  have hmass (x : ℕ) (hx : 0 < x) (hle : x ≤ X) : 0 ≤ mass P x ∧ mass P x ≤ Real.log X := by
    refine ⟨sum_nonneg fun _ _ => vonMangoldt_nonneg, ?_⟩
    apply le_trans _ (Real.log_le_log (by exact_mod_cast hx : (0:ℝ) < x) (by exact_mod_cast hle))
    rw [← vonMangoldt_sum]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro a ha
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (mem_filter.mp ha).1).1,hx.ne'⟩
  obtain ⟨na,ua⟩ := hmass n hn hl
  obtain ⟨nb,ub⟩ := hmass m hm hr
  have mx : mass P n * mass P m ≤ (Real.log X)^2 := by
    rw [sq]; exact mul_le_mul ua ub nb (na.trans ua)
  have hp : 0 ≤ primitive P n m := by
    refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
    split
    exacts [mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg,le_rfl]
  have hu : primitive P n m ≤ mass P n * mass P m := by
    unfold mass primitive
    rw [sum_mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    split
    exacts [le_rfl,mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg]
  unfold clean
  split <;> rw [abs_le] <;> constructor <;> linarith

def delta (P X : ℕ) (K : ℕ → ℝ) :=
  ∑ n ∈ Icc 1 (X-1), K n * (primitive P n (X-n) - clean P n (X-n))

theorem row_error (P X : ℕ) (K : ℕ → ℝ) (hk : ∀ n ∈ Icc 1 (X-1), |K n| ≤ 1) :
    |delta P X K| ≤ (↑(2 * X.primeFactors.card * (X/(P+1)) : ℕ) : ℝ) * (Real.log X)^2 := by
  let S := bad P X ∪ (bad P X).image (fun n => X-n)
  let T := (Icc 1 (X-1)) ∩ S
  have hc : T.card ≤ 2 * X.primeFactors.card * (X/(P+1)) := by
    apply (card_le_card (show T ⊆ S from inter_subset_right)).trans
    apply (card_union_le _ _).trans
    rw [mul_assoc, two_mul]
    exact Nat.add_le_add (bad_count P X) (card_image_le.trans (bad_count P X))
  have he : delta P X K = ∑ n ∈ T, K n * (primitive P n (X-n) - clean P n (X-n)) := by
    symm
    apply sum_subset (show T ⊆ Icc 1 (X-1) from inter_subset_left)
    intro n hn h
    have hs : n ∉ S := fun x => h (mem_inter.mpr ⟨hn,x⟩)
    have hl : n ∉ bad P X := fun x => hs (mem_union_left _ x)
    have hr : X-n ∉ bad P X := by
      intro x
      obtain ⟨_,h2⟩ := mem_Icc.mp hn
      exact hs (mem_union_right _ (mem_image.mpr ⟨X-n,x,by omega⟩))
    rw [clean_eq P X n hn hl hr,sub_self,mul_zero]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _n ∈ T, (Real.log X)^2 := by
      refine sum_le_sum fun n hn => ?_
      have hh := (mem_inter.mp hn).1
      obtain ⟨h1,h2⟩ := mem_Icc.mp hh
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hk n hh)).trans
        (envelope P n (X-n) X h1 (by omega) (by omega) (by omega))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)

theorem band_error (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ P B : ℕ, 1 ≤ B → ∀ w : ℕ → ℝ, ∀ K : ℕ → ℕ → ℝ,
    (∀ X ∈ Icc 1 B, ∀ n ∈ Icc 1 (X-1), |K X n| ≤ 1) →
    (∑ X ∈ Icc 1 B, |w X|) * (B:ℝ)^ε * Real.log B ≤ (P:ℝ)+1 →
    |∑ X ∈ Icc 1 B, w X * delta P X (K X)| ≤ C * B * Real.log B := by
  obtain ⟨C,hc,hb⟩ := GouDivisorBound.count_bound hε
  refine ⟨2*C,by positivity,?_⟩
  intro P B hB w K hk hw
  have hl := Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast hB)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (P:ℝ)+1)
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ (P:ℝ)+1)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ X ∈ Icc 1 B, |w X| * (2 * (C * (B:ℝ)^ε) * B * (Real.log B)^2) := by
      refine sum_le_sum fun X hX => ?_
      obtain ⟨hx,hxb⟩ := mem_Icc.mp hX
      have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
      have hxb' : (X:ℝ) ≤ B := by exact_mod_cast hxb
      have hp : (X.primeFactors.card:ℝ) ≤ C * (B:ℝ)^ε := by
        have hs : X.primeFactors ⊆ X.divisors := by
          intro p hp
          exact Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp hp).2
        exact (Nat.cast_le.mpr (card_le_card hs)).trans ((hb X hx).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg X) hxb' hε.le) hc.le))
      have hd : ((P:ℝ)+1) * ((X/(P+1):ℕ):ℝ) ≤ B := by
        exact_mod_cast (Nat.mul_div_le X (P+1)).trans hxb
      have hlx := Real.log_nonneg hx'
      have hlog := Real.log_le_log (by linarith : (0:ℝ) < X) hxb'
      rw [abs_mul,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (mul_le_mul_of_nonneg_left (row_error P X _ (hk X hX)) (by positivity : (0:ℝ) ≤ (P:ℝ)+1)).trans
      push_cast
      calc
        _ = 2 * (X.primeFactors.card:ℝ) * (((P:ℝ)+1) * ((X/(P+1):ℕ):ℝ)) * (Real.log X)^2 := by ring
        _ ≤ _ := by gcongr
    _ = ((∑ X ∈ Icc 1 B, |w X|) * (B:ℝ)^ε * Real.log B) * (2*C * B * Real.log B) := by
      rw [← sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)

end
end TrianglePrimitive
#print axioms TrianglePrimitive.bad_count
#print axioms TrianglePrimitive.forced
#print axioms TrianglePrimitive.clean_eq
#print axioms TrianglePrimitive.envelope
#print axioms TrianglePrimitive.row_error
#print axioms TrianglePrimitive.band_error
