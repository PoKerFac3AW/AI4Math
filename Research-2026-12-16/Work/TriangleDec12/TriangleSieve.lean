import Mathlib

namespace TriangleSieve
open Finset

theorem primitive_line {a b p q p₀ q₀ : ℤ} (ha : 0 < a)
    (hab : IsCoprime a b) (he : a*q-b*p = a*q₀-b*p₀) :
    ∃ k : ℤ, p = p₀ + a*k ∧ q = q₀ + b*k := by
  have hd : a ∣ b*(p-p₀) := ⟨q-q₀, by linarith⟩
  obtain ⟨k,hk⟩ := hab.dvd_of_dvd_mul_left hd
  refine ⟨k, by linarith, ?_⟩
  apply mul_left_cancel₀ ha.ne'
  linear_combination he + b*hk

theorem line_invariant {R : Type*} [CommRing R] (a b p q k : R) :
    a*(q+b*k) - b*(p+a*k) = a*q-b*p := by ring

theorem two_roots {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (a b p q : K) (ha : a ≠ 0) (hb : b ≠ 0) (hd : a*q-b*p ≠ 0) :
    (univ.filter fun k : K => (p+a*k)*(q+b*k) = 0).card = 2 := by
  have hne : -p/a ≠ -q/b := by
    intro h
    rw [div_eq_div_iff ha hb] at h
    apply hd
    linear_combination h
  have he : (univ.filter fun k : K => (p+a*k)*(q+b*k) = 0) =
      ({-p/a, -q/b} : Finset K) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mul_eq_zero,
      eq_div_iff ha, eq_div_iff hb]
    rw [mul_comm k a, mul_comm k b]
    constructor
    · rintro (h|h)
      · left; linear_combination h
      · right; linear_combination h
    · rintro (h|h)
      · left; linear_combination h
      · right; linear_combination h
  rw [he]
  simp [hne]

theorem det_strip {a b p q g : ℕ} (h : g ∣ a) (h' : g ∣ b)
    (hne : a*q ≠ b*p) (hlt : b*p ≤ a*q) :
    ∃ j : ℕ, 1 ≤ j ∧ a*q = b*p + g*j := by
  obtain ⟨j,hj⟩ := Nat.dvd_sub (dvd_mul_of_dvd_left h q) (dvd_mul_of_dvd_left h' p)
  refine ⟨j, ?_, by omega⟩
  by_contra! hj0
  have : j = 0 := by omega
  rw [this, mul_zero] at hj
  omega

#print axioms primitive_line
#print axioms two_roots
#print axioms det_strip
end TriangleSieve

namespace TriangleSieve
open Finset
open scoped BigOperators

theorem finite_upper {ι α : Type*} [DecidableEq ι] (S : Finset α)
    (good : Finset α) (hsub : good ⊆ S) (D : Finset ι)
    (v : ι → α → ℝ) (w : ι → ℝ) (M : ℝ) (E : ι → ι → ℝ)
    (hgood : ∀ x ∈ good, ∀ d ∈ D, v d x = 1)
    (hG : 0 < ∑ d ∈ D, w d)
    (hpair : ∀ d ∈ D, ∀ e ∈ D,
      (∑ x ∈ S, (w d * v d x) * (w e * v e x)) ≤
        (if d = e then M * w d else 0) + E d e) :
    (good.card : ℝ) ≤ M / (∑ d ∈ D, w d) +
      (∑ d ∈ D, ∑ e ∈ D, E d e) / (∑ d ∈ D, w d)^2 := by
  let G := ∑ d ∈ D, w d
  have hh : (good.card : ℝ) * G^2 ≤ M * G + ∑ d ∈ D, ∑ e ∈ D, E d e := by
    calc
      _ = ∑ x ∈ good, (∑ d ∈ D, w d * v d x)^2 := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro x hx
        congr 1
        exact sum_congr rfl fun d hd => by rw [hgood x hx d hd, mul_one]
      _ ≤ ∑ x ∈ S, (∑ d ∈ D, w d * v d x)^2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = ∑ d ∈ D, ∑ e ∈ D, ∑ x ∈ S, (w d * v d x) * (w e * v e x) := by
        simp only [sq, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ d ∈ D, ∑ e ∈ D, ((if d = e then M * w d else 0) + E d e) :=
        sum_le_sum fun d hd => sum_le_sum fun e he => hpair d hd e he
      _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq]
        congr 1
        unfold G
        rw [mul_sum]
        exact sum_congr rfl fun d hd => by simp [hd]
  have hG' : 0 < G := hG
  change _ ≤ M / G + _ / G^2
  rw [show M / G = M*G/G^2 by field_simp, ← add_div]
  exact (le_div_iff₀ (by positivity)).mpr hh

theorem factor_cancellation {A B H g T X Y : ℝ}
    (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) :
    (A/(g*H)) * (B/(g*H)) * (T/g) * (H*g) * (X*Y) =
      A*B*T*X*Y/(H*g^2) := by field_simp

#print axioms line_invariant
#print axioms finite_upper
#print axioms factor_cancellation
end TriangleSieve

namespace TriangleSieve
open Finset

noncomputable def localWeight (l : ℝ) (bad : Prop) [Decidable bad] :=
  if bad then 1 - l/2 else 1

theorem local_stats {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (a b p q : K) (ha : a ≠ 0) (hb : b ≠ 0) (hd : a*q-b*p ≠ 0) :
    let l := (Fintype.card K : ℝ)
    let v := fun k : K => localWeight l ((p+a*k)*(q+b*k) = 0)
    (∑ k, v k) = 0 ∧ (∑ k, (v k)^2) = l * (l-2)/2 := by
  let S := univ.filter fun k : K => (p+a*k)*(q+b*k) = 0
  have hs : S.card = 2 := two_roots a b p q ha hb hd
  let l := (Fintype.card K : ℝ)
  let v := fun k : K => localWeight l ((p+a*k)*(q+b*k) = 0)
  have hi (f : ℝ → ℝ) : (∑ k, f (v k)) =
      l*f 1 + 2*(f (1-l/2) - f 1) := by
    calc
      _ = ∑ k : K, (f 1 + if (p+a*k)*(q+b*k) = 0 then f (1-l/2) - f 1 else 0) := by
        apply sum_congr rfl
        intro k _
        unfold v localWeight
        split <;> ring
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, hs,
          nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        rfl
  constructor
  · convert hi (fun x => x) using 1
    ring
  · convert hi (fun x => x^2) using 1
    unfold l
    ring

theorem truncated_mass {ι : Type*} (S : Finset ι) (w size : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∀ i ∈ S, 0 ≤ size i)
    {L : ℝ} (hL : 0 < L)
    (hmean : (∑ i ∈ S, w i * size i) ≤ (∑ i ∈ S, w i) * L / 2) :
    (∑ i ∈ S, w i) / 2 ≤ ∑ i ∈ S.filter (fun i => size i ≤ L), w i := by
  let A := S.filter (fun i => size i ≤ L)
  let B := S.filter (fun i => ¬size i ≤ L)
  have hb : (∑ i ∈ B, w i) * L ≤ (∑ i ∈ S, w i) * L / 2 := by
    rw [sum_mul]
    apply le_trans _ hmean
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show B ⊆ S from filter_subset _ _)
      (fun i hi _ => mul_nonneg (hw i hi) (hs i hi)))
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,hgt⟩ := mem_filter.mp hi
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hgt) (hw i hi)
  have heq : (∑ i ∈ A, w i) + (∑ i ∈ B, w i) = ∑ i ∈ S, w i :=
    sum_filter_add_sum_filter_not S _ _
  change _ ≤ ∑ i ∈ A, w i
  apply le_of_mul_le_mul_right _ hL
  nlinarith [congrArg (· * L) heq]

#print axioms local_stats
#print axioms truncated_mass
end TriangleSieve

namespace TriangleSieve
open Finset

theorem local_pair {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (a b p q : K) (ha : a ≠ 0) (hb : b ≠ 0) (hd : a*q-b*p ≠ 0)
    (hsize : 2 < Fintype.card K) (i j : Bool) :
    let l := (Fintype.card K : ℝ)
    let u := 2 / (l-2)
    let v := fun k : K => localWeight l ((p+a*k)*(q+b*k) = 0)
    (∑ k, (if i then u * v k else 1) * (if j then u * v k else 1)) =
      if i = j then l * (if i then u else 1) else 0 := by
  obtain ⟨h₁,h₂⟩ := local_stats a b p q ha hb hd
  have hl : 0 < (Fintype.card K : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hsize)
  dsimp only
  cases i <;> cases j
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ← mul_sum, h₁, mul_zero]

  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, ← mul_sum, h₁, mul_zero]
    simp
  · simp only [↓reduceIte, ← sq, mul_pow, ← mul_sum, h₂]
    field_simp

theorem product_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ι → Type*} [∀ i, Fintype (K i)]
    (v : ∀ i, Bool → K i → ℝ) (w : ι → Bool → ℝ)
    (h : ∀ i s t, (∑ x, v i s x * v i t x) =
      if s = t then (Fintype.card (K i):ℝ) * w i s else 0)
    (d e : ι → Bool) :
    (∑ x : ∀ i, K i, (∏ i, v i (d i) (x i)) * (∏ i, v i (e i) (x i))) =
      if d = e then (∏ i, (Fintype.card (K i):ℝ)) * ∏ i, w i (d i) else 0 := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => v i (d i) x * v i (e i) x)]
  by_cases he : d = e
  · subst e
    simp [h]
  · rw [ite_eq_right he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ i) (by rw [h, ite_eq_right hi])

#print axioms local_pair
#print axioms product_pair
end TriangleSieve

namespace TriangleSieve
open Finset

theorem interval_sieve {ι α : Type*} [DecidableEq ι] (S good : Finset α)
    (hsub : good ⊆ S) (D : Finset ι) (v : ι → α → ℝ) (w : ι → ℝ)
    (M z : ℝ) (hz : 0 ≤ z) (hc : (D.card:ℝ) ≤ z)
    (hgood : ∀ x ∈ good, ∀ d ∈ D, v d x = 1)
    (hG : 1 ≤ ∑ d ∈ D, w d)
    (hpair : ∀ d ∈ D, ∀ e ∈ D,
      (∑ x ∈ S, (w d * v d x) * (w e * v e x)) ≤
        (if d = e then M * w d else 0) + 2*z^4) :
    (good.card : ℝ) ≤ M / (∑ d ∈ D, w d) + 2*z^6 := by
  have h := finite_upper S good hsub D v w M (fun _ _ => 2*z^4) hgood
    (by linarith) hpair
  apply h.trans
  apply add_le_add le_rfl
  simp only [sum_const, nsmul_eq_mul]
  calc
    _ ≤ (D.card : ℝ) * (D.card * (2*z^4)) :=
      div_le_self (by positivity) (one_le_pow₀ hG)
    _ ≤ z * (z * (2*z^4)) := by gcongr
    _ = _ := by ring

#print axioms interval_sieve
end TriangleSieve

