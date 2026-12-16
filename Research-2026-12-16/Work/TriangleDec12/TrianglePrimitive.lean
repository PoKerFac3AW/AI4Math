import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic

open Finset ArithmeticFunction
namespace TrianglePrimitive
noncomputable section

def labels (P n : ℕ) := n.properDivisors.filter (P < ·)
def slice (P n d : ℕ) : ℝ :=
  ∑ a ∈ labels P n, if d ∣ n/a then vonMangoldt a else 0

theorem complete (P n d : ℕ) (hn : 0 < n) (hd : 1 < d) (h : d ∣ n) :
    slice P n d = Real.log ((n/d : ℕ):ℝ) - ∑ a ∈ (n/d).divisors.filter (· ≤ P), vonMangoldt a := by
  have he : ((labels P n).filter fun a => d ∣ n/a) = (n/d).divisors.filter (P < ·) := by
    ext a
    simp only [labels, mem_filter, Nat.mem_properDivisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨ha,_⟩,hp⟩,hh⟩
      have heq : a * d ∣ n := by
        obtain ⟨b,hb⟩ := hh
        exact ⟨b, by rw [mul_assoc, ← hb, Nat.mul_div_cancel' ha]⟩
      exact ⟨⟨(Nat.dvd_div_iff_mul_dvd h).mpr (by rwa [mul_comm]), (Nat.div_pos (Nat.le_of_dvd hn h) (by omega)).ne'⟩,hp⟩
    · rintro ⟨⟨ha,h0⟩,hp⟩
      have had := (Nat.dvd_div_iff_mul_dvd h).mp ha
      have han := dvd_trans (dvd_mul_left a d) had
      exact ⟨⟨⟨han,(Nat.le_of_dvd (Nat.pos_of_ne_zero h0) ha).trans_lt (Nat.div_lt_self hn hd)⟩,hp⟩,
        (Nat.dvd_div_iff_mul_dvd han).mpr (by rwa [mul_comm])⟩
  unfold slice
  rw [← sum_filter, he]
  have ht := vonMangoldt_sum (n := n/d)
  rw [← sum_filter_add_sum_filter_not _ (fun a => a ≤ P)] at ht
  simp only [not_le] at ht
  linarith

theorem mob (u v M : ℕ) (hu : 0 < u) (hm : u ≤ M) :
    (∑ d ∈ Icc 1 M, if d ∣ u ∧ d ∣ v then (moebius d : ℝ) else 0) =
      if u.Coprime v then 1 else 0 := by
  have hg := Nat.gcd_pos_of_pos_left v hu
  have he : ((Icc 1 M).filter fun d => d ∣ u ∧ d ∣ v) = (u.gcd v).divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.2,hg.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hu,
      (Nat.le_of_dvd hu h.1.1).trans hm⟩,h.1⟩⟩
  rw [← sum_filter, he]
  have hh := congrArg (fun f : ArithmeticFunction ℤ => f (u.gcd v)) moebius_mul_coe_zeta
  rw [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hh
  simpa [Nat.Coprime] using congrArg (fun x : ℤ => (x:ℝ)) hh

def primitive (P n m : ℕ) : ℝ :=
  ∑ a ∈ labels P n, ∑ b ∈ labels P m,
    if (n/a).Coprime (m/b) then vonMangoldt a * vonMangoldt b else 0

theorem inversion (P n m M : ℕ) (hn : 0 < n) (hm : n ≤ M) :
    primitive P n m = ∑ d ∈ Icc 1 M, (moebius d : ℝ) * (slice P n d * slice P m d) := by
  unfold primitive slice
  simp only [sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := Icc 1 M)]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm (s := Icc 1 M)]
  refine sum_congr rfl fun b _ => ?_
  have had := (Nat.mem_properDivisors.mp (mem_filter.mp ha).1).1
  have ht := mob (n/a) (m/b) M (Nat.div_pos (Nat.le_of_dvd hn had)
    (Nat.pos_of_dvd_of_pos had hn)) ((Nat.div_le_self _ _).trans hm)
  have he : (if (n/a).Coprime (m/b) then vonMangoldt a * vonMangoldt b else 0) =
      (if (n/a).Coprime (m/b) then (1:ℝ) else 0) * (vonMangoldt a * vonMangoldt b) := by
    split <;> simp
  rw [he, ← ht, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : d ∣ n/a <;> by_cases k : d ∣ m/b <;> simp [h,k]

def mass (P n : ℕ) := ∑ a ∈ labels P n, vonMangoldt a

def reduced (P n d : ℕ) : ℝ := if d ∣ n then
  Real.log ((n/d : ℕ):ℝ) - ∑ a ∈ (n/d).divisors.filter (· ≤ P), vonMangoldt a else 0

theorem restrict_slice (P n d : ℕ) (hn : 0 < n) (hd : 1 < d) :
    slice P n d = reduced P n d := by
  unfold reduced
  split
  · exact complete P n d hn hd ‹_›
  · rename_i h
    refine sum_eq_zero fun a ha => ite_eq_right fun hh => h ?_
    have had := (Nat.mem_properDivisors.mp (mem_filter.mp ha).1).1
    exact dvd_trans hh ⟨a, (Nat.div_mul_cancel had).symm⟩

theorem split_pair (P n m M : ℕ) (hn : 0 < n) (hm : 0 < m) (hle : n ≤ M) :
    mass P n * mass P m = primitive P n m -
      ∑ d ∈ Icc 2 M, (moebius d : ℝ) * (reduced P n d * reduced P m d) := by
  have he : Icc 1 M = insert 1 (Icc 2 M) := by
    ext a; simp only [mem_insert, mem_Icc]; omega
  have hs (x : ℕ) : slice P x 1 = mass P x := by simp [slice,mass]
  rw [inversion P n m M hn hle, he, sum_insert (by simp), hs, hs]
  simp only [moebius_apply_one, Int.cast_one, one_mul]
  have eq : (∑ d ∈ Icc 2 M, (moebius d : ℝ) * (slice P n d * slice P m d)) =
      ∑ d ∈ Icc 2 M, (moebius d : ℝ) * (reduced P n d * reduced P m d) := by
    refine sum_congr rfl fun d hd => ?_
    have hd' : 1 < d := (mem_Icc.mp hd).1
    rw [restrict_slice P n d hn hd', restrict_slice P m d hm hd']
  rw [eq, add_sub_cancel_right]

theorem signed_kernel (P M : ℕ) (K : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 M, ∑ m ∈ Icc 1 M, K n m * (mass P n * mass P m)) =
    (∑ n ∈ Icc 1 M, ∑ m ∈ Icc 1 M, K n m * primitive P n m) -
    ∑ d ∈ Icc 2 M, (moebius d : ℝ) *
      ∑ n ∈ Icc 1 M, ∑ m ∈ Icc 1 M, K n m * (reduced P n d * reduced P m d) := by
  simp only [mul_sum]
  rw [sum_comm (s := Icc 2 M), ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm (s := Icc 2 M), ← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [split_pair P n m M (mem_Icc.mp hn).1 (mem_Icc.mp hm).1 (mem_Icc.mp hn).2,
    mul_sub, mul_sum]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  ring

theorem support (P n m d : ℕ) (hn : 0 < n) (hm : 0 < m) (hd : 1 < d)
    (h : reduced P n d * reduced P m d ≠ 0) :
    d ∣ n+m ∧ 2 * d * (P+1) ≤ n+m := by
  have aux (x : ℕ) (hx : 0 < x) (hh : reduced P x d ≠ 0) : d ∣ x ∧ d*(P+1) ≤ x := by
    have hdvd : d ∣ x := by by_contra h'; simp [reduced,h'] at hh
    refine ⟨hdvd, ?_⟩
    rw [← restrict_slice P x d hx hd] at hh
    obtain ⟨a,ha,hv⟩ := exists_ne_zero_of_sum_ne_zero hh
    have had := (Nat.mem_properDivisors.mp (mem_filter.mp ha).1).1
    have hda : d ∣ x/a := by by_contra h'; simp [h'] at hv
    have hle := Nat.le_of_dvd hx ((Nat.dvd_div_iff_mul_dvd had).mp hda)
    rw [mul_comm] at hle
    exact (Nat.mul_le_mul_left d (mem_filter.mp ha).2).trans hle
  obtain ⟨ha,hx⟩ := aux n hn (left_ne_zero_of_mul h)
  obtain ⟨hb,hy⟩ := aux m hm (right_ne_zero_of_mul h)
  exact ⟨dvd_add ha hb, by nlinarith⟩

end
end TrianglePrimitive
#print axioms TrianglePrimitive.complete
#print axioms TrianglePrimitive.mob
#print axioms TrianglePrimitive.inversion
#print axioms TrianglePrimitive.restrict_slice
#print axioms TrianglePrimitive.split_pair
#print axioms TrianglePrimitive.signed_kernel
#print axioms TrianglePrimitive.support
