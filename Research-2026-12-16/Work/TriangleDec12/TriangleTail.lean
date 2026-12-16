import Mathlib
open Finset ArithmeticFunction
namespace TriangleTail
noncomputable section

def small (P n : ℕ) : ℝ :=
  ∑ d ∈ n.properDivisors.filter (· ≤ P), vonMangoldt d

def tail (P n : ℕ) : ℝ :=
  ∑ d ∈ n.properDivisors.filter (P < ·), vonMangoldt d

theorem partition (P n : ℕ) :
    vonMangoldt n - 1 + small P n = Real.log n - 1 - tail P n := by
  by_cases hn : n = 0
  · simp [hn, small, tail]
  have h := vonMangoldt_sum (n := n)
  rw [← Nat.cons_self_properDivisors hn, sum_cons,
      ← sum_filter_add_sum_filter_not _ (fun d => d ≤ P)] at h
  simp only [not_le] at h
  unfold small tail
  linarith

theorem proper_factor (P n d : ℕ) (h : d ∈ n.properDivisors.filter (P < ·)) :
    ∃ u : ℕ, 2 ≤ u ∧ u * (P+1) ≤ n ∧ n = u*d := by
  obtain ⟨hd,hp⟩ := mem_filter.mp h
  obtain ⟨⟨u,hu⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
  refine ⟨u, ?_, ?_, hu.trans (Nat.mul_comm _ _)⟩
  · by_contra! h
    interval_cases u <;> simp_all
  · rw [hu, Nat.mul_comm d u]
    exact Nat.mul_le_mul_left u hp

theorem two_factor_budget {P n a b : ℕ} (ha : a ∈ n.properDivisors.filter (P < ·))
    (hb : b ∈ n.properDivisors.filter (P < ·)) (hab : Nat.Coprime a b) :
    ∃ u : ℕ, 1 ≤ u ∧ u * (P+1)^2 ≤ n ∧ n = u*(a*b) := by
  obtain ⟨hda,hpa⟩ := mem_filter.mp ha
  obtain ⟨hdb,hpb⟩ := mem_filter.mp hb
  obtain ⟨hda',hlt⟩ := Nat.mem_properDivisors.mp hda
  obtain ⟨u,hu⟩ := hab.mul_dvd_of_dvd_of_dvd hda' (Nat.mem_properDivisors.mp hdb).1
  refine ⟨u, ?_, ?_, hu.trans (Nat.mul_comm _ _)⟩
  · by_contra! h
    have : u = 0 := by omega
    simp_all
  · rw [hu, Nat.mul_comm (a*b) u, sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hpa hpb)

theorem no_three {P n a b c : ℕ} (hn : n < (P+1)^3)
    (ha : a ∈ n.properDivisors.filter (P < ·))
    (hb : b ∈ n.properDivisors.filter (P < ·))
    (hc : c ∈ n.properDivisors.filter (P < ·))
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c) : False := by
  obtain ⟨u,_,_,hu⟩ := two_factor_budget ha hb hab
  obtain ⟨hd,hpc⟩ := mem_filter.mp hc
  obtain ⟨hd',hlt⟩ := Nat.mem_properDivisors.mp hd
  have hdvd : a*b*c ∣ n := (hac.mul_left hbc).mul_dvd_of_dvd_of_dvd
    (by rw [hu]; exact dvd_mul_left _ _) hd'
  have hle : (P+1)^3 ≤ a*b*c := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (mem_filter.mp ha).2 (mem_filter.mp hb).2) hpc
  exact hn.not_ge (hle.trans (Nat.le_of_dvd (by omega) hdvd))

#print axioms partition
#print axioms proper_factor
#print axioms two_factor_budget
#print axioms no_three
end
end TriangleTail

namespace TriangleTail
noncomputable section

def primesAbove (P n : ℕ) :=
  (n.properDivisors.filter (P < ·)).filter Nat.Prime

def higher (P n : ℕ) : ℝ :=
  ∑ d ∈ (n.properDivisors.filter (P < ·)).filter (fun d => ¬ Nat.Prime d), vonMangoldt d

def primeMass (P n : ℕ) : ℝ := ∑ p ∈ primesAbove P n, Real.log p

theorem prime_count {P n : ℕ} (hn : n < (P+1)^3) :
    (primesAbove P n).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  obtain ⟨ha,pa⟩ := mem_filter.mp ha
  obtain ⟨hb,pb⟩ := mem_filter.mp hb
  obtain ⟨hc,pc⟩ := mem_filter.mp hc
  exact no_three hn ha hb hc ((Nat.coprime_primes pa pb).mpr hab)
    ((Nat.coprime_primes pa pc).mpr hac) ((Nat.coprime_primes pb pc).mpr hbc)

theorem prime_mass_square {P n : ℕ} (hn : n < (P+1)^3) :
    primeMass P n ^ 2 ≤ 2 * ∑ p ∈ primesAbove P n, (Real.log p)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (primesAbove P n) (fun _ => (1:ℝ))
    (fun p => Real.log p)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast prime_count hn) (by positivity))

theorem tail_split (P n : ℕ) : tail P n = primeMass P n + higher P n := by
  unfold tail
  rw [← sum_filter_add_sum_filter_not _ Nat.Prime]
  congr 1
  exact sum_congr rfl fun p hp => vonMangoldt_apply_prime (mem_filter.mp hp).2

def band (s : Finset ℕ) (w : ℕ → ℂ) (f : ℕ → ℝ) :=
  ∑ n ∈ s, (f n : ℂ) * w n

theorem band_decomposition (P : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) :
    band s w (fun n => vonMangoldt n - 1) + band s w (small P) =
    band s w (fun n => Real.log n - 1) - band s w (primeMass P) - band s w (higher P) := by
  unfold band
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [← add_mul, ← Complex.ofReal_add, partition, tail_split]
  push_cast
  ring

theorem signed_square (P : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) :
    let X := band s w (fun n => vonMangoldt n - 1)
    let A := band s w (small P)
    let B := band s w (fun n => Real.log n - 1) - band s w (higher P)
    let R := band s w (primeMass P)
    X^2 = R^2 + B*(B-2*R) - 2*X*A - A^2 := by
  dsimp only
  have h := band_decomposition P s w
  linear_combination
    (band s w (fun n => vonMangoldt n - 1) + band s w (small P) +
     band s w (fun n => Real.log n - 1) - band s w (primeMass P) - band s w (higher P)) * h

#print axioms prime_count
#print axioms prime_mass_square
#print axioms tail_split
#print axioms band_decomposition
#print axioms signed_square
end
end TriangleTail

namespace TriangleTail
noncomputable section

def paired (P M p : ℕ) := (range (M+1)).filter fun a =>
  p ∈ primesAbove P a ∧ p ∈ primesAbove P (M-a)

theorem common_prime {P M p a : ℕ} (h : a ∈ paired P M p) :
    p ∈ primesAbove P M ∧ p ∣ a := by
  obtain ⟨ha,h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨h₁,hp⟩ := mem_filter.mp h₁
  obtain ⟨hd,hl⟩ := mem_filter.mp h₁
  obtain ⟨hdiv,hlt⟩ := Nat.mem_properDivisors.mp hd
  have hdiv' := (Nat.mem_properDivisors.mp (mem_filter.mp (mem_filter.mp h₂).1).1).1
  have ha' : a ≤ M := Nat.le_of_lt_succ (mem_range.mp ha)
  have hm : p ∣ M := by simpa [Nat.add_sub_of_le ha'] using dvd_add hdiv hdiv'
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_properDivisors.mpr
    ⟨hm, hlt.trans_le ha'⟩,hl⟩,hp⟩,hdiv⟩

theorem paired_count (P M p : ℕ) : (paired P M p).card ≤ M / (P+1) := by
  let f (a : ℕ) := a / p
  have h₁ (a : ℕ) (ha : a ∈ paired P M p) : f a * p = a :=
    Nat.div_mul_cancel (common_prime ha).2
  have hm : Set.MapsTo f (↑(paired P M p)) (↑(Icc 1 (M/(P+1)))) := by
    intro a ha
    have h := (mem_filter.mp ha).2.1
    obtain ⟨hd,hp⟩ := mem_filter.mp (mem_filter.mp h).1
    have hlt := (Nat.mem_properDivisors.mp hd).2
    have hle := mem_range.mp (mem_filter.mp ha).1
    have he := h₁ a ha
    apply mem_Icc.mpr
    constructor
    · by_contra! hzero
      have hz : f a = 0 := by omega
      rw [hz, zero_mul] at he
      omega
    · apply (Nat.le_div_iff_mul_le (by omega : 0 < P+1)).mpr
      exact (Nat.mul_le_mul_left _ hp).trans (he.le.trans (by omega))
  have hi : Set.InjOn f (↑(paired P M p)) := by
    intro a ha b hb he
    exact (h₁ a ha).symm.trans ((congrArg (· * p) he).trans (h₁ b hb))
  simpa using card_le_card_of_injOn f hm hi

theorem diagonal_count {M P : ℕ} (hM : M < (P+1)^3) :
    (∑ p ∈ primesAbove P M, (paired P M p).card) ≤ 2 * (M / (P+1)) := by
  calc
    _ ≤ ∑ _p ∈ primesAbove P M, M / (P+1) := sum_le_sum fun p _ => paired_count P M p
    _ = (primesAbove P M).card * (M / (P+1)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (prime_count hM)

#print axioms common_prime
#print axioms paired_count
#print axioms diagonal_count
end
end TriangleTail

namespace TriangleTail
theorem separated {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (ha : 0 < a) (hlt : a < p) :
    1 ≤ |(a:ℝ)*q - (b:ℝ)*p| := by
  have hne' : a*q ≠ b*p := by
    intro h
    have hd : p ∣ a*q := h.symm ▸ dvd_mul_left p b
    exact hlt.not_ge (Nat.le_of_dvd ha (((Nat.coprime_primes hp hq).mpr hne).dvd_mul_right.mp hd))
  rcases lt_or_gt_of_ne hne' with h | h
  · have h' : (a:ℝ)*q+1 ≤ (b:ℝ)*p := by exact_mod_cast h
    exact le_trans (by linarith : (1:ℝ) ≤ -((a:ℝ)*q - b*p)) (neg_le_abs _)
  · have h' : (b:ℝ)*p+1 ≤ (a:ℝ)*q := by exact_mod_cast h
    exact le_trans (by linarith : (1:ℝ) ≤ (a:ℝ)*q - b*p) (le_abs_self _)

theorem disjoint_packets {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (ha : 0 < a) (hlt : a < p)
    (x N R : ℝ) (hN : 0 ≤ N) (hsp : 2*R*(p:ℝ)*q < N)
    (hleft : |N*((a:ℝ)/p) - x| ≤ R) (hright : |N*((b:ℝ)/q) - x| ≤ R) : False := by
  have hpp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hqq : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hdiff : |N*((a:ℝ)/p) - N*((b:ℝ)/q)| ≤ 2*R := by
    rw [abs_le] at hleft hright ⊢
    constructor <;> linarith
  have hi : N*((a:ℝ)*q-b*p) = (N*((a:ℝ)/p)-N*((b:ℝ)/q))*p*q := by field_simp
  have hh := mul_le_mul_of_nonneg_left (separated (b:=b) hp hq hne ha hlt) hN
  rw [mul_one, ← abs_of_nonneg hN, ← abs_mul, hi, abs_mul, abs_mul, abs_of_pos hpp, abs_of_pos hqq,
    abs_of_nonneg hN] at hh
  exact hsp.not_ge (hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdiff hpp.le) hqq.le))

theorem solution_spacing {p q a b M : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hab : a < b) (hb : b ≤ M) (ha : p ∣ a) (hb' : p ∣ b)
    (hqa : q ∣ M-a) (hqb : q ∣ M-b) : p*q ≤ b-a := by
  have hd := Nat.dvd_sub hqa hqb
  rw [show M-a-(M-b) = b-a by omega] at hd
  exact Nat.le_of_dvd (by omega) (((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub hb' ha) hd)

#print axioms separated
#print axioms disjoint_packets
#print axioms solution_spacing
end TriangleTail

namespace TriangleTail

def pairSolutions (M p q : ℕ) : Finset ℕ :=
  (range (M+1)).filter fun a => p ∣ a ∧ q ∣ M-a

theorem solution_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (M : ℕ) :
    (pairSolutions M p q).card ≤ M / (p*q) + 1 := by
  let f := fun a : ℕ => a / (p*q)
  have hm : Set.MapsTo f (↑(pairSolutions M p q)) (↑(range (M/(p*q)+1))) := by
    intro a ha
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1)))
  have hlt (a b : ℕ) (ha : a ∈ pairSolutions M p q)
      (hb : b ∈ pairSolutions M p q) (hab : a < b) : f a < f b := by
    obtain ⟨_,ha,hqa⟩ := mem_filter.mp ha
    obtain ⟨hbM,hb,hqb⟩ := mem_filter.mp hb
    have hsp := solution_spacing hp hq hne hab (Nat.le_of_lt_succ (mem_range.mp hbM))
      ha hb hqa hqb
    have hpos := Nat.mul_pos hp.pos hq.pos
    unfold f
    have hdiv := Nat.div_le_div_right (show a+p*q ≤ b by omega) (c:=p*q)
    rw [Nat.add_div_right _ hpos] at hdiv
    exact hdiv
  have hi : Set.InjOn f (↑(pairSolutions M p q)) := by
    intro a ha b hb he
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim ((hlt a b ha hb h).ne he)
    · exact h
    · exact False.elim ((hlt b a hb ha h).ne he.symm)
  simpa using card_le_card_of_injOn f hm hi

#print axioms solution_count
end TriangleTail

