import BlueMobius
import BlueShadow
open Finset TriangleSpectrum
open scoped ArithmeticFunction.Moebius Classical
namespace BlueMobius
noncomputable section

def avoid (s : Finset ℕ) (d : ℕ) : Prop := ∀ p ∈ s, ¬ p ∣ d
def ff (s : Finset ℕ) (x : ℝ) (d : ℕ) : ℝ :=
  if avoid s d then (μ d:ℝ)/d * Real.log (x/d) else 0
def ffSum (s : Finset ℕ) (N : ℕ) (x : ℝ) := ∑ d ∈ Icc 1 N, ff s x d

def ss (s : Finset ℕ) (d : ℕ) : ℝ :=
  if d.primeFactors ⊆ s then 1/(d:ℝ) else 0
def ssSum (s : Finset ℕ) (N : ℕ) := ∑ d ∈ Icc 1 N, ss s d

lemma avoid_ins (s : Finset ℕ) (d p : ℕ) :
    avoid (insert p s) d ↔ (¬ p ∣ d) ∧ avoid s d := by
  simp [avoid]

lemma avoid_mul (s : Finset ℕ) (d p : ℕ) (hp : p.Prime) (ha : p ∉ s)
    (hs : ∀ a ∈ s, a.Prime) : avoid s (p*d) ↔ avoid s d := by
  constructor
  · intro h a ham had
    exact h a ham (dvd_mul_of_dvd_right had p)
  · intro h a ham had
    rcases (hs a ham).dvd_mul.mp had with t|t
    · have := (Nat.prime_dvd_prime_iff_eq (hs a ham) hp).mp t
      exact ha (this ▸ ham)
    · exact h a ham t

lemma mu_prime_mul (p d : ℕ) (hp : p.Prime) :
    (μ (p*d):ℝ) = if p ∣ d then 0 else -(μ d:ℝ) := by
  by_cases h : p ∣ d
  · rw [ite_eq_left h]
    have hsf : ¬Squarefree (p*d) := fun e =>
      ((hp.coprime_iff_not_dvd).mp (Nat.coprime_of_squarefree_mul e)) h
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf,Int.cast_zero]
  · rw [ite_eq_right h,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr h),ArithmeticFunction.moebius_apply_prime hp]
    push_cast; ring

lemma ff_mul (s : Finset ℕ) (x : ℝ) (d p : ℕ) (hp : p.Prime) (ha : p ∉ s)
    (hs : ∀ a ∈ s, a.Prime) :
    ff s x (p*d) = -(1/(p:ℝ))*ff (insert p s) (x/p) d := by
  unfold ff
  rw [avoid_mul s d p hp ha hs,avoid_ins,mu_prime_mul p d hp,Nat.cast_mul,div_mul_eq_div_div]
  by_cases t : p ∣ d <;> by_cases e : avoid s d <;> simp [t,e]; ring

lemma ff_recur (s : Finset ℕ) (N p : ℕ) (x : ℝ) (hp : p.Prime) (ha : p ∉ s)
    (hs : ∀ a ∈ s, a.Prime) :
    ffSum (insert p s) N x = ffSum s N x + (1/(p:ℝ))*ffSum (insert p s) (N/p) (x/p) := by
  have total := sum_filter_add_sum_filter_not (Icc 1 N) (fun d => p ∣ d) (ff s x)
  rw [← mult_index N p hp.pos] at total
  have left : (∑ k ∈ Icc 1 (N/p), ff s x (p*k)) =
      -(1/(p:ℝ))*ffSum (insert p s) (N/p) (x/p) := by
    unfold ffSum; rw [mul_sum]
    exact sum_congr rfl fun i _ => ff_mul s x i p hp ha hs
  have right : (∑ d ∈ (Icc 1 N).filter (fun d => ¬p ∣ d), ff s x d) =
      ffSum (insert p s) N x := by
    rw [sum_filter,ffSum]
    refine sum_congr rfl fun i hi => ?_
    unfold ff; rw [avoid_ins]; split_ifs <;> tauto
  rw [left,right] at total
  change _ = ffSum s N x at total
  linarith

lemma ss_recur (s : Finset ℕ) (N p : ℕ) (hp : p.Prime) (ha : p ∉ s) :
    ssSum (insert p s) N = ssSum s N + (1/(p:ℝ))*ssSum (insert p s) (N/p) := by
  have total := sum_filter_add_sum_filter_not (Icc 1 N) (fun d => p ∣ d) (ss (insert p s))
  rw [← mult_index N p hp.pos] at total
  have left : (∑ k ∈ Icc 1 (N/p), ss (insert p s) (p*k)) =
      (1/(p:ℝ))*ssSum (insert p s) (N/p) := by
    unfold ssSum; rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi0 : 0 < i := (mem_Icc.mp hi).1
    have eq : (p*i).primeFactors ⊆ insert p s ↔ i.primeFactors ⊆ insert p s := by
      rw [Nat.primeFactors_mul hp.ne_zero hi0.ne',hp.primeFactors]
      simp only [singleton_union]
      exact ⟨fun h => (subset_insert _ _).trans h, fun h => insert_subset (mem_insert_self _ _) h⟩
    unfold ss; simp only [eq,Nat.cast_mul]; split <;> simp [one_div,mul_comm]
  have right : (∑ d ∈ (Icc 1 N).filter (fun d => ¬p ∣ d), ss (insert p s) d) =
      ssSum s N := by
    rw [sum_filter,ssSum]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have eq : d.primeFactors ⊆ s ↔ ¬p ∣ d ∧ d.primeFactors ⊆ insert p s := by
      constructor
      · intro h
        exact ⟨fun t => ha (h (Nat.mem_primeFactors.mpr ⟨hp,t,hd0.ne'⟩)),h.trans (subset_insert _ _)⟩
      · rintro ⟨h,e⟩ a ham
        rcases mem_insert.mp (e ham) with t|t
        · subst a; exact False.elim (h (Nat.mem_primeFactors.mp ham).2.1)
        · exact t
    unfold ss; simp only [eq]; split_ifs <;> tauto
  rw [left,right] at total
  exact total.symm.trans (add_comm _ _)

lemma scaled_floor (N p : ℕ) (x : ℝ) (hp : p.Prime) (low : N ≤ x) (hi : x < N+1) :
    ↑(N/p:ℕ) ≤ x/p ∧ x/p < ↑(N/p:ℕ)+1 := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [le_div_iff₀ hp0,div_lt_iff₀ hp0]
  refine ⟨le_trans (by exact_mod_cast Nat.div_mul_le_self N p) low, hi.trans_le ?_⟩
  rw [mul_comm]
  exact_mod_cast Nat.lt_mul_div_succ N hp.pos

theorem ff_smooth (s : Finset ℕ) (hs : ∀ a ∈ s, a.Prime) (N : ℕ) (x : ℝ)
    (low : N ≤ x) (hi : x < N+1) :
    |ffSum s N x| ≤ 7*ssSum s N := by
  induction s using Finset.induction_on generalizing N x with
  | empty =>
    by_cases h : N = 0
    · simp [h,ffSum,ssSum]
    have h1 : 1 ≤ ssSum ∅ N := by
      have mem : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl,Nat.pos_of_ne_zero h⟩
      have e := single_le_sum (f:=ss ∅) (s:=Icc 1 N)
        (fun k _ => by unfold ss; split <;> positivity) mem
      simpa [ssSum,ss] using e
    have e : ffSum ∅ N x = F N x := by simp [ffSum,ff,avoid,F]
    rw [e]; linarith [F_real N x low hi]
  | @insert p s ha ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ a ∈ s, a.Prime := fun a he => hs a (mem_insert_of_mem he)
    induction N using Nat.strong_induction_on generalizing x with
    | ind N rec =>
      by_cases h : N = 0
      · simp [h,ffSum,ssSum]
      rw [ff_recur s N p x hp ha hs',ss_recur s N p hp ha]
      apply (abs_add_le _ _).trans
      have h0 : (0:ℝ) < p := by exact_mod_cast hp.pos
      rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 1/p)]
      have step := scaled_floor N p x hp low hi
      have rr := rec (N/p) (Nat.div_lt_self (Nat.pos_of_ne_zero h) hp.one_lt) (x/p) step.1 step.2
      linarith [ih hs' N x low hi, mul_le_mul_of_nonneg_left rr (by positivity : (0:ℝ) ≤ 1/p)]

lemma avoid_iff (q d : ℕ) (hq : 0 < q) : avoid q.primeFactors d ↔ q.Coprime d := by
  constructor
  · intro h
    exact Nat.coprime_of_dvd (fun p hp hqp => h p (Nat.mem_primeFactors.mpr ⟨hp,hqp,hq.ne'⟩))
  · intro h p hp t
    obtain ⟨e,f,_⟩ := Nat.mem_primeFactors.mp hp
    exact (e.coprime_iff_not_dvd.mp (h.coprime_dvd_left f)) t

theorem coeff_formula (N q : ℕ) (hq : 0 < q) :
    coeff N (selbergW N) q =
      ↑(((μ q:ℝ)/q)*ffSum q.primeFactors (N/q) ((N:ℝ)/q)) := by
  let f := fun d : ℕ => selbergW N d / d
  have he : coeff N (selbergW N) q = ↑(∑ k ∈ Icc 1 (N/q), f (q*k)) := by
    rw [mult_index N q hq f,coeff,← sum_filter, Complex.ofReal_sum]
    refine sum_congr rfl fun d _ => ?_
    simp [f]
  rw [he,ffSum,mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  unfold f selbergW ff
  by_cases cp : q.Coprime k
  · rw [ite_eq_left ((avoid_iff q k hq).mpr cp),
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime cp,
      Nat.cast_mul,Int.cast_mul,div_mul_eq_div_div]
    ring
  · have hsf : ¬Squarefree (q*k) := fun h => cp (Nat.coprime_of_squarefree_mul h)
    rw [ite_eq_right (mt (avoid_iff q k hq).mp cp),ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    simp

theorem coeff_smooth (N q : ℕ) (hq : 0 < q) (_hqN : q ≤ N) :
    (q:ℝ) * ‖coeff N (selbergW N) q‖ ≤
      7 * ∑ m ∈ Icc 1 N, if radicalN m ∣ q then 1/(m:ℝ) else 0 := by
  have hp : (0:ℝ) < q := by positivity
  have hs : ∀ a ∈ q.primeFactors, a.Prime := fun _ h => (Nat.mem_primeFactors.mp h).1
  obtain ⟨l,u⟩ := floor_interval N q hq
  have bound := ff_smooth q.primeFactors hs (N/q) ((N:ℝ)/q) l u
  rw [coeff_formula N q hq,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hp,
    ← mul_assoc, mul_div_cancel₀ _ hp.ne']
  apply (mul_le_of_le_one_left (abs_nonneg _) (mu_unit q)).trans
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 7)
  have he : (∑ m ∈ Icc 1 N, if radicalN m ∣ q then 1/(m:ℝ) else 0) = ssSum q.primeFactors N := by
    unfold ssSum ss radicalN
    simp only [Nat.prod_primeFactors_dvd_iff hq.ne']
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_self _ _))
    (fun i _ _ => by unfold ss; split <;> positivity)

end
end BlueMobius
#print axioms BlueMobius.ff_smooth

#print axioms BlueMobius.coeff_smooth
