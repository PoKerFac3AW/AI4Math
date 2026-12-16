import BlueTrueTail
open Finset Filter MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueShellEnumeration
noncomputable section
set_option maxHeartbeats 1200000

lemma finite (Z : ZetaZeroEnumeration) (T : ℝ) : {n | |(Z.zero n).im| ≤ T}.Finite := by
  apply (Z.finite_norm_le (1+T)).subset
  intro n hn
  change |(Z.zero n).im| ≤ T at hn
  have h := mem_criticalStripZeros.mp (Z.mem_strip n)
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
    (by rw [abs_of_pos h.2.1];exact h.2.2.le) hn)

def cut (Z : ZetaZeroEnumeration) (M : ℕ) := (finite Z ((2:ℝ)^M)).toFinset
def shell (Z : ZetaZeroEnumeration) (t : ℕ) :=
  (cut Z (t+1)).filter fun n => (2:ℝ)^t < (Z.zero n).im
def lower (Z : ZetaZeroEnumeration) (t : ℕ) :=
  (cut Z (t+1)).filter fun n => (Z.zero n).im < -((2:ℝ)^t)

@[simp] lemma mem_cut (Z : ZetaZeroEnumeration) (M n : ℕ) :
    n ∈ cut Z M ↔ |(Z.zero n).im| ≤ (2:ℝ)^M := by simp [cut]

lemma valid (Z : ZetaZeroEnumeration) :
    ∀ t : ℕ, ∀ i ∈ shell Z t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t := by
  intro t i hi
  obtain ⟨h,h'⟩ := mem_filter.mp hi
  rw [mem_cut,pow_succ'] at h
  exact ⟨h'.le,(le_abs_self _).trans h⟩

lemma grows (Z : ZetaZeroEnumeration) : Tendsto (cut Z) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  have h : Tendsto (fun m : ℕ => (2:ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [h.eventually (eventually_ge_atTop (∑ n ∈ s, |(Z.zero n).im|))] with m hm
  intro n hn
  rw [mem_cut]
  exact (single_le_sum (f := fun i => |(Z.zero i).im|) (fun _ _ => abs_nonneg _) hn).trans hm

lemma partition (Z : ZetaZeroEnumeration) (t : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ cut Z (t+1), f n = ∑ n ∈ cut Z t, f n +
      ∑ n ∈ shell Z t, f n + ∑ n ∈ lower Z t, f n := by
  have ht : 0 < (2:ℝ)^t := by positivity
  have he : cut Z (t+1) = cut Z t ∪ shell Z t ∪ lower Z t := by
    ext n
    simp only [mem_union,mem_cut,shell,lower,mem_filter,pow_succ',abs_le]
    constructor
    · intro h
      rcases lt_or_ge ((2:ℝ)^t) (Z.zero n).im with h1|h1
      · exact Or.inl (Or.inr ⟨h,h1⟩)
      rcases lt_or_ge (Z.zero n).im (-((2:ℝ)^t)) with h2|h2
      · exact Or.inr ⟨h,h2⟩
      exact Or.inl (Or.inl ⟨h2,h1⟩)
    · rintro ((⟨h1,h2⟩|⟨h,_⟩)|⟨h,_⟩)
      · constructor <;>linarith
      · exact h
      · exact h
  have hd : Disjoint (cut Z t) (shell Z t) := by
    rw [disjoint_left]
    intro n hn hn'
    exact ((mem_filter.mp hn').2).not_ge (abs_le.mp ((mem_cut _ _ _).mp hn)).2
  have hd' : Disjoint (cut Z t ∪ shell Z t) (lower Z t) := by
    rw [disjoint_left]
    intro n hn hn'
    have h := (mem_filter.mp hn').2
    rcases mem_union.mp hn with h1|h1
    · exact h.not_ge (abs_le.mp ((mem_cut _ _ _).mp h1)).1
    · linarith [(mem_filter.mp h1).2]
  rw [he,sum_union hd',sum_union hd]

#print axioms partition
#print axioms grows
end
end BlueShellEnumeration
