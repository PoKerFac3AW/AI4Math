import BluePrune
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical BlueMobius
open scoped ArithmeticFunction.Moebius
namespace TriangleSpectrum
noncomputable section

def subw (N p d : ℕ) : ℝ := if p ∣ d then selbergW N d else 0
def multset (N p : ℕ) := (Icc 1 N).filter (fun q => p ∣ q)
def back (N p u : ℕ) := trueCoeff N (p*u)
def spike (N p n : ℕ) : ℝ :=
  if p ∣ n then if n/p=1 then Real.log ((N:ℝ)/p) else ArithmeticFunction.vonMangoldt (n/p) else 0

lemma subw_inside (N p q : ℕ) (hd : p ∣ q) :
    coeff N (subw N p) q = trueCoeff N q := by
  unfold trueCoeff coeff
  refine sum_congr rfl fun d hd' => ?_
  by_cases t : q ∣ d
  · simp [t,subw,hd.trans t]
  · simp [t]

lemma subw_outside (N p q : ℕ) (hp : p.Prime) (hd : ¬p ∣ q) :
    coeff N (subw N p) q = back N p q := by
  unfold back trueCoeff coeff
  refine sum_congr rfl fun d hd' => ?_
  have e : p*q ∣ d ↔ p ∣ d ∧ q ∣ d := by
    exact ⟨fun t => ⟨(dvd_mul_right p q).trans t,(dvd_mul_left q p).trans t⟩,
      fun t => (hp.coprime_iff_not_dvd.mpr hd).mul_dvd_of_dvd_of_dvd t.1 t.2⟩
  by_cases u : p ∣ d <;> simp [subw,e,u]

lemma back_zero (N p q : ℕ) (hp : 0 < p) (hq : N/p < q) : back N p q = 0 := by
  unfold back trueCoeff coeff
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨a,b⟩ := mem_Icc.mp hd
  rw [ite_eq_right]
  intro t
  have v := (Nat.le_of_dvd a t).trans b
  exact (not_le.mpr hq) ((Nat.le_div_iff_mul_le hp).mpr (by rwa [Nat.mul_comm]))

lemma approx_rat (Q n : ℕ) (b : ℕ → ℂ) :
    approxW Q b n = ∑ q ∈ Icc 1 Q, (b q * ratSum q n).re := by
  unfold approxW fareyPairs
  rw [sum_biUnion,Complex.re_sum]
  · refine sum_congr rfl fun q _ => ?_
    rw [sum_image (fun a _ b _ e => (Prod.mk.inj e).2),ratSum,mul_sum]
    rfl
  · intro q _ r _ hqr
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,he⟩ := mem_image.mp hy
    exact hqr (Prod.mk.inj he).1.symm

def atom (N q n : ℕ) : ℝ := (trueCoeff N q * ratSum q n).re

lemma split_approx (N p n : ℕ) (hp : p.Prime) (hs : N < p^2) :
    approxW N (coeff N (subw N p)) n =
      (∑ q ∈ multset N p, atom N q n) + approxW (N/p) (back N p) n := by
  rw [approx_rat,approx_rat,← sum_filter_add_sum_filter_not _ (fun q => p ∣ q)]
  congr 1
  · exact sum_congr rfl fun q hq => by rw [subw_inside N p q (mem_filter.mp hq).2,atom]
  · have sub : Icc 1 (N/p) ⊆ (Icc 1 N).filter (fun q => ¬p ∣ q) := by
      intro q hq
      obtain ⟨a,b⟩ := mem_Icc.mp hq
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b.trans (Nat.div_le_self _ _)⟩,
        hp.coprime_iff_not_dvd.mp (ps_coprime _ _ _ hp hs hq)⟩
    symm
    apply Eq.trans _ (sum_subset sub ?_)
    · refine sum_congr rfl fun q hq => ?_
      rw [subw_outside N p q hp (mem_filter.mp (sub hq)).2]
    · intro q hq hm
      rw [subw_outside N p q hp (mem_filter.mp hq).2,
        back_zero _ _ _ hp.pos (by have := (mem_Icc.mp (mem_filter.mp hq).1).1; simp at hm;omega),
        zero_mul,Complex.zero_re]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.split_approx
