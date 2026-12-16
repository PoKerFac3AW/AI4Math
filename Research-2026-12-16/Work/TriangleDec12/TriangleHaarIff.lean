import TriangleSelbergIntegral
import TriangleHaarScale
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def PrimeHaarBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
    |remainderH N L| ≤ K*N*(Real.log N)^2

def SharpBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N → |tri N raw raw| ≤ K*N*(Real.log N)^2

lemma comparison (C : ℝ) (hc : 0 ≤ C) (s : SelbergInput C) :
    ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
      |tri N raw raw - remainderH N L| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨D,hd,h⟩ := haar_integral
  refine ⟨24+21888*C+288*D,by positivity,?_⟩
  intro N L hn a
  exact (h N (cutoffH L) L C hn hc a.1 s).trans (haar_log_cost N L (by omega) a C D hc hd)

theorem sharp_iff (C : ℝ) (hc : 0 ≤ C) (s : SelbergInput C) :
    SharpBound ↔ PrimeHaarBound := by
  obtain ⟨K,hk,h⟩ := comparison C hc s
  constructor
  · rintro ⟨B,hb,b⟩
    refine ⟨B+K,by positivity,?_⟩
    intro N L hn a
    have e := abs_le.mp (h N L hn a)
    have d := abs_le.mp (b N (by omega))
    rw [abs_le]; constructor <;> linarith
  · rintro ⟨B,hb,b⟩
    refine ⟨B+K+2,by positivity,?_⟩
    intro N hn
    by_cases n : N = 2
    · subst N
      have e : tri 2 raw raw = 1 := by
        norm_num [tri,show Icc 1 2 = ({1,2}:Finset ℕ) by decide,raw]
      rw [e,abs_one]
      have l : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      nlinarith [mul_nonneg (add_nonneg hb.le hk.le) (sq_nonneg (Real.log 2))]
    have n3 : 3 ≤ N := by omega
    obtain ⟨L,a⟩ := choose_hscale N hn
    have e := abs_le.mp (h N L n3 a)
    have d := abs_le.mp (b N L n3 a)
    have z : 0 ≤ (N:ℝ)*(Real.log N)^2 := by positivity
    rw [abs_le]; constructor <;> linarith

theorem rh_haar_iff (input : RiemannHypothesis → ∃ C, 0 ≤ C ∧ SelbergInput C) :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → PrimeHaarBound) := by
  change (RiemannHypothesis → SharpBound) ↔ _
  constructor
  · intro h rh
    obtain ⟨C,hc,s⟩ := input rh
    exact (sharp_iff C hc s).mp (h rh)
  · intro h rh
    obtain ⟨C,hc,s⟩ := input rh
    exact (sharp_iff C hc s).mpr (h rh)

end
end TriangleSharp
#print axioms TriangleSharp.rh_haar_iff
#check TriangleSharp.rh_haar_iff
