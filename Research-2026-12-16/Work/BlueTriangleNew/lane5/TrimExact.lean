import TrimBound
open Finset BlueCenteredPhysical
namespace TriangleSharp.BlueTrim
open BluePrimeGap BlueWide
noncomputable section
set_option maxHeartbeats 600000

def coreSum (N L : ℕ) := wide N L (stop N L) (near N (2^(stop N L)) (gap N L))

def CenterBound : Prop := ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 16 ≤ N → admissible N L →
  |coreSum N L| ≤ K*N*(Real.log N)^2

theorem RH_trim (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 16 ≤ N → admissible N L →
      |tri N raw raw - coreSum N L| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  obtain ⟨K,hk,g⟩ := arithmetic_transfer C 4000 hc.le (by norm_num) s
  refine ⟨K,hk,?_⟩
  intro N L hn a
  obtain ⟨b,c,d,e,f⟩ := params N L hn a
  exact g N L _ _ hn a (Nat.sub_le _ _) b c d e f

theorem trim_iff (rh : RiemannHypothesis) : SharpBound ↔ CenterBound := by
  obtain ⟨C,hc,t⟩ := RH_trim rh
  constructor
  · rintro ⟨K,hk,b⟩
    refine ⟨K+C,by positivity,?_⟩
    intro N L hn a
    have z := abs_le.mp (t N L hn a)
    have q := abs_le.mp (b N (by omega))
    rw [abs_le]; constructor <;> linarith
  · rintro ⟨K,hk,b⟩
    refine ⟨K+C+10^26,by positivity,?_⟩
    intro N hn
    by_cases u : 16 ≤ N
    · obtain ⟨L,a⟩ := choose_hscale N hn
      have z := abs_le.mp (t N L u a)
      have q := abs_le.mp (b N L u a)
      have p : 0 ≤ (N:ℝ)*(Real.log N)^2 := by positivity
      rw [abs_le]; constructor <;> linarith
    · have v : (N:ℝ) ≤ 10^25 := by exact_mod_cast (show N ≤ 10^25 by omega)
      apply (BlueCount.tiny_tri N hn v).trans
      have p : 0 ≤ (N:ℝ)*(Real.log N)^2 := by positivity
      linarith only [mul_nonneg (show 0 ≤ K+C by positivity) p]

theorem RH_center_exact :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → CenterBound) :=
  ⟨fun h rh => (trim_iff rh).mp (h rh),fun h rh => (trim_iff rh).mpr (h rh)⟩

end
end TriangleSharp.BlueTrim
#print axioms TriangleSharp.BlueTrim.RH_trim
#print axioms TriangleSharp.BlueTrim.RH_center_exact
