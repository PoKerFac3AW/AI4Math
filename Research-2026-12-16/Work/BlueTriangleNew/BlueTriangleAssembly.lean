import BluePrimeWindow
import BlueShellReflection
open Finset BlueShellEnumeration BlueMaximalBridge BlueShortBudget BlueSmallOnly
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueTriangleAssembly
noncomputable section
set_option maxHeartbeats 1500000

def Arithmetic := ∀ Z : ZetaZeroEnumeration,
  ∃ D : ℝ, 0 < D ∧ Local (shell Z) (fun i => (Z.zero i).im) D
def Central := ∃ (Z : ZetaZeroEnumeration) (B : ℝ), 0 ≤ B ∧
  BlueLorentz.Central (shell Z) (fun i => (Z.zero i).im) B

theorem pointwise (hRH : RHyp) (h : Arithmetic) (hm : Central) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)| ≤
        C*N*(Real.log N)^2 := by
  obtain ⟨Z,B,hB,hmid⟩ := hm
  obtain ⟨D,hD,hp⟩ := h Z
  exact BluePrimeWindow.triangle hRH Z (shell Z) (valid Z) D B hD hB
    (fun j m _ hm => hp j m hm) hmid

def ratio (N : ℕ) := |triangle N| / ((N:ℝ)*(Real.log N)^2)
def slab (k : ℕ) := Ioc (2^k:ℕ) (2^(k+1))
lemma nonempty (k : ℕ) : (slab k).Nonempty := by
  exact ⟨2^(k+1),mem_Ioc.mpr ⟨Nat.pow_lt_pow_right (by decide) (by omega),le_rfl⟩⟩
def peak (k : ℕ) := (slab k).sup' (nonempty k) ratio
lemma peak_nn (k : ℕ) : 0 ≤ peak k := by
  obtain ⟨n,hn⟩ := nonempty k
  exact (show 0 ≤ ratio n by unfold ratio;positivity).trans (le_sup' ratio hn)

lemma peak_bound (k : ℕ) : peak k ≤ 16*(8*fee allCost (k+1)) := by
  apply Finset.sup'_le
  intro N hN
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hN
  have h3 : 2^(k+1) < 2*N := by rw [pow_succ'];omega
  have hn : 2 ≤ N := by have := Nat.one_le_pow k 2 (by decide); omega
  have hp := BlueSmallOnly.point (k+1) N (by omega) h3 h2
  have hl := BlueUniformShort.block_log N (k+1) (by omega) hn h3
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hfee : 0 ≤ 8*fee allCost (k+1) := by
    have ht := total_nn _ allCost_nn (k+1)
    unfold fee; positivity
  unfold ratio
  rw [div_le_iff₀ (by positivity)]
  refine ((div_le_iff₀ (by positivity : 0 < (N:ℝ)*((k+1:ℕ):ℝ)^2)).mp hp).trans ?_
  linarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hfee hN'.le)]

theorem average (hRH : RHyp) (h : Arithmetic) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, ∑ k ∈ range J, peak k ≤ C*J := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨D,hD,hp⟩ := h Z
  obtain ⟨K,hK,hb,_⟩ := maximal_short hRH Z (shell Z) (valid Z) D hD hp
  refine ⟨16*K,by positivity,?_⟩
  intro J
  by_cases hJ : J = 0
  · simp [hJ]
  refine (sum_le_sum (s := range J) (fun k _ => peak_bound k)).trans ?_
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := hb J (by omega)
  rw [sum_range_succ'] at h
  exact (le_add_of_nonneg_right (show 0 ≤ 8*fee allCost 0 by
    have := total_nn _ allCost_nn 0;unfold fee;positivity)).trans h

def bad (J : ℕ) (u : ℝ) := (range J).filter fun k => u ≤ peak k

lemma count (J : ℕ) (u : ℝ) :
    ((bad J u).card:ℝ)*u ≤ ∑ k ∈ range J, peak k := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (s := bad J u) (fun _ hk => (mem_filter.mp hk).2)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => peak_nn _))

#print axioms pointwise
#print axioms average
#print axioms count
end
end BlueTriangleAssembly
