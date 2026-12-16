import RHFar
open Finset BlueCenteredPhysical
namespace TriangleSharp.BlueCesaro
noncomputable section
set_option maxHeartbeats 600000

def U (N : ℕ) : ℝ := accum (N-1) / N

lemma U_step (N : ℕ) (hn : 2 ≤ N) :
    tri N raw raw = U N + ((N:ℝ)+1)*(U (N+1)-U N) := by
  have e := accum_step (N-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at e
  unfold U
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  have h : 0 < (N:ℝ) := by positivity
  rw [mul_sub, mul_div_cancel₀ _ (by positivity : (N:ℝ)+1 ≠ 0),add_mul,
    mul_div_cancel₀ _ h.ne',one_mul]
  linarith

theorem RH_U (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → |U N| ≤ C*N := by
  obtain ⟨C,hc,g⟩ := GoldbachShortInterval.RH_discrete_cramer rh
  refine ⟨C,hc,?_⟩
  intro N hn
  have z := tail_eq raw (le_refl (N-1))
  rw [smooth_eq,Nat.sub_self,accum_zero,sub_zero] at z
  unfold U
  rw [←z,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),div_le_iff₀ (by positivity)]
  apply (energy_le _ _ _).trans
  rw [coarse_psi,Nat.sub_add_cancel (by omega : 1 ≤ N),mul_assoc,←sq]
  exact g _

def Lipschitz : Prop := ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
  |U (N+1)-U N| ≤ K*(Real.log N)^2

theorem signed_iff (rh : RiemannHypothesis) : SharpBound ↔ Lipschitz := by
  obtain ⟨C,hc,g⟩ := RH_U rh
  have cost (N : ℕ) (hn : 2 ≤ N) : |U N| ≤ 4*C*N*(Real.log N)^2 := by
    apply (g N hn).trans
    have l := log_lower N hn
    have t : 1 ≤ 4*(Real.log N)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ C*N)]
  constructor
  · rintro ⟨K,hk,b⟩
    refine ⟨K+4*C,by positivity,?_⟩
    intro N hn
    have q := abs_le.mp (b N hn)
    rw [U_step N hn] at q
    have v := abs_le.mp (cost N hn)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)+1)
    rw [←abs_of_pos (by positivity : 0 < (N:ℝ)+1),←abs_mul,abs_of_pos (by positivity : 0 < (N:ℝ)+1)]
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ (K+4*C)*(Real.log N)^2 by positivity]
  · rintro ⟨K,hk,b⟩
    refine ⟨2*K+4*C,by positivity,?_⟩
    intro N hn
    rw [U_step N hn]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by positivity : 0 < (N:ℝ)+1)]
    apply (add_le_add (cost N hn) (mul_le_mul_of_nonneg_left (b N hn) (by positivity))).trans
    have h : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ K*(Real.log N)^2)]
end
end TriangleSharp.BlueCesaro
#print axioms TriangleSharp.BlueCesaro.RH_U
#print axioms TriangleSharp.BlueCesaro.signed_iff
