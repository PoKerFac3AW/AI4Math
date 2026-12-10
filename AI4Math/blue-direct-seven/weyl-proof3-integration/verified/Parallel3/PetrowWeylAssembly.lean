import Parallel3.PetrowWeylPointwise

open Finset Function Complex Metric Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace Parallel3.Weyl

def chooseSum (k : ℕ) : ℝ := ∑ j ∈ range k, (k.choose (j+1):ℝ)

theorem K_ge_one {q : ℕ} [NeZero q] (t : ℝ) : 1 ≤ K q t := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast q.pos_of_neZero
  unfold K
  nlinarith [abs_nonneg t, mul_nonneg (show 0 ≤ (q:ℝ) by positivity) (abs_nonneg t)]

theorem M_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    0 ≤ M χ t := integral_nonneg (fun u => by unfold weighted V; positivity)

/-- Integral form of the high-order sampling inequality. -/
theorem integrated {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    (t : ℝ) (hInt : Integrable (weighted χ t))
    (k : ℕ) (d E : ℝ) (hd : 0 < d) (hkd : (k:ℝ)*d ≤ 1)
    (hE : ∀ h ∈ Icc (0:ℝ) d, ‖((fwdDiff (h:ℂ))^[k] (F χ t)) 0‖ ≤ E) :
    d*V χ t ≤ d*E + chooseSum k*(Real.exp 1 * M χ t) := by
  let g (j : ℕ) (h : ℝ) := (k.choose (j+1):ℝ)*V χ (t+(j+1:ℕ)*h)
  have hc : ∀ j, Continuous (g j) := by
    intro j
    apply Continuous.const_mul
    apply (continuous_V χ hn).comp
    fun_prop
  have hi (j : ℕ) (_ : j ∈ range k) : IntervalIntegrable (g j) volume 0 d :=
    (hc j).intervalIntegrable _ _
  have hS : Continuous (fun h => ∑ j ∈ range k, g j h) :=
    continuous_finsetSum _ (fun j _ => hc j)
  have hpt (h : ℝ) (hh : h ∈ Icc (0:ℝ) d) : V χ t ≤ E + ∑ j ∈ range k, g j h := by
    have hn0 : ‖F χ t 0‖ = V χ t := by simpa using F_real χ t 0
    rw [← hn0]
    refine (sampled_bound k (F χ t) (h:ℂ)).trans (add_le_add (hE h hh) ?_)
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    have hj' : ‖F χ t ((j+1) • (h:ℂ))‖ = V χ (t+((j+1:ℕ):ℝ)*h) := by
      simpa only [nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast] using
        F_real χ t (((j+1:ℕ):ℝ)*h)
    exact congrArg (fun x : ℝ => (k.choose (j+1):ℝ)*x) hj'
  have H := intervalIntegral.integral_mono_on (μ:=volume) hd.le
    (intervalIntegrable_const (a:=(0:ℝ)) (b:=d))
    ((hS.const_add E).intervalIntegrable 0 d) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const (hS.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum hi] at H
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at H
  apply H.trans
  apply add_le_add le_rfl
  unfold chooseSum
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hle : ((j+1:ℕ):ℝ) ≤ k := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hj))
  exact sample_integral χ hn t hInt (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
    hd.le ((mul_le_mul_of_nonneg_right hle hd.le).trans hkd)

theorem iter_uniform {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    (t ε : ℝ) (k : ℕ) (r : ℝ) (hr : 0 < r) (hkr : 2*(k:ℝ)*r ≤ 1/4)
    (hε : 0 < ε) (hk : 6 ≤ ε*(k:ℝ))
    {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ r/(K q t)^ε) :
    ‖((fwdDiff (h:ℂ))^[k] (F χ t)) 0‖ ≤ 12^6 := by
  let L := K q t
  have hL : 1 ≤ L := K_ge_one t
  have hp : 0 < L := by linarith
  have he : 1 ≤ L^ε := Real.one_le_rpow hL hε.le
  have hep : 0 < L^ε := by linarith
  have hh' : h ≤ r := hh.trans (div_le_self hr.le he)
  have hnorm : ‖(h:ℂ)‖ = h := by simp [Real.norm_eq_abs, abs_of_nonneg hh0]
  have hsmall : ‖(h:ℂ)‖ ≤ r := by rw [hnorm]; exact hh'
  have hball (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (2*(k:ℝ)*r)) :
      ‖F χ t z‖ ≤ (12*L)^6 := by
    apply F_ball χ hn
    exact (by simpa [mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ 2*(k:ℝ)*r).trans hkr
  have H := iter_bound k 0 (h:ℂ) hr hsmall (F χ t) (F_entire χ hn t) ((12*L)^6) hball
  rw [hnorm] at H
  have hdiv : h/r ≤ 1/L^ε := by
    apply (div_le_iff₀ hr).2
    simpa [div_eq_mul_inv, mul_comm] using hh
  have hkpow : L^6 ≤ (L^ε)^k := by
    rw [← Real.rpow_mul_natCast hp.le]
    simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hL hk
  calc
    _ ≤ _ := H
    _ ≤ (1/L^ε)^k * (12*L)^6 := by gcongr
    _ = 12^6 * (L^6 / (L^ε)^k) := by rw [div_pow, one_pow, mul_pow]; ring
    _ ≤ _ := by
      have := (div_le_one (pow_pos hep k)).2 hkpow
      linarith

end Parallel3.Weyl
