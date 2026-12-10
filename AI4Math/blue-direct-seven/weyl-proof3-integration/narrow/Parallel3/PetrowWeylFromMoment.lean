import Parallel3.PetrowWeylAssembly
import Parallel4.PetrowWeylSixthMoment

open Finset Function Complex Metric Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace Parallel3.Weyl

/-- Every genuine nonprincipal Dirichlet L-function obeys a pointwise-to-local-sixth-moment
inequality, uniformly in the level, parity and height. No arithmetic sixth moment is
assumed for the proof of local evaluation. -/
theorem local_evaluation (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ t : ℝ, Integrable (weighted χ t) → V χ t ≤ C*(K q t)^ε*(1+M χ t) := by
  obtain ⟨k : ℕ, hkraw⟩ := exists_nat_gt (6/ε)
  have hk : 6 ≤ ε*(k:ℝ) := by
    have h := (div_lt_iff₀ hε).1 hkraw
    linarith
  let r : ℝ := 1/(8*((k:ℝ)+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hkr : 2*(k:ℝ)*r ≤ 1/4 := by
    dsimp [r]; rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hsr : (k:ℝ)*r ≤ 1 := by linarith
  let A := chooseSum k * Real.exp 1 / r
  have hA : 0 ≤ A := by dsimp [A,chooseSum]; positivity
  refine ⟨12^6+A, by positivity, ?_⟩
  intro q _ χ hn t hint
  let L := K q t
  have hL : 1 ≤ L := K_ge_one t
  have hP : 1 ≤ L^ε := Real.one_le_rpow hL hε.le
  have hPpos : 0 < L^ε := by linarith
  let d := r/L^ε
  have hd : 0 < d := div_pos hr hPpos
  have hdr : d ≤ r := div_le_self hr.le hP
  have hkd : (k:ℝ)*d ≤ 1 := (mul_le_mul_of_nonneg_left hdr (Nat.cast_nonneg k)).trans hsr
  have he (h : ℝ) (hh : h ∈ Icc (0:ℝ) d) :
      ‖((fwdDiff (h:ℂ))^[k] (F χ t)) 0‖ ≤ 12^6 :=
    iter_uniform χ hn t ε k r hr hkr hε hk hh.1 hh.2
  have hi := integrated χ hn t hint k d (12^6) hd hkd he
  have havg : V χ t ≤ 12^6 + A*L^ε*M χ t := by
    calc
      _ ≤ (d*12^6 + chooseSum k*(Real.exp 1*M χ t))/d := by
        apply (le_div_iff₀ hd).2
        simpa only [mul_comm (V χ t) d] using hi
      _ = _ := by
        dsimp only [A,d]; field_simp
  have hm := M_nonneg χ t
  change V χ t ≤ (12^6+A)*L^ε*(1+M χ t)
  refine havg.trans ?_
  nlinarith [mul_nonneg hA (show 0 ≤ L^ε by positivity), mul_nonneg hPpos.le hm]

/-- The black-box arithmetic input is a bound for the *actual* critical-line local
sixth moment; this theorem produces the unnormalized Weyl exponent, not a claim
to have verified Petrow--Young's arithmetic estimate. -/
theorem weyl_point_of_sixth_moment
    (hmom : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ t : ℝ, Integrable (weighted χ t) ∧ M χ t ≤ B*(K q t)^(1+δ)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ t : ℝ, ‖χ.LFunction (point t)‖ ≤ C*(K q t)^(1/6+ε) := by
  intro ε hε
  let δ := 3*ε
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A,hA,hlocal⟩ := local_evaluation δ hd
  obtain ⟨B,hB,hBnd⟩ := hmom δ hd
  let D := A*(1+B)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D^(1/6:ℝ), Real.rpow_pos_of_pos hD _, ?_⟩
  intro q _ hq χ hχ t
  have hn : χ ≠ 1 := by
    intro h
    subst χ
    have hc := hχ
    change (1 : DirichletCharacter ℂ q).conductor = q at hc
    rw [DirichletCharacter.conductor_one] at hc
    omega
  obtain ⟨hi,hm⟩ := hBnd q hq χ hχ t
  let L := K q t
  have hL : 1 ≤ L := K_ge_one t
  have hLp : 0 < L := by linarith
  have hunit : 1 ≤ L^(1+δ) := Real.one_le_rpow hL (by linarith)
  have hm' : 1+M χ t ≤ (1+B)*L^(1+δ) := by nlinarith
  have hc : V χ t ≤ D*L^(1+6*ε) := calc
    _ ≤ A*L^δ*(1+M χ t) := hlocal q χ hn t hi
    _ ≤ A*L^δ*((1+B)*L^(1+δ)) := by gcongr
    _ = A*(1+B) * (L^δ * L^(1+δ)) := by ring
    _ = _ := by
      dsimp only [D]
      rw [← Real.rpow_add hLp]
      congr 2
      dsimp [δ]; ring
  have h6 : ‖χ.LFunction (point t)‖^6 ≤ (D^(1/6:ℝ)*L^(1/6+ε))^6 := by
    calc
      _ ≤ D*L^(1+6*ε) := hc
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hD.le, ← Real.rpow_mul_natCast hLp.le]
        rw [show (1/6:ℝ)*((6:ℕ):ℝ) = 1 by norm_num, Real.rpow_one,
          show (1/6+ε)*((6:ℕ):ℝ) = 1+6*ε by push_cast; ring]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (6:ℕ) ≠ 0)).1 h6

/-- For the agreed primitive family, the local evaluation bound has no
integrability hypothesis: the actual full-axis moment is integrable. -/
theorem primitive_local_evaluation (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 2 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ t : ℝ,
        V χ t ≤ C * (K q t)^ε * (1+M χ t) := by
  obtain ⟨C,hC,H⟩ := local_evaluation ε hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ t
  have hn : χ ≠ 1 := by
    intro h
    rw [DirichletCharacter.IsPrimitive,h,DirichletCharacter.conductor_one] at hχ
    omega
  exact H q χ hn t (Parallel4Weyl.primitive_sixth_integrable hq χ hχ t)

end Parallel3.Weyl
