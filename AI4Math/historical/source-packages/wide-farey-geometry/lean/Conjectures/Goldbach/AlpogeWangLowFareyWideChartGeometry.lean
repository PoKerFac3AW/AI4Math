import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AlpogeWangLowFareyWideChartGeometry : (
by
  classical
  exact
    ∀ (Q R r X H : ℝ), 0 < Q → 0 < R → 0 ≤ r → 0 ≤ X →
      2*Q/R + Q*R*r < 1 → Q*(1+X*r) < H →
      ∀ (q q' : ℕ) (b b' : ℤ) (α : ℝ),
        0 < q → 0 < q' → (q : ℝ) ≤ Q → (q' : ℝ) ≤ R →
        b.natAbs.Coprime q → b'.natAbs.Coprime q' →
        |α - (b : ℝ)/q| ≤ r → |α - (b' : ℝ)/q'| ≤ 2/((q' : ℝ)*R) →
        q = q' ∧ b = b' ∧ (q' : ℝ)*(1+X*|α-(b' : ℝ)/q'|) < H
) := by
  intro Q R r X H hQ hR hr hX hsep hheight q q' b b' α hq hq' hqQ hqR hc hc' hα hα'
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hqr' : (0:ℝ) < q' := by exact_mod_cast hq'
  let Δ : ℤ := b*q'-b'*q
  have hΔ : (Δ:ℝ)=(q:ℝ)*(q':ℝ)*(((b:ℝ)/q-α)+(α-(b':ℝ)/q')) := by
    dsimp only [Δ]
    push_cast
    field_simp
    <;> ring
  have hdiff : |(b:ℝ)/q-α| ≤ r := by rwa [abs_sub_comm]
  have hbound : |(Δ:ℝ)| ≤ 2*Q/R+Q*R*r := by
    rw [hΔ,abs_mul,abs_of_pos (mul_pos hqr hqr')]
    calc
      _ ≤ (q:ℝ)*(q':ℝ)*(|(b:ℝ)/q-α|+|α-(b':ℝ)/q'|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ (q:ℝ)*(q':ℝ)*(r+2/((q':ℝ)*R)) :=
        mul_le_mul_of_nonneg_left (add_le_add hdiff hα') (by positivity)
      _ = (q:ℝ)*(q':ℝ)*r+2*(q:ℝ)/R := by
        field_simp
        <;> ring
      _ ≤ _ := by
        have hprod : (q:ℝ)*(q':ℝ)*r ≤ Q*R*r :=
          mul_le_mul_of_nonneg_right (mul_le_mul hqQ hqR hqr'.le hQ.le) hr
        have hdiv : 2*(q:ℝ)/R ≤ 2*Q/R :=
          div_le_div_of_nonneg_right (by linarith) hR.le
        linarith
  have hΔint : |Δ| < 1 := by exact_mod_cast hbound.trans_lt hsep
  have he : b*(q':ℤ)=b'*(q:ℤ) := sub_eq_zero.mp (Int.abs_lt_one_iff.mp hΔint)
  let s : ℚ := ⟨b,q,hq.ne',hc⟩
  let s' : ℚ := ⟨b',q',hq'.ne',hc'⟩
  have hrEq : s=s' := by
    have hs : s = Rat.divInt b (q:ℤ) := s.num_divInt_den.symm
    have hs' : s' = Rat.divInt b' (q':ℤ) := s'.num_divInt_den.symm
    rw [hs,hs']
    exact (Rat.divInt_eq_divInt_iff (by exact_mod_cast hq.ne') (by exact_mod_cast hq'.ne')).mpr he
  have hqs : q=q' := congrArg Rat.den hrEq
  have hbs : b=b' := congrArg Rat.num hrEq
  refine ⟨hqs,hbs,?_⟩
  rw [←hqs,←hbs]
  apply lt_of_le_of_lt _ hheight
  exact mul_le_mul hqQ (by nlinarith [mul_le_mul_of_nonneg_left hα hX]) (by positivity) hQ.le

