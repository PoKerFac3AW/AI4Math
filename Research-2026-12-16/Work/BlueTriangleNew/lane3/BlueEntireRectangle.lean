-- Adapted from goldbach-proofs/lean/Conjectures/Goldbach/RhShortIntervalLarge.lean
-- via lane5/BlueRHBase.lean. See the accompanying Apache 2.0 LICENSE.
-- Change: allow an arbitrary entire test W instead of a smoothed increment.
import BlueRHBase
namespace GoldbachShortInterval
open Complex Filter Set DirichletCharacter
open scoped Classical Topology

private theorem neg_logDeriv_zero_principal_part {f : ℂ → ℂ} {ρ : ℂ}
    (hf : AnalyticAt ℂ f ρ) (ho : analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ (fun z => -logDeriv f z) =ᶠ[𝓝[≠] ρ]
      fun z => g z + (-(analyticOrderNatAt f ρ : ℂ)) * (z-ρ)⁻¹ := by
  obtain ⟨g,hg,he⟩ := logDeriv_principal_part hf ho
  refine ⟨fun z => -g z, hg.neg, ?_⟩
  filter_upwards [he] with z hz
  rw [hz, div_eq_mul_inv]
  ring

private theorem neg_logDeriv_principal_character_pole (q : ℕ) [NeZero q] :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      (fun z => -logDeriv (LFunction (1 : DirichletCharacter ℂ q)) z) =ᶠ[𝓝[≠] (1 : ℂ)]
        fun z => g z + 1 * (z-1)⁻¹ := by
  let F := LFunctionTrivChar₁ q
  have ha : AnalyticAt ℂ F 1 := (differentiable_LFunctionTrivChar₁ q).analyticAt 1
  have hn : F 1 ≠ 0 := LFunctionTrivChar₁_apply_one_ne_zero q
  refine ⟨fun z => -logDeriv F z, (ha.deriv.div ha hn).neg, ?_⟩
  filter_upwards [(ha.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hF hz
  have hz' : z ≠ 1 := hz
  have he : F z = (z-1) * LFunction (1 : DirichletCharacter ℂ q) z :=
    Function.update_of_ne hz' _ _
  have hL : LFunction (1 : DirichletCharacter ℂ q) z ≠ 0 := right_ne_zero_of_mul (he ▸ hF)
  simp only [logDeriv_apply, F, deriv_LFunctionTrivChar₁_apply_of_ne_one q hz', one_mul]
  rw [show LFunctionTrivChar₁ q z = _ from he]
  change _ = -(((z-1) * deriv (LFunction (1 : DirichletCharacter ℂ q)) z +
    LFunction (1 : DirichletCharacter ℂ q) z) / _) + _
  field_simp [sub_ne_zero.mpr hz', hL]
  ring

private theorem short_zeta_order_finite {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  have hc : IsConnected ({1}ᶜ : Set ℂ) := isConnected_compl_singleton_of_one_lt_rank (by simp) 1
  have hn : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have h₂ : (2:ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  exact (analyticOn_riemannZeta.exists_analyticOrderAt_ne_top_iff_forall hc).mp
    ⟨⟨2,h₂⟩, by rw [(analyticOn_riemannZeta 2 h₂).analyticOrderAt_eq_zero.mpr hn]; simp⟩ ⟨z,hz⟩

/-- Weighted finite rectangle. Does not require any transform decay,
and does not pass to an infinite contour. -/
theorem entireRectangle_residue (hRH : RiemannHypothesis) {u v : ℝ}
    (hu : u < 0) (hv : 0 < v) (W : ℂ → ℂ) (hw : ∀ z, AnalyticAt ℂ W z)
    (hsafe : ∀ z : ℂ, z.re=1/2 → riemannZeta z=0 → z.im≠u ∧ z.im≠v) :
    rectangleBoundary (-1/2) 2 u v (fun s => (-logDeriv riemannZeta s) * W s) =
      (2*Real.pi*I) * (W 1 - ∑ i ∈ zetaZeroCopies (smoothedZeroCut u v), W i.1) := by
  classical
  let Z := smoothedZeroCut u v
  let P := insert (1:ℂ) Z
  let r (z : ℂ) := if z=1 then W 1 else -(analyticOrderNatAt riemannZeta z : ℂ)*W z
  have hP (z : ℂ) (hz : z∈P) : -1/2 < z.re ∧ z.re<2 ∧ u<z.im ∧ z.im<v := by
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact ⟨by norm_num,by norm_num,hu,hv⟩
    · obtain ⟨hr,h₁,h₂,_⟩ := mem_smoothedZeroCut.mp hz
      exact ⟨by linarith,by linarith,h₁,h₂⟩
  have he := rectangle_residues_of_local_principal_parts (-1/2) 2 u v
    (by norm_num) (hu.trans hv).le (fun s => (-logDeriv riemannZeta s) * W s) P r hP (by
    intro z hz hp
    have hne : z ≠ 1 := fun h => hp (Finset.mem_insert.mpr (.inl h))
    have hn : riemannZeta z ≠ 0 := by
      intro hn
      have hnt : ¬ ∃ n : ℕ, z = -2*(n+1) := by
        rintro ⟨n,hn'⟩
        have hbound := hz.1.1
        rw [hn'] at hbound
        simp at hbound
        linarith [Nat.cast_nonneg (α:=ℝ) n]
      have hline := hRH z hn hnt hne
      obtain ⟨hlo,hhi⟩ := hsafe z hline hn
      exact hp (Finset.mem_insert.mpr (.inr (mem_smoothedZeroCut.mpr
        ⟨hline,lt_of_le_of_ne hz.2.1 hlo.symm,lt_of_le_of_ne hz.2.2 hhi,hn⟩)))
    have ha := analyticOn_riemannZeta z hne
    exact ((ha.deriv.div ha hn).neg.mul (hw z)).differentiableAt) (by
    intro z hz
    change ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      (fun w => (-logDeriv riemannZeta w)*W w) =ᶠ[𝓝[≠] z] fun w => g w + r z*(w-z)⁻¹
    rcases Finset.mem_insert.mp hz with rfl|hz
    · have h := analytic_weight_principal_part (hw 1) (neg_logDeriv_principal_character_pole 1)
      simpa [r,DirichletCharacter.LFunction_modOne_eq] using h
    · have hr := (mem_smoothedZeroCut.mp hz).1
      have hn : z ≠ 1 := by intro h; simp [h] at hr
      simpa [r,hn] using analytic_weight_principal_part (hw z)
        (neg_logDeriv_zero_principal_part (analyticOn_riemannZeta z hn) (short_zeta_order_finite hn)))
  rw [he]
  congr 1
  have h1 : (1:ℂ) ∉ Z := by intro h; have hr := (mem_smoothedZeroCut.mp h).1; norm_num at hr
  rw [show P = insert (1:ℂ) Z from rfl,Finset.sum_insert h1]
  rw [show r 1 = W 1 from ite_eq_left rfl]
  rw [sum_zetaZeroCopies _ W, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  have hr := (mem_smoothedZeroCut.mp hz).1
  have hn : z ≠ 1 := by intro h; simp [h] at hr
  simp [r, hn, nsmul_eq_mul]

#print axioms entireRectangle_residue
end GoldbachShortInterval