import BlueGmExact

open GoldbachR581 GoldbachR581.Triangular BlueLogEdges BlueGmExact
namespace BlueGmZeta
noncomputable section
set_option maxHeartbeats 1000000

def term (X i h : ℕ) (u : ℝ) (z : ℂ) : ℂ := by
  classical
  exact if 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 then
    (analyticOrderNatAt riemannZeta z : ℂ) * multiplier X i h u z else 0

def triv (X i h : ℕ) (u : ℝ) (n : ℕ) :=
  multiplier X i h u (-(2*((n:ℂ)+1)))

-- Modulus-one specialization of the order conversion in GmSmoothedExplicitFormula.
lemma order (z : ℂ) (hz : z.re < 1) :
    dirichletOrder principal z = (analyticOrderNatAt riemannZeta z : ℤ) := by
  have ha : AnalyticAt ℂ principal.LFunction z := analyticAt_dirichletL_of_regular_parameter
    (.inl (by intro he; norm_num [he] at hz))
  have hm := meromorphicOrderAt_dirichletL_ne_top principal z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt principal.LFunction z ≠ ⊤ := by intro ht; rw [ht] at hm; simp at hm
  apply WithTop.coe_injective
  rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
  simp

lemma critical_eq (X i h : ℕ) (hx : 0 < X) (u : ℝ) (z : ℂ) :
    dirichletCriticalZeroTerm principal (laplaceTransform (cut X i h u)) z = term X i h u z := by
  classical
  by_cases hz : z.re ∈ Set.Ioo (0:ℝ) 1
  · have hne : z ≠ 0 := by intro e; have := hz.1; simp [e] at this
    rw [dirichletCriticalZeroTerm,ite_eq_left hz,order z hz.2, Int.cast_natCast,
      transform X i h hx u z hne]
    by_cases hzero : riemannZeta z = 0
    · simp [term,hz.1,hz.2,hzero]
    · have ha : AnalyticAt ℂ riemannZeta z := by
        have ha' : AnalyticAt ℂ principal.LFunction z := analyticAt_dirichletL_of_regular_parameter
          (.inl (by intro he; have := hz.2; norm_num [he] at this))
        simpa using ha'
      simp [term,hzero,analyticOrderNatAt,ha.analyticOrderAt_eq_zero.mpr hzero]
  · rw [dirichletCriticalZeroTerm,ite_eq_right hz,term,ite_eq_right (fun h => hz ⟨h.1,h.2.1⟩)]

lemma trivial_eq (X i h : ℕ) (hx : 0 < X) (u : ℝ) (n : ℕ) :
    laplaceTransform (cut X i h u) (dirichletTrivialZero principal n) = triv X i h u n := by
  simp only [dirichletTrivialZero,ite_true,triv]
  apply transform X i h hx
  intro he
  have hr := congrArg Complex.re he
  simp [Complex.mul_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem formula (X i h : ℕ) (hi : i < 2*X) (hh : h < i)
    (u : ℝ) (hu : 1/4 ≤ u) (hu' : u ≤ 3/4) :
    Summable (fun n => ‖triv X i h u n‖) ∧ Summable (fun z => ‖term X i h u z‖) ∧
    ((BlueExactWindow.err i - BlueExactWindow.err ((i-h:ℕ):ℝ) : ℝ) : ℂ) =
      (h:ℂ) * (Triangular.mellin (delta X) 1 - 1) -
      (∑' n : ℕ, triv X i h u n) - ∑' z : ℂ, term X i h u z := by
  have hx : 0 < X := by omega
  have hd := delta_pos hx
  let a := Real.log (((i-h:ℕ):ℝ)+u) - delta X
  let b := Real.log ((i:ℝ)+u) + delta X
  have hc : Real.log (((i-h:ℕ):ℝ)+u) ≤ Real.log ((i:ℝ)+u) :=
    Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (i-h)])
      (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le i h)) _)
  have ha : a ≤ min (Real.log ((i:ℝ)+u) - delta X) (Real.log (((i-h:ℕ):ℝ)+u) - delta X) :=
    le_min (by unfold a; linarith) le_rfl
  have hb : max (Real.log ((i:ℝ)+u) + delta X) (Real.log (((i-h:ℕ):ℝ)+u) + delta X) ≤ b :=
    max_le le_rfl (by unfold b; linarith)
  have hp : 0 < a := edge_pos X (i-h) (by omega) (by omega) u hu hu'
  have hcont : Continuous (cut X i h u) := continuous_iff_continuousAt.mpr fun t =>
    (difference_hasDerivAt (c := Real.log ((i:ℝ)+u))
      (c₀ := Real.log (((i-h:ℕ):ℝ)+u)) hd hd t).continuousAt
  have hs : tsupport (cut X i h u) ⊆ Set.Icc a b := difference_tsupport hd hd ha hb
  have hcs : HasCompactSupport (cut X i h u) := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hi' : MeasureTheory.Integrable (cut X i h u) := hcont.integrable_of_hasCompactSupport hcs
  have hg : HasLaplaceCubicDecay (cut X i h u) a b := laplace_difference_cubic_decay hd hd ha hb
  have hr := summable_norm_laplace_dirichletCriticalZero_of_cubic principal hg
  have ht := summable_norm_laplace_dirichletTrivialZero principal hi'
    ((subset_tsupport _).trans (hs.trans Set.Icc_subset_Ici_self)) hp
  have hf := BlueGmExact.exact_window X i h hi hh u hu hu'
  simp_rw [critical_eq X i h hx u] at hr hf
  simp_rw [trivial_eq X i h hx u] at ht hf
  exact ⟨ht,hr,hf⟩
end
end BlueGmZeta
#print axioms BlueGmZeta.formula
