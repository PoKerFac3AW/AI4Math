import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory

namespace KcOmegaMajorMinorIneqAux

-- The character and Parseval proofs adapt AnalyticLargeSieve to integer frequencies.

noncomputable def Ex (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma Ex_add (x y : ℝ) : Ex (x + y) = Ex x * Ex y := by
  unfold Ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma Ex_int (m : ℤ) : Ex (m : ℝ) = 1 := by
  unfold Ex
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : (2 : ℂ) * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    ring
  rw [h, h2, Complex.exp_int_mul_two_pi_mul_I]

lemma Ex_conj (x : ℝ) : (starRingEnd ℂ) (Ex x) = Ex (-x) := by
  unfold Ex
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma norm_Ex (x : ℝ) : ‖Ex x‖ = 1 := by
  unfold Ex
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_Ex : Continuous Ex := by
  unfold Ex
  fun_prop

lemma orth (m : ℤ) (a : ℝ) :
    ∫ t in a..(a + 1), Ex ((m : ℝ) * t) = if m = 0 then 1 else 0 := by
  have hrewrite : (∫ t in a..(a + 1), Ex ((m : ℝ) * t)) =
      ∫ t in a..(a + 1), Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    unfold Ex
    congr 1
    push_cast
    ring
  rw [hrewrite]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmr : (m : ℝ) ≠ 0 := by
      intro hzero
      exact hm (by exact_mod_cast hzero)
    have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
    have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
        simpa [Complex.ofReal_eq_zero] using h1
      exact mul_ne_zero h2 Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hval : Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      have h := Ex_int m
      unfold Ex at h
      exact h
    have hexp : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * ((a + 1 : ℝ) : ℂ)) =
        Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (a : ℂ)) := by
      have hcast : ((a + 1 : ℝ) : ℂ) = (a : ℂ) + 1 := by
        push_cast
        ring
      rw [hcast, mul_add, Complex.exp_add, mul_one, hval, mul_one]
    rw [hexp, sub_self, zero_div]
    simp [hm]

lemma parseval (s : Finset ℤ) (z : ℤ → ℂ) (a : ℝ) :
    ∫ t in a..(a + 1), ‖∑ k ∈ s, z k * Ex ((k : ℝ) * t)‖ ^ 2 = ∑ k ∈ s, ‖z k‖ ^ 2 := by
  classical
  set S : ℝ → ℂ := fun t => ∑ k ∈ s, z k * Ex ((k : ℝ) * t) with hSdef
  set W : ℝ → ℂ := fun t => ∑ k ∈ s, ∑ j ∈ s,
    ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t) with hWdef
  have hpoint : ∀ t : ℝ, (Complex.normSq (S t) : ℂ) = W t := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [hSdef, hWdef]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Ex_conj]
    have hmul : Ex (-((k : ℝ) * t)) * Ex ((j : ℝ) * t) = Ex (((j : ℝ) - (k : ℝ)) * t) := by
      rw [← Ex_add]
      congr 1
      ring
    calc
      ((starRingEnd ℂ) (z k) * Ex (-((k : ℝ) * t))) * (z j * Ex ((j : ℝ) * t)) =
          ((starRingEnd ℂ) (z k) * z j) * (Ex (-((k : ℝ) * t)) * Ex ((j : ℝ) * t)) := by ring
      _ = ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t) := by rw [hmul]
  have hint_single : ∀ (c : ℂ) (b : ℝ),
      IntervalIntegrable (fun t : ℝ => c * Ex (b * t)) volume a (a + 1) := by
    intro c b
    exact (continuous_const.mul (continuous_Ex.comp (by fun_prop))).intervalIntegrable _ _
  have hint_W : IntervalIntegrable W volume a (a + 1) := by
    simp only [hWdef]
    exact (continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (continuous_Ex.comp (by fun_prop))))).intervalIntegrable _ _
  have hmain : (∫ t in a..(a + 1), W t) = ((∑ k ∈ s, ‖z k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hWdef]
    have houter (k : ℤ) (hk : k ∈ s) : IntervalIntegrable (fun t : ℝ => ∑ j ∈ s,
        ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t)) volume a (a + 1) := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
        (continuous_Ex.comp (by fun_prop)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum houter]
    have hstep : ∀ k ∈ s, (∫ t in a..(a + 1), ∑ j ∈ s,
        ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t)) = ∑ j ∈ s,
        ((starRingEnd ℂ) (z k) * z j) * (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := by
      intro k hk
      have hii : ∀ j ∈ s, IntervalIntegrable
          (fun t : ℝ => ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t))
          volume a (a + 1) := fun j hj => hint_single _ _
      rw [intervalIntegral.integral_finsetSum hii]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      have hm : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      have ho : (∫ t in a..(a + 1), Ex (((j : ℝ) - (k : ℝ)) * t))
          = (if ((j : ℤ) - (k : ℤ)) = 0 then (1 : ℂ) else 0) := by
        rw [hm]
        exact orth _ a
      rw [ho]
    calc
      (∑ k ∈ s, ∫ t in a..(a + 1), ∑ j ∈ s,
          ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t)) =
          ∑ k ∈ s, ∑ j ∈ s, ((starRingEnd ℂ) (z k) * z j) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := Finset.sum_congr rfl hstep
      _ = ∑ k ∈ s, (starRingEnd ℂ) (z k) * z k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hdiag : ∀ j ∈ s, ((starRingEnd ℂ) (z k) * z j) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then (1 : ℂ) else 0) =
            (if j = k then (starRingEnd ℂ) (z k) * z j else 0) := by
          intro j hj
          by_cases hjk : j = k
          · subst hjk
            simp
          · have hne : ((j : ℤ) - (k : ℤ)) ≠ 0 := by
              intro hz
              exact hjk (by omega)
            simp [hne, hjk]
        rw [Finset.sum_congr rfl hdiag,
          Finset.sum_eq_single k (fun b hb hbk => by simp [hbk]) (fun hk' => absurd hk hk')]
        simp
      _ = ((∑ k ∈ s, ‖z k‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro k hk
        have hz : (starRingEnd ℂ) (z k) * z k = ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
          have h := Complex.normSq_eq_conj_mul_self (z := z k)
          rw [Complex.normSq_eq_norm_sq] at h
          exact h.symm
        rw [hz]
        push_cast
        ring
  have hre : (∫ t in a..(a + 1), (W t).re) = (∫ t in a..(a + 1), W t).re := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [show a ≤ a + 1 by linarith, ite_true, one_smul]
    exact integral_re hint_W.def'
  calc
    (∫ t in a..(a + 1), ‖S t‖ ^ 2) = ∫ t in a..(a + 1), (W t).re := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := congrArg Complex.re (hpoint t)
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hp
    _ = (∫ t in a..(a + 1), W t).re := hre
    _ = ∑ k ∈ s, ‖z k‖ ^ 2 := by rw [hmain]; exact Complex.ofReal_re _

open Set in
lemma continuous_fourier (s : Finset ℤ) (f : ℤ → ℂ) :
    Continuous (fun t : ℝ => ∑ n ∈ s, f n * Ex ((n : ℝ) * t)) :=
  continuous_finsetSum _ (fun _ _ => continuous_const.mul (continuous_Ex.comp (by fun_prop)))

lemma integrate_fourier (s t : Finset ℤ) (f g : ℤ → ℂ) (N : ℤ)
    (hs : Function.support f ⊆ s) (ht : Function.support g ⊆ t) :
    (∫ x in Set.Ico (0 : ℝ) 1,
      (∑ n ∈ s, f n * Ex ((n : ℝ) * x)) *
      (∑ n ∈ t, g n * Ex ((n : ℝ) * x)) * Ex (-(N : ℝ) * x)) =
       ∑' m : ℤ, f m * g (N - m) := by
  have h (a b : ℤ) (x : ℝ) :
      (f a * Ex ((a : ℝ) * x)) * (g b * Ex ((b : ℝ) * x)) * Ex (-(N : ℝ) * x) =
        (f a * g b) * Ex (((a + b - N : ℤ) : ℝ) * x) := by
    rw [show ((a + b - N : ℤ) : ℝ) * x =
      ((a : ℝ) * x + (b : ℝ) * x) + (-(N : ℝ) * x) by push_cast; ring,
      Ex_add, Ex_add]
    ring
  have he (x : ℝ) :
      (∑ n ∈ s, f n * Ex ((n : ℝ) * x)) *
      (∑ n ∈ t, g n * Ex ((n : ℝ) * x)) * Ex (-(N : ℝ) * x) =
        ∑ a ∈ s, ∑ b ∈ t, (f a * g b) * Ex (((a + b - N : ℤ) : ℝ) * x) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun b _ => h a b x)
  have hcont (a b : ℤ) : Continuous (fun x : ℝ => (f a * g b) *
      Ex (((a + b - N : ℤ) : ℝ) * x)) :=
    continuous_const.mul (continuous_Ex.comp (by fun_prop))
  simp_rw [he]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_finsetSum (fun a _ =>
    (continuous_finsetSum _ (fun b _ => hcont a b)).intervalIntegrable _ _)]
  have hts : (∑' m : ℤ, f m * g (N - m)) = ∑ m ∈ s, f m * g (N - m) :=
    tsum_eq_sum (fun m hm => by
      have hz : f m = 0 := by
        by_contra hn
        exact hm (hs hn)
      simp [hz])
  rw [hts]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [intervalIntegral.integral_finsetSum (fun b _ => (hcont a b).intervalIntegrable _ _)]
  have hv (b : ℤ) :
      (∫ x in (0 : ℝ)..1, (f a * g b) * Ex (((a + b - N : ℤ) : ℝ) * x)) =
        if b = N - a then f a * g (N - a) else 0 := by
    rw [intervalIntegral.integral_const_mul]
    have ho := orth (a + b - N) 0
    rw [zero_add] at ho
    rw [ho]
    by_cases hb : b = N - a
    · simp [hb]
    · have hh : a + b - N ≠ 0 := by omega
      simp [hb, hh]
  simp_rw [hv]
  rw [Finset.sum_ite_eq']
  split_ifs with hb
  · rfl
  · have hz : g (N - a) = 0 := by
      by_contra hn
      exact hb (ht hn)
    simp [hz]

open Set Function in
lemma short_window_energy (F : ℝ → ℂ) (hF : Continuous F) (B : Set ℝ)
    (hB : MeasurableSet B) (H : ℝ) (hH : 1 ≤ H) (A : ℝ)
    (hA : ∀ a : ℝ, (∫ x in a..(a+1), ‖F x‖^2) = A) :
    let V := sSup {v : ℝ | ∃ c : ℝ, v =
      ∫ x in B ∩ Icc (c - 1/(2*H)) (c + 1/(2*H)), ‖F x‖^2}
    0 ≤ V ∧ V ≤ A ∧ (∫ x in B ∩ Ico (0 : ℝ) 1, ‖F x‖^2) ≤ 2 * H * V := by
  dsimp only
  let e : ℝ → ℝ := fun x => ‖F x‖^2
  have he : Continuous e := hF.norm.pow 2
  have hnn : ∀ x, 0 ≤ e x := fun _ => sq_nonneg _
  have mono {S T : Set ℝ} (hST : S ⊆ T) (hT : IntegrableOn e T volume) :
      (∫ x in S, e x) ≤ ∫ x in T, e x :=
    setIntegral_mono_set hT (Filter.Eventually.of_forall hnn) (Filter.Eventually.of_forall hST)
  let W := fun c : ℝ => B ∩ Icc (c - 1/(2*H)) (c + 1/(2*H))
  let vals := Set.range (fun c : ℝ => ∫ x in W c, e x)
  have hpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hw (c : ℝ) : (∫ x in W c, e x) ≤ A := by
    let a := c - 1/(2*H)
    have hlen : 1/H ≤ (1 : ℝ) := (div_le_iff₀ hpos).2 (by simpa using hH)
    have hsub : W c ⊆ Icc a (a+1) := by
      intro x hx
      refine ⟨hx.2.1, hx.2.2.trans ?_⟩
      have hh : 1/(2*H) + 1/(2*H) = 1/H := by field_simp; ring
      dsimp [a]
      linarith
    calc
      (∫ x in W c, e x) ≤ ∫ x in Icc a (a+1), e x := mono hsub he.integrableOn_Icc
      _ = A := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : a ≤ a+1)]
        exact hA a
  have hbd : BddAbove vals := ⟨A, by rintro v ⟨c,rfl⟩; exact hw c⟩
  have hV (c : ℝ) : (∫ x in W c, e x) ≤ sSup vals := le_csSup hbd ⟨c,rfl⟩
  have hV0 : 0 ≤ sSup vals := (integral_nonneg hnn).trans (hV 0)
  have hVA : sSup vals ≤ A := csSup_le ⟨_, ⟨0,rfl⟩⟩ (by rintro v ⟨c,rfl⟩; exact hw c)
  have hrange : {v : ℝ | ∃ c : ℝ, v = ∫ x in W c, e x} = vals := by
    ext v
    exact exists_congr (fun _ => eq_comm)
  change 0 ≤ sSup {v : ℝ | ∃ c : ℝ, v = ∫ x in W c, e x} ∧ _
  rw [hrange]
  refine ⟨hV0, hVA, ?_⟩
  let k := ⌈H⌉₊
  let J := fun j : ℕ => B ∩ Ico ((j : ℝ) / H) (((j+1 : ℕ) : ℝ) / H)
  have hcov : B ∩ Ico (0 : ℝ) 1 ⊆ ⋃ j ∈ Finset.range k, J j := by
    intro x hx
    let j := ⌊x*H⌋₊
    have h0 : 0 ≤ x*H := mul_nonneg hx.2.1 hpos.le
    have hlo : (j : ℝ) ≤ x*H := Nat.floor_le h0
    have hhi : x*H < (j : ℝ)+1 := Nat.lt_floor_add_one _
    have hxH : x*H < H := by nlinarith [mul_pos (sub_pos.mpr hx.2.2) hpos]
    refine Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨Finset.mem_range.2 ?_, ?_⟩⟩
    · exact_mod_cast hlo.trans_lt (hxH.trans_le (Nat.le_ceil _))
    · exact ⟨hx.1, (div_le_iff₀ hpos).2 hlo, (lt_div_iff₀ hpos).2 (by push_cast; exact hhi)⟩
  have hJint (j : ℕ) : IntegrableOn e (J j) volume :=
    he.integrableOn_Icc.mono_set (fun _ hx => ⟨hx.2.1, hx.2.2.le⟩)
  have hJbound (j : ℕ) : (∫ x in J j, e x) ≤ sSup vals := by
    let c := (j : ℝ)/H + 1/(2*H)
    refine (mono (T := W c) ?_ (he.integrableOn_Icc.mono_set inter_subset_right)).trans (hV c)
    intro x hx
    refine ⟨hx.1, ?_, ?_⟩
    · dsimp [c]
      linarith [hx.2.1]
    · have hh : ((j+1 : ℕ) : ℝ)/H = c + 1/(2*H) := by
        dsimp [c]
        push_cast
        field_simp
        ring
      exact hx.2.2.le.trans_eq hh
  have hdisj : (↑(Finset.range k) : Set ℕ).Pairwise (Disjoint on J) := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 (fun x hi hj => ?_)
    rcases lt_or_gt_of_ne hij with h | h
    · have hh : (((i+1 : ℕ) : ℝ)/H) ≤ (j : ℝ)/H :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) hpos.le
      exact (hi.2.2.trans_le (hh.trans hj.2.1)).false
    · have hh : (((j+1 : ℕ) : ℝ)/H) ≤ (i : ℝ)/H :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) hpos.le
      exact (hj.2.2.trans_le (hh.trans hi.2.1)).false
  calc
    (∫ x in B ∩ Ico (0 : ℝ) 1, e x) ≤ ∫ x in ⋃ j ∈ Finset.range k, J j, e x :=
      mono hcov (integrableOn_finset_iUnion.2 (fun j _ => hJint j))
    _ = ∑ j ∈ Finset.range k, ∫ x in J j, e x :=
      integral_biUnion_finset _ (fun _ _ => hB.inter measurableSet_Ico) hdisj (fun j _ => hJint j)
    _ ≤ ∑ _ ∈ Finset.range k, sSup vals := Finset.sum_le_sum (fun j _ => hJbound j)
    _ = (k : ℝ) * sSup vals := by simp
    _ ≤ 2 * H * sSup vals := by
      apply mul_le_mul_of_nonneg_right _ hV0
      have hh : (k : ℝ) < H+1 := Nat.ceil_lt_add_one (by linarith)
      linarith

private lemma fourier_sum (f : ℤ → ℂ) (s : Finset ℤ) (hs : Function.support f ⊆ s)
    (x : ℝ) :
    (∑' n : ℤ, f n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (x:ℂ))) =
      ∑ n ∈ s, f n * Ex ((n : ℝ) * x) := by
  rw [tsum_eq_sum (s := s)]
  · refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold Ex
    congr 2
    push_cast
    ring
  · intro n hn
    have hz : f n = 0 := by
      by_contra h
      exact hn (hs h)
    simp [hz]

private lemma energy_sum (f : ℤ → ℂ) (s : Finset ℤ) (hs : Function.support f ⊆ s) :
    (∑' n : ℤ, ‖f n‖^2) = ∑ n ∈ s, ‖f n‖^2 :=
  tsum_eq_sum (fun n hn => by
    have hz : f n = 0 := by
      by_contra h
      exact hn (hs h)
    simp [hz])

end KcOmegaMajorMinorIneqAux

open Set MeasureTheory KcOmegaMajorMinorIneqAux in
theorem Conjectures.Goldbach.KcOmegaMajorMinorIneq : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (f0 g0 : ℤ → ℂ) (M0 : Set ℝ) (H0 : ℝ) (N0 : ℤ), (Function.support f0).Finite → (Function.support g0).Finite → MeasurableSet M0 → (∀ x : ℝ, ∀ n : ℤ, x ∈ M0 ↔ x + (n:ℝ) ∈ M0) → 1 ≤ H0 →
      let Sf : ℝ → ℂ := fun ϑ => ∑' n : ℤ, f0 n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))
      let Sg : ℝ → ℂ := fun ϑ => ∑' n : ℤ, g0 n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))
      let Ups : ℝ := Real.sqrt (sSup {v : ℝ | ∃ ϑ0 : ℝ, v = MeasureTheory.integral (MeasureTheory.volume.restrict (M0ᶜ ∩ Set.Icc (ϑ0 - 1/(2*H0)) (ϑ0 + 1/(2*H0)))) (fun ϑ : ℝ => ‖Sf ϑ‖^2)})
      ∀ N : ℤ, |(N:ℝ) - (N0:ℝ)| ≤ H0 →
        ‖(∑' m : ℤ, f0 m * g0 (N - m)) - MeasureTheory.integral (MeasureTheory.volume.restrict (M0 ∩ Set.Ico 0 1)) (fun ϑ : ℝ => Sf ϑ * Sg ϑ * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ)))‖^2 ≤ C * H0 * Ups * Real.sqrt (∑' n : ℤ, ‖f0 n‖^2) * (∑' n : ℤ, ‖g0 n‖^2)
)
 := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro f g M H N₀ hf hg hM _ hH
  let s := hf.toFinset
  let t := hg.toFinset
  have hs : Function.support f ⊆ s := fun n hn => hf.mem_toFinset.mpr hn
  have ht : Function.support g ⊆ t := fun n hn => hg.mem_toFinset.mpr hn
  let F : ℝ → ℂ := fun x => ∑ n ∈ s, f n * Ex ((n : ℝ) * x)
  let G : ℝ → ℂ := fun x => ∑ n ∈ t, g n * Ex ((n : ℝ) * x)
  simp_rw [fourier_sum f s hs, fourier_sum g t ht]
  change ∀ N : ℤ, _ → ‖_ - (∫ x in M ∩ Ico (0 : ℝ) 1, _ )‖^2 ≤
    2 * H * Real.sqrt (sSup {v : ℝ | ∃ c : ℝ, v =
      ∫ x in Mᶜ ∩ Icc (c - 1/(2*H)) (c + 1/(2*H)), ‖F x‖^2}) *
      Real.sqrt (∑' n : ℤ, ‖f n‖^2) * (∑' n : ℤ, ‖g n‖^2)
  intro N _
  let V := sSup {v : ℝ | ∃ c : ℝ, v =
    ∫ x in Mᶜ ∩ Icc (c - 1/(2*H)) (c + 1/(2*H)), ‖F x‖^2}
  let A := ∑' n : ℤ, ‖f n‖^2
  let D := ∑' n : ℤ, ‖g n‖^2
  let E := Mᶜ ∩ Ico (0 : ℝ) 1
  let P : ℝ → ℂ := fun x => Ex (-(N : ℝ) * x)
  let Q : ℝ → ℂ := fun x => F x * G x * P x
  have hF := continuous_fourier s f
  have hG := continuous_fourier t g
  have hP : Continuous P := continuous_Ex.comp (by fun_prop)
  have hQ : Continuous Q := (hF.mul hG).mul hP
  have hES : E ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨hx.2.1,hx.2.2.le⟩
  have hEf : IntegrableOn (fun x => ‖F x‖^2) E volume :=
    (hF.norm.pow 2).integrableOn_Icc.mono_set hES
  have hEg : IntegrableOn (fun x => ‖G x‖^2) E volume :=
    (hG.norm.pow 2).integrableOn_Icc.mono_set hES
  have hC : (∫ x in Ico (0 : ℝ) 1, Q x) = ∑' n : ℤ, f n * g (N-n) :=
    integrate_fourier s t f g N hs ht
  have hR : (∫ x in E, Q x) =
      (∫ x in Ico (0 : ℝ) 1, Q x) - ∫ x in M ∩ Ico (0 : ℝ) 1, Q x := by
    have hset : Ico (0 : ℝ) 1 \ (M ∩ Ico (0 : ℝ) 1) = E := by
      ext x
      simp only [mem_sdiff, mem_inter_iff, mem_compl_iff, E]
      tauto
    rw [← hset]
    exact setIntegral_sdiff (hM.inter measurableSet_Ico)
      (hQ.integrableOn_Icc.mono_set Ico_subset_Icc_self) inter_subset_right
  have hz (x : ℝ) : Complex.exp
      (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (x:ℂ)) = P x := by
    unfold P Ex
    congr 1
    push_cast
    ring
  simp_rw [hz]
  change ‖(∑' n : ℤ, f n * g (N-n)) - (∫ x in M ∩ Ico (0 : ℝ) 1, Q x)‖^2
    ≤ 2 * H * Real.sqrt V * Real.sqrt A * D
  rw [← hC, ← hR]
  have hAA (a : ℝ) : (∫ x in a..(a+1), ‖F x‖^2) = A := by
    exact (parseval s f a).trans (energy_sum f s hs).symm
  obtain ⟨hV0,hVA,hEV⟩ := short_window_energy F hF Mᶜ hM.compl H hH A hAA
  have hGD : (∫ x in E, ‖G x‖^2) ≤ D := by
    calc
      _ ≤ ∫ x in Ico (0 : ℝ) 1, ‖G x‖^2 :=
        setIntegral_mono_set ((hG.norm.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall inter_subset_right)
      _ = D := by
        rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        simpa only [zero_add] using (parseval t g 0).trans (energy_sum g t ht).symm
  have hEfn : 0 ≤ ∫ x in E, ‖F x‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  have hEgn : 0 ≤ ∫ x in E, ‖G x‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  have hflp : MemLp F (ENNReal.ofReal 2) (volume.restrict E) := by
    simpa using (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).2 hEf
  have hglp : MemLp G (ENNReal.ofReal 2) (volume.restrict E) := by
    simpa using (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).2 hEg
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hflp hglp
  have hh' : (∫ x in E, ‖F x‖ * ‖G x‖) ≤
      Real.sqrt (∫ x in E, ‖F x‖^2) * Real.sqrt (∫ x in E, ‖G x‖^2) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hh
  have hnorm : ‖∫ x in E, Q x‖ ≤ ∫ x in E, ‖F x‖ * ‖G x‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by simp [Q, P, norm_Ex]
  have hCS := hnorm.trans hh'
  have hsq := pow_le_pow_left₀ (norm_nonneg (∫ x in E, Q x)) hCS 2
  rw [mul_pow, Real.sq_sqrt hEfn, Real.sq_sqrt hEgn] at hsq
  have hVs : V ≤ Real.sqrt V * Real.sqrt A := by
    calc
      V = Real.sqrt V * Real.sqrt V := (Real.mul_self_sqrt hV0).symm
      _ ≤ Real.sqrt V * Real.sqrt A := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVA) (Real.sqrt_nonneg _)
  calc
    _ ≤ (∫ x in E, ‖F x‖^2) * (∫ x in E, ‖G x‖^2) := hsq
    _ ≤ (2*H*V)*D := mul_le_mul hEV hGD hEgn (by positivity)
    _ ≤ (2*H*(Real.sqrt V * Real.sqrt A))*D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVs (by positivity)) (hEgn.trans hGD)
    _ = _ := by ring

#print axioms Conjectures.Goldbach.KcOmegaMajorMinorIneq




