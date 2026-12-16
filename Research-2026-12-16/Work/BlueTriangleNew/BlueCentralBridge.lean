import BlueLorentzStrip
open MeasureTheory Real Finset BlueDyadicAverage BlueDyadicCubic BlueExplicitMatrix
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools BlueMaximalBridge
namespace BlueLorentz
noncomputable section
set_option maxHeartbeats 1200000

def Central (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ j : ℕ, ∑ t ∈ BlueLayerCut.middle j, component s x j t ≤ B*((j:ℝ)+1)^2

lemma bounded_fee (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) (A : ℝ)
    (ha : 0 < A) (hm : ∀ j : ℕ, e j ≤ A*((j:ℝ)+1)^2) (k : ℕ) :
    fee e k ≤ 2*(A+1) := by
  induction k with
  | zero =>
    have h := hm 0
    norm_num [fee,total] at h ⊢
    linarith
  | succ k ih =>
    apply (fee_step e he k).trans
    have h := (div_le_iff₀ (by positivity : 0 < (((k+1:ℕ):ℝ)+1)^2)).mpr (hm (k+1))
    linarith

/-- Conditional transfer. The spectral estimates for the central band,
the cumulative top prefixes and the physical inequality are explicit
premises; none is packaged as an axiom. -/
theorem triangle_of_central (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t)
    (K D B : ℝ) (hk : 0 ≤ K) (hd : 0 < D) (hb : 0 ≤ B)
    (hp : Prefix s (fun i => (Z.zero i).im) K)
    (hphys : Physical s (fun i => (Z.zero i).im) D)
    (hmid : Central s (fun i => (Z.zero i).im) B) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |triangle N| ≤ C*N*(Real.log N)^2 := by
  let x := fun i => (Z.zero i).im
  obtain ⟨A,hA,he⟩ := strip hRH Z s hs K hk hp
  have hu (j : ℕ) : E s x j ≤ (A+B)*((j:ℝ)+1)^2 := by
    rw [add_mul]
    exact (he j).trans (add_le_add_right (hmid j) _)
  have hn0 (j : ℕ) : 0 ≤ E s x j := sum_nonneg fun _ _ => component_nn _ _ _ _
  let C := 512*(2*D)*(2*(A+B+1))
  have hc : 0 < C := by unfold C; positivity
  refine ⟨16*C, by positivity, ?_⟩
  intro N hn
  let k := Nat.clog 2 N
  have hk' : N ≤ 2^k := Nat.le_pow_clog (by decide) N
  have hk1 : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at hk'
    omega
  have hl : 2^k < 2*N := by
    have hh : 2^(k-1) < N := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by change k-1 < k; omega)
    have h := Nat.mul_lt_mul_of_pos_left hh (by decide : 0 < 2)
    rwa [← pow_succ',Nat.sub_add_cancel hk1] at h
  have hm : Matrix (E s x) (2*D) k N :=
    ⟨row s x D,hphys k N hk1 hl hk',fun j hj => row_energy s x D hd k j hj⟩
  have hmain : |triangle N| / ((N:ℝ)*k^2) ≤ C :=
    (BlueMaximalEnvelope.division (E s x) hn0 (2*D) (by positivity) k N hk1 hl hk' hm).trans
      (mul_le_mul_of_nonneg_left (bounded_fee _ hn0 _ (by positivity : 0 < A+B) hu k) (by positivity))
  have hN0 : 0 < N := by omega
  have hk0 : 0 < k := by omega
  have hh := (div_le_iff₀ (by positivity : 0 < (N:ℝ)*k^2)).mp hmain
  have hl' := mul_le_mul_of_nonneg_left (BlueUniformShort.block_log N k hk1 hn hl)
    (show 0 ≤ C*N by positivity)
  linarith

/-- The short-window form only requires h < X. Long physical windows
are covered by the separate exact prefix argument. -/
theorem triangle_of_short_central (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t)
    (K D B : ℝ) (hk : 0 ≤ K) (hd : 0 < D) (hb : 0 ≤ B)
    (hp : Prefix s (fun i => (Z.zero i).im) K)
    (hlocal : BlueSmallOnly.Local s (fun i => (Z.zero i).im) D)
    (hmid : Central s (fun i => (Z.zero i).im) B) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)| ≤
        C*N*(Real.log N)^2 := by
  let x := fun i => (Z.zero i).im
  obtain ⟨A,hA,he⟩ := strip hRH Z s hs K hk hp
  let V := 128*D*(A+B+1)+1
  have hv : 1 ≤ V := by unfold V; exact le_add_of_nonneg_left (by positivity)
  have hshort (j : ℕ) : BlueShortBudget.short j ≤ V*((j:ℝ)+1)^2 := by
    have hu : E s x j ≤ (A+B)*((j:ℝ)+1)^2 := by
      rw [add_mul]
      exact (he j).trans (add_le_add_right (hmid j) _)
    refine (BlueSmallOnly.short_estimate s x D hd hlocal j).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add_left hu (((j:ℝ)+1)^2)) (by positivity : 0 ≤ 128*D)).trans ?_
    unfold V
    linarith [sq_nonneg ((j:ℝ)+1)]
  have hv' : 0 < V := by linarith
  exact ⟨164352*V, by positivity, BlueUniformShort.triangle_log V hv hshort⟩

#print axioms triangle_of_central
#print axioms triangle_of_short_central
end
end BlueLorentz

