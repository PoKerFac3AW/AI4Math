import BlueShellEnumeration
open Finset Filter MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
open BlueGmTruncation BlueLiftBounds BlueTruePrimitive GoldbachR581
namespace BlueShellEnumeration
noncomputable section
set_option maxHeartbeats 1700000

lemma reflect_perm (Z : ZetaZeroEnumeration) : ∃ e : Equiv.Perm ℕ, ∀ n, Z.zero (e n) = star (Z.zero n) := by
  classical
  let S := fun z : ℂ => {n : ℕ | Z.zero n = z}
  have hf (z : ℂ) : (S z).Finite :=
    (Z.finite_norm_le ‖z‖).subset fun n hn => by
      change ‖Z.zero n‖ ≤ ‖z‖
      rw [show Z.zero n = z from hn]
  have he (z : ℂ) : (S z).ncard = (S (star z)).ncard := by
    by_cases hz : z ∈ CriticalStripZeros
    · have h := mem_criticalStripZeros.mp hz
      unfold S
      rw [Z.count_fiber z hz,Z.count_fiber _ (star_mem_criticalStripZeros hz),
        analyticOrderNatAt_riemannZeta_star h.2.1 h.2.2]
    have h₁ : S z = ∅ := Set.eq_empty_of_forall_notMem fun n hn =>
      hz ((show Z.zero n = z from hn) ▸ Z.mem_strip n)
    have h₂ : S (star z) = ∅ := Set.eq_empty_of_forall_notMem fun n hn => by
      have h : star z ∈ CriticalStripZeros := (show Z.zero n = star z from hn) ▸ Z.mem_strip n
      exact hz (by simpa using star_mem_criticalStripZeros h)
    rw [h₁,h₂]
  let e : Equiv.Perm ℂ := ⟨star,star,star_star,star_star⟩
  let ψ : ∀ z : ℂ, (S z) ≃ S (e z) := fun z => by
    letI := (hf z).fintype
    letI := (hf (e z)).fintype
    exact Fintype.equivOfCardEq (by rw [Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard];exact he z)
  let f := Equiv.sigmaFiberEquiv Z.zero
  let g := Equiv.sigmaCongr (β₁ := fun z => ↥(S z)) (β₂ := fun z => ↥(S z)) e ψ
  refine ⟨f.symm.trans (g.trans f),?_⟩
  intro n
  exact (ψ (Z.zero n) ⟨n,rfl⟩).property

lemma wave_star (X h : ℕ) (x : ℝ) (z : ℂ) :
    wave X h x (star z) = star (wave X h x z) := by
  unfold wave Triangular.mellin
  simp only [Complex.star_def,map_div₀,map_mul,map_sub,map_pow,Complex.conj_ofReal,← Complex.exp_conj]

lemma pair (Z : ZetaZeroEnumeration) (X h : ℕ) (x : ℝ) (t : ℕ) :
    packet Z (lower Z t) X h x = star (packet Z (shell Z t) X h x) := by
  obtain ⟨e,he⟩ := reflect_perm Z
  have h (n : ℕ) : n ∈ shell Z t ↔ e n ∈ lower Z t := by
    simp only [shell,lower,mem_filter,mem_cut,he,Complex.star_def,Complex.conj_im,abs_neg]
    simp
  unfold packet
  rw [star_sum]
  symm
  apply sum_equiv e h
  intro n _
  rw [he,wave_star]

lemma packet_wave (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : Finset ℕ) (j m : ℕ) (x : ℝ) :
    packet Z s (2^j) (2^m) x = wavePacket s (fun i => (Z.zero i).im) j m x := by
  apply sum_congr rfl
  intro n _
  have h := mem_criticalStripZeros.mp (Z.mem_strip n)
  have he : Z.zero n = rho (fun i => (Z.zero i).im) n := by
    apply Complex.ext
    · simpa [rho] using hRH (Z.zero n) h.2.1 h.2.2 h.1
    · simp [rho]
  exact congrArg (wave (2^j) (2^m) x) he

theorem decomposition (hRH : RHyp) (Z : ZetaZeroEnumeration) :
    ∃ (sn : ℕ → Finset ℕ) (lo : Finset ℕ), Tendsto sn atTop atTop ∧
    ∀ (j m M : ℕ) (x : ℝ),
      packet Z (sn M) (2^j) (2^m) x =
        wavePacket lo (fun i => (Z.zero i).im) j m x +
        (∑ t ∈ range M, wavePacket (shell Z t) (fun i => (Z.zero i).im) j m x) +
        star (∑ t ∈ range M, wavePacket (shell Z t) (fun i => (Z.zero i).im) j m x) := by
  refine ⟨cut Z,cut Z 0,grows Z,?_⟩
  intro j m M x
  induction M with
  | zero => simp [packet_wave hRH]
  | succ M ih =>
    have hp : packet Z (cut Z (M+1)) (2^j) (2^m) x =
        packet Z (cut Z M) (2^j) (2^m) x + packet Z (shell Z M) (2^j) (2^m) x +
        packet Z (lower Z M) (2^j) (2^m) x :=
      partition Z M (fun n => wave (2^j) (2^m) x (Z.zero n))
    rw [hp,ih,pair,packet_wave hRH,sum_range_succ,star_add]
    abel

#print axioms reflect_perm
#print axioms decomposition
end
end BlueShellEnumeration
