import BlueShadow
open Finset TriangleSharp BlueCenteredPhysical
open scoped ArithmeticFunction.Moebius
namespace TriangleSpectrum
noncomputable section

/-- A physical sequence with NO von Mangoldt term and no Fourier exponentials. -/
def shadowSeq (Q n : ℕ) : ℝ := -(μ (radicalN n):ℝ) * dualR Q (radicalN n)
def shadowCut (Q X h i : ℕ) : ℝ := if X < i then haar (shadowSeq Q) h i else 0

lemma shadow_window (Q h n : ℕ) (hq : 0 < Q) (hn : 2*h < n) :
    haar (tailR Q) h n = haar (shadowSeq Q) h n := by
  unfold haar
  rw [box_offsets _ n h (by omega),box_offsets _ (n-h) h (by omega),
    box_offsets _ n h (by omega),box_offsets _ (n-h) h (by omega)]
  congr 1
  · refine sum_congr rfl fun d hd => ?_
    have := mem_range.mp hd
    exact shadow Q _ hq (by omega)
  · refine sum_congr rfl fun d hd => ?_
    have := mem_range.mp hd
    exact shadow Q _ hq (by omega)

lemma shadow_cut_identity (Q X h : ℕ) (hq : 0 < Q) (hx : 2*h ≤ X) :
    shifted X h (cut X Q h (coeff Q (selbergW Q))) = shadowCut Q X h := by
  funext i
  by_cases t : X < i
  · simp only [shifted,cut,shadowCut,t,↓reduceIte]
    rw [haar_of_tail Q h i (by omega),shadow_window Q h i hq (by omega)]
  · simp [shifted,shadowCut,t]

def shadowBand (N X h Q : ℕ) : ℝ :=
  let v := shadowCut Q X h
  (11*cv v v N + 8*cv v v (N-h) + 2*cv v v (N-2*h))/(12*h)

def shadowSum (N L : ℕ) (Q : ℕ → ℕ) : ℝ :=
  ∑ k ∈ range L, shadowBand N (cutoffH L) (2^k) (Q k)

theorem shadow_transfer (N L : ℕ) (Q : ℕ → ℕ) (C : ℝ) (hn : 3 ≤ N)
    (a : admissible N L) (hc : 0 ≤ C) (s : SelbergInput C)
    (ok : ∀ k < L, 1 ≤ Q k ∧ Q k ≤ 2^k ∧ Q k ^ 3 ≤ N * 2^k) :
    |tri N raw raw - shadowSum N L Q| ≤ (442392+21888*C)*N*(Real.log N)^2 := by
  have e : shadowSum N L Q = adjustedSum N L Q (fun k => coeff (Q k) (selbergW (Q k))) := by
    unfold shadowSum adjustedSum
    refine sum_congr rfl fun k hk => ?_
    have kl := mem_range.mp hk
    have h : 2*2^k ≤ cutoffH L := by
      rw [cutoffH,ite_eq_right (by omega : L ≠ 0)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) kl.le)
    simp only [shadowBand,adjBand,adjusted,shadow_cut_identity _ _ _ (ok k kl).1 h]
  rw [e]
  convert selberg_target N L Q C hn a hc s ok using 1
  ring

def naturalQ (N k : ℕ) := min (2^k) (Nat.sqrt N)

theorem naturalQ_ok (N k : ℕ) (hn : 3 ≤ N) :
    1 ≤ naturalQ N k ∧ naturalQ N k ≤ 2^k ∧ naturalQ N k ^ 3 ≤ N * 2^k := by
  have h : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have b : naturalQ N k ≤ 2^k := min_le_left _ _
  have d : naturalQ N k ≤ Nat.sqrt N := min_le_right _ _
  refine ⟨le_min (Nat.one_le_pow k 2 (by decide)) h,b,?_⟩
  rw [pow_succ]
  exact Nat.mul_le_mul (by rw [sq]; exact Nat.le_sqrt.mp d) b

def ShadowBound : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
    |shadowSum N L (naturalQ N)| ≤ B*N*(Real.log N)^2

theorem shadow_iff (C : ℝ) (hc : 0 ≤ C) (s : SelbergInput C) :
    SharpBound ↔ ShadowBound := by
  have err (N L : ℕ) (hn : 3 ≤ N) (a : admissible N L) :=
    abs_le.mp (shadow_transfer N L (naturalQ N) C hn a hc s (fun k _ => naturalQ_ok N k hn))
  constructor
  · rintro ⟨B,hb,b⟩
    refine ⟨B+(442392+21888*C),by positivity,?_⟩
    intro N L hn a
    have e := err N L hn a
    have d := abs_le.mp (b N (by omega))
    rw [abs_le]; constructor <;> linarith
  · rintro ⟨B,hb,b⟩
    refine ⟨B+(442392+21888*C)+2,by positivity,?_⟩
    intro N hn
    by_cases n : N = 2
    · subst N
      have e : tri 2 raw raw = 1 := by
        norm_num [tri,show Icc 1 2 = ({1,2}:Finset ℕ) by decide,raw]
      rw [e,abs_one]
      have l : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      nlinarith [mul_nonneg (show 0 ≤ B+(442392+21888*C) by positivity) (sq_nonneg (Real.log 2))]
    have n3 : 3 ≤ N := by omega
    obtain ⟨L,a⟩ := choose_hscale N hn
    have e := err N L n3 a
    have d := abs_le.mp (b N L n3 a)
    have z : 0 ≤ (N:ℝ)*(Real.log N)^2 := by positivity
    rw [abs_le]; constructor <;> linarith

theorem rh_shadow_iff (input : RiemannHypothesis → ∃ C, 0 ≤ C ∧ SelbergInput C) :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → ShadowBound) := by
  change (RiemannHypothesis → SharpBound) ↔ _
  constructor
  · intro h rh
    obtain ⟨C,hc,s⟩ := input rh
    exact (shadow_iff C hc s).mp (h rh)
  · intro h rh
    obtain ⟨C,hc,s⟩ := input rh
    exact (shadow_iff C hc s).mpr (h rh)

end
end TriangleSpectrum
#print axioms TriangleSpectrum.shadow_cut_identity
#print axioms TriangleSpectrum.shadow_transfer
#print axioms TriangleSpectrum.rh_shadow_iff
