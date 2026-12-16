import RoughFifthBlueThreeVisibleCredit
import RoughFifthBlueReverseShort

open Finset Filter

namespace RoughFifthSwitch

private noncomputable abbrev cols (N a Y : ℕ) :=
  (Nat.primesLE Y).sigma fun p => (Icc 1 (reverseLevel N)).filter
    (fun d => ¬p ∣ d ∧ (a*N).Coprime (p*d))

/-- Weight of the column after pairing d with pd, on the log-prime measure. -/
noncomputable def pairedColumnKernel (N a p d w : ℕ) : ℝ :=
  if p*d ≤ reverseLevel N then
    Real.log (p:ℝ)/(Real.log ((N-a*w:ℕ):ℝ)*Real.log (w:ℝ))
  else reverseKernel N a (Real.log (d:ℝ)) w

/-- Actual weighted prime-column mass minus its exact totient model. -/
noncomputable def pairedColumnDiscrepancy (N a p d : ℕ) : ℝ :=
  ∑ w ∈ Ioc (N/(3*a)) ((2*N-1)/(3*a)),
    pairedColumnKernel N a p d w *
    ((if p*d ∣ N-a*w then primeLogWeight w else 0)-1/((p*d).totient:ℝ))

private theorem step_error {N a m w : ℕ} (hw : 0 < w) :
    reversePrefixError N a m w - reversePrefixError N a m (w-1) =
    (if m ∣ N-a*w then primeLogWeight w else 0)-1/(m.totient:ℝ) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  unfold reversePrefixError
  simp only [Nat.succ_sub_one,sum_filter]
  rw [sum_Ioc_succ_top (Nat.zero_le v)]
  push_cast
  ring

private theorem row_abs_bound {N a Y : ℕ} (hN : 81 ≤ N) (ha : 0 < a) (haN : a^2 ≤ N)
    (hL : 4 ≤ Real.log (N:ℝ)) (hY : (Y:ℝ) ≤ (N:ℝ)^(1/100:ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ t ∈ Icc (N/(3*a)) ((2*N-1)/(3*a)),
      (∑ i ∈ cols N a Y, |reversePrefixError N a (i.1*i.2) t|) ≤ B) :
    (∑ i ∈ cols N a Y, |pairedColumnDiscrepancy N a i.1 i.2|) ≤ 4*B := by
  classical
  let C := Real.log (N:ℝ)/4
  let b := fun n : ℕ => Real.log (n:ℝ)/C
  let S := cols N a Y
  let I := Ioc (N/(3*a)) ((2*N-1)/(3*a))
  let x := fun i : Σ _ : ℕ, ℕ =>
    if i.1*i.2 ≤ reverseLevel N then b i.1 else 1-b i.2
  let y := fun i : Σ _ : ℕ, ℕ =>
    if i.1*i.2 ≤ reverseLevel N then -(b i.1) else b i.2
  let E := fun (i : Σ _ : ℕ, ℕ) t => reversePrefixError N a (i.1*i.2) t
  let c := fun i : Σ _ : ℕ, ℕ => if 0 ≤ pairedColumnDiscrepancy N a i.1 i.2 then (1:ℝ) else -1
  have hc (i) : |c i| = 1 := by dsimp [c]; split <;> norm_num
  have habs (i) : |pairedColumnDiscrepancy N a i.1 i.2| =
      c i * pairedColumnDiscrepancy N a i.1 i.2 := by
    dsimp [c]; split <;> rename_i h
    · rw [abs_of_nonneg h,one_mul]
    · rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hC : 0 < C := by dsimp [C]; linarith
  have hb (n : ℕ) (hn0 : 0 < n) (h : (n:ℝ) ≤ (N:ℝ)^(1/4:ℝ)) :
      0 ≤ b n ∧ b n ≤ 1 := by
    have hlog := Real.log_le_log (by exact_mod_cast hn0 : 0 < (n:ℝ)) h
    rw [Real.log_rpow (zero_lt_one.trans_le hn)] at hlog
    exact ⟨div_nonneg (Real.log_natCast_nonneg _) hC.le,(div_le_one hC).mpr (by dsimp [C]; linarith)⟩
  have hxy (i) (hi : i ∈ S) : |c i*x i| ≤ 1 ∧ |c i*y i| ≤ 1 := by
    obtain ⟨hp,hd⟩ := mem_sigma.mp hi
    obtain ⟨hpY,hprime⟩ := Nat.mem_primesLE.mp hp
    obtain ⟨hd1,hdD⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hbp := hb i.1 hprime.pos (((by exact_mod_cast hpY : (i.1:ℝ) ≤ Y).trans hY).trans
      (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/100:ℝ) ≤ 1/4)))
    have hbd := hb i.2 hd1 ((by exact_mod_cast hdD : (i.2:ℝ) ≤ reverseLevel N).trans
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    simp only [abs_mul,hc,one_mul,x,y]
    split <;> simp only [abs_neg,abs_of_nonneg hbp.1,abs_of_nonneg hbd.1,
      abs_of_nonneg (sub_nonneg.mpr hbd.2)] <;> constructor <;> linarith
  have hmix (i : Σ _ : ℕ, ℕ) (w : ℕ) : pairedColumnKernel N a i.1 i.2 w =
      x i*reverseKernel N a 0 w + y i*reverseKernel N a C w := by
    have hp := div_mul_cancel₀ (Real.log (i.1:ℝ)) hC.ne'
    have hd := div_mul_cancel₀ (Real.log (i.2:ℝ)) hC.ne'
    change b i.1*C = _ at hp
    change b i.2*C = _ at hd
    simp only [pairedColumnKernel,x,y,reverseKernel,div_eq_mul_inv,mul_inv_rev]
    split
    · linear_combination -(Real.log ((N-a*w:ℕ):ℝ))⁻¹*(Real.log (w:ℝ))⁻¹ * hp
    · linear_combination (Real.log ((N-a*w:ℕ):ℝ))⁻¹*(Real.log (w:ℝ))⁻¹ * hd
  have hAb := blue_two_kernel_abel hN ha haN hL S (fun i => c i*x i) (fun i => c i*y i) E
    hB (fun i hi => (hxy i hi).1) (fun i hi => (hxy i hi).2) hE
  have heq : (∑ i ∈ S, |pairedColumnDiscrepancy N a i.1 i.2|) =
      ∑ w ∈ I, ∑ i ∈ S, ((c i*x i)*reverseKernel N a 0 w +
        (c i*y i)*reverseKernel N a C w)*(E i w-E i (w-1)) := by
    simp_rw [habs,pairedColumnDiscrepancy,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro w hw
    apply sum_congr rfl
    intro i _
    dsimp only [E]
    rw [step_error ((Nat.zero_le _).trans_lt (mem_Ioc.mp hw).1),hmix]
    ring
  exact (le_abs_self _).trans (heq ▸ hAb)

/-- Total absolute weighted discrepancies over all actual coprime small-prime
columns. The same modulus may occur under several distinct small primes. -/
theorem blue_joint_weighted_prime_columns (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ Y : ℕ, (Y:ℝ) ≤ (N:ℝ)^(1/100:ℝ) →
      (∑ uv ∈ switchPairs N (blueCut N), ∑ p ∈ Nat.primesLE Y,
        let a := uv.1*uv.2
        ∑ d ∈ (Icc 1 (reverseLevel N)).filter (fun d => ¬p ∣ d ∧ (a*N).Coprime (p*d)),
          |pairedColumnDiscrepancy N a p d|) ≤ ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  classical
  filter_upwards [blue_joint_small_prime_column_bv (ε/4) (by positivity),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 4,
    eventually_ge_atTop (81 : ℕ)] with N hBV hL hN Y hY
  let P := switchPairs N (blueCut N)
  let H := fun (a t : ℕ) => ∑ i ∈ cols N a Y, |reversePrefixError N a (i.1*i.2) t|
  have hRange (a : ℕ) : N/(3*a) ≤ (2*N-1)/(3*a) ∧ a*((2*N-1)/(3*a)) ≤ N := by
    constructor
    · exact Nat.div_le_div_right (by omega)
    · have h := Nat.div_mul_le_self (2*N-1) (3*a)
      rw [show (2*N-1)/(3*a)*(3*a) = 3*(a*((2*N-1)/(3*a))) by ring] at h
      omega
  have hMax (uv : ℕ × ℕ) : ∃ t ∈ Icc (N/(3*(uv.1*uv.2))) ((2*N-1)/(3*(uv.1*uv.2))),
      ∀ s ∈ Icc (N/(3*(uv.1*uv.2))) ((2*N-1)/(3*(uv.1*uv.2))), H (uv.1*uv.2) s ≤ H (uv.1*uv.2) t :=
    exists_max_image _ _ (nonempty_Icc.mpr (hRange _).1)
  choose T hT hBest using hMax
  have hBudget := hBV Y hY T (fun uv _ => ⟨(mem_Icc.mp (hT uv)).1,
    (Nat.mul_le_mul_left _ (mem_Icc.mp (hT uv)).2).trans (hRange _).2⟩)
  have hsum : (∑ uv ∈ P, H (uv.1*uv.2) (T uv)) ≤ (ε/4)*((N:ℝ)/(Real.log (N:ℝ))^2) := by
    simpa only [P,H,cols,sum_sigma'] using hBudget
  refine le_trans (b := ∑ uv ∈ P, 4*H (uv.1*uv.2) (T uv)) (sum_le_sum ?_) ?_
  · intro uv huv
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
    have ha := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
    have h := row_abs_bound hN ha (blueCut_square (by omega) (mem_filter.mp huv).2.2.1) hL hY
      (sum_nonneg (fun _ _ => abs_nonneg _)) (hBest uv)
    simpa only [cols,sum_sigma'] using h
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)

#print axioms blue_joint_weighted_prime_columns

end RoughFifthSwitch
