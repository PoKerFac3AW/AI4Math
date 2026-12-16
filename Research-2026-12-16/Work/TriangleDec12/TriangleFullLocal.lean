import TriangleFull
open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

theorem whole_mean (D E : ℕ) (he : 1 ≤ E) :
    (∑ p ∈ primeBlock D E, vonMangoldt p / (p:ℝ)) ≤ 2 * Real.log E := by
  have pos : (0:ℝ) < E := by exact_mod_cast he
  have l := Real.log_nonneg (show (1:ℝ) ≤ E by exact_mod_cast he)
  have hsum : (∑ p ∈ primeBlock D E, vonMangoldt p * ((E/p:ℕ):ℝ)) ≤ (E:ℝ) * Real.log E := by
    simp_rw [← multiples,mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _n ∈ Ioc 0 E, Real.log E := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨a,b⟩ := mem_Ioc.mp hn
        apply le_trans _ (Real.log_le_log (by exact_mod_cast a : (0:ℝ)<n) (by exact_mod_cast b : (n:ℝ) ≤ E))
        rw [← vonMangoldt_sum]
        have eq : (∑ p ∈ primeBlock D E, vonMangoldt p * hit p n) =
            ∑ p ∈ (primeBlock D E).filter (· ∣ n), vonMangoldt p := by simp [sum_filter,hit]
        rw [eq]
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
        exact fun p hp => Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2,a.ne'⟩
      _ = _ := by simp [Nat.card_Ioc]
  apply le_of_mul_le_mul_left _ pos
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primeBlock D E, 2 * (vonMangoldt p * ((E/p:ℕ):ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h,pr⟩ := mem_filter.mp hp
      have b := (mem_Ioc.mp h).2
      have p0 : (0:ℝ) < p := by exact_mod_cast pr.pos
      have hf : (E:ℝ)/p ≤ 2*((E/p:ℕ):ℝ) := by
        rw [div_le_iff₀ p0]
        have a := Nat.div_add_mod E p
        have c := Nat.mod_lt E pr.pos
        have d := Nat.mul_le_mul_left p (Nat.div_pos b pr.pos)
        rw [Nat.mul_one] at d
        rw [mul_assoc,mul_comm ((E/p:ℕ):ℝ)]
        exact_mod_cast (show E ≤ 2*(p*(E/p)) by omega)
      calc
        _ = ((E:ℝ)/p)*vonMangoldt p := by ring
        _ ≤ 2*((E/p:ℕ):ℝ)*vonMangoldt p := mul_le_mul_of_nonneg_right hf vonMangoldt_nonneg
        _ = _ := by ring
    _ ≤ _ := by rw [← mul_sum]; linarith

theorem full_local (D E P Q N M B H : ℕ) (v : ℕ → ℝ) (C : ℝ)
    (hm : E ≤ M) (hn : M+B+1+H+Q < N) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hl : H ≤ D+1)
    (hq : 1 ≤ Q) (hp : P ≤ Q) (hr : H ≤ P+1)
    (hes : E^2 ≤ N-H) (hqs : Q^2 ≤ N-H) (hC : 0 ≤ C)
    (h0 : v 0 = 0) (hend : v H = 0) (hv : ∀ i ≤ H, |v i| ≤ 1)
    (hs : (H:ℝ) * (∑ i ∈ range H, (v (i+1)-v i)^2) ≤ C^2) :
    |localPair D E P Q N M B H (fun i => v (i+1))| ≤ (7+2*C) * fullCost N := by
  let w := fun i => v (i+1)
  let u := fun i => v (H-i)
  have hu : (H:ℝ) * (∑ i ∈ range H, (u (i+1)-u i)^2) ≤ C^2 := by
    rw [← sum_range_reflect]
    apply le_trans _ hs
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    unfold u
    rw [show H-(H-1-i+1)=i by omega,show H-(H-1-i)=i+1 by omega]
    ring
  have a := full_center D E P Q N M B H v C hm (by omega) hb hh he hd hl hq hp hr
    (by omega) (by omega) hC h0 hend (fun i h => hv i h.le) hs
  have b := full_center D E P Q (N-H) M B H u C hm (by omega) hb hh he hd hl hq hp hr
    hes hqs hC (by simpa [u] using hend) (by simpa [u] using h0) (fun i _ => hv _ (Nat.sub_le _ _)) hu

  have hsmall : (4:ℝ) ≤ ((N-H:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ N-H by omega)
  have hbig : ((N-H:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N H
  have l4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have l := Real.log_le_log (by norm_num : (0:ℝ) < 4) hsmall
  have ln := Real.log_le_log (by linarith : (0:ℝ) < ((N-H:ℕ):ℝ)) hbig
  have ls := l4.trans l
  have lb := ls.trans ln
  have k : fullCost (N-H) ≤ fullCost N := by unfold fullCost; gcongr
  have hw : (∑ i ∈ range H, w i ^ 2) ≤ (H:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range H, (1:ℝ) := by
        refine sum_le_sum fun i hi => ?_
        have ht := abs_le.mp (hv (i+1) (mem_range.mp hi))
        unfold w; nlinarith [ht.1,ht.2]
      _ = _ := by simp
  have base : |baseline D E P Q N M B H w| ≤ fullCost N := by
    unfold baseline
    rw [abs_mul,abs_of_nonneg (sum_nonneg (s := primeBlock D E) (fun p _ => div_nonneg (vonMangoldt_nonneg (n := p)) (Nat.cast_nonneg p)))]
    apply (mul_le_mul (whole_mean D E he) (ripple_total P Q N M B H w hp (by omega) hw) (abs_nonneg _) (by positivity)).trans
    have hprod : (H:ℝ)*Q ≤ 2*N := by
      exact_mod_cast (show H*Q ≤ 2*N by
        apply le_trans (Nat.mul_le_mul_right Q (show H ≤ 2*Q by omega))
        rw [mul_assoc,← sq]; omega)
    calc
      _ = 2 * Real.log E * Real.log 4 * ((H:ℝ)*Q) := by ring
      _ ≤ 2 * Real.log N * Real.log N * (2*N) := by
        have e0 := Real.log_nonneg (show (1:ℝ) ≤ E by exact_mod_cast he)
        gcongr <;> first | exact hsmall.trans hbig | exact_mod_cast (show E ≤ N by omega)
      _ = _ := by unfold fullCost; ring
  have eq : localPair D E P Q N M B H w = smoothPair (fluct D E) (fluct P Q) v N M B H -
      smoothPair (fluct D E) (fluct P Q) u (N-H) M B H + baseline D E P Q N M B H w := by
    unfold localPair smoothPair baseline ripple
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun n hn' => ?_
    have := (mem_Ioc.mp hn').2
    have hosc : osc (N-n) H w (strip P Q) = osc (N-n) H w (fluct P Q) := by
      unfold osc fluct
      exact sum_congr rfl fun i _ => by ring
    rw [hosc,reflect_window _ _ _ v (by omega) h0 hend,show N-n-H=N-H-n by omega]
    unfold u fluct
    ring
  change |localPair D E P Q N M B H w| ≤ _
  rw [eq]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) base).trans
  have b' := b.trans (mul_le_mul_of_nonneg_left k (by positivity))
  linarith
end
end TrianglePrimitive
#print axioms TrianglePrimitive.full_local

