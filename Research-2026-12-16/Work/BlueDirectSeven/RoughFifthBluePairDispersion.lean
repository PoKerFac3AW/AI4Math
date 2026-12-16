import RoughFifthBlueOuterPairs
import Mathlib.Data.Nat.Dist
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset Filter
namespace RoughFifthSwitch

def divisorColumnRows (N q : ℕ) (S : Finset Triple) := S.filter (fun t => q ∣ reflected N t)

/-- Two rows of the same column can have different original multipliers uv.
The distance is measured in their reflected integers, before division by q. -/
def localPair (N H : ℕ) (t x : Triple) : Prop :=
  Nat.dist (reflected N t) (reflected N x) ≤ H ∨ ¬ (t.1*t.2.1).Coprime (x.1*x.2.1)

noncomputable def columnCorrelation (N H q : ℕ) (S : Finset Triple) (W : ℕ → Triple → ℝ)
    (localPart : Bool) : ℝ := by
  classical
  let U := divisorColumnRows N q S
  exact ∑ t ∈ U, ∑ x ∈ U.filter (fun x => decide (localPair N H t x) = localPart), W q t * W q x

private theorem cofactor_injection {N q : ℕ} {S : Finset Triple}
    (hs : S ⊆ switchBox N (blueCut N)) :
    Set.InjOn (fun t => reflected N t/q) (divisorColumnRows N q S) := by
  intro t ht x hx he
  obtain ⟨htS,htdiv⟩ := mem_filter.mp ht
  obtain ⟨hxS,hxdiv⟩ := mem_filter.mp hx
  apply blue_reflection_injective N (hs htS) (hs hxS)
  change reflected N t/q = reflected N x/q at he
  rw [← Nat.div_mul_cancel htdiv,← Nat.div_mul_cancel hxdiv,he]

private theorem divisor_rows_card {N q : ℕ} {S : Finset Triple}
    (hs : S ⊆ switchBox N (blueCut N)) (hq : 0 < q) :
    (divisorColumnRows N q S).card ≤ N/q := by
  classical
  rw [← card_image_of_injOn (cofactor_injection hs)]
  apply (card_le_card (t:=Icc 1 (N/q)) ?_).trans
  · simp
  · rintro b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    obtain ⟨htS,hd⟩ := mem_filter.mp ht
    have hi := (mem_filter.mp (hs htS)).2.2.2.2.2.2
    have hh : 3*product t < 2*N := by simpa only [product,mul_assoc] using hi
    have hn : 0 < reflected N t := Nat.sub_pos_of_lt (by omega)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hd) hq,Nat.div_le_div_right (Nat.sub_le ..)⟩

private theorem dist_window {b j B : ℕ} (h : Nat.dist b j ≤ B) : j ∈ Icc (b-B) (b+B) := by
  rw [Nat.dist] at h
  rw [mem_Icc]
  omega

private theorem nearby_rows_card {N q H : ℕ} {S : Finset Triple}
    (hs : S ⊆ switchBox N (blueCut N)) (hq : 0 < q) {t : Triple} (ht : t ∈ divisorColumnRows N q S) :
    ((divisorColumnRows N q S).filter (fun x => Nat.dist (reflected N t) (reflected N x) ≤ H)).card ≤
      2*(H/q)+1 := by
  let b := reflected N t/q
  let B := H/q
  have inj := (cofactor_injection hs (q:=q)).mono
    (filter_subset (fun x => Nat.dist (reflected N t) (reflected N x) ≤ H) _)
  rw [← card_image_of_injOn inj]
  apply (card_le_card (t:=Icc (b-B) (b+B)) ?_).trans
  · rw [Nat.card_Icc]; change b+B+1-(b-B) ≤ 2*B+1; omega
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨hxU,hd⟩ := mem_filter.mp hx
    have he₁ := Nat.div_mul_cancel (mem_filter.mp ht).2
    have he₂ := Nat.div_mul_cancel (mem_filter.mp hxU).2
    have hd' : Nat.dist b (reflected N x/q) ≤ B := (Nat.le_div_iff_mul_le hq).mpr (by
      rw [← Nat.dist_mul_right,he₁,he₂]; exact hd)
    exact dist_window hd'

private theorem prime_block_card {N p q : ℕ} {S : Finset Triple} (hs : S ⊆ switchBox N (blueCut N))
    (hcop : p.Coprime q) :
    ((divisorColumnRows N q S).filter (fun x => p ∣ x.1*x.2.1)).card ≤ N/(p*q)+1 := by
  classical
  let A := (divisorColumnRows N q S).filter (fun x => p ∣ x.1*x.2.1)
  have data (x : Triple) (hx : x ∈ A) :
      x ∈ switchBox N (blueCut N) ∧ reflected N x ≡ N [MOD p] ∧ reflected N x ≡ 0 [MOD q] := by
    obtain ⟨hxU,hp⟩ := mem_filter.mp hx
    obtain ⟨hxS,hq⟩ := mem_filter.mp hxU
    have ht := hs hxS
    have hhi := (mem_filter.mp ht).2.2.2.2.2.2
    have hi : 3*product x < 2*N := by simpa only [product,mul_assoc] using hhi
    have hle : reflected N x ≤ N := Nat.sub_le ..
    refine ⟨ht,(Nat.modEq_iff_dvd' hle).mpr ?_,Nat.modEq_zero_iff_dvd.mpr hq⟩
    rw [reflected,Nat.sub_sub_self (show product x ≤ N by omega)]
    exact hp.trans (dvd_mul_right _ x.2.2)
  let f := fun x => reflected N x/(p*q)
  have hinj : Set.InjOn f A := by
    intro t ht x hx he
    obtain ⟨htB,htp,htq⟩ := data t ht
    obtain ⟨hxB,hxp,hxq⟩ := data x hx
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨htp.trans hxp.symm,htq.trans hxq.symm⟩
    apply blue_reflection_injective N htB hxB
    change reflected N t%(p*q) = reflected N x%(p*q) at hm
    change reflected N t/(p*q) = reflected N x/(p*q) at he
    calc
      _ = reflected N t%(p*q)+(p*q)*(reflected N t/(p*q)) := (Nat.mod_add_div ..).symm
      _ = _ := by rw [hm,he,Nat.mod_add_div]
  change A.card ≤ _
  rw [← card_image_of_injOn hinj]
  apply (card_le_card (t:=range (N/(p*q)+1)) ?_).trans (by simp)
  intro j hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le ..)))

private theorem local_rows_card {N H q : ℕ} {S : Finset Triple}
    (hs : S ⊆ switchBox N (blueCut N)) (hq : 0 < q)
    (hH : ∀ t ∈ S, N/t.1 ≤ H) {t : Triple} (ht : t ∈ divisorColumnRows N q S) :
    (by classical exact ((divisorColumnRows N q S).filter (localPair N H t)).card) ≤ 4*(H/q)+3 := by
  classical
  let U := divisorColumnRows N q S
  obtain ⟨htS,hd⟩ := mem_filter.mp ht
  obtain ⟨hm,huv,_,_,hac,_,hi⟩ := mem_filter.mp (hs htS)
  have hu := (mem_filter.mp (mem_product.mp hm).1).2
  have hv := (mem_filter.mp (mem_product.mp (mem_product.mp hm).2).1).2
  have hhi : 3*product t < 2*N := by simpa only [product,mul_assoc] using hi
  have he : product t+reflected N t=N := Nat.add_sub_of_le (by omega)
  have primitive (p : ℕ) (hp : p.Prime) (hpa : p ∣ t.1*t.2.1) : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr (fun hh => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpa
      (he ▸ dvd_add (hpa.trans (dvd_mul_right _ t.2.2)) (hh.trans hd)) hac)
  let close := U.filter (fun x => Nat.dist (reflected N t) (reflected N x) ≤ H)
  let block := fun p : ℕ => U.filter (fun x => p ∣ x.1*x.2.1)
  have hsub : U.filter (localPair N H t) ⊆ close ∪ block t.1 ∪ block t.2.1 := by
    intro x hx
    obtain ⟨hxU,hx'⟩ := mem_filter.mp hx
    rcases hx' with h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hxU,h⟩))
    · by_cases hp : t.1 ∣ x.1*x.2.1
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hxU,hp⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hxU,by
          by_contra hh
          exact h (Nat.coprime_mul_iff_left.mpr
            ⟨hu.coprime_iff_not_dvd.mpr hp,hv.coprime_iff_not_dvd.mpr hh⟩)⟩)
  have hblk (p : ℕ) (hp : p.Prime) (hpa : p ∣ t.1*t.2.1) (hup : t.1 ≤ p) :
      (block p).card ≤ H/q+1 := by
    have hb := prime_block_card hs (primitive p hp hpa)
    rw [← Nat.div_div_eq_div_mul] at hb
    exact hb.trans (Nat.add_le_add_right (Nat.div_le_div_right
      ((Nat.div_le_div_left hup hu.pos).trans (hH t htS))) 1)
  have hclose := nearby_rows_card (H:=H) hs hq ht
  have hsmall := hblk t.1 hu (dvd_mul_right ..) le_rfl
  have hlarge := hblk t.2.1 hv (dvd_mul_left ..) huv.le
  have h₁ := (card_le_card hsub).trans (card_union_le ..)
  have h₂ := card_union_le close (block t.1)
  change close.card ≤ _ at hclose
  apply h₁.trans
  omega

private theorem correlation_near_bound {N H q : ℕ} {S : Finset Triple}
    (hs : S ⊆ switchBox N (blueCut N)) (hq : 0 < q) {W : ℕ → Triple → ℝ}
    (hH : ∀ t ∈ S, N/t.1 ≤ H)
    (hw : ∀ t ∈ divisorColumnRows N q S, |W q t| ≤ 1) :
    (q:ℝ)*|columnCorrelation N H q S W true| ≤ (N:ℝ)*(4*((H:ℝ)/q)+3) := by
  classical
  let U := divisorColumnRows N q S
  have hloc (t : Triple) (ht : t ∈ U) :
      |∑ x ∈ U.filter (localPair N H t), W q t*W q x| ≤ (4*(H/q)+3:ℕ) := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans
    · simpa only [sum_const,nsmul_eq_mul,mul_one] using (Nat.cast_le (α:=ℝ)).mpr (local_rows_card hs hq hH ht)
    · intro x hx
      rw [abs_mul]
      exact (mul_le_mul (hw t ht) (hw x (mem_filter.mp hx).1) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have huv : |columnCorrelation N H q S W true| ≤ (U.card:ℝ)*(4*(H/q)+3:ℕ) := by
    unfold columnCorrelation
    simp only [decide_eq_true_eq]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum hloc).trans_eq (by simp only [sum_const,nsmul_eq_mul]))
  have hcount : (q:ℝ)*(U.card:ℝ) ≤ N := by
    exact_mod_cast ((Nat.mul_le_mul_left q (divisor_rows_card hs hq)).trans (Nat.mul_div_le N q))
  have hratio : ((H/q:ℕ):ℝ) ≤ (H:ℝ)/q := (le_div_iff₀ (by exact_mod_cast hq)).mpr
    (by exact_mod_cast Nat.div_mul_le_self H q)
  calc
    _ ≤ (q:ℝ)*((U.card:ℝ)*(4*(H/q)+3:ℕ)) := mul_le_mul_of_nonneg_left huv (by positivity)
    _ = ((q:ℝ)*U.card)*(4*((H/q:ℕ):ℝ)+3) := by push_cast; ring
    _ ≤ _ := mul_le_mul hcount (by linarith only [hratio]) (by positivity) (Nat.cast_nonneg _)

private theorem reciprocal_columns {N : ℕ} {P : Finset ℕ} (hp : P ⊆ Icc 1 N) :
    (∑ q ∈ P, 1/(q:ℝ)) ≤ 1+Real.log (N:ℝ) := by
  apply (sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => by positivity)).trans
  rw [← harmonic_eq_interval]
  exact harmonic_le_one_add_log N

/-- Absolute near energy, including the exact prefactor from weighted Cauchy.
All columns and all original rows share this one estimate. -/
theorem blue_joint_near_energy {N Q H : ℕ} (hQ : Q ≤ N) {P : Finset ℕ} (hP : P ⊆ Icc 1 Q)
    {S : Finset Triple} (hs : S ⊆ switchBox N (blueCut N)) {W : ℕ → Triple → ℝ}
    (hH : ∀ t ∈ S, N/t.1 ≤ H)
    (hw : ∀ q ∈ P, ∀ t ∈ divisorColumnRows N q S, |W q t| ≤ 1) :
    let L := 1+Real.log (N:ℝ)
    (∑ q ∈ P, 1/(q:ℝ)) * (∑ q ∈ P, (q:ℝ)*|columnCorrelation N H q S W true|) ≤
      L*(N:ℝ)*(3*(Q:ℝ)+4*(H:ℝ)*L) := by
  let L := 1+Real.log (N:ℝ)
  have hL := reciprocal_columns (hP.trans (Icc_subset_Icc_right hQ))
  have hcard : (P.card:ℝ) ≤ Q := by exact_mod_cast (card_le_card hP).trans (by simp)
  have he : (∑ q ∈ P, (q:ℝ)*|columnCorrelation N H q S W true|) ≤ (N:ℝ)*(3*Q+4*(H:ℝ)*L) := calc
    _ ≤ ∑ q ∈ P, (N:ℝ)*(4*((H:ℝ)/q)+3) := sum_le_sum (fun q hq =>
      correlation_near_bound hs (mem_Icc.mp (hP hq)).1 hH (hw q hq))
    _ = (N:ℝ)*(3*(P.card:ℝ)+4*(H:ℝ)*∑ q ∈ P, 1/(q:ℝ)) := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_sum,add_comm]
      congr 1
      rw [mul_comm (P.card:ℝ),add_right_inj]
      apply sum_congr rfl
      intro q _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hcard (by norm_num))
      (mul_le_mul_of_nonneg_left hL (by positivity)))
      (Nat.cast_nonneg _)
  exact (mul_le_mul hL he (sum_nonneg (fun _ _ => by positivity))
    (show 0 ≤ L by dsimp [L]; linarith only [Real.log_natCast_nonneg N])).trans_eq (by ring)

theorem blue_joint_far_reduction {N H : ℕ} {P : Finset ℕ} (hp : ∀ q ∈ P, 0 < q)
    (S : Finset Triple) (W : ℕ → Triple → ℝ) :
    (∑ q ∈ P, ∑ t ∈ divisorColumnRows N q S, W q t)^2 ≤
      (∑ q ∈ P, 1/(q:ℝ)) * (∑ q ∈ P, (q:ℝ)*|columnCorrelation N H q S W true|) +
      (∑ q ∈ P, 1/(q:ℝ)) * (∑ q ∈ P, (q:ℝ)*columnCorrelation N H q S W false) := by
  classical
  let X := fun q => ∑ t ∈ divisorColumnRows N q S, W q t
  have he (q : ℕ) : X q ^ 2 = columnCorrelation N H q S W true + columnCorrelation N H q S W false := by
    unfold X columnCorrelation
    rw [pow_two,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rw [mul_sum]
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    rw [sum_filter_add_sum_filter_not]
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (r:=X) (f:=fun q => 1/(q:ℝ))
    (g:=fun q => (q:ℝ)*(X q)^2) P (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun q hq => by
      have h : (q:ℝ) ≠ 0 := by exact_mod_cast (hp q hq).ne'
      rw [← mul_assoc,one_div_mul_cancel h,one_mul])
  apply hcs.trans
  rw [← mul_add,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun _ _ => by positivity))
  apply sum_le_sum
  intro q _
  rw [he,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg q)) le_rfl

#print axioms blue_joint_near_energy
#print axioms blue_joint_far_reduction

noncomputable def dispersionDenom (N : ℕ) := ⌊(Real.log (N:ℝ))^8⌋₊+1
noncomputable def dispersionWidth (N : ℕ) := N/dispersionDenom N

private theorem width_support :
    ∀ᶠ N : ℕ in atTop, dispersionDenom N ≤ reverseLevel N+1 ∧
      ∀ t ∈ switchBox N (blueCut N), N/t.1 ≤ dispersionWidth N := by
  classical
  have hg := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (8:ℝ) (by norm_num : (0:ℝ)<1/5)).bound zero_lt_one)
  filter_upwards [hg,eventually_ge_atTop (1:ℕ)] with N h hN
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  change ‖(Real.log (N:ℝ))^(8:ℝ)‖ ≤ 1*‖(N:ℝ)^(1/5:ℝ)‖ at h
  rw [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _),
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    show (8:ℝ)=((8:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
  refine ⟨Nat.succ_le_succ (Nat.floor_le_floor (h.trans
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/5:ℝ)≤1/4)))),?_⟩
  intro t ht
  have hu : N < t.1^5 := (mem_filter.mp ht).2.2.2.1.1
  have he : (N:ℝ)^(1/5:ℝ) < t.1 := calc
    _ < ((t.1:ℝ)^5)^(1/5:ℝ) := Real.rpow_lt_rpow (Nat.cast_nonneg _) (by exact_mod_cast hu) (by norm_num)
    _ = _ := by rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]; norm_num
  have hB : dispersionDenom N ≤ t.1 := (Nat.floor_lt (pow_nonneg (Real.log_natCast_nonneg N) 8)).mpr
    (h.trans_lt he)
  exact Nat.div_le_div_left hB (Nat.succ_pos _)

/-- After weighted Cauchy, the whole near OR shared-original-prime part is
o(M²), simultaneously over even N, legitimate rows, weights and batches.
The remaining correlation involves only far rows with coprime multipliers. -/
theorem blue_pair_local_official (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ P ⊆ Icc 1 (N/(reverseLevel N+1)), ∀ S ⊆ switchBox N (blueCut N),
      ∀ W : ℕ → Triple → ℝ, (∀ q ∈ P, ∀ t ∈ divisorColumnRows N q S, |W q t| ≤ 1) →
      (∑ q ∈ P, 1/(q:ℝ)) * (∑ q ∈ P, (q:ℝ)*|columnCorrelation N (dispersionWidth N) q S W true|) ≤
        ε*((roughWindow N).card:ℝ)^2 := by
  obtain ⟨c,hc,hm⟩ := roughWindow_mass_eventually
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [width_support,hm,hg.eventually_ge_atTop 1,
    hg.eventually_ge_atTop (28/(ε*c^2)),eventually_ge_atTop (1:ℕ)] with N hs hm hl hk hN he P hp S hS W hw
  let B := dispersionDenom N
  let H := dispersionWidth N
  let l := Real.log (N:ℝ)
  let M : ℝ := (roughWindow N).card
  change 1 ≤ l at hl
  change 28/(ε*c^2) ≤ l at hk
  have hQ : N/(reverseLevel N+1) ≤ H := Nat.div_le_div_left hs.1 (Nat.succ_pos _)
  have hb := blue_joint_near_energy (Q:=H) (H:=H) (Nat.div_le_self ..)
    (hp.trans (Icc_subset_Icc_right hQ)) hS (fun t ht => hs.2 t (hS ht)) hw
  have hden : l^8 ≤ (B:ℝ) := (Nat.lt_floor_add_one (l^8)).le.trans_eq (by simp [B,dispersionDenom,l])
  have hh : (H:ℝ)*(B:ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N B
  have hH : (H:ℝ)*l^8 ≤ N := (mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg H)).trans hh
  have hL : 1+l ≤ 2*l := by linarith only [hl]
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hH0 : 0 ≤ (H:ℝ) := Nat.cast_nonneg _
  have h₁ : (1+l)*(N:ℝ)*(3*(H:ℝ)+4*(H:ℝ)*(1+l)) ≤ 28*l^2*(N:ℝ)*(H:ℝ) := calc
    _ ≤ (2*l)*(N:ℝ)*(3*((H:ℝ)*l)+4*(H:ℝ)*(2*l)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hL hn)
      · apply add_le_add
        · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hH0 hl) (by norm_num)
        · exact mul_le_mul_of_nonneg_left hL (by positivity)
      · positivity
      · positivity
    _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg l) hn) hH0]
  apply hb.trans (h₁.trans ?_)
  have hunit : 28 ≤ ε*c^2*l^2 := by
    have h := (div_le_iff₀ (mul_pos hε (sq_pos_of_pos hc))).mp hk
    have hs₂ : l ≤ l^2 := by nlinarith only [hl,sq_nonneg (l-1)]
    linarith only [h,mul_le_mul_of_nonneg_left hs₂ (mul_pos hε (sq_pos_of_pos hc)).le]
  have hmass : c*(N:ℝ) ≤ M*l^2 := hm he
  have hm2 := pow_le_pow_left₀ (mul_nonneg hc.le hn) hmass 2
  apply le_of_mul_le_mul_right (a:=l^6) _ (pow_pos (by linarith only [hl]) 6)
  calc
    28*l^2*(N:ℝ)*(H:ℝ)*l^6 = 28*(N:ℝ)*((H:ℝ)*l^8) := by ring
    _ ≤ 28*(N:ℝ)*(N:ℝ) := mul_le_mul_of_nonneg_left hH (by positivity)
    _ ≤ ε*l^2*(c*(N:ℝ))^2 := by
      have h := mul_le_mul_of_nonneg_right hunit (sq_nonneg (N:ℝ))
      nlinarith only [h]
    _ ≤ ε*l^2*(M*l^2)^2 := mul_le_mul_of_nonneg_left hm2 (by positivity)
    _ = _ := by change _ = ε*M^2*l^6; ring

#print axioms blue_pair_local_official

private noncomputable def outerPrimes (N : ℕ) := (Nat.primesLE N).filter (reverseLevel N < ·)

noncomputable def bulkPrimePairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((outerPrimes N).product (outerPrimes N)).filter
    (fun z => z.1 < z.2 ∧ z.1*z.2 ≤ N/(reverseLevel N+1))

noncomputable def bulkPairModuli (N : ℕ) := (bulkPrimePairs N).image (fun z => z.1*z.2)

private theorem pair_data {N r s : ℕ} (h : (r,s) ∈ bulkPrimePairs N) :
    r.Prime ∧ s.Prime ∧ r < s ∧ r*s ≤ N/(reverseLevel N+1) := by
  obtain ⟨hp,hrs,hm⟩ := mem_filter.mp h
  obtain ⟨hr,hs⟩ := mem_product.mp hp
  exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp hr).1).2,(Nat.mem_primesLE.mp (mem_filter.mp hs).1).2,hrs,hm⟩

private theorem bulk_subset (N : ℕ) : bulkPairModuli N ⊆ Icc 1 (N/(reverseLevel N+1)) := by
  intro q hq
  obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hq
  obtain ⟨hr,hs,_,hle⟩ := pair_data h
  exact mem_Icc.mpr ⟨Nat.mul_pos hr.pos hs.pos,hle⟩

noncomputable def bulkPairWeight (N q : ℕ) (t : Triple) : ℝ :=
  let S := afterCloseTwoVisible N
  let T := twoVisibleCrossings N S
  let V := roughNegativeRows N (S \ T)
  let n := reflected N t
  let k := ((outerPrimes N).filter (· ∣ n)).card
  if 2 ≤ k then
    ((if t ∈ T then (1:ℝ) else 0) - (if t ∈ V then 1 else 0)) *
      (Real.log (q:ℝ)/Real.log (n:ℝ)) / ((k-1:ℕ):ℝ)
  else 0

private theorem bulk_weight_bound {N q : ℕ} {t : Triple}
    (ht : t ∈ divisorColumnRows N q (afterCloseTwoVisible N)) : |bulkPairWeight N q t| ≤ 1 := by
  classical
  let n := reflected N t
  let S := afterCloseTwoVisible N
  let T := twoVisibleCrossings N S
  let V := roughNegativeRows N (S \ T)
  let k := ((outerPrimes N).filter (· ∣ n)).card
  have hs : |(if t ∈ T then (1:ℝ) else 0) - (if t ∈ V then 1 else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have hlog : |Real.log (q:ℝ)/Real.log (n:ℝ)| ≤ 1 := by
    by_cases hn : 1 < n
    · have hle := Nat.le_of_dvd (Nat.zero_lt_one.trans hn) (mem_filter.mp ht).2
      by_cases hq : q=0
      · simp [hq]
      have hqpos : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
      rw [abs_of_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))]
      exact (div_le_one (Real.log_pos (by exact_mod_cast hn))).mpr
        (Real.log_le_log hqpos (by exact_mod_cast hle))
    · rcases (show n=0 ∨ n=1 by omega) with h | h <;> simp [h]
  change |if 2 ≤ k then ((if t ∈ T then (1:ℝ) else 0) - (if t ∈ V then 1 else 0)) *
    (Real.log (q:ℝ)/Real.log (n:ℝ)) / ((k-1:ℕ):ℝ) else 0| ≤ 1
  by_cases hk : 2 ≤ k
  · simp only [hk, ite_true]
    rw [abs_div,abs_mul]
    have hk' : (1:ℝ) ≤ ((k-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ k-1 by omega)
    change _ / |((k-1:ℕ):ℝ)| ≤ 1
    rw [abs_of_nonneg (Nat.cast_nonneg (k-1) : (0:ℝ) ≤ ((k-1:ℕ):ℝ))]
    apply (div_le_one (zero_lt_one.trans_le hk')).mpr
    exact (mul_le_mul hs hlog (abs_nonneg _) zero_le_one).trans ((one_mul (1:ℝ)).le.trans hk')
  · simp [hk]

/-- Restrict the actual row-pair sum to bulk moduli and count each unordered
prime pair once. The negative three-prime row retains its divisor k-1. -/
theorem blue_bulk_pair_original_sum (N : ℕ) :
    (∑ q ∈ bulkPairModuli N, ∑ t ∈ divisorColumnRows N q (afterCloseTwoVisible N), bulkPairWeight N q t) =
    ∑ z ∈ bulkPrimePairs N, ∑ t ∈ (afterCloseTwoVisible N).filter
      (fun t => z.1 ∣ reflected N t ∧ z.2 ∣ reflected N t), bulkPairWeight N (z.1*z.2) t := by
  classical
  unfold bulkPairModuli
  rw [sum_image]
  · apply sum_congr rfl
    rintro ⟨r,s⟩ hz
    obtain ⟨hr,hs,hrs,_⟩ := pair_data hz
    have hc := (Nat.coprime_primes hr hs).mpr hrs.ne
    apply sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [divisorColumnRows,mem_filter]
    apply and_congr_right
    intro _
    exact ⟨fun h => ⟨(dvd_mul_right r s).trans h,(dvd_mul_left s r).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  · rintro ⟨r,s⟩ hz ⟨i,j⟩ hy he
    obtain ⟨hr,hs,hrs,_⟩ := pair_data hz
    obtain ⟨hi,hj,hij,_⟩ := pair_data hy
    change r*s=i*j at he
    have hri := (minFac_mul_of_primes hr hs hrs).symm.trans
      ((congrArg Nat.minFac he).trans (minFac_mul_of_primes hi hj hij))
    subst i
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hr.pos he)

/-- The two positive/negative populations from the frozen reduction, with
their real logarithmic weights. Only the far coprime quadratic terms remain. -/
theorem blue_actual_bulk_far_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      let P := bulkPairModuli N
      let S := afterCloseTwoVisible N
      let W := bulkPairWeight N
      (∑ z ∈ bulkPrimePairs N, ∑ t ∈ S.filter
        (fun t => z.1 ∣ reflected N t ∧ z.2 ∣ reflected N t), W (z.1*z.2) t)^2 ≤
      ε*((roughWindow N).card:ℝ)^2 +
        (∑ q ∈ P, 1/(q:ℝ)) * (∑ q ∈ P, (q:ℝ)*columnCorrelation N (dispersionWidth N) q S W false) := by
  classical
  filter_upwards [blue_pair_local_official ε hε] with N h he
  have hs : afterCloseTwoVisible N ⊆ switchBox N (blueCut N) := sdiff_subset.trans (sdiff_subset.trans
    (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))))
  have hnear := h he _ (bulk_subset N) _ hs _ (fun _ _ _ ht => bulk_weight_bound ht)
  dsimp only
  rw [← blue_bulk_pair_original_sum]
  exact (blue_joint_far_reduction (H:=dispersionWidth N) (fun _ hq => (mem_Icc.mp (bulk_subset N hq)).1)
    _ _).trans (add_le_add hnear le_rfl)

#print axioms blue_bulk_pair_original_sum
#print axioms blue_actual_bulk_far_bound

/-- Even choosing, separately in every bulk column, the most populated
original prime factor cannot produce a main-scale incidence count. -/
theorem blue_selected_prime_families (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ P ⊆ Icc 1 (N/(reverseLevel N+1)),
      ∀ S ⊆ switchBox N (blueCut N), ∀ p : ℕ → ℕ, (∀ q ∈ P, 1 < p q) →
      (∑ q ∈ P, (((divisorColumnRows N q S).filter (fun t => p q ∣ t.1*t.2.1)).card:ℝ)) ≤
        ε*((roughWindow N).card:ℝ) := by
  classical
  filter_upwards [blue_pair_local_official (ε^2) (sq_pos_of_pos hε)] with N hn he P hp S hS p hprime
  let W := fun (q : ℕ) (t : Triple) => if p q ∣ t.1*t.2.1 then (1:ℝ) else 0
  have hw (q : ℕ) (t : Triple) : |W q t| ≤ 1 := by dsimp [W]; split_ifs <;> norm_num
  have hnear := hn he P hp S hS W (fun q _ t _ => hw q t)
  have hfar (q : ℕ) (hq : q ∈ P) : columnCorrelation N (dispersionWidth N) q S W false=0 := by
    unfold columnCorrelation
    apply sum_eq_zero
    intro t _
    apply sum_eq_zero
    intro x hx
    have hnot : ¬ localPair N (dispersionWidth N) t x := of_decide_eq_false (mem_filter.mp hx).2
    by_cases ht : p q ∣ t.1*t.2.1
    · have hx' : ¬p q ∣ x.1*x.2.1 := fun hx' => hnot (Or.inr
        (Nat.not_coprime_of_dvd_of_dvd (hprime q hq) ht hx'))
      simp [W,hx']
    · simp [W,ht]
  have htotal := blue_joint_far_reduction (N:=N) (H:=dispersionWidth N)
    (fun _ hq => (mem_Icc.mp (hp hq)).1) S W
  have hf : (∑ q ∈ P, (q:ℝ)*columnCorrelation N (dispersionWidth N) q S W false)=0 :=
    sum_eq_zero (fun q hq => by rw [hfar q hq,mul_zero])
  rw [hf,mul_zero,add_zero] at htotal
  have hsum (q : ℕ) : (∑ t ∈ divisorColumnRows N q S, W q t) =
      (((divisorColumnRows N q S).filter (fun t => p q ∣ t.1*t.2.1)).card:ℝ) := by
    dsimp [W]
    rw [← sum_filter]; simp
  have h := htotal.trans hnear
  simp_rw [hsum,← mul_pow] at h
  exact le_of_not_gt (fun hh => h.not_gt (pow_lt_pow_left₀ hh (mul_nonneg hε.le (Nat.cast_nonneg _))
    (by decide : 2≠0)))

#print axioms blue_selected_prime_families

/-- Every paired modulus already lies beyond the square-root BV range. -/
theorem blue_pair_modulus_above_root {N r s : ℕ} (hr : reverseLevel N < r) (hs : reverseLevel N < s) :
    N < (r*s)^2 := (quarter_pow_bounds N).2.trans_le (by
      rw [show (reverseLevel N+1)^4 = ((reverseLevel N+1)*(reverseLevel N+1))^2 by ring]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul hr hs) 2)

/-- A paired prime product outside the bulk can only give the pure negative
cofactor 1 among the two populations under comparison. -/
theorem blue_pair_above_bulk_classes {N r s : ℕ} {t : Triple} (ht : t ∈ afterCloseTwoVisible N)
    (hr : r.Prime) (hs : s.Prime) (hrs : r<s) (hDr : reverseLevel N < r)
    (hrn : r ∣ reflected N t) (hsn : s ∣ reflected N t)
    (hc : logSquareCut N ≤ smallPrimeLimit (reverseLevel N)) (hc' : logSquareCut N ≤ reverseLevel N)
    (hbig : N/(reverseLevel N+1) < r*s) :
    let T := twoVisibleCrossings N (afterCloseTwoVisible N)
    t ∉ T ∧ (t ∈ roughNegativeRows N (afterCloseTwoVisible N \ T) ↔ reflected N t=r*s) := by
  have hd := ((Nat.coprime_primes hr hs).mpr hrs.ne).mul_dvd_of_dvd_of_dvd hrn hsn
  let m := reflected N t/(r*s)
  have hm : m*(r*s)=reflected N t := Nat.div_mul_cancel hd
  have hsmall : m ≤ reverseLevel N := by
    by_contra! h
    apply hbig.not_ge
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ h).trans (hm.le.trans (Nat.sub_le ..))
  obtain ⟨_,hp,hn⟩ := blue_pair_cofactor_classes ht hr hs hrs hDr hrn hsn hc hc'
  refine ⟨fun h => ?_,hn.trans ?_⟩
  · obtain ⟨_,_,_,_,_,_,hgt,_⟩ := hp.mp h
    exact hsmall.not_gt hgt
  · change (m=1 ∨ reverseLevel N < m ∧ m.Prime) ↔ _
    constructor
    · rintro (hone | ⟨hlarge, _⟩)
      · simpa only [hone,one_mul] using hm.symm
      · exact False.elim (hsmall.not_gt hlarge)
    · intro he
      left
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hr.pos hs.pos)
        (by simpa only [one_mul] using hm.trans he)

#print axioms blue_pair_modulus_above_root
#print axioms blue_pair_above_bulk_classes
end RoughFifthSwitch
