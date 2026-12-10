import RoughFifthBlueSquareTail
import Mathlib.NumberTheory.Chebyshev

open Filter Finset

namespace RoughFifthSwitch

private theorem blue_reflection_injective (N : ℕ) :
    Set.InjOn (reflected N) (switchBox N (blueCut N)) := by
  classical
  have data (t : Triple) (ht : t ∈ switchBox N (blueCut N)) :
      OrderedPrimes t ∧ product t < N := by
    obtain ⟨h,huv,hvw,_,_,_,hi⟩ := mem_filter.mp ht
    obtain ⟨hu,hvw'⟩ := mem_product.mp h
    obtain ⟨hv,hw⟩ := mem_product.mp hvw'
    have hhi : 3*product t < 2*N := by simpa only [product,mul_assoc] using hi
    exact ⟨⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,(mem_filter.mp hw).2,huv,hvw⟩,by omega⟩
  intro t ht s hs he
  obtain ⟨hto,htN⟩ := data t ht
  obtain ⟨hso,hsN⟩ := data s hs
  apply product_injOn hto hso
  change N-product t = N-product s at he
  omega

/-- Ordered reflected prime triples with the positive sign from
blue_central_triple_pos_iff. S may already exclude square-divisor rows. -/
noncomputable def crossingRepresentations (N : ℕ) (S : Finset Triple) : Finset Triple := by
  classical
  let D := reverseLevel N
  exact ((Nat.primesLE D).product ((Nat.primesLE D).product (Nat.primesLE N))).filter
    (fun x => x.1 < x.2.1 ∧ D < x.2.2 ∧ D < x.1*x.2.1 ∧ product x ∈ S.image (reflected N))

private theorem crossing_data {N : ℕ} {S : Finset Triple} {x : Triple}
    (hx : x ∈ crossingRepresentations N S) :
    OrderedPrimes x ∧ x.2.1 ≤ reverseLevel N ∧ reverseLevel N < x.2.2 ∧
      reverseLevel N < x.1*x.2.1 ∧ product x ∈ S.image (reflected N) := by
  classical
  obtain ⟨hm,hpq,hDr,hcross,himg⟩ := mem_filter.mp hx
  obtain ⟨hp,hqr⟩ := mem_product.mp hm
  obtain ⟨hq,hr⟩ := mem_product.mp hqr
  have hq' := Nat.mem_primesLE.mp hq
  exact ⟨⟨(Nat.mem_primesLE.mp hp).2,hq'.2,(Nat.mem_primesLE.mp hr).2,hpq,hq'.1.trans_lt hDr⟩,
    hq'.1,hDr,hcross,himg⟩

noncomputable def matchedRows (N : ℕ) (S T : Finset Triple) : Finset Triple :=
  S.filter (fun t => reflected N t ∈ T.image product)

private theorem matched_sum {N : ℕ} {S T : Finset Triple} (hS : S ⊆ switchBox N (blueCut N))
    (hT : T ⊆ crossingRepresentations N S) (F : ℕ → ℝ) :
    (∑ t ∈ matchedRows N S T, F (reflected N t)) = ∑ x ∈ T, F (product x) := by
  classical
  have hi : Set.InjOn (reflected N) (matchedRows N S T) :=
    (blue_reflection_injective N).mono ((filter_subset _ _).trans hS)
  have hj : Set.InjOn product T := product_injOn.mono (fun x hx => (crossing_data (hT hx)).1)
  have he : (matchedRows N S T).image (reflected N) = T.image product := by
    ext n
    constructor
    · rintro hn
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
      exact (mem_filter.mp ht).2
    · intro hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
      obtain ⟨t,ht,he⟩ := mem_image.mp (crossing_data (hT hx)).2.2.2.2
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,he ▸ hn⟩,he⟩
  calc
    _ = ∑ n ∈ (matchedRows N S T).image (reflected N), F n := by rw [sum_image hi]
    _ = ∑ n ∈ T.image product, F n := by rw [he]
    _ = _ := sum_image hj

private theorem crossing_weight {N : ℕ} {S : Finset Triple} {x : Triple}
    (hx : x ∈ crossingRepresentations N S) :
    reverseTailRow (product x) (reverseLevel N) = Real.log (x.2.2:ℝ)/Real.log (product x:ℝ) := by
  obtain ⟨ho,hqD,hrD,hpq,_⟩ := crossing_data hx
  exact reverse_tail_crossing_triple ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1.ne
    (ho.2.2.2.1.le.trans hqD) hqD hrD hpq

noncomputable def crossingCofactors (T : Finset Triple) (b : ℕ) : Finset ℕ :=
  (T.filter (fun x => x.1*x.2.1=b)).image (fun x => x.2.2)

/-- Exact reindexing of the actual positive rows by b=pq and prime r.
Both the original ordered triple and the reflected ordered triple are
unique at a fixed reflected integer, so no multiplicity is lost. -/
theorem crossing_sum_by_pq {N : ℕ} {S T : Finset Triple} (hS : S ⊆ switchBox N (blueCut N))
    (hT : T ⊆ crossingRepresentations N S) :
    (∑ t ∈ matchedRows N S T, reverseTailRow (reflected N t) (reverseLevel N)) =
      ∑ b ∈ Ioc (reverseLevel N) ((reverseLevel N)^2),
        ∑ r ∈ crossingCofactors T b, Real.log (r:ℝ)/Real.log ((b*r:ℕ):ℝ) := by
  classical
  let f := fun x : Triple => Real.log (x.2.2:ℝ)/Real.log (product x:ℝ)
  let m := fun x : Triple => x.1*x.2.1
  have hmap (x) (hx : x ∈ T) : m x ∈ Ioc (reverseLevel N) ((reverseLevel N)^2) := by
    obtain ⟨ho,hqD,_,hbig,_⟩ := crossing_data (hT hx)
    exact mem_Ioc.mpr ⟨hbig,by simpa [m,pow_two] using Nat.mul_le_mul (ho.2.2.2.1.le.trans hqD) hqD⟩
  rw [matched_sum hS hT (fun n => reverseTailRow n (reverseLevel N))]
  calc
    _ = ∑ x ∈ T,f x := sum_congr rfl (fun x hx => crossing_weight (hT hx))
    _ = ∑ b ∈ Ioc (reverseLevel N) ((reverseLevel N)^2),
        ∑ x ∈ T.filter (fun x => m x=b), f x := (sum_fiberwise_of_maps_to hmap f).symm
    _ = _ := by
      apply sum_congr rfl
      intro b _
      have hi : Set.InjOn (fun x : Triple => x.2.2) (T.filter (fun x => m x=b)) := by
        intro x hx y hy he
        obtain ⟨hxT,hxM⟩ := mem_filter.mp hx
        obtain ⟨hyT,hyM⟩ := mem_filter.mp hy
        apply product_injOn (crossing_data (hT hxT)).1 (crossing_data (hT hyT)).1
        change m x*x.2.2 = m y*y.2.2
        change x.2.2 = y.2.2 at he
        rw [hxM,hyM,he]
      unfold crossingCofactors
      rw [sum_image hi]
      apply sum_congr rfl
      intro x hx
      change _ / Real.log ((m x*x.2.2:ℕ):ℝ) = _
      rw [(mem_filter.mp hx).2]

#print axioms crossing_sum_by_pq


noncomputable def tripleLog (x : Triple) : ℝ :=
  Real.log (x.1:ℝ) * (Real.log (x.2.1:ℝ) * Real.log (x.2.2:ℝ))

private def primeBin (x : Triple) : ℕ × ℕ :=
  (Nat.log 2 x.1, Nat.log 2 x.2.1)

/-- The logarithmically weighted count in one pair of dyadic bins.
Bounding the last prime by N/(2^i 2^j) cancels the sizes of the first two bins. -/
theorem crossing_cell_log_mass {N : ℕ} {S T : Finset Triple}
    (hT : T ⊆ crossingRepresentations N S) (i j : ℕ) :
    (∑ x ∈ T.filter (fun x => primeBin x = (i,j)), tripleLog x) ≤
      4*(Real.log 4)^3*(N:ℝ) := by
  classical
  let A : ℕ := 2^i
  let B : ℕ := 2^j
  let R := N/(A*B)
  have ha : 0 < A := pow_pos (by decide) _
  have hb : 0 < B := pow_pos (by decide) _
  let P := Nat.primesLE (2*A)
  let Q := Nat.primesLE (2*B)
  let U := Nat.primesLE R
  have hsub : T.filter (fun x => primeBin x = (i,j)) ⊆ P.product (Q.product U) := by
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    have hi : Nat.log 2 x.1 = i := congrArg Prod.fst he
    have hj : Nat.log 2 x.2.1 = j := congrArg Prod.snd he
    obtain ⟨ho,_,_,_,hn⟩ := crossing_data (hT hx)
    obtain ⟨t,_,ht⟩ := mem_image.mp hn
    have hnN : product x ≤ N := ht ▸ Nat.sub_le N (product t)
    have hp : A ≤ x.1 := by simpa only [A,hi] using Nat.pow_log_le_self 2 ho.1.ne_zero
    have hq : B ≤ x.2.1 := by simpa only [B,hj] using Nat.pow_log_le_self 2 ho.2.1.ne_zero
    have hr : x.2.2 ≤ R := (Nat.le_div_iff_mul_le (Nat.mul_pos ha hb)).mpr (calc
      x.2.2*(A*B) ≤ x.2.2*(x.1*x.2.1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hq)
      _ = product x := Nat.mul_comm .. 
      _ ≤ N := hnN)
    have hp' : x.1 ≤ 2*A := by
      simpa [hi,A,pow_succ,Nat.mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.1).le
    have hq' : x.2.1 ≤ 2*B := by
      simpa [hj,B,pow_succ,Nat.mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.2.1).le
    exact mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hp',ho.1⟩, mem_product.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hq',ho.2.1⟩, Nat.mem_primesLE.mpr ⟨hr,ho.2.2.1⟩⟩⟩
  have hsum (k : ℕ) : (∑ p ∈ Nat.primesLE k, Real.log (p:ℝ)) ≤ Real.log 4*(k:ℝ) :=
    (Chebyshev.theta_eq_sum_primesLE_log k).symm.le.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
  have hR : ((A:ℝ)*(B:ℝ))*(R:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast (show A*B*R ≤ N by simpa [R,Nat.mul_comm] using Nat.div_mul_le_self N (A*B))
  calc
    _ ≤ ∑ x ∈ P.product (Q.product U), tripleLog x :=
      sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ =>
        mul_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))
    _ = (∑ p ∈ P, Real.log (p:ℝ))*((∑ q ∈ Q, Real.log (q:ℝ))*(∑ r ∈ U, Real.log (r:ℝ))) := by
      change (∑ x ∈ P ×ˢ (Q ×ˢ U), tripleLog x) = _
      rw [sum_product, sum_mul]
      apply sum_congr rfl
      intro p _
      rw [sum_product Q U, sum_mul]
      simp only [tripleLog, mul_sum]
    _ ≤ (Real.log 4*((2*A:ℕ):ℝ))*((Real.log 4*((2*B:ℕ):ℝ))*(Real.log 4*(R:ℝ))) := by
      have hp := hsum (2*A)
      have hq := hsum (2*B)
      have hr := hsum R
      exact mul_le_mul hp (mul_le_mul hq hr (sum_nonneg (fun r _ => Real.log_natCast_nonneg r))
        (by positivity)) (mul_nonneg (sum_nonneg (fun q _ => Real.log_natCast_nonneg q))
        (sum_nonneg (fun r _ => Real.log_natCast_nonneg r))) (by positivity)
    _ = (4*(Real.log 4)^3)*((A:ℝ)*(B:ℝ)*(R:ℝ)) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)

noncomputable def upperCrossings (N J : ℕ) (S : Finset Triple) : Finset Triple :=
  (crossingRepresentations N S).filter (fun x => (reverseLevel N)^2 ≤ 2^J*(x.1*x.2.1))

private theorem upper_crossing_geometry {N J : ℕ} {S : Finset Triple} {x : Triple}
    (hx : x ∈ upperCrossings N J S) :
    reverseLevel N ≤ 2^J*x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ reverseLevel N := by
  obtain ⟨hx,hprod⟩ := mem_filter.mp hx
  obtain ⟨ho,hq,_,_,_⟩ := crossing_data hx
  let D := reverseLevel N
  have hpos : 0 < D := ho.2.1.pos.trans_le hq
  refine ⟨Nat.le_of_mul_le_mul_right ?_ hpos,ho.2.2.2.1.le,hq⟩
  calc
    D*D ≤ 2^J*(x.1*x.2.1) := by simpa only [pow_two] using hprod
    _ ≤ 2^J*(x.1*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)
    _ = _ := by ring

private theorem upper_bin_mem {N J : ℕ} {S : Finset Triple} {x : Triple}
    (hx : x ∈ upperCrossings N J S) :
    let d := Nat.log 2 (reverseLevel N)
    primeBin x ∈ (Icc (d-J) d).product (Icc (d-J) d) := by
  obtain ⟨hD,hpq,hqD⟩ := upper_crossing_geometry hx
  have hpos := (crossing_data (mem_filter.mp hx).1).1.1.pos
  have hlow : Nat.log 2 (reverseLevel N) ≤ J+Nat.log 2 x.1 := by
    have hlt : reverseLevel N < 2^(J+Nat.log 2 x.1+1) := calc
      _ ≤ 2^J*x.1 := hD
      _ < 2^J*2^(Nat.log 2 x.1+1) := Nat.mul_lt_mul_of_pos_left
        (Nat.lt_pow_succ_log_self (by decide) _) (pow_pos (by decide) _)
      _ = _ := by rw [← pow_add, Nat.add_assoc]
    have h := Nat.log_lt_of_lt_pow (ne_of_gt (hpos.trans_le (hpq.trans hqD))) hlt
    omega
  have hupper := Nat.log_mono_right (b:=2) hqD
  have horder := Nat.log_mono_right (b:=2) hpq
  dsimp only [primeBin]
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,hupper⟩⟩

theorem upper_crossing_log_mass (N J : ℕ) (S : Finset Triple) :
    (∑ x ∈ upperCrossings N J S, tripleLog x) ≤
      ((J:ℝ)+1)^2*(4*(Real.log 4)^3*(N:ℝ)) := by
  classical
  let d := Nat.log 2 (reverseLevel N)
  let I := Icc (d-J) d
  let T := upperCrossings N J S
  have hT : T ⊆ crossingRepresentations N S := filter_subset _ _
  have hcard : I.card ≤ J+1 := by simp only [I,Nat.card_Icc]; omega
  calc
    _ = ∑ b ∈ I.product I, ∑ x ∈ T.filter (fun x => primeBin x = b), tripleLog x :=
      (sum_fiberwise_of_maps_to (fun _ hx => upper_bin_mem hx) tripleLog).symm
    _ ≤ ∑ _b ∈ I.product I, (4*(Real.log 4)^3*(N:ℝ)) :=
      sum_le_sum (fun b _ => crossing_cell_log_mass hT b.1 b.2)
    _ = (I.card:ℝ)^2*(4*(Real.log 4)^3*(N:ℝ)) := by simp [card_product,pow_two]
    _ ≤ _ := by gcongr; exact_mod_cast hcard

#print axioms crossing_cell_log_mass
#print axioms upper_crossing_log_mass


private theorem upper_log_floor {N J : ℕ} {S : Finset Triple} {x : Triple}
    (hx : x ∈ upperCrossings N J S) (hN : 1 < N)
    (hwidth : 8*((J:ℝ)+1)*Real.log 2 ≤ Real.log (N:ℝ)) :
    Real.log (N:ℝ)/8 ≤ Real.log (x.1:ℝ) := by
  obtain ⟨hD,hpq,hqD⟩ := upper_crossing_geometry hx
  have hp := (crossing_data (mem_filter.mp hx).1).1.1.pos
  have hdpos : 0 < reverseLevel N := hp.trans_le (hpq.trans hqD)
  have hfloor : (N:ℝ)^(1/4:ℝ) ≤ (2:ℝ)^(J+1)*(x.1:ℝ) := calc
    _ ≤ (reverseLevel N:ℝ)+1 := (Nat.lt_floor_add_one _).le
    _ ≤ 2*(reverseLevel N:ℝ) := by exact_mod_cast (show reverseLevel N+1 ≤ 2*reverseLevel N by omega)
    _ ≤ 2*((2:ℝ)^J*(x.1:ℝ)) := by gcongr; exact_mod_cast hD
    _ = _ := by rw [pow_succ]; ring
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have h := Real.log_le_log (Real.rpow_pos_of_pos hn _) hfloor
  rw [Real.log_rpow hn,Real.log_mul (by positivity) (by exact_mod_cast hp.ne'),Real.log_pow] at h
  push_cast at h
  linarith only [h,hwidth]

noncomputable def upperCrossingRows (N J : ℕ) (S : Finset Triple) : Finset Triple :=
  matchedRows N S (upperCrossings N J S)

private theorem upper_sum_eq {N : ℕ} (J : ℕ) {S : Finset Triple}
    (hS : S ⊆ switchBox N (blueCut N)) :
    (∑ t ∈ upperCrossingRows N J S, reverseTailRow (reflected N t) (reverseLevel N)) =
      ∑ x ∈ upperCrossings N J S, Real.log (x.2.2:ℝ)/Real.log (product x:ℝ) := by
  have hT : upperCrossings N J S ⊆ crossingRepresentations N S := filter_subset _ _
  rw [upperCrossingRows, matched_sum hS hT (fun n => reverseTailRow n (reverseLevel N))]
  exact sum_congr rfl (fun _ hx => crossing_weight (mem_filter.mp hx).1)

/-- Explicit uniform bound on the contribution of genuine crossing rows
with 2^J pq ≥ D². The constant is independent of J and of the row subset. -/
theorem upper_crossing_rows_bound {N J : ℕ} {S : Finset Triple}
    (hS : S ⊆ switchBox N (blueCut N)) (hN : 1 < N)
    (hwidth : 8*((J:ℝ)+1)*Real.log 2 ≤ Real.log (N:ℝ)) :
    (∑ t ∈ upperCrossingRows N J S, reverseTailRow (reflected N t) (reverseLevel N)) ≤
      2048*(Real.log 4)^3*((J:ℝ)+1)^2*(N:ℝ)/(Real.log (N:ℝ))^3 := by
  classical
  let L := Real.log (N:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  rw [upper_sum_eq J hS]
  have hh : (∑ x ∈ upperCrossings N J S, Real.log (x.2.2:ℝ)/Real.log (product x:ℝ)) *
      (L/8)^3 ≤ ∑ x ∈ upperCrossings N J S, tripleLog x := by
    rw [sum_mul]
    apply sum_le_sum
    intro x hx
    have h := upper_log_floor hx hN hwidth
    obtain ⟨ho,_,_,_,_⟩ := crossing_data (mem_filter.mp hx).1
    have hq : L/8 ≤ Real.log (x.2.1:ℝ) := h.trans (Real.log_le_log
      (by exact_mod_cast ho.1.pos) (by exact_mod_cast ho.2.2.2.1.le))
    have hn : x.1 ≤ product x := (Nat.le_mul_of_pos_right _ ho.2.1.pos).trans
      (Nat.le_mul_of_pos_right _ ho.2.2.1.pos)
    have hl : L/8 ≤ Real.log (product x:ℝ) := h.trans (Real.log_le_log
      (by exact_mod_cast ho.1.pos) (by exact_mod_cast hn))
    have hlpos : 0 < Real.log (product x:ℝ) := (div_pos hL (by norm_num : (0:ℝ)<8)).trans_le hl
    have hmul : (L/8)^3 ≤ Real.log (x.1:ℝ) * Real.log (x.2.1:ℝ) * Real.log (product x:ℝ) := by
      rw [pow_succ, pow_two]
      exact mul_le_mul (mul_le_mul h hq (by positivity) (Real.log_natCast_nonneg _)) hl
        (by positivity) (mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    rw [div_mul_eq_mul_div, div_le_iff₀ hlpos]
    simpa only [tripleLog, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hmul (Real.log_natCast_nonneg x.2.2)
  have hh' := hh.trans (upper_crossing_log_mass N J S)
  apply (le_div_iff₀ (pow_pos hL 3)).mpr
  change _*L^3 ≤ _
  linarith only [hh']

/-- A growing band: J+1 is the integer cube root of log N for large N. -/
noncomputable def upperCrossingDepth (N : ℕ) : ℕ := Nat.nthRoot 3 ⌊Real.log (N:ℝ)⌋₊ - 1

theorem upper_crossing_rows_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ S ⊆ switchBox N (blueCut N),
      (∑ t ∈ upperCrossingRows N (upperCrossingDepth N) S,
        reverseTailRow (reflected N t) (reverseLevel N)) ≤ ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  let K := 2048*(Real.log 4)^3
  let depth := fun N : ℕ => Nat.nthRoot 3 ⌊Real.log (N:ℝ)⌋₊
  obtain ⟨M,hM⟩ := exists_nat_ge (max 8 (K/ε))
  have hM8 : (8:ℝ) ≤ M := (le_max_left ..).trans hM
  have hMε : K/ε ≤ (M:ℝ) := (le_max_right ..).trans hM
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually_ge_atTop ((M:ℝ)^3),eventually_ge_atTop (2:ℕ)] with N hN hN2 S hS
  let j := depth N
  let L := Real.log (N:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN2 : (1:ℝ) < N)
  have hmj : M ≤ j := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    (Nat.le_floor (by exact_mod_cast hN))
  have hj8 : (8:ℝ) ≤ j := hM8.trans (by exact_mod_cast hmj)
  have h1 : 1 ≤ j := by exact_mod_cast (show (1:ℝ) ≤ j by linarith only [hj8])
  have hjL : (j:ℝ)^3 ≤ L := calc
    _ ≤ (⌊L⌋₊:ℝ) := by exact_mod_cast (Nat.pow_nthRoot_le (a:=⌊L⌋₊) (Or.inl (by decide : 3 ≠ 0)))
    _ ≤ _ := Nat.floor_le hL.le
  have hjdef : (upperCrossingDepth N:ℝ)+1 = (j:ℝ) := by
    exact_mod_cast (show upperCrossingDepth N+1 = j by change j-1+1 = j; omega)
  have hw : 8*((upperCrossingDepth N:ℝ)+1)*Real.log 2 ≤ L := by
    rw [hjdef]
    have hlog : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hj2 : 8 ≤ (j:ℝ)^2 := by nlinarith only [hj8,sq_nonneg ((j:ℝ)-1)]
    calc
      _ ≤ 8*(j:ℝ)*1 := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ (j:ℝ)^3 := by
        linarith only [mul_le_mul_of_nonneg_right hj2 (Nat.cast_nonneg j)]
      _ ≤ L := hjL
  have hεj : K ≤ ε*(j:ℝ) := by
    have hm := (div_le_iff₀ hε).mp hMε
    have h := mul_le_mul_of_nonneg_right (show (M:ℝ) ≤ j by exact_mod_cast hmj) hε.le
    linarith only [hm,h]
  have hK : K*(j:ℝ)^2 ≤ ε*L := calc
    _ ≤ (ε*(j:ℝ))*(j:ℝ)^2 := mul_le_mul_of_nonneg_right hεj (sq_nonneg _)
    _ = ε*(j:ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hjL hε.le
  apply (upper_crossing_rows_bound hS hN2 hw).trans
  rw [hjdef]
  change K*(j:ℝ)^2*(N:ℝ)/L^3 ≤ ε*((N:ℝ)/L^2)
  calc
    _ ≤ (ε*L)*(N:ℝ)/L^3 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)) (pow_nonneg hL.le _)
    _ = _ := by field_simp

#print axioms upper_crossing_rows_bound
#print axioms upper_crossing_rows_negligible


noncomputable def afterUpperCrossings (N : ℕ) : Finset Triple :=
  let S := switchBox N (blueCut N) \ largeSquareBox N (logSquareCut N)
  S \ upperCrossingRows N (upperCrossingDepth N) S

/-- The literal official statement is equivalent to the signed estimate
on the remaining rows after both large squares and upper crossings have
been removed. -/
theorem blue_frozen_iff_after_upper_crossings :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ afterUpperCrossings N, reverseTailRow (reflected N t) (reverseLevel N)) ≤
        ε*((roughWindow N).card:ℝ) := by
  classical
  apply blue_frozen_iff_without_log_squares.trans
  let S := fun N => switchBox N (blueCut N) \ largeSquareBox N (logSquareCut N)
  let U := fun N => upperCrossingRows N (upperCrossingDepth N) (S N)
  let F := fun N t => reverseTailRow (reflected N t) (reverseLevel N)
  let V := fun N => ∑ t ∈ U N,F N t
  have hS (N) : S N ⊆ switchBox N (blueCut N) := sdiff_subset
  have heq (N) : (∑ t ∈ afterUpperCrossings N,F N t)+V N = longWithoutSquaresAbove N (logSquareCut N) := by
    exact sum_sdiff (show U N ⊆ S N from filter_subset _ _)
  have hpos (N) : 0 ≤ V N := by
    rw [show V N = _ from upper_sum_eq (upperCrossingDepth N) (hS N)]
    exact sum_nonneg (fun x _ => div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
  obtain ⟨c,hc,hm⟩ := roughWindow_mass_eventually
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with N h he
    linarith only [h he,heq N,hpos N]
  · intro h ε hε
    have hhalf := half_pos hε
    filter_upwards [h (ε/2) hhalf, upper_crossing_rows_negligible ((ε/2)*c) (mul_pos hhalf hc),
      hm,eventually_ge_atTop (2:ℕ)] with N hRem hUpper hMass hN he
    have hlog := Real.log_pos (by exact_mod_cast hN : (1:ℝ)<N)
    have hU : V N ≤ (ε/2)*((roughWindow N).card:ℝ) := by
      refine (hUpper _ (hS N)).trans ?_
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (sq_pos_of_pos hlog)).mpr
      linarith only [mul_le_mul_of_nonneg_left (hMass he) hhalf.le]
    linarith only [heq N,hRem he,hU]

#print axioms blue_frozen_iff_after_upper_crossings

end RoughFifthSwitch
