import RoughFifthBlueCommonPrime

open Finset Filter
namespace RoughFifthSwitch

private noncomputable def logNat (k : ℕ) : ℝ := Real.log (k : ℝ)
private noncomputable def invLog (k : ℕ) : ℝ := (logNat k)⁻¹

/-- Each pair is an actual prime-column incidence of the specified original row set. -/
def columnIncidences (N : ℕ) (P : Finset ℕ) (S : Finset Triple) : Finset (ℕ × Triple) :=
  (P.product S).filter (fun a => a.1 ∣ reflected N a.2)

/-- Signed integer count in the rectangle r > k, reflected value ≤ x. -/
def signedRectangle (N : ℕ) (P : Finset ℕ) (T V : Finset Triple) (k x : ℕ) : ℤ :=
  ((columnIncidences N P T).filter (fun a => k < a.1 ∧ reflected N a.2 ≤ x)).card -
    (((columnIncidences N P V).filter (fun a => k < a.1 ∧ reflected N a.2 ≤ x)).card : ℤ)

/-- Two finite summations by parts. The endpoint at N carries its actual sign. -/
noncomputable def rectangleWeight (N : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ range N, (logNat (k+1)-logNat k) *
    (invLog N * F k N + ∑ x ∈ Ico 2 N, (invLog x-invLog (x+1)) * F k x)

private theorem log_step (k : ℕ) : 0 ≤ logNat (k+1)-logNat k := by
  cases k with
  | zero => simp [logNat]
  | succ k =>
    apply sub_nonneg.mpr
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (k+1))

private theorem inv_step {x : ℕ} (hx : 2 ≤ x) : 0 ≤ invLog x-invLog (x+1) := by
  apply sub_nonneg.mpr
  exact inv_anti₀ (Real.log_pos (by exact_mod_cast (show 1 < x by omega))) (sub_nonneg.mp (log_step x))

theorem blue_rectangle_weight_mono {N : ℕ} {F G : ℕ → ℕ → ℝ}
    (hN : 2 ≤ N) (h : ∀ k < N, ∀ x ∈ Icc 2 N, F k x ≤ G k x) :
    rectangleWeight N F ≤ rectangleWeight N G := by
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (log_step k)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (h k (mem_range.mp hk) N (mem_Icc.mpr ⟨hN,le_rfl⟩))
      (inv_nonneg.mpr (Real.log_natCast_nonneg N))
  · apply sum_le_sum
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp hx
    exact mul_le_mul_of_nonneg_left (h k (mem_range.mp hk) x (mem_Icc.mpr ⟨hx₁,hx₂.le⟩)) (inv_step hx₁)

private theorem rect_single {N r n : ℕ} (hr : r ≤ N) (hn : 2 ≤ n) (hnN : n ≤ N) :
    rectangleWeight N (fun k x => if k < r ∧ n ≤ x then 1 else 0) = logNat r * invLog n := by
  have hxset : (Ico 2 N).filter (fun x => n ≤ x) = Ico n N := by
    ext x
    simp only [mem_filter,mem_Ico]
    omega
  have hkset : (range N).filter (fun k => k < r) = range r := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  have hsum : (∑ x ∈ Ico n N,(invLog x-invLog (x+1))) = invLog n-invLog N := by
    rw [sum_Ico_eq_sub _ hnN]
    have tel (v : ℕ) : (∑ x ∈ range v, (invLog x-invLog (x+1))) = invLog 0-invLog v := by
      induction v with
      | zero => simp
      | succ v ih => rw [sum_range_succ,ih]; ring
    rw [tel,tel]
    ring
  unfold rectangleWeight
  calc
    _ = ∑ k ∈ range N, if k < r then (logNat (k+1)-logNat k)*invLog n else 0 := by
        apply sum_congr rfl
        intro k _
        by_cases hkr : k < r
        · simp only [hkr, true_and, ite_true, hnN, mul_one]
          simp_rw [mul_ite, mul_one, mul_zero]
          rw [← sum_filter, hxset, hsum]
          ring
        · simp [hkr]
    _ = _ := by
      rw [← sum_filter,hkset,← sum_mul]
      have tel (v : ℕ) : (∑ k ∈ range v, (logNat (k+1)-logNat k)) = logNat v := by
        induction v with
        | zero => simp [logNat]
        | succ v ih => rw [sum_range_succ,ih]; ring
      rw [tel]

private theorem rect_sum {ι : Type*} (N : ℕ) (s : Finset ι) (F : ι → ℕ → ℕ → ℝ) :
    rectangleWeight N (fun k x => ∑ i ∈ s, F i k x) = ∑ i ∈ s, rectangleWeight N (F i) := by
  unfold rectangleWeight
  rw [sum_comm (s:=s) (t:=range N)]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum, sum_add_distrib,← mul_sum,sum_comm (s:=s) (t:=Ico 2 N)]
  simp_rw [mul_sum]

private theorem rect_sub (N : ℕ) (F G : ℕ → ℕ → ℝ) :
    rectangleWeight N (fun k x => F k x-G k x) = rectangleWeight N F-rectangleWeight N G := by
  unfold rectangleWeight
  simp_rw [mul_sub,sum_sub_distrib]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  ring

private theorem unsigned_rect (N : ℕ) (P : Finset ℕ) (S : Finset Triple)
    (hP : ∀ r ∈ P, r ≤ N) (hS : ∀ t ∈ S, 2 ≤ reflected N t) :
    rectangleWeight N (fun k x =>
      (((columnIncidences N P S).filter (fun a => k < a.1 ∧ reflected N a.2 ≤ x)).card : ℝ)) =
      ∑ r ∈ P, largePrimeColumn N r S := by
  let A := columnIncidences N P S
  let f := fun (a : ℕ × Triple) (k x : ℕ) => if k < a.1 ∧ reflected N a.2 ≤ x then (1:ℝ) else 0
  have count (k x : ℕ) : ∑ a ∈ A, f a k x =
      ((A.filter (fun a => k < a.1 ∧ reflected N a.2 ≤ x)).card:ℝ) := by
    simp [f]
  change rectangleWeight N (fun k x => ((A.filter _).card:ℝ)) = _
  simp_rw [← count]
  rw [rect_sum]
  calc
    _ = ∑ a ∈ A, logNat a.1 * invLog (reflected N a.2) := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨hr,ht⟩ := mem_product.mp (mem_filter.mp ha).1
      exact rect_single (hP a.1 hr) (hS a.2 ht) (Nat.sub_le ..)
    _ = _ := by simp [A,columnIncidences,sum_filter,sum_product,largePrimeColumn,logNat,invLog,div_eq_mul_inv]

/-- Exact identity for any batch of columns, keeping multiplicities and both endpoints. -/
theorem blue_prime_batch_rectangle_exact (N : ℕ) (P : Finset ℕ) (T V : Finset Triple)
    (hP : ∀ r ∈ P, r ≤ N) (hT : ∀ t ∈ T, 2 ≤ reflected N t)
    (hV : ∀ t ∈ V, 2 ≤ reflected N t) :
    (∑ r ∈ P, (largePrimeColumn N r T-largePrimeColumn N r V)) =
      rectangleWeight N (fun k x => (signedRectangle N P T V k x:ℝ)) := by
  simp only [signedRectangle,Int.cast_sub,Int.cast_natCast,rect_sub,unsigned_rect N P T hP hT,
    unsigned_rect N P V hP hV,sum_sub_distrib]

private theorem original_subset (N : ℕ) : afterCloseTwoVisible N ⊆ switchBox N (blueCut N) :=
  sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))))

private theorem reflected_lower {N : ℕ} (hN : 4 ≤ N) {t : Triple} (ht : t ∈ afterCloseTwoVisible N) :
    2 ≤ reflected N t := by
  classical
  obtain ⟨_,_,_,_,_,_,hhi⟩ := mem_filter.mp (original_subset N ht)
  have h₂ : 3*product t < 2*N := by simpa only [product,Nat.mul_assoc] using hhi
  unfold reflected
  omega

noncomputable def rectangleBalance (N : ℕ) : ℝ :=
  let P := (Nat.primesLE N).filter (reverseLevel N < ·)
  let S := afterCloseTwoVisible N
  let T := twoVisibleCrossings N S
  let U := S \ T
  let V := roughNegativeRows N U
  rectangleWeight N (fun k x => (signedRectangle N P T V k x : ℝ)) +
    ∑ t ∈ U \ V, reverseTailRow (reflected N t) (reverseLevel N)

theorem blue_frozen_iff_rectangle_balance :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      rectangleBalance N ≤ ε*((roughWindow N).card:ℝ) := by
  classical
  have eq (N : ℕ) (hN : 4 ≤ N) : commonPrimeBalance N = rectangleBalance N := by
    unfold commonPrimeBalance rectangleBalance
    dsimp only
    rw [blue_prime_batch_rectangle_exact]
    · exact fun r hr => (Nat.mem_primesLE.mp (mem_filter.mp hr).1).1
    · exact fun t ht => reflected_lower hN (mem_filter.mp ht).1
    · exact fun t ht => reflected_lower hN (mem_sdiff.mp (mem_filter.mp ht).1).1
  apply blue_frozen_iff_common_prime_balance.trans
  constructor <;> intro h ε hε <;> filter_upwards [h ε hε,eventually_ge_atTop (4:ℕ)] with N hb hN he
  · rw [← eq N hN]; exact hb he
  · rw [eq N hN]; exact hb he

#print axioms blue_rectangle_weight_mono
#print axioms blue_prime_batch_rectangle_exact
#print axioms blue_frozen_iff_rectangle_balance

/-- The count in the whole reflected window, with denominator frozen at log N. -/
noncomputable def batchEndpoint (N : ℕ) (P : Finset ℕ) (T V : Finset Triple) : ℝ :=
  ∑ r ∈ P, (Real.log (r:ℝ)/Real.log (N:ℝ)) *
    ((((T.filter (fun t => r ∣ reflected N t)).card:ℤ) -
      ((V.filter (fun t => r ∣ reflected N t)).card:ℤ) : ℤ):ℝ)

private theorem row_log_bound {P : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hP : ∀ r ∈ P, Nat.Prime r) :
    (∑ r ∈ P.filter (· ∣ n),logNat r) ≤ logNat n := by
  let A := P.filter (· ∣ n)
  have hsub : A ⊆ n.primeFactors := fun r hr => Nat.mem_primeFactors.mpr
    ⟨hP r (mem_filter.mp hr).1,(mem_filter.mp hr).2,hn.ne'⟩
  have hd := (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
  have hpos : 0 < ∏ r ∈ A,r := prod_pos (fun r hr => (hP r (mem_filter.mp hr).1).pos)
  change (∑ r ∈ A,Real.log (r:ℝ)) ≤ Real.log (n:ℝ)
  rw [← Real.log_prod (fun r hr => Nat.cast_ne_zero.mpr (hP r (mem_filter.mp hr).1).ne_zero),← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.le_of_dvd hn hd)

private theorem row_freeze {P : Finset ℕ} {n N : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N)
    (hwin : N ≤ 3*n) (hP : ∀ r ∈ P, Nat.Prime r) :
    let a := ∑ r ∈ P.filter (· ∣ n), logNat r
    0 ≤ a / logNat n-a / logNat N ∧ a / logNat n-a / logNat N ≤ Real.log 3 / logNat N := by
  dsimp only
  let a := ∑ r ∈ P.filter (· ∣ n), logNat r
  have hl : 0 < logNat n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hN' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hlL : logNat n ≤ logNat N := Real.log_le_log hn' (by exact_mod_cast hnN)
  have hL := hl.trans_le hlL
  have hgap : logNat N-logNat n ≤ Real.log 3 := by
    have h := Real.log_le_log hN' (show (N:ℝ) ≤ 3*(n:ℝ) by exact_mod_cast hwin)
    rw [Real.log_mul (by norm_num) hn'.ne'] at h
    dsimp only [logNat]
    linarith only [h]
  have hA : 0 ≤ a := sum_nonneg (fun r _ => Real.log_natCast_nonneg r)
  have hab : a ≤ logNat n := row_log_bound (by omega) hP
  have iden : (a/logNat n-a/logNat N)*(logNat n*logNat N) = a*(logNat N-logNat n) := by
    field_simp [hl.ne',hL.ne']
  constructor
  · exact nonneg_of_mul_nonneg_left (iden.ge.trans' (mul_nonneg hA (sub_nonneg.mpr hlL))) (mul_pos hl hL)
  · apply le_of_mul_le_mul_right _ (mul_pos hl hL)
    rw [iden]
    calc
      _ ≤ logNat n*Real.log 3 := mul_le_mul hab hgap (sub_nonneg.mpr hlL) hl.le
      _ = _ := by field_simp [hL.ne']

private noncomputable def rowDelta (N : ℕ) (P : Finset ℕ) (t : Triple) : ℝ :=
  let n := reflected N t
  let a := ∑ r ∈ P.filter (· ∣ n), logNat r
  a / logNat n - a / logNat N

private theorem delta_sum (N : ℕ) (P : Finset ℕ) (S : Finset Triple) :
    (∑ r ∈ P, (largePrimeColumn N r S -
      (Real.log (r:ℝ)/Real.log (N:ℝ))*((S.filter (fun t => r ∣ reflected N t)).card:ℝ))) =
    ∑ t ∈ S, rowDelta N P t := by
  have col (r : ℕ) : (Real.log (r:ℝ)/Real.log (N:ℝ))*((S.filter (fun t => r ∣ reflected N t)).card:ℝ) =
      ∑ _ ∈ S.filter (fun t => r ∣ reflected N t), (Real.log (r:ℝ)/Real.log (N:ℝ)) := by
    simp [mul_comm]
  simp_rw [col,largePrimeColumn,← sum_sub_distrib,sum_filter]
  rw [sum_comm (s:=P) (t:=S)]
  apply sum_congr rfl
  intro t _
  simp only [rowDelta,logNat,sum_div,← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases h : r ∣ reflected N t <;> simp [h]

private theorem delta_balance (N : ℕ) (P : Finset ℕ) (T V : Finset Triple) :
    (∑ r ∈ P,(largePrimeColumn N r T-largePrimeColumn N r V))-batchEndpoint N P T V =
      (∑ t ∈ T,rowDelta N P t)-∑ t ∈ V,rowDelta N P t := by
  rw [← delta_sum N P T,← delta_sum N P V]
  unfold batchEndpoint
  simp only [Int.cast_sub,Int.cast_natCast,mul_sub,sum_sub_distrib]
  ring

private theorem row_window {N : ℕ} {t : Triple} (ht : t ∈ afterCloseTwoVisible N) :
    N ≤ 3*reflected N t := by
  classical
  obtain ⟨_,_,_,_,_,_,hhi⟩ := mem_filter.mp (original_subset N ht)
  have h₂ : 3*product t < 2*N := by simpa only [product,Nat.mul_assoc] using hhi
  unfold reflected
  omega

/-- Uniform over the chosen batch. Only the size of the positive population is charged. -/
theorem blue_batch_endpoint_error {N : ℕ} (hN : 4 ≤ N) (P : Finset ℕ)
    (hP : ∀ r ∈ P, Nat.Prime r) {T V : Finset Triple}
    (hT : T ⊆ afterCloseTwoVisible N) (hV : V ⊆ afterCloseTwoVisible N) :
    (∑ r ∈ P,(largePrimeColumn N r T-largePrimeColumn N r V))-batchEndpoint N P T V ≤
      (T.card:ℝ)*(Real.log 3/Real.log (N:ℝ)) := by
  rw [delta_balance]
  have hb (t : Triple) (ht : t ∈ afterCloseTwoVisible N) := row_freeze (reflected_lower hN ht)
    (Nat.sub_le ..) (row_window ht) hP
  have hn : 0 ≤ ∑ t ∈ V,rowDelta N P t := sum_nonneg (fun t ht => (hb t (hV ht)).1)
  have hp : (∑ t ∈ T,rowDelta N P t) ≤ (T.card:ℝ)*(Real.log 3/Real.log (N:ℝ)) := by
    simpa only [rowDelta,logNat,sum_const,nsmul_eq_mul] using sum_le_sum (s:=T) (fun t ht => (hb t (hT ht)).2)
  linarith only [hn,hp]

/-- One error budget for all columns selected at once, measured on the official scale. -/
theorem blue_batch_endpoint_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ P : Finset ℕ, (∀ r ∈ P, Nat.Prime r) →
      let S := afterCloseTwoVisible N
      let T := twoVisibleCrossings N S
      let V := roughNegativeRows N (S \ T)
      (∑ r ∈ P,(largePrimeColumn N r T-largePrimeColumn N r V)) ≤
        batchEndpoint N P T V + ε*((roughWindow N).card:ℝ) := by
  classical
  obtain ⟨c,_,hc,_,hscale⟩ := blue_window_comparable_to_singular_scale
  let K : ℝ := 16*1152*16402*28800
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [blue_two_visible_population_bound,hscale,eventually_ge_atTop (4:ℕ),
    ht.eventually_ge_atTop (K*Real.log 3/(ε*c))] with N hpop hw hN hL he P hP
  let S := afterCloseTwoVisible N
  let T := twoVisibleCrossings N S
  let V := roughNegativeRows N (S \ T)
  let L := Real.log (N:ℝ)
  have hl : 0 < L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  change K*Real.log 3/(ε*c) ≤ L at hL
  have hcoef : K*(Real.log 3/L) ≤ ε*c := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hl).mpr (by linarith only [(div_le_iff₀ (mul_pos hε hc)).mp hL])
  have hn : 0 ≤ Real.log 3/L := div_nonneg (Real.log_nonneg (by norm_num)) hl.le
  have hT : (T.card:ℝ) ≤ K*blueSingularScale N := hpop he S (original_subset N)
  have hK : 0 < K := by norm_num [K]
  have hs : 0 ≤ blueSingularScale N := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg T.card).trans hT) hK
  have hcost : (T.card:ℝ)*(Real.log 3/L) ≤ ε*((roughWindow N).card:ℝ) := calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hT hn
    _ = (K*(Real.log 3/L))*blueSingularScale N := by ring
    _ ≤ (ε*c)*blueSingularScale N := mul_le_mul_of_nonneg_right hcoef hs
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw he).1 hε.le
  have h := blue_batch_endpoint_error hN P hP (T:=T) (V:=V) (filter_subset ..)
    ((filter_subset ..).trans sdiff_subset)
  dsimp only
  linarith only [h,hcost]

#print axioms blue_batch_endpoint_error
#print axioms blue_batch_endpoint_negligible
end RoughFifthSwitch
