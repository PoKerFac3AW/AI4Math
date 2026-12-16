import RoughFifthBlueReverseBalance
import PetrowYoungBlueConductor
import Conjectures.Goldbach.Ramanujan1916Wilson1922DivisorSquareSummatory

open Filter Finset ArithmeticFunction

namespace RoughFifthSwitch

/-- The counting argument is the square-multiples covering used in the
Goldbach repository's RoughFifthSquareError, applied to the reflected
integer itself. Ordered prime triples ensure injectivity on this box. -/
noncomputable def largeSquareBox (N D : ℕ) : Finset Triple := by
  classical
  exact (switchBox N (blueCut N)).filter (fun t => ∃ d : ℕ, D < d ∧ d^2 ∣ reflected N t)

private theorem blue_box_data {N : ℕ} {t : Triple} (ht : t ∈ switchBox N (blueCut N)) :
    OrderedPrimes t ∧ product t < N := by
  classical
  obtain ⟨hpr, huv, hvw, _, _, _, hi⟩ := mem_filter.mp ht
  obtain ⟨hu, hvw'⟩ := mem_product.mp hpr
  obtain ⟨hv, hw⟩ := mem_product.mp hvw'
  have h : 3*product t < 2*N := by simpa only [product, mul_assoc] using hi
  exact ⟨⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,(mem_filter.mp hw).2,huv,hvw⟩,by omega⟩

private theorem squareMultiple_cost {D : ℕ} (hD : 1 ≤ D) (N k : ℕ) :
    (∑ i ∈ range k, ((N/(D+i+1)^2 : ℕ) : ℝ)) ≤
      (N:ℝ)*(1/(D:ℝ)-1/(D+k:ℕ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hk : 0 < ((D+k:ℕ):ℝ) := by exact_mod_cast (show 0 < D+k by omega)
    have hfrac : (1:ℝ)/((D+k:ℕ)+1:ℝ)^2 ≤ 1/((D+k:ℕ):ℝ)-1/((D+k:ℕ)+1:ℝ) := by
      field_simp
      nlinarith
    have hstep : ((N/(D+k+1)^2:ℕ):ℝ) ≤
        (N:ℝ)*(1/((D+k:ℕ):ℝ)-1/((D+k:ℕ)+1:ℝ)) := calc
      _ ≤ (N:ℝ)/((D+k+1:ℕ)^2:ℕ) := Nat.cast_div_le
      _ = (N:ℝ)*(1/((D+k:ℕ)+1:ℝ)^2) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
    push_cast at ih hstep ⊢
    rw [← add_assoc]
    linarith only [ih,hstep]

theorem largeSquareBox_card (N D : ℕ) (hD : 1 ≤ D) :
    ((largeSquareBox N D).card:ℝ) ≤ (N:ℝ)/D := by
  classical
  let A := fun i : ℕ => (Icc 1 N).filter (fun n => (D+i+1)^2 ∣ n)
  have hcard : (largeSquareBox N D).card ≤ ((range N).biUnion A).card := by
    apply card_le_card_of_injOn (reflected N)
    · intro t ht
      obtain ⟨ht, d, hd, hsq⟩ := mem_filter.mp ht
      have hn : 0 < reflected N t := Nat.sub_pos_of_lt (blue_box_data ht).2
      have hd' : d ∣ reflected N t := (dvd_pow_self d (by decide : 2 ≠ 0)).trans hsq
      have hnN : reflected N t ≤ N := Nat.sub_le ..
      have hdN := (Nat.le_of_dvd hn hd').trans hnN
      exact mem_biUnion.mpr ⟨d-D-1,mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hnN⟩,by simpa only [show D+(d-D-1)+1=d by omega] using hsq⟩⟩
    · intro t ht s hs he
      obtain ⟨hot,hwt⟩ := blue_box_data (mem_filter.mp ht).1
      obtain ⟨hos,hws⟩ := blue_box_data (mem_filter.mp hs).1
      apply product_injOn hot hos
      change N-product t = N-product s at he
      omega
  have hA (i : ℕ) : (A i).card = N/(D+i+1)^2 := by
    have heq : A i = (range N.succ).filter (fun n => n ≠ 0 ∧ (D+i+1)^2 ∣ n) := by
      ext n; simp only [A,mem_filter,mem_range,mem_Icc]; omega
    rw [heq,Nat.card_multiples']
  have hc : (largeSquareBox N D).card ≤ ∑ i ∈ range N, N/(D+i+1)^2 := by
    simpa only [hA] using hcard.trans card_biUnion_le
  have hcast : ((largeSquareBox N D).card:ℝ) ≤ ∑ i ∈ range N, ((N/(D+i+1)^2:ℕ):ℝ) := by exact_mod_cast hc
  exact (hcast.trans (squareMultiple_cost hD N N)).trans (by
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left
      (sub_le_self (1/(D:ℝ)) (by positivity : 0 ≤ 1/((D+N:ℕ):ℝ))) (Nat.cast_nonneg N))

private theorem tail_abs_le_divisors (n D : ℕ) :
    |reverseTailRow n D| ≤ (n.divisors.card:ℝ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ n.divisors.filter (fun d => D < d), (1:ℝ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hdn,hn⟩ := Nat.mem_divisors.mp (mem_filter.mp hd).1
      by_cases h : n = 1
      · simp [h,mangoldtDivisorWeight]
      have hlog := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ)<n)
      have hdpos := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
      have hquot := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hdpos
      have h₁ := Real.log_le_log (show (0:ℝ)<(n/d:ℕ) by exact_mod_cast hquot)
        (show ((n/d:ℕ):ℝ) ≤ n by exact_mod_cast Nat.div_le_self n d)
      have hμ : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=d)
      rw [mangoldtDivisorWeight,abs_div,abs_mul,abs_of_pos hlog,abs_of_nonneg (Real.log_natCast_nonneg _)]
      exact (div_le_one hlog).mpr ((mul_le_of_le_one_left (Real.log_natCast_nonneg _) hμ).trans h₁)
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast card_le_card (filter_subset _ _)

/-- The full sum of absolute long weights on the large-square sector is
O(N^(7/8)). No cancellation inside that sector is required. -/
theorem blue_large_square_abs_power_saving :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (∑ t ∈ largeSquareBox N (reverseLevel N),
        |reverseTailRow (reflected N t) (reverseLevel N)|) ≤ K*(N:ℝ)^(7/8:ℝ) := by
  classical
  obtain ⟨C,hC,hτ⟩ := PetrowYoungBlueConductor.card_divisors_le_rpow (ε := 1/8) (by norm_num)
  refine ⟨2*C,by positivity,?_⟩
  have hX := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [hX,eventually_ge_atTop (2:ℕ)] with N hX hN
  let D := reverseLevel N
  let x := (N:ℝ)^(1/4:ℝ)
  change 2 ≤ x at hX
  have hf : x < (D:ℝ)+1 := Nat.lt_floor_add_one x
  have hfloor : x/2 ≤ (D:ℝ) := by linarith
  have hD : 1 ≤ D := by exact_mod_cast (show (1:ℝ) ≤ D by linarith)
  have hpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hx : 0 < x := Real.rpow_pos_of_pos hpos _
  have hc := largeSquareBox_card N D hD
  have hc' : ((largeSquareBox N D).card:ℝ) ≤ (N:ℝ)/(x/2) :=
    hc.trans (div_le_div_of_nonneg_left hpos.le (half_pos hx) hfloor)
  have hterms : (∑ t ∈ largeSquareBox N D, |reverseTailRow (reflected N t) D|) ≤
      ∑ _t ∈ largeSquareBox N D, C*(N:ℝ)^(1/8:ℝ) := by
    apply sum_le_sum
    intro t ht
    have hn := Nat.sub_pos_of_lt (blue_box_data (mem_filter.mp ht).1).2
    exact (tail_abs_le_divisors _ _).trans ((hτ _ hn.ne').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (Nat.sub_le N (product t))) (by norm_num)) hC.le))
  rw [sum_const,nsmul_eq_mul] at hterms
  refine hterms.trans ((mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq ?_)
  have hmul : x*(N:ℝ)^(7/8:ℝ) = (N:ℝ)*(N:ℝ)^(1/8:ℝ) := by
    dsimp [x]
    conv_rhs => lhs; rw [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hpos,← Real.rpow_add hpos]
    norm_num
  field_simp
  linarith only [hmul,congrArg (fun a : ℝ => 2*C*a) hmul]

theorem blue_large_square_abs_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (∑ t ∈ largeSquareBox N (reverseLevel N),
      |reverseTailRow (reflected N t) (reverseLevel N)|) ≤ ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  obtain ⟨K,hK,hpow⟩ := blue_large_square_abs_power_saving
  have hlog := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1/8)).bound (div_pos hε hK))
  filter_upwards [hpow,hlog,eventually_ge_atTop (2:ℕ)] with N hpow hlog hN
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hl := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
  change ‖(Real.log (N:ℝ))^(2:ℝ)‖ ≤ (ε/K)*‖(N:ℝ)^(1/8:ℝ)‖ at hlog
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hl.le _),Real.rpow_two,
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hn.le _)] at hlog
  have hh : K*(Real.log (N:ℝ))^2 ≤ ε*(N:ℝ)^(1/8:ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog hK.le
    field_simp at this
    linarith
  have hmul : (N:ℝ)^(7/8:ℝ)*(N:ℝ)^(1/8:ℝ) = N := by rw [← Real.rpow_add hn]; norm_num
  apply hpow.trans
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
  calc
    _ = (N:ℝ)^(7/8:ℝ)*(K*(Real.log (N:ℝ))^2) := by ring
    _ ≤ (N:ℝ)^(7/8:ℝ)*(ε*(N:ℝ)^(1/8:ℝ)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = ε*((N:ℝ)^(7/8:ℝ)*(N:ℝ)^(1/8:ℝ)) := by ring
    _ = ε*(N:ℝ) := by rw [hmul]

#print axioms largeSquareBox_card
#print axioms blue_large_square_abs_power_saving
#print axioms blue_large_square_abs_negligible

noncomputable def longWithoutSquaresAbove (N Z : ℕ) : ℝ :=
  ∑ t ∈ switchBox N (blueCut N) \ largeSquareBox N Z,
    reverseTailRow (reflected N t) (reverseLevel N)

private theorem split_reverse_square_box {N : ℕ} (hN : 32 ≤ N) (Z : ℕ) :
    reverseDivisorBlock N (fun d => reverseLevel N < d) =
      longWithoutSquaresAbove N Z + ∑ t ∈ largeSquareBox N Z,
        reverseTailRow (reflected N t) (reverseLevel N) := by
  classical
  have hr : (∑ t ∈ switchBox N (blueCut N),reverseTailRow (reflected N t) (reverseLevel N)) =
      reverseDivisorBlock N (fun d => reverseLevel N < d) := by
    rw [blue_sum_eq_rows N hN]
    unfold reverseDivisorBlock
    apply sum_congr rfl
    intro uv _
    apply sum_congr rfl
    intro w _
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp [reflected,product]
  rw [← hr]
  exact (sum_sdiff (filter_subset _ _)).symm

theorem blue_official_upper_iff_without_squares_of_abs_small (Z : ℕ → ℕ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (∑ t ∈ largeSquareBox N (Z N),
      |reverseTailRow (reflected N t) (reverseLevel N)|) ≤ ε*((N:ℝ)/(Real.log (N:ℝ))^2)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N)
          (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1) ≤
        ε*((roughWindow N).card:ℝ)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      longWithoutSquaresAbove N (Z N) ≤ ε*((roughWindow N).card:ℝ)) := by
  apply blue_official_upper_iff_reverse_long.trans
  obtain ⟨c,hc,hm⟩ := roughWindow_mass_eventually
  have hclose (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop, Even N →
      |reverseDivisorBlock N (fun d => reverseLevel N < d)-longWithoutSquaresAbove N (Z N)| ≤
        δ*((roughWindow N).card:ℝ) := by
    filter_upwards [hsmall (δ*c) (mul_pos hδ hc),hm,
      eventually_ge_atTop (32:ℕ)] with N hsq hm hN he
    rw [split_reverse_square_box hN (Z N),add_sub_cancel_left]
    refine (abs_sum_le_sum_abs _ _).trans (hsq.trans ?_)
    have hl := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hl)).mpr
    have := mul_le_mul_of_nonneg_left (hm he) hδ.le
    linarith only [this]
  constructor <;> intro h ε hε
  · filter_upwards [h (ε/2) (half_pos hε),hclose (ε/2) (half_pos hε)] with N hL hC he
    linarith only [hL he,(abs_le.mp (hC he)).1]
  · filter_upwards [h (ε/2) (half_pos hε),hclose (ε/2) (half_pos hε)] with N hL hC he
    linarith only [hL he,(abs_le.mp (hC he)).2]

theorem blue_official_upper_iff_without_large_squares :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N)
          (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1) ≤
        ε*((roughWindow N).card:ℝ)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      longWithoutSquaresAbove N (reverseLevel N) ≤ ε*((roughWindow N).card:ℝ)) :=
  blue_official_upper_iff_without_squares_of_abs_small reverseLevel blue_large_square_abs_negligible

noncomputable def logSquareCut (N : ℕ) : ℕ := ⌈(Real.log (N:ℝ))^9⌉₊

/-- Cauchy–Schwarz with the verified Ramanujan–Wilson mean square controls
all reflections divisible by d² with d > ceil((log N)^9), allowing composite d.
The absolute long-divisor mass on this sector is O(N/log³ N). -/
theorem blue_log_square_abs_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, (∑ t ∈ largeSquareBox N (logSquareCut N),
      |reverseTailRow (reflected N t) (reverseLevel N)|) ≤ K*(N:ℝ)/(Real.log (N:ℝ))^3 := by
  classical
  obtain ⟨C,hC,hM⟩ := Conjectures.Goldbach.Ramanujan1916Wilson1922DivisorSquareSummatory
  let K := 1/Real.pi^2+C
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK,?_⟩
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [hL,eventually_ge_atTop (2:ℕ)] with N hL hN
  let L := Real.log (N:ℝ)
  let Z := logSquareCut N
  let S := largeSquareBox N Z
  let f := fun t => |reverseTailRow (reflected N t) (reverseLevel N)|
  change 1 ≤ L at hL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have h9 := Nat.le_ceil (L^9)
  change L^9 ≤ (Z:ℝ) at h9
  have hZ : 1 ≤ Z := by
    exact_mod_cast (calc (1:ℝ) ≤ L^9 := one_le_pow₀ hL
                         _ ≤ (Z:ℝ) := h9)
  have hc : (S.card:ℝ) ≤ (N:ℝ)/L^9 :=
    (largeSquareBox_card N Z hZ).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hLp 9) h9)
  have hinj : Set.InjOn (reflected N) S := by
    intro t ht s hs he
    obtain ⟨hot,hwt⟩ := blue_box_data (mem_filter.mp ht).1
    obtain ⟨hos,hws⟩ := blue_box_data (mem_filter.mp hs).1
    apply product_injOn hot hos
    change N-product t = N-product s at he
    omega
  have hsub : S.image (reflected N) ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (blue_box_data (mem_filter.mp ht).1).2,Nat.sub_le ..⟩
  have hE : (∑ t ∈ S, (f t)^2) ≤ ∑ n ∈ Icc 1 N, (n.divisors.card:ℝ)^2 := calc
    _ ≤ ∑ t ∈ S, ((reflected N t).divisors.card:ℝ)^2 :=
      sum_le_sum (fun t _ => pow_le_pow_left₀ (abs_nonneg _) (tail_abs_le_divisors _ _) 2)
    _ = ∑ n ∈ S.image (reflected N), (n.divisors.card:ℝ)^2 := by rw [sum_image hinj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hmoment : (∑ n ∈ Icc 1 N, (n.divisors.card:ℝ)^2) ≤ K*(N:ℝ)*L^3 := by
    have hb := (abs_le.mp (hM N hN)).2
    change _ - (1/Real.pi^2)*(N:ℝ)*L^3 ≤ C*(N:ℝ)*L^2 at hb
    have hpow : L^2 ≤ L^3 := pow_le_pow_right₀ hL (by decide : 2 ≤ 3)
    have hcmp := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ C*(N:ℝ))
    dsimp only [K]
    linarith only [hb,hcmp]
  have hcs : (∑ t ∈ S, f t)^2 ≤ (S.card:ℝ)*(∑ t ∈ S,(f t)^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  have hid : ((Real.sqrt K*(N:ℝ))/L^3)^2 = (N:ℝ)/L^9*(K*(N:ℝ)*L^3) := by
    rw [div_pow,mul_pow,Real.sq_sqrt hK.le]
    field_simp
  apply (sq_le_sq₀ (sum_nonneg (fun t _ => abs_nonneg _)) (by positivity : 0 ≤ Real.sqrt K*(N:ℝ)/L^3)).mp
  rw [hid]
  exact hcs.trans (mul_le_mul hc (hE.trans hmoment) (by positivity) (by positivity))

theorem blue_log_square_abs_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (∑ t ∈ largeSquareBox N (logSquareCut N),
      |reverseTailRow (reflected N t) (reverseLevel N)|) ≤ ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  obtain ⟨K,_,h⟩ := blue_log_square_abs_bound
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,hlog.eventually_ge_atTop (K/ε),hlog.eventually_ge_atTop 1] with N hb hx hL
  let L := Real.log (N:ℝ)
  change K/ε ≤ L at hx
  change 1 ≤ L at hL
  have hLp := zero_lt_one.trans_le hL
  apply hb.trans
  change K*(N:ℝ)/L^3 ≤ ε*((N:ℝ)/L^2)
  rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hLp _) (pow_pos hLp _)]
  have h' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hx)
    (by positivity : 0 ≤ (N:ℝ)*L^2)
  linarith only [h']

theorem blue_official_upper_iff_without_log_squares :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N)
          (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1) ≤
        ε*((roughWindow N).card:ℝ)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      longWithoutSquaresAbove N (logSquareCut N) ≤ ε*((roughWindow N).card:ℝ)) :=
  blue_official_upper_iff_without_squares_of_abs_small logSquareCut blue_log_square_abs_negligible

#print axioms blue_official_upper_iff_without_large_squares
#print axioms blue_log_square_abs_bound
#print axioms blue_log_square_abs_negligible
#print axioms blue_official_upper_iff_without_log_squares

/-- Proposition copied from the official CLI prepare record for
L-goldbach-blue-rough-fifth-small-product-switch. -/
def blueFrozenStatement : Prop := by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let D := fun m : ℕ =>
      ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let P := (Finset.Icc 2 N).filter Nat.Prime
      let B := (P.product (P.product P)).filter (fun i =>
        let u := i.1
        let v := i.2.1
        let w := i.2.2
        let a := u*v
        u < v ∧ v < w ∧ N < u^5 ∧ u^4 ≤ N ∧
          a^12 ≤ N^5 ∧ a.Coprime N ∧ N < 3*a*w ∧ 3*a*w < 2*N)
      let C := (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
      1 < N-p ∧ N < (N-p).minFac^5)
      (∑ i ∈ B,
        let a := i.1*i.2.1
        let p := N-a*i.2.2
        (if p.Prime then (1 : ℝ) else 0) - 2*C₂*D (a*N)/Real.log p)
          ≤ ε*(C.card : ℝ)

/-- Connect the literal frozen statement, including its integer threshold,
to the reduced long sum on the remaining rows. -/
theorem blue_frozen_iff_without_log_squares :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      longWithoutSquaresAbove N (logSquareCut N) ≤ ε*((roughWindow N).card:ℝ) := by
  classical
  apply Iff.trans _ blue_official_upper_iff_without_log_squares
  let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
  let B := fun N : ℕ =>
    let P := (Icc 2 N).filter Nat.Prime
    (P.product (P.product P)).filter (fun i =>
      let u := i.1
      let v := i.2.1
      let w := i.2.2
      let a := u*v
      u < v ∧ v < w ∧ N < u^5 ∧ u^4 ≤ N ∧ a^12 ≤ N^5 ∧ a.Coprime N ∧
        N < 3*a*w ∧ 3*a*w < 2*N)
  let W := fun N t => primeIndicator (reflected N t) -
    2*C₂*singularFactor (t.1*t.2.1*N)/Real.log (reflected N t:ℝ)
  have hbox (N) : B N = switchBox N (blueCut N) := by
    ext t
    unfold B switchBox
    rw [mem_filter,mem_filter]
    dsimp [blueCut]
    tauto
  have hsum (N) : (∑ t ∈ B N, W N t) =
      (∑ t ∈ switchBox N (blueCut N),primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N) C₂ := by
    rw [hbox]
    exact sum_sub_distrib _ _
  change (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    (∑ t ∈ B N,W N t) ≤ ε*((roughWindow N).card:ℝ)) ↔ _
  constructor
  · intro h ε hε
    obtain ⟨M,_,hM⟩ := h ε hε
    exact eventually_atTop.mpr ⟨M,fun N hN he => (hsum N) ▸ hM N hN he⟩
  · intro h ε hε
    obtain ⟨M,hM⟩ := eventually_atTop.mp (h ε hε)
    exact ⟨max 4 M,le_max_left _ _,fun N hN he =>
      (hsum N).symm ▸ hM N ((le_max_right _ _).trans hN) he⟩

#print axioms blue_frozen_iff_without_log_squares

end RoughFifthSwitch
