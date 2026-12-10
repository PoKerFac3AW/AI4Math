import RoughFifthBlueReverseBV

open Finset Filter

namespace RoughFifthSwitch

private abbrev reverseLo (N a : ℕ) := N/(3*a)
private abbrev reverseHi (N a : ℕ) := (2*N-1)/(3*a)

private theorem reverse_range {N a : ℕ} (hN : 1 ≤ N) :
    reverseLo N a ≤ reverseHi N a ∧ a*reverseHi N a ≤ N := by
  constructor
  · exact Nat.div_le_div_right (by omega)
  · have h := Nat.div_mul_le_self (2*N-1) (3*a)
    rw [show (2*N-1)/(3*a)*(3*a) = 3*(a*reverseHi N a) by unfold reverseHi; ring] at h
    omega

private theorem reverse_window {N a w : ℕ} (ha : 0 < a)
    (hw : w ∈ Ioc (reverseLo N a) (reverseHi N a)) :
    a*w ≤ N ∧ (N : ℝ)/3 ≤ ((N-a*w : ℕ):ℝ) ∧ ((N-a*w : ℕ):ℝ) ≤ 2*(N:ℝ)/3 := by
  have h3 : 0 < 3*a := by positivity
  have hi := (Nat.le_div_iff_mul_le h3).mp (mem_Ioc.mp hw).2
  have lo := (Nat.div_lt_iff_lt_mul h3).mp (mem_Ioc.mp hw).1
  rw [Nat.mul_comm w, Nat.mul_assoc] at hi lo
  refine ⟨by omega,(div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr ?_,
    (le_div_iff₀ (by norm_num : (0:ℝ)<3)).mpr ?_⟩
  · exact_mod_cast (show N ≤ (N-a*w)*3 by omega)
  · exact_mod_cast (show (N-a*w)*3 ≤ 2*N by omega)

private theorem reverse_log_window {N a w : ℕ} (hN : 81 ≤ N) (ha : 0 < a) (haN : a^2 ≤ N)
    (hw : w ∈ Ioc (reverseLo N a) (reverseHi N a)) :
    Real.log (N:ℝ)/2 ≤ Real.log ((N-a*w : ℕ):ℝ) ∧ Real.log (N:ℝ)/4 ≤ Real.log (w:ℝ) := by
  obtain ⟨haw,hlo,hhi⟩ := reverse_window ha hw
  have h := central_log_bounds (d := 1) hN ha (by decide) (by simpa using haN) hlo hhi
  have hae : 0 < (a:ℝ) := by exact_mod_cast ha
  have he : ((N:ℝ)-((N-a*w : ℕ):ℝ))/(a:ℝ) = w := by
    rw [Nat.cast_sub haw,Nat.cast_mul]
    field_simp
    ring
  rw [he] at h
  exact ⟨h.1,h.2.1⟩

/-- When the prime w is retained, the actual smooth weight at a reflected divisor. -/
noncomputable def reverseKernel (N a : ℕ) (c : ℝ) (w : ℕ) : ℝ :=
  (1-c/Real.log ((N-a*w : ℕ):ℝ))/Real.log (w:ℝ)

private theorem reverse_kernel_bounds {N a : ℕ} (hN : 81 ≤ N) (ha : 0 < a)
    (haN : a^2 ≤ N) (hL : 4 ≤ Real.log (N:ℝ)) {c : ℝ}
    (hc : 0 ≤ c) (hcL : c ≤ Real.log (N:ℝ)/4) :
    (∀ w ∈ Ioc (reverseLo N a) (reverseHi N a), 0 ≤ reverseKernel N a c w ∧ reverseKernel N a c w ≤ 1) ∧
    AntitoneOn (reverseKernel N a c) (Ioc (reverseLo N a) (reverseHi N a) : Set ℕ) := by
  have bounds (w : ℕ) (hw : w ∈ Ioc (reverseLo N a) (reverseHi N a)) :
      0 < Real.log ((N-a*w : ℕ):ℝ) ∧ 1 ≤ Real.log (w:ℝ) ∧
      0 ≤ 1-c/Real.log ((N-a*w : ℕ):ℝ) := by
    obtain ⟨hn,hw'⟩ := reverse_log_window hN ha haN hw
    have hpos : 0 < Real.log ((N-a*w : ℕ):ℝ) := by linarith
    exact ⟨hpos,by linarith,sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith))⟩
  constructor
  · intro w hw
    obtain ⟨hn,hl,hpos⟩ := bounds w hw
    exact ⟨div_nonneg hpos (by linarith), (div_le_one (by linarith : 0 < Real.log (w:ℝ))).mpr
      ((sub_le_self _ (div_nonneg hc hn.le)).trans hl)⟩
  · intro x hx y hy hxy
    obtain ⟨hnx,hlx,hpx⟩ := bounds x hx
    obtain ⟨hny,hly,hpy⟩ := bounds y hy
    have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x from (Nat.zero_le _).trans_lt (mem_Ioc.mp hx).1)
    have hy0 : 0 < ((N-a*y : ℕ):ℝ) := by
      obtain ⟨_,hlo,_⟩ := reverse_window ha hy
      have : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
      linarith
    have hnr := Real.log_le_log hy0 (show ((N-a*y:ℕ):ℝ) ≤ ((N-a*x:ℕ):ℝ) by
      exact_mod_cast Nat.sub_le_sub_left (Nat.mul_le_mul_left a hxy) N)
    have hwr := Real.log_le_log hx0 (by exact_mod_cast hxy : (x:ℝ) ≤ y)
    exact (div_le_div_of_nonneg_right (sub_le_sub_left (div_le_div_of_nonneg_left hc hny hnr) 1)
      (by linarith : 0 ≤ Real.log (y:ℝ))).trans
      (div_le_div_of_nonneg_left hpx (by linarith) hwr)

private theorem common_abel_bound {L U : ℕ} (hLU : L ≤ U) (g E : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ w ∈ Ioc L U, 0 ≤ g w ∧ g w ≤ 1) (hdec : AntitoneOn g (Ioc L U : Set ℕ))
    (hE : ∀ w ∈ Icc L U, |E w| ≤ B) :
    |∑ w ∈ Ioc L U, g w*(E w-E (w-1))| ≤ 2*B := by
  rcases hLU.eq_or_lt with rfl | hlt
  · simp; positivity
  let P := Ico (L+1) U
  have htel := central_prefix_parts L U hlt g (fun _ => 1)
  simp only [sub_self,mul_zero,sum_const_zero,mul_one] at htel
  have hUp := hg U (mem_Ioc.mpr ⟨hlt,le_rfl⟩)
  have hLow := hg (L+1) (mem_Ioc.mpr ⟨by omega,hlt⟩)
  have hDiff (w : ℕ) (hw : w ∈ P) : 0 ≤ g w-g (w+1) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hw
    exact sub_nonneg.mpr (hdec (mem_Ioc.mpr ⟨by omega,hu.le⟩) (mem_Ioc.mpr ⟨by omega,by omega⟩) (by omega))
  have hTerm (w : ℕ) (c : ℝ) (hw : w ∈ Icc L U) (hc : 0 ≤ c) :
      |c*E w| ≤ c*B := by rw [abs_mul,abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (hE w hw) hc
  rw [central_prefix_parts L U hlt]
  calc
    _ ≤ |g U*E U|+|g (L+1)*E L| + ∑ w ∈ P, |(g w-g (w+1))*E w| :=
      (abs_add_le ..).trans (add_le_add (abs_sub ..) (abs_sum_le_sum_abs ..))
    _ ≤ g U*B+g (L+1)*B + ∑ w ∈ P, (g w-g (w+1))*B := by
      apply add_le_add (add_le_add (hTerm _ _ (mem_Icc.mpr ⟨hlt.le,le_rfl⟩) hUp.1)
        (hTerm _ _ (mem_Icc.mpr ⟨le_rfl,hlt.le⟩) hLow.1))
      apply sum_le_sum
      intro w hw
      obtain ⟨hl,hu⟩ := mem_Ico.mp hw
      exact hTerm _ _ (mem_Icc.mpr ⟨by omega,hu.le⟩) (hDiff w hw)
    _ = (2*g (L+1))*B := by rw [← sum_mul]; dsimp only [P]; linarith only [congrArg (· * B) htel]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hLow.2]) hB

private theorem signed_abel_bound {ι : Type*} {L U : ℕ} (hLU : L ≤ U) (S : Finset ι)
    (v : ι → ℝ) (g : ℕ → ℝ) (E : ι → ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ d ∈ S, |v d| ≤ 1)
    (hg : ∀ w ∈ Ioc L U, 0 ≤ g w ∧ g w ≤ 1) (hdec : AntitoneOn g (Ioc L U : Set ℕ))
    (hE : ∀ t ∈ Icc L U, (∑ d ∈ S, |E d t|) ≤ B) :
    |∑ w ∈ Ioc L U, ∑ d ∈ S, v d*g w*(E d w-E d (w-1))| ≤ 2*B := by
  let H := fun t => ∑ d ∈ S, v d*E d t
  have hsum : (∑ w ∈ Ioc L U, ∑ d ∈ S, v d*g w*(E d w-E d (w-1))) =
      ∑ w ∈ Ioc L U, g w*(H w-H (w-1)) := by
    apply sum_congr rfl
    intro w _
    simp only [H,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  rw [hsum]
  apply common_abel_bound hLU _ _ hB hg hdec
  intro t ht
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans (hE t ht))
  intro d hd
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hv d hd) (abs_nonneg _)).trans_eq (one_mul _)


private theorem reverse_prefix_step (N a d w : ℕ) (hw : 0 < w) :
    reversePrefixError N a d w - reversePrefixError N a d (w-1) =
      (if d ∣ N-a*w then primeLogWeight w else 0)-1/(d.totient:ℝ) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  unfold reversePrefixError
  simp only [Nat.succ_sub_one,sum_filter]
  rw [sum_Ioc_succ_top (Nat.zero_le v)]
  push_cast
  ring

private abbrev reverseModuli (N a D : ℕ) := (Icc 1 D).filter (fun d => (a*N).Coprime d)

/-- The short model for the reflected divisors, with their exact logarithmic weights. -/
noncomputable def reverseShortModel (N D : ℕ) : ℝ :=
  ∑ uv ∈ switchPairs N (blueCut N),
    let a := uv.1*uv.2
    ∑ w ∈ Ioc (reverseLo N a) (reverseHi N a), ∑ d ∈ reverseModuli N a D,
      (ArithmeticFunction.moebius d : ℝ)*reverseKernel N a (Real.log (d:ℝ)) w/(d.totient:ℝ)

private noncomputable def reverseRowError (N a D : ℕ) : ℝ :=
  ∑ w ∈ Ioc (reverseLo N a) (reverseHi N a), ∑ d ∈ reverseModuli N a D,
    (ArithmeticFunction.moebius d : ℝ)*reverseKernel N a (Real.log (d:ℝ)) w*
      (reversePrefixError N a d w-reversePrefixError N a d (w-1))

private theorem reverse_short_difference :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (N:ℝ)^(1/4:ℝ) →
      reverseDivisorBlock N (· ≤ D)-reverseShortModel N D =
        ∑ uv ∈ switchPairs N (blueCut N), reverseRowError N (uv.1*uv.2) D := by
  classical
  filter_upwards [blue_reverse_quarter_support,eventually_ge_atTop (81:ℕ)] with N hSupport hN D hD
  unfold reverseDivisorBlock reverseShortModel
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro uv huv
  let a := uv.1*uv.2
  let I := Ioc (reverseLo N a) (reverseHi N a)
  let S := reverseModuli N a D
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
  have ha : 0 < a := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
  have hrow : rowPrimes N a = I.filter Nat.Prime := by
    ext w
    simp only [rowPrimes,I,reverseLo,reverseHi,mem_filter,mem_Icc,mem_Ioc,Nat.succ_le_iff]
  dsimp only
  change (∑ w ∈ rowPrimes N a, _) - (∑ w ∈ I, _) = _
  rw [hrow,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro w hw
  let n := N-a*w
  have hw0 : 0 < w := (Nat.zero_le _).trans_lt (mem_Ioc.mp hw).1
  obtain ⟨_,hn,_⟩ := reverse_window ha hw
  have hn1 : (1:ℝ) < n := by
    have hNr : (81:ℝ) ≤ N := by exact_mod_cast hN
    dsimp [n]; linarith
  have hPrime :
      (if w.Prime then ∑ d ∈ @Finset.filter ℕ (· ≤ D) (fun _ => Classical.propDecidable _) n.divisors,
        mangoldtDivisorWeight n d else 0) =
      ∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ)*reverseKernel N a (Real.log (d:ℝ)) w*
        (if d ∣ n then primeLogWeight w else 0) := by
    by_cases hp : w.Prime
    · have hr := hrow ▸ mem_filter.mpr ⟨hw,hp⟩
      have hn0 : n ≠ 0 := by exact_mod_cast (show (n:ℝ) ≠ 0 by linarith)
      have hset : @Finset.filter ℕ (· ≤ D) (fun _ => Classical.propDecidable _) n.divisors = S.filter (· ∣ n) := by
        ext d
        simp only [S,reverseModuli,mem_filter,Nat.mem_divisors,mem_Icc]
        constructor
        · rintro ⟨⟨hdn,_⟩,hdD⟩
          have hd := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)
          exact ⟨⟨⟨hd,hdD⟩,hSupport uv huv w hr d hd ((by exact_mod_cast hdD : (d:ℝ) ≤ D).trans hD) hdn⟩,hdn⟩
        · rintro ⟨⟨⟨_,hd⟩,_⟩,hdiv⟩
          exact ⟨⟨hdiv,hn0⟩,hd⟩
      rw [ite_eq_left hp,hset,sum_filter]
      apply sum_congr rfl
      intro d hd
      by_cases hdn : d ∣ n
      · simp only [ite_eq_left hdn,primeLogWeight,ite_eq_left hp]
        have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)).ne'
        have hlogn := Real.log_pos hn1
        have hlogw := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ)<w)
        change (ArithmeticFunction.moebius d : ℝ)*Real.log (n/d : ℕ)/Real.log (n:ℝ) =
          (ArithmeticFunction.moebius d : ℝ)*((1-Real.log (d:ℝ)/Real.log (n:ℝ))/Real.log (w:ℝ))*Real.log (w:ℝ)
        rw [Nat.cast_div hdn hd0,Real.log_div (Nat.cast_ne_zero.mpr hn0) hd0]
        field_simp
      · simp [hdn]
    · simp [hp,primeLogWeight]
  rw [hPrime,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [reverse_prefix_step N a d w hw0]
  dsimp only [n]
  ring

private theorem reverse_row_bound {N a D : ℕ} (hN : 81 ≤ N) (ha : 0 < a)
    (haN : a^2 ≤ N) (hL : 4 ≤ Real.log (N:ℝ)) (hD : (D:ℝ) ≤ (N:ℝ)^(1/4:ℝ))
    {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ t ∈ Icc (reverseLo N a) (reverseHi N a),
      (∑ d ∈ reverseModuli N a D, |reversePrefixError N a d t|) ≤ B) :
    |reverseRowError N a D| ≤ 4*B := by
  let C := Real.log (N:ℝ)/4
  let b := fun d : ℕ => Real.log (d:ℝ)/C
  let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
  let S := reverseModuli N a D
  let I := Ioc (reverseLo N a) (reverseHi N a)
  let E := reversePrefixError N a
  have hC : 0 < C := by dsimp [C]; linarith
  have hβ {d : ℕ} (hd : d ∈ S) : 0 ≤ b d ∧ b d ≤ 1 := by
    have hmd := mem_Icc.mp (mem_filter.mp hd).1
    have hdp : 0 < (d:ℝ) := by exact_mod_cast hmd.1
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h := Real.log_le_log hdp ((by exact_mod_cast hmd.2 : (d:ℝ) ≤ D).trans hD)
    rw [Real.log_rpow hn] at h
    exact ⟨div_nonneg (Real.log_natCast_nonneg _) hC.le,(div_le_one hC).mpr (by dsimp [C]; linarith only [h])⟩
  have hμ (d : ℕ) : |μ d| ≤ 1 := by
    dsimp only [μ]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have hL0 := (reverse_range (a := a) (by omega : 1 ≤ N)).1
  have h₀ := reverse_kernel_bounds hN ha haN hL (c := 0) le_rfl hC.le
  have h₁ := reverse_kernel_bounds hN ha haN hL (c := C) hC.le le_rfl
  have hFirst := signed_abel_bound hL0 S (fun d => μ d*(1-b d)) _ E hB (fun d hd => by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hβ hd).2)]
    exact (mul_le_mul (hμ d) (sub_le_self _ (hβ hd).1) (sub_nonneg.mpr (hβ hd).2) zero_le_one).trans_eq (one_mul _))
    h₀.1 h₀.2 hE
  have hSecond := signed_abel_bound hL0 S (fun d => μ d*b d) _ E hB (fun d hd => by
    rw [abs_mul,abs_of_nonneg (hβ hd).1]
    exact (mul_le_mul (hμ d) (hβ hd).2 (hβ hd).1 zero_le_one).trans_eq (one_mul _)) h₁.1 h₁.2 hE
  have hmix (d w : ℕ) : reverseKernel N a (Real.log (d:ℝ)) w =
      (1-b d)*reverseKernel N a 0 w + b d*reverseKernel N a C w := by
    have hb : b d*C = Real.log (d:ℝ) := div_mul_cancel₀ _ hC.ne'
    unfold reverseKernel
    simp only [div_eq_mul_inv]
    linear_combination -(Real.log ((N-a*w : ℕ):ℝ))⁻¹*(Real.log (w:ℝ))⁻¹ * (hb.symm)
  unfold reverseRowError
  calc
    _ = |(∑ w ∈ I, ∑ d ∈ S, μ d*(1-b d)*reverseKernel N a 0 w*(E d w-E d (w-1))) +
         (∑ w ∈ I, ∑ d ∈ S, μ d*b d*reverseKernel N a C w*(E d w-E d (w-1)))| := by
      congr 1
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro w _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      rw [hmix]; dsimp only [μ,E]; ring
    _ ≤ 2*B+2*B := (abs_add_le ..).trans (add_le_add hFirst hSecond)
    _ = _ := by ring

/-- For every cutoff through the quarter power, the exact reflected-divisor short block
has its full progression model with uniformly negligible error. -/
theorem blue_reverse_short_model_quarter (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (N:ℝ)^(1/4:ℝ) →
      |reverseDivisorBlock N (· ≤ D)-reverseShortModel N D| ≤ ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  classical
  have hε' : 0 < ε/4 := by positivity
  filter_upwards [blue_reverse_bv_quarter (ε/4) hε',reverse_short_difference,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    eventually_ge_atTop (81 : ℕ)] with N hBV hEq hL hN D hD
  let P := switchPairs N (blueCut N)
  let H := fun (a t : ℕ) => ∑ d ∈ reverseModuli N a D, |reversePrefixError N a d t|
  have hMax (uv : ℕ × ℕ) : ∃ t ∈ Icc (reverseLo N (uv.1*uv.2)) (reverseHi N (uv.1*uv.2)),
      ∀ s ∈ Icc (reverseLo N (uv.1*uv.2)) (reverseHi N (uv.1*uv.2)), H (uv.1*uv.2) s ≤ H (uv.1*uv.2) t :=
    exists_max_image _ _ (nonempty_Icc.mpr (reverse_range (by omega)).1)
  choose T hT hBest using hMax
  have hB := hBV D T hD (fun uv _ => ⟨(mem_Icc.mp (hT uv)).1,
    (Nat.mul_le_mul_left _ (mem_Icc.mp (hT uv)).2).trans (reverse_range (by omega)).2⟩)
  rw [hEq D hD]
  calc
    _ ≤ ∑ uv ∈ P, |reverseRowError N (uv.1*uv.2) D| := abs_sum_le_sum_abs ..
    _ ≤ ∑ uv ∈ P, 4*H (uv.1*uv.2) (T uv) := by
      apply sum_le_sum
      intro uv huv
      obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
      have ha := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
      exact reverse_row_bound hN ha (blueCut_square (by omega) (mem_filter.mp huv).2.2.1)
        hL hD (sum_nonneg (fun _ _ => abs_nonneg _)) (hBest uv)
    _ = 4*∑ uv ∈ P, H (uv.1*uv.2) (T uv) := (mul_sum ..).symm
    _ ≤ 4*((ε/4)*((N:ℝ)/(Real.log (N:ℝ))^2)) := mul_le_mul_of_nonneg_left hB (by norm_num)
    _ = _ := by ring

#print axioms blue_reverse_short_model_quarter


/-- The two moments of the actual row modulus a*N which determine the reverse model. -/
private theorem reverse_model_at_point (N a D w : ℕ) :
    let F := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ)
    (∑ d ∈ reverseModuli N a D, F d*reverseKernel N a (Real.log (d:ℝ)) w) =
      truncatedMoebiusTotient (a*N) D (fun _ => 1)/Real.log (w:ℝ) -
      truncatedMoebiusTotient (a*N) D (fun d => Real.log (d:ℝ)) /
        (Real.log ((N-a*w:ℕ):ℝ)*Real.log (w:ℝ)) := by
  unfold truncatedMoebiusTotient
  have hs : reverseModuli N a D = (Icc 1 D).filter (fun d => d.Coprime (a*N)) := by
    apply filter_congr; intro d _; exact Nat.coprime_comm
  rw [hs, sum_div,sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  unfold reverseKernel
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private noncomputable abbrev bluePairConstant : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1

private noncomputable abbrev reverseSingular (N a : ℕ) : ℝ :=
  2*bluePairConstant*singularFactor (a*N)

private noncomputable def reverseDensity (N : ℕ) : ℝ :=
  ∑ uv ∈ switchPairs N (blueCut N),
    let a := uv.1*uv.2
    reverseSingular N a * ∑ w ∈ Ioc (reverseLo N a) (reverseHi N a),
      1/(Real.log ((N-a*w:ℕ):ℝ)*Real.log (w:ℝ))

private theorem row_card_bound {N a : ℕ} (ha : 0 < a) (hN : 1 ≤ N) :
    ((Ioc (reverseLo N a) (reverseHi N a)).card : ℝ) ≤ (N:ℝ)/(a:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast ha : 0 < (a:ℝ))).mpr
  have hu := (reverse_range (a := a) hN).2
  rw [Nat.card_Ioc]
  exact_mod_cast ((Nat.mul_le_mul_right a (Nat.sub_le (reverseHi N a) (reverseLo N a))).trans
    (by simpa only [Nat.mul_comm] using hu))

private theorem blue_row_moments :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ uv ∈ switchPairs N (blueCut N),
      let a := uv.1*uv.2
      let D := ⌊(N:ℝ)^(1/4:ℝ)⌋₊
      |truncatedMoebiusTotient (a*N) D (fun _ => 1)| ≤ K/(Real.log (N:ℝ))^4 ∧
      |truncatedMoebiusTotient (a*N) D (fun d => Real.log (d:ℝ)) + reverseSingular N a| ≤
        K/(Real.log (N:ℝ))^4 := by
  classical
  obtain ⟨K,hK,hA⟩ := short_moments_uniform_of_prefix 4 (δ := 1/32) (by norm_num) moebiusPrefix_log_saving
  obtain ⟨M,hM⟩ := eventually_atTop.mp hA
  have hg := (tendsto_rpow_atTop (by norm_num : 0 < (1/8:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (max M 81),hg.eventually_ge_atTop 2] with N hN h8 hEven uv huv
  let a := uv.1*uv.2
  let X := (N:ℝ)^(1/8:ℝ)
  let D := ⌊(N:ℝ)^(1/4:ℝ)⌋₊
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
  have ha : 0 < a := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNM : N ≤ a*N := Nat.le_mul_of_pos_left N ha
  have haN : a ≤ N := (Nat.le_self_pow (by decide : 2 ≠ 0) a).trans
    (blueCut_square (by omega) (mem_filter.mp huv).2.2.1)
  have hDN : D ≤ N := Nat.floor_le_of_le
    (show (N:ℝ)^(1/4:ℝ) ≤ (N:ℝ) from (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hScale : ((a*N : ℕ):ℝ)^(2*(1/32:ℝ)) ≤ (D:ℝ) := by
    have hp : ((a*N:ℕ):ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast (show a*N ≤ N^2 by rw [pow_two]; gcongr)
    have hx : ((a*N:ℕ):ℝ)^(2*(1/32:ℝ)) ≤ X := by
      refine (Real.rpow_le_rpow (by positivity) hp (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast (N:ℝ) 2,← Real.rpow_mul hn0.le]
      norm_num [X]
    have hx2 : X^2 = (N:ℝ)^(1/4:ℝ) := by
      dsimp [X]; rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hn0.le]; norm_num
    have hf := Nat.lt_floor_add_one ((N:ℝ)^(1/4:ℝ))
    change 2 ≤ X at h8
    change (N:ℝ)^(1/4:ℝ) < (D:ℝ)+1 at hf
    rw [← hx2] at hf
    exact hx.trans (by nlinarith only [h8,hf,mul_nonneg (sub_nonneg.mpr h8) (show 0 ≤ X by linarith)])
  have he : Even (a*N) := hEven.mul_left _
  obtain ⟨h₀,h₁⟩ := hM (a*N) (by omega) he D (hDN.trans hNM) hScale
  have hl := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  have hmono := Real.log_le_log hn0 (by exact_mod_cast hNM : (N:ℝ) ≤ ((a*N:ℕ):ℝ))
  have hbound : K/(Real.log ((a*N:ℕ):ℝ))^4 ≤ K/(Real.log (N:ℝ))^4 := by gcongr
  exact ⟨h₀.trans hbound,h₁.trans hbound⟩

private theorem sum_blue_row_scales {N : ℕ} (hN : 1 ≤ N) (hLog : 1 ≤ Real.log (N:ℝ)) :
    (∑ uv ∈ switchPairs N (blueCut N), 1/((uv.1*uv.2:ℕ):ℝ)) ≤ 8*Real.log (N:ℝ) := by
  classical
  have hs := switchPairs_totient_reciprocal_le N (blueCut N) (fun u a ha =>
    (Nat.le_self_pow (by decide : 2 ≠ 0) a).trans (blueCut_square hN ha))
  refine (sum_le_sum (g := fun uv : ℕ × ℕ => 1/((uv.1*uv.2).totient:ℝ)) ?_).trans (hs.trans (by linarith))
  intro uv huv
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
  have hpos := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
  exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast Nat.totient_pos.mpr hpos)
    (by exact_mod_cast Nat.totient_le (uv.1*uv.2))

private theorem reverse_model_density (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → |reverseShortModel N ⌊(N:ℝ)^(1/4:ℝ)⌋₊-reverseDensity N| ≤
      ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  classical
  obtain ⟨K,hK,hMom⟩ := blue_row_moments
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hMom,eventually_ge_atTop (81:ℕ),hLog.eventually_ge_atTop 4,
    hLog.eventually_ge_atTop (16*K/ε)] with N hm hN hl hbig hEven
  let L := Real.log (N:ℝ)
  let D := ⌊(N:ℝ)^(1/4:ℝ)⌋₊
  change 4 ≤ L at hl
  change 16*K/ε ≤ L at hbig
  have hLp : 0 < L := by linarith
  have hpoint (uv : ℕ × ℕ) (huv : uv ∈ switchPairs N (blueCut N)) (w : ℕ)
      (hw : w ∈ Ioc (reverseLo N (uv.1*uv.2)) (reverseHi N (uv.1*uv.2))) :
      let a := uv.1*uv.2
      |(∑ d ∈ reverseModuli N a D, (ArithmeticFunction.moebius d:ℝ)*reverseKernel N a (Real.log (d:ℝ)) w/(d.totient:ℝ)) -
        reverseSingular N a*(1/(Real.log ((N-a*w:ℕ):ℝ)*Real.log (w:ℝ)))| ≤ 2*(K/L^4) := by
    let a := uv.1*uv.2
    let A := truncatedMoebiusTotient (a*N) D (fun _ => 1)
    let B := truncatedMoebiusTotient (a*N) D (fun d => Real.log (d:ℝ))
    let V := Real.log (w:ℝ)
    let P := Real.log ((N-a*w:ℕ):ℝ)
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
    have ha := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
    obtain ⟨hn,hw'⟩ := reverse_log_window hN ha (blueCut_square (by omega) (mem_filter.mp huv).2.2.1) hw
    have hV : 1 ≤ V := by change L/4 ≤ V at hw'; linarith
    have hP : 1 ≤ P := by change L/2 ≤ P at hn; linarith
    have hPV : 1 ≤ P*V := one_le_mul_of_one_le_of_one_le hP hV
    obtain ⟨hA,hB⟩ := hm hEven uv huv
    dsimp only
    have hsum : (∑ d ∈ reverseModuli N a D, (ArithmeticFunction.moebius d:ℝ)*reverseKernel N a (Real.log (d:ℝ)) w/(d.totient:ℝ)) =
        A/V-B/(P*V) := by
      refine (sum_congr rfl (fun d _ => ?_)).trans (reverse_model_at_point N a D w)
      ring
    change |(∑ d ∈ reverseModuli N a D, _)-reverseSingular N a*(1/(P*V))| ≤ _
    rw [hsum,show A/V-B/(P*V)-reverseSingular N a*(1/(P*V)) = A/V-(B+reverseSingular N a)/(P*V) by ring]
    refine (abs_sub ..).trans (add_le_add ?_ ?_ |>.trans_eq (by ring : K/L^4+K/L^4 = 2*(K/L^4)))
    · rw [abs_div,abs_of_pos (zero_lt_one.trans_le hV)]
      exact (div_le_self (abs_nonneg _) hV).trans hA
    · rw [abs_div,abs_of_pos (zero_lt_one.trans_le hPV)]
      exact (div_le_self (abs_nonneg _) hPV).trans hB
  unfold reverseShortModel reverseDensity
  rw [← sum_sub_distrib]
  have hrow (uv : ℕ × ℕ) (huv : uv ∈ switchPairs N (blueCut N)) :
      let a := uv.1*uv.2
      |(∑ w ∈ Ioc (reverseLo N a) (reverseHi N a), ∑ d ∈ reverseModuli N a D, (ArithmeticFunction.moebius d:ℝ)*reverseKernel N a (Real.log (d:ℝ)) w/(d.totient:ℝ)) -
        reverseSingular N a*∑ w ∈ Ioc (reverseLo N a) (reverseHi N a), 1/(Real.log ((N-a*w:ℕ):ℝ)*Real.log (w:ℝ))| ≤
        (2*(K/L^4)*(N:ℝ))*(1/((uv.1*uv.2:ℕ):ℝ)) := by
    dsimp only
    rw [mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum (hpoint uv huv)).trans ?_)
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
    have hc := row_card_bound (Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos) (by omega : 1 ≤ N)
    simp only [sum_const,nsmul_eq_mul]
    calc
      _ ≤ ((N:ℝ)/((uv.1*uv.2:ℕ):ℝ))*(2*(K/L^4)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum hrow).trans ?_)
  rw [← mul_sum]
  have hs := sum_blue_row_scales (by omega : 1 ≤ N) (by linarith : 1 ≤ L)
  calc
    _ ≤ (2*(K/L^4)*(N:ℝ))*(8*L) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (16*K/L)*((N:ℝ)/L^2) := by field_simp; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hLp).mpr (by
        have h := (div_le_iff₀ hε).mp hbig; linarith only [h])) (by positivity)


private theorem reverse_density_official (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      |switchSingularMain N (blueCut N) bluePairConstant-reverseDensity N| ≤ ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  classical
  obtain ⟨K,hK,hrow⟩ := rowPrimes_density_uniform 4 (by decide)
  obtain ⟨H,hH,hcoeff⟩ := correction_norm_log_bound
  let C := 32*H*K
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hrow,eventually_ge_atTop (81:ℕ),hLog.eventually_ge_atTop 1,
    hLog.eventually_ge_atTop (C/ε)] with N hrow hN hL hBig hEven
  let L := Real.log (N:ℝ)
  change 1 ≤ L at hL
  change C/ε ≤ L at hBig
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hMain : switchSingularMain N (blueCut N) bluePairConstant =
      ∑ uv ∈ switchPairs N (blueCut N),
        let a := uv.1*uv.2
        reverseSingular N a*∑ w ∈ rowPrimes N a, 1/Real.log ((N-a*w:ℕ):ℝ) := by
    unfold switchSingularMain
    rw [blue_sum_eq_rows N (by omega)]
    apply sum_congr rfl
    intro uv _
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    simp only [reverseSingular,reflected,product]
    ring
  rw [hMain,reverseDensity,← sum_sub_distrib]
  have hbound (uv : ℕ × ℕ) (huv : uv ∈ switchPairs N (blueCut N)) :
      let a := uv.1*uv.2
      |reverseSingular N a*(∑ w ∈ rowPrimes N a, 1/Real.log ((N-a*w:ℕ):ℝ)) -
        reverseSingular N a*(∑ w ∈ Ioc (reverseLo N a) (reverseHi N a),
          1/(Real.log ((N-a*w:ℕ):ℝ)*Real.log (w:ℝ)))| ≤
        ((4*H*K)*((N:ℝ)/L^4))*(1/((uv.1*uv.2:ℕ):ℝ)) := by
    let a := uv.1*uv.2
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
    have ha := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
    have haN := blueCut_square (by omega : 1 ≤ N) (mem_filter.mp huv).2.2.1
    have haN' : a ≤ N := (Nat.le_self_pow (by decide : 2 ≠ 0) a).trans haN
    let M := a*N
    have hN0 : 0 < N := by omega
    have hM0 : 0 < M := Nat.mul_pos ha hN0
    have he : Even M := hEven.mul_left _
    have hNM := Nat.le_mul_of_pos_left N ha
    have hlogM := Real.log_le_log (by exact_mod_cast hN0 : 0 < (N:ℝ))
      (by exact_mod_cast hNM : (N:ℝ) ≤ (M:ℝ))
    have hmle : (M:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast (show M ≤ N^2 by dsimp [M]; rw [pow_two]; gcongr)
    have hlog2 := Real.log_le_log (by exact_mod_cast hM0 : 0 < (M:ℝ)) hmle
    rw [Real.log_pow] at hlog2
    norm_num at hlog2
    obtain ⟨hsm,hSum⟩ := hcoeff M hM0 (hL.trans hlogM)
    have hEq : correctionMomentWeight M 0 = fun j => ‖moebiusTotientCorrection M j‖ := by
      funext j; simp [correctionMomentWeight,Real.norm_eq_abs]
    rw [hEq] at hsm hSum
    have hS : |reverseSingular N a| ≤ 4*H*L^2 := by
      change |2*bluePairConstant*singularFactor M| ≤ _
      rw [← correction_sum_eq_singular M hM0 he]
      refine (norm_tsum_le_tsum_norm hsm).trans (hSum.trans ?_)
      calc
        _ ≤ H*(2*L)^2 := by gcongr
        _ = _ := by ring
    have hset : rowIntegers N a = Ioc (reverseLo N a) (reverseHi N a) := by
      ext w; simp [rowIntegers,reverseLo,reverseHi]
    have hdens :
        (∑ w ∈ rowIntegers N a, centralDensityWeight N a (N-a*w:ℕ)) =
        ∑ w ∈ Ioc (reverseLo N a) (reverseHi N a), 1/(Real.log ((N-a*w:ℕ):ℝ)*Real.log (w:ℝ)) := by
      rw [hset]
      apply sum_congr rfl
      intro w hw
      have haw := (reverse_window ha hw).1
      have hav : 0 < (a:ℝ) := by exact_mod_cast ha
      have heq : ((N:ℝ)-((N-a*w:ℕ):ℝ))/(a:ℝ) = w := by
        rw [Nat.cast_sub haw,Nat.cast_mul]; field_simp; ring
      simp only [centralDensityWeight,heq,div_eq_mul_inv,mul_inv_rev,one_mul]
    have hr := hrow a ha haN
    rw [hdens] at hr
    dsimp only
    rw [← mul_sub,abs_mul]
    calc
      _ ≤ (4*H*L^2)*(K*(((N:ℝ)/(a:ℝ))/L^(4+2))) := mul_le_mul hS hr (abs_nonneg _) (by positivity)
      _ = _ := by dsimp only [a]; field_simp
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum hbound).trans ?_)
  rw [← mul_sum]
  have hs := sum_blue_row_scales (by omega : 1 ≤ N) hL
  calc
    _ ≤ (4*H*K*((N:ℝ)/L^4))*(8*L) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (C/L)*((N:ℝ)/L^2) := by dsimp [C]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hLp).mpr (by
      have h := (div_le_iff₀ hε).mp hBig; linarith only [h])) (by positivity)

/-- At the concrete cutoff the genuine reverse short divisor sum supplies
the whole singular term in the official Blue statement. -/
theorem blue_reverse_short_official_main (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      |reverseDivisorBlock N (· ≤ ⌊(N:ℝ)^(1/4:ℝ)⌋₊) -
        switchSingularMain N (blueCut N)
          (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1)| ≤
        ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  have he : 0 < ε/3 := by positivity
  filter_upwards [blue_reverse_short_model_quarter (ε/3) he,reverse_model_density (ε/3) he,
    reverse_density_official (ε/3) he] with N hS hM hO hEven
  have hs := hS _ (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have hm := hM hEven
  have ho := hO hEven
  change |reverseDivisorBlock N (· ≤ ⌊(N:ℝ)^(1/4:ℝ)⌋₊)-switchSingularMain N (blueCut N) bluePairConstant| ≤ _
  rw [abs_le] at hs hm ho ⊢
  constructor <;> linarith only [hs.1,hs.2,hm.1,hm.2,ho.1,ho.2]

/-- Actual prime count minus the full official main term is the large
reflected divisor block, up to an absolute little-o error. -/
theorem blue_reverse_count_minus_main_long (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      |(∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N)
          (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1) -
        reverseDivisorBlock N (fun d => ⌊(N:ℝ)^(1/4:ℝ)⌋₊ < d)| ≤ ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  filter_upwards [blue_reverse_short_official_main (ε/2) (half_pos hε),
    weightedBox_budget_eventually_le (ε/2) (half_pos hε),eventually_ge_atTop (32:ℕ)]
    with N hMain hBud hN hEven
  let D := ⌊(N:ℝ)^(1/4:ℝ)⌋₊
  have hB := blue_count_reverse_blocks N D hN
  dsimp only [D] at hB
  have hsmall : ((N.sqrt*Nat.log 2 N : ℕ):ℝ) ≤ (ε/2)*((N:ℝ)/(Real.log (N:ℝ))^2) := by
    rw [← mul_div_assoc]
    apply le_trans _ hBud
    exact_mod_cast Nat.mul_le_mul_left N.sqrt
      (Nat.le_add_right (Nat.log 2 N) ((thirdFactorBound N).sqrt*Nat.log 2 (thirdFactorBound N)))
  have hs := hMain hEven
  rw [abs_le] at hs ⊢
  constructor <;> linarith only [hB.1,hB.2,hsmall,hs.1,hs.2]

#print axioms blue_reverse_short_official_main
#print axioms blue_reverse_count_minus_main_long

/-- Two common Abel kernels suffice even when every column chooses different
signed coefficients. The endpoint may be chosen after summing the absolute
prefix discrepancies over the columns. -/
theorem blue_two_kernel_abel {ι : Type*} {N a : ℕ} (hN : 81 ≤ N) (ha : 0 < a)
    (haN : a^2 ≤ N) (hL : 4 ≤ Real.log (N:ℝ)) (S : Finset ι)
    (x y : ι → ℝ) (E : ι → ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i ∈ S, |x i| ≤ 1) (hy : ∀ i ∈ S, |y i| ≤ 1)
    (hE : ∀ w ∈ Icc (N/(3*a)) ((2*N-1)/(3*a)), (∑ i ∈ S, |E i w|) ≤ B) :
    |∑ w ∈ Ioc (N/(3*a)) ((2*N-1)/(3*a)), ∑ i ∈ S,
      (x i * reverseKernel N a 0 w + y i * reverseKernel N a (Real.log (N:ℝ)/4) w) *
        (E i w-E i (w-1))| ≤ 4*B := by
  have hC : 0 ≤ Real.log (N:ℝ)/4 := by linarith
  have h₀ := reverse_kernel_bounds hN ha haN hL (c := 0) le_rfl hC
  have h₁ := reverse_kernel_bounds hN ha haN hL (c := Real.log (N:ℝ)/4) hC le_rfl
  have hLU := (reverse_range (a := a) (by omega : 1 ≤ N)).1
  have hX := signed_abel_bound hLU S x _ E hB hx h₀.1 h₀.2 hE
  have hY := signed_abel_bound hLU S y _ E hB hy h₁.1 h₁.2 hE
  simp_rw [add_mul, sum_add_distrib]
  exact (abs_add_le ..).trans ((add_le_add hX hY).trans_eq (by ring))

#print axioms blue_two_kernel_abel

alias blue_reflected_window_logs := reverse_log_window
alias blue_prime_row_interval_card := row_card_bound
alias blue_pair_reciprocals := sum_blue_row_scales

end RoughFifthSwitch
