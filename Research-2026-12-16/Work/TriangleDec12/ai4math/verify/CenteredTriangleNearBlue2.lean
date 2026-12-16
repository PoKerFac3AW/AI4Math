import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Finset
namespace CenteredTriangle
variable {K : Type*} [Field K] {N : ℕ}

theorem pos_geometric {r : K} (hr : r ≠ 1) (n : ℕ) :
    ∑ a ∈ Icc 1 n, r ^ a = (r ^ n - 1) * (r / (r - 1)) := by
  rw [← Ico_succ_right_eq_Icc, show Order.succ n = n + 1 from rfl,
      geom_sum_Ico hr (Nat.succ_pos n), pow_succ, pow_one]
  ring

theorem triangle_modes [DecidableEq K] (hN : N ≠ 0)
    {r s : K} (hr : r ≠ 1) (hs : s ≠ 1) (hrN : r^N = 1) (hsN : s^N = 1) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), r^a * s^b) =
    if r = s then (N : K) * s / (s - 1) else 0 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow hN] at hsN
    exact zero_ne_one hsN
  have hrow (a : ℕ) (ha : a ∈ Icc 1 N) :
      (∑ b ∈ Icc 1 (N-a), r^a * s^b) = ((r/s)^a - r^a) * (s / (s-1)) := by
    have he : s^(N-a) = 1 / s^a := by
      rw [eq_div_iff (pow_ne_zero _ hs0), ← pow_add,
          Nat.sub_add_cancel (mem_Icc.mp ha).2, hsN]
    rw [← mul_sum, pos_geometric hs, he, div_pow]
    ring
  rw [sum_congr rfl hrow, ← sum_mul, sum_sub_distrib, pos_geometric hr, hrN]
  by_cases h : r = s
  · rw [ite_eq_left h, h, div_self hs0]
    simp [Nat.card_Icc, mul_div_assoc]
  · rw [ite_eq_right h, pos_geometric (mt (div_eq_one_iff_eq hs0).mp h), div_pow, hrN, hsN]
    simp

theorem triangle_modes_synthesis {ι : Type*} (I : Finset ι)
    (r c d : ι → K) (hN : N ≠ 0) (hr : ∀ i ∈ I, r i ≠ 1)
    (hp : ∀ i ∈ I, r i ^ N = 1) (hi : Set.InjOn r I) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
       (∑ i ∈ I, c i * r i ^ a) * (∑ j ∈ I, d j * r j ^ b)) =
    ∑ i ∈ I, c i * d i * ((N : K) * r i / (r i - 1)) := by
  classical
  have hlin (a b : ℕ) :
      (∑ i ∈ I, c i * r i ^ a) * (∑ j ∈ I, d j * r j ^ b) =
      ∑ i ∈ I, ∑ j ∈ I, (c i * d j) * (r i ^ a * r j ^ b) := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [hlin]
  have aux (a : ℕ) :
      (∑ b ∈ Icc 1 (N-a), ∑ i ∈ I, ∑ j ∈ I, (c i * d j) * (r i ^ a * r j ^ b)) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ b ∈ Icc 1 (N-a), (c i * d j) * (r i ^ a * r j ^ b) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [aux]
  rw [sum_comm]
  refine sum_congr rfl fun i h_i => ?_
  rw [sum_comm, sum_eq_single_of_mem i h_i]
  · simp_rw [← mul_sum _ _ (c i * d i)]
    rw [triangle_modes hN (hr i h_i) (hr i h_i) (hp i h_i) (hp i h_i), ite_eq_left rfl]
  · intro j h_j hji
    have hne : r i ≠ r j := fun e => hji (hi h_i h_j e).symm
    simp_rw [← mul_sum _ _ (c i * d j)]
    rw [triangle_modes hN (hr i h_i) (hr j h_j) (hp i h_i) (hp j h_j), ite_eq_right hne, mul_zero]

theorem twisted_synthesis {ι : Type*} (I : Finset ι)
    (r c : ι → K) {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (hp : ∀ i ∈ I, r i ^ N = t) (hi : Set.InjOn r I) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
       (∑ i ∈ I, c i * r i ^ a) * (∑ j ∈ I, c j * r j ^ b)) =
    t * (∑ i ∈ I, c i ^ 2 * ((N : K) * r i / (r i - 1))) -
    (∑ a ∈ Icc 1 N, ∑ i ∈ I, c i * r i ^ a) ^ 2 / (t-1) := by
  classical
  have hr (i : ι) (h : i ∈ I) : r i ≠ 1 := by
    intro e
    exact ht1 (by rw [← hp i h,e,one_pow])
  have hr0 (i : ι) (h : i ∈ I) : r i ≠ 0 := by
    intro e
    by_cases hN : N = 0
    · exact ht1 (by rw [← hp i h,hN,pow_zero])
    · exact ht0 (by rw [← hp i h,e,zero_pow hN])
  let u (j : ι) := r j / (r j - 1)
  let F (a : ℕ) := ∑ i ∈ I, c i * r i ^ a
  let M := ∑ a ∈ Icc 1 N, F a
  have hm : M = (t-1) * ∑ i ∈ I, c i * u i := by
    unfold M F
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i h => ?_
    rw [← mul_sum, pos_geometric (hr i h), hp i h]
    unfold u
    ring
  have hfour (j : ι) (hj : j ∈ I) :
      ∑ a ∈ Icc 1 N, F a * r j ^ (N-a) = t * c j * N := by
    have hx (a : ℕ) (ha : a ∈ Icc 1 N) :
        F a * r j ^ (N-a) = ∑ i ∈ I, (t * c i) * (r i / r j)^a := by
      have he : r j^(N-a) = t / r j^a := by
        rw [eq_div_iff (pow_ne_zero _ (hr0 j hj)), ← pow_add,
            Nat.sub_add_cancel (mem_Icc.mp ha).2, hp j hj]
      unfold F
      rw [he, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [div_pow]
      ring
    rw [sum_congr rfl hx, sum_comm, sum_eq_single_of_mem j hj]
    · simp [div_self (hr0 j hj), Nat.card_Icc, mul_comm]
    · intro i hi' hij
      have hne : r i ≠ r j := fun e => hij (hi hi' hj e)
      rw [← mul_sum, pos_geometric (mt (div_eq_one_iff_eq (hr0 j hj)).mp hne),
          div_pow, hp i hi', hp j hj, div_self ht0]
      ring
  have hrow (a : ℕ) :
      ∑ b ∈ Icc 1 (N-a), F a * F b =
      ∑ j ∈ I, (c j * u j) * (F a * r j ^ (N-a) - F a) := by
    rw [← mul_sum]
    conv_lhs => arg 2; unfold F; rw [sum_comm]
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum, pos_geometric (hr j hj)]
    unfold u
    ring
  change (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), F a * F b) = _ - M ^ 2 / (t-1)
  have hmm : M ^ 2 / (t-1) = (∑ i ∈ I, c i * u i) * M := by
    rw [div_eq_iff (sub_ne_zero.mpr ht1), hm]
    ring
  simp_rw [hrow]
  rw [sum_comm, hmm, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, sum_sub_distrib, hfour j hj]
  change c j * u j * (t * c j * ↑N - M) = _
  unfold u
  ring

theorem shifted_triangle {ι : Type*} (S : Finset ι) (r c : ι → ℂ) (z : ℕ → ℝ)
    (hp : ∀ i ∈ S, r i ^ N = Complex.I) (hi : Set.InjOn r S)
    (hz : ∀ n ∈ Icc 1 N, (z n : ℂ) = ∑ i ∈ S, c i * r i ^ n) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b) =
    let A := ∑ i ∈ S, c i ^ 2 * ((N : ℂ) * r i / (r i - 1))
    (-A.re - A.im) := by
  have ht : Complex.I ≠ 1 := fun h => one_ne_zero (α := ℝ) (by simpa using congrArg Complex.im h)
  let T := ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b
  let M := ∑ a ∈ Icc 1 N, z a
  let A := ∑ i ∈ S, c i ^ 2 * ((N : ℂ) * r i / (r i - 1))
  have hM : (M : ℂ) = ∑ a ∈ Icc 1 N, ∑ i ∈ S, c i * r i ^ a := by
    unfold M
    rw [Complex.ofReal_sum]
    exact sum_congr rfl hz
  have hT : (T : ℂ) = Complex.I * A - (M : ℂ)^2 / (Complex.I - 1) := by
    unfold T A
    rw [hM, ← twisted_synthesis S r c Complex.I_ne_zero ht hp hi, Complex.ofReal_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun b hb => ?_
    have hb' := mem_Icc.mp hb
    rw [Complex.ofReal_mul, hz a ha, hz b (mem_Icc.mpr ⟨hb'.1, hb'.2.trans (Nat.sub_le N a)⟩)]
  have hd : (M : ℂ)^2 / (Complex.I - 1) = Complex.I * A - T := by rw [hT]; ring
  have he := (div_eq_iff (sub_ne_zero.mpr ht)).mp hd
  have him := congrArg Complex.im he
  rw [← Complex.ofReal_pow] at him
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.I_mul_re, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re] at him
  change T = -A.re - A.im
  linear_combination him


open Complex
noncomputable def rotor (N k : ℕ) : ℂ :=
  exp ((Real.pi / 2 * I) / N) * exp (2 * Real.pi * I / N) ^ k

noncomputable def coeff (N : ℕ) (z : ℕ → ℝ) (k : ℕ) : ℂ :=
  ∑ a ∈ Icc 1 N, (z a : ℂ) / N / rotor N k ^ a

theorem synth (hN : N ≠ 0) (z : ℕ → ℝ) :
    ∀ n ∈ Icc 1 N, (z n : ℂ) = ∑ k ∈ range N, coeff N z k * rotor N k ^ n := by
  let u := exp ((Real.pi / 2 * I) / N)
  let w := exp (2 * Real.pi * I / N)
  have hw : IsPrimitiveRoot w N := isPrimitiveRoot_exp _ hN
  have hu : u ≠ 0 := exp_ne_zero _
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  intro n h
  unfold coeff
  simp_rw [sum_mul]
  rw [sum_comm, sum_eq_single_of_mem n h]
  · have he (k : ℕ) : rotor N k ≠ 0 := mul_ne_zero hu (pow_ne_zero _ (hw.ne_zero hN))
    simp_rw [fun k => div_mul_cancel₀ ((z n : ℂ) / N) (pow_ne_zero n (he k))]
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn]
  · intro a ha han
    have hne : w ^ n / w ^ a ≠ 1 := by
      intro he
      have heq := (div_eq_one_iff_eq (pow_ne_zero a (hw.ne_zero hN))).mp he
      have aux (k : ℕ) (hk : k ∈ Icc 1 N) : w^k = w^(k-1) * w := by
        rw [← pow_succ, Nat.sub_add_cancel (mem_Icc.mp hk).1]
      rw [aux n h, aux a ha] at heq
      have hn' := mem_Icc.mp h
      have ha' := mem_Icc.mp ha
      have := hw.pow_inj (show n-1 < N by omega) (show a-1 < N by omega)
        (mul_right_cancel₀ (hw.ne_zero hN) heq)
      omega
    have he (k : ℕ) : (z a : ℂ) / N / rotor N k ^ a * rotor N k ^ n =
        ((z a : ℂ) / N * (u^n/u^a)) * (w^n/w^a)^k := by
      change (z a : ℂ) / N / (u * w ^ k)^a * (u * w ^ k)^n = _
      rw [mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k a,
          Nat.mul_comm k n, pow_mul, pow_mul]
      ring
    simp_rw [he]
    rw [← mul_sum, geom_sum_eq hne, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n N,
      Nat.mul_comm a N, pow_mul, pow_mul, hw.pow_eq_one, one_pow, one_pow]
    simp

theorem quarter_triangle (hN : N ≠ 0) (z : ℕ → ℝ) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a * z b) =
    let A := ∑ k ∈ range N, coeff N z k ^ 2 * ((N : ℂ) * rotor N k / (rotor N k - 1))
    (-A.re - A.im) := by
  let u := exp ((Real.pi / 2 * I) / N)
  let w := exp (2 * Real.pi * I / N)
  have hw : IsPrimitiveRoot w N := isPrimitiveRoot_exp _ hN
  have hu : u ≠ 0 := exp_ne_zero _
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  apply shifted_triangle (range N) (rotor N) (coeff N z) z
  · intro k _
    change (u * w ^ k)^N = _
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow, mul_one]
    unfold u
    rw [← exp_nat_mul, mul_div_cancel₀ _ hn, exp_pi_div_two_mul_I]
  · intro i hi j hj hij
    exact hw.injOn_pow hi hj (mul_left_cancel₀ hu hij)
  · exact synth hN z

open scoped ComplexConjugate
theorem rotor_unit (N k : ℕ) : ‖rotor N k‖ = 1 := by
  unfold rotor
  rw [norm_mul, norm_pow, norm_exp, norm_exp]
  simp [Complex.div_re, Complex.mul_re]

theorem parseval (hN : N ≠ 0) (z : ℕ → ℝ) :
    ∑ k ∈ range N, ‖coeff N z k‖ ^ 2 = (∑ a ∈ Icc 1 N, (z a)^2) / N := by
  have hconj (k : ℕ) : conj (coeff N z k) =
      ∑ a ∈ Icc 1 N, ((z a : ℂ) / N) * rotor N k ^ a := by
    unfold coeff
    rw [map_sum]
    refine sum_congr rfl fun a _ => ?_
    have hu : rotor N k ^ a * conj (rotor N k ^ a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, rotor_unit, one_pow, one_pow, ofReal_one]
    rw [map_div₀, map_div₀, conj_ofReal, map_natCast, div_eq_iff (right_ne_zero_of_mul_eq_one hu)]
    rw [mul_assoc, hu, mul_one]
  apply Complex.ofReal_injective
  rw [ofReal_sum, ofReal_div, ofReal_sum, ofReal_natCast]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj, mul_sum]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  calc
    _ = ((z a : ℂ) / N) * ∑ k ∈ range N, coeff N z k * rotor N k ^ a := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    _ = _ := by rw [← synth hN z a ha, ofReal_pow]; ring

open ArithmeticFunction
noncomputable def centered (a : ℕ) : ℝ := vonMangoldt a - 1

theorem energy (hN : 2 ≤ N) :
    ∑ k ∈ range N, ‖coeff N centered k‖ ^ 2 ≤ 9 * Real.log N := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 1 / 2 ≤ Real.log N := by
    apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2) hn)
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp : ∑ a ∈ Icc 1 N, vonMangoldt a ≤ 7 * (N:ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
    rw [Chebyshev.psi, Nat.floor_natCast, ← Icc_add_one_left_eq_Ioc] at h
    apply le_trans h
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [parseval (by omega), div_le_iff₀ (by linarith : (0:ℝ) < N)]
  calc
    _ ≤ ∑ a ∈ Icc 1 N, (Real.log N * vonMangoldt a + 1) := by
      refine sum_le_sum fun a ha => ?_
      have ha' := mem_Icc.mp ha
      have hu : vonMangoldt a ≤ Real.log N := vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr ha'.1) (Nat.cast_le.mpr ha'.2))
      unfold centered
      nlinarith [mul_le_mul_of_nonneg_right hu (vonMangoldt_nonneg (n := a)), vonMangoldt_nonneg (n := a)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ Real.log N),
        mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) N)]

noncomputable def term (N k : ℕ) : ℂ :=
  coeff N centered k ^ 2 * ((N : ℂ) * rotor N k / (rotor N k - 1))

noncomputable def near (N : ℕ) : Finset ℕ :=
  (range N).filter (fun k => ‖rotor N k - 1‖ * Real.log N < 1)

noncomputable def projected (A : ℂ) : ℝ := -A.re - A.im

theorem far_bound (hN : 2 ≤ N) :
    ‖∑ k ∈ range N \ near N, term N k‖ ≤ 9 * (N:ℝ) * (Real.log N)^2 := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hl := Real.log_pos (by linarith : (1:ℝ) < N)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ k ∈ range N \ near N, (‖coeff N centered k‖ ^ 2 * ((N:ℝ) * Real.log N)) := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hk,hnk⟩ := mem_sdiff.mp hk
      have he : 1 ≤ ‖rotor N k - 1‖ * Real.log N := by
        by_contra! hb
        exact hnk (mem_filter.mpr ⟨hk, hb⟩)
      have hd : 0 < ‖rotor N k - 1‖ := by
        by_contra! hb
        linarith [mul_nonpos_of_nonpos_of_nonneg hb hl.le]
      unfold term
      rw [norm_mul, norm_pow, norm_div, norm_mul, norm_natCast, rotor_unit, mul_one]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [div_le_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) N)]
    _ ≤ _ := by
      rw [← sum_mul]
      have hs := (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := range N) (t := near N))
        (fun k _ _ => sq_nonneg ‖coeff N centered k‖)).trans (energy hN)
      convert mul_le_mul_of_nonneg_right hs (mul_nonneg (Nat.cast_nonneg N) hl.le) using 1
      ring

theorem triangle_minus_near (hN : 2 ≤ N) :
    |(∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), centered a * centered b) -
      projected (∑ k ∈ near N, term N k)| ≤ 18 * (N:ℝ) * (Real.log N)^2 := by
  have hsub : near N ⊆ range N := filter_subset _ _
  rw [quarter_triangle (by omega)]
  change |projected (∑ k ∈ range N, term N k) - projected _| ≤ _
  rw [← sum_sdiff hsub]
  let F := ∑ k ∈ range N \ near N, term N k
  have hf : ‖F‖ ≤ 9 * (N:ℝ) * (Real.log N)^2 := far_bound hN
  have he : ∀ B : ℂ, projected (F+B) - projected B = -F.re - F.im := by
    intro B; unfold projected; rw [add_re, add_im]; ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_neg]
  linarith [abs_re_le_norm F, abs_im_le_norm F]
end CenteredTriangle
#print axioms CenteredTriangle.triangle_minus_near

