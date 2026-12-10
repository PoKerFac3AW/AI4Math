import RoughFifthSwitchCore
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset
open Filter

namespace RoughFifthSwitch

def primeIndicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

noncomputable def normalizedMangoldt (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)

private theorem normalized_bounds (n : ℕ) :
    0 ≤ normalizedMangoldt n ∧ normalizedMangoldt n ≤ 1 := by
  by_cases hn : 1 < n
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    exact ⟨div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog.le,
      (div_le_one hlog).mpr ArithmeticFunction.vonMangoldt_le_log⟩
  · have he : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun hp => hn hp.one_lt)
    simp [normalizedMangoldt, he]

private theorem normalized_on_prime {p : ℕ} (hp : p.Prime) : normalizedMangoldt p = 1 := by
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  simp [normalizedMangoldt, ArithmeticFunction.vonMangoldt_apply_prime hp, hlog.ne']

theorem normalized_error (n : ℕ) :
    0 ≤ normalizedMangoldt n - primeIndicator n ∧
      normalizedMangoldt n - primeIndicator n ≤
        if IsPrimePow n ∧ ¬n.Prime then 1 else 0 := by
  by_cases hp : n.Prime
  · simp [primeIndicator, hp, normalized_on_prime hp]
  · by_cases hpow : IsPrimePow n
    · simpa [primeIndicator, hp, hpow] using normalized_bounds n
    · simp [primeIndicator, hp, hpow, normalizedMangoldt,
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]

noncomputable def higherPrimePowers (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun n => IsPrimePow n ∧ ¬n.Prime

/-- Counting all higher prime powers with the same base twice can only
increase the upper bound. -/
theorem higherPrimePowers_card_le (N : ℕ) :
    (higherPrimePowers N).card ≤ N.sqrt * Nat.log 2 N := by
  classical
  let B := (Icc 2 N.sqrt).product (Icc 2 (Nat.log 2 N))
  have hs : higherPrimePowers N ⊆ B.image (fun t => t.1 ^ t.2) := by
    intro n hn
    obtain ⟨hle, hpow, hnprime⟩ := mem_filter.mp hn
    have hle' : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hle)
    obtain ⟨k, hk, hkpos, p, _, rfl, hp⟩ := (isPrimePow_nat_iff_bounded_log n).mp hpow
    have hk' : 2 ≤ k := by
      by_contra! he
      have hk1 : k = 1 := by omega
      exact hnprime (by simpa [hk1] using hp)
    have hps : p ≤ N.sqrt := Nat.le_sqrt'.mpr
      ((Nat.pow_le_pow_right hp.pos hk').trans hle')
    have hkN : k ≤ Nat.log 2 N := hk.trans (Nat.log_mono_right hle')
    exact mem_image.mpr ⟨(p,k), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.two_le, hps⟩, mem_Icc.mpr ⟨hk', hkN⟩⟩, rfl⟩
  calc
    (higherPrimePowers N).card ≤ (B.image (fun t => t.1 ^ t.2)).card := card_le_card hs
    _ ≤ B.card := card_image_le
    _ ≤ N.sqrt * Nat.log 2 N := by
      have hs' : (Icc 2 N.sqrt).card ≤ N.sqrt := by rw [Nat.card_Icc]; omega
      have hk' : (Icc 2 (Nat.log 2 N)).card ≤ Nat.log 2 N := by rw [Nat.card_Icc]; omega
      change (Icc 2 N.sqrt ×ˢ Icc 2 (Nat.log 2 N)).card ≤ _
      rw [card_product]
      exact Nat.mul_le_mul hs' hk'

private theorem sum_normalized_error {α : Type*} (S : Finset α) (f : α → ℕ) (N : ℕ)
    (hinj : Set.InjOn f S) (hN : ∀ x ∈ S, f x ≤ N) :
    0 ≤ ∑ x ∈ S, (normalizedMangoldt (f x) - primeIndicator (f x)) ∧
      ∑ x ∈ S, (normalizedMangoldt (f x) - primeIndicator (f x)) ≤
        (N.sqrt * Nat.log 2 N : ℕ) := by
  classical
  let T := S.filter fun x => IsPrimePow (f x) ∧ ¬(f x).Prime
  have himg : T.image f ⊆ higherPrimePowers N := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    obtain ⟨hxS, hxP⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hN x hxS)), hxP⟩
  have hcard : T.card ≤ N.sqrt * Nat.log 2 N := by
    rw [← card_image_of_injOn (hinj.mono (filter_subset _ _))]
    exact (card_le_card himg).trans (higherPrimePowers_card_le N)
  refine ⟨sum_nonneg (fun x _ => (normalized_error (f x)).1), ?_⟩
  calc ∑ x ∈ S, (normalizedMangoldt (f x) - primeIndicator (f x))
      ≤ ∑ x ∈ S, if IsPrimePow (f x) ∧ ¬(f x).Prime then (1 : ℝ) else 0 :=
        sum_le_sum (fun x _ => (normalized_error (f x)).2)
    _ = (T.card : ℝ) := by rw [← sum_filter]; simp [T]
    _ ≤ _ := by exact_mod_cast hcard

/-- Replacing the reflected prime indicator by the normalized von Mangoldt
weight incurs at most one higher-power error per reflected integer. -/
theorem reflected_mangoldt_error (N : ℕ) (cut : ℕ → ℕ → Prop) :
    let B := switchBox N cut
    0 ≤ ∑ t ∈ B, (normalizedMangoldt (reflected N t) - primeIndicator (reflected N t)) ∧
      ∑ t ∈ B, (normalizedMangoldt (reflected N t) - primeIndicator (reflected N t)) ≤
        (N.sqrt * Nat.log 2 N : ℕ) := by
  classical
  apply sum_normalized_error _ _ N ?_ (fun _ _ => Nat.sub_le ..)
  have hbox (t : Triple) (ht : t ∈ switchBox N cut) :
      OrderedPrimes t ∧ 3*product t < 2*N := by
    obtain ⟨hpr, huv, hvw, _, _, _, hhi⟩ := mem_filter.mp ht
    obtain ⟨hu, hvw'⟩ := mem_product.mp hpr
    obtain ⟨hv, hw⟩ := mem_product.mp hvw'
    exact ⟨⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2, (mem_filter.mp hw).2, huv, hvw⟩,
      by simpa only [product, mul_assoc] using hhi⟩
  intro t ht s hs he
  obtain ⟨hot, hwt⟩ := hbox t ht
  obtain ⟨hos, hws⟩ := hbox s hs
  apply product_injOn hot hos
  change N - product t = N - product s at he
  omega

#print axioms higherPrimePowers_card_le
#print axioms reflected_mangoldt_error

private theorem pair_data {N : ℕ} {cut : ℕ → ℕ → Prop} {u v : ℕ}
    (h : (u,v) ∈ switchPairs N cut) :
    u.Prime ∧ v.Prime ∧ u < v ∧ cut u (u*v) := by
  classical
  obtain ⟨hp, huv, hcut, _⟩ := mem_filter.mp h
  obtain ⟨hu, hv⟩ := mem_product.mp hp
  exact ⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2, huv, hcut⟩

theorem switchPairs_card_le (N : ℕ) (cut : ℕ → ℕ → Prop)
    (hcut : ∀ u a : ℕ, cut u a → a^2 ≤ N) :
    (switchPairs N cut).card ≤ N.sqrt := by
  classical
  let f := fun uv : ℕ × ℕ => uv.1*uv.2
  have hinj : Set.InjOn f (switchPairs N cut) := by
    rintro ⟨u,v⟩ h ⟨u',v'⟩ h' he
    change (u,v) ∈ switchPairs N cut at h
    change (u',v') ∈ switchPairs N cut at h'
    obtain ⟨hu, hv, huv, _⟩ := pair_data h
    obtain ⟨hu', hv', huv', _⟩ := pair_data h'
    have hm := congrArg Nat.minFac he
    change (u*v).minFac = (u'*v').minFac at hm
    rw [minFac_mul_of_primes hu hv huv, minFac_mul_of_primes hu' hv' huv'] at hm
    subst u'
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hu.pos he)
  have hs : (switchPairs N cut).image f ⊆ Icc 1 N.sqrt := by
    intro a ha
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := mem_image.mp ha
    obtain ⟨hu, hv, _, hc⟩ := pair_data huv
    exact mem_Icc.mpr ⟨Nat.mul_pos hu.pos hv.pos, Nat.le_sqrt'.mpr (hcut _ _ hc)⟩
  rw [← card_image_of_injOn hinj]
  exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)

def rowIntegers (N a : ℕ) : Finset ℕ :=
  Icc (N/(3*a)+1) ((2*N-1)/(3*a))

def thirdFactorBound (N : ℕ) : ℕ := (Nat.nthRoot 5 N + 1)^3

theorem rowIntegers_thirdFactorBound {N u v w : ℕ}
    (huv : u ≤ v) (hrough : N < u^5) (hrow : w ∈ rowIntegers N (u*v)) :
    w ≤ thirdFactorBound N := by
  have h0 : 0 < u := by by_contra! h; interval_cases u; simp at hrough
  have hd : 0 < 3*(u*v) := Nat.mul_pos (by decide) (Nat.mul_pos h0 (h0.trans_le huv))
  have hw := (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hrow).2
  rw [Nat.mul_comm w] at hw
  let k := Nat.nthRoot 5 N + 1
  have hku : k ≤ u := Nat.succ_le_of_lt ((Nat.nthRoot_lt_iff (by decide : 5 ≠ 0)).mpr hrough)
  have hN : N < k^5 := Nat.lt_pow_nthRoot_add_one (by decide : 5 ≠ 0) N
  have ha : k^2 ≤ u*v := by rw [pow_two]; exact Nat.mul_le_mul hku (hku.trans huv)
  change w ≤ k^3
  by_contra! h
  have hlower : 3*k^5 ≤ 3*(u*v)*w := by
    calc
      3*k^5 = (3*k^2)*k^3 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 3 ha) h.le
  omega

noncomputable def weightedBox (N : ℕ) (cut : ℕ → ℕ → Prop) : ℝ :=
  ∑ uv ∈ switchPairs N cut, ∑ w ∈ rowIntegers N (uv.1*uv.2),
    normalizedMangoldt w * normalizedMangoldt (N-uv.1*uv.2*w)

private theorem sum_integer_rows_with_prime_indicator (N : ℕ) (cut : ℕ → ℕ → Prop)
    (hN : 32 ≤ N) (hcut : ∀ u a : ℕ, cut u a → N < u^5 ∧ a^2 ≤ N)
    (F : ℕ → ℝ) :
    (∑ t ∈ switchBox N cut, F (reflected N t)) =
      ∑ uv ∈ switchPairs N cut, ∑ w ∈ rowIntegers N (uv.1*uv.2),
        primeIndicator w * F (N-uv.1*uv.2*w) := by
  classical
  rw [sum_switchBox_eq_rows N cut hN hcut]
  refine sum_congr rfl (fun uv _ => ?_)
  change (∑ w ∈ (rowIntegers N (uv.1*uv.2)).filter Nat.Prime, F (N-uv.1*uv.2*w)) = _
  rw [sum_filter]
  exact sum_congr rfl (fun w _ => by by_cases hp : w.Prime <;> simp [primeIndicator, hp])

/-- Replacing both prime indicators incurs a nonnegative and explicit
higher-prime-power error on the full switching box. -/
theorem weightedBox_error (N : ℕ) (cut : ℕ → ℕ → Prop)
    (hN : 32 ≤ N) (hcut : ∀ u a : ℕ, cut u a → N < u^5 ∧ a^2 ≤ N) :
    let err := weightedBox N cut - ∑ t ∈ switchBox N cut, primeIndicator (reflected N t)
    let W := thirdFactorBound N
    0 ≤ err ∧ err ≤ (N.sqrt * (Nat.log 2 N + W.sqrt * Nat.log 2 W) : ℕ) := by
  classical
  let B := switchBox N cut
  let W := thirdFactorBound N
  let E := fun n : ℕ => normalizedMangoldt n - primeIndicator n
  let R := fun uv : ℕ × ℕ => ∑ w ∈ rowIntegers N (uv.1*uv.2),
    E w * normalizedMangoldt (N-uv.1*uv.2*w)
  have hsplit : weightedBox N cut - (∑ t ∈ B, primeIndicator (reflected N t)) =
      (∑ uv ∈ switchPairs N cut, R uv) + ∑ t ∈ B, E (reflected N t) := by
    calc
      weightedBox N cut - (∑ t ∈ B, primeIndicator (reflected N t)) =
        (weightedBox N cut - ∑ t ∈ B, normalizedMangoldt (reflected N t)) +
          ∑ t ∈ B, E (reflected N t) := by
            dsimp only [E]
            rw [sum_sub_distrib]
            ring
      _ = _ := by
        congr 1
        rw [sum_integer_rows_with_prime_indicator N cut hN hcut]
        unfold weightedBox
        rw [← sum_sub_distrib]
        refine sum_congr rfl (fun uv _ => ?_)
        rw [← sum_sub_distrib]
        exact sum_congr rfl (fun w _ => by dsimp only [E]; ring)
  have hR (uv : ℕ × ℕ) (huv : uv ∈ switchPairs N cut) :
      0 ≤ R uv ∧ R uv ≤ (W.sqrt * Nat.log 2 W : ℕ) := by
    obtain ⟨u,v⟩ := uv
    obtain ⟨_, _, hlt, hc⟩ := pair_data huv
    have hW (w : ℕ) (hw : w ∈ rowIntegers N (u*v)) : w ≤ W :=
      rowIntegers_thirdFactorBound hlt.le (hcut _ _ hc).1 hw
    refine ⟨sum_nonneg (fun w _ => mul_nonneg (normalized_error w).1 (normalized_bounds _).1), ?_⟩
    have hsum := (sum_normalized_error (rowIntegers N (u*v)) id W
      (fun _ _ _ _ h => h) hW).2
    exact (sum_le_sum (fun w _ =>
      mul_le_of_le_one_right (normalized_error w).1 (normalized_bounds _).2)).trans hsum
  have hprim := reflected_mangoldt_error N cut
  change 0 ≤ weightedBox N cut - (∑ t ∈ B, primeIndicator (reflected N t)) ∧ _
  rw [hsplit]
  refine ⟨add_nonneg (sum_nonneg (fun uv huv => (hR uv huv).1)) hprim.1, ?_⟩
  have hb : (switchPairs N cut).card ≤ N.sqrt :=
    switchPairs_card_le N cut (fun u a h => (hcut u a h).2)
  have hRsum : (∑ uv ∈ switchPairs N cut, R uv) ≤
      ((switchPairs N cut).card * (W.sqrt * Nat.log 2 W) : ℕ) := by
    calc
      _ ≤ ∑ _uv ∈ switchPairs N cut, ((W.sqrt * Nat.log 2 W : ℕ) : ℝ) :=
        sum_le_sum (fun uv huv => (hR uv huv).2)
      _ = _ := by simp
  refine (add_le_add hRsum hprim.2).trans ?_
  push_cast
  have hmul : ((switchPairs N cut).card : ℝ) * ((W.sqrt : ℝ) * (Nat.log 2 W : ℕ)) ≤
      (N.sqrt : ℝ) * ((W.sqrt : ℝ) * (Nat.log 2 W : ℕ)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
  linarith only [hmul]

#print axioms switchPairs_card_le
#print axioms rowIntegers_thirdFactorBound
#print axioms weightedBox_error

private theorem natLog_le_realLog {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hl

private theorem cast_sqrt_le_rpow (N : ℕ) : (N.sqrt : ℝ) ≤ (N : ℝ)^(1/2 : ℝ) := by
  have hh : (N.sqrt : ℝ)^2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
  have hr : ((N : ℝ)^(1/2 : ℝ))^2 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    (hh.trans_eq hr.symm)

private theorem thirdFactorBound_real {N : ℕ} (hN : 1 ≤ N) :
    (thirdFactorBound N : ℝ) ≤ 8*(N : ℝ)^(3/5 : ℝ) := by
  let x := (N : ℝ)
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hr : ((Nat.nthRoot 5 N : ℕ) : ℝ)^5 ≤ x := by
    dsimp [x]
    exact_mod_cast (Nat.pow_nthRoot_le_iff (n := 5) (a := N)).mpr (Or.inl (by decide))
  have hroot := Real.rpow_le_rpow (by positivity) hr (by norm_num : 0 ≤ (1/5 : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hroot
  norm_num at hroot
  have hk : (Nat.nthRoot 5 N : ℝ) + 1 ≤ 2*x^(1/5 : ℝ) := by
    linarith only [hroot, Real.one_le_rpow hx (by norm_num : 0 ≤ (1/5 : ℝ))]
  unfold thirdFactorBound
  push_cast
  calc
    ((Nat.nthRoot 5 N : ℝ) + 1)^3 ≤ (2*x^(1/5 : ℝ))^3 :=
      pow_le_pow_left₀ (by positivity) hk _
    _ = 8*x^(3/5 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (x^(1/5 : ℝ)) 3, ← Real.rpow_mul (by positivity)]
      norm_num

/-- Both higher-prime-power errors are of strictly smaller order than the
scale of the two switching problems. -/
theorem weightedBox_budget_le (N : ℕ) (hN : 2 ≤ N) :
    (N.sqrt * (Nat.log 2 N + (thirdFactorBound N).sqrt * Nat.log 2 (thirdFactorBound N)) : ℕ)
      ≤ (13 / Real.log 2) * (N : ℝ) ^ (4/5 : ℝ) * Real.log (N : ℝ) := by
  let x := (N : ℝ)
  let W := thirdFactorBound N
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hW : (W : ℝ) ≤ 8*x^(3/5 : ℝ) := thirdFactorBound_real (by omega)
  have hW0 : 0 < W := by unfold W thirdFactorBound; positivity
  have hWs : (W.sqrt : ℝ) ≤ 3*x^(3/10 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    have hs : (W.sqrt : ℝ)^2 ≤ W := by exact_mod_cast Nat.sqrt_le' W
    apply hs.trans (hW.trans ?_)
    rw [mul_pow, ← Real.rpow_natCast (x^(3/10 : ℝ)) 2, ← Real.rpow_mul hx0.le]
    norm_num
    gcongr
    norm_num
  have hlogW : Real.log (W : ℝ) ≤ 4*Real.log x := by
    have hW8 : (W : ℝ) ≤ 8*x := by
      calc
        _ ≤ 8*x^(3/5 : ℝ) := hW
        _ ≤ 8*x^ (1 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
        _ = _ := by simp
    have hh := Real.log_le_log (by exact_mod_cast hW0) hW8
    rw [Real.log_mul (by norm_num) hx0.ne', show (8 : ℝ) = 2^3 by norm_num, Real.log_pow] at hh
    norm_num at hh
    linarith only [hh, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx]
  have hzN := natLog_le_realLog (show 0 < N by omega)
  have hzW := (natLog_le_realLog hW0).trans (div_le_div_of_nonneg_right hlogW hln2.le)
  have hm : (W.sqrt : ℝ)*(Nat.log 2 W : ℝ) ≤
      (3*x^(3/10 : ℝ)) * (4*Real.log x / Real.log 2) :=
    mul_le_mul hWs hzW (by positivity) (by positivity)
  have hpow : 1 ≤ x^(3/10 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hA : (Nat.log 2 N : ℝ) + (W.sqrt : ℝ)*(Nat.log 2 W : ℝ) ≤
      13*x^(3/10 : ℝ)*(Real.log x/Real.log 2) := by
    have hh := mul_le_mul_of_nonneg_right hpow (div_nonneg hlx hln2.le)
    calc
      _ ≤ Real.log x/Real.log 2 + (3*x^(3/10 : ℝ))*(4*Real.log x/Real.log 2) :=
        add_le_add hzN hm
      _ ≤ x^(3/10 : ℝ)*(Real.log x/Real.log 2) +
          (3*x^(3/10 : ℝ))*(4*Real.log x/Real.log 2) :=
        add_le_add (by simpa only [one_mul] using hh) le_rfl
      _ = _ := by ring
  change ((N.sqrt * (Nat.log 2 N + W.sqrt * Nat.log 2 W) : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ ≤ x^(1/2 : ℝ) * (13*x^(3/10 : ℝ)*(Real.log x/Real.log 2)) :=
      mul_le_mul (cast_sqrt_le_rpow N) hA (by positivity) (by positivity)
    _ = _ := by
      rw [show (4/5 : ℝ) = 1/2+3/10 by norm_num, Real.rpow_add hx0]
      ring

#print axioms weightedBox_budget_le

theorem weightedBox_budget_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ((N.sqrt * (Nat.log 2 N + (thirdFactorBound N).sqrt *
        Nat.log 2 (thirdFactorBound N)) : ℕ) : ℝ) ≤
        ε * (N : ℝ) / (Real.log (N : ℝ))^2 := by
  let C := (13 : ℝ) / Real.log 2
  have hC : 0 < C := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/15 : ℝ))).pow
    (by decide : 0 < 3)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually (hsmall.bound (div_pos hε hC)),
    eventually_ge_atTop (2 : ℕ)] with N hn hN
  let x := (N : ℝ)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  change ‖Real.log x ^ 3‖ ≤ (ε/C)*‖(x^(1/15 : ℝ))^3‖ at hn
  rw [Real.norm_of_nonneg (pow_nonneg hlx.le _),
    Real.norm_of_nonneg (by positivity : 0 ≤ (x^(1/15 : ℝ))^3),
    ← Real.rpow_natCast (x^(1/15 : ℝ)) 3, ← Real.rpow_mul hx0.le] at hn
  norm_num at hn
  have hpow : x^(4/5 : ℝ)*x^(1/5 : ℝ) = x := by
    rw [← Real.rpow_add hx0]
    norm_num
  apply (weightedBox_budget_le N hN).trans
  apply (le_div_iff₀ (sq_pos_of_pos hlx)).mpr
  change (C*x^(4/5 : ℝ)*Real.log x)*(Real.log x)^2 ≤ ε*x
  calc
    _ = (C*x^(4/5 : ℝ))*(Real.log x)^3 := by ring
    _ ≤ (C*x^(4/5 : ℝ))*(ε/C*x^(1/5 : ℝ)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = ε*(x^(4/5 : ℝ)*x^(1/5 : ℝ)) := by field_simp [hC.ne']
    _ = _ := by rw [hpow]

#print axioms weightedBox_budget_eventually_le

/-- On the rough-window mass scale, the signed upper bound is equivalent
to the one with both prime indicators replaced by normalized Mangoldt
weights. The main term in the two inequalities is identical. -/
theorem signed_upper_iff_weighted (cut : ℕ → ℕ → ℕ → Prop) (main mass : ℕ → ℝ)
    (hcut : ∀ N u a : ℕ, 32 ≤ N → cut N u a → N < u^5 ∧ a^2 ≤ N)
    (hmass : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      Even N → c*(N : ℝ) ≤ mass N*(Real.log (N : ℝ))^2) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (cut N), primeIndicator (reflected N t)) - main N ≤ ε*mass N) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      weightedBox N (cut N) - main N ≤ ε*mass N) := by
  constructor
  · intro h ε hε
    obtain ⟨c, hc, hmass'⟩ := hmass
    have hhalf : 0 < ε/2 := by linarith
    have hb := weightedBox_budget_eventually_le ((ε/2)*c) (mul_pos hhalf hc)
    filter_upwards [h (ε/2) hhalf, hmass', hb, eventually_ge_atTop (32 : ℕ)]
      with N hactual hm hbudget hN heven
    have hcost := (weightedBox_error N (cut N) hN (fun u a => hcut N u a hN)).2
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hscaled : ((ε/2)*c)*(N : ℝ)/(Real.log (N : ℝ))^2 ≤ (ε/2)*mass N := by
      apply (div_le_iff₀ (sq_pos_of_pos hlog)).mpr
      calc
        _ = (ε/2)*(c*(N : ℝ)) := by ring
        _ ≤ (ε/2)*(mass N*(Real.log (N : ℝ))^2) :=
          mul_le_mul_of_nonneg_left (hm heven) hhalf.le
        _ = _ := by ring
    have he := (hcost.trans hbudget).trans hscaled
    linarith only [hactual heven, he]
  · intro h ε hε
    filter_upwards [h ε hε, eventually_ge_atTop (32 : ℕ)] with N hbound hN heven
    have hp := (weightedBox_error N (cut N) hN (fun u a => hcut N u a hN)).1
    linarith only [hp, hbound heven]

theorem red_signed_upper_iff_weighted (main mass : ℕ → ℝ)
    (hmass : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      Even N → c*(N : ℝ) ≤ mass N*(Real.log (N : ℝ))^2) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (redCut N), primeIndicator (reflected N t)) - main N ≤ ε*mass N) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      weightedBox N (redCut N) - main N ≤ ε*mass N) :=
  signed_upper_iff_weighted redCut main mass
    (fun _ _ _ hN h => ⟨rough_red_cutoff (by omega) h.1, h.2.2.2⟩) hmass

theorem blue_signed_upper_iff_weighted (main mass : ℕ → ℝ)
    (hmass : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      Even N → c*(N : ℝ) ≤ mass N*(Real.log (N : ℝ))^2) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) - main N ≤ ε*mass N) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      weightedBox N (blueCut N) - main N ≤ ε*mass N) :=
  signed_upper_iff_weighted blueCut main mass
    (fun _ _ _ hN h => ⟨h.1, blueCut_square (by omega) h⟩) hmass

#print axioms red_signed_upper_iff_weighted
#print axioms blue_signed_upper_iff_weighted

end RoughFifthSwitch
