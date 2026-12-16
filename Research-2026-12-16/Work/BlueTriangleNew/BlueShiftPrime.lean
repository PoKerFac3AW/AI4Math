import BlueShiftSieve
open Finset OAI OAI.Problem337 CentralSelberg Filter
namespace BlueShiftSieve
noncomputable section
set_option maxHeartbeats 1200000

def primes (N h : ℕ) := (Ico N (N+N)).filter fun x => x.Prime ∧ (x+h).Prime

lemma prime_coprime (p y : ℕ) (hp : p.Prime) (hy : y < p) :
    (primorial y).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,primorial_ne_zero y⟩
  rw [primeFactors_primorial] at hm
  exact hy.not_ge (Nat.mem_primesLE.mp hm).1

theorem prime_bound :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h →
      ((primes N h).card:ℝ)*(Real.log N)^2 ≤ 4114*(N:ℝ)*singular h := by
  have ht : ∀ᶠ N : ℕ in atTop, Real.exp 5 ≤ (N:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [scales,ht,eventually_ge_atTop 3] with N hscale hlarge hN
  intro h h0
  by_cases hh : 2 ∣ h
  · obtain ⟨y,hy,hlog,herr⟩ := hscale
    have hN0 : 0 < (N:ℝ) := by positivity
    have h5 := (Real.le_log_iff_exp_le hN0).2 hlarge
    have hyN : y < N := by
      have hsq : 25 ≤ (Real.log N)^2 := by nlinarith
      have hnon : 0 ≤ (((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4)*(Real.log N)^2 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*(y:ℝ) by positivity)
      have h2 : (y:ℝ) < N := by linarith
      exact_mod_cast h2
    have hz : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
    let D := GoldbachSelberg.denominator h (primorial y) (y^8)
    have hD : 0 < D := GoldbachSelberg.denominator_pos h _ hh (squarefree_primorial _) hz
    have hsing := singular_one_le h
    have hDen : (Real.log N)^2 ≤ 4096 * singular h * D := by
      have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log N) hlog 2
      have he := euler_mass h y hh h0
      have hc := retained h y hh hy
      change _ ≤ 2*singular h * mass h y at he
      change mass h y ≤ 2*D at hc
      nlinarith only [hsq,he,mul_le_mul_of_nonneg_left hc (a := singular h) (by linarith)]
    have hb : ((N:ℝ)/D)*(Real.log N)^2 ≤ 4096*(N:ℝ)*singular h := by
      refine (mul_le_mul_of_nonneg_left hDen (show 0 ≤ (N:ℝ)/D by positivity)).trans ?_
      exact le_of_eq (by field_simp)
    have hs : primes N h ⊆ (Ico N (N+N)).filter fun x => (primorial y).Coprime (x*(x+h)) := by
      intro x hx
      obtain ⟨hx, hp, hq⟩ := mem_filter.mp hx
      have hx' := (mem_Ico.mp hx).1
      exact mem_filter.mpr ⟨hx,(prime_coprime _ _ hp (by omega)).mul_right
        (prime_coprime _ _ hq (by omega))⟩
    have hr := rough N N h (primorial y) (y^8) hh (squarefree_primorial y) hz
    change _ ≤ (N:ℝ)/D + _ at hr
    have hp := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans hr)
      (sq_nonneg (Real.log N))
    have hs' := mul_le_mul_of_nonneg_left hsing hN0.le
    have hy' : 0 ≤ 2*(y:ℝ)*(Real.log N)^2 := by positivity
    linarith
  · have he : primes N h = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,hp,hq⟩ := mem_filter.mp hx
      have hx' := (mem_Ico.mp hx).1
      obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
      apply hh
      exact ⟨v-u, by omega⟩
    rw [he,card_empty,Nat.cast_zero,zero_mul]
    have := singular_one_le h
    exact mul_nonneg (by positivity) (by linarith)

#print axioms prime_bound
end
end BlueShiftSieve

