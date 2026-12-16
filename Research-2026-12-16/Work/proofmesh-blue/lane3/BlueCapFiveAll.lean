import Mathlib
namespace BlueOrderFive
theorem bound (a b q v k Q S : ℕ) (hq : 5 ≤ q) (ha : q < a) (hv : 0 < v)
    (hs : 0 < S) (hs' : S < 2*v) (hk : 0 < k)
    (hd : Q ∣ (a^2+a+1)*S) (hb : b < 6*Q)
    (hl : 4*a^2*(q^4*v)^7*k^5 < b^8)
    (hu : b^3 ≤ 24*(q*Q)^2*(k+1)^2) :
    a^4*q^46*v^3 < 6262062317568*(Q.gcd (a^2+a+1))^11 := by
  let G := Q.gcd (a^2+a+1)
  have hg : 0 < G := Nat.gcd_pos_of_pos_right _ (by omega)
  have hq' : 0 < q := by omega
  have h1 : Q ≤ G*(2*v) := (Nat.le_of_dvd (show 0 < G*S by positivity)
    (Nat.dvd_gcd_mul_iff_dvd_mul.mpr hd)).trans (Nat.mul_le_mul_left _ hs'.le)
  have h2 : b ≤ 12*G*v := calc
    b ≤ 6*Q := hb.le
    _ ≤ 6*(G*(2*v)) := Nat.mul_le_mul_left _ h1
    _ = _ := by ring
  have h3 : b^3 ≤ 384*q^2*G^2*v^2*k^2 := calc
    _ ≤ 24*(q*Q)^2*(k+1)^2 := hu
    _ ≤ 24*(q*(G*(2*v)))^2*(2*k)^2 := by gcongr; omega
    _ = _ := by ring
  apply (Nat.mul_lt_mul_right (show 0 < 16*q^10*v^11*k^10 by positivity)).mp
  change _ < 6262062317568*G^11 * _
  calc
    _ = (4*a^2*(q^4*v)^7*k^5)^2 := by ring
    _ < (b^8)^2 := Nat.pow_lt_pow_left hl (by decide)
    _ = (b^3)^5*b := by ring
    _ ≤ (384*q^2*G^2*v^2*k^2)^5*(12*G*v) := by gcongr
    _ = _ := by ring
theorem small : ((List.range 20).all fun q => decide (q < 5) ||
    (List.range 708).all (fun a => decide ((a^2+a+1)%q^4 ≠ 0))) = true := by
  decide +kernel
theorem force (a q v Q e : ℕ) (hp : Nat.Prime q) (hq : 5 ≤ q) (ha : q < a)
    (h3d : q^3 ∣ a^2+a+1) (hv : 0 < v) (hd : Q ∣ q^e)
    (h : a^4*q^46*v^3 < 6262062317568*(Q.gcd (a^2+a+1))^11) :
    q^5 ∣ Q.gcd (a^2+a+1) := by
  let G := Q.gcd (a^2+a+1)
  have hg : G ∣ a^2+a+1 := Nat.gcd_dvd_right _ _
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hp).mp (dvd_trans (Nat.gcd_dvd_left Q (a^2+a+1)) hd)
  change G = q^j at he
  change _ < 6262062317568*G^11 at h
  by_cases h5 : 5 ≤ j
  · rw [show Q.gcd (a^2+a+1) = q^j from he]
    exact Nat.pow_dvd_pow _ h5
  have h0 : 0 < q := by omega
  by_cases h4 : j = 4
  · rw [h4] at he
    rw [he] at hg h
    have hlo : q^2 ≤ a := by
      have hj' := Nat.le_of_dvd (by positivity) hg
      by_contra! bad
      have ht : (a+1)^2 ≤ (q^2)^2 := Nat.pow_le_pow_left bad 2
      nlinarith
    have hlim : a^4*q^2 < 6262062317568 := by
      apply (Nat.mul_lt_mul_right (show 0 < q^44 by positivity)).mp
      calc
        _ = a^4*q^46*1 := by ring
        _ ≤ a^4*q^46*v^3 := by gcongr; exact Nat.one_le_pow _ _ hv
        _ < _ := by simpa only [← pow_mul] using h
    have hqa : q < 20 := by
      by_contra! bad
      have : 20^4 * 20^6 ≤ a^4*q^2 := by
        calc
          _ = ((20:ℕ)^2)^4*20^2 := by norm_num
          _ ≤ (q^2)^4*q^2 := by gcongr
          _ ≤ _ := by gcongr
      omega
    have haa : a < 708 := by
      by_contra! bad
      have : 708^4 * 5^2 ≤ a^4*q^2 := by gcongr
      omega
    have hu := List.all_eq_true.mp small q (List.mem_range.mpr hqa)
    simp [Nat.not_lt.mpr hq] at hu
    exact False.elim ((hu a haa) (Nat.mod_eq_zero_of_dvd hg))
  have h3 : G ≤ q^3 := he.le.trans (Nat.pow_le_pow_right h0 (by omega))
  have h6 : 7 ≤ q := by
    by_contra! hh
    interval_cases q
    · have he5 := dvd_trans (Nat.pow_dvd_pow 5 (show 1 ≤ 3 by decide)) h3d
      rw [pow_one] at he5
      have hh5 := Nat.mod_eq_zero_of_dvd he5
      rw [Nat.add_mod, Nat.add_mod (a^2) a 5, Nat.pow_mod a 2 5] at hh5
      have hu5 := Nat.mod_lt a (show 0<5 by decide)
      interval_cases a % 5 <;> norm_num at hh5
    · exact absurd hp (by decide)
  apply False.elim
  have hl : 6262062317568 * G^11 ≤ a^4*q^46*v^3 := by
    calc
      _ ≤ 6262062317568 * (q^3)^11 := by gcongr
      _ ≤ (7^4*7^13) * (q^3)^11 := by gcongr; norm_num
      _ ≤ (a^4*q^13) * (q^3)^11 := by gcongr; omega
      _ = a^4*q^46*1 := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ hv
  exact (not_lt.mpr hl) h
end BlueOrderFive

theorem blue34_fifth_barrier : ∀ a b q v e k Q S : ℕ, Nat.Prime q → 5 ≤ q → q < a → 0 < v → 0 < S → S < 2*v → 0 < k → Q ∣ (a^2+a+1)*S → Q ∣ q^e → b < 6*Q → 4*a^2*(q^4*v)^7*k^5 < b^8 → b^3 ≤ 24*(q*Q)^2*(k+1)^2 → q^3 ∣ a^2+a+1 → q^5 ∣ Q.gcd (a^2+a+1) ∧ a^4*q^46*v^3 < 6262062317568*(Q.gcd (a^2+a+1))^11 := by
  intro a b q v e k Q S hp hq ha hv hs hs1 hk hd hqe hb hl hu hc
  have h := BlueOrderFive.bound a b q v k Q S hq ha hv hs hs1 hk hd hb hl hu
  exact ⟨BlueOrderFive.force a q v Q e hp hq ha hc hv hqe h,h⟩
#print axioms blue34_fifth_barrier
theorem glueBlue34 (blue34_high_shift : (∀ n a b c q v e k R Q Y J : ℕ, Odd n → n.Perfect → n = a^2*b^2*c*v*q^e → a ∈ n.primeFactors → b ∈ n.primeFactors → c ∈ n.primeFactors → (∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a) → n.factorization a = 2 → n.factorization b = 2 → n.factorization c = 1 → (∀ p ∈ n.primeFactors, p ≠ c → Even (n.factorization p) ∧ 2 ≤ n.factorization p) → ((n / (a^2*b^2*c)).primeFactors.filter (fun p => 6 ≤ (n / (a^2*b^2*c)).factorization p)).card = 1 → q.Prime → 5 ≤ q → q < a → a < b → b < c → a ≤ q^4*v → n.factorization q = e → 6 ≤ e → Even e → 0 < v → let S := ∑ d ∈ v.divisors, d; let P := (a^2+a+1)*S; let U := 2*a^2*v; 0 < S → S < 2*v → 2*a*(q^4*v) < c → q^5 ∣ (a^2+a+1)*(b^2+b+1)*(c+1) → 0 < k → k ≤ b+1 → c*k = b^2+b+1 → 0 < R → (∑ i ∈ Finset.range (e+1), q^i) = b^2*R → (q-1)*(b^2*R)+1 = q^(e+1) → q^(e+1) < (b^2)^3 → orderOf (q : ZMod (b^2)) = e+1 → e+1 ∣ b-1 → P*(b^2+b+1+k)*R = U*q^e → Q ∣ P → Q ∣ q^e → Y ∣ U → P*Y = U*Q → q-2 ≤ J → J+q*Q = (q-1)*Y → J*b^2*R+Y = q*Q*(b+1+k)*R → b < 6*Q → 4*a^2*(q^4*v)^7*k^5 < b^8 → q^16*a^2*k^5 < v*(Q.gcd (a^2+a+1))^8 → b^3 ≤ 24*(q*Q)^2*(k+1)^2 → 2*q^2*v < Q → a ∣ Y → (q^5 ∣ Q.gcd (a^2+a+1) ∧ a^4*q^46*v^3 < 6262062317568*(Q.gcd (a^2+a+1))^11) → ∀ T : ℕ, Y = R*T → 0 < T → T ∣ b^2+b+1+k → J*b^2+T = q*Q*(b+(k+1)) → ¬ a ∣ R → a ∣ T → R ∣ 2*v → (a ∣ k ∨ a ∣ c+1) → c^5 < 2^7*a^2*b^2*(q^4*v)^7)) : (∀ n a b c q v e k R Q Y J : ℕ, Odd n → n.Perfect → n = a^2*b^2*c*v*q^e → a ∈ n.primeFactors → b ∈ n.primeFactors → c ∈ n.primeFactors → (∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a) → n.factorization a = 2 → n.factorization b = 2 → n.factorization c = 1 → (∀ p ∈ n.primeFactors, p ≠ c → Even (n.factorization p) ∧ 2 ≤ n.factorization p) → ((n / (a^2*b^2*c)).primeFactors.filter (fun p => 6 ≤ (n / (a^2*b^2*c)).factorization p)).card = 1 → q.Prime → 5 ≤ q → q < a → a < b → b < c → a ≤ q^4*v → n.factorization q = e → 6 ≤ e → Even e → 0 < v → let S := ∑ d ∈ v.divisors, d; let P := (a^2+a+1)*S; let U := 2*a^2*v; 0 < S → S < 2*v → 2*a*(q^4*v) < c → q^5 ∣ (a^2+a+1)*(b^2+b+1)*(c+1) → 0 < k → k ≤ b+1 → c*k = b^2+b+1 → 0 < R → (∑ i ∈ Finset.range (e+1), q^i) = b^2*R → (q-1)*(b^2*R)+1 = q^(e+1) → q^(e+1) < (b^2)^3 → orderOf (q : ZMod (b^2)) = e+1 → e+1 ∣ b-1 → P*(b^2+b+1+k)*R = U*q^e → Q ∣ P → Q ∣ q^e → Y ∣ U → P*Y = U*Q → q-2 ≤ J → J+q*Q = (q-1)*Y → J*b^2*R+Y = q*Q*(b+1+k)*R → b < 6*Q → 4*a^2*(q^4*v)^7*k^5 < b^8 → q^16*a^2*k^5 < v*(Q.gcd (a^2+a+1))^8 → b^3 ≤ 24*(q*Q)^2*(k+1)^2 → 2*q^2*v < Q → a ∣ Y → q^3 ∣ a^2+a+1 → ∀ T : ℕ, Y = R*T → 0 < T → T ∣ b^2+b+1+k → J*b^2+T = q*Q*(b+(k+1)) → ¬ a ∣ R → a ∣ T → R ∣ 2*v → (a ∣ k ∨ a ∣ c+1) → c^5 < 2^7*a^2*b^2*(q^4*v)^7) := by
  dsimp only
  intro n a b c q v e k R Q Y J h0 h1 h2 h3 h4 h5 h6 h9 h10 h11 h12 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52
  have H := blue34_fifth_barrier a b q v e k Q (∑ d ∈ v.divisors, d) h15 h16 h17 h24 h25 h26 h29 h39 h40 h46 h47 h49 h52
  exact blue34_high_shift n a b c q v e k R Q Y J h0 h1 h2 h3 h4 h5 h6 h9 h10 h11 h12 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 H
#print axioms glueBlue34

