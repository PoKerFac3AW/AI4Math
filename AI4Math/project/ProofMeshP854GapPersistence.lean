import Mathlib

namespace PM854

private theorem pm854_crt_prescribe (P : Finset ℕ) (r : ℕ → ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    ∃ x : ℕ, ∀ p ∈ P, x ≡ r p [MOD p] := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p P hpP ih =>
    have hp := hP p (Finset.mem_insert_self _ _)
    have hP' (q : ℕ) (hq : q ∈ P) := hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨x, hx⟩ := ih hP'
    have hcop : p.Coprime (∏ q ∈ P, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      rw [hp.coprime_iff_not_dvd]
      intro hd
      have he : p = q := (Nat.prime_dvd_prime_iff_eq hp (hP' q hq)).mp hd
      exact hpP (he ▸ hq)
    let y := Nat.chineseRemainder hcop (r p) x
    refine ⟨y.val, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact y.property.1
    · have hd : q ∣ ∏ q ∈ P, q := Finset.dvd_prod_of_mem (fun q : ℕ => q) hq
      exact (y.property.2.of_dvd hd).trans (hx q hq)

private theorem pm854_safe_endpoints (p g : ℕ) (hp : Nat.Prime p) (hg : Even g) :
    ∃ r : ℕ, ¬p ∣ r ∧ ¬p ∣ r + g := by
  by_cases h : p ∣ 1 + g
  · have hne : p ≠ 2 := by
      intro he
      subst p
      obtain ⟨k, hk⟩ := hg
      omega
    have hlt : 2 < p := lt_of_le_of_ne hp.two_le hne.symm
    refine ⟨2, Nat.not_dvd_of_pos_of_lt (by decide) hlt, ?_⟩
    intro h2
    have hd := Nat.dvd_sub h2 h
    have he : 2 + g - (1 + g) = 1 := by omega
    rw [he] at hd
    exact hp.not_dvd_one hd
  · exact ⟨1, hp.not_dvd_one, h⟩

private theorem pm854_no_wrap (m a g : ℕ) (hm : 1 < m) (ha : a < m) (hg : 2 < g)
    (hgap : ∀ i : ℕ, 0 < i → i < g → ¬m.Coprime (a + i)) :
    a + g < m := by
  have hprev : m.Coprime (m - 1) := by
    apply Nat.coprime_of_dvd'
    intro p hp hd he
    have h := Nat.dvd_sub hd he
    simpa [show m - (m - 1) = 1 by omega] using h
  have hnext : m.Coprime (m + 1) := by
    apply Nat.coprime_of_dvd'
    intro p hp hd he
    simpa using Nat.dvd_sub he hd
  by_contra! hbad
  by_cases h : a = m - 1
  · have he : a + 2 = m + 1 := by omega
    exact hgap 2 (by decide) hg (by rwa [he])
  · have hi : 0 < m - 1 - a := by omega
    have hj : m - 1 - a < g := by omega
    have he : a + (m - 1 - a) = m - 1 := by omega
    exact hgap _ hi hj (by rwa [he])

private theorem pm854_cover_gap_in_window (P : Finset ℕ) (x g : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hg : Even g) (hg₂ : 2 < g)
    (hcover : ∀ i : ℕ, 0 < i → i < g →
      ∃ p ∈ P, p ∣ x + i ∧ ¬p ∣ x ∧ ¬p ∣ x + g) :
    let m := ∏ p ∈ P, p
    1 < m → ∃ a < m, a + g < m ∧ m.Coprime a ∧ m.Coprime (a + g) ∧
      ∀ i : ℕ, 0 < i → i < g → ¬m.Coprime (a + i) := by
  classical
  intro m hm
  have hgood (p : ℕ) (hp : p ∈ P) :
      ∃ v : ℕ, (¬p ∣ v) ∧ (¬p ∣ v + g) ∧ ((¬p ∣ x) ∧ (¬p ∣ x + g) → v = x) := by
    by_cases h : (¬p ∣ x) ∧ (¬p ∣ x + g)
    · exact ⟨x, h.1, h.2, fun _ => rfl⟩
    · obtain ⟨v, hv, hv'⟩ := pm854_safe_endpoints p g (hP p hp) hg
      exact ⟨v, hv, hv', fun hx => False.elim (h hx)⟩
  let r (p : ℕ) := if hp : p ∈ P then (hgood p hp).choose else 0
  have hr (p : ℕ) (hp : p ∈ P) :
      (¬p ∣ r p) ∧ (¬p ∣ r p + g) ∧ ((¬p ∣ x) ∧ (¬p ∣ x + g) → r p = x) := by
    dsimp only [r]
    rw [dite_eq_left hp]
    exact (hgood p hp).choose_spec
  obtain ⟨y, hy⟩ := pm854_crt_prescribe P r hP
  let a := y % m
  have ha : a < m := Nat.mod_lt _ (by omega)
  have ham (p : ℕ) (hp : p ∈ P) : a ≡ r p [MOD p] := by
    have hd : p ∣ m := Finset.dvd_prod_of_mem (fun p : ℕ => p) hp
    exact ((Nat.mod_modEq y m).of_dvd hd).trans (hy p hp)
  have hleft : m.Coprime a := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply (hP p hp).coprime_iff_not_dvd.mpr
    exact fun hd => (hr p hp).1 (((ham p hp).dvd_iff (dvd_refl p)).mp hd)
  have hright : m.Coprime (a + g) := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply (hP p hp).coprime_iff_not_dvd.mpr
    exact fun hd => (hr p hp).2.1 ((((ham p hp).add_right g).dvd_iff (dvd_refl p)).mp hd)
  have hgap (i : ℕ) (hi : 0 < i) (hi' : i < g) : ¬m.Coprime (a + i) := by
    obtain ⟨p, hp, hd, hx, hgx⟩ := hcover i hi hi'
    have hpx : r p = x := (hr p hp).2.2 ⟨hx, hgx⟩
    have hmod := ham p hp
    rw [hpx] at hmod
    have hdi : p ∣ a + i := ((hmod.add_right i).dvd_iff (dvd_refl p)).mpr hd
    intro hco
    exact (hP p hp).coprime_iff_not_dvd.mp (Nat.coprime_prod_left_iff.mp hco p hp) hdi
  exact ⟨a, ha, pm854_no_wrap m a g hm ha hg₂ hgap, hleft, hright, hgap⟩

private theorem pm854_adjacent_mem_zip (xs : List ℕ) (a b : ℕ) (hab : a < b)
    (hsort : xs.Pairwise (· ≤ ·)) (ha : a ∈ xs) (hb : b ∈ xs)
    (hgap : ∀ c ∈ xs, a < c → c < b → False) :
    b - a ∈ xs.zipWith (fun x y => y - x) xs.tail := by
  induction xs with
  | nil => simp at ha
  | cons c tail ih =>
    have htail := (List.pairwise_cons.mp hsort).2
    have hcb (z : ℕ) (hz : z ∈ tail) : c ≤ z :=
      (List.pairwise_cons.mp hsort).1 z hz
    have hca : c ≤ a := by
      rcases List.mem_cons.mp ha with he | he
      · omega
      · exact hcb a he
    have hbt : b ∈ tail := (List.mem_cons.mp hb).resolve_left (by omega)
    by_cases hat : a ∈ tail
    · have hmem := ih htail hat hbt (fun z hz => hgap z (List.mem_cons_of_mem _ hz))
      cases tail with
      | nil => simp at hat
      | cons d ds =>
        simp only [List.tail_cons, List.zipWith, List.mem_cons]
        exact Or.inr hmem
    · have hac : a = c := (List.mem_cons.mp ha).resolve_right hat
      cases tail with
      | nil => simp at hbt
      | cons d ds =>
        have hcd : c ≤ d := hcb d (by simp)
        have hne : a ≠ d := by intro he; exact hat (by simp [he])
        have had : a < d := by omega
        have hdb : d ≤ b := by
          rcases List.mem_cons.mp hbt with he | he
          · omega
          · exact (List.pairwise_cons.mp htail).1 b he
        have hbd : b ≤ d := by
          by_contra! h
          exact hgap d (by simp) had h
        simp only [List.tail_cons, List.zipWith, List.mem_cons]
        exact Or.inl (by rw [hac, Nat.le_antisymm hbd hdb])

private theorem pm854_support_certificate_exact_gap (P : Finset ℕ) (x g : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hg : Even g) (hg₂ : 2 < g)
    (hcover : ∀ i : ℕ, 0 < i → i < g →
      ∃ p ∈ P, p ∣ x + i ∧ ¬p ∣ x ∧ ¬p ∣ x + g) :
    let m := ∏ p ∈ P, p
    let xs := ((Finset.range m).filter fun a => m.Coprime a).sort (· ≤ ·)
    1 < m → g ∈ (xs.zipWith (fun a b => b - a) xs.tail).toFinset := by
  intro m xs hm
  obtain ⟨a, ha, hag, hca, hcag, hgap⟩ := pm854_cover_gap_in_window P x g hP hg hg₂ hcover hm
  have has : a ∈ xs := by
    simpa [xs] using (show a < m ∧ m.Coprime a from ⟨ha, hca⟩)
  have hags : a + g ∈ xs := by
    simpa [xs] using (show a + g < m ∧ m.Coprime (a + g) from ⟨hag, hcag⟩)
  have hsort : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hc (c : ℕ) (hcs : c ∈ xs) (hac : a < c) (hcg : c < a + g) : False := by
    have hco : m.Coprime c := by
      have hx : c < m ∧ m.Coprime c := by simpa [xs] using hcs
      exact hx.2
    have heq : a + (c - a) = c := by omega
    exact hgap (c - a) (by omega) (by omega) (by rwa [heq])
  have hmem := pm854_adjacent_mem_zip xs a (a + g) (by omega) hsort has hags hc
  simpa using hmem

private theorem pm854_prime_minus_one_gap_count (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hclosed : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q < p → q ∈ P) :
    let m := ∏ p ∈ P, p
    let xs := ((Finset.range m).filter fun a => m.Coprime a).sort (· ≤ ·)
    1 < m → (P.filter fun p => 3 < p).card ≤
      (xs.zipWith (fun a b => b - a) xs.tail).toFinset.card := by
  intro m xs hm
  apply Finset.card_le_card_of_injOn (fun p : ℕ => p - 1)
  · intro p hmem
    obtain ⟨hpP, hpt⟩ := Finset.mem_filter.mp hmem
    have hp := hP p hpP
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    have he : Even (p - 1) := by
      obtain ⟨j, hj⟩ := hodd
      exact ⟨j, by omega⟩
    apply pm854_support_certificate_exact_gap P 1 (p - 1) hP he (by omega) _ hm
    intro i hi hi'
    let q := (1 + i).minFac
    have hq : Nat.Prime q := Nat.minFac_prime (by omega)
    have hd : q ∣ 1 + i := Nat.minFac_dvd _
    have hle : q ≤ 1 + i := Nat.le_of_dvd (by omega) hd
    have hlt : q < p := by omega
    refine ⟨q, hclosed p hpP q hq hlt, hd, hq.not_dvd_one, ?_⟩
    rw [show 1 + (p - 1) = p by omega]
    intro hc
    exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hc)
  · intro p hp q hq hpq
    have hp3 := (Finset.mem_filter.mp hp).2
    have hq3 := (Finset.mem_filter.mp hq).2
    change p - 1 = q - 1 at hpq
    omega

private theorem pm854_close_prime_difference_gap (P : Finset ℕ) (a b : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hclosed : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q < p → q ∈ P)
    (ha : a ∈ P) (hb : b ∈ P) (hhalf : b < 2 * a)
    (heven : Even (b - a)) (hgap : 2 < b - a) :
    let m := ∏ p ∈ P, p
    let xs := ((Finset.range m).filter fun a => m.Coprime a).sort (· ≤ ·)
    1 < m → b - a ∈ (xs.zipWith (fun a b => b - a) xs.tail).toFinset := by
  intro m xs hm
  apply pm854_support_certificate_exact_gap P a (b - a) hP heven hgap _ hm
  intro i hi hgi
  have he : a + (b - a) = b := by omega
  rw [he]
  let q := (a + i).minFac
  have ha2 := (hP a ha).two_le
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hd : q ∣ a + i := Nat.minFac_dvd _
  have hqt : q ≤ a + i := Nat.le_of_dvd (by omega) hd
  have hqlt : q < b := by omega
  refine ⟨q, hclosed b hb q hq hqlt, hd, ?_, ?_⟩
  · intro hqa
    have heq : q = a := (Nat.prime_dvd_prime_iff_eq hq (hP a ha)).mp hqa
    obtain ⟨k, hk⟩ := hd
    rw [heq] at hk
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp at hk <;> omega
    have ht : a * 2 ≤ a * k := Nat.mul_le_mul_left _ hk2
    omega
  · intro hqb
    exact hqlt.ne ((Nat.prime_dvd_prime_iff_eq hq (hP b hb)).mp hqb)

def coprimeList (m : ℕ) : List ℕ :=
  ((Finset.range m).filter fun a => m.Coprime a).sort (· ≤ ·)

def gapSet (m : ℕ) : Finset ℕ :=
  ((coprimeList m).zipWith (fun a b => b - a) (coprimeList m).tail).toFinset

private theorem endpoints_of_gap (xs : List ℕ) (g : ℕ)
    (hsort : xs.Pairwise (· ≤ ·)) (hg : 0 < g)
    (hmem : g ∈ xs.zipWith (fun a b => b - a) xs.tail) :
    ∃ a ∈ xs, ∃ b ∈ xs, a < b ∧ b - a = g ∧
      ∀ c ∈ xs, a < c → c < b → False := by
  induction xs with
  | nil => simp at hmem
  | cons a tail ih =>
    have htail := (List.pairwise_cons.mp hsort).2
    cases tail with
    | nil => simp at hmem
    | cons b rest =>
      simp only [List.tail_cons, List.zipWith, List.mem_cons] at hmem
      rcases hmem with he | hm
      · refine ⟨a, by simp, b, by simp, ?_, he.symm, ?_⟩
        · omega
        · intro c hc hac hcb
          rcases List.mem_cons.mp hc with rfl | hc
          · omega
          · rcases List.mem_cons.mp hc with rfl | hc
            · omega
            · have hbc := (List.pairwise_cons.mp htail).1 c hc
              omega
      · obtain ⟨c, hc, d, hd, hcd, heq, hbetween⟩ := ih htail hm
        refine ⟨c, List.mem_cons_of_mem _ hc, d, List.mem_cons_of_mem _ hd,
          hcd, heq, ?_⟩
        intro z hz hcz hzd
        rcases List.mem_cons.mp hz with rfl | hz
        · have hac := (List.pairwise_cons.mp hsort).1 c hc
          omega
        · exact hbetween z hz hcz hzd

/-- A positive even gap larger than two survives the addition of sieve primes. -/
theorem gap_persists (P Q : Finset ℕ) (g : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ p ∈ Q, Nat.Prime p)
    (hPQ : P ⊆ Q) (heven : Even g) (hg : 2 < g)
    (hgap : g ∈ gapSet (∏ p ∈ P, p)) :
    g ∈ gapSet (∏ p ∈ Q, p) := by
  classical
  let m := ∏ p ∈ P, p
  have hsort : (coprimeList m).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  obtain ⟨a, ha, b, hb, hab, heq, hbetween⟩ :=
    endpoints_of_gap (coprimeList m) g hsort (by omega) (by simpa [gapSet] using hgap)
  have hal : a < m ∧ m.Coprime a := by simpa [coprimeList] using ha
  have hbl : b < m ∧ m.Coprime b := by simpa [coprimeList] using hb
  have habg : a + g = b := by omega
  have hprodpos : 0 < ∏ p ∈ Q, p := Finset.prod_pos (fun p hp => (hQ p hp).pos)
  have hdiv : m ∣ ∏ p ∈ Q, p := Finset.prod_dvd_prod_of_subset P Q (fun p => p) hPQ
  have hmQ : 1 < ∏ p ∈ Q, p := by
    have hle := Nat.le_of_dvd hprodpos hdiv
    omega
  apply pm854_support_certificate_exact_gap Q a g hQ heven hg _ hmQ
  intro i hi hig
  have hnco : ¬m.Coprime (a + i) := by
    intro hco
    have hmem : a + i ∈ coprimeList m := by
      simpa [coprimeList] using (show a + i < m ∧ m.Coprime (a + i) from ⟨by omega, hco⟩)
    exact hbetween (a + i) hmem (by omega) (by omega)
  change ¬(∏ p ∈ P, p).Coprime (a + i) at hnco
  rw [Nat.coprime_prod_left_iff] at hnco
  push Not at hnco
  obtain ⟨p, hp, hpn⟩ := hnco
  have hpi : p ∣ a + i := by
    by_contra hn
    exact hpn ((hP p hp).coprime_iff_not_dvd.mpr hn)
  have hpa : ¬p ∣ a := (hP p hp).coprime_iff_not_dvd.mp
    (Nat.coprime_prod_left_iff.mp hal.2 p hp)
  have hpb : ¬p ∣ b := (hP p hp).coprime_iff_not_dvd.mp
    (Nat.coprime_prod_left_iff.mp hbl.2 p hp)
  exact ⟨p, hPQ hp, hpi, hpa, by rwa [habg]⟩

theorem gap_even (P : Finset ℕ) (h2 : 2 ∈ P) (g : ℕ) (hg : 0 < g)
    (hgap : g ∈ gapSet (∏ p ∈ P, p)) :
    Even g := by
  classical
  let m := ∏ p ∈ P, p
  obtain ⟨a, ha, b, hb, hab, heq, _⟩ := endpoints_of_gap (coprimeList m) g
    (Finset.pairwise_sort _ _) hg (by simpa [gapSet] using hgap)
  have hca : m.Coprime a := (show a < m ∧ m.Coprime a by simpa [coprimeList] using ha).2
  have hcb : m.Coprime b := (show b < m ∧ m.Coprime b by simpa [coprimeList] using hb).2
  have hoa : Odd a := (Nat.coprime_prod_left_iff.mp hca 2 h2).odd_of_left
  have hob : Odd b := (Nat.coprime_prod_left_iff.mp hcb 2 h2).odd_of_left
  exact heq ▸ hob.tsub_odd hoa

/-- The finite prime support of the k-th primorial. -/
noncomputable def sievePrimes (k : ℕ) : Finset ℕ := (Finset.range k).image (Nat.nth Nat.Prime)

noncomputable def kthPrimorial (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

private theorem sievePrimes_prime (k : ℕ) : ∀ p ∈ sievePrimes k, Nat.Prime p := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem sievePrimes_prod (k : ℕ) : (∏ p ∈ sievePrimes k, p) = kthPrimorial k := by
  classical
  exact Finset.prod_image (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn

/-- Actual noncyclic primorial gaps larger than two persist at every later level. -/
theorem primorial_gap_persists (k l g : ℕ) (hk : 0 < k) (hkl : k ≤ l) (hg : 2 < g)
    (hgap : g ∈ gapSet (kthPrimorial k)) : g ∈ gapSet (kthPrimorial l) := by
  have h2 : 2 ∈ sievePrimes k := by
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, Nat.nth_prime_zero_eq_two⟩
  have hsub : sievePrimes k ⊆ sievePrimes l :=
    Finset.image_subset_image (Finset.range_mono hkl)
  rw [← sievePrimes_prod] at hgap ⊢
  exact gap_persists (sievePrimes k) (sievePrimes l) g (sievePrimes_prime k)
    (sievePrimes_prime l) hsub (gap_even _ h2 g (by omega) hgap) hg hgap

/-- Every even g larger than two is an actual noncyclic gap once k is at least 2g+1. -/
theorem even_gap_of_large_index (g k : ℕ) (heven : Even g) (hg : 2 < g)
    (hk : 2 * g + 1 ≤ k) : g ∈ gapSet (kthPrimorial k) := by
  classical
  let f (i : ℕ) := Nat.nth Nat.Prime (g + i + 1)
  let P := (Finset.range g).image f
  let r (p : ℕ) := p - (Nat.count Nat.Prime p - (g + 1))
  have hprime (i : ℕ) : Nat.Prime (f i) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hbound (i : ℕ) : g < f i := by
    have hle : g + i + 1 ≤ f i :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
    omega
  have hP : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hprime i
  obtain ⟨x, hx⟩ := pm854_crt_prescribe P r hP
  have hsub : P ⊆ sievePrimes k := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨g + i + 1, Finset.mem_range.mpr (by
      have hi' := Finset.mem_range.mp hi
      omega), rfl⟩
  have h2 : 2 ∈ sievePrimes k := Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr (by omega), Nat.nth_prime_zero_eq_two⟩
  have hm : 1 < ∏ p ∈ sievePrimes k, p := by
    have hpos : 0 < ∏ p ∈ sievePrimes k, p :=
      Finset.prod_pos (fun p hp => (sievePrimes_prime k p hp).pos)
    have hdiv : 2 ∣ ∏ p ∈ sievePrimes k, p := Finset.dvd_prod_of_mem (fun p => p) h2
    have hle := Nat.le_of_dvd hpos hdiv
    omega
  rw [← sievePrimes_prod]
  apply pm854_support_certificate_exact_gap (sievePrimes k) x g
    (sievePrimes_prime k) heven hg _ hm
  intro i hi hig
  have hip : f i ∈ P := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hig, rfl⟩
  have hri : r (f i) = f i - i := by
    dsimp only [r]
    have hcount : Nat.count Nat.Prime (f i) = g + i + 1 :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
    rw [hcount]
    congr 1
    omega
  have hmod := (hx (f i) hip).add_right i
  rw [hri, Nat.sub_add_cancel (by have := hbound i; omega)] at hmod
  have hd : f i ∣ x + i := (hmod.dvd_iff (dvd_refl (f i))).mpr (dvd_refl _)
  refine ⟨f i, hsub hip, hd, ?_, ?_⟩
  · intro hd0
    have hdi : f i ∣ i := by simpa using Nat.dvd_sub hd hd0
    exact (Nat.not_dvd_of_pos_of_lt hi (by have := hbound i; omega)) hdi
  · intro hdg
    have hdi : f i ∣ g - i := by
      have hdsub := Nat.dvd_sub hdg hd
      rwa [show x + g - (x + i) = g - i by omega] at hdsub
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by have := hbound i; omega)) hdi

theorem eventually_all_small_even_gaps (G : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ g : ℕ, Even g → 2 < g → g ≤ G →
      g ∈ gapSet (kthPrimorial k) := by
  filter_upwards [Filter.eventually_ge_atTop (2 * G + 1)] with k hk g heven hg hgG
  exact even_gap_of_large_index g k heven hg (by omega)

#print axioms gap_persists
#print axioms primorial_gap_persists
#print axioms even_gap_of_large_index
#print axioms eventually_all_small_even_gaps

end PM854
