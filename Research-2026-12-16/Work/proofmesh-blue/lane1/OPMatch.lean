import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.NumberTheory.Divisors

theorem blue_op_match : ∀ (f : ℕ → ℕ) (S : Finset ℕ), (∀ p ∈ S, f p ≠ p) →
    ∃ T ⊆ S, Disjoint T (T.image f) ∧ (T.image f).card = T.card ∧ (S.image f).card ≤ 3*T.card := by
  intro f S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hfree
    rcases S.eq_empty_or_nonempty with h | ⟨p,hp⟩
    · subst S; exact ⟨∅, by simp⟩
    let R := S.filter (fun x => x ≠ p ∧ x ≠ f p ∧ f x ≠ p ∧ f x ≠ f p)
    have hsub : R ⊆ S := Finset.filter_subset _ _
    have hr : R ⊂ S := ⟨hsub, fun h => (Finset.mem_filter.mp (h hp)).2.1 rfl⟩
    obtain ⟨T, ht, hd, he, hc⟩ := ih R hr (fun x hx => hfree x (hsub hx))
    have ht' : ∀ x ∈ T, x ≠ p ∧ x ≠ f p ∧ f x ≠ p ∧ f x ≠ f p :=
      fun x hx => (Finset.mem_filter.mp (ht hx)).2
    have hpT : p ∉ T := fun h => (ht' _ h).1 rfl
    have hfT : f p ∉ T.image f := by
      intro h
      obtain ⟨x,hx,hfx⟩ := Finset.mem_image.mp h
      exact (ht' _ hx).2.2.2 hfx
    refine ⟨insert p T, Finset.insert_subset hp (ht.trans hsub), ?_, ?_, ?_⟩
    · rw [Finset.image_insert]
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hy with h | h
        · exact hfree _ hp h.symm
        obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp h
        exact (ht' _ hy).2.2.1 heq
      rcases Finset.mem_insert.mp hy with h | h
      · exact (ht' _ hx).2.1 h
      exact Finset.disjoint_left.mp hd hx h
    · rw [Finset.image_insert, Finset.card_insert_of_notMem hfT, Finset.card_insert_of_notMem hpT, he]
    · have hcover : S.image f ⊆ insert p (insert (f p) (insert (f (f p)) (R.image f))) := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        simp only [Finset.mem_insert]
        by_cases e : x = p
        · exact .inr (.inl (congrArg f e))
        by_cases e' : x = f p
        · exact .inr (.inr (.inl (congrArg f e')))
        by_cases a : f x = p
        · exact .inl a
        by_cases b : f x = f p
        · exact .inr (.inl b)
        exact .inr (.inr (.inr (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hx,e,e',a,b⟩ : x ∈ R))))
      have h0 := Finset.card_le_card hcover
      have h1 := Finset.card_insert_le p (insert (f p) (insert (f (f p)) (R.image f)))
      have h2 := Finset.card_insert_le (f p) (insert (f (f p)) (R.image f))
      have h3 := Finset.card_insert_le (f (f p)) (R.image f)
      rw [Finset.card_insert_of_notMem hpT]
      omega
theorem blue_op_noloop : (
  let geom (p l : ℕ) := ∑ i ∈ Finset.range l, p^i
  let target (l p : ℕ) := (if l ∣ geom p l then geom p l/l else geom p l).minFac
  ∀ l p : ℕ, 0 < l → p.Prime → target l p ≠ p) := by
  intro geom target l p hl hp he
  have hdiv : p ∣ geom p l := by
    have h : p ∣ (if l ∣ geom p l then geom p l/l else geom p l) :=
      by
      have ht : target l p ∣ (if l ∣ geom p l then geom p l/l else geom p l) := Nat.minFac_dvd _
      rw [he] at ht
      exact ht
    split at h
    · rename_i hd
      exact h.trans (Nat.div_dvd_of_dvd hd)
    · exact h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  change p ∣ ∑ i ∈ Finset.range (k+1), p^i at hdiv
  rw [geom_sum_succ] at hdiv
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p _)).mp hdiv)
theorem blue_op_result (blue_op_oriented : (
  let geom (p l : ℕ) := ∑ i ∈ Finset.range l, p^i
  let src (n l : ℕ) := n.primeFactors.filter (fun p => l ∣ n.factorization p+1)
  let target (l p : ℕ) := (if l ∣ geom p l then geom p l/l else geom p l).minFac
  ∃ A : ℕ → ℕ, ∀ l : ℕ, l.Prime → Odd l → ∀ n : ℕ, Odd n → n.Perfect →
    ∀ T ⊆ src n l, Disjoint T (T.image (target l)) → (T.image (target l)).card = T.card →
      ((∀ p ∈ T, p < target l p) ∨ (∀ p ∈ T, target l p < p)) → T.card ≤ A l)) : (
  let geom (p l : ℕ) := ∑ i ∈ Finset.range l, p^i
  let src (n l : ℕ) := n.primeFactors.filter (fun p => l ∣ n.factorization p+1)
  let target (l p : ℕ) := (if l ∣ geom p l then geom p l/l else geom p l).minFac
  let targets (n l : ℕ) := (src n l).image (target l)
  ∃ A : ℕ → ℕ, ∀ l : ℕ, l.Prime → Odd l → ∀ n : ℕ, Odd n → n.Perfect → (targets n l).card ≤ A l) := by
  intro geom src target targets
  obtain ⟨A,hA⟩ := blue_op_oriented
  refine ⟨fun l => 6 * A l, ?_⟩
  intro l hl hol n hn hperf
  have hf : ∀ p ∈ src n l, target l p ≠ p :=
    fun p hp => blue_op_noloop l p hl.pos (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
  obtain ⟨T,ht,hd,he,hc⟩ := blue_op_match (target l) (src n l) hf
  have hbound : ∀ V ⊆ T, ((∀ p ∈ V, p < target l p) ∨ (∀ p ∈ V, target l p < p)) → V.card ≤ A l := by
    intro V hv hdir
    refine hA l hl hol n hn hperf V (hv.trans ht) (Disjoint.mono hv (Finset.image_mono (target l) hv) hd) ?_ hdir
    exact Finset.card_image_iff.mpr ((Finset.card_image_iff.mp he).mono (show (V : Set ℕ) ⊆ ↑T from hv))
  have h1 := hbound _ (Finset.filter_subset (fun p => p < target l p) T)
    (.inl (fun p hp => (Finset.mem_filter.mp hp).2))
  have h2 := hbound _ (Finset.filter_subset (fun p => ¬p < target l p) T)
    (.inr (fun p hp => lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.mp hp).2) (hf p (ht (Finset.mem_filter.mp hp).1))))
  have h3 := Finset.card_filter_add_card_filter_not (s := T) (fun p => p < target l p)
  change ((src n l).image (target l)).card ≤ 6 * A l
  omega
#print axioms blue_op_result

