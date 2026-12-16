import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
theorem blue188_coords (z d : ℂ) (hd : ‖d‖ = 1) (s : ℂ) (i : ℕ)
    (ha : dist s (z + ((2*i:ℕ):ℂ)*d) = 1)
    (hb : dist s (z + ((2*i+1:ℕ):ℂ)*d) = 1) :
    ((s - z) / d).re = 2*(i:ℝ)+1/2 ∧ ((s-z)/d).im ^ 2 = 3/4 := by
  have hd' : d ≠ 0 := by intro he; simp [he] at hd
  have H : ∀ j : ℕ, dist s (z+(j:ℂ)*d) = 1 →
      (((s-z)/d).re - (j:ℝ))^2 + ((s-z)/d).im^2 = 1 := by
    intro j hj
    have he : ‖(s-z)/d - (j:ℂ)‖ = 1 := by
      rw [show (s-z)/d - (j:ℂ) = (s - (z+(j:ℂ)*d))/d by field_simp; ring,
        norm_div, hd, div_one, ← dist_eq_norm, hj]
    have ht := Complex.normSq_eq_norm_sq ((s-z)/d - (j:ℂ))
    rw [he, Complex.normSq_apply] at ht
    simpa [pow_two] using ht
  have h0 := H _ ha
  have h1 := H _ hb
  push_cast at h0 h1
  have hre : ((s-z)/d).re = 2*(i:ℝ)+1/2 := by nlinarith
  rw [hre] at h0
  exact ⟨hre, by nlinarith⟩

theorem blue188_dist (z d a b : ℂ) (hd : ‖d‖ = 1) (i j : ℕ) (hi : i < 4) (hj : j < 4)
    (hne : i ≠ j)
    (ha : dist a (z + ((2*i:ℕ):ℂ)*d) = 1)
    (ha' : dist a (z + ((2*i+1:ℕ):ℂ)*d) = 1)
    (hb : dist b (z + ((2*j:ℕ):ℂ)*d) = 1)
    (hb' : dist b (z + ((2*j+1:ℕ):ℂ)*d) = 1) :
    dist a b ^ 2 ∈ ({4,7,16,19,36,39} : Finset ℝ) := by
  obtain ⟨har, hai⟩ := blue188_coords z d hd a i ha ha'
  obtain ⟨hbr, hbi⟩ := blue188_coords z d hd b j hb hb'
  have hdif : dist a b = ‖(a-z)/d - (b-z)/d‖ := by
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, hd, div_one, dist_eq_norm]
  rw [hdif, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, har, hbr]
  have hh : (((a-z)/d).im - ((b-z)/d).im)^2 = 0 ∨
      (((a-z)/d).im - ((b-z)/d).im)^2 = 3 := by
    have he := sq_eq_sq_iff_eq_or_eq_neg.mp (hai.trans hbi.symm)
    rcases he with h | h
    · left; rw [h]; ring
    · right; rw [h]; nlinarith
  have hk : (2*(i:ℝ)+1/2-(2*(j:ℝ)+1/2))^2 = 4 ∨
        (2*(i:ℝ)+1/2-(2*(j:ℝ)+1/2))^2 = 16 ∨
        (2*(i:ℝ)+1/2-(2*(j:ℝ)+1/2))^2 = 36 := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  simp only [← sq, Finset.mem_insert, Finset.mem_singleton]
  rcases hk with h|h|h <;> rcases hh with t|t <;> rw [h,t] <;> norm_num

theorem blue188_trap (z d : ℂ) (S : Finset ℂ) (hd : ‖d‖ = 1)
    (hdis : ∀ i : ℕ, i < 8 → z + (i:ℂ)*d ∉ S)
    (hblock : ∀ i : ℕ, i < 8 → ∃ s ∈ S, dist s (z + (i:ℂ)*d) = 1)
    (hc : S.card ≤ 4) :
    S.card = 4 ∧ ∀ a ∈ S, ∀ r ∈ S, a ≠ r →
       dist a r ^ 2 ∈ ({4,7,16,19,36,39} : Finset ℝ) := by
  classical
  let p (i : ℕ) := z + (i:ℂ)*d
  have hsel : ∀ i : ℕ, ∃ s : ℂ, i < 8 → s ∈ S ∧ dist s (p i) = 1 := by
    intro i
    by_cases hi : i < 8
    · obtain ⟨s, hs, hd'⟩ := hblock i hi
      exact ⟨s, fun _ => ⟨hs, hd'⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose b hb using hsel
  have far : ∀ i j : ℕ, i+2 ≤ j → j < 8 → b i ≠ b j := by
    intro i j hij hj he
    have hi := hb i (by omega)
    have hj' := (hb j hj).2
    rw [← he] at hj'
    have hdist : dist (p j) (p i) = ((j-i:ℕ):ℝ) := by
      rw [dist_eq_norm, show p j - p i = ((j-i:ℕ):ℂ)*d by
        rw [Nat.cast_sub (by omega : i ≤ j)]
        unfold p
        ring, norm_mul, Complex.norm_natCast, hd, mul_one]
    have htri := dist_triangle (p j) (b i) (p i)
    rw [hdist, dist_comm (p j), hj', hi.2] at htri
    have hle : j-i ≤ 2 := by exact_mod_cast (show ((j-i:ℕ):ℝ) ≤ 2 by linarith)
    have heq : j = i+2 := by omega
    have hab : ‖(p j - b i) - (p i - b i)‖ = 2 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hdist, show j-i = 2 by omega]
      norm_num
    have hpj : ‖p j - b i‖ = 1 := by rw [← dist_eq_norm, dist_comm, hj']
    have hpi : ‖p i - b i‖ = 1 := by rw [← dist_eq_norm, dist_comm, hi.2]
    have hpar : ∀ a c : ℂ, ‖a+c‖^2 + ‖a-c‖^2 = 2*‖a‖^2 + 2*‖c‖^2 := by
      intro a c
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    have H := hpar (p j - b i) (p i - b i)
    rw [hab, hpj, hpi] at H
    have hzero : (p j - b i) + (p i - b i) = 0 := by
      apply norm_eq_zero.mp
      nlinarith
    rw [heq] at hzero
    have hmid : z + ((i+1:ℕ):ℂ)*d = b i := by
      unfold p at hzero
      push_cast at hzero ⊢
      linear_combination (norm := ring) hzero / 2
    exact hdis (i+1) (by omega) (hmid.symm ▸ hi.1)
  let c (i : ℕ) := b (2*i)
  have hsub : (Finset.range 4).image c ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hi
    exact (hb (2*i) (by omega)).1
  have hinj : Set.InjOn c (↑(Finset.range 4) : Set ℕ) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact (far (2*i) (2*j) (by omega) (by omega) he).elim
    · exact h
    · exact (far (2*j) (2*i) (by omega) (by omega) he.symm).elim
  have hcard : ((Finset.range 4).image c).card = 4 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have heqs := Finset.eq_of_subset_of_card_le hsub (hc.trans hcard.ge)
  have which : ∀ i : ℕ, i < 8 → b i = b 0 ∨ b i = b 2 ∨ b i = b 4 ∨ b i = b 6 := by
    intro i hi
    have hm := (hb i hi).1
    rw [← heqs] at hm
    obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range] at hj
    interval_cases j <;> simp [← hj', c]
  have e7 : b 7 = b 6 := (which 7 (by decide)).resolve_left (Ne.symm (far 0 7 (by decide) (by decide))) |>.resolve_left (Ne.symm (far 2 7 (by decide) (by decide))) |>.resolve_left (Ne.symm (far 4 7 (by decide) (by decide)))
  have e5 : b 5 = b 4 := by
    rcases which 5 (by decide) with h|h|h|h
    · exact (far 0 5 (by decide) (by decide) h.symm).elim
    · exact (far 2 5 (by decide) (by decide) h.symm).elim
    · exact h
    · exact (far 5 7 (by decide) (by decide) (h.trans e7.symm)).elim
  have e3 : b 3 = b 2 := by
    rcases which 3 (by decide) with h|h|h|h
    · exact (far 0 3 (by decide) (by decide) h.symm).elim
    · exact h
    · exact (far 3 5 (by decide) (by decide) (h.trans e5.symm)).elim
    · exact (far 3 6 (by decide) (by decide) h).elim
  have e1 : b 1 = b 0 := by
    rcases which 1 (by decide) with h|h|h|h
    · exact h
    · exact (far 1 3 (by decide) (by decide) (h.trans e3.symm)).elim
    · exact (far 1 4 (by decide) (by decide) h).elim
    · exact (far 1 6 (by decide) (by decide) h).elim
  refine ⟨heqs ▸ hcard, ?_⟩
  have pair : ∀ i : ℕ, i < 4 →
      dist (c i) (z + ((2*i:ℕ):ℂ)*d) = 1 ∧ dist (c i) (z + ((2*i+1:ℕ):ℂ)*d) = 1 := by
    intro i hi
    have he : b (2*i+1) = b (2*i) := by
      interval_cases i
      · exact e1
      · exact e3
      · exact e5
      · exact e7
    refine ⟨(hb (2*i) (by omega)).2, ?_⟩
    unfold c
    rw [← he]
    exact (hb (2*i+1) (by omega)).2
  intro a ha r hr hne
  rw [← heqs] at ha hr
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
  rw [Finset.mem_range] at hi hj
  exact blue188_dist z d (c i) (c j) hd i j hi hj (fun h => hne (congrArg c h))
    (pair i hi).1 (pair i hi).2 (pair j hj).1 (pair j hj).2
#print axioms blue188_trap

theorem p188_seed_terminal : ∀ (Q : Finset ℂ) (F : Finset (Finset ℂ)), (∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
    ∃ T : Finset (Finset ℂ), ∅ ∈ T ∧ ∀ S ∈ T,
      S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      S.card + (F.filter (fun B => Disjoint B S)).card ≤ F.card ∧
      ∃ B ∈ F, Disjoint B S ∧ (∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1) ∧
        ∀ b ∈ B, (∀ s ∈ S, dist b s ≠ 1) → b ∉ R ∧ insert b S ∈ T) →
  ∀ A ∈ F, ∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
  (∀ E ∈ F.erase A, ∃ r ∈ E, r ∈ R) →
  ∀ a ∈ A, ∃ B ∈ F.erase A, a ∉ B ∧ (∀ r ∈ B, r ∈ R → dist r a = 1) ∧
    ∀ b ∈ B, dist b a ≠ 1 →
      ∃ S : Finset ℂ, S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      a ∈ S ∧ b ∈ S ∧ S.card < F.card ∧ ∃ C ∈ F.erase A, C ≠ B ∧ Disjoint C S ∧
        ∀ y ∈ C, ∃ s ∈ S, dist y s = 1 :=
by
  classical
  intro Q F ht A ha R hr hi hh a hA
  obtain ⟨T, h0, hT⟩ := ht R hr hi
  obtain ⟨_, _, _, _, D, hd, _, hd0, hdx⟩ := hT ∅ h0
  have he : D = A := by
    by_contra hn
    obtain ⟨r, hrd, hrR⟩ := hh D (Finset.mem_erase.mpr ⟨hn, hd⟩)
    obtain ⟨s, hs, _⟩ := hd0 r hrd hrR
    exact Finset.notMem_empty s hs
  subst D
  have has : ({a} : Finset ℂ) ∈ T := (hdx a hA (by simp)).2
  obtain ⟨_, _, _, _, B, hb, hba, hbr, hbxt⟩ := hT {a} has
  have hab : a ∉ B := fun h => Finset.disjoint_left.mp hba h (by simp)
  refine ⟨B, Finset.mem_erase.mpr ⟨fun e => hab (e.symm ▸ hA), hb⟩, hab, ?_, ?_⟩
  · intro r h h'
    simpa using hbr r h h'
  intro b h hb'
  have habT := (hbxt b h (by simpa using hb')).2
  let U := T.filter (fun S => a ∈ S ∧ b ∈ S)
  have hU : U.Nonempty := ⟨insert b {a}, Finset.mem_filter.mpr ⟨habT, by simp⟩⟩
  obtain ⟨S, hs, hmax⟩ := Finset.exists_max_image U Finset.card hU
  obtain ⟨hsT, hsa, hsb⟩ := Finset.mem_filter.mp hs
  obtain ⟨hsq, hsr, hsi, hk, C, hc, hcs, _, hcx⟩ := hT S hsT
  have hpos : 0 < (F.filter (fun B => Disjoint B S)).card :=
    Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hc, hcs⟩⟩
  have hca : C ≠ A := fun e => Finset.disjoint_left.mp hcs (e.symm ▸ hA) hsa
  have hcb : C ≠ B := fun e => Finset.disjoint_left.mp hcs (e.symm ▸ h) hsb
  refine ⟨S, hsq, hsr, hsi, hsa, hsb, by omega, C, Finset.mem_erase.mpr ⟨hca,hc⟩, hcb, hcs, ?_⟩
  intro y hy
  by_contra! hn
  have hyS := Finset.disjoint_left.mp hcs hy
  have hub : insert y S ∈ U := Finset.mem_filter.mpr
    ⟨(hcx y hy hn).2, Finset.mem_insert_of_mem hsa, Finset.mem_insert_of_mem hsb⟩
  have hle := hmax _ hub
  rw [Finset.card_insert_of_notMem hyS] at hle
  omega
#print axioms p188_seed_terminal

theorem p188_escape : ∀ (a z d : ℂ), ‖d‖ = 1 → ∀ r ∈ (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d), dist r a = 1 →
   ∃ b ∈ (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d), dist b a ≠ 1 ∧ ¬ ((fun t : ℝ => t = 4 ∨ t = 7 ∨ t = 16 ∨ t = 19 ∨ t = 36 ∨ t = 39) ((dist b a)^2)) :=
by
  intro a z d hd r hr hra
  let L := (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
  have hi8 := Finset.mem_range.mp hi
  let p := z + (i:ℂ)*d
  have hstep : ∃ e : ℂ, ‖e‖ = 1 ∧ p + e ∈ L ∧ p + 4*e ∈ L := by
    by_cases h : i ≤ 3
    · refine ⟨d, hd, Finset.mem_image.mpr ⟨i+1, Finset.mem_range.mpr (by omega), ?_⟩,
        Finset.mem_image.mpr ⟨i+4, Finset.mem_range.mpr (by omega), ?_⟩⟩ <;>
        unfold p <;> push_cast <;> ring
    · refine ⟨-d, by simpa using hd, Finset.mem_image.mpr ⟨i-1, Finset.mem_range.mpr (by omega), ?_⟩,
        Finset.mem_image.mpr ⟨i-4, Finset.mem_range.mpr (by omega), ?_⟩⟩
      · rw [Nat.cast_sub (by omega : 1 ≤ i)]; unfold p; norm_num; ring
      · rw [Nat.cast_sub (by omega : 4 ≤ i)]; unfold p; norm_num; ring
  obtain ⟨e, he, hu, hv⟩ := hstep
  have iden : ∀ x y : ℂ, ‖x+4*y‖^2 = 4*‖x+y‖^2 - 3*‖x‖^2 + 12*‖y‖^2 := by
    intro x y
    rw [show (4:ℂ)*y=y+y+y+y by ring]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  have H : dist (p+4*e) a ^ 2 = 9 + 4 * dist (p+e) a ^ 2 := by
    have hp : ‖p-a‖ = 1 := by rw [← dist_eq_norm]; exact hra
    rw [dist_eq_norm, dist_eq_norm, show p+4*e-a=p-a+4*e by ring, show p+e-a=p-a+e by ring,
      iden, hp, he]
    ring
  let D := fun t : ℝ => t = 4 ∨ t = 7 ∨ t = 16 ∨ t = 19 ∨ t = 36 ∨ t = 39
  by_cases h : dist (p+e) a = 1 ∨ D (dist (p+e) a ^ 2)
  · refine ⟨p+4*e, hv, ?_, ?_⟩
    · intro h1
      rw [h1] at H
      nlinarith [sq_nonneg (dist (p+e) a)]
    · change ¬ D (dist (p+4*e) a ^ 2)
      rw [H]
      unfold D at *
      rcases h with h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  · exact ⟨p+e, hu, fun h1 => h (.inl h1), fun h2 => h (.inr h2)⟩
#print axioms p188_escape

theorem p188_join_five (p188_five_residual : (
  let line (z d : ℂ) := (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)
  let aff (F : Finset (Finset ℂ)) (f : ℂ → ZMod 7) : Prop := ∀ z d : ℂ, line z d ∈ F → ‖d‖ = 1 → ∀ i : ℕ, i < 8 → f (z+(i:ℂ)*d) = f z + (i:ZMod 7)*(f (z+d)-f z)
  let monoEdge (f : ℂ → ZMod 7) (e : ℂ × ℂ) : Prop := f e.1 = f e.2
  let physical (F : Finset (Finset ℂ)) (e : ℂ × ℂ) : Prop := e.1 ∈ F.biUnion id ∧ e.2 ∈ F.biUnion id ∧ dist e.1 e.2 = 1
  let conic (F : Finset (Finset ℂ)) : Prop := ∃ u v : ℂ → ZMod 7, aff F u ∧ aff F v ∧
  ∀ e : ℂ × ℂ, physical F e → (u e.1-u e.2)^2 + (v e.1-v e.2)^2 = 1
  let forced (F : Finset (Finset ℂ)) : Prop := ∃ e : ℂ × ℂ, physical F e ∧ ∀ f : ℂ → ZMod 7, aff F f → monoEdge f e
  let hit (R : Finset ℂ) (F : Finset (Finset ℂ)) := ∀ A ∈ F, ∃ a ∈ A, a ∈ R
  let trans (Q : Finset ℂ) (F : Finset (Finset ℂ)) (R : Finset ℂ) :=
  R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧ hit R F
  ∀ Q : Finset ℂ,
  ¬ (∃ u : ℂ, ‖u‖=1 ∧ ∀ x ∈ Q, ∀ y ∈ Q, dist x y=1 →
  ∃ k : ℕ, 0 < k ∧ ∃ a b c d : ℤ,
  (k:ℝ)*((y-x)*u).re = (a:ℝ)+(b:ℝ)*Real.sqrt 3 ∧
  (k:ℝ)*((y-x)*u).im = (c:ℝ)+(d:ℝ)*Real.sqrt 3) →
  (∀ x ∈ Q, ∃ z d : ℂ, ‖d‖ = 1 ∧ (∀ i : ℕ, i < 8 → z + (i : ℂ) * d ∈ Q) ∧ ∃ i : ℕ, i < 8 ∧ z + (i : ℂ) * d = x) →
  ¬ (∃ T U : Finset ℂ, Q = T ∪ U ∧ T.card < Q.card ∧ U.card < Q.card ∧ ∀ x ∈ T, ∀ y ∈ U, dist x y ≠ 1) →
  ¬ (∃ c : ℂ → Bool, ∀ p ∈ Q, ∀ q ∈ Q, dist p q = 1 → c p ≠ c q) →
  ∀ F : Finset (Finset ℂ), F.Nonempty →
  (∀ A ∈ F, A ⊆ Q ∧ ∃ z d : ℂ, ‖d‖=1 ∧ A=line z d) →
  6 ≤ F.card →
  (∀ A ∈ F, ∃ R : Finset ℂ, trans Q (F.erase A) R ∧ Disjoint R A ∧
  (∀ x ∈ R, ∃ B ∈ F.erase A, B ∩ R = {x}) ∧
  4 ≤ (R.filter (fun x => ∃ a ∈ A, dist x a = 1)).card ∧
  (∀ a ∈ A, ∃ B ∈ F.erase A, a ∉ B ∧ (B ∩ R).Nonempty ∧ ∀ x ∈ B ∩ R, dist x a = 1)) →
  ¬ conic F → forced F → (∀ A ∈ F, ∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
    (∀ E ∈ F.erase A, ∃ r ∈ E, r ∈ R) →
    ∀ a ∈ A, ∃ S : Finset ℂ, S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      a ∈ S ∧ 5 ≤ S.card ∧ S.card < F.card ∧ ∃ C ∈ F.erase A, Disjoint C S ∧
        ∀ y ∈ C, ∃ s ∈ S, dist y s = 1) → ¬ (∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
    ∃ T : Finset (Finset ℂ), ∅ ∈ T ∧ ∀ S ∈ T,
      S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      S.card + (F.filter (fun B => Disjoint B S)).card ≤ F.card ∧
      ∃ B ∈ F, Disjoint B S ∧ (∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1) ∧
        ∀ b ∈ B, (∀ s ∈ S, dist b s ≠ 1) → b ∉ R ∧ insert b S ∈ T))) : (
  let line (z d : ℂ) := (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)
  let aff (F : Finset (Finset ℂ)) (f : ℂ → ZMod 7) : Prop := ∀ z d : ℂ, line z d ∈ F → ‖d‖ = 1 → ∀ i : ℕ, i < 8 → f (z+(i:ℂ)*d) = f z + (i:ZMod 7)*(f (z+d)-f z)
  let monoEdge (f : ℂ → ZMod 7) (e : ℂ × ℂ) : Prop := f e.1 = f e.2
  let physical (F : Finset (Finset ℂ)) (e : ℂ × ℂ) : Prop := e.1 ∈ F.biUnion id ∧ e.2 ∈ F.biUnion id ∧ dist e.1 e.2 = 1
  let conic (F : Finset (Finset ℂ)) : Prop := ∃ u v : ℂ → ZMod 7, aff F u ∧ aff F v ∧
  ∀ e : ℂ × ℂ, physical F e → (u e.1-u e.2)^2 + (v e.1-v e.2)^2 = 1
  let forced (F : Finset (Finset ℂ)) : Prop := ∃ e : ℂ × ℂ, physical F e ∧ ∀ f : ℂ → ZMod 7, aff F f → monoEdge f e
  let hit (R : Finset ℂ) (F : Finset (Finset ℂ)) := ∀ A ∈ F, ∃ a ∈ A, a ∈ R
  let trans (Q : Finset ℂ) (F : Finset (Finset ℂ)) (R : Finset ℂ) :=
  R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧ hit R F
  ∀ Q : Finset ℂ,
  ¬ (∃ u : ℂ, ‖u‖=1 ∧ ∀ x ∈ Q, ∀ y ∈ Q, dist x y=1 →
  ∃ k : ℕ, 0 < k ∧ ∃ a b c d : ℤ,
  (k:ℝ)*((y-x)*u).re = (a:ℝ)+(b:ℝ)*Real.sqrt 3 ∧
  (k:ℝ)*((y-x)*u).im = (c:ℝ)+(d:ℝ)*Real.sqrt 3) →
  (∀ x ∈ Q, ∃ z d : ℂ, ‖d‖ = 1 ∧ (∀ i : ℕ, i < 8 → z + (i : ℂ) * d ∈ Q) ∧ ∃ i : ℕ, i < 8 ∧ z + (i : ℂ) * d = x) →
  ¬ (∃ T U : Finset ℂ, Q = T ∪ U ∧ T.card < Q.card ∧ U.card < Q.card ∧ ∀ x ∈ T, ∀ y ∈ U, dist x y ≠ 1) →
  ¬ (∃ c : ℂ → Bool, ∀ p ∈ Q, ∀ q ∈ Q, dist p q = 1 → c p ≠ c q) →
  ∀ F : Finset (Finset ℂ), F.Nonempty →
  (∀ A ∈ F, A ⊆ Q ∧ ∃ z d : ℂ, ‖d‖=1 ∧ A=line z d) →
  6 ≤ F.card →
  (∀ A ∈ F, ∃ R : Finset ℂ, trans Q (F.erase A) R ∧ Disjoint R A ∧
  (∀ x ∈ R, ∃ B ∈ F.erase A, B ∩ R = {x}) ∧
  4 ≤ (R.filter (fun x => ∃ a ∈ A, dist x a = 1)).card ∧
  (∀ a ∈ A, ∃ B ∈ F.erase A, a ∉ B ∧ (B ∩ R).Nonempty ∧ ∀ x ∈ B ∩ R, dist x a = 1)) →
  ¬ conic F → forced F → ¬ (∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
    ∃ T : Finset (Finset ℂ), ∅ ∈ T ∧ ∀ S ∈ T,
      S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      S.card + (F.filter (fun B => Disjoint B S)).card ≤ F.card ∧
      ∃ B ∈ F, Disjoint B S ∧ (∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1) ∧
        ∀ b ∈ B, (∀ s ∈ S, dist b s ≠ 1) → b ∉ R ∧ insert b S ∈ T)) :=
by
  classical
  dsimp only
  intro Q h1 h2 h3 h4 F h5 h6 h7 h8 h9 h10 ht
  refine p188_five_residual Q h1 h2 h3 h4 F h5 h6 h7 h8 h9 h10 ?_ ht
  intro A ha R hr hi hh a hA
  obtain ⟨B, hb, hab, hbr, hnext⟩ := p188_seed_terminal Q F ht A ha R hr hi hh a hA
  obtain ⟨r, hrB, hrR⟩ := hh B hb
  obtain ⟨z, d, hd, hz⟩ := (h6 B (Finset.mem_erase.mp hb).2).2
  have hrd := hbr r hrB hrR
  rw [hz] at hrB
  obtain ⟨b, hbL, hba, hout⟩ := p188_escape a z d hd r hrB hrd
  have hbB : b ∈ B := by rw [hz]; exact hbL
  obtain ⟨S, hsq, hsr, hsi, hsa, hsb, hlt, C, hc, _, hcs, hcover⟩ := hnext b hbB hba
  refine ⟨S, hsq, hsr, hsi, hsa, ?_, hlt, C, hc, hcs, hcover⟩
  by_contra! hsmall
  obtain ⟨u, e, he, hu⟩ := (h6 C (Finset.mem_erase.mp hc).2).2
  have hmem : ∀ i : ℕ, i < 8 → u + (i:ℂ)*e ∈ C := by
    intro i h
    rw [hu]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h, rfl⟩
  have hdj := fun i h => Finset.disjoint_left.mp hcs (hmem i h)
  have hcv : ∀ i : ℕ, i < 8 → ∃ s ∈ S, dist s (u + (i:ℂ)*e) = 1 := by
    intro i h
    obtain ⟨s, hs, hs'⟩ := hcover _ (hmem i h)
    exact ⟨s, hs, (dist_comm _ _).trans hs'⟩
  have hne : b ≠ a := by
    intro h
    have : a ∈ B := by
      rw [hz, ← h]
      exact hbL
    contradiction
  have hdist := (blue188_trap u e S he hdj hcv (by omega)).2 b hsb a hsa hne
  exact hout (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hdist)
#print axioms p188_join_five

