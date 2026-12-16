import Mathlib

theorem blue856_lift : (
 let HasEqualLcmTuple (k : ℕ) (A : Finset ℕ) : Prop :=
   ∃ S : Finset ℕ, S ⊆ A ∧ S.card = k ∧
     ∃ L : ℕ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.lcm a b = L;
 ∀ (N : ℕ) (A : Finset ℕ) (C : ℝ), A ⊆ Finset.Icc 1 N → ¬ HasEqualLcmTuple 3 A →
   (∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N → ¬ HasEqualLcmTuple 3 B →
      (∀ b ∈ B, Squarefree b) → (∑ b ∈ B, (b:ℝ)⁻¹) ≤ C) →
   (∑ n ∈ A, (n:ℝ)⁻¹) ≤ 2*C) := by
  classical
  have blue856_sqsum : ∀ N : ℕ, (∑ a ∈ Finset.Icc 1 N, ((a:ℝ)^2)⁻¹) ≤ 2 := by
    intro N
    have H : ∀ n : ℕ, (∑ a ∈ Finset.Icc 1 n, ((a:ℝ)^2)⁻¹) ≤ 2 - (n:ℝ)⁻¹ := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        have he : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [he, Finset.sum_insert (by simp)]
        by_cases h : n = 0
        · subst n
          norm_num
        have hp : (0:ℝ) < (n:ℝ) := by positivity
        have hh : (((n:ℝ)+1)^2)⁻¹ ≤ (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹ := by
          field_simp
          nlinarith
        push_cast
        linarith
    exact (H N).trans (sub_le_self _ (by positivity))
  intro T N A C hA hf H
  have hC : 0 ≤ C := by
    have he : ¬ T 3 ∅ := by
      rintro ⟨S,hs,hc,_⟩
      have h0 := Finset.card_le_card hs
      simp [hc] at h0
    simpa using H ∅ (Finset.empty_subset _) he (by simp)
  have hb : ∀ n : ℕ, ∃ a b : ℕ, a^2*b = n ∧ Squarefree b :=
    fun n => exists_sq_mul_squarefree n
  choose a b he hsq using hb
  have hi (n : ℕ) (hn : n ∈ A) : a n ∈ Finset.Icc 1 N ∧ b n ∈ Finset.Icc 1 N := by
    obtain ⟨hp,hu⟩ := Finset.mem_Icc.mp (hA hn)
    have hh := he n
    have ha : 0 < a n := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hh; omega)
    have hh' : 0 < b n := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hh; omega)
    have ha' := Nat.le_of_dvd hp (show a n ∣ n by
      exact ⟨a n*b n, by rw [← mul_assoc,← sq]; exact hh.symm⟩)
    have hb' := Nat.le_of_dvd hp (show b n ∣ n by
      exact ⟨a n^2, by rw [Nat.mul_comm]; exact hh.symm⟩)
    exact ⟨Finset.mem_Icc.mpr ⟨ha,ha'.trans hu⟩,Finset.mem_Icc.mpr ⟨hh',hb'.trans hu⟩⟩
  have sub (i : ℕ) (hi' : i ∈ Finset.Icc 1 N) :
      (∑ n ∈ A.filter (fun n => a n = i), (n:ℝ)⁻¹) ≤ ((i:ℝ)^2)⁻¹*C := by
    let F := A.filter (fun n => a n = i)
    let B := F.image b
    have hF (n : ℕ) (hn : n ∈ F) : i^2*b n = n := by
      rw [← (Finset.mem_filter.mp hn).2]
      exact he n
    have hB (x : ℕ) (hx : x ∈ B) : x ∈ Finset.Icc 1 N ∧ Squarefree x ∧ i^2*x ∈ A := by
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
      have hs := (Finset.mem_filter.mp hn).1
      exact ⟨(hi n hs).2, hsq n, by rw [hF n hn]; exact hs⟩
    have hf' : ¬ T 3 B := by
      rintro ⟨S,hS,hcard,L,hL⟩
      apply hf
      refine ⟨S.image (fun x => i^2*x), ?_, ?_, i^2*L, ?_⟩
      · intro n hn
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
        exact (hB x (hS hx)).2.2
      · have hpos : 0 < i := (Finset.mem_Icc.mp hi').1
        rw [Finset.card_image_of_injective _ (mul_right_injective₀ (by positivity : i^2 ≠ 0))]
        exact hcard
      · intro x hx y hy hne
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
        rw [Nat.lcm_mul_left,hL u hu v hv (by rintro rfl; contradiction)]
    have hsum := H B (fun x hx => (hB x hx).1) hf' (fun x hx => (hB x hx).2.1)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((i:ℝ)^2)⁻¹))
    have hin : Set.InjOn b (F : Set ℕ) := by
      intro x hx y hy hxy
      exact (hF x hx).symm.trans ((congrArg (fun z => i^2*z) hxy).trans (hF y hy))
    unfold B
    rw [Finset.sum_image hin, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have ht : (i:ℝ)^2 * (b n:ℝ) = n := by exact_mod_cast hF n hn
    rw [← ht, mul_inv]
  rw [← Finset.sum_fiberwise_of_maps_to (s:=A) (t:=Finset.Icc 1 N) (g:=a) (fun n hn => (hi n hn).1) (fun n => (n:ℝ)⁻¹)]
  refine le_trans (Finset.sum_le_sum sub) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (blue856_sqsum N) hC
