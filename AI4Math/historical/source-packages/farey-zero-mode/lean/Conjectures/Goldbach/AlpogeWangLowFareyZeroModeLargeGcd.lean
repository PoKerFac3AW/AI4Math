import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators Classical

theorem Conjectures.Goldbach.AlpogeWangLowFareyZeroModeLargeGcd : (
by
  classical
  exact
    ∀ (D f K : ℕ) (B : ℝ) (γ : ℕ → ℂ),
      0 < D → 0 < f → 0 < K → 0 ≤ B →
      (∀ d ∈ Finset.Ioc D (2*D), ‖γ d‖ ≤ B) →
      ‖∑ d₁ ∈ Finset.Ioc D (2*D),
        ∑ d₂ ∈ (Finset.Ioc D (2*D)).filter
          (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f),
          ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ)*(d₂ : ℂ))) * γ d₁ * star (γ d₂)‖ ≤
        4 * B^2 * (f.divisors.card : ℝ) / (K : ℝ)
) := by
  classical
  intro D f K B γ hD hf hK hB hγ
  let S := Finset.Ioc D (2*D)
  let W := (S ×ˢ S).filter (fun z : ℕ × ℕ => K < Nat.gcd z.1 z.2 ∧ Nat.gcd z.1 z.2 ∣ f)
  let G := f.divisors.filter (fun g => K < g)
  let F (z : ℕ × ℕ) := ((Nat.gcd z.1 z.2 : ℂ)/((z.1:ℂ)*(z.2:ℂ)))*γ z.1*star (γ z.2)
  have eqSum : (∑ d₁ ∈ S, ∑ d₂ ∈ S.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f),
      ((Nat.gcd d₁ d₂ : ℂ)/((d₁:ℂ)*(d₂:ℂ)))*γ d₁*star (γ d₂)) = ∑ z ∈ W,F z := by
    dsimp only [W,F]
    rw [Finset.sum_filter,Finset.sum_product]
    simp_rw [Finset.sum_filter]
  change ‖(∑ d₁ ∈ S, ∑ d₂ ∈ S.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f),
      ((Nat.gcd d₁ d₂ : ℂ)/((d₁:ℂ)*(d₂:ℂ)))*γ d₁*star (γ d₂))‖ ≤ _
  rw [eqSum]
  have hDR : (0:ℝ)<D := by exact_mod_cast hD
  have hKR : (0:ℝ)<K := by exact_mod_cast hK
  have hmaps : ∀ z ∈ W, Nat.gcd z.1 z.2 ∈ G := by
    intro z hz
    obtain ⟨_,hk,hdiv⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv,hf.ne'⟩,hk⟩
  have hcar (g : ℕ) (hg : 0 < g) :
      (((S.filter (fun d => g ∣ d)).card : ℕ):ℝ) ≤ 2*(D:ℝ)/g := by
    let T := S.filter (fun d => g ∣ d)
    have hmaps' : Set.MapsTo (fun d : ℕ => d/g) T (Finset.Ioc 0 ((2*D)/g)) := by
      intro d hd
      change d ∈ T at hd
      obtain ⟨hdS,hgd⟩ := Finset.mem_filter.mp hd
      have hdI : d ∈ Finset.Ioc D (2*D) := hdS
      obtain ⟨hdD,hdU⟩ := Finset.mem_Ioc.mp hdI
      have hp := Nat.div_mul_cancel hgd
      have hpos : 0 < d/g := by
        by_contra! he
        rw [Nat.eq_zero_of_le_zero he,zero_mul] at hp
        omega
      exact Finset.mem_Ioc.mpr ⟨hpos,Nat.div_le_div_right hdU⟩
    have hinj : (T : Set ℕ).InjOn (fun d : ℕ => d/g) := by
      intro a ha b hb he
      change a ∈ T at ha
      change b ∈ T at hb
      have hda := Nat.div_mul_cancel (Finset.mem_filter.mp ha).2
      have hdb := Nat.div_mul_cancel (Finset.mem_filter.mp hb).2
      exact hda.symm.trans (congrArg (fun n : ℕ => n*g) he |>.trans hdb)
    have hh := Finset.card_le_card_of_injOn _ hmaps' hinj
    rw [Nat.card_Ioc,tsub_zero] at hh
    calc
      _ ≤ (((2*D)/g:ℕ):ℝ) := by exact_mod_cast hh
      _ ≤ _ := by simpa only [Nat.cast_mul,Nat.cast_ofNat]
        using (Nat.cast_div_le (m:=2*D) (n:=g) (α:=ℝ))
  have hEach (g : ℕ) (hgG : g ∈ G) :
      (∑ z ∈ W.filter (fun z => Nat.gcd z.1 z.2 = g), ‖F z‖) ≤ 4*B^2/(K:ℝ) := by
    let T := S.filter (fun d => g ∣ d)
    let U := W.filter (fun z => Nat.gcd z.1 z.2=g)
    have hKg : K < g := (Finset.mem_filter.mp hgG).2
    have hg : 0 < g := hK.trans hKg
    have hgR : (0:ℝ)<g := by exact_mod_cast hg
    have hgKR : (K:ℝ) ≤ g := by exact_mod_cast hKg.le
    have hUinfo (z : ℕ × ℕ) (hz : z ∈ U) : z.1 ∈ S ∧ z.2 ∈ S ∧ Nat.gcd z.1 z.2=g := by
      obtain ⟨hzW,he⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzSS,_⟩ := Finset.mem_filter.mp hzW
      exact ⟨(Finset.mem_product.mp hzSS).1,(Finset.mem_product.mp hzSS).2,he⟩
    have hsub : U ⊆ T ×ˢ T := by
      intro z hz
      obtain ⟨h₁,h₂,he⟩ := hUinfo z hz
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h₁,he ▸ Nat.gcd_dvd_left _ _⟩,
        Finset.mem_filter.mpr ⟨h₂,he ▸ Nat.gcd_dvd_right _ _⟩⟩
    have hc : (U.card:ℝ) ≤ (2*(D:ℝ)/g)^2 := by
      have h := Finset.card_le_card hsub
      rw [Finset.card_product] at h
      have hreal : (U.card:ℝ) ≤ (T.card:ℝ)^2 := by
        rw [pow_two]
        exact_mod_cast h
      exact hreal.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hcar g hg) 2)
    let A := (g:ℝ)*B^2/(D:ℝ)^2
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hterm : ∀ z ∈ U, ‖F z‖ ≤ A := by
      intro z hz
      obtain ⟨h₁,h₂,he⟩ := hUinfo z hz
      have hd₁N : D ≤ z.1 := ((Finset.mem_Ioc.mp h₁).1).le
      have hd₂N : D ≤ z.2 := ((Finset.mem_Ioc.mp h₂).1).le
      have hd₁ : (D:ℝ) ≤ z.1 := by exact_mod_cast hd₁N
      have hd₂ : (D:ℝ) ≤ z.2 := by exact_mod_cast hd₂N
      have hd₁p : (0:ℝ)<z.1 := hDR.trans_le hd₁
      have hd₂p : (0:ℝ)<z.2 := hDR.trans_le hd₂
      have hdd : (D:ℝ)^2 ≤ (z.1:ℝ)*(z.2:ℝ) := by
        rw [pow_two]
        exact mul_le_mul hd₁ hd₂ hDR.le hd₁p.le
      dsimp only [F,A]
      rw [norm_mul,norm_mul,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
        Complex.norm_natCast,norm_star,he]
      have hgD : (g:ℝ)/((z.1:ℝ)*(z.2:ℝ)) ≤ (g:ℝ)/(D:ℝ)^2 :=
        div_le_div_of_nonneg_left hgR.le (by positivity) hdd
      calc
        _ ≤ ((g:ℝ)/(D:ℝ)^2)*B*B :=
          mul_le_mul (mul_le_mul hgD (hγ _ h₁) (norm_nonneg _) (by positivity))
            (hγ _ h₂) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    change (∑ z ∈ U, ‖F z‖) ≤ _
    calc
      _ ≤ ∑ _z ∈ U,A := Finset.sum_le_sum hterm
      _ = (U.card:ℝ)*A := by simp
      _ ≤ (2*(D:ℝ)/g)^2*A := mul_le_mul_of_nonneg_right hc hA
      _ = 4*B^2/(g:ℝ) := by
        dsimp only [A]
        field_simp
        <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hKR hgKR
  calc
    _ ≤ ∑ z ∈ W,‖F z‖ := norm_sum_le _ _
    _ = ∑ g ∈ G,∑ z ∈ W.filter (fun z => Nat.gcd z.1 z.2=g), ‖F z‖ :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun z => ‖F z‖)).symm
    _ ≤ ∑ _g ∈ G,4*B^2/(K:ℝ) := Finset.sum_le_sum hEach
    _ = (G.card:ℝ)*(4*B^2/(K:ℝ)) := by simp
    _ ≤ (f.divisors.card:ℝ)*(4*B^2/(K:ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ = _ := by ring
