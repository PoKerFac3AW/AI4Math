import BlueParityMirror
open Finset ArithmeticFunction BlueParityMirror
namespace BlueSemi
noncomputable section

theorem weight {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    W (p*q) = 2*Real.log p := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hpos := Nat.mul_pos hp0 hq0
  have hp1 := hp.one_lt
  let s : Finset (ℕ × ℕ) := {(1,p*q),(p,q)}
  have hs : s ⊆ (p*q).divisorsAntidiagonal := by
    intro x hx
    simp only [s, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [Nat.mem_divisorsAntidiagonal,hpos.ne']
  unfold W
  rw [← sum_subset hs]
  · have hlog : Real.log p ≤ Real.log q :=
      Real.log_le_log (by positivity) (by exact_mod_cast hle)

    have hneq : (1,p*q) ∉ ({(p,q)} : Finset (ℕ × ℕ)) := by simp [ne_of_lt hp1]
    have hl : L p = -1 := by
      change (liouville p : ℝ) = -1
      simp [liouville_apply hp.ne_zero,cardFactors_apply_prime hp]
    have hl1 : L 1 = 1 := by change (liouville 1 : ℝ) = 1; simp [liouville_apply_one]
    unfold s
    rw [sum_insert hneq, sum_singleton]
    simp only [hl1, hl, Nat.cast_one,Real.log_one, sub_zero,
      max_eq_left (sub_nonneg.mpr hlog), Nat.cast_mul,
      Real.log_mul (by positivity : (p:ℝ) ≠ 0) (by positivity : (q:ℝ) ≠ 0)]
    rw [max_eq_left (add_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Real.log_nonneg (by exact_mod_cast hq.one_le)))]
    ring
  · rintro ⟨a,b⟩ hmem hnot
    have h : a*b=p*q := (Nat.mem_divisorsAntidiagonal.mp hmem).1
    have hb : b ≠ 0 := by intro e; rw [e,mul_zero] at h; omega
    have he : b ≤ a := by
      rcases hp.dvd_mul.mp (show p ∣ a*b by rw [h]; exact dvd_mul_right _ _) with hpa|hpb
      · obtain ⟨k,rfl⟩ := hpa
        rw [mul_assoc] at h
        have ek := Nat.eq_of_mul_eq_mul_left hp0 h
        rcases (Nat.dvd_prime hq).mp (show b ∣ q by rw [← ek]; exact dvd_mul_left _ _) with h1|h2
        · have h3 : p*k ≠ 0 := by intro e; rw [h1,mul_one] at ek; subst k; omega
          omega
        · have hk : k = 1 := by rw [h2] at ek; exact Nat.eq_of_mul_eq_mul_right hq0 (by simpa)
          simp [s,hk,h2] at hnot
      · obtain ⟨k,rfl⟩ := hpb
        rw [mul_left_comm] at h
        have ek := Nat.eq_of_mul_eq_mul_left hp0 h
        rcases (Nat.dvd_prime hq).mp (show a ∣ q by rw [← ek]; exact dvd_mul_right _ _) with h1|h2
        · rw [h1,one_mul] at ek
          simp [s,h1,ek] at hnot
        · rw [h2] at ek
          have hk : k = 1 := Nat.eq_of_mul_eq_mul_left hq0 (by simpa)
          simpa [hk,h2] using hle
    have lg : Real.log b ≤ Real.log a :=
      Real.log_le_log (by positivity) (by exact_mod_cast he)
    simp [max_eq_right (sub_nonpos.mpr lg)]

theorem gap : (1:ℝ)/5 < 3 - 4*Real.log 2 := by linarith [Real.log_two_lt_d9]

#print axioms weight
#print axioms gap
end
end BlueSemi


namespace BlueSemi
open MeasureTheory
set_option maxHeartbeats 800000 in
theorem mass : (∫ u : ℝ in (0:ℝ)..1, 2*u/(2-u)) = 4*Real.log 2 - 2 := by
  let F := fun u : ℝ => -4 * Real.log (2-u) - 2*u
  have dh (u : ℝ) (hu : u ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt F (2*u/(2-u)) u := by
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hn : 2-u ≠ 0 := by linarith [hu.2]
    unfold F
    convert ((((hasDerivAt_id' u).const_sub 2).log hn).const_mul (-4)).sub
      ((hasDerivAt_id' u).const_mul 2) using 1
    field_simp
    ring
  have hi : ContinuousOn (fun u : ℝ => 2*u/(2-u)) (Set.uIcc 0 1) := by
    refine ContinuousOn.div (f := fun x : ℝ => 2*x) (g := fun x : ℝ => 2-x) (by fun_prop) (by fun_prop) ?_
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    linarith [hx.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dh hi.intervalIntegrable]
  norm_num [F]
  ring

#print axioms mass
end BlueSemi
