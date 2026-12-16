import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
private theorem p364_two_coprime_powers {G : Type*} [CommGroup G] {v : G} {a b : ℕ}
    (hc : Nat.Coprime a b) (ha : v ^ a = 1) (hb : v ^ b = 1) : v = 1 := by
  apply orderOf_eq_one_iff.mp
  have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  change a.gcd b = 1 at hc
  rw [hc] at h
  exact Nat.dvd_one.mp h
theorem p364_twisted_frobenius_orientation_injective
    {G : Type*} [CommGroup G] (x y t : G) (a p : ℕ)
    (e f : Bool) (hp : 1 ≤ p)
    (hx : x^p=t*(if e then x else x⁻¹))
    (hy : y^p=t*(if f then y else y⁻¹))
    (hs : x^a=y^a) (hn : y^a ≠ (y^a)⁻¹)
    (hc : Nat.Coprime a (if f then p-1 else p+1)) :
    x=y := by
  have ht : (x^p)^a=(y^p)^a := by
    calc
      (x^p)^a = (x^a)^p := by rw [←pow_mul,←pow_mul,Nat.mul_comm p a]
      _ = (y^a)^p := by rw [hs]
      _ = (y^p)^a := by rw [←pow_mul,←pow_mul,Nat.mul_comm a p]
  have hz : (x/y)^a=1 := by rw [div_pow,hs]; simp
  have hsign : e=f := by
    cases e <;> cases f
    · rfl
    · simp only [hx,hy, Bool.false_eq_true, ite_false, ite_true, mul_pow, inv_pow, hs] at ht
      exact (hn (mul_left_cancel ht).symm).elim
    · simp only [hx,hy, Bool.false_eq_true, ite_false, ite_true, mul_pow, inv_pow, hs] at ht
      exact (hn (mul_left_cancel ht)).elim
    · rfl
  subst e
  by_cases hf : f
  · simp [hf] at hx hy hc
    have hj : (x/y)^p=x/y := by
      rw [div_pow,hx,hy]
      simp
    have hq : (x/y)^(p-1)=1 := by
      apply mul_right_cancel (b:=x/y)
      rw [←pow_succ,Nat.sub_add_cancel hp,hj,one_mul]
    have hab := p364_two_coprime_powers hc hz hq
    simpa using congrArg (· * y) hab
  · simp [hf] at hx hy hc
    have hj : (x/y)^p=(x/y)⁻¹ := by
      rw [div_pow,hx,hy]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      simp [mul_assoc,mul_left_comm]
    have hq : (x/y)^(p+1)=1 := by rw [pow_succ,hj]; simp
    have hab := p364_two_coprime_powers hc hz hq
    simpa using congrArg (· * y) hab
theorem p364_twisted_frobenius_reciprocal_injective
    {G : Type*} [CommGroup G] (x y t : G) (a p : ℕ)
    (e f : Bool) (hp : 1 ≤ p) (ht : t⁻¹=t)
    (hx : x^p=t*(if e then x else x⁻¹))
    (hy : y^p=t*(if f then y else y⁻¹))
    (hs : x^a=y^a ∨ x^a=(y^a)⁻¹)
    (hn : y^a ≠ (y^a)⁻¹)
    (hc : Nat.Coprime a (if f then p-1 else p+1)) :
    x=y ∨ x=y⁻¹ := by
  rcases hs with h|h
  · exact Or.inl (p364_twisted_frobenius_orientation_injective x y t a p e f hp hx hy h hn hc)
  · have hi : (y⁻¹)^p=t*(if f then y⁻¹ else (y⁻¹)⁻¹) := by
      rw [inv_pow,hy,mul_inv_rev,ht]
      cases f <;> simp [mul_comm]
    have hm : (y⁻¹)^a ≠ ((y⁻¹)^a)⁻¹ := by
      intro he
      exact hn (by simpa using he.symm)
    have h' : x^a=(y⁻¹)^a := by rw [inv_pow]; exact h
    exact Or.inr (p364_twisted_frobenius_orientation_injective x (y⁻¹) t a p e f hp hx hi h' hm hc)
theorem p364_normalized_quadratic_frobenius {K : Type*} [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (u d c : K)
    (hc2 : c^2=2) (h2 : (2:K) ≠ 0)
    (hd : d^2=u^2-2) (hu : u^p=u) :
    ∃ w : Kˣ, ∃ e : Bool,
      (w:K)=(u+d)/c ∧ (↑w⁻¹:K)=(u-d)/c ∧
      (w:K)+(↑w⁻¹:K)=c*u ∧
      ((w:K)^p=(c/c^p)*(if e then (w:K) else (↑w⁻¹:K))) ∧
      (e=true ↔ d^p=d) := by
  have hc0 : c≠0 := by
    intro h
    apply h2
    simpa [h] using hc2.symm
  have hprod : (u+d)*(u-d)=c^2 := by linear_combination -hd-hc2
  have hunit : ((u+d)/c)*((u-d)/c)=1 := by
    rw [div_mul_div_comm,hprod,←pow_two,div_self (pow_ne_zero 2 hc0)]
  have hunit' : ((u-d)/c)*((u+d)/c)=1 := (mul_comm _ _).trans hunit
  let w : Kˣ := ⟨(u+d)/c,(u-d)/c,hunit,hunit'⟩
  have hw : (w:K)=(u+d)/c := rfl
  have hwi : (↑w⁻¹:K)=(u-d)/c := rfl
  have hsum : (w:K)+(↑w⁻¹:K)=c*u := by
    rw [hw,hwi,←add_div]
    symm
    apply (eq_div_iff hc0).mpr
    linear_combination u*hc2
  have h2p : (2:K)^p=2 := by
    simpa only [one_add_one_eq_two,one_pow] using add_pow_char (1:K) 1 p
  have hdp2 : (d^p)^2=d^2 := by
    rw [pow_right_comm,hd,sub_pow_char,pow_right_comm u 2 p,hu,h2p]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdp2 with hs|hs
  · refine ⟨w,true,hw,hwi,hsum,?_,by simp [hs]⟩
    change (w:K)^p=(c/c^p)*(w:K)
    rw [hw,div_pow,add_pow_char,hu,hs]
    field_simp [hc0]
  · by_cases he : d^p=d
    · refine ⟨w,true,hw,hwi,hsum,?_,by simp [he]⟩
      change (w:K)^p=(c/c^p)*(w:K)
      rw [hw,div_pow,add_pow_char,hu,he]
      field_simp [hc0]
    · refine ⟨w,false,hw,hwi,hsum,?_,by simp [he]⟩
      change (w:K)^p=(c/c^p)*(↑w⁻¹:K)
      rw [hw,hwi,div_pow,add_pow_char,hu,hs]
      field_simp [hc0]; ring
theorem p364_trace_fiber_two_roots {K : Type*} [Field K] (x y : Kˣ)
    (h : (x:K)+(↑x⁻¹:K)=(y:K)+(↑y⁻¹:K)) :
    x=y ∨ x=y⁻¹ := by
  have hx : (x:K)≠0 := x.ne_zero
  have hy : (y:K)≠0 := y.ne_zero
  simp only [Units.val_inv_eq_inv_val] at h ⊢
  have hp : ((x:K)-(y:K))*((x:K)-(y:K)⁻¹)=(x:K)*((x:K)+(x:K)⁻¹-((y:K)+(y:K)⁻¹)) := by
    field_simp [hx,hy]; ring
  rw [h,sub_self,mul_zero] at hp
  rcases mul_eq_zero.mp hp with h | h
  · exact Or.inl (Units.ext (sub_eq_zero.mp h))
  · exact Or.inr (Units.ext (by simpa only [Units.val_inv_eq_inv_val] using sub_eq_zero.mp h))
theorem p364_finite_field_twisted_trace_injective {K : Type*} [Field K]
    (x y t : Kˣ) (a p : ℕ) (e f : Bool) (hp : 1 ≤ p) (ht : t⁻¹=t)
    (hx : x^p=t*(if e then x else x⁻¹))
    (hy : y^p=t*(if f then y else y⁻¹))
    (hc : Nat.Coprime a (if f then p-1 else p+1))
    (c : K) (hc2 : c^2=2) (h2 : (2:K)≠0)
    (hxa : (↑(x^a):K)+(↑((x^a)⁻¹):K) = -c)
    (hya : (↑(y^a):K)+(↑((y^a)⁻¹):K) = -c) :
    (x:K)+(↑x⁻¹:K)=(y:K)+(↑y⁻¹:K) := by
  have hn : y^a ≠ (y^a)⁻¹ := by
    intro h
    let z : K := (↑(y^a):K)
    have hz1 : z*z=1 := by
      have hh : (y^a)*(y^a)=1 := by nth_rw 2 [h]; simp
      exact congrArg (fun w : Kˣ => (w:K)) hh
    have hz2 : z+z=-c := by rw [←h] at hya; exact hya
    have hf : (2:K)=0 := by
      linear_combination (2*z-c)*hz2-4*hz1+hc2
    exact h2 hf
  have hs := p364_trace_fiber_two_roots (x^a) (y^a) (hxa.trans hya.symm)
  rcases p364_twisted_frobenius_reciprocal_injective x y t a p e f hp ht hx hy hs hn hc with h|h
  · rw [h]
  · rw [h,inv_inv,add_comm]
theorem p364_quadratic_frobenius_root_glue {K : Type*} [Field K] [DecidableEq K] (p a : ℕ)
    [Fact p.Prime] [CharP K p] (u d s c : K)
    (hc2 : c^2=2) (h2 : (2:K)≠0)
    (hd : d^2=u^2-2) (hs : s^2=-1) (hu : u^p=u)
    (hc : Nat.Coprime a (if s^p=s then p-1 else p+1))
    (tau : K) (htau : tau^2=2)
    (ha : ((u+d)/c)^a+((u-d)/c)^a=-tau)
    (hb : ((-1+s)/c)^a+((-1-s)/c)^a=-tau) :
    u=-1 := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hc0 : c≠0 := by
    intro h
    apply h2
    simpa [h] using hc2.symm
  have hneg : (-1:K)^p=-1 := by
    simpa [hp.ne_zero] using sub_pow_char (0:K) 1 (p:=p)
  have hs' : s^2=(-1:K)^2-2 := by rw [hs]; ring
  obtain ⟨x,e,hx,hxi,hTrX,hXp,_⟩ := p364_normalized_quadratic_frobenius p u d c hc2 h2 hd hu
  obtain ⟨y,f,hy,hyi,hTrY,hYp,hf⟩ := p364_normalized_quadratic_frobenius p (-1) s c hc2 h2 hs' hneg
  let t : Kˣ := Units.mk0 (c/c^p) (div_ne_zero hc0 (pow_ne_zero _ hc0))
  have h2p : (2:K)^p=2 := by
    simpa only [one_add_one_eq_two,one_pow] using add_pow_char (1:K) 1 p
  have hcp : (c^p)^2=c^2 := by rw [pow_right_comm,hc2,h2p]
  have htt : t*t=1 := by
    apply Units.ext
    change (c/c^p)*(c/c^p)=1
    rw [←pow_two,div_pow,hcp,div_self (pow_ne_zero 2 hc0)]
  have ht : t⁻¹=t := by
    calc
      t⁻¹=t⁻¹*1 := by simp
      _=t⁻¹*(t*t) := by rw [htt]
      _=t := by simp [←mul_assoc]
  have hX : x^p=t*(if e then x else x⁻¹) := by
    apply Units.ext
    cases e <;> simpa [t] using hXp
  have hY : y^p=t*(if f then y else y⁻¹) := by
    apply Units.ext
    cases f <;> simpa [t] using hYp
  have hCa : Nat.Coprime a (if f then p-1 else p+1) := by simpa only [hf] using hc
  have hXa : (↑(x^a):K)+(↑((x^a)⁻¹):K) = -tau := by
    rw [←inv_pow,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,hx,hxi]
    exact ha
  have hYa : (↑(y^a):K)+(↑((y^a)⁻¹):K) = -tau := by
    rw [←inv_pow,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,hy,hyi]
    exact hb
  have h := p364_finite_field_twisted_trace_injective x y t a p e f hp1 ht hX hY hCa tau htau h2 hXa hYa
  rw [hTrX,hTrY] at h
  exact mul_left_cancel₀ hc0 h
theorem p364_normalized_dickson_trace {R : Type*} [CommRing R]
    (u c x y : R) (hc : c^2=2) (hxy : x*y=1) (hadd : x+y=c*u)
    (F : ℕ → R) (h0 : F 0=u) (h1 : F 1=2*u^3-3*u)
    (hr : ∀ n, F (n+2)=2*(u^2-1)*F (n+1)-F n) :
    ∀ n, x^(2*n+1)+y^(2*n+1)=c*F n := by
  have hcoef : x^2+y^2=2*(u^2-1) := by
    linear_combination (x+y+c*u)*hadd-2*hxy+u^2*hc
  have hmul : x^2*y^2=1 := by rw [←mul_pow,hxy,one_pow]
  have hrec (n : ℕ) : x^(2*(n+2)+1)+y^(2*(n+2)+1)=
        (x^2+y^2)*(x^(2*(n+1)+1)+y^(2*(n+1)+1))-(x^(2*n+1)+y^(2*n+1)) := by
    rw [show 2*(n+2)+1=(2*n+1)+4 by omega,
        show 2*(n+1)+1=(2*n+1)+2 by omega]
    rw [pow_add x (2*n+1) 4,pow_add y (2*n+1) 4,
        pow_add x (2*n+1) 2,pow_add y (2*n+1) 2]
    linear_combination -(x^(2*n+1)+y^(2*n+1))*hmul
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simpa [h0] using hadd
  | one =>
    norm_num only [Nat.reduceMul,Nat.reduceAdd]
    rw [h1]
    calc
      _ = (x+y)^3-3*(x*y)*(x+y) := by ring
      _ = _ := by
        rw [hadd,hxy]
        linear_combination c*u^3*hc
  | more n ih0 ih1 =>
    rw [hrec,ih1,ih0,hcoef,hr]
    ring
def p364_int_dickson (u : ℤ) : ℕ → ℤ
  | 0 => u
  | 1 => 2*u^3-3*u
  | n+2 => 2*(u^2-1)*p364_int_dickson u (n+1)-p364_int_dickson u n
theorem p364_int_dickson_minus_one (n : ℕ) (hn : n%4=0 ∨ n%4=3) :
    p364_int_dickson (-1) n = -1 := by
  suffices h : ∀ j, p364_int_dickson (-1) j =
       (if j%4=0 ∨ j%4=3 then -1 else 1) by simpa [hn] using h n
  intro j
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j ih0 ih1 =>
    rw [p364_int_dickson]
    norm_num
    rw [ih0]
    by_cases hb : j%4=0 ∨ j%4=3
    · have hnb : ¬ ((j+2)%4=0 ∨ (j+2)%4=3) := by omega
      simp [hb,hnb]
    · have hnb : (j+2)%4=0 ∨ (j+2)%4=3 := by omega
      simp [hb,hnb]
theorem p364_quadratic_trace_from_integral_recurrence {K : Type*} [Field K]
    (u : ℤ) (c d : K) (hc : c^2=2) (h2 : (2:K)≠0)
    (hd : d^2=(u:K)^2-2)
    (F : ℕ → ℤ) (h0 : F 0=u) (h1 : F 1=2*u^3-3*u)
    (hr : ∀ n, F (n+2)=2*(u^2-1)*F (n+1)-F n) (n : ℕ) :
    (((u:K)+d)/c)^(2*n+1)+(((u:K)-d)/c)^(2*n+1)=c*(F n:K) := by
  have hc0 : c≠0 := by
    intro h
    apply h2
    simpa [h] using hc.symm
  have hp : ((u:K)+d)*((u:K)-d)=c^2 := by linear_combination -hd-hc
  have hxy : (((u:K)+d)/c)*(((u:K)-d)/c)=1 := by
    rw [div_mul_div_comm,hp,←pow_two,div_self (pow_ne_zero 2 hc0)]
  have ha : (((u:K)+d)/c)+(((u:K)-d)/c)=c*(u:K) := by
    rw [←add_div]
    symm
    apply (eq_div_iff hc0).mpr
    linear_combination (u:K)*hc
  exact p364_normalized_dickson_trace (u:K) c _ _ hc hxy ha
    (fun j => (F j:K))
    (congrArg (fun z : ℤ => (z:K)) h0)
    (by simpa using congrArg (fun z : ℤ => (z:K)) h1)
    (fun j => by simpa using congrArg (fun z : ℤ => (z:K)) (hr j)) n
theorem p364_normtrace_of_dickson_cast {R : Type*} [CommRing R]
    (u:ℤ) (c x y : R) (hc : c^2=2) (hxy : x*y=1)
    (hadd : x+y=c*(u:R)) (n : ℕ) :
    x^(2*n+1)+y^(2*n+1)=c*(p364_int_dickson u n:R) := by
  apply p364_normalized_dickson_trace (u:R) c x y hc hxy hadd
    (fun j => (p364_int_dickson u j:R)) _ _ _ n
  · rfl
  · simp [p364_int_dickson]
  · intro j
    rw [p364_int_dickson]
    push_cast
    rfl
theorem p364_int_dickson_composition (u : ℤ) (hu : 2≤u) (m n : ℕ) :
    p364_int_dickson u (2*m*n+m+n)=p364_int_dickson (p364_int_dickson u n) m := by
  let U : ℝ := u
  let c : ℝ := Real.sqrt 2
  let d : ℝ := Real.sqrt (U^2-2)
  have hU : 2≤ U := by dsimp [U]; exact_mod_cast hu
  have hc : c^2=2 := Real.sq_sqrt (by norm_num)
  have hd : d^2=U^2-2 := Real.sq_sqrt (by have hh := mul_nonneg (sub_nonneg.mpr hU) (show 0≤ U+2 by linarith); nlinarith)
  have hc0 : c≠0 := by
    intro hz
    rw [hz] at hc
    norm_num at hc
  let x : ℝ := (U+d)/c
  let y : ℝ := (U-d)/c
  have hprod0 : (U+d)*(U-d)=c^2 := by linear_combination -hd-hc
  have hprod : x*y=1 := by
    dsimp only [x,y]
    rw [div_mul_div_comm,hprod0,←pow_two,div_self (pow_ne_zero 2 hc0)]
  have hsum : x+y=c*(u:ℝ) := by
    dsimp only [x,y]
    rw [←add_div]
    symm
    apply (eq_div_iff hc0).mpr
    change c*U*c=U+d+(U-d)
    linear_combination U*hc
  have hn := p364_normtrace_of_dickson_cast u c x y hc hprod hsum n
  have hp : x^(2*n+1)*y^(2*n+1)=1 := by rw [←mul_pow,hprod,one_pow]
  have hnm := p364_normtrace_of_dickson_cast (p364_int_dickson u n) c
    (x^(2*n+1)) (y^(2*n+1)) hc hp hn m
  have hall := p364_normtrace_of_dickson_cast u c x y hc hprod hsum (2*m*n+m+n)
  have he : 2*(2*m*n+m+n)+1=(2*n+1)*(2*m+1) := by ring
  rw [he,pow_mul,pow_mul] at hall
  have hreal := mul_left_cancel₀ hc0 (hall.symm.trans hnm)
  exact_mod_cast hreal
def p364_dickson_dd (u v : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 2*(u^2+u*v+v^2)-3
  | n+2 => 2*(u^2-1)*p364_dickson_dd u v (n+1) +
      2*(u+v)*p364_int_dickson v (n+1) - p364_dickson_dd u v n
theorem p364_dickson_divided_difference (u v : ℤ) :
    ∀ n, p364_int_dickson u n - p364_int_dickson v n=(u-v)*p364_dickson_dd u v n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [p364_int_dickson,p364_dickson_dd]
  | one => simp only [p364_int_dickson,p364_dickson_dd]; ring
  | more j i0 i1 =>
    rw [p364_dickson_dd,p364_int_dickson,p364_int_dickson]
    linear_combination 2*(u^2-1)*i1-i0
theorem p364_dickson_baseline_all (n : ℕ) :
    p364_int_dickson (-1) n = (if n%4=0 ∨ n%4=3 then -1 else 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j ih0 ih1 =>
    rw [p364_int_dickson]
    norm_num
    rw [ih0]
    by_cases hb : j%4=0 ∨ j%4=3
    · have hnb : ¬ ((j+2)%4=0 ∨ (j+2)%4=3) := by omega
      simp [hb,hnb]
    · have hnb : (j+2)%4=0 ∨ (j+2)%4=3 := by omega
      simp [hb,hnb]
theorem p364_dickson_dd_baseline_all (n : ℕ) :
    p364_dickson_dd (-1) (-1) n =
      (if n%4=0 ∨ n%4=1 then (2*(n:ℤ)+1) else -(2*(n:ℤ)+1)) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j ih0 ih1 =>
    rw [p364_dickson_dd,p364_dickson_baseline_all,ih0]
    norm_num
    split <;> split <;> split <;> omega
theorem p364_dickson_dd_mod_congr {q u v : ℤ} (h : u ≡ v [ZMOD q]) :
    ∀ n, p364_dickson_dd u (-1) n ≡ p364_dickson_dd v (-1) n [ZMOD q] := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact Int.ModEq.refl _
  | one =>
    simp only [p364_dickson_dd]
    exact ((Int.ModEq.refl 2).mul (((h.pow 2).add (h.mul (Int.ModEq.refl (-1)))).add (Int.ModEq.refl _))).sub (Int.ModEq.refl 3)
  | more j ih0 ih1 =>
    simp only [p364_dickson_dd]
    exact (((Int.ModEq.refl 2).mul ((h.pow 2).sub (Int.ModEq.refl 1))).mul ih1 |>.add
      (((Int.ModEq.refl 2).mul (h.add (Int.ModEq.refl (-1)))).mul (Int.ModEq.refl _))).sub ih0
theorem p364_nat_left_square_of_coprime {a b : ℕ} (hc : a.Coprime b)
    (hs : IsSquare (a*b)) : IsSquare a := by
  by_cases ha : a=0
  · subst a
    exact ⟨0,by simp⟩
  by_cases hb : b=0
  · subst b
    have ha1 := (Nat.coprime_zero_right a).mp hc
    subst a
    exact ⟨1,by simp⟩
  apply Nat.isSquare_iff_even_factorization.mpr
  intro p hp
  by_cases hpa : p∣a
  · have hpb : ¬ p∣b := fun h =>
        (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,h⟩) hc
    have hh := Nat.isSquare_iff_even_factorization.mp hs p hp
    simpa [Nat.factorization_mul ha hb,Nat.factorization_eq_zero_of_not_dvd hpb] using hh
  · simp [Nat.factorization_eq_zero_of_not_dvd hpa]
theorem p364_int_dickson_lower (u : ℤ) (hu : 2≤u) (n : ℕ) :
    u≤p364_int_dickson u n := by
  have hsq : 0≤u^2-2 := by nlinarith [mul_nonneg (show 0≤u-2 by omega) (show 0≤u+2 by omega)]
  have h : ∀ j, u≤p364_int_dickson u j ∧ p364_int_dickson u j≤p364_int_dickson u (j+1) := by
    intro j
    induction j with
    | zero =>
      constructor
      · exact le_rfl
      · norm_num [p364_int_dickson]
        nlinarith only [mul_nonneg (show 0≤u by omega) hsq]
    | succ j ih =>
      refine ⟨ih.1.trans ih.2,?_⟩
      change p364_int_dickson u (j+1)≤p364_int_dickson u (j+2)
      rw [p364_int_dickson]
      have h0 : 0≤p364_int_dickson u (j+1) := (show 0≤u by omega).trans (ih.1.trans ih.2)
      nlinarith only [ih.2, mul_nonneg h0 hsq]
  exact (h n).1
theorem p364_frobenius_sqrt_minus_one_parity {K : Type*} [Field K]
    (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (s:K) (hs:s^2=-1) (htwo:(2:K)≠0) :
    s^p=s ↔ p%4=1 := by
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two hp2
  have hs0 : s≠0 := by
    intro hz
    rw [hz,zero_pow (by decide)] at hs
    exact (neg_ne_zero.mpr one_ne_zero) hs.symm
  have hpow : s^p=s*(-1)^m := by
    rw [hm,pow_succ,pow_mul,hs,mul_comm]
  rw [hpow]
  constructor
  · intro h
    have h1 : (-1:K)^m=1 := mul_left_cancel₀ hs0 (h.trans (mul_one s).symm)
    by_contra! hmod
    have hmOdd : m=2*(m/2)+1 := by omega
    rw [hmOdd,pow_succ,pow_mul] at h1
    norm_num at h1
    exact htwo (by linear_combination -h1)
  · intro h
    have hmEven : m=2*(m/2) := by omega
    rw [hmEven,pow_mul]
    simp
theorem p364_dickson_dd_any_index_prime_avoidance (u : ℤ) (n p : ℕ) (hp : p.Prime) (hp2 : p≠2)
    (hna : ¬ p∣2*n+1)
    (hcop : Nat.Coprime (2*n+1) (if p%4=1 then p-1 else p+1)) :
    ¬ (p:ℤ)∣p364_dickson_dd u (-1) n := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have h2z : (2:ZMod p) ≠ 0 := by
    intro h
    have hdiv : (p:ℤ)∣2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h)
    have hdn : p∣(2:ℕ) := by exact_mod_cast hdiv
    exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdn) hp.two_le)
  have h2 : (2:K)≠0 := by
    intro h
    have hmap : (algebraMap (ZMod p) K) (2:ZMod p) = (algebraMap (ZMod p) K) 0 := by
      simpa only [map_ofNat,map_zero] using h
    exact h2z ((algebraMap (ZMod p) K).injective hmap)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (2:K) (n:=2) (by decide)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (n:=2) (by decide)
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq ((u:K)^2-2) (n:=2) (by decide)
  have hsign := p364_frobenius_sqrt_minus_one_parity p hp hp2 s hs h2
  have hcop' : Nat.Coprime (2*n+1) (if s^p=s then p-1 else p+1) := by simpa only [hsign] using hcop
  intro hv
  have hf := p364_dickson_divided_difference u (-1) n
  have hz : (p364_dickson_dd u (-1) n : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hv
  have hg : (p364_int_dickson u n : ZMod p) = (p364_int_dickson (-1) n : ZMod p) := by
    have hh := congrArg (fun z : ℤ => (z:ZMod p)) hf
    push_cast at hh
    rw [hz,mul_zero] at hh
    exact sub_eq_zero.mp hh
  have hg' : (p364_int_dickson u n : K) = (p364_int_dickson (-1) n : K) := by
    simpa using congrArg (algebraMap (ZMod p) K) hg
  have h0 : (u:K)^p=(u:K) := by
    simpa only [frobenius_def] using map_intCast (frobenius K p) u
  have hs' : s^2=((-1:ℤ):K)^2-2 := by push_cast; rw [hs]; ring
  have ha := p364_quadratic_trace_from_integral_recurrence u c d hc h2 hd
    (p364_int_dickson u) rfl rfl (fun _ => rfl) n
  have hb := p364_quadratic_trace_from_integral_recurrence (-1) c s hc h2 hs'
    (p364_int_dickson (-1)) rfl rfl (fun _ => rfl) n
  let tau : K := -c*(p364_int_dickson (-1) n : K)
  have hTau : tau^2=2 := by
    dsimp [tau]
    rw [p364_dickson_baseline_all]
    split <;> simpa using hc
  have ht : (-tau)=c*(p364_int_dickson (-1) n : K) := by simp [tau]
  rw [hg',←ht] at ha
  rw [←ht] at hb
  push_cast at hb
  have hu := p364_quadratic_frobenius_root_glue p (2*n+1) (u:K) d s c hc h2 hd hs h0 hcop' tau hTau ha hb
  have huz : (u:ZMod p)=-1 := by
    apply (algebraMap (ZMod p) K).injective
    simpa using hu
  have hum : u ≡ -1 [ZMOD (p:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp [huz]
  have hq := Int.modEq_iff_dvd.mp (p364_dickson_dd_mod_congr hum n)
  have hbase : (p:ℤ)∣p364_dickson_dd (-1) (-1) n := by
    simpa using dvd_add hq hv
  rw [p364_dickson_dd_baseline_all] at hbase
  have hInt : (p:ℤ)∣2*(n:ℤ)+1 := by
    by_cases hh : n%4=0 ∨ n%4=1
    · simpa [hh] using hbase
    · exact dvd_neg.mp (by simpa [hh] using hbase)
  exact hna (by exact_mod_cast hInt)
theorem p364_int_dickson_neg (u : ℤ) : ∀ n, p364_int_dickson (-u) n = -p364_int_dickson u n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp only [p364_int_dickson]; ring
  | more n h0 h1 => simp only [p364_int_dickson,h0,h1]; ring
theorem p364_dickson_dd_neg (u v : ℤ) :
    ∀ n, p364_dickson_dd (-u) (-v) n = p364_dickson_dd u v n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp only [p364_dickson_dd]; ring
  | more n h0 h1 => simp only [p364_dickson_dd,h0,h1,p364_int_dickson_neg]; ring
theorem p364_dickson_dd_mod_first {q u v w : ℤ} (h : u ≡ v [ZMOD q]) :
    ∀ n, p364_dickson_dd u w n ≡ p364_dickson_dd v w n [ZMOD q] := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact Int.ModEq.refl _
  | one =>
    simp only [p364_dickson_dd]
    exact ((Int.ModEq.refl 2).mul (((h.pow 2).add (h.mul (Int.ModEq.refl w))).add (Int.ModEq.refl _))).sub (Int.ModEq.refl 3)
  | more j ih0 ih1 =>
    simp only [p364_dickson_dd]
    exact (((Int.ModEq.refl 2).mul ((h.pow 2).sub (Int.ModEq.refl 1))).mul ih1 |>.add
      (((Int.ModEq.refl 2).mul (h.add (Int.ModEq.refl w))).mul (Int.ModEq.refl _))).sub ih0
private theorem p364_anchor_odd_center_mod8 :
    ∀ r : ZMod 8, 2*r^2-1=1 ∨ 2*r^2-1=-1 := by decide +kernel
private theorem p364_neither_three_nor_seven_square_mod8 :
    ∀ v : ZMod 8, v^2≠3 ∧ v^2≠7 := by decide +kernel
theorem p364_sign_switch_quotient_nonsquare (u : ℤ) (r n : ℕ)
    (hU : u+1=2*(r:ℤ)^2) (hn : n%4=1 ∨ n%4=2) :
    ¬ IsSquare (p364_dickson_dd u (-1) n) := by
  have hbase : p364_int_dickson (-1) n=1 := by
    rw [p364_dickson_baseline_all]; split <;> omega
  have hflip : p364_int_dickson 1 n=-1 := by
    have hh := p364_int_dickson_neg 1 n
    omega
  have h1 : p364_dickson_dd 1 (-1) n=-1 := by
    have hh := p364_dickson_divided_difference 1 (-1) n
    rw [hflip,hbase] at hh
    norm_num at hh
    omega
  have hU' : (u:ZMod 8)=2*(r:ZMod 8)^2-1 := by
    have hi : u=2*(r:ℤ)^2-1 := by omega
    simpa using congrArg (fun z : ℤ => (z:ZMod 8)) hi
  rintro ⟨v,hv⟩
  have hVc := congrArg (fun z : ℤ => (z:ZMod 8)) hv
  push_cast at hVc
  change (p364_dickson_dd u (-1) n : ZMod 8)=(v:ZMod 8)*(v:ZMod 8) at hVc
  rw [←pow_two] at hVc
  have hOct : (u:ZMod 8)=1 ∨ (u:ZMod 8)=-1 := by
    rw [hU']
    exact p364_anchor_odd_center_mod8 (r:ZMod 8)
  rcases hOct with hp|hp
  · have hm : u ≡ 1 [ZMOD 8] := by
      apply Int.modEq_iff_dvd.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
      simp [hp]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr
      (Int.modEq_iff_dvd.mp (p364_dickson_dd_mod_first (w:=(-1)) hm n))
    simp only [h1,Int.cast_sub,Int.cast_neg,Int.cast_one,hVc] at hz
    have he : (v:ZMod 8)^2=7 := by
      have hp7 : (-1:ZMod 8)=7 := by decide
      rw [hp7] at hz
      exact (sub_eq_zero.mp hz).symm
    exact (p364_neither_three_nor_seven_square_mod8 (v:ZMod 8)).2 he
  · have hm : u ≡ -1 [ZMOD 8] := by
      apply Int.modEq_iff_dvd.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
      simp [hp]
    have hs : p364_dickson_dd (-1) (-1) n ≡ 3 [ZMOD 8] := by
      rw [p364_dickson_dd_baseline_all]
      unfold Int.ModEq
      split <;> omega
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr
      (Int.modEq_iff_dvd.mp ((p364_dickson_dd_mod_first (w:=(-1)) hm n).trans hs))
    push_cast at hz
    rw [hVc] at hz
    exact (p364_neither_three_nor_seven_square_mod8 (v:ZMod 8)).1 ((sub_eq_zero.mp hz).symm)
theorem p364_sign_switch_double_factor (u : ℤ) (hu : 2≤u) (m n : ℕ)
    (hm : m%4=1 ∨ m%4=2) (hn : n%4=1 ∨ n%4=2) :
    p364_int_dickson u (2*m*n+m+n)+1 =
      (u+1)*(p364_dickson_dd u (-1) n * p364_dickson_dd (p364_int_dickson u n) 1 m) := by
  have hi := p364_dickson_divided_difference u (-1) n
  have ho := p364_dickson_divided_difference (p364_int_dickson u n) 1 m
  have hbn : p364_int_dickson (-1) n=1 := by rw [p364_dickson_baseline_all]; split <;> omega
  have hbm : p364_int_dickson (-1) m=1 := by rw [p364_dickson_baseline_all]; split <;> omega
  have hbm' : p364_int_dickson 1 m=-1 := by
    have hh := p364_int_dickson_neg 1 m
    omega
  rw [hbn,sub_neg_eq_add] at hi
  rw [hbm',sub_neg_eq_add] at ho
  rw [p364_int_dickson_composition u hu m n,ho,hi]
  ring
theorem p364_sign_switch_outer_common_dvd (u q : ℤ) (m n : ℕ)
    (hn : n%4=1 ∨ n%4=2)
    (ha : q∣p364_dickson_dd u (-1) n)
    (hb : q∣p364_dickson_dd (p364_int_dickson u n) 1 m) : q∣2*(m:ℤ)+1 := by
  have hi := p364_dickson_divided_difference u (-1) n
  have hbn : p364_int_dickson (-1) n=1 := by rw [p364_dickson_baseline_all]; split <;> omega
  rw [hbn,sub_neg_eq_add] at hi
  have hD : q∣p364_int_dickson u n-1 := hi.symm ▸ dvd_mul_of_dvd_right ha (u+1)
  have hm : p364_int_dickson u n ≡ 1 [ZMOD q] := by
    apply Int.modEq_iff_dvd.mpr
    convert dvd_neg.mpr hD using 1; ring
  have hh := Int.modEq_iff_dvd.mp (p364_dickson_dd_mod_first (w:=1) hm m)
  have hb0 : q∣p364_dickson_dd 1 1 m := by simpa using dvd_add hh hb
  have hh' := p364_dickson_dd_neg 1 1 m
  rw [←hh',p364_dickson_dd_baseline_all] at hb0
  by_cases hd' : m%4=0 ∨ m%4=1
  · simpa [hd'] using hb0
  · exact dvd_neg.mp (by simpa [hd'] using hb0)
theorem p364_sign_switch_good_composite_obstruction
    (u L : ℤ) (r m n : ℕ) (hu : 2≤u) (hr : u+1=2*(r:ℤ)^2)
    (hm : m%4=1 ∨ m%4=2) (hn : n%4=1 ∨ n%4=2)
    (hf : p364_int_dickson u (2*m*n+m+n)+1=(u+1)*L^2)
    (hco : (p364_dickson_dd u (-1) n).natAbs.Coprime (2*m+1)) : False := by
  let P := p364_dickson_dd u (-1) n
  let Q := p364_dickson_dd (p364_int_dickson u n) 1 m
  have hPQ : P*Q=L^2 := mul_left_cancel₀ (by omega : u+1≠0)
    ((p364_sign_switch_double_factor u hu m n hm hn).symm.trans hf)
  have hc : P.natAbs.Coprime Q.natAbs := by
    by_contra hh
    obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have ha' : (p:ℤ)∣P := Int.natAbs_dvd_natAbs.mp (by simpa using ha)
    have hb' : (p:ℤ)∣Q := Int.natAbs_dvd_natAbs.mp (by simpa using hb)
    have hpb := p364_sign_switch_outer_common_dvd u p m n hn ha' hb'
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,ha,by exact_mod_cast hpb⟩) hco
  have hp0 : 0≤P := by
    have he := p364_dickson_divided_difference u (-1) n
    have hbn : p364_int_dickson (-1) n=1 := by rw [p364_dickson_baseline_all]; split <;> omega
    rw [hbn,sub_neg_eq_add] at he
    change p364_int_dickson u n-1=(u+1)*P at he
    have hh := p364_int_dickson_lower u hu n
    by_contra! hNeg
    have hmul := mul_neg_of_pos_of_neg (show 0<u+1 by omega) hNeg
    omega
  have hprod := congrArg Int.natAbs hPQ
  rw [Int.natAbs_mul,Int.natAbs_pow] at hprod
  have hTs : IsSquare (P.natAbs*Q.natAbs) := ⟨L.natAbs,by simpa [pow_two] using hprod⟩
  have hS := Nat.isSquare_iff_even_factorization.mp (p364_nat_left_square_of_coprime hc hTs)
  exact p364_sign_switch_quotient_nonsquare u r n hr hn (Int.isSquare_iff_nonneg_even_factorization.mpr ⟨hp0,hS⟩)
theorem p364_sign_switch_supported_composite_obstruction
    (u L : ℤ) (r m n : ℕ) (hu : 2≤u) (hr : u+1=2*(r:ℤ)^2)
    (hm : m%4=1 ∨ m%4=2) (hn : n%4=1 ∨ n%4=2)
    (hf : p364_int_dickson u (2*m*n+m+n)+1=(u+1)*L^2)
    (hgood : ∀ p : ℕ, p.Prime → p∣2*m+1 →
      ¬ p∣2*n+1 ∧ Nat.Coprime (2*n+1) (if p%4=1 then p-1 else p+1)) : False := by
  apply p364_sign_switch_good_composite_obstruction u L r m n hu hr hm hn hf
  by_contra H
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
  have hp2 : p≠2 := by intro h; subst p; omega
  have ha' : (p:ℤ)∣p364_dickson_dd u (-1) n := Int.natAbs_dvd_natAbs.mp (by simpa using ha)
  exact p364_dickson_dd_any_index_prime_avoidance u n p hp hp2 (hgood p hp hb).1 (hgood p hp hb).2 ha'
theorem p364_frozen_sign_switch_supported_composite
    {u r l A x N : ℕ} {F : ℕ → ℤ}
    (hr30 : 30≤r) (hr : (u:ℤ)+1=2*(r:ℤ)^2)
    (hx : 8*A^3*x^2+1=(r*l)^2)
    (h0 : F 0=u) (h1 : F 1=2*(u:ℤ)^3-3*u)
    (hR : ∀ j, F (j+2)=2*((u:ℤ)^2-1)*F (j+1)-F j)
    (hf : F N=16*(A:ℤ)^3*x^2+1)
    (m n : ℕ) (hm : m%4=1 ∨ m%4=2) (hn : n%4=1 ∨ n%4=2)
    (hidx : 2*N+1=(2*m+1)*(2*n+1))
    (hgood : ∀ p : ℕ, p.Prime → p∣2*m+1 →
      ¬ p∣2*n+1 ∧ Nat.Coprime (2*n+1) (if p%4=1 then p-1 else p+1)) :
    False := by
  rw [show (2*m+1)*(2*n+1)=2*(2*m*n+m+n)+1 by ring] at hidx
  have hi : N=2*m*n+m+n := by omega
  have hF (i : ℕ) : F i=p364_int_dickson (u:ℤ) i := by
    induction i using Nat.twoStepInduction with
    | zero => exact h0
    | one => exact h1
    | more t ih0 ih1 => rw [hR,p364_int_dickson,ih0,ih1]
  have hri : (30:ℤ)≤r := by exact_mod_cast hr30
  have hr2 := mul_nonneg (show 0≤(r:ℤ)-30 by omega) (show 0≤(r:ℤ)+30 by omega)
  have hu : (2:ℤ)≤u := by nlinarith
  have hXi : 8*(A:ℤ)^3*x^2+1=((r:ℤ)*(l:ℤ))^2 := by exact_mod_cast hx
  have hfinal : F N+1=((u:ℤ)+1)*(l:ℤ)^2 := by
    linear_combination hf+2*hXi-(l:ℤ)^2*hr
  rw [hF N,hi] at hfinal
  exact p364_sign_switch_supported_composite_obstruction u l r m n hu hr hm hn hfinal hgood
theorem p364_ordered_prime_support_gate (m n : ℕ)
    (hOrder : ∀ p q : ℕ, p.Prime → p∣2*m+1 → q.Prime → q∣2*n+1 → p<q) :
    ∀ p : ℕ, p.Prime → p∣2*m+1 →
      ¬ p∣2*n+1 ∧ Nat.Coprime (2*n+1) (if p%4=1 then p-1 else p+1) := by
  intro p hp hpb
  constructor
  · intro hpa
    exact (Nat.lt_irrefl p) (hOrder p p hp hpb hp hpa)
  · by_contra hc
    obtain ⟨q,hq,hqa,hqD⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpq := hOrder p q hp hpb hq hqa
    have hp2 : p≠2 := by intro h; subst p; omega
    have hq2 : q≠2 := by intro h; subst q; omega
    have hOddP := hp.odd_of_ne_two hp2
    have hOddQ := hq.odd_of_ne_two hq2
    have hpos : 0<p-1 := by have := hp.two_le; omega
    by_cases hmod : p%4=1
    · simp [hmod] at hqD
      have := Nat.le_of_dvd hpos hqD
      omega
    · simp [hmod] at hqD
      have hLe := Nat.le_of_dvd (show 0<p+1 by omega) hqD
      have hEq : q=p+1 := by omega
      rw [hEq] at hOddQ
      rcases hOddP with ⟨i,hi⟩
      rcases hOddQ with ⟨j,hj⟩
      omega
theorem p364_frozen_ordered_sign_switch_composite
    {u r l A x N : ℕ} {F : ℕ → ℤ}
    (hr30 : 30≤r) (hr : (u:ℤ)+1=2*(r:ℤ)^2)
    (hx : 8*A^3*x^2+1=(r*l)^2)
    (h0 : F 0=u) (h1 : F 1=2*(u:ℤ)^3-3*u)
    (hR : ∀ j, F (j+2)=2*((u:ℤ)^2-1)*F (j+1)-F j)
    (hf : F N=16*(A:ℤ)^3*x^2+1)
    (m n : ℕ) (hm : m%4=1 ∨ m%4=2) (hn : n%4=1 ∨ n%4=2)
    (hidx : 2*N+1=(2*m+1)*(2*n+1))
    (hOrder : ∀ p q : ℕ, p.Prime → p∣2*m+1 → q.Prime → q∣2*n+1 → p<q) :
    False :=
  p364_frozen_sign_switch_supported_composite hr30 hr hx h0 h1 hR hf m n hm hn hidx
    (p364_ordered_prime_support_gate m n hOrder)
