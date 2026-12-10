import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AlpogeWangLichtmanOddInversePhase : (
by
  classical
  exact
    ∀ (r g l l' : ℕ), 0 < r → 0 < g → 0 < l → 0 < l' →
      Odd (r*g*l*l') →
      let m : ℕ := r*g*l*l'
      let m₁ : ℕ := r*g*l
      let m₂ : ℕ := r*g*l'
      ∀ (d f j j' : ℤ), Int.gcd d (m : ℤ) = 1 →
        let u := Int.gcdA d (m : ℤ)
        let u₁ := Int.gcdA d (m₁ : ℤ)
        let u₂ := Int.gcdA d (m₂ : ℤ)
        let v := Int.gcdA (2*d) (m : ℤ)
        let n := j'*(l : ℤ)-j*(l' : ℤ)
        Int.gcd (2*d) (m : ℤ) = 1 ∧
        Int.ModEq (m : ℤ) (f*(j'*(l : ℤ)*u₂-j*(l' : ℤ)*u₁)) (f*n*u) ∧
        Int.ModEq (m : ℤ) (2*f*n*v) (f*n*u)
) := by
  classical
  intro r g l l' _ _ _ _ hOdd
  dsimp only
  intro d f j j' hdm
  let m := r*g*l*l'
  let m₁ := r*g*l
  let m₂ := r*g*l'
  let u := Int.gcdA d (m:ℤ)
  let u₁ := Int.gcdA d (m₁:ℤ)
  let u₂ := Int.gcdA d (m₂:ℤ)
  let v := Int.gcdA (2*d) (m:ℤ)
  let n := j'*(l:ℤ)-j*(l':ℤ)
  change Int.gcd (2*d) (m:ℤ)=1 ∧
    Int.ModEq (m:ℤ) (f*(j'*(l:ℤ)*u₂-j*(l':ℤ)*u₁)) (f*n*u) ∧
    Int.ModEq (m:ℤ) (2*f*n*v) (f*n*u)
  have hdm' : IsCoprime d (m:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hdm
  have h2m : IsCoprime (2:ℤ) (m:ℤ) := by
    obtain ⟨k,hk⟩ := hOdd
    have hmN : m=2*k+1 := hk
    have hmZ : (m:ℤ)=2*(k:ℤ)+1 := by exact_mod_cast hmN
    refine ⟨-(k:ℤ),1,?_⟩
    rw [hmZ]
    ring
  have h2d : Int.gcd (2*d) (m:ℤ)=1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (h2m.mul_left hdm')
  have hcast₁ : (l':ℤ)*(m₁:ℤ)=(m:ℤ) := by dsimp only [m₁,m]; push_cast; ring
  have hcast₂ : (l:ℤ)*(m₂:ℤ)=(m:ℤ) := by dsimp only [m₂,m]; push_cast; ring
  have hdvd₁ : (m₁:ℤ) ∣ (m:ℤ) := by rw [←hcast₁]; exact dvd_mul_left _ _
  have hdvd₂ : (m₂:ℤ) ∣ (m:ℤ) := by rw [←hcast₂]; exact dvd_mul_left _ _
  have bezout (a q : ℤ) (h : Int.gcd a q=1) :
      Int.ModEq q (a*Int.gcdA a q) 1 := by
    have hb := Int.gcd_eq_gcd_ab a q
    rw [h,Nat.cast_one] at hb
    exact Int.modEq_iff_dvd.mpr ⟨Int.gcdB a q,by linarith⟩
  have uniq (a q x y : ℤ) (hx : Int.ModEq q (a*x) 1) (hy : Int.ModEq q (a*y) 1) :
      Int.ModEq q x y := by
    have he₁ := hy.mul_left x
    have he₂ := hx.mul_left y
    rw [mul_one,show x*(a*y)=y*(a*x) by ring] at he₁
    rw [mul_one] at he₂
    exact he₁.symm.trans he₂
  have hub : Int.ModEq (m:ℤ) (d*u) 1 := bezout d m hdm
  have hu₁b : Int.ModEq (m₁:ℤ) (d*u₁) 1 :=
    bezout d m₁ (Int.isCoprime_iff_gcd_eq_one.mp (hdm'.of_isCoprime_of_dvd_right hdvd₁))
  have hu₂b : Int.ModEq (m₂:ℤ) (d*u₂) 1 :=
    bezout d m₂ (Int.isCoprime_iff_gcd_eq_one.mp (hdm'.of_isCoprime_of_dvd_right hdvd₂))
  have hu₁ : Int.ModEq (m₁:ℤ) u₁ u := uniq d m₁ u₁ u hu₁b (hub.of_dvd hdvd₁)
  have hu₂ : Int.ModEq (m₂:ℤ) u₂ u := uniq d m₂ u₂ u hu₂b (hub.of_dvd hdvd₂)
  have hl₁ : Int.ModEq (m:ℤ) ((l':ℤ)*u₁) ((l':ℤ)*u) := hcast₁ ▸ hu₁.mul_left'
  have hl₂ : Int.ModEq (m:ℤ) ((l:ℤ)*u₂) ((l:ℤ)*u) := hcast₂ ▸ hu₂.mul_left'
  have hvb : Int.ModEq (m:ℤ) (d*(2*v)) 1 := by
    rw [show d*(2*v)=2*d*v by ring]
    exact bezout (2*d) m h2d
  have hu2v : Int.ModEq (m:ℤ) (2*v) u := uniq d m (2*v) u hvb hub
  refine ⟨h2d,?_,?_⟩
  · have hh := ((hl₂.mul_left j').sub (hl₁.mul_left j)).mul_left f
    convert hh using 1 <;> (try dsimp only [n]) <;> ring
  · have hh := hu2v.mul_left (f*n)
    convert hh using 1 <;> ring
