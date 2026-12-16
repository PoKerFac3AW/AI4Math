import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace BlueTranslate

lemma small_dvd {q t : ℤ} (h : q ∣ t) (lo : -q < t) (hi : t < q) :
    t = 0 := by
  by_cases hc : t = 0
  · exact hc
  rcases lt_or_gt_of_ne hc with hn | hn
  · have hle := Int.le_of_dvd (by omega : 0 < -t) (dvd_neg.mpr h)
    omega
  · have hle := Int.le_of_dvd hn h
    omega

lemma separate {p q a b : ℤ} (hq : 0 < q)
    (hc : IsCoprime p q) (h : p*a = q*b)
    (lo : -q < a) (hi : a < q) : a = 0 ∧ b = 0 := by
  have hd : q ∣ a := by
    obtain ⟨x, y, hxy⟩ := hc
    refine ⟨x*b+y*a, ?_⟩
    calc
      a = (x*p+y*q)*a := by rw [hxy, one_mul]
      _ = x*(p*a)+y*q*a := by ring
      _ = q*(x*b+y*a) := by rw [h]; ring
  have ha := small_dvd hd lo hi
  rw [ha, mul_zero] at h
  exact ⟨ha, (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt hq)⟩

theorem recover {N p q D E F G s t u v : ℤ}
    (hN : 0 < N) (hq : 0 < q)
    (hpq : IsCoprime p q) (hD : IsCoprime D q)
    (hE : E ≠ 0)
    (lo : -q < D-F) (hi : D-F < q)
    (ls : -q < s-u) (hs : s-u < q)
    (hsmall : |p*(D*s-F*u)-q*(E*t-G*v)| < N)
    (h : D*(N+s)*p-E*(N+t)*q = F*(N+u)*p-G*(N+v)*q) :
    D = F ∧ E = G ∧ s = u ∧ t = v := by
  have hdiv : p*(D*s-F*u)-q*(E*t-G*v) = N*(q*(E-G)-p*(D-F)) := by
    linarith only [h]
  rw [hdiv] at hsmall
  have hz := small_dvd (dvd_mul_right N (q*(E-G)-p*(D-F)))
    (abs_lt.mp hsmall).1 (abs_lt.mp hsmall).2
  have ha := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hN)
  obtain ⟨hx,hy⟩ := separate hq hpq (sub_eq_zero.mp ha).symm lo hi
  have hd := sub_eq_zero.mp hx
  have he := sub_eq_zero.mp hy
  subst F
  subst G
  have hb : p*(D*(s-u)) = q*(E*(t-v)) := by linarith only [h]
  have hw : q ∣ s-u := by
    obtain ⟨x,y,hxy⟩ := hpq.mul_left hD
    refine ⟨x*(E*(t-v))+y*(s-u), ?_⟩
    calc
      s-u = (x*(p*D)+y*q)*(s-u) := by rw [hxy, one_mul]
      _ = x*(p*(D*(s-u)))+y*q*(s-u) := by ring
      _ = q*(x*(E*(t-v))+y*(s-u)) := by rw [hb]; ring
  have hsu := small_dvd hw ls hs
  rw [hsu, mul_zero, mul_zero] at hb
  have htv := (mul_eq_zero.mp ((mul_eq_zero.mp hb.symm).resolve_left (ne_of_gt hq))).resolve_left hE
  exact ⟨rfl,rfl,sub_eq_zero.mp hsu,sub_eq_zero.mp htv⟩

#print axioms recover
end BlueTranslate

