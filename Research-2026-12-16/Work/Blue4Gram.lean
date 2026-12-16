import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace BlueFour
def gramZ (i j l V : Int) : Prop :=
  let U := 1+i*j
  let f := V - 1 + l^2
  (2*l*(U+V-3)-(i+j)*f)^2 = (4*U-(i+j)^2)*(4*V*l^2-f^2)
def test (i j l : Int) : Bool :=
  if i = 0 ∨ j = 0 ∨ i = j ∨ l = 0 ∨ l = i ∨ l = j ∨ i+2 < j ∨ j+2 < i then true else
  let U := 1+i*j
  ([0,3,-3] : List Int).all (fun k =>
    let V := U+k
    let f := V-1+l^2
    decide (U ≤ 0 ∨ V ≤ 0 ∨ (2*l*(U+V-3)-(i+j)*f)^2 ≠ (4*U-(i+j)^2)*(4*V*l^2-f^2)))
def line := (List.range 15).map (fun k : Nat => (k:Int)-7)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem alltest : line.all (fun i => line.all (fun j => line.all (test i j))) = true := by
  decide +kernel
theorem line_mem (x : Int) (hx : -7 ≤ x) (hx' : x ≤ 7) : x ∈ line := by
  exact List.mem_map.mpr ⟨(x+7).toNat,List.mem_range.mpr (by omega),by omega⟩
theorem gramInt (i j l V : Int) (hi : -7 ≤ i) (hi' : i ≤ 7) (hj : -7 ≤ j) (hj' : j ≤ 7)
    (hl : -7 ≤ l) (hl' : l ≤ 7) (hin : i ≠ 0) (hjn : j ≠ 0) (hln : l ≠ 0)
    (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (hg : i ≤ j+2) (hg' : j ≤ i+2)
    (hu : 0 < 1+i*j) (hv : 0 < V)
    (hd : V = 1+i*j ∨ V = 1+i*j+3 ∨ V = 1+i*j-3) : ¬ gramZ i j l V := by
  have a := List.all_eq_true.mp alltest i (line_mem i hi hi')
  have b := List.all_eq_true.mp a j (line_mem j hj hj')
  have ht := List.all_eq_true.mp b l (line_mem l hl hl')
  unfold test at ht
  rw [if_neg (by omega)] at ht
  obtain ⟨k,hk,hv'⟩ : ∃ k ∈ ([0,3,-3] : List Int), V = 1+i*j+k := by
    rcases hd with hd|hd|hd
    · exact ⟨0,by simp,by omega⟩
    · exact ⟨3,by simp,by omega⟩
    · exact ⟨-3,by simp,by omega⟩
  have hh := of_decide_eq_true (List.all_eq_true.mp ht k hk)
  subst V
  exact (hh.resolve_left (by omega)).resolve_left (by omega)

end BlueFour
namespace BlueFour
theorem gramReal (i j l : ℤ) (x y u v : ℝ)
    (hi : -7 ≤ i) (hi' : i ≤ 7) (hj : -7 ≤ j) (hj' : j ≤ 7) (hl : -7 ≤ l) (hl' : l ≤ 7)
    (hin : i ≠ 0) (hjn : j ≠ 0) (hln : l ≠ 0) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (ha : (x-i)^2+y^2=1) (hb : (x-j)^2+y^2=1) (hc : (u-l)^2+v^2=1)
    (hd : (x-u)^2+(y-v)^2=3) (hp : 0<x^2+y^2) (hq : 0<u^2+v^2)
    (hh : u^2+v^2=x^2+y^2 ∨ u^2+v^2=x^2+y^2+3 ∨ u^2+v^2=x^2+y^2-3) : False := by
  have hx : 2*x=(i:ℝ)+j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (x-i)^2=(x-j)^2 by linarith) with h|h
    · exact (hij (by exact_mod_cast (show (i:ℝ)=j by linarith))).elim
    · linarith
  have hu : (1:ℝ)+i*j=x^2+y^2 := by
    linear_combination -ha - (i:ℝ)*hx
  have hgap : ((i:ℝ)-j)^2 ≤ 4 := by
    have h : (i:ℝ)-j = -2*(x-i) := by linarith
    rw [h]; nlinarith [sq_nonneg y]
  have hg : i ≤ j+2 := by
    have h : (i:ℝ) ≤ (j:ℝ)+2 := by nlinarith
    exact_mod_cast h
  have hg' : j ≤ i+2 := by
    have h : (j:ℝ) ≤ (i:ℝ)+2 := by nlinarith
    exact_mod_cast h
  obtain ⟨V,hV,hD⟩ : ∃ V : ℤ, (V:ℝ)=u^2+v^2 ∧
      (V=1+i*j ∨ V=1+i*j+3 ∨ V=1+i*j-3) := by
    rcases hh with h|h|h
    · exact ⟨1+i*j,by push_cast; linarith,.inl rfl⟩
    · exact ⟨1+i*j+3,by push_cast; linarith,.inr (.inl rfl)⟩
    · exact ⟨1+i*j-3,by push_cast; linarith,.inr (.inr rfl)⟩
  have hm : 0 < 1+i*j := by exact_mod_cast (show (0:ℝ) < 1+i*j by linarith)
  have hv : 0 < V := by exact_mod_cast (show (0:ℝ) < V by linarith)
  apply gramInt i j l V hi hi' hj hj' hl hl' hin hjn hln hij hli hlj hg hg' hm hv hD
  unfold gramZ
  dsimp only
  have hdot : 1+(i:ℝ)*j+V-3=2*(x*u+y*v) := by nlinarith
  have hf : (V:ℝ)-1+(l:ℝ)^2 = 2*l*u := by nlinarith
  have hr :
      (2*(l:ℝ)*(1+(i:ℝ)*j+V-3)-(i+j:ℝ)*(V-1+(l:ℝ)^2))^2 =
      (4*(1+(i:ℝ)*j)-(i+j:ℝ)^2)*(4*V*(l:ℝ)^2-(V-1+(l:ℝ)^2)^2) := by
    rw [hdot,hf,← hx,hu,hV]
    ring
  exact_mod_cast hr
end BlueFour
namespace BlueFour
theorem gramComplex {D : Finset ℂ} {w f a b d p q r : ℂ}
    (hf : ‖f‖=1) (hD : ∀ t ∈ D, ∃ i : ℕ, i < 8 ∧ t = w + (i:ℂ)*f)
    (hd : d ∈ D) (hp : p ∈ D) (hq : q ∈ D) (hr : r ∈ D)
    (hpd : p ≠ d) (hqd : q ≠ d) (hrd : r ≠ d)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (ha : a ∉ D) (hb : b ∉ D)
    (hap : dist a p=1) (haq : dist a q=1) (hbr : dist b r=1)
    (hab : dist a b ^ 2 = 3)
    (hΔ : dist d b ^ 2 = dist d a ^ 2 ∨ dist d b ^ 2 = dist d a ^ 2 + 3 ∨ dist d b ^ 2 = dist d a ^ 2 - 3) : False := by
  obtain ⟨n, hn, hdn⟩ := hD d hd
  have point (t : ℂ) (ht : t ∈ D) : ∃ i : ℤ, -7 ≤ i ∧ i ≤ 7 ∧ t = d + (i:ℂ)*f := by
    obtain ⟨m,hm,hmt⟩ := hD t ht
    refine ⟨(m:ℤ)-n,by omega,by omega,?_⟩
    rw [hmt, hdn]; push_cast; ring
  obtain ⟨i,hi,hi',ei⟩ := point p hp
  obtain ⟨j,hj,hj',ej⟩ := point q hq
  obtain ⟨l,hl,hl',el⟩ := point r hr
  have fn : f ≠ 0 := by intro h; simp [h] at hf
  let F (t : ℂ) := (t-d)/f
  have unit (t x : ℂ) (k : ℤ) (ex : x = d + (k:ℂ)*f) (htx : dist t x=1) :
      ((F t).re - (k:ℝ))^2+(F t).im^2=1 := by
    have hh : ‖F t - (k:ℂ)‖ = 1 := by
      rw [show F t - (k:ℂ) = (t-x)/f by unfold F; rw [ex]; field_simp; ring,
          norm_div, hf, div_one, ← dist_eq_norm, htx]
    have h := Complex.normSq_eq_norm_sq (F t - (k:ℂ))
    rw [hh,Complex.normSq_apply] at h
    simpa [pow_two] using h
  have norm (t : ℂ) : dist d t ^ 2 = (F t).re^2+(F t).im^2 := by
    rw [dist_comm,dist_eq_norm]
    have h := Complex.normSq_eq_norm_sq (F t)
    rw [Complex.normSq_apply] at h
    unfold F at *
    rw [norm_div, hf, div_one] at h
    simpa [pow_two] using h.symm
  have sep : ((F a).re-(F b).re)^2+((F a).im-(F b).im)^2=3 := by
    have h := Complex.normSq_eq_norm_sq (F a-F b)
    rw [Complex.normSq_apply] at h
    have eq : ‖F a-F b‖=dist a b := by
      rw [show F a - F b = (a-b)/f by unfold F; ring, norm_div,hf,div_one,dist_eq_norm]
    rw [eq,hab] at h
    simpa [pow_two] using h
  have hda : 0 < dist d a := dist_pos.mpr (by intro h; exact ha (h ▸ hd))
  have hdb : 0 < dist d b := dist_pos.mpr (by intro h; exact hb (h ▸ hd))
  rw [norm a,norm b] at hΔ
  apply gramReal i j l (F a).re (F a).im (F b).re (F b).im hi hi' hj hj' hl hl'
  · intro h; apply hpd; simpa [h] using ei
  · intro h; apply hqd; simpa [h] using ej
  · intro h; apply hrd; simpa [h] using el
  · intro h; apply hpq; rw [ei,ej,h]
  · intro h; apply hrp; rw [el,ei,h]
  · intro h; apply hrq; rw [el,ej,h]
  · exact unit a p i ei hap
  · exact unit a q j ej haq
  · exact unit b r l el hbr
  · exact sep
  · rw [← norm a]; exact sq_pos_of_pos hda
  · rw [← norm b]; exact sq_pos_of_pos hdb
  · exact hΔ
#print axioms gramComplex
end BlueFour
