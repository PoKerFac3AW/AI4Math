import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
namespace BlueThird
def vals : List ℤ := [1,4,7,16,19,36,39]
def pts : List (ℤ × ℤ) := [(42,252),(42,684),(24,1008),(60,1008),(42,1980),(2,1820),(-4,1520),(42,2412),(8,2480),(2,2252),(82,1820),(76,2480),(42,4860),(88,1520),(82,2252),(42,5292),(18,540),(18,972),(54,540),(54,972),(48,1008),(30,540),(30,972),(66,540),(66,972),(36,2160),(36,5040),(0,0),(0,432),(42,108),(84,0),(84,432),(48,2160),(48,5040),(54,108),(96,0),(96,432),(36,0),(36,432),(60,0),(60,432),(-12,0),(-12,432),(24,0),(24,432),(12,0),(12,432),(30,108),(48,0),(48,432),(72,0),(72,432),(42,540),(42,972),(36,1008)]
def hit (p : ℤ × ℤ) (i : ℕ) : Bool :=
  [144,576,1008,2304,2736,5184,5616].contains ((p.1-12*(i:ℤ))^2 + p.2)
def close (p : ℤ × ℤ) : Bool :=
  (List.range 6).all fun i => hit p i || hit p (i+1) || hit p (i+2)
def proj (i k : ℕ) (a b : ℤ) : ℤ × ℤ :=
  let X := 12*(i:ℤ) + (6/(k:ℤ)) * (a - b + (k:ℤ)^2)
  (X, 144*a - (X-12*(i:ℤ))^2)
theorem c0 : (vals.all fun a => vals.all fun b => vals.all fun c =>
    decide (a+c ≠ 2*b+2 ∨ 4*a < (a+1-b)^2)) = true := by decide +kernel
theorem c1 : ((List.range 3).all fun i => [1,2,3].all fun k =>
    vals.all fun a => vals.all fun b =>
      let p := proj i k a b
      (p.2 < 0 || !close p || pts.contains p)) = true := by decide +kernel
def good (p q : ℤ × ℤ) : Prop :=
  let m := (p.1-q.1)^2+p.2+q.2
  let r := 4*p.2*q.2
  (m-1296)^2 ≠ r ∧
   ((m ≤ 144 ∧ r ≤ (m-144)^2) ∨ (576 ≤ m ∧ r ≤ (m-576)^2) ∨
      ((m-144)^2 ≤ r ∧ (m-576)^2 ≤ r))
instance (p q : ℤ × ℤ) : Decidable (good p q) := by unfold good; infer_instance
def covers (p q : ℤ × ℤ) : Bool :=
  (List.range 8).all fun i => hit p i || hit q i
theorem c2 : (pts.all fun p => pts.all fun q => !covers p q || decide (good p q)) = true := by
  decide +kernel
def Bad (x y : ℝ) (i : ℕ) : Prop := ∃ a ∈ vals, (x-(i:ℝ))^2+y^2 = (a:ℝ)

theorem not3 (x y : ℝ) (i : ℕ) :
    Bad x y i → Bad x y (i+1) → Bad x y (i+2) → False := by
  rintro ⟨a,ha,ea⟩ ⟨b,hb,eb⟩ ⟨c,hc,ec⟩
  have h := c0
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  push_cast at eb ec
  have e : (a:ℝ)+c=2*b+2 := by linarith
  have et : a+c=2*b+2 := by exact_mod_cast e
  have hn := (h a ha b hb c hc).resolve_left (not_not.mpr et)
  have hr : 4*(a:ℝ) < ((a:ℝ)+1-b)^2 := by exact_mod_cast hn
  have h0 : (a:ℝ)+1-b = 2*(x-(i:ℝ)) := by linarith
  rw [h0] at hr
  nlinarith [sq_nonneg y]

theorem dens (x y u v : ℝ) (h : ∀ i : ℕ, i < 8 → Bad x y i ∨ Bad u v i) :
    ∀ i : ℕ, i < 6 → Bad x y i ∨ Bad x y (i+1) ∨ Bad x y (i+2) := by
  intro i hi
  by_contra! hn
  exact not3 u v i ((h i (by omega)).resolve_left hn.1)
    ((h (i+1) (by omega)).resolve_left hn.2.1)
    ((h (i+2) (by omega)).resolve_left hn.2.2)

theorem hit_of_bad (x y : ℝ) (p : ℤ × ℤ)
    (hx : (p.1:ℝ) = 12*x) (hy : (p.2:ℝ) = 144*y^2)
    (i : ℕ) (hi : Bad x y i) : hit p i = true := by
  obtain ⟨a,ha,ea⟩ := hi
  have hr : ((p.1:ℝ)-12*(i:ℝ))^2 + p.2 = 144*(a:ℝ) := by
    rw [hx, hy, ← ea]
    ring
  have he : (p.1-12*(i:ℤ))^2 + p.2 = 144*a := by exact_mod_cast hr
  unfold hit
  rw [he]
  simp [vals] at ha
  rcases ha with h|h|h|h|h|h|h <;> subst a <;> decide

theorem encode (x y : ℝ)
    (h : ∀ i : ℕ, i < 6 → Bad x y i ∨ Bad x y (i+1) ∨ Bad x y (i+2)) :
    ∃ p ∈ pts, (p.1:ℝ) = 12*x ∧ (p.2:ℝ) = 144*y^2 := by
  have ex : ∃ i : ℕ, i < 3 ∧ Bad x y i := by
    rcases h 0 (by decide) with t|t|t
    · exact ⟨0,by decide,t⟩
    · exact ⟨1,by decide,t⟩
    · exact ⟨2,by decide,t⟩
  obtain ⟨i,hi,a,ha,ea⟩ := ex
  have ex' : ∃ k ∈ ([1,2,3] : List ℕ), Bad x y (i+k) := by
    rcases h (i+1) (by omega) with t|t|t
    · exact ⟨1,by decide,t⟩
    · exact ⟨2,by decide,t⟩
    · exact ⟨3,by decide,t⟩
  obtain ⟨k,hk,b,hb,eb⟩ := ex'
  let p := proj i k a b
  have hx : (p.1:ℝ) = 12*x := by
    simp only [p,proj]
    have hkk := hk
    simp at hkk
    rcases hkk with rfl|rfl|rfl <;> norm_num at eb ⊢ <;> linarith
  have hy : (p.2:ℝ) = 144*y^2 := by
    have he : p.2 = 144*a - (p.1-12*(i:ℤ))^2 := rfl
    rw [he]
    push_cast
    rw [hx, ← ea]
    ring
  have hp : 0 ≤ p.2 := by
    have hr : (0:ℝ) ≤ p.2 := by rw [hy]; positivity
    exact_mod_cast hr
  have hc : close p = true := by
    apply List.all_eq_true.mpr
    intro j hj
    have hj' := List.mem_range.mp hj
    simp only [Bool.or_eq_true]
    rcases h j hj' with t|t|t
    · exact Or.inl (Or.inl (hit_of_bad x y p hx hy _ t))
    · exact Or.inl (Or.inr (hit_of_bad x y p hx hy _ t))
    · exact Or.inr (hit_of_bad x y p hx hy _ t)
  refine ⟨p,?_,hx,hy⟩
  have H := c1
  simp only [List.all_eq_true] at H
  have H' := H i (List.mem_range.mpr hi) k hk a ha b hb
  change (decide (p.2 < 0) || !close p || pts.contains p) = true at H'
  simpa [hc, not_lt.mpr hp] using H'

theorem impossible (x y u v : ℝ) (p q : ℤ × ℤ)
    (hx : (p.1:ℝ) = 12*x) (hy : (p.2:ℝ) = 144*y^2)
    (hu : (q.1:ℝ) = 12*u) (hv : (q.2:ℝ) = 144*v^2)
    (hg : good p q)
    (hd : (1 < (x-u)^2+(y-v)^2 ∧ (x-u)^2+(y-v)^2 < 4) ∨ (x-u)^2+(y-v)^2 = 9) : False := by
  let M : ℤ := (p.1-q.1)^2+p.2+q.2
  let R : ℤ := 4*p.2*q.2
  let d : ℝ := 144*((x-u)^2+(y-v)^2)
  have hsq : ((M:ℝ)-d)^2 = (R:ℝ) := by
    unfold M R d
    push_cast
    rw [hx,hy,hu,hv]
    ring
  have hgd : ((M:ℝ)-1296)^2 ≠ (R:ℝ) ∧
       (((M:ℝ) ≤ 144 ∧ (R:ℝ) ≤ ((M:ℝ)-144)^2) ∨
        (576 ≤ (M:ℝ) ∧ (R:ℝ) ≤ ((M:ℝ)-576)^2) ∨
        (((M:ℝ)-144)^2 ≤ (R:ℝ) ∧ ((M:ℝ)-576)^2 ≤ (R:ℝ))) := by
    unfold good at hg
    change (M-1296)^2 ≠ R ∧
       ((M ≤ 144 ∧ R ≤ (M-144)^2) ∨ (576 ≤ M ∧ R ≤ (M-576)^2) ∨
       ((M-144)^2 ≤ R ∧ (M-576)^2 ≤ R)) at hg
    exact_mod_cast hg
  rcases hd with h|h
  · have h1 : 144 < d := by unfold d; linarith
    have h2 : d < 576 := by unfold d; linarith
    rcases hgd.2 with ⟨hm,hr⟩|⟨hm,hr⟩|⟨hl,hr⟩
    · nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < d+144-2*(M:ℝ) by linarith)]
    · nlinarith [mul_pos (sub_pos.mpr h2) (show 0 < 2*(M:ℝ)-576-d by linarith)]
    · by_cases hm : (M:ℝ) ≤ d
      · nlinarith [mul_pos (sub_pos.mpr h2) (show 0 < 576+d-2*(M:ℝ) by linarith)]
      · nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 2*(M:ℝ)-d-144 by linarith)]
  · have he : d = 1296 := by unfold d; rw [h]; norm_num
    rw [he] at hsq
    exact hgd.1 hsq

theorem bad_of_mem (x y : ℝ) (i : ℕ)
    (h : (x-(i:ℝ))^2+y^2 ∈ ({1,4,7,16,19,36,39} : Finset ℝ)) : Bad x y i := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h|h|h|h|h|h|h
  · exact ⟨1,by decide,by simpa using h⟩
  · exact ⟨4,by decide,by norm_num; exact h⟩
  · exact ⟨7,by decide,by norm_num; exact h⟩
  · exact ⟨16,by decide,by norm_num; exact h⟩
  · exact ⟨19,by decide,by norm_num; exact h⟩
  · exact ⟨36,by decide,by norm_num; exact h⟩
  · exact ⟨39,by decide,by norm_num; exact h⟩
end BlueThird

open BlueThird in
theorem blue188_third (x y u v : ℝ) (hd : (1 < (x-u)^2+(y-v)^2 ∧
    (x-u)^2+(y-v)^2 < 4) ∨ (x-u)^2+(y-v)^2 = 9) :
    ∃ i : ℕ, i < 8 ∧ (x-(i:ℝ))^2+y^2 ∉ ({1,4,7,16,19,36,39} : Finset ℝ) ∧
    (u-(i:ℝ))^2+v^2 ∉ ({1,4,7,16,19,36,39} : Finset ℝ) := by
  by_contra hn
  have h : ∀ i : ℕ, i < 8 → Bad x y i ∨ Bad u v i := by
    intro i hi
    by_cases hx : (x-(i:ℝ))^2+y^2 ∈ ({1,4,7,16,19,36,39} : Finset ℝ)
    · exact Or.inl (bad_of_mem x y i hx)
    · exact Or.inr (bad_of_mem u v i (by by_contra hu; exact hn ⟨i,hi,hx,hu⟩))
  obtain ⟨p,hp,hx,hy⟩ := encode x y (dens x y u v h)
  obtain ⟨q,hq,hu,hv⟩ := encode u v (dens u v x y (fun i hi => (h i hi).symm))
  have hc : covers p q = true := by
    apply List.all_eq_true.mpr
    intro i hi
    rw [Bool.or_eq_true]
    exact (h i (List.mem_range.mp hi)).imp (hit_of_bad x y p hx hy i) (hit_of_bad u v q hu hv i)
  have H := c2
  simp only [List.all_eq_true] at H
  have H' := H p hp q hq
  have hg : good p q := by simpa [hc] using H'
  exact impossible x y u v p q hx hy hu hv hg hd
#print axioms blue188_third
