import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG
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


theorem p188_dist_pair : ∀ (a z d : ℂ), ‖d‖ = 1 → a ∉ (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d) →
  ∀ r ∈ (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d), dist r a = 1 →
   ∃ b ∈ (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d),
     (1 < dist b a ^ 2 ∧ dist b a ^ 2 < 4) ∨ dist b a ^ 2 = 9 :=
by
  intro a z d hd hnot r hr hra
  let L := (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
  have hi8 := Finset.mem_range.mp hi
  let p := z + (i:ℂ)*d
  have hstep : ∃ e : ℂ, ‖e‖ = 1 ∧ p + e ∈ L ∧ p + 2*e ∈ L := by
    by_cases h : i ≤ 3
    · refine ⟨d, hd, Finset.mem_image.mpr ⟨i+1, Finset.mem_range.mpr (by omega), ?_⟩,
        Finset.mem_image.mpr ⟨i+2, Finset.mem_range.mpr (by omega), ?_⟩⟩ <;>
        unfold p <;> push_cast <;> ring
    · refine ⟨-d, by simpa using hd, Finset.mem_image.mpr ⟨i-1, Finset.mem_range.mpr (by omega), ?_⟩,
        Finset.mem_image.mpr ⟨i-2, Finset.mem_range.mpr (by omega), ?_⟩⟩
      · rw [Nat.cast_sub (by omega : 1 ≤ i)]; unfold p; norm_num; ring
      · rw [Nat.cast_sub (by omega : 2 ≤ i)]; unfold p; norm_num; ring
  obtain ⟨e, he, hu, hv⟩ := hstep
  have iden : ∀ x y : ℂ, ‖x+2*y‖^2 = 2*‖x+y‖^2 - ‖x‖^2 + 2*‖y‖^2 := by
    intro x y
    rw [show (2:ℂ)*y=y+y by ring]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  have H : dist (p+2*e) a ^ 2 = 1 + 2 * dist (p+e) a ^ 2 := by
    have hp : ‖p-a‖ = 1 := by rw [← dist_eq_norm]; exact hra
    rw [dist_eq_norm, dist_eq_norm, show p+2*e-a=p-a+2*e by ring, show p+e-a=p-a+e by ring,
      iden, hp, he]
    ring
  have hpos : 0 < dist (p+e) a := dist_pos.mpr (by intro h; exact hnot (h ▸ hu))
  have hle : dist (p+e) a ≤ 2 := by
    have h := dist_triangle (p+e) p a
    rw [dist_eq_norm (p+e) p, add_sub_cancel_left, he, show dist p a = 1 from hra] at h
    linarith
  by_cases h : dist (p+e) a ^ 2 ≤ 1
  · exact ⟨p+2*e,hv,.inl ⟨by nlinarith,by nlinarith⟩⟩
  by_cases g : dist (p+e) a ^ 2 < 4
  · exact ⟨p+e,hu,.inl ⟨lt_of_not_ge h,g⟩⟩
  exact ⟨p+2*e,hv,.inr (by nlinarith)⟩
#print axioms p188_dist_pair
theorem p188_geom_third (hcert : ∀ x y u v : ℝ, ((1 < (x-u)^2+(y-v)^2 ∧ (x-u)^2+(y-v)^2 < 4) ∨ (x-u)^2+(y-v)^2 = 9) →
  ∃ i : ℕ, i < 8 ∧ (x-(i:ℝ))^2+y^2 ∉ ({1,4,7,16,19,36,39} : Finset ℝ) ∧
    (u-(i:ℝ))^2+v^2 ∉ ({1,4,7,16,19,36,39} : Finset ℝ)) (z d a b : ℂ) (hd : ‖d‖ = 1)
    (hab : (1 < dist b a ^ 2 ∧ dist b a ^ 2 < 4) ∨ dist b a ^ 2 = 9) :
    ∃ c ∈ (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d),
      dist b c ^ 2 ∉ ({1,4,7,16,19,36,39} : Finset ℝ) ∧
      dist a c ^ 2 ∉ ({1,4,7,16,19,36,39} : Finset ℝ) := by
  let f := fun x : ℂ => (x-z)/d
  have hd' : d ≠ 0 := by intro he; simp [he] at hd
  have hdist : ∀ x y : ℂ, dist x y ^ 2 = ((f x).re-(f y).re)^2+((f x).im-(f y).im)^2 := by
    intro x y
    have e : dist x y = ‖f x - f y‖ := by
      unfold f
      rw [← sub_div, sub_sub_sub_cancel_right, norm_div, hd, div_one, dist_eq_norm]
    rw [e, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [hdist] at hab
  obtain ⟨i, hi, hx, hy⟩ := hcert (f b).re (f b).im (f a).re (f a).im hab
  have hval : f (z+(i:ℂ)*d) = (i:ℂ) := by
    unfold f
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hd']
  refine ⟨_, Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩,?_⟩
  rw [hdist, hdist, hval]
  simpa using And.intro hx hy
#print axioms p188_geom_third

theorem p188_three_seeds : ∀ (Q : Finset ℂ) (F : Finset (Finset ℂ)), (∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
    ∃ T : Finset (Finset ℂ), ∅ ∈ T ∧ ∀ S ∈ T,
      S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      S.card + (F.filter (fun B => Disjoint B S)).card ≤ F.card ∧
      ∃ B ∈ F, Disjoint B S ∧ (∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1) ∧
        ∀ b ∈ B, (∀ s ∈ S, dist b s ≠ 1) → b ∉ R ∧ insert b S ∈ T) →
 (∀ B ∈ F, ∃ z d : ℂ, ‖d‖ = 1 ∧ B = (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d)) →
 ∀ A ∈ F, ∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
 (∀ E ∈ F.erase A, ∃ r ∈ E, r ∈ R) →
 ∀ a ∈ A, ∃ b c : ℂ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
   dist a b ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ) ∧
   dist a c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ) ∧
   dist b c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ) ∧
   let S : Finset ℂ := {a,b,c}
   S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
   3 + (F.filter (fun B => Disjoint B S)).card ≤ F.card :=
by
  classical
  intro Q F ht hline A ha R hr hi hh a hA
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
  have heB : B ∈ F.erase A := Finset.mem_erase.mpr ⟨fun e => hab (e.symm ▸ hA), hb⟩
  obtain ⟨r, hrB, hrR⟩ := hh B heB
  have hrd : dist r a = 1 := by simpa using hbr r hrB hrR
  obtain ⟨z,d,hd,rz⟩ := hline B hb
  obtain ⟨b, hbl, hbd⟩ := p188_dist_pair a z d hd (rz ▸ hab) r (rz ▸ hrB) hrd
  have hbB : b ∈ B := by rw [rz]; exact hbl
  have hne : a ≠ b := fun e => hab (e.symm ▸ hbB)
  have hba : dist b a ≠ 1 := by intro h; rcases hbd with h' | h' <;> rw [h] at h' <;> norm_num at h'
  have hdb : dist a b ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ) := by
    rw [dist_comm]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    intro h
    rcases hbd with h' | h' <;> rcases h with h|h|h|h|h|h <;> linarith
  have habT := (hbxt b hbB (by simpa using hba)).2
  obtain ⟨_,_,_,_,C,hc,hcs,_,hcxt⟩ := hT _ habT
  obtain ⟨u,e,he,ru⟩ := hline C hc
  obtain ⟨c,hcl,hbc,hac⟩ := p188_geom_third blue188_third u e a b he hbd
  have hcC : c ∈ C := by rw [ru]; exact hcl
  have hcnot := Finset.disjoint_left.mp hcs hcC
  have hac' : a ≠ c := by intro h; exact hcnot (by simp [h])
  have hbc' : b ≠ c := by intro h; exact hcnot (by simp [h])
  have hcok : ∀ s ∈ insert b ({a} : Finset ℂ), dist c s ≠ 1 := by
    intro s hs heq
    rw [dist_comm] at heq
    rcases Finset.mem_insert.mp hs with h | h
    · subst s; apply hbc; simp [heq]
    · obtain rfl := Finset.mem_singleton.mp h
      apply hac; simp [heq]
  have htr := (hcxt c hcC hcok).2
  rw [show insert c (insert b ({a} : Finset ℂ)) = ({a,b,c} : Finset ℂ) by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm, or_comm]] at htr
  obtain ⟨hsq,hsr,hsi,hk,_⟩ := hT _ htr
  have hcard : ({a,b,c} : Finset ℂ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne,hac']), Finset.card_insert_of_notMem (by simp [hbc']), Finset.card_singleton]
  rw [hcard] at hk
  exact ⟨b,c,hne,hac',hbc',hdb,fun h => hac (Finset.mem_insert_of_mem h),
    fun h => hbc (Finset.mem_insert_of_mem h),hsq,hsr,hsi,hk⟩
#print axioms p188_three_seeds


namespace ThreeRows
open Finset
theorem blue188_gen_coords (z d : ℂ) (hd : ‖d‖ = 1) (s : ℂ) (i : ℕ)
    (ha : dist s (z + ((i:ℕ):ℂ)*d) = 1)
    (hb : dist s (z + ((i+1:ℕ):ℂ)*d) = 1) :
    ((s - z) / d).re = (i:ℝ)+1/2 ∧ ((s-z)/d).im ^ 2 = 3/4 := by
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
  have hre : ((s-z)/d).re = (i:ℝ)+1/2 := by nlinarith
  rw [hre] at h0
  exact ⟨hre, by nlinarith⟩



def Grid (A : Finset ℂ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ n : ℕ, dist x y = n

def Row (A : Finset ℂ) : Prop :=
  Grid A ∧ A.card = 3 ∧ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧
    ∀ u : ℂ, dist u x = 1 → dist u y = 1 → u ∈ A

lemma mid {a b u : ℂ} (ha : dist u a = 1) (hb : dist u b = 1)
    (hab : dist a b = 2) : 2*u = a+b := by
  have hpar : ∀ x y : ℂ, ‖x+y‖^2 + ‖x-y‖^2 = 2*‖x‖^2 + 2*‖y‖^2 := by
    intro x y
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have h := hpar (u-a) (u-b)
  rw [show u-a-(u-b)=b-a by ring, ←dist_eq_norm b a, ←dist_eq_norm u a, ←dist_eq_norm u b,
    ha,hb,dist_comm b a,hab] at h
  have h0 : u-a+(u-b)=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u-a+(u-b))])
  linear_combination h0

lemma centers {x y a b : ℂ} {X : Finset ℂ} (hg : Grid X)
    (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y)
    (hax : dist a x=1) (hay : dist a y=1) (hbx : dist b x=1) (hby : dist b y=1) :
    a=b ∨ dist a b ^ 2 = 3 := by
  obtain ⟨n, h⟩ := hg x hx y hy
  have hp : 0 < (n:ℝ) := h ▸ dist_pos.mpr hn
  have hu := dist_triangle x a y
  rw [h,dist_comm x a,hax,hay] at hu
  have h1 : 0 < n := by exact_mod_cast hp
  have h2 : n ≤ 2 := by exact_mod_cast (show (n:ℝ) ≤ 2 by linarith)
  interval_cases n
  · norm_num at h
    let d := y-x
    have hd : ‖d‖=1 := by unfold d; rw [←dist_eq_norm,dist_comm,h]
    have H : ∀ u, dist u x = 1 → dist u y = 1 →
        ((u-x)/d).re = 1/2 ∧ ((u-x)/d).im ^2 = 3/4 := by
      intro u hux huy
      simpa using blue188_gen_coords x d hd u 0 (by simpa using hux)
        (by simpa [d] using huy)
    obtain ⟨ar,ai⟩ := H a hax hay
    obtain ⟨br,bi⟩ := H b hbx hby
    have hh : dist a b = ‖(a-x)/d-(b-x)/d‖ := by
      rw [←sub_div,sub_sub_sub_cancel_right,norm_div,hd,div_one,dist_eq_norm]
    have he : dist a b ^ 2 = (((a-x)/d).im-((b-x)/d).im)^2 := by
      rw [hh,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,ar,br]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ai.trans bi.symm) with es | es
    · left
      rw [es,sub_self] at he
      exact dist_eq_zero.mp (by nlinarith)
    · right
      rw [he,es]
      nlinarith
  · norm_num at h
    left
    have eu := mid hax hay h
    have ev := mid hbx hby h
    linear_combination eu/2 - ev/2


lemma shared {X A : Finset ℂ} (gx : Grid X) (ga : Grid A)
    {x y a b : ℂ} (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y)
    (ha : a ∈ A) (hb : b ∈ A)
    (hax : dist a x=1) (hay : dist a y=1) (hbx : dist b x=1) (hby : dist b y=1) :
    a=b := by
  rcases centers gx hx hy hn hax hay hbx hby with e|e
  · exact e
  obtain ⟨n, h⟩ := ga a ha b hb
  rw [h] at e
  have hh : n^2 = 3 := by exact_mod_cast e
  exfalso
  by_cases g : n ≤ 1
  · nlinarith
  · have : 2 ≤ n := by omega
    nlinarith

def Tri (A B C : Finset ℂ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, dist a b ≠ 1 ∧ dist a c ≠ 1 ∧ dist b c ≠ 1

noncomputable def doubleSet (A W : Finset ℂ) : Finset ℂ := by
  classical
  exact W.filter fun u => 1 < (A.filter fun x => dist u x = 1).card

lemma free {A : Finset ℂ} (hA : Row A) (a : ℂ) : ∃ x ∈ A, dist a x ≠ 1 := by
  by_contra! hn
  obtain ⟨_,_,x,hx,y,hy,_,hf⟩ := hA
  have ha := hf a (hn x hx) (hn y hy)
  simpa using hn a ha

lemma separate {A B C : Finset ℂ} (hC : Row C) (hn : ¬ Tri A B C) : Disjoint A B := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨c,hc,he⟩ := free hC a
  exact hn ⟨a,ha,a,hb,c,hc,by simp,he,he⟩


lemma cyclic {A B C : Finset ℂ} (hn : ¬Tri A B C) : ¬Tri B C A := by
  rintro ⟨b,hb,c,hc,a,ha,hbc,hba,hca⟩
  exact hn ⟨a,ha,b,hb,c,hc,by rwa [dist_comm],by rwa [dist_comm],hbc⟩

lemma over {A B C : Finset ℂ} (hB : Row B) (hC : Row C) (hn : ¬Tri A B C)
    {a : ℂ} (ha : a ∈ A) :
    a ∈ doubleSet B (C ∪ A) ∨ a ∈ doubleSet C (A ∪ B) := by
  classical
  by_contra! hh
  have hl : ∀ (W U : Finset ℂ), Row W → a ∈ U → a ∉ doubleSet W U →
      ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ dist a u ≠ 1 ∧ dist a v ≠ 1 := by
    intro W U hw hu hbad
    have hle : (W.filter fun x => dist a x = 1).card ≤ 1 :=
      le_of_not_gt fun hh' => hbad (mem_filter.mpr ⟨hu,hh'⟩)
    have hcnt := card_filter_add_card_filter_not (s := W) (fun x => dist a x = 1)
    rw [hw.2.1] at hcnt
    obtain ⟨u,hu',v,hv',hne⟩ := one_lt_card.mp
      (show 1 < (W.filter fun x => ¬ dist a x = 1).card by omega)
    exact ⟨u,(mem_filter.mp hu').1,v,(mem_filter.mp hv').1,hne,
      (mem_filter.mp hu').2,(mem_filter.mp hv').2⟩
  obtain ⟨x,hx,y,hy,hxy,ax,ay⟩ := hl B (C ∪ A) hB (mem_union_right _ ha) hh.1
  obtain ⟨u,hu,v,hv,huv,au,av⟩ := hl C (A ∪ B) hC (mem_union_left _ ha) hh.2
  have e : ∀ b ∈ B, ∀ c ∈ C, dist a b ≠ 1 → dist a c ≠ 1 → dist b c = 1 := by
    intro b hb c hc hab hac
    exact Classical.byContradiction fun hbc => hn ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩
  exact hxy (shared hC.1 hB.1 hu hv huv hx hy (e _ hx _ hu ax au) (e _ hx _ hv ax av)
    (e _ hy _ hu ay au) (e _ hy _ hv ay av))

lemma unique {A B C : Finset ℂ} (hA : Row A) (hB : Row B) (hC : Row C)
    (hn : ¬Tri A B C) {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    ((B ∪ C).filter (fun p => dist p x=1 ∧ dist p y=1)).card ≤ 1 := by
  have hcros : ∀ a ∈ B, ∀ b ∈ C, dist a x=1 → dist a y=1 → dist b x=1 → dist b y=1 → False := by
    intro a ha b hb ax ay bx by'
    have hd : dist a b ≠ 1 := by
      rcases centers hA.1 hx hy hxy ax ay bx by' with he|he
      · simp [he]
      · intro hh; rw [hh] at he; norm_num at he
    obtain ⟨z,hz,haz⟩ := free hA a
    have hzx : z ≠ x := by rintro rfl; contradiction
    have hzy : z ≠ y := by rintro rfl; contradiction
    have hfill : A = {x,y,z} := by
      symm
      apply eq_of_subset_of_card_le
      · simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hx (And.intro hy hz)
      · rw [hA.2.1,card_insert_of_notMem (by simp [hxy,Ne.symm hzx]),
          card_insert_of_notMem (by simp [Ne.symm hzy]),card_singleton]
    have hbz : dist b z ≠ 1 := by
      obtain ⟨w,hw,hw'⟩ := free hA b
      rw [hfill] at hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · contradiction
      · contradiction
      · exact hw'
    exact hn ⟨z,hz,a,ha,b,hb,by rwa [dist_comm],by rwa [dist_comm],hd⟩
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨hab,ax,ay⟩ := mem_filter.mp ha
  obtain ⟨hbb,bx,by'⟩ := mem_filter.mp hb
  rcases mem_union.mp hab with ha'|ha' <;> rcases mem_union.mp hbb with hb'|hb'
  · exact shared hA.1 hB.1 hx hy hxy ha' hb' ax ay bx by'
  · exact (hcros a ha' b hb' ax ay bx by').elim
  · exact (hcros b hb' a ha' bx by' ax ay).elim
  · exact shared hA.1 hC.1 hx hy hxy ha' hb' ax ay bx by'


lemma bound {A B C : Finset ℂ} (hA : Row A) (hB : Row B) (hC : Row C)
    (hn : ¬Tri A B C) : (doubleSet A (B ∪ C)).card ≤ 2 := by
  classical
  obtain ⟨x,hx,y,hy,hxy,he⟩ := hA.2.2
  have hh : ({x,y} : Finset ℂ).card < A.card := by
    rw [hA.2.1,card_insert_of_notMem (by simp [hxy]),card_singleton]; decide
  obtain ⟨z,hz,hzn⟩ := exists_mem_notMem_of_card_lt_card hh
  simp only [mem_insert,mem_singleton,not_or] at hzn
  have hfill : A = {x,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hx (And.intro hy hz)
    · rw [hA.2.1,card_insert_of_notMem (by simp [hxy,Ne.symm hzn.1]),
        card_insert_of_notMem (by simp [Ne.symm hzn.2]),card_singleton]
  let P := fun a : ℂ => (B ∪ C).filter (fun p => dist p a=1 ∧ dist p z=1)
  have hsub : doubleSet A (B ∪ C) ⊆ P x ∪ P y := by
    intro u hu
    obtain ⟨hw,hk⟩ := mem_filter.mp hu
    have huA : u ∉ A := by
      intro h
      rcases mem_union.mp hw with hb|hc
      · exact disjoint_left.mp (separate hC hn) h hb
      · exact disjoint_left.mp (separate hB (cyclic (cyclic hn))) hc h
    have hnot : ¬(dist u x = 1 ∧ dist u y = 1) := fun ha => huA (he u ha.1 ha.2)
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hk
    obtain ⟨hi',ui⟩ := mem_filter.mp hi
    obtain ⟨hj',uj⟩ := mem_filter.mp hj
    rw [hfill] at hi' hj'
    simp only [mem_insert,mem_singleton] at hi' hj'
    rw [mem_union]
    simp only [P,mem_filter]
    rcases hi' with rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl <;>
      first | exact (hij rfl).elim | exact (hnot ⟨ui,uj⟩).elim | exact (hnot ⟨uj,ui⟩).elim |
        exact .inl ⟨hw,ui,uj⟩ | exact .inr ⟨hw,ui,uj⟩ |
        exact .inl ⟨hw,uj,ui⟩ | exact .inr ⟨hw,uj,ui⟩
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (unique hA hB hC hn hx hz (Ne.symm hzn.1)) (unique hA hB hC hn hy hz (Ne.symm hzn.2))))

theorem transversal {A B C : Finset ℂ} (hA : Row A) (hB : Row B) (hC : Row C) :
    Tri A B C := by
  classical
  by_contra hn
  have hn' := cyclic hn
  have hn'' := cyclic hn'
  let X := doubleSet A (B ∪ C)
  let Y := doubleSet B (C ∪ A)
  let Z := doubleSet C (A ∪ B)
  have hs : A ∪ B ∪ C ⊆ X ∪ Y ∪ Z := by
    intro a ha
    simp only [mem_union] at ha ⊢
    rcases ha with (ha | hb) | hc
    · exact (over hB hC hn ha).elim (fun h => .inl (.inr h)) Or.inr
    · exact (over hC hA hn' hb).elim Or.inr (fun h => .inl (.inl h))
    · exact .inl (over hA hB hn'' hc)
  have he : (A ∪ B ∪ C).card = 9 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨(separate hB hn'').symm,separate hA hn'⟩),
        card_union_of_disjoint (separate hC hn), hA.2.1,hB.2.1,hC.2.1]
  have hx : X.card ≤ 2 := bound hA hB hC hn
  have hy : Y.card ≤ 2 := bound hB hC hA hn'
  have hz : Z.card ≤ 2 := bound hC hA hB hn''
  have hle := (card_le_card hs).trans (card_union_le (X ∪ Y) Z)
  have hh := card_union_le X Y
  omega
#print axioms transversal
end ThreeRows


namespace ThreeRows
open Finset
lemma three_names {U : Finset (Finset ℂ)} (h : U.Nonempty) (hk : U.card ≤ 3) :
    ∃ A B C : Finset ℂ, U = {A,B,C} := by
  have hp := card_pos.mpr h
  interval_cases he : U.card
  · obtain ⟨a,rfl⟩ := card_eq_one.mp he
    exact ⟨a,a,a,by simp⟩
  · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp he
    exact ⟨a,b,b,by simp⟩
  · obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp he
    exact ⟨a,b,c,rfl⟩

theorem extend {Q S : Finset ℂ} {F : Finset (Finset ℂ)}
    (hs : S ⊆ Q) (hi : ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1)
    (hf : ∀ B ∈ F, B ⊆ Q)
    (hk : (F.filter (fun B => Disjoint B S)).card ≤ 3)
    (hw : ∀ B ∈ F, Disjoint B S →
      ∃ W : Finset ℂ, Row W ∧ W ⊆ B ∧ ∀ w ∈ W, ∀ s ∈ S, dist w s ≠ 1) :
    ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) ∧ ∀ B ∈ F, ∃ r ∈ B, r ∈ R := by
  classical
  let U := F.filter (fun B => Disjoint B S)
  have hx : ∀ B ∈ F, B ∉ U → ∃ r ∈ B, r ∈ S := by
    intro B hb he
    exact not_disjoint_iff.mp fun hd => he (mem_filter.mpr ⟨hb,hd⟩)
  by_cases h : U.Nonempty
  · obtain ⟨A,B,C,hu⟩ := three_names h hk
    have hA : A ∈ U := by rw [hu]; simp
    have hB : B ∈ U := by rw [hu]; simp
    have hC : C ∈ U := by rw [hu]; simp
    obtain ⟨X,hX,xA,xS⟩ := hw A (mem_filter.mp hA).1 (mem_filter.mp hA).2
    obtain ⟨Y,hY,yB,yS⟩ := hw B (mem_filter.mp hB).1 (mem_filter.mp hB).2
    obtain ⟨Z,hZ,zC,zS⟩ := hw C (mem_filter.mp hC).1 (mem_filter.mp hC).2
    obtain ⟨x,hx',y,hy',z,hz',hxy,hxz,hyz⟩ := transversal hX hY hZ
    have xx := xA hx'
    have yy := yB hy'
    have zz := zC hz'
    have addOne : ∀ D : Finset ℂ, (∀ a ∈ D, ∀ b ∈ D, dist a b ≠ 1) →
        ∀ t : ℂ, (∀ b ∈ D, dist t b ≠ 1) → ∀ a ∈ insert t D, ∀ b ∈ insert t D, dist a b ≠ 1 := by
      intro D hd t ht a ha b hb
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · simp
      · exact ht _ hb'
      · rw [dist_comm]; exact ht _ ha'
      · exact hd _ ha' _ hb'
    refine ⟨insert x (insert y (insert z S)), insert_subset (hf A (mem_filter.mp hA).1 xx)
      (insert_subset (hf B (mem_filter.mp hB).1 yy) (insert_subset (hf C (mem_filter.mp hC).1 zz) hs)), ?_, ?_⟩
    · have iz := addOne S hi z (zS z hz')
      have iy := addOne _ iz y (by
        intro s hm
        rcases mem_insert.mp hm with rfl|hm'
        · exact hyz
        · exact yS y hy' _ hm')
      apply addOne _ iy
      intro s hm
      simp only [mem_insert] at hm
      rcases hm with rfl|rfl|hm'
      · exact hxy
      · exact hxz
      · exact xS x hx' _ hm'
    · intro E he
      by_cases hm : E ∈ U
      · rw [hu] at hm
        simp only [mem_insert,mem_singleton] at hm
        rcases hm with rfl|rfl|rfl
        · exact ⟨x,xx,by simp⟩
        · exact ⟨y,yy,by simp⟩
        · exact ⟨z,zz,by simp⟩
      · obtain ⟨r,hr,hr'⟩ := hx E he hm
        exact ⟨r,hr,mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hr'))⟩
  · exact ⟨S,hs,hi,fun B hb => hx B hb (fun hm => h ⟨B,hm⟩)⟩
#print axioms extend
end ThreeRows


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


theorem blue188_bound (z d a b c : ℂ) (hd : ‖d‖ = 1)
    (hdis : ∀ i : ℕ, i < 8 → z + (i:ℂ)*d ∉ ({a,b,c} : Finset ℂ))
    (dab : dist a b ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ))
    (dac : dist a c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ))
    (dbc : dist b c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ)) :
    3 ≤ ((Finset.range 8).filter (fun i : ℕ => ∀ s ∈ ({a,b,c} : Finset ℂ),
      dist s (z+(i:ℂ)*d) ≠ 1)).card := by
  classical
  let p (i : ℕ) := z + (i:ℂ)*d
  let S : Finset ℂ := {a,b,c}
  let B (s : ℂ) := (Finset.range 8).filter (fun i => dist s (p i) = 1)
  have far : ∀ s ∈ S, ∀ i j : ℕ, i+2 ≤ j → j < 8 →
       dist s (p i) = 1 → dist s (p j) = 1 → False := by
    intro s hs i j hij hj hi hj'
    have hdist : dist (p j) (p i) = ((j-i:ℕ):ℝ) := by
      rw [dist_eq_norm, show p j - p i = ((j-i:ℕ):ℂ)*d by
        rw [Nat.cast_sub (by omega : i ≤ j)]
        unfold p
        ring, norm_mul, Complex.norm_natCast, hd, mul_one]
    have htri := dist_triangle (p j) (s) (p i)
    rw [hdist, dist_comm (p j), hj', hi] at htri
    have hle : j-i ≤ 2 := by exact_mod_cast (show ((j-i:ℕ):ℝ) ≤ 2 by linarith)
    have heq : j = i+2 := by omega
    have hab : ‖(p j - s) - (p i - s)‖ = 2 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hdist, show j-i = 2 by omega]
      norm_num
    have hpj : ‖p j - s‖ = 1 := by rw [← dist_eq_norm, dist_comm, hj']
    have hpi : ‖p i - s‖ = 1 := by rw [← dist_eq_norm, dist_comm, hi]
    have hpar : ∀ a c : ℂ, ‖a+c‖^2 + ‖a-c‖^2 = 2*‖a‖^2 + 2*‖c‖^2 := by
      intro a c
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    have H := hpar (p j - s) (p i - s)
    rw [hab, hpj, hpi] at H
    have hzero : (p j - s) + (p i - s) = 0 := by
      apply norm_eq_zero.mp
      nlinarith
    rw [heq] at hzero
    have hmid : z + ((i+1:ℕ):ℂ)*d = s := by
      unfold p at hzero
      push_cast at hzero ⊢
      linear_combination (norm := ring) hzero / 2
    exact hdis (i+1) (by omega) (hmid.symm ▸ hs)

  have pair : ∀ s ∈ S, 2 ≤ (B s).card →
      ∃ i : ℕ, i < 7 ∧ B s = {i,i+1} ∧ dist s (p i) = 1 ∧ dist s (p (i+1)) = 1 := by
    intro s hs h
    obtain ⟨i,hii,j,hjj,hij⟩ := Finset.one_lt_card.mp h
    wlog hlt : i < j generalizing i j
    · exact this j hjj i hii hij.symm (by omega)
    obtain ⟨hi,hei⟩ := Finset.mem_filter.mp hii
    obtain ⟨hj,hej⟩ := Finset.mem_filter.mp hjj
    rw [Finset.mem_range] at hi hj
    have hh : j = i+1 := by
      by_contra hne
      exact far s hs i j (by omega) hj hei hej
    subst j
    refine ⟨i,by omega,?_,hei,hej⟩
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hk
      obtain ⟨hk',hek⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hk'
      by_cases hki : k < i
      · exact (far s hs k (i+1) (by omega) hj hek hej).elim
      by_cases hik : i+1 < k
      · exact (far s hs i k (by omega) hk' hei hek).elim
      omega
    · rintro (rfl|rfl)
      · exact hii
      · exact hjj
  have small : ∀ s ∈ S, (B s).card ≤ 2 := by
    intro s hs
    by_cases h : 2 ≤ (B s).card
    · obtain ⟨i,_,he,_⟩ := pair s hs h
      rw [he]
      simp
    · omega
  have hdiff : ∀ x y : ℂ, dist x y ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ) →
      ∀ i j : ℕ, i < 7 → j < 7 → dist x (p i) = 1 → dist x (p (i+1)) = 1 →
         dist y (p j) = 1 → dist y (p (j+1)) = 1 → i%2 = j%2 → i = j := by
    intro x y hxy i j hi hj hxi hxi' hyj hyj' hmod
    by_contra hn
    have split : ∀ k : ℕ, k%2=i%2 → ∀ t : ℕ,
        p (k+t) = z+((i%2:ℕ):ℂ)*d + ((2*(k/2)+t:ℕ):ℂ)*d := by
      intro k hk t
      have he : k+t = i%2+(2*(k/2)+t) := by omega
      unfold p
      rw [he,Nat.cast_add]
      ring
    apply hxy
    apply blue188_dist (z+((i%2:ℕ):ℂ)*d) d x y hd (i/2) (j/2) (by omega) (by omega) (by omega)
    · have he := split i rfl 0; simp only [Nat.add_zero] at he; rw [← he]; exact hxi
    · rw [← split i rfl 1]; exact hxi'
    · have he := split j hmod.symm 0; simp only [Nat.add_zero] at he; rw [← he]; exact hyj
    · rw [← split j hmod.symm 1]; exact hyj'
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  have hc : c ∈ S := by simp [S]
  have ca := small a ha
  have cb := small b hb
  have cc := small c hc
  have hu : (B a ∪ B b ∪ B c).card ≤ 5 := by
    have hf := Finset.card_union_le (B a ∪ B b) (B c)
    have hg := Finset.card_union_le (B a) (B b)
    by_contra hn
    obtain ⟨i,hi,ei,hxi,hxi'⟩ := pair a ha (by omega)
    obtain ⟨j,hj,ej,hyj,hyj'⟩ := pair b hb (by omega)
    obtain ⟨k,hk,ek,hzk,hzk'⟩ := pair c hc (by omega)
    rcases (show i%2=j%2 ∨ i%2=k%2 ∨ j%2=k%2 by omega) with h|h|h
    · have he : B a = B b := by rw [ei,ej,hdiff a b dab i j hi hj hxi hxi' hyj hyj' h]
      rw [he,Finset.union_idempotent] at hn
      exact hn ((Finset.card_union_le _ _).trans (by omega))
    · have he : B a = B c := by rw [ei,ek,hdiff a c dac i k hi hk hxi hxi' hzk hzk' h]
      rw [← he,Finset.union_comm (B a) (B b),Finset.union_assoc,Finset.union_idempotent] at hn
      exact hn ((Finset.card_union_le _ _).trans (by omega))
    · have he : B b = B c := by rw [ej,ek,hdiff b c dbc j k hj hk hyj hyj' hzk hzk' h]
      rw [← he,Finset.union_assoc,Finset.union_idempotent] at hn
      exact hn ((Finset.card_union_le _ _).trans (by omega))
  let T := (Finset.range 8).filter (fun i => ∀ s ∈ S, dist s (p i) ≠ 1)
  have hall : Finset.range 8 ⊆ B a ∪ B b ∪ B c ∪ T := by
    intro i hi
    by_cases h : ∀ s ∈ S, dist s (p i) ≠ 1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    push Not at h
    obtain ⟨s,hs,he⟩ := h
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hs
    apply Finset.mem_union_left
    rcases hs with rfl|rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,he⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,he⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,he⟩)
  have hm := (Finset.card_le_card hall).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hm
  change 3 ≤ T.card
  omega

namespace ThreeRows

open Finset

theorem row_of_free (z d : ℂ) (hd : ‖d‖ = 1) (U : Finset ℕ) (hc : 3 ≤ U.card) :
    ∃ A : Finset ℂ, Row A ∧ A ⊆ U.image (fun i : ℕ => z+(i:ℂ)*d) := by
  classical
  let p (i : ℕ) := z+(i:ℂ)*d
  have hdist : ∀ i j : ℕ, i ≤ j → dist (p i) (p j) = ((j-i:ℕ):ℝ) := by
    intro i j hij
    rw [dist_comm, dist_eq_norm, show p j - p i = ((j-i:ℕ):ℂ)*d by
      rw [Nat.cast_sub hij]
      unfold p
      ring, norm_mul, Complex.norm_natCast, hd, mul_one]
  have hgrid : Grid (U.image p) := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rcases le_total i j with h|h
    · exact ⟨j-i,hdist i j h⟩
    · exact ⟨i-j,(dist_comm _ _).trans (hdist j i h)⟩
  have hne : ∀ i j : ℕ, i < j → p i ≠ p j := by
    intro i j hij
    apply dist_pos.mp
    rw [hdist i j hij.le]
    exact_mod_cast (show 0 < j-i by omega)
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  let i := U.min' hU
  have hi : i ∈ U := Finset.min'_mem U hU
  have h2 : 1 < (U.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp h2
  have hsort : ∃ j k : ℕ, j ∈ U ∧ k ∈ U ∧ i < j ∧ j < k := by
    obtain ⟨hj',hjU⟩ := Finset.mem_erase.mp hj
    obtain ⟨hk',hkU⟩ := Finset.mem_erase.mp hk
    have hij : i ≤ j := Finset.min'_le U j hjU
    have hik : i ≤ k := Finset.min'_le U k hkU
    rcases lt_or_gt_of_ne hjk with h|h
    · exact ⟨j,k,hjU,hkU,by omega,h⟩
    · exact ⟨k,j,hkU,hjU,by omega,h⟩
  obtain ⟨m,n,hm,hn,him,hmn⟩ := hsort
  let A : Finset ℂ := {p i,p m,p n}
  have hsub : A ⊆ U.image p := by
    intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
    · exact Finset.mem_image.mpr ⟨m,hm,rfl⟩
    · exact Finset.mem_image.mpr ⟨n,hn,rfl⟩
  have hin := him.trans hmn
  refine ⟨A, ⟨fun x hx y hy => hgrid x (hsub hx) y (hsub hy), ?_, p i, by simp [A], p n,
    by simp [A], hne i n hin, ?_⟩, hsub⟩
  · simp [A,hne i m him,hne i n hin,hne m n hmn]
  intro u hu hv
  have ht := dist_triangle (p i) u (p n)
  rw [hdist i n hin.le,dist_comm (p i) u,hu,hv] at ht
  have hle : n-i ≤ 2 := by exact_mod_cast (show ((n-i:ℕ):ℝ) ≤ 2 by linarith)
  have h2' : dist (p i) (p n) = 2 := by
    rw [hdist i n hin.le,show n-i = 2 by omega]
    norm_num
  have he := mid hu hv h2'
  have hu' : u = p m := by
    have hm' : m=i+1 := by omega
    have hn' : n=i+2 := by omega
    rw [hn'] at he
    rw [hm']
    unfold p at he ⊢
    push_cast at he ⊢
    linear_combination he / 2
  simp [hu', A]

theorem blue188_row_available (a b c : ℂ) (B : Finset ℂ)
    (hline : ∃ z d : ℂ, ‖d‖=1 ∧ B=(Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d))
    (hdis : Disjoint B ({a,b,c} : Finset ℂ))
    (dab : dist a b ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ))
    (dac : dist a c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ))
    (dbc : dist b c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ)) :
    ∃ W : Finset ℂ, Row W ∧ W ⊆ B ∧ ∀ w ∈ W, ∀ s ∈ ({a,b,c} : Finset ℂ), dist w s ≠ 1 := by
  classical
  obtain ⟨z,d,hd,rfl⟩ := hline
  have hn : ∀ i : ℕ, i < 8 → z+(i:ℂ)*d ∉ ({a,b,c} : Finset ℂ) := by
    intro i hi hmem
    exact Finset.disjoint_left.mp hdis
      (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩) hmem
  obtain ⟨W,hw,hsub⟩ := row_of_free z d hd _ (blue188_bound z d a b c hd hn dab dac dbc)
  refine ⟨W,hw,?_,?_⟩
  · intro w h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hsub h)
    exact Finset.mem_image.mpr ⟨i,(Finset.mem_filter.mp hi).1,rfl⟩
  · intro w h s hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hsub h)
    rw [dist_comm]
    exact (Finset.mem_filter.mp hi).2 s hs
#print axioms blue188_row_available
end ThreeRows
theorem p188_ranked_blocker_tree : ∀ (Q : Finset ℂ) (F : Finset (Finset ℂ)), (∀ B ∈ F, B ⊆ Q) →
  (¬ ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧
    ∀ A ∈ F, ∃ a ∈ A, a ∈ R) →
  ∀ R : Finset ℂ, R ⊆ Q → (∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1) →
    ∃ T : Finset (Finset ℂ), ∅ ∈ T ∧ ∀ S ∈ T,
      S ⊆ Q ∧ Disjoint S R ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧
      S.card + (F.filter (fun B => Disjoint B S)).card ≤ F.card ∧
      ∃ B ∈ F, Disjoint B S ∧ (∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1) ∧
        ∀ b ∈ B, (∀ s ∈ S, dist b s ≠ 1) → b ∉ R ∧ insert b S ∈ T :=
by
  classical
  intro Q F hQ hn R hr hir
  let miss := fun S : Finset ℂ => F.filter (fun B => Disjoint B S)
  let T := Q.powerset.filter fun S => Disjoint S R ∧
    (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) ∧ S.card + (miss S).card ≤ F.card
  refine ⟨T, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp, by simp, ?_⟩
    simpa only [Finset.card_empty, zero_add] using
      (Finset.card_le_card (show miss ∅ ⊆ F from Finset.filter_subset _ _))
  intro S hS
  obtain ⟨hsq, hsr, hi, hk⟩ := Finset.mem_filter.mp hS
  have hs := Finset.mem_powerset.mp hsq
  refine ⟨hs, hsr, hi, hk, ?_⟩
  let U := R.filter fun r => ∀ s ∈ S, dist r s ≠ 1
  have hu : ∀ r ∈ U, r ∈ R ∧ ∀ s ∈ S, dist r s ≠ 1 := fun _ h => Finset.mem_filter.mp h
  have hex : ∃ B ∈ F, Disjoint B (S ∪ U) := by
    by_contra! h
    apply hn
    refine ⟨S ∪ U, Finset.union_subset hs (fun _ hx => hr (hu _ hx).1), ?_, ?_⟩
    · intro x hx y hy _
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact hi x hx y hy
      · rw [dist_comm]; exact (hu y hy).2 x hx
      · exact (hu x hx).2 y hy
      · exact hir x (hu x hx).1 y (hu y hy).1
    · intro B hB
      exact Finset.not_disjoint_iff.mp (h B hB)
  obtain ⟨B, hB, hd⟩ := hex
  have hdS : Disjoint B S := Finset.disjoint_left.mpr fun _ hx hs' =>
    Finset.disjoint_left.mp hd hx (Finset.mem_union_left _ hs')
  have hblock : ∀ r ∈ B, r ∈ R → ∃ s ∈ S, dist r s = 1 := by
    intro r hrB hrR
    by_contra! hh
    exact Finset.disjoint_left.mp hd hrB (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrR, hh⟩))
  refine ⟨B, hB, hdS, hblock, ?_⟩
  intro b hb hbS
  have hbr : b ∉ R := by
    intro h
    obtain ⟨s, hs', hbs⟩ := hblock b hb h
    exact hbS s hs' hbs
  have hbs := Finset.disjoint_left.mp hdS hb
  refine ⟨hbr, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset (hQ B hB hb) hs), ?_, ?_, ?_⟩⟩
  · exact Finset.disjoint_left.mpr fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact hbr
      · exact Finset.disjoint_left.mp hsr h
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with hx0 | hxS
    · subst x
      rcases Finset.mem_insert.mp hy with hy0 | hyS
      · simp [hy0]
      · exact hbS y hyS
    · rcases Finset.mem_insert.mp hy with hy0 | hyS
      · rw [hy0, dist_comm]; exact hbS _ hxS
      · exact hi _ hxS _ hyS
  · have hlt : (miss (insert b S)).card < (miss S).card := by
      apply Finset.card_lt_card
      constructor
      · intro A ha
        obtain ⟨haf, had⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨haf, Finset.disjoint_left.mpr fun x hxa hxs =>
          Finset.disjoint_left.mp had hxa (Finset.mem_insert_of_mem hxs)⟩
      · intro h
        have hbad := (Finset.mem_filter.mp (h (show B ∈ miss S from Finset.mem_filter.mpr ⟨hB, hdS⟩))).2
        exact Finset.disjoint_left.mp hbad hb (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hbs]
    omega


open Finset
theorem p188_six_unconditional (Q : Finset ℂ) (F : Finset (Finset ℂ))
    (hF : ∀ B ∈ F, B ⊆ Q ∧ ∃ z d : ℂ, ‖d‖ = 1 ∧
      B = (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d))
    (hsize : F.card ≤ 6) :
    ∃ R : Finset ℂ, R ⊆ Q ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y ≠ 1) ∧
      ∀ B ∈ F, ∃ b ∈ B, b ∈ R := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : F.Nonempty
    · obtain ⟨A,ha⟩ := h
      obtain ⟨R,hr,hi,hh⟩ := ih (F.erase A) (Finset.erase_ssubset ha)
        (fun B hb => hF B (Finset.mem_erase.mp hb).2)
        ((card_le_card (erase_subset _ _)).trans hsize)
      have hi' : ∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1 := by
        intro x hx y hy
        by_cases e : x = y
        · simp [e]
        · exact hi x hx y hy e
      obtain ⟨z,d,hd,he⟩ := (hF A ha).2
      have hz : z ∈ A := by
        rw [he]
        exact mem_image.mpr ⟨0, by simp, by simp⟩
      by_contra hn
      have ht := p188_ranked_blocker_tree Q F (fun B hb => (hF B hb).1) hn
      obtain ⟨b,c,_,_,_,dab,dac,dbc,hsq,_,hsi,hk⟩ :=
        p188_three_seeds Q F ht (fun B hb => (hF B hb).2) A ha R hr hi' hh z hz
      obtain ⟨U,hu,hui,huh⟩ := ThreeRows.extend hsq hsi (F := F) (fun B hb => (hF B hb).1)
        (by omega) (fun B hb hdis =>
          ThreeRows.blue188_row_available z b c B (hF B hb).2 hdis dab dac dbc)
      exact hn ⟨U,hu,fun x hx y hy _ => hui x hx y hy,huh⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,by simp⟩
#print axioms p188_six_unconditional
