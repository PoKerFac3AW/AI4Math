import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Tauto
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

end ThreeRows
namespace EightInter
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

end EightInter
noncomputable section
open Finset
open scoped Classical
namespace LatticeEight
def eta : ℂ := (1+(Real.sqrt 3:ℂ)*Complex.I)/2
def InGrid (z d x : ℂ) : Prop := ∃ m n : ℤ, x = z+((m:ℂ)+(n:ℂ)*eta)*d
end LatticeEight
namespace EightBlocks
open LatticeEight
def line (z d : ℂ) := (range 8).image (fun i : ℕ => z+(i:ℂ)*d)
def aligned (z d w e : ℂ) : Prop := (e=d ∨ e= -d) ∧ InGrid z d w
lemma reflA (z d : ℂ) : aligned z d z d := ⟨.inl rfl,0,0,by simp⟩
lemma symmA {z d w e : ℂ} (h : aligned z d w e) : aligned w e z d := by
  obtain ⟨h,m,n,hm⟩ := h
  rcases h with rfl|rfl
  · exact ⟨.inl rfl,-m,-n,by rw [hm];push_cast;ring⟩
  · exact ⟨.inr (by simp),m,n,by rw [hm];ring⟩
lemma transA {z d w e u f : ℂ} (h : aligned z d w e) (g : aligned w e u f) :
    aligned z d u f := by
  obtain ⟨h,m,n,hm⟩ := h
  obtain ⟨g,i,j,hi⟩ := g
  refine ⟨by rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> simp,?_⟩
  rcases h with rfl|rfl
  · exact ⟨m+i,n+j,by rw [hi,hm];push_cast;ring⟩
  · exact ⟨m-i,n-j,by rw [hi,hm];push_cast;ring⟩
lemma line_in {z d w e : ℂ} (h : aligned z d w e) (a : ℂ) (ha : a ∈ line w e) :
    InGrid z d a := by
  obtain ⟨h,m,n,hm⟩ := h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  rcases h with rfl|rfl
  · exact ⟨m+i,n,by rw [hm];push_cast;ring⟩
  · exact ⟨m-i,n,by rw [hm];push_cast;ring⟩
def double (B : Finset ℂ) (a : ℂ) : Prop :=
  ∃ x∈B, ∃ y∈B, x≠y ∧ dist a x=1 ∧ dist a y=1
lemma apex {z d a : ℂ} (hd : ‖d‖=1) (ha : a∉line z d) (h : double (line z d) a) :
    ∃ i : ℕ, i < 7 ∧ ((a-z)/d).re = (i:ℝ)+1/2 ∧ ((a-z)/d).im^2=3/4 := by
  obtain ⟨x,hx,y,hy,hxy,hax,hay⟩ := h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hne : i ≠ j := by intro he; subst j; contradiction
  wlog he : i<j generalizing i j
  · exact this j hj i hi hxy.symm hay hax hne.symm (by omega)
  rw [mem_range] at hi hj
  have hdist : dist (z+(j:ℂ)*d) (z+(i:ℂ)*d) = ((j-i:ℕ):ℝ) := by
    rw [dist_eq_norm, show z+(j:ℂ)*d-(z+(i:ℂ)*d) = ((j-i:ℕ):ℂ)*d by
      rw [Nat.cast_sub he.le]; ring, norm_mul, Complex.norm_natCast, hd, mul_one]
  have ht := dist_triangle (z+(j:ℂ)*d) a (z+(i:ℂ)*d)
  rw [hdist,dist_comm _ a,hay,hax] at ht
  have hle : j-i≤2 := by exact_mod_cast (show ((j-i:ℕ):ℝ)≤2 by linarith)
  by_cases es : j=i+1
  · subst j; exact ⟨i,by omega,EightInter.blue188_gen_coords z d hd a i hax hay⟩
  have eq : j=i+2 := by omega
  have H := ThreeRows.mid hay hax (by rw [hdist,show j-i=2 by omega]; norm_num)
  apply False.elim
  apply ha
  refine mem_image.mpr ⟨i+1,mem_range.mpr (by omega),?_⟩
  subst j; push_cast at H ⊢; linear_combination -H/2

lemma apex_grid {z d a : ℂ} {i : ℕ} (hd : ‖d‖=1)
    (hr : ((a-z)/d).re=(i:ℝ)+1/2) (hi : ((a-z)/d).im^2=3/4) : InGrid z d a := by
  have hn : d≠0 := by intro he; simp [he] at hd
  have hs : ((Real.sqrt 3)/2)^2 = 3/4 := by nlinarith [Real.sq_sqrt (by norm_num : (3:ℝ)≥0)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hi.trans hs.symm) with hp|hp
  · refine ⟨i,1,?_⟩
    rw [←sub_eq_iff_eq_add',←div_eq_iff hn]
    apply Complex.ext <;> simp [eta,hr,hp] <;> ring
  · refine ⟨i+1,-1,?_⟩
    rw [←sub_eq_iff_eq_add',←div_eq_iff hn]
    apply Complex.ext <;> simp [eta,hr,hp] <;> ring

lemma cross {z d w e : ℂ} (hd : ‖d‖=1) (he : ‖e‖=1) (hs : Disjoint (line z d) (line w e))
    (hn : ¬ aligned z d w e) {a b : ℂ} (ha : a∈line w e) (hb : b∈line w e)
    (da : double (line z d) a) (db : double (line z d) b) : a=b := by
  by_contra hne
  obtain ⟨i,hi,ar,ai⟩ := apex hd (fun hx => disjoint_left.mp hs hx ha) da
  obtain ⟨j,hj,br,bi⟩ := apex hd (fun hx => disjoint_left.mp hs hx hb) db
  clear da db
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  rw [mem_range] at hu hv
  have huv : u≠v := by intro hh; subst v; contradiction
  wlog hw : u<v generalizing u v i j
  · exact this j hj i hi v hv u hu hne.symm br bi ar ai huv.symm (by omega)
  let x := (w+(u:ℂ)*e-z)/d
  let y := (w+(v:ℂ)*e-z)/d
  have dn : d≠0 := by intro h; simp [h] at hd
  have diff : y-x=((v:ℂ)-u)*(e/d) := by unfold x y; field_simp; ring
  have ds : ‖y-x‖ = (v:ℝ)-u := by
    rw [diff,norm_mul,norm_div,he,hd,div_one,mul_one,←Nat.cast_sub hw.le,Complex.norm_natCast,Nat.cast_sub hw.le]
  have dr : (y-x).re=(j:ℝ)-i := by rw [Complex.sub_re,show y.re=_ from br,show x.re=_ from ar];ring
  have di : (y-x).im=y.im-x.im := by simp
  change x.im^2=3/4 at ai
  change y.im^2=3/4 at bi
  have d2 : ((v:ℝ)-u)^2=((j:ℝ)-i)^2+(y.im-x.im)^2 := by
    rw [←ds,Complex.sq_norm,Complex.normSq_apply,dr,di];ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (bi.trans ai.symm) with hg|hg
  · have ee : e=d ∨ e= -d := by
      rw [hg,sub_self] at d2
      have hx : y-x = ((j:ℂ)-i) := by apply Complex.ext <;> simp [dr,di,hg,Complex.sub_re,show y.re=_ from br,show x.re=_ from ar] <;> ring
      have h0 : (v:ℂ)-(u:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast hw.ne')
      have es := sq_eq_sq_iff_eq_or_eq_neg.mp (show ((j:ℝ)-i)^2=((v:ℝ)-u)^2 by linarith)
      rw [diff] at hx
      rcases es with eq|eq
      · have eq' : (j:ℂ)-i=(v:ℂ)-u := by exact_mod_cast eq
        rw [eq'] at hx
        exact .inl ((div_eq_one_iff_eq dn).mp (mul_left_cancel₀ h0 (by simpa using hx)))
      · have eq' : (j:ℂ)-i=-((v:ℂ)-u) := by exact_mod_cast eq
        rw [eq'] at hx
        have hk : e/d= -1 := mul_left_cancel₀ h0 (by simpa using hx)
        exact .inr (by simpa using (div_eq_iff dn).mp hk)
    obtain ⟨m,n,hg'⟩ := apex_grid hd ar ai
    apply hn
    refine ⟨ee,?_⟩
    rcases ee with rfl|rfl
    · exact ⟨m-u,n,by push_cast;linear_combination hg'⟩
    · exact ⟨m+u,n,by push_cast;linear_combination hg'⟩
  · have eq : ((v:ℝ)-u)^2=((j:ℝ)-i)^2+3 := by rw [hg] at d2; nlinarith
    have ez : ((v:ℤ)-u)^2=((j:ℤ)-i)^2+3 := by exact_mod_cast eq
    have hm : (v:ℤ)-u>0 := by omega
    have h1 : (j:ℤ)-i < (v:ℤ)-u := by nlinarith
    have h2 : (i:ℤ)-j < (v:ℤ)-u := by nlinarith
    have h3 : ((j:ℤ)-i)^2 ≤ ((v:ℤ)-u-1)^2 := by
      have h4 : 0≤((v:ℤ)-u-1-((j:ℤ)-i))*((v:ℤ)-u-1+((j:ℤ)-i)) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
    have h4 : (v:ℤ)-u ≤ 2 := by nlinarith
    have h5 : v=u+2 := by
      by_contra h; have : (v:ℤ)-u=1 := by omega
      rw [this] at ez; nlinarith
    have hm1 : ((j:ℤ)-i)^2=1 := by rw [show (v:ℤ)-u=2 by omega] at ez; nlinarith
    have hm2 := sq_eq_sq_iff_eq_or_eq_neg.mp (show ((j:ℤ)-i)^2=(1:ℤ)^2 by linarith)
    have hav : (i:ℤ)+j+1=2*((max i j:ℕ):ℤ) := by omega
    have hav' : (i:ℝ)+j+1=2*((max i j:ℕ):ℝ) := by exact_mod_cast hav
    have ht : x+y=2*((max i j:ℕ):ℂ) := by
      apply Complex.ext
      · rw [Complex.add_re,show x.re=_ from ar,show y.re=_ from br]
        simp; linarith
      · simp [hg]
    unfold x y at ht
    rw [←add_div,div_eq_iff dn] at ht
    subst v
    apply disjoint_left.mp hs (a:=z+((max i j:ℕ):ℂ)*d)
    · exact mem_image.mpr ⟨_,mem_range.mpr (by omega : max i j<8),rfl⟩
    · refine mem_image.mpr ⟨u+1,mem_range.mpr (by omega),?_⟩
      push_cast at ht ⊢
      linear_combination ht/2
#print axioms cross
end EightBlocks
end

