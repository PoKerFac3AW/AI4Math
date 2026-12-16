import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
namespace BlueEleven
def triples : List (ℕ × ℕ × ℕ) := [(2,14,45),(3,36,105),(3,45,96),(4,60,117),(4,76,189),(2,44,45),(5,110,153),(10,105,1377),(5,140,297),(10,135,2673),(5,155,288),(5,75,648),(2,62,21),(6,234,429),(3,126,105),(1,10,9),(1,57,0),(1,60,9),(2,65,81),(2,15,81),(2,41,225),(1,39,0),(1,60,0),(1,63,0),(1,28,0),(1,49,0),(1,44,0),(1,51,0),(1,19,0),(1,40,0),(1,12,0),(1,33,0),(7,294,225)]
def vals : List ℤ := [1,4,7,9,12,16,19,25,28,36,39]
def pts : List (ℤ × ℤ) := [(420,529200),(-840,0),(210,661500),(-420,529200),(1470,661500),(2100,529200),(140,686000),(-280,627200),(2380,686000),(2800,627200),(525,429975),(105,694575),(-210,661500),(2835,429975),(3255,694575),(3570,661500),(588,359856),(84,698544),(-168,677376),(3612,359856),(4116,698544),(4368,677376),(630,308700),(70,700700),(-140,686000),(4410,308700),(4970,700700),(5180,686000),(660,270000),(5220,270000),(1260,529200),(1050,661500),(2310,661500),(2940,529200),(980,686000),(560,627200),(3220,686000),(3640,627200),(1365,429975),(945,694575),(630,661500),(3675,429975),(4095,694575),(4410,661500),(1428,359856),(924,698544),(672,677376),(4452,359856),(4956,698544),(5208,677376),(1470,308700),(910,700700),(700,686000),(5250,308700),(5810,700700),(6020,686000),(6720,0),(1890,661500),(3150,661500),(3780,529200),(1820,686000),(1400,627200),(4060,686000),(4480,627200),(2205,429975),(1785,694575),(4515,429975),(4935,694575),(5250,661500),(2268,359856),(1764,698544),(1512,677376),(5292,359856),(5796,698544),(6048,677376),(2730,661500),(3990,661500),(4620,529200),(2660,686000),(2240,627200),(4900,686000),(5320,627200),(3045,429975),(2625,694575),(5355,429975),(5775,694575),(6090,661500),(4830,661500),(5460,529200),(3500,686000),(3080,627200),(5740,686000),(6160,627200),(5670,661500),(6300,529200)]
def hit (p : ℤ × ℤ) (i : ℕ) : Bool :=
  [705600,2822400,4939200,6350400,8467200,11289600,13406400,17640000,19756800,25401600,27518400].contains ((p.1-840*(i:ℤ))^2+p.2)
def ok (p : ℤ × ℤ) : Bool :=
  decide (0 ≤ p.2) && ((List.range 8).all fun i => decide (0 < (p.1-840*(i:ℤ))^2+p.2))
def proj (i j : ℕ) (a b : ℤ) : ℤ × ℤ :=
  let k := (j:ℤ)-i
  let X := 840*(i:ℤ) + (420/k)*(a-b+k^2)
  (X, 705600*a - (X-840*(i:ℤ))^2)
def covers (p q : ℤ × ℤ) : Bool :=
  (List.range 8).all fun i => hit p i || hit q i
def leftHole (p : ℤ × ℤ) := ((List.range 8).filter (fun i => !hit p i))[0]?.getD 0
def rightHole (p : ℤ × ℤ) := ((List.range 8).filter (fun i => !hit p i))[1]?.getD 0
def exc (m r : ℤ) : Bool :=
  decide ((m ≤ 5292000 ∧ r ≤ (m-5292000)^2) ∨
    (45158400 < m ∧ r < (m-45158400)^2) ∨
    ((m-5292000)^2 ≤ r ∧ (m-45158400)^2 < r))
def good (p q : ℤ × ℤ) : Bool :=
  let m := (p.1-q.1)^2+p.2+q.2
  let r := 4*p.2*q.2
  exc m r || triples.any fun t =>
    decide (m * t.1 = 705600*(t.2.1:ℤ) ∧ r * (t.1:ℤ)^2 = 705600^2*(t.2.2:ℤ))
def om1 (i : ℕ) := if i = 0 then 1 else 0
def om2 (i : ℕ) := if i < 2 then 2 else 1
theorem scale : ((List.range 8).all fun i => (List.range 8).all fun j =>
    decide (i = j ∨ 420/((j:ℤ)-i)*((j:ℤ)-i) = 420)) = true := by decide +kernel
theorem single : ((List.range 8).all fun i => vals.all fun a => vals.all fun b =>
    let p := proj (om1 i) (om2 i) a b
    !(ok p && ((List.range 8).all fun j => decide (i=j) || hit p j)) ||
    decide ((p.1-840*(i:ℤ))^2 + p.2 = 2116800)) = true := by decide +kernel
theorem allpts : ((List.range 8).all fun i => (List.range 8).all fun j => vals.all fun b =>
    let p := proj i j 1 b
    decide (i=j) || !ok p || pts.contains p) = true := by decide +kernel
theorem holes : (pts.all fun p =>
    decide (leftHole p < 8 ∧ rightHole p < 8 ∧ leftHole p ≠ rightHole p) &&
    !hit p (leftHole p) && !hit p (rightHole p)) = true := by decide +kernel
def check (p : ℤ × ℤ) : Bool := vals.all fun a => vals.all fun b =>
    let q := proj (leftHole p) (rightHole p) a b
    !covers p q || !ok q || good p q
theorem table : (pts.all check) = true := by decide +kernel

def Bad (x y : ℝ) (i : ℕ) : Prop := ∃ a ∈ vals, (x-(i:ℝ))^2+y^2 = (a:ℝ)
theorem bad_of_mem (x y : ℝ) (i : ℕ)
    (h : (x-(i:ℝ))^2+y^2 ∈ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ)) : Bad x y i := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨1,by decide,by norm_num; exact h⟩
  · exact ⟨4,by decide,by norm_num; exact h⟩
  · exact ⟨7,by decide,by norm_num; exact h⟩
  · exact ⟨9,by decide,by norm_num; exact h⟩
  · exact ⟨12,by decide,by norm_num; exact h⟩
  · exact ⟨16,by decide,by norm_num; exact h⟩
  · exact ⟨19,by decide,by norm_num; exact h⟩
  · exact ⟨25,by decide,by norm_num; exact h⟩
  · exact ⟨28,by decide,by norm_num; exact h⟩
  · exact ⟨36,by decide,by norm_num; exact h⟩
  · exact ⟨39,by decide,by norm_num; exact h⟩

def Coord (x y : ℝ) (p : ℤ × ℤ) : Prop := (p.1:ℝ)=840*x ∧ (p.2:ℝ)=705600*y^2

theorem projected (x y : ℝ) (i j : ℕ) (hi : i < 8) (hj : j < 8) (hne : i ≠ j)
    (a b : ℤ) (ea : (x-(i:ℝ))^2+y^2 = (a:ℝ)) (eb : (x-(j:ℝ))^2+y^2 = (b:ℝ)) :
    Coord x y (proj i j a b) := by
  have h := scale
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have he := (h i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)).resolve_left hne
  let w : ℤ := 420/((j:ℤ)-i)
  have hw : (w:ℝ)*((j:ℝ)-i) = 420 := by
    change w*((j:ℤ)-i)=420 at he
    exact_mod_cast he
  let p := proj i j a b
  have hx : (p.1:ℝ)=840*x := by
    have hX : p.1=840*(i:ℤ) + w*(a-b+((j:ℤ)-i)^2) := rfl
    rw [hX]
    push_cast
    rw [show (a:ℝ)-b+((j:ℝ)-i)^2 = ((j:ℝ)-i)*(2*(x-i)) by linarith, ← mul_assoc, hw]
    ring
  refine ⟨hx,?_⟩
  change (p.2:ℝ)=705600*y^2
  have he' : p.2=705600*a-(p.1-840*(i:ℤ))^2 := rfl
  rw [he']
  push_cast
  rw [hx, ← ea]
  ring

theorem value (x y : ℝ) (p : ℤ × ℤ) (hc : Coord x y p) (i : ℕ) :
    (((p.1-840*(i:ℤ))^2+p.2 : ℤ):ℝ) = 705600*((x-(i:ℝ))^2+y^2) := by
  push_cast
  rw [hc.1,hc.2]
  ring

theorem valid (x y : ℝ) (p : ℤ × ℤ) (hc : Coord x y p)
    (h : ∀ i : ℕ, i < 8 → 0 < (x-(i:ℝ))^2+y^2) : ok p = true := by
  simp only [ok,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · have hh : (0:ℝ) ≤ p.2 := by rw [hc.2]; positivity
    exact_mod_cast hh
  intro i hi
  have hr : (0:ℝ) < (((p.1-840*(i:ℤ))^2+p.2 : ℤ):ℝ) := by
    rw [value x y p hc i]
    exact mul_pos (by norm_num) (h i (List.mem_range.mp hi))
  exact_mod_cast hr

theorem found (x y : ℝ) (p : ℤ × ℤ) (hc : Coord x y p) (i : ℕ)
    (hi : Bad x y i) : hit p i = true := by
  obtain ⟨a,ha,ea⟩ := hi
  have hr := value x y p hc i
  rw [ea] at hr
  have he : (p.1-840*(i:ℤ))^2+p.2 = 705600*a := by exact_mod_cast hr
  unfold hit
  rw [he]
  simp [vals] at ha
  rcases ha with h|h|h|h|h|h|h|h|h|h|h <;> subst a <;> decide

theorem multi (x y u v : ℝ) (i : ℕ) (hi : i < 8) (he : (x-(i:ℝ))^2+y^2=1)
    (hu : ∀ j : ℕ, j < 8 → 0 < (u-(j:ℝ))^2+v^2)
    (hd : 15/2 < (x-u)^2+(y-v)^2)
    (h : ∀ j : ℕ, j < 8 → Bad x y j ∨ Bad u v j) :
    ∃ j : ℕ, j < 8 ∧ i ≠ j ∧ Bad x y j := by
  by_contra hn
  have hall : ∀ j : ℕ, j < 8 → i ≠ j → Bad u v j := by
    intro j hj hne
    exact (h j hj).resolve_left (fun hh => hn ⟨j,hj,hne,hh⟩)
  have ho : om1 i < 8 ∧ om2 i < 8 ∧ i ≠ om1 i ∧ i ≠ om2 i ∧ om1 i ≠ om2 i := by
    unfold om1 om2
    split_ifs <;> omega
  obtain ⟨h1,h2,h3,h4,h5⟩ := ho
  obtain ⟨a,ha,ea⟩ := hall _ h1 h3
  obtain ⟨b,hb,eb⟩ := hall _ h2 h4
  let p := proj (om1 i) (om2 i) a b
  have hc : Coord u v p := projected u v _ _ h1 h2 h5 a b ea eb
  have hp := valid u v p hc hu
  have hhit : ((List.range 8).all fun j => decide (i=j) || hit p j) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    rw [Bool.or_eq_true,decide_eq_true_eq]
    exact or_iff_not_imp_left.mpr fun hne => found u v p hc j (hall j (List.mem_range.mp hj) hne)
  have H := single
  rw [List.all_eq_true] at H
  have H' := H i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at H'
  have H'' := H' a ha
  rw [List.all_eq_true] at H''
  have hs := H'' b hb
  change (!(ok p && ((List.range 8).all fun j => decide (i=j) || hit p j)) ||
    decide ((p.1-840*(i:ℤ))^2 + p.2 = 2116800)) = true at hs
  rw [hp,hhit] at hs
  have heq : (p.1-840*(i:ℤ))^2+p.2=2116800 := by simpa using hs
  have hq := value u v p hc i
  rw [heq] at hq
  norm_num at hq
  nlinarith only [he, hq, hd, sq_nonneg (2*(x-(i:ℝ)) + (u-(i:ℝ))), sq_nonneg (2*y+v)]

theorem candidates (x y u v : ℝ)
    (hx : ∀ i : ℕ, i < 8 → 0 < (x-(i:ℝ))^2+y^2)
    (hu : ∀ i : ℕ, i < 8 → 0 < (u-(i:ℝ))^2+v^2)
    (hunit : ∃ i : ℕ, i < 8 ∧ (x-(i:ℝ))^2+y^2 = 1)
    (hd : 15/2 < (x-u)^2+(y-v)^2)
    (h : ∀ i : ℕ, i < 8 → Bad x y i ∨ Bad u v i) :
    ∃ p ∈ pts, Coord x y p ∧ ∃ a ∈ vals, ∃ b ∈ vals,
      Coord u v (proj (leftHole p) (rightHole p) a b) := by
  obtain ⟨i,hi,he⟩ := hunit
  obtain ⟨j,hj,hne,c,hc,ec⟩ := multi x y u v i hi he hu hd h
  let p := proj i j 1 c
  have hcp : Coord x y p := projected x y i j hi hj hne 1 c (by simpa using he) ec
  have hp := valid x y p hcp hx
  have hm : p ∈ pts := by
    have H := allpts
    simp only [List.all_eq_true] at H
    have h0 := H i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) c hc
    change (decide (i=j) || !ok p || pts.contains p) = true at h0
    simpa [hp,hne] using h0
  have ht := List.all_eq_true.mp holes p hm
  simp only [Bool.and_eq_true, decide_eq_true_eq,Bool.not_eq_true'] at ht
  obtain ⟨⟨⟨hl,hr,hlr⟩,hfl⟩,hfr⟩ := ht
  obtain ⟨a,ha,ea⟩ := (h _ hl).resolve_left (fun ht => by
    have h1 := found x y p hcp _ ht; simp [hfl] at h1)
  obtain ⟨b,hb,eb⟩ := (h _ hr).resolve_left (fun ht => by
    have h1 := found x y p hcp _ ht; simp [hfr] at h1)
  exact ⟨p,hm,hcp,a,ha,b,hb,projected u v _ _ hl hr hlr a b ea eb⟩

theorem evaluate (x y u v : ℝ) (p q : ℤ × ℤ) (hp : Coord x y p) (hq : Coord u v q)
    (hd : 15/2 < (x-u)^2+(y-v)^2)
    (h64 : (x-u)^2+(y-v)^2 ≤ 64) (hg : good p q = true) :
    ∃ t ∈ triples, (((x-u)^2+(y-v)^2)*t.1 - t.2.1)^2 = (t.2.2 : ℝ) := by
  let M := (p.1-q.1)^2+p.2+q.2
  let R := 4*p.2*q.2
  let d := (x-u)^2+(y-v)^2
  let D := 705600*d
  have hsq : ((M:ℝ)-D)^2 = (R:ℝ) := by
    unfold M R D d
    push_cast
    rw [hp.1,hp.2,hq.1,hq.2]
    ring
  have hl : 5292000 < D := by unfold D d; linarith
  have hh : D ≤ 45158400 := by unfold D d; linarith
  change (exc M R || triples.any fun t =>
    decide (M * t.1 = 705600*(t.2.1:ℤ) ∧ R * (t.1:ℤ)^2 = 705600^2*(t.2.2:ℤ))) = true at hg
  rw [Bool.or_eq_true] at hg
  rcases hg with he|ht
  · unfold exc at he
    rw [decide_eq_true_eq] at he
    have H : ((M:ℝ) ≤ 5292000 ∧ (R:ℝ) ≤ ((M:ℝ)-5292000)^2) ∨
        (45158400 < (M:ℝ) ∧ (R:ℝ) < ((M:ℝ)-45158400)^2) ∨
        (((M:ℝ)-5292000)^2 ≤ (R:ℝ) ∧ ((M:ℝ)-45158400)^2 < (R:ℝ)) := by
      exact_mod_cast he
    exfalso
    rcases H with ⟨hm,hr⟩|⟨hm,hr⟩|⟨hr,hs⟩
    · nlinarith only [hr, hsq, mul_pos (sub_pos.mpr hl) (show 0 < D+5292000-2*(M:ℝ) by linarith)]
    · nlinarith only [hr,hsq,mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*(M:ℝ)-45158400-D by linarith)]
    · by_cases hm : (M:ℝ) ≤ D
      · nlinarith only [hs,hsq,mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 45158400+D-2*(M:ℝ) by linarith)]
      · nlinarith only [hr,hsq,mul_pos (sub_pos.mpr hl) (show 0 < 2*(M:ℝ)-D-5292000 by linarith)]
  · obtain ⟨t,ht,hval⟩ := List.any_eq_true.mp ht
    rw [decide_eq_true_eq] at hval
    have hm : (M:ℝ)*t.1 = 705600*(t.2.1:ℝ) := by exact_mod_cast hval.1
    have hr : (R:ℝ)*(t.1:ℝ)^2 = 705600^2*(t.2.2:ℝ) := by exact_mod_cast hval.2
    refine ⟨t,ht,?_⟩
    change (d*(t.1:ℝ)-(t.2.1:ℝ))^2 = (t.2.2:ℝ)
    have he : ((M:ℝ)-D)*(t.1:ℝ) = -705600*(d*(t.1:ℝ)-(t.2.1:ℝ)) := by
      unfold D
      linarith only [hm]
    have hv := congrArg (fun z : ℝ => z^2) he
    rw [mul_pow,hsq,hr] at hv
    linarith only [hv]

theorem classify
    (x y u v : ℝ) (hx : ∀ i : ℕ, i < 8 → 0 < (x-(i:ℝ))^2+y^2)
    (hu : ∀ i : ℕ, i < 8 → 0 < (u-(i:ℝ))^2+v^2)
    (hunit : ∃ i : ℕ, i < 8 ∧ (x-(i:ℝ))^2+y^2 = 1)
    (hd : 15/2 < (x-u)^2+(y-v)^2)
    (h64 : (x-u)^2+(y-v)^2 ≤ 64)
    (hcover : ∀ i : ℕ, i < 8 → (x-(i:ℝ))^2+y^2 ∈ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ) ∨
      (u-(i:ℝ))^2+v^2 ∈ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ)) :
    ∃ t ∈ triples, (((x-u)^2+(y-v)^2)*t.1 - t.2.1)^2 = (t.2.2 : ℝ) := by
  have h : ∀ i : ℕ, i < 8 → Bad x y i ∨ Bad u v i :=
    fun i hi => (hcover i hi).imp (bad_of_mem x y i) (bad_of_mem u v i)
  obtain ⟨p,hp,hcp,a,ha,b,hb,hcq⟩ := candidates x y u v hx hu hunit hd h
  let q := proj (leftHole p) (rightHole p) a b
  have hq := valid u v q hcq hu
  have hh : covers p q = true := by
    apply List.all_eq_true.mpr
    intro i hi
    rw [Bool.or_eq_true]
    exact (h i (List.mem_range.mp hi)).imp (found x y p hcp i) (found u v q hcq i)
  have H := List.all_eq_true.mp table p hp
  unfold check at H
  simp only [List.all_eq_true] at H
  have HG := H a ha b hb
  change (!covers p q || !ok q || good p q) = true at HG
  exact evaluate x y u v p q hcp hcq hd h64 (by simpa [hh,hq] using HG)
#print axioms classify

end BlueEleven

theorem blue188_geom_third11 (z d a b : ℂ) (hd : ‖d‖=1)
    (ha : a ∉ (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d))
    (hb : b ∉ (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d))
    (hu : ∃ r ∈ (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d), dist r a = 1 ∨ dist r b = 1)
    (lo : 15/2<dist b a ^ 2) (hi : dist b a ^ 2 ≤ 64)
    (he : ¬ ∃ t∈BlueEleven.triples, (dist b a ^ 2*t.1 - t.2.1)^2=(t.2.2:ℝ)) :
    ∃ c ∈ (Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d),
      dist b c ^ 2 ∉ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ) ∧
      dist a c ^ 2 ∉ ({1,4,7,9,12,16,19,25,28,36,39} : Finset ℝ) := by
  classical
  let F : Finset ℝ := {1,4,7,9,12,16,19,25,28,36,39}
  let p (i : ℕ) := z+(i:ℂ)*d
  let L := (Finset.range 8).image p
  let f := fun x : ℂ => (x-z)/d
  have hd' : d ≠ 0 := by intro he'; simp [he'] at hd
  have hdist : ∀ x y : ℂ, dist x y ^ 2 = ((f x).re-(f y).re)^2+((f x).im-(f y).im)^2 := by
    intro x y
    have e : dist x y = ‖f x - f y‖ := by
      unfold f
      rw [← sub_div, sub_sub_sub_cancel_right, norm_div, hd, div_one, dist_eq_norm]
    rw [e, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hline : ∀ x : ℂ, ∀ i : ℕ, dist x (p i) ^ 2 = ((f x).re-(i:ℝ))^2+(f x).im^2 := by
    intro x i
    have hval : f (p i) = (i:ℂ) := by
      unfold f p
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hd']
    rw [hdist, hval]
    simp
  have hp : ∀ x : ℂ, x ∉ L → ∀ i : ℕ, i < 8 → 0 < ((f x).re-(i:ℝ))^2+(f x).im^2 := by
    intro x hx i hii
    rw [← hline]
    have hne : x ≠ p i := fun h => hx (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hii,h.symm⟩)
    exact pow_pos (dist_pos.mpr hne) 2
  obtain ⟨r,hr,hru⟩ := hu
  obtain ⟨i,hii,rfl⟩ := Finset.mem_image.mp hr
  by_contra hn
  have hc : ∀ j : ℕ, j < 8 → dist b (p j) ^ 2 ∈ F ∨ dist a (p j) ^ 2 ∈ F := by
    intro j hj
    by_cases h : dist b (p j)^2 ∈ F
    · exact Or.inl h
    · exact Or.inr (by by_contra ht; exact hn ⟨p j,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩,h,ht⟩)
  have aux : ∀ x y : ℂ, x ∉ L → y ∉ L → dist (p i) x = 1 → dist x y = dist b a →
      (∀ j : ℕ, j < 8 → dist x (p j)^2 ∈ F ∨ dist y (p j)^2 ∈ F) → False := by
    intro x y hx hy hux hxy hc'
    have heq := (hdist x y).symm.trans (congrArg (fun t : ℝ => t^2) hxy)
    have hu' : ∃ j : ℕ, j < 8 ∧ ((f x).re-(j:ℝ))^2+(f x).im^2=1 := by
      refine ⟨i,Finset.mem_range.mp hii,?_⟩
      rw [← hline, dist_comm, hux,one_pow]
    apply he
    rw [← heq]
    exact BlueEleven.classify (f x).re (f x).im (f y).re (f y).im (hp x hx) (hp y hy)
      hu' (by rw [heq]; exact lo) (by rw [heq]; exact hi) (by
        intro j hj
        rw [← hline,← hline]
        exact hc' j hj)
  rcases hru with h|h
  · exact aux a b ha hb h (dist_comm a b) (fun j hj => (hc j hj).symm)
  · exact aux b a hb ha h rfl hc
#print axioms blue188_geom_third11