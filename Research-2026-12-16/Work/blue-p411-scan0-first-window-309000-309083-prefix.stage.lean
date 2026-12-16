import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

def pmScanMaskTable : List (ℕ × ℕ) := [(3,3),(5,19),(7,23),(11,571),(13,5659),(17,107287),(19,199411),(23,340831),(29,332473075),(31,303908791),(37,96068509339),(41,1870503675703),(43,3678700564051),(47,4626135339999),(53,5310023542746835),(59,156326468341437115),(61,1662926210933060155),(67,61808106872519771731),(71,20052041432995567487),(73,9059857384996697084767),(79,89932533647391829339959),(83,2911111237809585785085595)]

def pmScanSquareHit (p e : ℕ) : Bool :=
  (List.range (p/2+1)).any (fun v => (v*v) % p == e)

def pmScanMaskCert (c : ℕ × ℕ) : Bool :=
  decide (c.1.Prime ∧ 3 ≤ c.1 ∧ c.1 ≤ 83) &&
    (List.range c.1).all (fun e => c.2.testBit e == pmScanSquareHit c.1 e)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanMaskTableOK : pmScanMaskTable.all pmScanMaskCert = true := by decide +kernel

def pmScanRawVeto (P T b : ℕ) : Bool :=
  decide b.Prime && (P % b == 0 ||
    if b == 2 then T % 2 != 0 else
    (List.range (b/2+1)).all (fun v => (v*v+4*P) % b != (T*T) % b))

def pmScanE (p P T : ℕ) : ℕ := (T*T+(2*p-4)*P) % p

def pmScanMaskVeto (P T : ℕ) (c : ℕ × ℕ) : Bool :=
  P % c.1 == 0 || !(c.2.testBit (pmScanE c.1 P T))

theorem pmScanQuadTranslate (p P T v : ℕ) (hp : 2 ≤ p)
    (heq : (v*v+4*P) % p=(T*T) % p) :
    (v*v) % p=pmScanE p P T := by
  let e := pmScanE p P T
  have hshape : (2*p-4)*P+4*P=p*(2*P) := by
    calc
      _ = P*((2*p-4)+4) := by rw [Nat.mul_add]; ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 4 ≤ 2*p)]; ring
  have h0 : e+4*P ≡ T*T [MOD p] := by
    have h1 := (Nat.mod_modEq (T*T+(2*p-4)*P) p).add_right (4*P)
    refine h1.trans ?_
    change (T*T+(2*p-4)*P+4*P) % p=(T*T) % p
    rw [Nat.add_assoc,hshape]
    simp [Nat.add_mod,Nat.mul_mod]
  have h2 : v*v+4*P ≡ T*T [MOD p] := heq
  have h3 : v*v ≡ e [MOD p] := Nat.ModEq.add_right_cancel' (4*P) (h2.trans h0.symm)
  change (v*v) % p=e % p at h3
  exact h3.trans (Nat.mod_mod _ _)

theorem pmScanMaskImpliesRaw (P T : ℕ) (c : ℕ × ℕ)
    (hc : c ∈ pmScanMaskTable) (h : pmScanMaskVeto P T c = true) :
    pmScanRawVeto P T c.1 = true := by
  have htab := List.all_eq_true.mp pmScanMaskTableOK c hc
  simp only [pmScanMaskCert,Bool.and_eq_true,decide_eq_true_eq] at htab
  obtain ⟨⟨hp,h3,h83⟩,hbits⟩ := htab
  have h2 : ¬ (c.1 == 2) = true := by
    simp only [beq_iff_eq]
    omega
  unfold pmScanRawVeto
  simp only [hp,decide_true,Bool.true_and,ite_eq_right h2]
  by_cases hD : P % c.1 = 0
  · simp [hD]
  · have hn : c.2.testBit (pmScanE c.1 P T) = false := by
      simpa [pmScanMaskVeto,hD] using h
    have hE : pmScanE c.1 P T ∈ List.range c.1 :=
      List.mem_range.mpr (Nat.mod_lt _ hp.pos)
    have hm := List.all_eq_true.mp hbits (pmScanE c.1 P T) hE
    have hfalse : pmScanSquareHit c.1 (pmScanE c.1 P T) = false := by
      have hEq : c.2.testBit (pmScanE c.1 P T) = pmScanSquareHit c.1 (pmScanE c.1 P T) := beq_iff_eq.mp hm
      exact hEq.symm.trans hn
    have hDb : (P % c.1 == 0) = false := by simp [hD]
    rw [hDb,Bool.false_or]
    apply List.all_eq_true.mpr
    intro v hv
    apply bne_iff_ne.mpr
    intro heq
    have hV := pmScanQuadTranslate c.1 P T v (by omega) heq
    have hs : pmScanSquareHit c.1 (pmScanE c.1 P T) = true :=
      List.any_eq_true.mpr ⟨v,hv, by simp [hV]⟩
    rw [hfalse] at hs
    contradiction

theorem pmScanGlobalMaskSound (P T : ℕ) (h : pmScanMaskTable.any (pmScanMaskVeto P T) = true) :
    (List.range 84).any (pmScanRawVeto P T) = true := by
  obtain ⟨c,hc,hm⟩ := List.any_eq_true.mp h
  have hh := List.all_eq_true.mp pmScanMaskTableOK c hc
  simp only [pmScanMaskCert,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact List.any_eq_true.mpr ⟨c.1,List.mem_range.mpr (by have := hh.1.2.2; omega),pmScanMaskImpliesRaw P T c hc hm⟩

def pmScanFullMaskVeto (P T : ℕ) : Bool :=
  (P % 2 == 0 || T % 2 != 0) || pmScanMaskTable.any (pmScanMaskVeto P T)

theorem pmScanFullMaskSound (P T : ℕ) (h : pmScanFullMaskVeto P T = true) :
    (List.range 84).any (pmScanRawVeto P T) = true := by
  simp only [pmScanFullMaskVeto,Bool.or_eq_true] at h
  rcases h with (h|h) | h
  · have h2 : pmScanRawVeto P T 2 = true := by
      have hp : Nat.Prime 2 := Nat.prime_two
      simp [pmScanRawVeto,hp,beq_iff_eq.mp h]
    exact List.any_eq_true.mpr ⟨2,by decide,h2⟩
  · have h2 : pmScanRawVeto P T 2 = true := by
      have hp : Nat.Prime 2 := Nat.prime_two
      have hn : T % 2 ≠ 0 := bne_iff_ne.mp h
      have ht : T % 2 = 1 := by omega
      simp [pmScanRawVeto,hp,ht]
    exact List.any_eq_true.mpr ⟨2,by decide,h2⟩
  · exact pmScanGlobalMaskSound P T h

def pmScanIndexedVeto (P T idx : ℕ) : Bool :=
  if idx=0 then P % 2 == 0 || T % 2 != 0
  else match pmScanMaskTable[idx-1]? with
       | none => false
       | some c => pmScanMaskVeto P T c

theorem pmScanIndexedSound (P T idx : ℕ) (h : pmScanIndexedVeto P T idx = true) :
    (List.range 84).any (pmScanRawVeto P T) = true := by
  by_cases h0 : idx=0
  · subst idx
    have h2 : (P % 2 == 0 || T % 2 != 0) = true := by simpa [pmScanIndexedVeto] using h
    apply pmScanFullMaskSound
    unfold pmScanFullMaskVeto
    rw [h2, Bool.true_or]
  · unfold pmScanIndexedVeto at h
    rw [ite_eq_right h0] at h
    cases hc : pmScanMaskTable[idx-1]? with
    | none => simp [hc] at h
    | some c =>
      have hv : pmScanMaskVeto P T c = true := by simpa only [hc] using h
      exact pmScanGlobalMaskSound P T (List.any_eq_true.mpr ⟨c,List.mem_of_getElem? hc,hv⟩)

def pmScanSpanCheck (P0 T0 stepP stepT lo hi pack : ℕ) : Bool :=
  (List.range' lo (hi+1-lo)).all fun J =>
    pmScanIndexedVeto (P0+stepP*J) (T0+stepT*J)
      (Nat.shiftRight pack (5*(J-lo)) % 32)

theorem pmScanSpanSound (P0 T0 stepP stepT lo hi pack J : ℕ)
    (hLo : lo ≤ J) (hHi : J ≤ hi)
    (h : pmScanSpanCheck P0 T0 stepP stepT lo hi pack = true) :
    (List.range 84).any (pmScanRawVeto (P0+stepP*J) (T0+stepT*J)) = true := by
  have jm : J ∈ List.range' lo (hi+1-lo) := by
    apply List.mem_range'.mpr
    refine ⟨J-lo,by omega,?_⟩
    omega
  exact pmScanIndexedSound _ _ _ (List.all_eq_true.mp h J jm)

namespace BlueP411Scan0

theorem floor_shift (r F d J : ℕ) (hF : 0 < F) :
    (d * (r + 4 * F * J) + F - 1) / F =
      (d * r + F - 1) / F + 4 * d * J := by
  have h₁ : d * (r + 4 * F * J) + F =
      (d * r + F) + F * (4 * d * J) := by ring
  have h₂ : d * (r + 4 * F * J) + F - 1 =
      (d * r + F - 1) + F * (4 * d * J) := by omega
  rw [h₂]
  exact Nat.add_mul_div_left _ _ hF

def veto (b P T : ℕ) : Bool :=
  P % b == 0 ||
    if b == 2 then T % 2 != 0 else
      (List.range (b / 2 + 1)).all (fun v => (v*v+4*P) % b != (T*T) % b)

end BlueP411Scan0

namespace BlueP411Scan0

theorem block_interval_sound {r w A B c J lo hi : ℕ}
    (hJ : 1 ≤ J) (hl : lo = 1 ∨ r + w * (lo - 1) < A)
    (hh : c * (r + w * (hi + 1)) > B)
    (hLow : A ≤ r + w * J)
    (hHigh : c * (r + w * J) ≤ B) :
    lo ≤ J ∧ J ≤ hi := by
  constructor
  · rcases hl with h | h
    · simpa [h] using hJ
    · by_contra hn
      have he : J ≤ lo - 1 := by omega
      have hm : w * J ≤ w * (lo-1) := Nat.mul_le_mul_left w he
      omega
  · by_contra hn
    have he : hi+1 ≤ J := by omega
    have hm : w * (hi+1) ≤ w * J := Nat.mul_le_mul_left w he
    have hr : r + w * (hi+1) ≤ r + w * J := by omega
    have ht := Nat.mul_le_mul_left c hr
    omega

theorem interval_exact_sound {r w A B c J lo hi K : ℕ}
    (hJ : 1 ≤ J) (hK : J < K)
    (hl : lo = 1 ∨ r + w * (lo - 1) < A)
    (hh : hi + 1 = K ∨ c * (r + w * (hi + 1)) > B)
    (hLow : A ≤ r + w * J)
    (hHigh : c * (r + w * J) ≤ B) :
    lo ≤ J ∧ J ≤ hi := by
  rcases hh with hh | hh
  · constructor
    · rcases hl with h | h
      · simpa [h] using hJ
      · by_contra hn
        have he : J ≤ lo - 1 := by omega
        have hm : w * J ≤ w * (lo-1) := Nat.mul_le_mul_left w he
        omega
    · omega
  · exact block_interval_sound hJ hl hh hLow hHigh

end BlueP411Scan0

theorem pmScanPackedIntervalSound {r F d X K lo hi pack : ℕ} (hF : 0 < F)
    (hLower : lo = 1 ∨ r + 4*F*(lo-1) < X*(X+1))
    (hUpper : hi+1 = K ∨ (d*X-F)*(r+4*F*(hi+1)) > X*(F*(X-1)+1))
    (h : pmScanSpanCheck r ((d*r+F-1)/F) (4*F) (4*d) lo hi pack = true) :
    ((List.range' 1 (K-1)).all fun J =>
      let P := r+4*F*J
      let T := (d*P+F-1)/F
      if X*(X+1) ≤ P ∧ (d*X-F)*P ≤ X*(F*(X-1)+1) then
        (List.range (83+1)).any fun b => decide b.Prime && BlueP411Scan0.veto b P T
      else true) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  obtain ⟨i,hi',heq⟩ := List.mem_range'.mp hj
  simp only [Nat.one_mul] at heq
  by_cases hGate : X*(X+1) ≤ r+4*F*j ∧ (d*X-F)*(r+4*F*j) ≤ X*(F*(X-1)+1)
  · simp only [hGate, true_and, ite_true]
    change (List.range 84).any (pmScanRawVeto (r+4*F*j) ((d*(r+4*F*j)+F-1)/F)) = true
    rw [BlueP411Scan0.floor_shift r F d j hF]
    have hI := BlueP411Scan0.interval_exact_sound (by omega : 1 ≤ j) (by omega : j < K)
      hLower hUpper hGate.1 hGate.2
    have out := pmScanSpanSound r ((d*r+F-1)/F) (4*F) (4*d) lo hi pack j hI.1 hI.2 h
    exact out
  · simp [hGate]

namespace BlueP411Scan0
theorem zmod_neg_inv_of_mod_certificate (m G r : ℕ) [NeZero m]
    (hr : r < m) (hmul : m ∣ G*r+1) :
    (-((G : ZMod m)⁻¹)).val = r := by
  have h₀ : ((G*r+1 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hmul
  have h₁ : (G : ZMod m)*(r : ZMod m)+1=0 := by exact_mod_cast h₀
  have hm : (G : ZMod m)*(-(r : ZMod m))=1 := by linear_combination -h₁
  have h₂ := ZMod.inv_eq_of_mul_eq_one m _ _ hm
  rw [h₂, neg_neg]
  exact ZMod.val_cast_of_lt hr

end BlueP411Scan0

def pmScanD (F G : ℕ) : ℕ := F-G
def pmScanH (F G : ℕ) : ℕ := 2*F/(pmScanD F G)
def pmScanArg (F G : ℕ) : ℕ := pmScanH F G * (pmScanH F G+1)/(4*pmScanD F G)
def pmScanX (F G u K : ℕ) : ℕ := max u (F/(pmScanD F G))+1+K
abbrev pmScanGate (F G u K : ℕ) : Prop :=
    let d := pmScanD F G
    let X := pmScanX F G u K
    0<d ∧ X≤pmScanH F G ∧ 4*F*(d*X-F)<X*(F*(X-1)+1) ∧ G.Coprime (4*F)

def pmScanInner (F G u : ℕ) : Bool :=
    let d := pmScanD F G
    let K := Nat.sqrt (pmScanArg F G)+1
    let X := pmScanX F G u K
    if pmScanGate F G u K then
      let r := (-((G : ZMod (4*F))⁻¹)).val
      (List.range' 1 (K-1)).all fun J =>
        let P := r+4*F*J
        let T := (d*P+F-1)/F
        if X*(X+1)≤P ∧ (d*X-F)*P≤X*(F*(X-1)+1) then
          (List.range 84).any (fun b => decide b.Prime && BlueP411Scan0.veto b P T)
        else true
    else true

def pmM2Fact : ℕ := 64409718565200018055131800965981532721782172857809350501197690249179126493865567364359901759424828815083117320871816463020106140978012140712246136492458377710508516955614515870499288921594586346123434331807801705332376438583499830732112050850081772212333495548954853961346428711348679625478228038619242902556432022520662136294311646067063179388639341640855877438120216959063800708753411615928938573254395045513558070216362196754072951643473322511231019894142562784272396885841079611839890149814550124393030219468266150465905824958020882254658486538494965874536709143517528519003174725978536489272424644581896134757504721500575093072296641784946756103722099098549878756050564348909508420874945649507385034268451885894558968007171124318151472664761569931491279455269105452696480012333296289382307693598923787428695573078870389236090124215970404454573387433784503725315189772967190896433139348977260395959589548517793461330628196613401917126378390242846932575232029873412419008507206900285437183141797412171062436383968842790359683220591416841842222511658140716647635269032404235004721905438667198590366480639741664109115150081918513665560555730228075742587325491912535123188628316469961574303233729674610898181081786065982252420557478741130812235511867872174763858096698469910542710610323243679621626208347732531647008976594369084181296766479490152665517956005888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem pmM2Fact_eq : Nat.factorial 640 = pmM2Fact := by decide +kernel

abbrev pmScanPrimeGate (n : ℕ) : Prop :=
  ¬5 ∣ n-1 ∧ ¬7 ∣ n-1 ∧ ¬37 ∣ n-1 ∧ ¬1307 ∣ n-1 ∧ n.Prime

def pmScanGcdGate (n : ℕ) : Bool :=
  decide (¬5 ∣ n-1 ∧ ¬7 ∣ n-1 ∧ ¬37 ∣ n-1 ∧ ¬1307 ∣ n-1 ∧ (Nat.gcd n pmM2Fact=1))

theorem pmScanPrimeInGcd (n : ℕ) (hlarge : 640 < n) (hp : pmScanPrimeGate n) :
    pmScanGcdGate n = true := by
  have h : Nat.gcd n (Nat.factorial 640)=1 := hp.2.2.2.2.coprime_factorial_of_lt hlarge
  have hh : Nat.gcd n pmM2Fact=1 := by rwa [←pmM2Fact_eq]
  apply decide_eq_true
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hh⟩

def pmScan0Test (s v : ℕ) : Bool :=
  let f := 1692576*(s-1)*(v-1)
  let e := f-1692565*s*v
  let h := 2*f/e
  decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)

def pmScan0Cut (w : ℕ → Bool) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) 26 0

def pmScan0Top (t : ℕ) : ℕ :=
  let A := 1692576*(t-1)
  let B := 1692565*t
  min 653999 (min (17*A/(8*(A-B))) (pmScan0Cut (pmScan0Test t)))

abbrev pmScan0WeakGate (F G u K : ℕ) : Prop :=
  let d := pmScanD F G
  let X := pmScanX F G u K
  0<d ∧ X≤pmScanH F G ∧ 4*F*(d*X-F)<X*(F*(X-1)+1)

def pmScan0PackedWeakCell (F G u s r lo hi pack : ℕ) : Bool :=
    let K := s+1
    let d := pmScanD F G
    let X := pmScanX F G u K
    decide (s*s ≤ pmScanArg F G ∧ pmScanArg F G < (s+1)*(s+1)) &&
    (if pmScan0WeakGate F G u K then
      decide (0<F ∧ r<4*F ∧ (G*r+1) % (4*F)=0 ∧
        (lo=1 ∨ r+4*F*(lo-1)<X*(X+1)) ∧
        (hi+1=K ∨ (d*X-F)*(r+4*F*(hi+1))>X*(F*(X-1)+1))) &&
      pmScanSpanCheck r ((d*r+F-1)/F) (4*F) (4*d) lo hi pack
    else true)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan0PackedWeakCellSound (F G u s r lo hi pack : ℕ)
    (h : pmScan0PackedWeakCell F G u s r lo hi pack = true) : pmScanInner F G u = true := by
  simp only [pmScan0PackedWeakCell, Bool.and_eq_true, decide_eq_true_eq] at h
  have hb := h.1
  have hsl : s ≤ Nat.sqrt (pmScanArg F G) := Nat.le_sqrt.mpr hb.1
  have hsh : Nat.sqrt (pmScanArg F G) < s+1 := Nat.sqrt_lt.mpr hb.2
  have he : Nat.sqrt (pmScanArg F G) = s := by omega
  unfold pmScanInner
  rw [he]
  by_cases hg : pmScanGate F G u (s+1)
  · have hCert := h.2
    have hw : pmScan0WeakGate F G u (s+1) := ⟨hg.1, hg.2.1, hg.2.2.1⟩
    rw [ite_eq_left hw] at hCert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCert
    have ha := hCert.1
    let : NeZero (4*F) := ⟨by omega⟩
    have hdiv : 4*F ∣ G*r+1 := Nat.dvd_of_mod_eq_zero ha.2.2.1
    rw [BlueP411Scan0.zmod_neg_inv_of_mod_certificate (4*F) G r ha.2.1 hdiv]
    rw [ite_eq_left hg]
    exact pmScanPackedIntervalSound ha.1 ha.2.2.2.1 ha.2.2.2.2 hCert.2
  · simp [hg]

#print axioms pmScan0PackedWeakCellSound

abbrev pmScan0Record := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def pmScan0Record.u (x : pmScan0Record) := x.1
def pmScan0Record.s (x : pmScan0Record) := x.2.1
def pmScan0Record.r (x : pmScan0Record) := x.2.2.1
def pmScan0Record.lo (x : pmScan0Record) := x.2.2.2.1
def pmScan0Record.hi (x : pmScan0Record) := x.2.2.2.2.1
def pmScan0Record.pack (x : pmScan0Record) := x.2.2.2.2.2

def pmScan0RecordCheck (t : ℕ) (record : pmScan0Record) : Bool :=
  let F := 1692576*(t-1)*(record.u-1)
  let G := 1692565*t*record.u
  pmScan0PackedWeakCell F G record.u record.s record.r record.lo record.hi record.pack

theorem pmScan0RecordBlockSound {t top : ℕ} {records : List pmScan0Record}
    {block : List ℕ}
    (hkeys : records.map pmScan0Record.u =
       block.filter (fun u => decide (t<u ∧ u≤top)))
    (hq : records.all (pmScan0RecordCheck t) = true)
    (u : ℕ) (hu : u ∈ block) (ht : t<u) (hTop : u≤top) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  have hMem : u ∈ block.filter (fun u => decide (t<u ∧ u≤top)) := by
    exact List.mem_filter.mpr ⟨hu, by simp [ht,hTop]⟩
  rw [← hkeys] at hMem
  obtain ⟨record, hr, he⟩ := List.mem_map.mp hMem
  have hn := List.all_eq_true.mp hq record hr
  rw [←he]
  exact pmScan0PackedWeakCellSound _ _ _ _ _ _ _ _ hn

#print axioms pmScan0RecordBlockSound

theorem pmScanCellRawEq (F G u : ℕ) :
    (let d := F-G
     let H := 2*F/d
     let K := Nat.sqrt (H*(H+1)/(4*d))+1
     let X := max u (F/d)+1+K
     if 0<d ∧ X≤H ∧ 4*F*(d*X-F)<X*(F*(X-1)+1) ∧ G.Coprime (4*F) then
       let r := (-((G : ZMod (4*F))⁻¹)).val
       (List.range' 1 (K-1)).all fun J =>
         let P := r+4*F*J
         let T := (d*P+F-1)/F
         if X*(X+1)≤P ∧ (d*X-F)*P≤X*(F*(X-1)+1) then
           (List.range (83+1)).any (fun b =>
             decide b.Prime && (P % b == 0 ||
               if b == 2 then T % 2 != 0 else
                (List.range (b/2+1)).all (fun v => (v*v+4*P) % b != (T*T) % b)))
         else true
     else true) = pmScanInner F G u := by
  rfl

theorem pmScan0AbstractTop (cut : (ℕ→Bool)→ℕ) (t : ℕ) :
    (let a : ℕ := 1296*(1307-1)
     let b : ℕ := 1295*1307
     let test (s v : ℕ) : Bool :=
       let f := a*(s-1)*(v-1)
       let e := f-b*s*v
       let h := 2*f/e
       decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
     let A := a*(t-1)
     let B := b*t
     min 653999 (min (17*A/(8*(A-B))) (cut (test t)))) =
      (let A := 1692576*(t-1)
       let B := 1692565*t
       min 653999 (min (17*A/(8*(A-B))) (cut (pmScan0Test t)))) := by
  rfl

set_option maxHeartbeats 400000 in
theorem pmScan0FreezeAbstract (lo len : ℕ) (hl : lo=309000) (hn : len=83) (cut : (ℕ→Bool)→ℕ)
    (hk : ∀ t, (let a : ℕ := 1296*(1307-1)
     let b : ℕ := 1295*1307
     let test (s v : ℕ) : Bool :=
       let f := a*(s-1)*(v-1)
       let e := f-b*s*v
       let h := 2*f/e
       decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
     let A := a*(t-1)
     let B := b*t
     min 653999 (min (17*A/(8*(A-B))) (cut (test t)))) = pmScan0Top t)
    (hyp : ∀ t ∈ List.range' 309000 83, pmScanPrimeGate t →
      ∀ u ∈ List.range' (t+1) (pmScan0Top t-t), pmScanPrimeGate u →
        pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true) :
let a : ℕ := 1296*(1307-1)
let b : ℕ := 1295*1307
let test (s v : ℕ) : Bool :=
  let f := a*(s-1)*(v-1)
  let e := f-b*s*v
  let h := 2*f/e
  decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
let ok := fun n : ℕ => decide (¬5 ∣ n-1 ∧ ¬7 ∣ n-1 ∧ ¬37 ∣ n-1 ∧ ¬1307 ∣ n-1 ∧ n.Prime)
((List.range' lo len).all fun t =>
  !ok t || (
  let A := a*(t-1)
  let B := b*t
  let topU := min (17*A/(8*(A-B))) (cut (test t))
  (List.range' (t+1) (min 653999 topU - t)).all fun u =>
  !ok u || (
  let F := A*(u-1)
  let G := B*u
  let d := F-G
  let H := 2*F/d
  let K := Nat.sqrt (H*(H+1)/(4*d))+1
  let X := max u (F/d)+1+K
  (if 0<d ∧ X≤H ∧ 4*F*(d*X-F)<X*(F*(X-1)+1) ∧ G.Coprime (4*F) then
    let r := (-((G : ZMod (4*F))⁻¹)).val
    (List.range' 1 (K-1)).all fun J =>
      let P := r+4*F*J
      let T := (d*P+F-1)/F
      if X*(X+1)≤P ∧ (d*X-F)*P≤X*(F*(X-1)+1) then
        (List.range (83+1)).any (fun b =>
          decide b.Prime && (P % b == 0 ||
            if b == 2 then T % 2 != 0 else
             (List.range (b/2+1)).all (fun v => (v*v+4*P) % b != (T*T) % b)))
      else true
  else true)))) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t∈List.range' 309000 83 := by simpa only [hl,hn] using ht
  by_cases hp : pmScanPrimeGate t
  · have hdec : decide (¬5 ∣ t-1 ∧ ¬7 ∣ t-1 ∧ ¬37 ∣ t-1 ∧ ¬1307 ∣ t-1 ∧ t.Prime) = true :=
      decide_eq_true hp
    simp only [hdec, Bool.not_true, Bool.false_or]
    apply List.all_eq_true.mpr
    intro u hu
    by_cases hpu : pmScanPrimeGate u
    · have hdec' : decide (¬5 ∣ u-1 ∧ ¬7 ∣ u-1 ∧ ¬37 ∣ u-1 ∧ ¬1307 ∣ u-1 ∧ u.Prime) = true :=
        decide_eq_true hpu
      simp only [hdec', Bool.not_true, Bool.false_or]
      have hu' : u ∈ List.range' (t+1) (pmScan0Top t-t) := by
        rw [←hk t]
        exact hu
      have hAc : (1296:ℕ)*(1307-1)=1692576 := rfl
      have hBc : (1295:ℕ)*1307=1692565 := rfl
      rw [hAc,hBc,pmScanCellRawEq]
      exact hyp t ht' hp u hu' hpu
    · have hdec' : decide (¬5 ∣ u-1 ∧ ¬7 ∣ u-1 ∧ ¬37 ∣ u-1 ∧ ¬1307 ∣ u-1 ∧ u.Prime) = false :=
        decide_eq_false hpu
      simp only [hdec',Bool.not_false,Bool.true_or]
  · have hdec : decide (¬5 ∣ t-1 ∧ ¬7 ∣ t-1 ∧ ¬37 ∣ t-1 ∧ ¬1307 ∣ t-1 ∧ t.Prime) = false :=
      decide_eq_false hp
    simp only [hdec,Bool.not_false,Bool.true_or]

set_option maxHeartbeats 400000 in
theorem pmScan0FreezeBridge
    (hyp : ∀ t ∈ List.range' 309000 83, pmScanPrimeGate t →
      ∀ u ∈ List.range' (t+1) (pmScan0Top t-t), pmScanPrimeGate u →
        pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true) :
∀ bits : ℕ, bits = 26 →
∀ lo len : ℕ, lo = 309000 → len = 83 →
let a : ℕ := 1296*(1307-1)
let b : ℕ := 1295*1307
let test (s v : ℕ) : Bool :=
  let f := a*(s-1)*(v-1)
  let e := f-b*s*v
  let h := 2*f/e
  decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
let cut (w : ℕ → Bool) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) bits 0
let ok := fun n : ℕ => decide (¬5 ∣ n-1 ∧ ¬7 ∣ n-1 ∧ ¬37 ∣ n-1 ∧ ¬1307 ∣ n-1 ∧ n.Prime)
((List.range' lo len).all fun t =>
  !ok t || (
  let A := a*(t-1)
  let B := b*t
  let topU := min (17*A/(8*(A-B))) (cut (test t))
  (List.range' (t+1) (min 653999 topU - t)).all fun u =>
  !ok u || (
  let F := A*(u-1)
  let G := B*u
  let d := F-G
  let H := 2*F/d
  let K := Nat.sqrt (H*(H+1)/(4*d))+1
  let X := max u (F/d)+1+K
  (if 0<d ∧ X≤H ∧ 4*F*(d*X-F)<X*(F*(X-1)+1) ∧ G.Coprime (4*F) then
    let r := (-((G : ZMod (4*F))⁻¹)).val
    (List.range' 1 (K-1)).all fun J =>
      let P := r+4*F*J
      let T := (d*P+F-1)/F
      if X*(X+1)≤P ∧ (d*X-F)*P≤X*(F*(X-1)+1) then
        (List.range (83+1)).any (fun b =>
          decide b.Prime && (P % b == 0 ||
            if b == 2 then T % 2 != 0 else
             (List.range (b/2+1)).all (fun v => (v*v+4*P) % b != (T*T) % b)))
      else true
  else true)))) = true := by
  intro bits hb lo len hl hn
  let cut (w : ℕ → Bool) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) bits 0
  have hcut : cut=pmScan0Cut := by
    unfold cut pmScan0Cut
    rw [hb]
  have htop := fun t => (pmScan0AbstractTop cut t).trans (by
    rw [hcut])
  exact pmScan0FreezeAbstract lo len hl hn cut htop hyp

#print axioms pmScanCellRawEq
#print axioms pmScan0AbstractTop
#print axioms pmScan0FreezeAbstract
#print axioms pmScan0FreezeBridge

theorem pmScan0FirstKeys :
    (List.range' 309000 83).filter pmScanGcdGate = [309007,309013,309019,309059] := by decide +kernel

theorem pmScan0FirstHyp (U : List ℕ)
    (huComplete : ∀ u, 309000 ≤ u → u ≤ 406903 → pmScanPrimeGate u → u ∈ U)
    (hTop : ∀ t ∈ [309007,309013,309019,309059], pmScan0Top t ≤ 406903)
    (hCheck : ∀ t ∈ [309007,309013,309019,309059], ∀ u ∈ U, t<u → u≤pmScan0Top t →
      pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true) :
    ∀ t ∈ List.range' 309000 83, pmScanPrimeGate t →
      ∀ u ∈ List.range' (t+1) (pmScan0Top t-t), pmScanPrimeGate u →
        pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  intro t ht hp u hu hpu
  obtain ⟨i,hi,heq⟩ := List.mem_range'.mp ht
  simp only [Nat.one_mul] at heq
  have htm : t ∈ (List.range' 309000 83).filter pmScanGcdGate :=
    List.mem_filter.mpr ⟨ht,pmScanPrimeInGcd t (by omega) hp⟩
  rw [pmScan0FirstKeys] at htm
  obtain ⟨j,hj,he⟩ := List.mem_range'.mp hu
  simp only [Nat.one_mul] at he
  have huTop : u≤pmScan0Top t := by omega
  have hlarge : 309000 ≤ u := by omega
  have hUpper := huTop.trans (hTop t htm)
  exact hCheck t htm u (huComplete u hlarge hUpper hpu) (by omega) huTop

abbrev pmScan0FirstDeclaredTarget : Prop :=
∀ bits : ℕ, bits = 26 →
∀ lo len : ℕ, lo = 309000 → len = 83 →
let a : ℕ := 1296*(1307-1)
let b : ℕ := 1295*1307
let test (s v : ℕ) : Bool :=
  let f := a*(s-1)*(v-1)
  let e := f-b*s*v
  let h := 2*f/e
  decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
let cut (w : ℕ → Bool) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) bits 0
let ok := fun n : ℕ => decide (¬5 ∣ n-1 ∧ ¬7 ∣ n-1 ∧ ¬37 ∣ n-1 ∧ ¬1307 ∣ n-1 ∧ n.Prime)
((List.range' lo len).all fun t =>
  !ok t || (
  let A := a*(t-1)
  let B := b*t
  let topU := min (17*A/(8*(A-B))) (cut (test t))
  (List.range' (t+1) (min 653999 topU - t)).all fun u =>
  !ok u || (
  let F := A*(u-1)
  let G := B*u
  let d := F-G
  let H := 2*F/d
  let K := Nat.sqrt (H*(H+1)/(4*d))+1
  let X := max u (F/d)+1+K
  (if 0<d ∧ X≤H ∧ 4*F*(d*X-F)<X*(F*(X-1)+1) ∧ G.Coprime (4*F) then
    let r := (-((G : ZMod (4*F))⁻¹)).val
    (List.range' 1 (K-1)).all fun J =>
      let P := r+4*F*J
      let T := (d*P+F-1)/F
      if X*(X+1)≤P ∧ (d*X-F)*P≤X*(F*(X-1)+1) then
        (List.range (83+1)).any (fun b =>
          decide b.Prime && (P % b == 0 ||
            if b == 2 then T % 2 != 0 else
             (List.range (b/2+1)).all (fun v => (v*v+4*P) % b != (T*T) % b)))
      else true
  else true)))) = true

theorem pmScan0ExactFirstSegmentConditional (U : List ℕ)
    (huComplete : ∀ u, 309000 ≤ u → u ≤ 406903 → pmScanPrimeGate u → u ∈ U)
    (hTop : ∀ t ∈ [309007,309013,309019,309059], pmScan0Top t ≤ 406903)
    (hCheck : ∀ t ∈ [309007,309013,309019,309059], ∀ u ∈ U, t<u → u≤pmScan0Top t →
      pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true) : pmScan0FirstDeclaredTarget :=
  pmScan0FreezeBridge (pmScan0FirstHyp U huComplete hTop hCheck)

#print axioms pmScan0ExactFirstSegmentConditional
