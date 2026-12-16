import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.IntervalCases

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

namespace BlueP411ResidualCRT

theorem affineQuotient (F G d r q : ℕ) (hf : 0 < F)
    (hd : d + G = F) (hc : G*r+1 = 4*F*q) :
    (d*r+F-1)/F + 4*q = r+1 := by
  have he : F*(4*q) = G*r+1 := by
    calc
      F*(4*q) = 4*F*q := by ring
      _ = G*r+1 := hc.symm
  have hs : d*r+G*r = F*r := by rw [← Nat.add_mul, hd]
  have hz : d*r+F-1+F*(4*q) = F*(r+1) := by
    rw [he, Nat.mul_add, Nat.mul_one]
    omega
  have hR : F*(r+1)/F = r+1 := by
    simpa only [Nat.zero_add, Nat.zero_div] using (Nat.add_mul_div_left 0 (r+1) hf)
  calc
    (d*r+F-1)/F + 4*q = (d*r+F-1+F*(4*q))/F := (Nat.add_mul_div_left _ _ hf).symm
    _ = F*(r+1)/F := congrArg (fun x : ℕ => x/F) hz
    _ = r+1 := hR

theorem affineFive (F G d r q J : ℕ) (hf : 0 < F)
    (hd : d + G = F) (hc : G*r+1 = 4*F*q) (hg : (G : ZMod 5)=0) :
    (F : ZMod 5) *
      (((((d*r+F-1)/F : ℕ) : ZMod 5) + 4*(d : ZMod 5)*(J : ZMod 5)) -
        ((r : ZMod 5) + 4*(F : ZMod 5)*(J : ZMod 5)) - 1) = -1 := by
  have ht := congrArg (fun n : ℕ => (n : ZMod 5)) (affineQuotient F G d r q hf hd hc)
  have hcert := congrArg (fun n : ℕ => (n : ZMod 5)) hc
  have he := congrArg (fun n : ℕ => (n : ZMod 5)) hd
  push_cast at ht hcert he
  have hdf : (d : ZMod 5)=(F : ZMod 5) := by simpa only [hg, add_zero] using he
  rw [hdf]
  calc
    (F : ZMod 5) * (((((d*r+F-1)/F : ℕ) : ZMod 5)+4*(F : ZMod 5)*(J : ZMod 5)) -
        ((r : ZMod 5)+4*(F : ZMod 5)*(J : ZMod 5))-1) =
        -(4*(F : ZMod 5)*(q : ZMod 5)) := by
       linear_combination (F : ZMod 5) * ht
    _ = -1 := by rw [← hcert, hg, zero_mul, zero_add]

theorem crt15 (J : ℕ) :
    Nat.mod J 15 = Nat.mod (10*(Nat.mod J 3) + 6*(Nat.mod J 5)) 15 := by
  let w := 10*(Nat.mod J 3) + 6*(Nat.mod J 5)
  change Nat.mod J 15 = Nat.mod w 15
  have h3 : Nat.mod J 3 + 3*(J/3)=J := Nat.mod_add_div J 3
  have h5 : Nat.mod J 5 + 5*(J/5)=J := Nat.mod_add_div J 5
  have h15 : Nat.mod J 15 + 15*(J/15)=J := Nat.mod_add_div J 15
  have hw : Nat.mod w 15 + 15*(w/15)=w := Nat.mod_add_div w 15
  have hJL : Nat.mod J 15 < 15 := Nat.mod_lt J (by decide)
  have hwL : Nat.mod w 15 < 15 := Nat.mod_lt w (by decide)
  have he : w=10*(Nat.mod J 3) + 6*(Nat.mod J 5) := rfl
  omega

theorem withinTwo (J : ℕ) (hJ : J<30) :
    let w := Nat.mod (10*(Nat.mod J 3) + 6*(Nat.mod J 5)) 15
    J=w ∨ J=w+15 := by
  dsimp
  rw [← crt15]
  have h15 : Nat.mod J 15 + 15*(J/15)=J := Nat.mod_add_div J 15
  have hJ2 : J/15<2 := (Nat.div_lt_iff_lt_mul (by decide : 0<15)).mpr (by simpa using hJ)
  omega

end BlueP411ResidualCRT



namespace BlueP411ResidualCRT

def joins (A B : List ℕ) : List ℕ :=
  A.flatMap (fun a => B.map (fun b => Nat.mod (10*a+6*b) 15))

def remaining (hi : ℕ) (A B : List ℕ) : List ℕ :=
  let z := joins A B
  (z ++ z.map (fun w => w+15)).filter (fun j => decide (1≤j ∧ j≤hi))

theorem mem_of_residues {J hi : ℕ} {A B : List ℕ} (hLo : 1≤J) (hHi : J≤hi) (hCap : J<30)
    (hA : Nat.mod J 3 ∈ A) (hB : Nat.mod J 5 ∈ B) :
    J ∈ remaining hi A B := by
  let w := Nat.mod (10*(Nat.mod J 3)+6*(Nat.mod J 5)) 15
  have hw : w ∈ joins A B := by
    unfold joins
    apply List.mem_flatMap.mpr
    exact ⟨Nat.mod J 3,hA,List.mem_map.mpr ⟨Nat.mod J 5,hB,rfl⟩⟩
  have h := withinTwo J hCap
  change J=w ∨ J=w+15 at h
  apply List.mem_filter.mpr
  refine ⟨List.mem_append.mpr ?_, decide_eq_true ⟨hLo,hHi⟩⟩
  rcases h with hj|hj
  · exact Or.inl (hj.symm ▸ hw)
  · exact Or.inr (List.mem_map.mpr ⟨w,hw,hj.symm⟩)

def keep3 (P0 T0 d : ℕ) : List ℕ :=
  (List.range 3).filter (fun a =>
    let z := Nat.mod (Nat.mod T0 3 + Nat.mod (4*d) 3 * a) 3
    if Nat.mod P0 3 = 1 then z != 0 else
      if Nat.mod P0 3 = 2 then z == 0 else false)

def allowed5 (f : ℕ) : List ℕ :=
  match f with
  | 1 => [2,4]
  | 2 => [3]
  | 3 => [1]
  | 4 => [1,4]
  | _ => []

def baseDiff5 (f : ℕ) : ℕ :=
  match f with
  | 1 => 0
  | 2 => 3
  | 3 => 4
  | 4 => 2
  | _ => 0

def invstep5 (f : ℕ) : ℕ :=
  match f with
  | 1 => 4
  | 2 => 2
  | 3 => 3
  | 4 => 1
  | _ => 0

def keep5 (F P0 : ℕ) : List ℕ :=
  let f := Nat.mod F 5
  (allowed5 f).map (fun p => Nat.mod ((p+5-Nat.mod P0 5)*invstep5 f) 5)

def threes (P T : ℕ) : Bool :=
  (P != 0) && (if P=1 then T != 0 else if P=2 then T==0 else false)

theorem three_small : ∀ P T : Fin 3, pmScanRawVeto P.val T.val 3 = false ↔ threes P.val T.val = true := by decide +kernel

theorem five_small : ∀ f : Fin 4, ∀ P : Fin 5,
    pmScanRawVeto P.val (Nat.mod (P.val + baseDiff5 (f.val+1)) 5) 5 = false ↔
      P.val ∈ allowed5 (f.val+1) := by decide +kernel

structure Cell where
  F : ℕ
  d : ℕ
  r : ℕ
  T0 : ℕ
  hi : ℕ
  oldPack : ℕ
  newPack : ℕ

def cs (x : Cell) : List ℕ := remaining x.hi (keep3 x.r x.T0 x.d) (keep5 x.F x.r)

def ij (bv k : ℕ) : ℕ := Nat.mod (Nat.shiftRight bv (5*k)) 32

def oldCheck (x : Cell) : Bool :=
  (List.range' 1 x.hi).all fun J =>
    pmScanIndexedVeto (x.r+4*x.F*J) (x.T0+4*x.d*J) (ij x.oldPack (J-1))

def shortCheck (x : Cell) : Bool :=
  (cs x).zipIdx.all fun z =>
    pmScanIndexedVeto (x.r+4*x.F*z.1) (x.T0+4*x.d*z.1) (ij x.newPack z.2)

def comparison (x : Cell) : Bool :=
  (List.range' 1 x.hi).all fun J =>
    let P := x.r+4*x.F*J
    let T := x.T0+4*x.d*J
    decide ((J ∈ cs x) ↔ (pmScanRawVeto P T 3 = false ∧ pmScanRawVeto P T 5 = false))

def sample : List Cell := [
  ⟨175980736266955776,51598050821,306515110945637069,89871099574,2,34,0⟩,
  ⟨175983906881562624,51608501159,409971842902975511,120227086128,2,33,0⟩,
  ⟨175994475596918784,51643335619,309874797305165035,90928809572,3,2113,0⟩,
  ⟨176019840513773568,51726938323,263563017687414619,77453245728,3,1091,3⟩,
  ⟨176025124871451648,51744355553,8537661244572449,2509731378,3,2081,0⟩,
  ⟨176042034816021504,51800090689,120293852979579841,35396276238,3,1090,0⟩,
  ⟨176072684090554368,51901110623,87265661799832223,25723381172,3,1089,0⟩,
  ⟨176079025319768064,51922011299,61963752079703819,18271810796,3,1153,4⟩,
  ⟨176088537163588608,51953362313,527252210442728633,155561091942,2,33,0⟩,
  ⟨176091707778195456,51963812651,162327747765922691,47902134516,3,2081,0⟩,
  ⟨176102276493551616,51998647111,108801500424453751,32126392336,3,2082,0⟩,
  ⟨176110731465836544,52026514679,411995573728070855,121711457252,3,1089,0⟩,
  ⟨176118129566585856,52050898801,550733397169907089,162766708874,2,97,3⟩,
  ⟨176120243309657088,52057865693,385707494522011253,114007955982,3,2081,0⟩,
  ⟨176139266997298176,52120567721,694543775380625561,205519283106,2,33,0⟩,
  ⟨176146665098047488,52144951843,427475568309460363,126546210292,2,34,0⟩,
  ⟨176153006327261184,52165852519,427700785455617623,126659070780,2,67,3⟩,
  ⟨176162518171081728,52197203533,152346091406575237,45140362566,3,1186,5⟩,
  ⟨176189996831007744,52287773129,278799879921230969,82739231126,3,1153,4⟩,
  ⟨176194224317150208,52301706913,26390721434145121,7833853710,3,1090,0⟩,
  ⟨176197394931757056,52312157251,441325569344516203,131027434268,2,65,0⟩,
  ⟨176205849904041984,52340024819,12566881489865531,3732855008,3,1089,0⟩,
  ⟨176210077390184448,52353958603,333874486609244899,99197794528,2,35,3⟩,
  ⟨176221702977076224,52392276509,702259622513679413,208788019310,2,65,0⟩,
  ⟨176229101077825536,52416660631,103857519065670439,30890836404,3,1154,4⟩,
  ⟨176231214820896768,52423627523,433456268841000875,128940551244,2,33,0⟩,
  ⟨176234385435503616,52434077861,87781249535081261,26117087546,3,1185,5⟩,
  ⟨176241783536252928,52458461983,240850716807272671,71689345840,3,2082,0⟩,
  ⟨176250238508537856,52486329551,673197129568037423,200474318188,2,35,3⟩,
  ⟨176253409123144704,52496779889,601305026323528337,179097685374,2,33,0⟩,
  ⟨176266091581572096,52538581241,132638298683778377,39534705562,3,1058,0⟩,
  ⟨176279830911535104,52583866039,686753835915175687,204857081624,2,97,3⟩,
  ⟨176297797727640576,52643084621,223343693029311365,66691138990,3,1062,6⟩,
  ⟨176310480186067968,52684885973,488459476040011133,145960874082,2,33,0⟩,
  ⟨176324219516030976,52730170771,240388839513761947,71888845412,3,3137,3⟩,
  ⟨176327390130637824,52740621109,334495896495227677,100049806934,3,2177,4⟩,
  ⟨176345356946743296,52799839691,654372353768636387,195926651972,2,65,0⟩,
  ⟨176358039405170688,52841641043,502730102325166043,150631543072,2,34,0⟩,
  ⟨176368608120526848,52876475503,651084131030489743,195199329812,2,65,0⟩,
  ⟨176374949349740544,52897376179,519616783724097403,155840523720,2,67,3⟩,
  ⟨176380233707418624,52914793409,612729324053366849,183821309886,2,33,0⟩,
  ⟨176384461193561088,52928727193,638213747676688297,191512569266,2,97,3⟩,
  ⟨176387631808167936,52939177531,504956395263765235,151552441520,2,65,0⟩,
  ⟨176421451697307648,53050647803,561140138159638067,168737120976,2,33,0⟩,
  ⟨176456328457982976,53165601521,586077176980873745,176582760870,2,33,0⟩,
  ⟨176475352145624064,53228303549,436969687991997077,131798321474,2,97,3⟩,
  ⟨176482750246373376,53252687671,419800959336695431,126672603076,2,34,0⟩,
  ⟨176491205218658304,53280555239,682609081184549591,206071406288,2,65,0⟩,
  ⟨176495432704800768,53294489023,139009481898740287,41975246576,3,2145,3⟩,
  ⟨176519740750119936,53374608281,640571001666860201,193690666806,2,33,0⟩,
  ⟨176522911364726784,53385058619,435811903434577907,131800704124,2,34,0⟩,
  ⟨176527138850869248,53398992403,443765673178633243,134237941912,2,34,0⟩,
  ⟨176546162538510336,53461694431,101675063479483423,30789234368,3,2113,0⟩,
  ⟨176549333153117184,53472144769,683872454266472065,207126961202,2,65,0⟩,
  ⟨176564129354615808,53520913013,125467408422263261,38032245150,3,2081,0⟩,
  ⟨176567299969222656,53531363351,457292735216195495,138641206900,2,35,3⟩,
  ⟨176579982427650048,53573164703,218878832858854751,66406348000,3,1058,0⟩,
  ⟨176590551143006208,53607999163,522859678002703987,158725713236,2,97,3⟩,
  ⟨176593721757613056,53618449501,61466816585118709,18662925094,3,2082,0⟩,
  ⟨176596892372219904,53628899839,197172352453051903,59877250380,3,1092,4⟩,
  ⟨176602176729897984,53646317069,511605931382547653,155410168310,2,65,0⟩,
  ⟨176627541646752768,53729919773,553627055552226101,168412791130,2,34,0⟩,
  ⟨176649735949000704,53803072139,243838164738932003,74266979780,2,65,0⟩,
  ⟨176653963435143168,53817005923,427179584036606539,130138751248,2,35,3⟩,
  ⟨176665589022034944,53855323829,187169736578978717,57057442994,3,1121,3⟩,
  ⟨176697295168103424,53959827209,205289028815508281,62691171998,2,65,0⟩,
  ⟨176701522654245888,53973760993,699468311097244705,213653707554,2,66,0⟩,
  ⟨176704693268852736,53984211331,541111604621923627,165312435552,2,66,0⟩,
  ⟨176709977626530816,54001628561,530654965146185585,162165332750,2,65,0⟩,
  ⟨176720546341886976,54036463021,382210381688314405,116869812730,2,36,4⟩,
  ⟨176722660084958208,54043429913,105524791787615273,32270460882,3,2081,0⟩,
  ⟨176723716956493824,54046913359,89361030279814063,27329030560,3,3107,99⟩,
  ⟨176754366231026688,54147933293,209493219532218725,64177338974,2,65,0⟩,
  ⟨176757536845633536,54158383631,16462677971487983,5044152828,3,2081,0⟩,
  ⟨176764934946382848,54182767753,249685081800408505,76534572894,2,66,0⟩,
  ⟨176768105560989696,54193218091,148979617370713219,45673878044,2,193,6⟩,
  ⟨176786072377095168,54252436673,678951892472104769,208358011778,2,65,0⟩,
  ⟨176787129248630784,54255920119,375936625842836935,115374844472,2,65,0⟩,
  ⟨176815664780092416,54349973161,657907336051163545,202228949010,2,69,5⟩,
  ⟨176824119752377344,54377840729,704472106661714921,216642797758,2,34,0⟩,
  ⟨176833631596197888,54409191743,625721584370714303,192525626232,2,33,0⟩,
  ⟨176849484669232128,54461443433,547840270341789401,168709408170,2,33,0⟩,
  ⟨176863223999195136,54506728231,223748408133934231,68956074636,2,194,6⟩,
  ⟨176875906457622528,54548529583,541004879412276559,166845904908,2,68,4⟩,
  ⟨176894930145263616,54611231611,662355295857435571,204483183556,2,34,0⟩,
  ⟨176898100759870464,54621681949,660064827151265077,203811408374,2,97,3⟩,
  ⟨176912896961369088,54670450193,292663846118504177,90440349446,2,97,3⟩,
  ⟨176916067575975936,54680900531,581662513410057083,179779205328,2,33,0⟩,
  ⟨176942489364366336,54767986681,146946062081674825,45483365810,3,3137,3⟩,
  ⟨176960456180471808,54827205263,44100297156605039,13663482208,3,1059,3⟩,
  ⟨176966797409685504,54848105939,384175606749053531,119069253028,2,34,0⟩,
  ⟨176971024895827968,54862039723,408536254089084931,126648598060,2,34,0⟩,
  ⟨177005901656503296,54976993441,169282188044480353,52578053358,3,1091,3⟩,
  ⟨177011186014181376,54994410671,595332306792845903,184959776288,2,65,0⟩,
  ⟨177018584114930688,55018794793,45508686193762585,14144464434,3,1090,0⟩,
  ⟨177030209701822464,55057112699,525970413946638515,163578930432,2,33,0⟩,
  ⟨177040778417178624,55091947159,600505686356238631,186866708548,2,34,0⟩,
  ⟨177042892160249856,55098914051,499684658996694443,155510801608,2,36,4⟩,
  ⟨177050290260999168,55123298173,217850972606236117,67826288806,2,34,0⟩,
  ⟨177055574618677248,55140715403,326052203467465763,101542986132,2,33,0⟩,
  ⟨177072484563247104,55196450539,601932987153095107,187632564344,2,161,5⟩,
  ⟨177081996407067648,55227801553,62616037623876913,19528501882,3,2082,0⟩,
  ⟨177085167021674496,55238251891,53689208589543355,16747297800,3,1091,3⟩,
  ⟨177087280764745728,55245218783,634779212176642079,198029560928,2,65,0⟩,
  ⟨177090451379352576,55255669121,565035538345089665,176302090290,2,33,0⟩,
  ⟨177104190709315584,55300953919,405494373274824895,126616008132,2,67,3⟩,
  ⟨177116873167742976,55342755271,103149455055883255,32230554580,3,3107,99⟩,
  ⟨177134839983848448,55401973853,607096826179741685,189879994774,2,34,0⟩,
  ⟨177138010598455296,55412424191,661151169576540671,206821725836,2,97,3⟩,
  ⟨177157034286096384,55475126219,632502575991360995,198062472532,2,35,3⟩,
  ⟨177183456074486784,55562212369,63380996229513457,19875379174,2,34,0⟩,
  ⟨177196138532914176,55604013721,484915705292610985,152166180110,2,65,0⟩,
  ⟨177208820991341568,55645815073,58998691860743905,18526336774,3,3106,3⟩,
  ⟨177227844678982656,55708517101,456505172864583397,143494529742,2,66,0⟩,
  ⟨177245811495088128,55767735683,376174342914902315,118357613924,2,65,0⟩,
  ⟨177252152724301824,55788636359,375422026475782391,118160950908,2,33,0⟩,
  ⟨177262721439657984,55823470819,231914361376498891,73034332768,2,34,0⟩,
  ⟨177264835182729216,55830437711,407283591658655663,128275984188,2,33,0⟩,
  ⟨177268005797336064,55840888049,209061305653186577,65856040474,2,34,0⟩,
  ⟨177275403898085376,55865272171,27549542039874883,8681760868,3,2084,4⟩,
  ⟨177277517641156608,55872239063,81358171869648359,25641509928,3,2081,0⟩,
  ⟨177293370714190848,55924490753,400939361499189761,126470208810,2,33,0⟩,
  ⟨177299711943404544,55945391429,192305163742652813,60680232030,2,33,0⟩,
  ⟨177303939429547008,55959325213,131925174450725941,41637223430,2,65,0⟩,
  ⟨177319792502581248,56011576903,97080846958205815,30665788904,2,65,0⟩,
  ⟨177331418089473024,56049894809,145974383591445161,46138743678,2,33,0⟩,
  ⟨177359953620934656,56143947851,25159757880230243,7964414208,3,2081,0⟩,
  ⟨177370522336290816,56178782311,599225330566648663,189793371288,2,67,3⟩,
  ⟨177375806693968896,56196199541,88947832719124445,28180450590,2,33,0⟩,
  ⟨177378977308575744,56206649879,529803680458978727,167880604704,2,33,0⟩,
  ⟨177389546023931904,56241484339,694925590842976507,220326663044,2,97,3⟩,
  ⟨177405399096966144,56293736029,233593232790630901,74123086738,2,34,0⟩,
  ⟨177410683454644224,56311153259,50979132912269891,16181064808,2,34,0⟩,
  ⟨177418081555393536,56335537381,315748188754392301,100259476006,2,34,0⟩,
  ⟨177420195298464768,56342504273,37063502403180977,11770083666,2,33,0⟩,
  ⟨177451901444533248,56447007653,341915868786790445,108762585834,2,33,0⟩,
  ⟨177452958316068864,56450491099,652699197366765907,207633564304,2,34,0⟩,
  ⟨177470925132174336,56509709681,377177178620929937,120099519662,2,65,0⟩,
  ⟨177478323232923648,56534093803,23829411147169987,7590640596,3,1122,3⟩,
  ⟨177489948819815424,56572411709,121425352463535125,38702614302,2,33,0⟩,
  ⟨177497346920564736,56596795831,565260185355912199,180238836564,2,130,4⟩,
  ⟨177499460663635968,56603762723,478981213415554955,152744908924,2,34,0⟩,
  ⟨177529053066633216,56701299211,245068381511954851,78272797536,2,98,3⟩,
  ⟨177531166809704448,56708266103,36594102463785287,11689148096,2,97,3⟩,
  ⟨177553361111952384,56781418469,261395042380829165,83593919002,2,35,3⟩
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
#time theorem original_sample : sample.all oldCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
#time theorem short_sample : sample.all shortCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem membership_sample : sample.all comparison = true := by decide +kernel

end BlueP411ResidualCRT

#print axioms BlueP411ResidualCRT.mem_of_residues
#print axioms BlueP411ResidualCRT.three_small
#print axioms BlueP411ResidualCRT.five_small
#print axioms BlueP411ResidualCRT.original_sample
#print axioms BlueP411ResidualCRT.short_sample
#print axioms BlueP411ResidualCRT.membership_sample
