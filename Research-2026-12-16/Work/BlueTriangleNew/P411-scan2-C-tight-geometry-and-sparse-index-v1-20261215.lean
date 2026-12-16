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





namespace BlueP411Scan0

def step (b x delta j : ℕ) : ℕ :=
  (x % b + ((delta % b) * (j % b)) % b) % b

theorem step_exact (b x delta j : ℕ) :
    step b x delta j = (x + delta * j) % b := by
  unfold step
  calc
    (x % b + (delta % b * (j % b)) % b) % b =
        (x % b + (delta * j) % b) % b := by rw [← Nat.mul_mod delta j b]
    _ = (x + delta * j) % b := (Nat.add_mod x (delta * j) b).symm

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

theorem veto_reduce_left (b P v : ℕ) :
    (v*v + 4*(P % b)) % b = (v*v+4*P) % b := by
  have h : (4*(P % b)) % b = (4*P) % b := by
    calc
      (4*(P % b)) % b = ((4 % b)*((P % b) % b)) % b := Nat.mul_mod 4 (P % b) b
      _ = ((4 % b)*(P % b)) % b := by rw [Nat.mod_mod]
      _ = (4*P) % b := (Nat.mul_mod 4 P b).symm
  calc
    (v*v+4*(P % b)) % b = ((v*v) % b + (4*(P % b)) % b) % b := Nat.add_mod _ _ _
    _ = ((v*v) % b + (4*P) % b) % b := by rw [h]
    _ = (v*v+4*P) % b := (Nat.add_mod _ _ _).symm

theorem veto_reduce_right (b T : ℕ) :
    ((T % b)*(T % b)) % b = (T*T) % b := (Nat.mul_mod _ _ _).symm

theorem veto_reduce (b P T : ℕ) :
    veto b (P % b) (T % b) = veto b P T := by
  unfold veto
  rw [Nat.mod_mod]
  by_cases h : b = 2
  · subst b
    simp
  · have hh : (b == 2) = false := by simp [h]
    simp [hh, veto_reduce_left]

theorem veto_affine (b r F d J : ℕ) (hF : 0 < F) :
    veto b (step b r (4*F) J) (step b ((d*r+F-1)/F) (4*d) J) =
      veto b (r+4*F*J) ((d*(r+4*F*J)+F-1)/F) := by
  simp only [floor_shift r F d J hF, step_exact]
  exact veto_reduce _ _ _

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

namespace BlueP411Scan0

def compactCheck (primes : List ℕ) (r F d J : ℕ) : Bool :=
  primes.any fun b => veto b (step b r (4*F) J) (step b ((d*r+F-1)/F) (4*d) J)

theorem compactCheck_sound {primes : List ℕ}
    (hp : ∀ b ∈ primes, b ≤ 83 ∧ b.Prime)
    {r F d J : ℕ} (hF : 0 < F)
    (h : compactCheck primes r F d J = true) :
    (List.range (83+1)).any (fun b =>
      decide b.Prime && veto b (r+4*F*J) ((d*(r+4*F*J)+F-1)/F)) = true := by
  obtain ⟨b, hb, hpass⟩ := List.any_eq_true.mp h
  obtain ⟨hle, hprime⟩ := hp b hb
  refine List.any_eq_true.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩
  rw [← veto_affine b r F d J hF]
  simp [hprime, hpass]

theorem compactInterval_sound {primes : List ℕ}
    (hp : ∀ b ∈ primes, b ≤ 83 ∧ b.Prime)
    {r F d X K : ℕ} (hF : 0 < F)
    {lo hi : ℕ}
    (hLower : lo = 1 ∨ r + 4*F*(lo-1) < X*(X+1))
    (hUpper : hi+1 = K ∨ (d*X-F)*(r+4*F*(hi+1)) > X*(F*(X-1)+1))
    (h : (List.range' lo (hi+1-lo)).all (compactCheck primes r F d) = true) :
    ((List.range' 1 (K-1)).all fun J =>
      let P := r+4*F*J
      let T := (d*P+F-1)/F
      if X*(X+1) ≤ P ∧ (d*X-F)*P ≤ X*(F*(X-1)+1) then
        (List.range (83+1)).any fun b => decide b.Prime && veto b P T
      else true) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  obtain ⟨i, hilen, hieq⟩ := List.mem_range'.mp hj
  simp only [Nat.one_mul] at hieq
  by_cases hgate : X*(X+1) ≤ r+4*F*j ∧ (d*X-F)*(r+4*F*j) ≤ X*(F*(X-1)+1)
  · simp only [hgate]
    have H := interval_exact_sound (by omega : 1 ≤ j) (by omega : j < K)
      hLower hUpper hgate.1 hgate.2
    have hjc : j ∈ List.range' lo (hi+1-lo) := by
      apply List.mem_range'.mpr
      refine ⟨j-lo, by omega, ?_⟩
      simp only [Nat.one_mul]
      omega
    exact compactCheck_sound hp hF (List.all_eq_true.mp h _ hjc)
  · simp [hgate]

end BlueP411Scan0

namespace BlueP411Scan0

def admissible (n : ℕ) : Prop :=
  ¬5 ∣ n-1 ∧ ¬7 ∣ n-1 ∧ ¬37 ∣ n-1 ∧ ¬1307 ∣ n-1 ∧ n.Prime

def goodDivisor (D : List ℕ) (n : ℕ) : Prop :=
  ∃ p ∈ D, 1 < p ∧ p < n ∧ p ∣ n

theorem admissible_cannot_have_proper_divisor {n : ℕ} {D : List ℕ}
    (ha : admissible n) : ¬goodDivisor D n := by
  intro h
  obtain ⟨p,-,h1,hn,hd⟩ := h
  rcases (Nat.dvd_prime ha.2.2.2.2).mp hd with he | he <;> omega

theorem admissible_cannot_have_forbidden_residue {n : ℕ} (h : admissible n) :
    ¬(5 ∣ n-1 ∨ 7 ∣ n-1 ∨ 37 ∣ n-1 ∨ 1307 ∣ n-1) := by
  rintro (h5|h7|h37|h1307)
  · exact h.1 h5
  · exact h.2.1 h7
  · exact h.2.2.1 h37
  · exact h.2.2.2.1 h1307

theorem range'_pointwise_via_candidate_list
    {lo len : ℕ} {candidate : List ℕ}
    {orig : ℕ → Bool} {prune : ℕ → Prop}
    (hsieve : ∀ u ∈ List.range' lo len, u ∈ candidate ∨ prune u)
    (hsafe : ∀ u, prune u → orig u = true)
    (hcert : ∀ u, u ∈ candidate → lo ≤ u → u < lo+len → orig u = true) :
    (List.range' lo len).all orig = true := by
  apply List.all_eq_true.mpr
  intro u hu
  rcases hsieve u hu with hc|hp
  · obtain ⟨i, hi, hEq⟩ := List.mem_range'.mp hu
    simp only [Nat.one_mul] at hEq
    exact hcert u hc (by omega) (by omega)
  · exact hsafe u hp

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

def pmScanDirectCell (F G u s r lo hi : ℕ) : Bool :=
    let K := s+1
    let d := pmScanD F G
    let X := pmScanX F G u K
    decide (s*s ≤ pmScanArg F G ∧ pmScanArg F G < (s+1)*(s+1)) &&
    (if pmScanGate F G u K then
      decide (0<F ∧ r<4*F ∧ (G*r+1) % (4*F)=0 ∧
        (lo=1 ∨ r+4*F*(lo-1)<X*(X+1)) ∧
        (hi+1=K ∨ (d*X-F)*(r+4*F*(hi+1))>X*(F*(X-1)+1))) &&
      ((List.range' lo (hi+1-lo)).all fun j => pmScanFullMaskVeto (r+4*F*j) ((d*r+F-1)/F+4*d*j))
    else true)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanDirectCellSound (F G u s r lo hi : ℕ)
    (h : pmScanDirectCell F G u s r lo hi = true) : pmScanInner F G u = true := by
  simp only [pmScanDirectCell, Bool.and_eq_true, decide_eq_true_eq] at h
  have hb := h.1
  have hsl : s ≤ Nat.sqrt (pmScanArg F G) := Nat.le_sqrt.mpr hb.1
  have hsh : Nat.sqrt (pmScanArg F G) < s+1 := Nat.sqrt_lt.mpr hb.2
  have he : Nat.sqrt (pmScanArg F G) = s := by omega
  unfold pmScanInner
  rw [he]
  by_cases hg : pmScanGate F G u (s+1)
  · have hCert := h.2
    rw [ite_eq_left hg] at hCert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCert
    have ha := hCert.1
    let : NeZero (4*F) := ⟨by omega⟩
    have hdiv : 4*F ∣ G*r+1 := Nat.dvd_of_mod_eq_zero ha.2.2.1
    rw [BlueP411Scan0.zmod_neg_inv_of_mod_certificate (4*F) G r ha.2.1 hdiv]
    rw [ite_eq_left hg]
    apply List.all_eq_true.mpr
    intro j hj
    obtain ⟨i,hik,heq⟩ := List.mem_range'.mp hj
    simp only [Nat.one_mul] at heq
    by_cases hgate : pmScanX F G u (s+1)*(pmScanX F G u (s+1)+1) ≤ r+4*F*j ∧
      (pmScanD F G*pmScanX F G u (s+1)-F)*(r+4*F*j) ≤
        pmScanX F G u (s+1)*(F*(pmScanX F G u (s+1)-1)+1)
    · simp only [hgate, true_and, ite_true]
      change (List.range 84).any
        (pmScanRawVeto (r+4*F*j) ((pmScanD F G*(r+4*F*j)+F-1)/F)) = true
      rw [BlueP411Scan0.floor_shift r F (pmScanD F G) j ha.1]
      have hEnds := BlueP411Scan0.interval_exact_sound (show 1 ≤ j by omega)
        (show j < s+1 by omega) ha.2.2.2.1 ha.2.2.2.2 hgate.1 hgate.2
      have hc : j ∈ List.range' lo (hi+1-lo) := by
        apply List.mem_range'.mpr
        refine ⟨j-lo,by omega,?_⟩
        simp only [Nat.one_mul]
        omega
      exact pmScanFullMaskSound _ _ (List.all_eq_true.mp hCert.2 j hc)
    · simp [hgate]
  · simp [hg]


def pmScanBinSqrt (arg : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun j recL z => if (z+2^j)*(z+2^j) ≤ arg then recL (z+2^j) else recL z) 14 0

def pmScanModInvLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, a, _, _ => a
  | fuel+1, d, e, a, b, m =>
    if e=0 then a else
      pmScanModInvLoop fuel e (d % e) b ((a+m - (d/e*b) % m) % m) m

def pmScanComputedCell (t u : ℕ) : Bool :=
  let F := 1692576*(t-1)*(u-1)
  let G := 1692565*t*u
  let d := pmScanD F G
  let s := pmScanBinSqrt (pmScanArg F G)
  let X := pmScanX F G u (s+1)
  let w := 4*F
  let r := if pmScanGate F G u (s+1) then pmScanModInvLoop 128 w G 0 (w-1) w else 0
  let lo := max 1 ((X*(X+1)-r+w-1)/w)
  let C := d*X-F
  let hi := if C=0 then s else min s (((X*(F*(X-1)+1))/C-r)/w)
  pmScanDirectCell F G u s r lo hi

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem pmScanComputedCellSound (t u : ℕ) (h : pmScanComputedCell t u = true) :
  pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  unfold pmScanComputedCell at h
  dsimp only at h
  exact pmScanDirectCellSound _ _ _ _ _ _ _ h



def pmScanPackedCell (F G u s r lo hi pack : ℕ) : Bool :=
    let K := s+1
    let d := pmScanD F G
    let X := pmScanX F G u K
    decide (s*s ≤ pmScanArg F G ∧ pmScanArg F G < (s+1)*(s+1)) &&
    (if pmScanGate F G u K then
      decide (0<F ∧ r<4*F ∧ (G*r+1) % (4*F)=0 ∧
        (lo=1 ∨ r+4*F*(lo-1)<X*(X+1)) ∧
        (hi+1=K ∨ (d*X-F)*(r+4*F*(hi+1))>X*(F*(X-1)+1))) &&
      pmScanSpanCheck r ((d*r+F-1)/F) (4*F) (4*d) lo hi pack
    else true)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanPackedCellSound (F G u s r lo hi pack : ℕ)
    (h : pmScanPackedCell F G u s r lo hi pack = true) : pmScanInner F G u = true := by
  simp only [pmScanPackedCell, Bool.and_eq_true, decide_eq_true_eq] at h
  have hb := h.1
  have hsl : s ≤ Nat.sqrt (pmScanArg F G) := Nat.le_sqrt.mpr hb.1
  have hsh : Nat.sqrt (pmScanArg F G) < s+1 := Nat.sqrt_lt.mpr hb.2
  have he : Nat.sqrt (pmScanArg F G) = s := by omega
  unfold pmScanInner
  rw [he]
  by_cases hg : pmScanGate F G u (s+1)
  · have hCert := h.2
    rw [ite_eq_left hg] at hCert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCert
    have ha := hCert.1
    let : NeZero (4*F) := ⟨by omega⟩
    have hdiv : 4*F ∣ G*r+1 := Nat.dvd_of_mod_eq_zero ha.2.2.1
    rw [BlueP411Scan0.zmod_neg_inv_of_mod_certificate (4*F) G r ha.2.1 hdiv]
    rw [ite_eq_left hg]
    exact pmScanPackedIntervalSound ha.1 ha.2.2.2.1 ha.2.2.2.2 hCert.2
  · simp [hg]



namespace BlueP411Boxes

def F (t u : ℕ) : ℕ := 1692576*(t-1)*(u-1)
def G (t u : ℕ) : ℕ := 1692565*t*u
def D (t u : ℕ) : ℕ := F t u-G t u

theorem D_mono_left {t t' u : ℕ} (ht : 1≤t) (htt : t≤t') (hu : 153871≤u) :
    D t u ≤ D t' u := by
  have he : t'-1=(t-1)+(t'-t) := by omega
  have hf : F t' u = F t u + (1692576*(u-1))*(t'-t) := by
    unfold F
    rw [he]
    ring
  have hg : G t' u = G t u + (1692565*u)*(t'-t) := by
    unfold G
    have he' : t' = t+(t'-t) := by omega
    conv_lhs => rw [he']
    ring
  have hco : 1692565*u ≤ 1692576*(u-1) := by omega
  have hm := Nat.mul_le_mul_right (t'-t) hco
  unfold D
  omega

theorem D_comm (t u : ℕ) : D t u = D u t := by
  have hf : F t u = F u t := by unfold F; ring
  have hg : G t u = G u t := by unfold G; ring
  unfold D
  rw [hf,hg]

theorem D_mono_right {t u u' : ℕ} (hu : 1≤u) (huu : u≤u') (ht : 153871≤t) :
    D t u ≤ D t u' := by
  rw [D_comm t u,D_comm t u']
  exact D_mono_left hu huu ht

theorem D_mono_both {t t' u u' : ℕ} (ht : 153871≤t) (hu : 153871≤u)
    (htt : t≤t') (huu : u≤u') : D t u ≤ D t' u' :=
  (D_mono_left (by omega) htt hu).trans (D_mono_right (by omega) huu (by omega))

theorem ratio_lin {x y : ℕ} (hx : 1≤x) (hxy : x≤y) :
    (x-1)*y ≤ (y-1)*x := by
  have ha : (x-1)*y+y=x*y := by
    calc (x-1)*y+y = (x-1+1)*y := by rw [Nat.add_mul,Nat.one_mul]
      _ = x*y := by rw [Nat.sub_add_cancel hx]
  have hb : (y-1)*x+x=x*y := by
    calc (y-1)*x+x = (y-1+1)*x := by rw [Nat.add_mul,Nat.one_mul]
      _ = x*y := by rw [Nat.sub_add_cancel (show 1≤y by omega),Nat.mul_comm]
  omega

theorem ratio_frac {A B C E : ℕ} (hB : 0<B) (hE : 0<E) (h : A*E≤C*B) :
    A/B ≤ C/E := by
  by_contra hn
  have h1 : C/E+1 ≤ A/B := by omega
  have h2 : (C/E+1)*B ≤ A := (Nat.le_div_iff_mul_le hB).mp h1
  have h3 : C < (C/E+1)*E := (Nat.div_lt_iff_lt_mul hE).mp (by omega)
  have hl : (C/E+1)*B*E ≤ A*E := Nat.mul_le_mul_right E h2
  have hr : C*B < (C/E+1)*E*B := Nat.mul_lt_mul_of_pos_right h3 hB
  have he : (C/E+1)*B*E=(C/E+1)*E*B := by ring
  omega

theorem ratio_FD_mono {t t' u u' : ℕ} (ht : 1≤t) (hu : 1≤u)
    (htt : t≤t') (huu : u≤u') (hDt : 0<D t u) (hDt' : 0<D t' u') :
    F t' u'/D t' u' ≤ F t u/D t u := by
  apply ratio_frac hDt' hDt
  have hprod := Nat.mul_le_mul (ratio_lin ht htt) (ratio_lin hu huu)
  have hfg : F t u * G t' u' ≤ F t' u' * G t u := by
    calc
      F t u * G t' u' =
          (1692576*1692565)*(((t-1)*t')*((u-1)*u')) := by unfold F G; ring
      _ ≤ (1692576*1692565)*(((t'-1)*t)*((u'-1)*u)) :=
        Nat.mul_le_mul_left _ hprod
      _ = F t' u' * G t u := by unfold F G; ring
  have hd0 : D t u + G t u = F t u := by unfold D at *; omega
  have hd1 : D t' u' + G t' u' = F t' u' := by unfold D at *; omega
  have hl : F t' u' * D t u + F t' u' * G t u = F t' u' * F t u := by
    rw [← Nat.mul_add, hd0]
  have hr : F t u * D t' u' + F t u * G t' u' = F t' u' * F t u := by
    rw [← Nat.mul_add, hd1, Nat.mul_comm]
  omega

theorem H_bounds {F0 d qlo qhi : ℕ} (hd : 0<d)
    (hlo : qlo≤F0/d) (hhi : F0/d≤qhi) :
    2*qlo≤2*F0/d ∧ 2*F0/d≤2*qhi+1 := by
  constructor
  · apply (Nat.le_div_iff_mul_le hd).mpr
    have hh := (Nat.le_div_iff_mul_le hd).mp hlo
    calc (2*qlo)*d = 2*(qlo*d) := by ring
      _ ≤ 2*F0 := Nat.mul_le_mul_left 2 hh
  · have hh : F0 < (qhi+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
    have h2 : 2*F0 < (2*qhi+2)*d := by
      calc 2*F0 < 2*((qhi+1)*d) := Nat.mul_lt_mul_of_pos_left hh (by decide)
        _ = (2*qhi+2)*d := by ring
    have h3 := (Nat.div_lt_iff_lt_mul hd).mpr h2
    omega

theorem K_bounds {H d hmin hmax dmin dmax kmin kmax : ℕ}
    (hd : 0<d) (hlo : hmin≤H) (hhi : H≤hmax)
    (hloD : dmin≤d) (hhiD : d≤dmax) (hkmin : 1≤kmin)
    (hp : (kmin-1)*(kmin-1)*(4*dmax)≤hmin*(hmin+1))
    (hq : hmax*(hmax+1)<kmax*kmax*(4*dmin)) :
    kmin≤Nat.sqrt (H*(H+1)/(4*d))+1 ∧ Nat.sqrt (H*(H+1)/(4*d))+1≤kmax := by
  have h4d : 0<4*d := by omega
  constructor
  · have hb : (kmin-1)*(kmin-1) ≤ H*(H+1)/(4*d) := by
      apply (Nat.le_div_iff_mul_le h4d).mpr
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hhiD)).trans
        (hp.trans (Nat.mul_le_mul hlo (by omega)))
    have hh := Nat.le_sqrt.mpr hb
    omega
  · have hb : H*(H+1)/(4*d) < kmax*kmax := by
      apply (Nat.div_lt_iff_lt_mul h4d).mpr
      exact (Nat.mul_le_mul hhi (by omega)).trans_lt
        (hq.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hloD)))
    have hh := Nat.sqrt_lt.mpr hb
    omega

theorem non_strict_gate {F0 d X k dmin kmin xmax : ℕ}
    (hF : 0<F0) (hd : 0<d) (hx : 0<X)
    (hXlo : F0/d+1+k ≤ X) (hXhi : X≤xmax)
    (hloD : dmin≤d) (hloK : kmin≤k)
    (hconst : xmax*xmax≤4*dmin*kmin) :
    X*(F0*(X-1)+1) ≤ 4*F0*(d*X-F0) := by
  have hfloor : F0 < (F0/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  have hXle := Nat.mul_le_mul_right d hXlo
  have hsplit : (F0/d+1+k)*d = (F0/d+1)*d+d*k := by ring
  rw [hsplit, Nat.mul_comm X d] at hXle
  have hC : d*k ≤ d*X-F0 := by omega
  have hB : dmin*kmin ≤ d*X-F0 := (Nat.mul_le_mul hloD hloK).trans hC
  have hFsplit : F0*(X-1)+F0=F0*X := by
    calc F0*(X-1)+F0 = F0*(X-1+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = F0*X := by rw [Nat.sub_add_cancel (show 1≤X by omega)]
  have hFone : F0*(X-1)+1≤F0*X := by omega
  calc
    X*(F0*(X-1)+1) ≤ X*(F0*X) := Nat.mul_le_mul_left X hFone
    _ = F0*(X*X) := by ring
    _ ≤ F0*(xmax*xmax) := Nat.mul_le_mul_left F0 (Nat.mul_le_mul hXhi hXhi)
    _ ≤ F0*(4*dmin*kmin) := Nat.mul_le_mul_left F0 hconst
    _ = (4*F0)*(dmin*kmin) := by ring
    _ ≤ 4*F0*(d*X-F0) := Nat.mul_le_mul_left _ hB


def Q (t u : ℕ) : ℕ := F t u / D t u

def GateNonStrict (t u : ℕ) : Prop :=
  let f := F t u
  let d := D t u
  let H := 2*f/d
  let K := Nat.sqrt (H*(H+1)/(4*d))+1
  let X := max u (f/d)+1+K
  X*(f*(X-1)+1) ≤ 4*f*(d*X-f)

set_option maxHeartbeats 400000 in
theorem rejectBox {tl th ul uh t u kmin kmax : ℕ}
    (ht0 : 153871≤tl) (hu0 : 153871≤ul)
    (htl : tl≤t) (hth : t≤th) (hul : ul≤u) (huh : u≤uh)
    (hD : 0<D tl ul)
    (hkmin : 1≤kmin)
    (huQ : uh≤Q tl ul)
    (hp : (kmin-1)*(kmin-1)*(4*D th uh)≤(2*Q th uh)*(2*Q th uh+1))
    (hq : (2*Q tl ul+1)*(2*Q tl ul+2)<kmax*kmax*(4*D tl ul))
    (hconst : (Q tl ul+kmax+1)*(Q tl ul+kmax+1)≤4*D tl ul*kmin) :
    GateNonStrict t u := by
  let f := F t u
  let d := D t u
  let qlo := Q th uh
  let qhi := Q tl ul
  let H := 2*f/d
  let K := Nat.sqrt (H*(H+1)/(4*d))+1
  let X := max u (f/d)+1+K
  have hdlo : D tl ul≤d := D_mono_both ht0 hu0 htl hul
  have hdhi : d≤D th uh := D_mono_both (by omega) (by omega) hth huh
  have hd : 0<d := hD.trans_le hdlo
  have hd' : 0<D th uh := hd.trans_le hdhi
  have hRlo : qlo≤f/d := ratio_FD_mono (by omega) (by omega) hth huh hd hd'
  have hRhi : f/d≤qhi := ratio_FD_mono (by omega) (by omega) htl hul hD hd
  have hHb : 2*qlo≤H ∧ H≤2*qhi+1 := H_bounds hd hRlo hRhi
  have hKb : kmin≤K ∧ K≤kmax := K_bounds hd hHb.1 hHb.2 hdlo hdhi hkmin hp (by simpa only [Nat.add_assoc] using hq)
  have hu' : u≤qhi := huh.trans huQ
  have hxlo : f/d+1+K ≤ X := by
    have hm := le_max_right u (f/d)
    dsimp [X]
    omega
  have hxhi : X≤qhi+kmax+1 := by
    have hm : max u (f/d)≤qhi := max_le hu' hRhi
    dsimp [X]
    omega
  have hx : 0<X := by omega
  have hf : 0<f := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  exact non_strict_gate hf hd hx hxlo hxhi hdlo hKb.1 hconst

end BlueP411Boxes

theorem pmScanInner_of_NonStrictGate (t u : ℕ) (hh : BlueP411Boxes.GateNonStrict t u) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  unfold pmScanInner
  apply ite_eq_right
  intro hg
  exact (not_lt_of_ge hh) hg.2.2.1
set_option maxHeartbeats 400000 in
theorem pmScan2AllCertifiedBox0 (t u : ℕ) (htl : 311600≤t) (hth : t≤313200)
    (hul : 376300≤u) (huh : u≤380300) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  apply pmScanInner_of_NonStrictGate
  exact BlueP411Boxes.rejectBox (tl:=311600) (th:=313200) (ul:=376300) (uh:=380300) (kmin:=5) (kmax:=5)
    (by decide) (by decide) htl hth hul huh (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 400000 in
theorem pmScan2AllCertifiedBox1 (t u : ℕ) (htl : 311600≤t) (hth : t≤313200)
    (hul : 382700≤u) (huh : u≤400000) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  apply pmScanInner_of_NonStrictGate
  exact BlueP411Boxes.rejectBox (tl:=311600) (th:=313200) (ul:=382700) (uh:=400000) (kmin:=4) (kmax:=4)
    (by decide) (by decide) htl hth hul huh (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 400000 in
theorem pmScan2AllCertifiedBox2 (t u : ℕ) (htl : 311600≤t) (hth : t≤313200)
    (hul : 400000≤u) (huh : u≤403000) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  apply pmScanInner_of_NonStrictGate
  exact BlueP411Boxes.rejectBox (tl:=311600) (th:=313200) (ul:=400000) (uh:=403000) (kmin:=3) (kmax:=4)
    (by decide) (by decide) htl hth hul huh (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

abbrev pmScan2AllSkipU (u : ℕ) : Prop :=
    (376300≤u ∧ u≤380300) ∨ (382700≤u ∧ u≤403000)

theorem pmScan2AllSkipSound (t u : ℕ) (htl : 311600≤t) (hth : t≤313200)
    (hs : pmScan2AllSkipU u) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  rcases hs with h|h
  · exact pmScan2AllCertifiedBox0 t u htl hth h.1 h.2
  by_cases hw : u≤400000
  · exact pmScan2AllCertifiedBox1 t u htl hth h.1 hw
  · exact pmScan2AllCertifiedBox2 t u htl hth (by omega) h.2


namespace BlueP411SparseU

def slabIndex (u : Nat) : Nat := (u-309000)/1000
def slabStart (i : Nat) : Nat := 309000+1000*i
def slabLen (i : Nat) : Nat := min 1000 (406904-slabStart i)
def slab (i : Nat) : List Nat := List.range' (slabStart i) (slabLen i)

theorem member_of_sparse (gate : Nat→Bool) (blocks : List (List Nat))
    (allowed : Nat→Prop)
    (cert : ∀ i, allowed i → i<98 → (slab i).filter gate = blocks[i]!)
    (u : Nat) (hlo : 309000≤u) (hhi : u<406904)
    (hg : gate u=true) (ha : allowed (slabIndex u)) :
    u ∈ blocks[slabIndex u]! := by
  have hb : slabIndex u<98 := by unfold slabIndex; omega
  rw [←cert _ ha hb]
  apply List.mem_filter.mpr
  refine ⟨?_,hg⟩
  apply List.mem_range'.mpr
  simp only [slabStart,slabLen,slabIndex]
  have hDivision := Nat.mod_add_div (u-309000) 1000
  refine ⟨(u-309000) % 1000, ?_, ?_⟩
  · omega
  · simp only [Nat.one_mul]
    omega

end BlueP411SparseU


abbrev pmScanCNewSkip (u : ℕ) : Prop :=
  (375336≤u ∧ u≤381049) ∨ (381774≤u ∧ u≤401602)

set_option maxHeartbeats 400000 in
theorem pmScanCNewSkipSound (t u : ℕ) (htl : 312209≤t) (hth : t<312703)
    (hs : pmScanCNewSkip u) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  apply pmScanInner_of_NonStrictGate
  have hh : t≤312702 := by omega
  rcases hs with hs|hs
  · exact BlueP411Boxes.rejectBox (tl:=312209) (th:=312702) (ul:=375336) (uh:=381049) (kmin:=5) (kmax:=5)
      (by decide) (by decide) htl hh hs.1 hs.2 (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · by_cases h : u≤400000
    · exact BlueP411Boxes.rejectBox (tl:=312209) (th:=312702) (ul:=381774) (uh:=400000) (kmin:=4) (kmax:=4)
        (by decide) (by decide) htl hh hs.1 h (by decide +kernel) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact BlueP411Boxes.rejectBox (tl:=312209) (th:=312702) (ul:=400001) (uh:=401602) (kmin:=3) (kmax:=4)
        (by decide) (by decide) htl hh (by omega) hs.2 (by decide +kernel) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pmScanCAllowed (i : ℕ) : Prop :=
  (3 ≤ i ∧ i ≤ 66) ∨ i = 72

theorem pmScanCIndexAllowed (u : ℕ) (hul : 312209≤u) (huh : u≤401602)
    (hn : ¬pmScanCNewSkip u) : pmScanCAllowed ((u-309000)/1000) := by
  unfold pmScanCAllowed
  change ¬((375336≤u ∧ u≤381049) ∨ (381774≤u ∧ u≤401602)) at hn
  omega

theorem pmScanCTIndexAllowed (t : ℕ) (htl : 312209≤t) (hth : t<312703) :
    pmScanCAllowed ((t-309000)/1000) := by
  unfold pmScanCAllowed
  omega

theorem pmScanCSparseMember (G : ℕ → Bool) (U : List (List ℕ))
    (hcert : ∀ i, pmScanCAllowed i → i < 98 → (BlueP411SparseU.slab i).filter G = U[i]!)
    (u : ℕ) (hul : 312209≤u) (huh : u≤401602) (hskip : ¬pmScanCNewSkip u) (hg : G u=true) :
    u ∈ U[(u-309000)/1000]! := by
  exact BlueP411SparseU.member_of_sparse G U pmScanCAllowed hcert u (by omega) (by omega)
    hg (pmScanCIndexAllowed _ hul huh hskip)


#print axioms pmScanCNewSkipSound
#print axioms pmScanCIndexAllowed
#print axioms pmScanCSparseMember
