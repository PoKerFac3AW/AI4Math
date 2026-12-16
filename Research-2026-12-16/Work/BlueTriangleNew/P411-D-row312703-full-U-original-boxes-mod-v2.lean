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


abbrev pmScanDNewSkip (u : ℕ) : Prop :=
  (374633≤u ∧ u≤380324) ∨ (381049≤u ∧ u≤400805)

set_option maxHeartbeats 400000 in
theorem pmScanDNewSkipSound (t u : ℕ) (htl : 312703≤t) (hth : t<313200)
    (hs : pmScanDNewSkip u) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  apply pmScanInner_of_NonStrictGate
  have hh : t≤313199 := by omega
  rcases hs with hs|hs
  · exact BlueP411Boxes.rejectBox (tl:=312703) (th:=313199) (ul:=374633) (uh:=380324) (kmin:=5) (kmax:=5)
      (by decide) (by decide) htl hh hs.1 hs.2 (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · by_cases h : u≤400011
    · exact BlueP411Boxes.rejectBox (tl:=312703) (th:=313199) (ul:=381049) (uh:=400011) (kmin:=4) (kmax:=4)
        (by decide) (by decide) htl hh hs.1 h (by decide +kernel) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact BlueP411Boxes.rejectBox (tl:=312703) (th:=313199) (ul:=400012) (uh:=400805) (kmin:=3) (kmax:=4)
        (by decide) (by decide) htl hh (by omega) hs.2 (by decide +kernel) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pmScanDAllowed (i : ℕ) : Prop :=
  (3 ≤ i ∧ i ≤ 65) ∨ i = 71 ∨ i = 72

theorem pmScanDIndexAllowed (u : ℕ) (hul : 312703≤u) (huh : u≤400805)
    (hn : ¬pmScanDNewSkip u) : pmScanDAllowed ((u-309000)/1000) := by
  unfold pmScanDAllowed
  change ¬((374633≤u ∧ u≤380324) ∨ (381049≤u ∧ u≤400805)) at hn
  omega

theorem pmScanDTIndexAllowed (t : ℕ) (htl : 312703≤t) (hth : t<313200) :
    pmScanDAllowed ((t-309000)/1000) := by
  unfold pmScanDAllowed
  omega

theorem pmScanDSparseMember (G : ℕ → Bool) (U : List (List ℕ))
    (hcert : ∀ i, pmScanDAllowed i → i < 98 → (BlueP411SparseU.slab i).filter G = U[i]!)
    (u : ℕ) (hul : 312703≤u) (huh : u≤400805) (hskip : ¬pmScanDNewSkip u) (hg : G u=true) :
    u ∈ U[(u-309000)/1000]! := by
  exact BlueP411SparseU.member_of_sparse G U pmScanDAllowed hcert u (by omega) (by omega)
    hg (pmScanDIndexAllowed _ hul huh hskip)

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


def pmScanUBlock0 : List ℕ := [309007,309013,309019,309059,309083,309109,309137,309157,309167,309193,309223,309259,309269,309277,309293,309313,309367,309403,309433,309437,309479,309493,309503,309523,309539,309559,309577,309599,309623,309629,309637,309677,309707,309713,309769,309797,309823,309853,309857,309899,309929,309937,309977]
def pmScanUBlock1 : List ℕ := [310019,310027,310043,310049,310117,310127,310169,310187,310223,310229,310237,310243,310273,310313,310333,310363,310379,310397,310433,310439,310447,310459,310463,310489,310547,310553,310559,310567,310627,310643,310663,310693,310697,310729,310733,310747,310789,310819,310823,310867,310883,310889,310987]
def pmScanUBlock2 : List ℕ := [311009,311027,311033,311099,311153,311173,311177,311183,311189,311197,311203,311237,311279,311293,311299,311303,311323,311329,311359,311407,311419,311447,311453,311533,311537,311539,311567,311569,311603,311609,311653,311659,311677,311687,311713,311737,311743,311747,311749,311803,311807,311827,311867,311869,311897,311957]
def pmScanUBlock3 : List ℕ := [312007,312023,312029,312043,312073,312083,312107,312197,312199,312203,312209,312217,312233,312253,312269,312283,312289,312343,312349,312353,312407,312413,312427,312469,312517,312527,312553,312563,312583,312589,312617,312619,312623,312643,312673,312679,312703,312709,312727,312737,312743,312757,312773,312779,312839,312857,312863,312899,312937,312967,312979,312989]
def pmScanUBlock4 : List ℕ := [313003,313009,313037,313087,313109,313127,313129,313133,313147,313163,313207,313219,313249,313267,313273,313289,313297,313333,313343,313373,313387,313399,313409,313477,313507,313543,313549,313553,313567,313583,313589,313597,313603,313619,313637,313639,313669,313679,313717,313739,313763,313777,313829,313849,313879,313883,313889,313897,313933,313949,313969,313987,313997]
def pmScanUBlock5 : List ℕ := [314003,314059,314107,314113,314117,314129,314137,314159,314173,314213,314219,314227,314233,314239,314243,314257,314263,314267,314299,314339,314359,314407,314423,314453,314467,314513,314527,314543,314549,314569,314597,314599,314603,314627,314719,314747,314779,314807,314813,314827,314879,314927,314933,314953,314957,314983,314989]
def pmScanUBlock6 : List ℕ := [315013,315037,315047,315059,315067,315083,315097,315103,315109,315179,315193,315199,315223,315247,315257,315269,315313,315349,315373,315377,315409,315437,315467,315493,315517,315527,315529,315559,315569,315593,315599,315613,315643,315677,315697,315703,315739,315779,315803,315829,315857,315893,315899,315937,315949,315977]
def pmScanUBlock7 : List ℕ := [316003,316033,316067,316073,316087,316097,316109,316133,316139,316153,316189,316193,316213,316223,316243,316259,316297,316339,316343,316363,316403,316423,316439,316453,316469,316493,316507,316567,316577,316633,316637,316649,316663,316697,316699,316703,316717,316753,316759,316769,316777,316783,316817,316819,316847,316853,316859,316879,316903,316907,316937,316957]
def pmScanUBlock8 : List ℕ := [317029,317047,317063,317077,317089,317123,317159,317179,317189,317197,317209,317257,317263,317267,317279,317323,317327,317333,317363,317399,317419,317453,317459,317483,317489,317503,317539,317557,317587,317593,317599,317617,317663,317693,317729,317743,317777,317783,317789,317797,317827,317839,317887,317903,317923,317957,317959,317963,317987]
def pmScanUBlock9 : List ℕ := [318007,318023,318077,318103,318107,318173,318203,318209,318229,318233,318247,318259,318287,318289,318299,318313,318323,318337,318377,318407,318419,318443,318457,318467,318503,318523,318559,318569,318589,318629,318653,318677,318679,318713,318737,318743,318749,318817,318833,318863,318883,318889,318917,318919,318979]
def pmScanUBlock10 : List ℕ := [319027,319037,319049,319057,319069,319093,319097,319127,319129,319133,319147,319169,319183,319223,319259,319279,319289,319339,319343,319357,319387,319399,319427,319433,319469,319477,319483,319489,319499,319519,319547,319567,319577,319589,319639,319673,319679,319687,319699,319727,319729,319757,319763,319819,319849,319883,319897,319919,319927,319937,319967,319973,319993]
def pmScanUBlock11 : List ℕ := [320009,320039,320053,320057,320063,320107,320113,320119,320143,320149,320179,320213,320219,320239,320267,320269,320303,320317,320329,320339,320387,320389,320417,320449,320477,320483,320513,320533,320539,320563,320609,320627,320647,320659,320669,320687,320693,320759,320767,320833,320843,320899,320927,320953]
def pmScanUBlock12 : List ℕ := [321017,321037,321047,321053,321073,321109,321143,321163,321169,321187,321193,321199,321227,321239,321247,321289,321313,321319,321323,321359,321367,321397,321403,321443,321449,321467,321509,321547,321569,321577,321593,321617,321619,321647,321709,321733,321743,321757,321779,321799,321817,321823,321829,321947,321949,321983]
def pmScanUBlock13 : List ℕ := [322009,322013,322037,322039,322067,322073,322079,322093,322097,322109,322139,322193,322213,322229,322237,322243,322247,322249,322319,322327,322339,322349,322397,322403,322409,322417,322429,322433,322459,322513,322523,322537,322549,322559,322573,322583,322607,322613,322627,322633,322649,322669,322709,322727,322747,322769,322783,322807,322849,322859,322877,322919,322963,322969,322997,322999]
def pmScanUBlock14 : List ℕ := [323003,323027,323053,323077,323083,323087,323123,323137,323207,323243,323249,323273,323333,323339,323369,323377,323383,323413,323419,323467,323473,323507,323509,323537,323549,323567,323579,323599,323623,323647,323699,323707,323717,323759,323767,323789,323797,323803,323819,323837,323879,323903,323923,323927,323957,323987]
def pmScanUBlock15 : List ℕ := [324053,324067,324089,324097,324113,324119,324179,324209,324217,324223,324239,324293,324299,324319,324329,324397,324403,324419,324427,324439,324449,324469,324473,324497,324503,324517,324523,324529,324557,324587,324589,324593,324617,324637,324673,324697,324707,324733,324743,324757,324763,324799,324809,324839,324847,324869,324889,324893,324949,324953,324977,324979]
def pmScanUBlock16 : List ℕ := [325019,325027,325043,325063,325079,325093,325133,325153,325163,325187,325189,325217,325219,325229,325307,325309,325343,325349,325439,325447,325463,325477,325513,325517,325537,325597,325607,325643,325667,325673,325693,325709,325723,325729,325747,325769,325777,325783,325807,325813,325849,325877,325883,325889,325939,325943,325957,325987,325993,325999]
def pmScanUBlock17 : List ℕ := [326023,326057,326063,326083,326087,326099,326113,326143,326147,326149,326153,326189,326203,326219,326309,326323,326353,326437,326449,326479,326497,326503,326539,326549,326567,326597,326609,326617,326633,326657,326659,326687,326693,326707,326737,326773,326779,326863,326867,326869,326903,326923,326939,326947,326983,326993]
def pmScanUBlock18 : List ℕ := [327017,327023,327059,327079,327127,327133,327163,327179,327193,327203,327247,327263,327277,327289,327317,327319,327337,327343,327347,327407,327409,327443,327463,327469,327473,327479,327493,327499,327529,327553,327557,327583,327619,327647,327667,327689,327707,327737,327739,327757,327779,327799,327809,327823,327827,327829,327869,327889,327917,327953,327967,327983]
def pmScanUBlock19 : List ℕ := [328037,328067,328093,328103,328109,328127,328129,328177,328213,328243,328249,328277,328283,328303,328327,328333,328373,328379,328397,328429,328439,328513,328519,328543,328579,328589,328619,328633,328639,328667,328687,328753,328787,328789,328813,328829,328837,328849,328883,328897,328919]
def pmScanUBlock20 : List ℕ := [329009,329027,329053,329059,329083,329089,329123,329143,329167,329177,329207,329209,329233,329243,329257,329269,329293,329297,329299,329317,329333,329347,329387,329419,329473,329489,329503,329557,329587,329627,329629,329639,329657,329663,329677,329683,329717,329723,329773,329779,329789,329803,329863,329867,329873,329899,329947,329957,329969,329977,329993,329999]
def pmScanUBlock21 : List ℕ := [330017,330019,330047,330053,330067,330097,330103,330133,330139,330167,330199,330203,330217,330227,330229,330287,330313,330329,330347,330383,330389,330409,330413,330427,330433,330439,330469,330509,330557,330563,330587,330607,330623,330643,330679,330683,330689,330697,330703,330719,330749,330767,330787,330823,330839,330853,330857,330859,330887,330899,330907,330917,330943,330983,330997]
def pmScanUBlock22 : List ℕ := [331013,331027,331043,331063,331099,331127,331147,331153,331159,331183,331207,331217,331249,331259,331277,331307,331319,331333,331337,331349,331369,331399,331489,331519,331523,331537,331543,331547,331553,331579,331589,331603,331609,331613,331663,331693,331697,331739,331753,331769,331777,331819,331883,331889,331897,331907,331909,331937,331943,331957,331967,331973,331999]
def pmScanUBlock23 : List ℕ := [332009,332069,332099,332117,332147,332159,332183,332203,332219,332273,332287,332303,332309,332317,332393,332399,332447,332467,332477,332489,332509,332513,332567,332569,332573,332617,332623,332687,332699,332729,332743,332749,332803,332873,332887,332903,332933,332947,332987,332989,332993]
def pmScanUBlock24 : List ℕ := [333023,333029,333049,333097,333107,333139,333197,333209,333227,333233,333253,333269,333283,333287,333323,333337,333349,333367,333419,333427,333433,333449,333457,333479,333493,333497,333503,333517,333533,333539,333563,333589,333623,333647,333673,333679,333713,333737,333757,333769,333779,333787,333793,333857,333923,333959,333973,333989,333997]
def pmScanUBlock25 : List ℕ := [334043,334049,334057,334093,334099,334127,334133,334157,334177,334183,334189,334199,334247,334289,334297,334319,334379,334387,334393,334403,334423,334427,334429,334487,334493,334507,334513,334547,334549,334603,334619,334637,334667,334693,334717,334753,334759,334787,334793,334843,334877,334889,334897,334963,334973,334987]
def pmScanUBlock26 : List ℕ := [335009,335029,335033,335047,335057,335089,335107,335113,335117,335123,335149,335173,335207,335213,335249,335299,335323,335347,335383,335417,335429,335449,335453,335459,335473,335477,335507,335519,335527,335557,335579,335633,335653,335663,335669,335689,335719,335729,335743,335747,335807,335809,335843,335857,335879,335893,335897,335953,335957,335999]
def pmScanUBlock27 : List ℕ := [336059,336079,336103,336143,336157,336163,336199,336223,336227,336247,336263,336307,336317,336353,336373,336397,336403,336419,336437,336499,336503,336527,336529,336563,336577,336587,336593,336599,336613,336643,336649,336653,336667,336683,336689,336703,336727,336767,336769,336773,336793,336803,336823,336829,336857,336863,336887,336899,336929,336977,336983,336989]
def pmScanUBlock28 : List ℕ := [337013,337039,337049,337069,337097,337153,337189,337213,337217,337223,337277,337279,337283,337313,337327,337339,337343,337349,337369,337397,337427,337453,337487,337489,337517,337529,337537,337543,337607,337609,337627,337633,337669,337697,337759,337817,337837,337853,337859,337867,337873,337903,337907,337949,337957,337969,337973,337999]
def pmScanUBlock29 : List ℕ := [338027,338119,338137,338153,338159,338167,338183,338197,338203,338207,338237,338263,338267,338279,338287,338293,338309,338323,338347,338369,338383,338389,338407,338413,338449,338473,338497,338543,338567,338573,338579,338609,338659,338669,338683,338687,338707,338747,338753,338777,338803,338839,338867,338893,338909,338959,338993,338999]
def pmScanUBlock30 : List ℕ := [339023,339049,339103,339107,339127,339139,339173,339187,339223,339239,339247,339257,339289,339307,339323,339373,339413,339433,339467,339517,339527,339539,339583,339589,339617,339637,339649,339653,339659,339673,339679,339707,339727,339749,339769,339799,339817,339827,339839,339863,339887,339943,339959]
def pmScanUBlock31 : List ℕ := [340007,340027,340037,340049,340057,340063,340073,340079,340127,340129,340169,340183,340237,340267,340283,340297,340337,340339,340387,340393,340409,340429,340447,340477,340519,340559,340573,340577,340583,340619,340633,340643,340657,340687,340693,340709,340723,340757,340777,340787,340793,340819,340849,340877,340889,340897,340903,340909,340913,340927,340933,340937,340939,340979]
def pmScanUBlock32 : List ℕ := [341017,341057,341059,341063,341087,341123,341179,341203,341219,341227,341233,341269,341273,341287,341303,341323,341333,341339,341347,341357,341423,341443,341459,341477,341507,341543,341557,341569,341597,341603,341617,341623,341647,341687,341729,341743,341749,341773,341777,341813,341827,341863,341879,341927,341947,341953,341959,341963,341983]
def pmScanUBlock33 : List ℕ := [342037,342047,342059,342073,342107,342143,342179,342187,342197,342233,342239,342257,342283,342299,342319,342337,342347,342359,342373,342379,342389,342449,342467,342527,342569,342593,342599,342607,342647,342653,342659,342673,342697,342733,342757,342799,342803,342863,342869,342899,342929,342949,342989]
def pmScanUBlock34 : List ℕ := [343019,343037,343073,343087,343153,343163,343177,343193,343199,343219,343237,343243,343289,343303,343307,343313,343327,343333,343373,343423,343433,343489,343517,343529,343543,343559,343579,343627,343639,343649,343667,343709,343727,343769,343787,343817,343823,343829,343913,343933,343943,343963,343997]
def pmScanUBlock35 : List ℕ := [344017,344039,344053,344083,344117,344153,344167,344173,344189,344207,344209,344213,344237,344243,344257,344263,344269,344273,344293,344327,344347,344353,344363,344417,344423,344453,344479,344483,344497,344543,344567,344587,344599,344629,344683,344719,344749,344753,344759,344797,344819,344843,344857,344873,344887,344893,344909,344917,344957,344959,344963,344969,344987]
def pmScanUBlock36 : List ℕ := [345019,345047,345067,345089,345109,345133,345139,345193,345229,345259,345263,345307,345329,345379,345413,345463,345473,345487,345517,345533,345547,345599,345607,345637,345643,345659,345673,345679,345707,345727,345733,345739,345749,345757,345769,345817,345823,345853,345869,345887,345889,345907,345923,345937,345953,345979]
def pmScanUBlock37 : List ℕ := [346013,346043,346079,346097,346117,346133,346139,346147,346169,346187,346217,346223,346259,346303,346309,346337,346349,346369,346373,346393,346397,346399,346429,346433,346439,346447,346453,346547,346553,346559,346589,346607,346639,346649,346657,346667,346699,346763,346793,346849,346867,346873,346877,346903,346933,346939,346943]
def pmScanUBlock38 : List ℕ := [347003,347057,347059,347063,347069,347099,347129,347143,347167,347177,347183,347197,347227,347233,347239,347287,347297,347317,347329,347359,347437,347443,347489,347513,347519,347533,347539,347563,347587,347609,347629,347707,347717,347729,347759,347773,347779,347813,347849,347899,347933,347959,347969,347983,347987,347989,347993]
def pmScanUBlock39 : List ℕ := [348017,348043,348053,348077,348149,348163,348217,348239,348247,348253,348259,348269,348287,348323,348353,348367,348389,348407,348437,348443,348457,348463,348487,348527,348547,348553,348563,348583,348617,348637,348709,348739,348757,348779,348827,348833,348883,348889,348917,348919,348949,348989]
def pmScanUBlock40 : List ℕ := [349039,349043,349079,349093,349099,349109,349177,349183,349187,349199,349303,349313,349337,349369,349373,349379,349387,349397,349403,349409,349423,349477,349493,349499,349507,349519,349529,349579,349589,349603,349663,349667,349697,349709,349717,349729,349753,349759,349787,349793,349813,349829,349837,349849,349907,349913,349919,349927,349933,349939,349949,349963,349967]
def pmScanUBlock41 : List ℕ := [350003,350033,350039,350087,350089,350093,350107,350137,350159,350179,350213,350219,350237,350249,350257,350293,350347,350377,350423,350429,350437,350443,350447,350453,350459,350503,350549,350563,350587,350593,350629,350657,350663,350677,350699,350719,350737,350747,350767,350783,350789,350803,350809,350843,350887,350899,350947,350963,350989]
def pmScanUBlock42 : List ℕ := [351047,351053,351059,351077,351097,351133,351157,351179,351217,351223,351229,351257,351259,351269,351287,351293,351343,351347,351383,351397,351413,351437,351469,351479,351497,351503,351517,351529,351563,351587,351599,351643,351707,351727,351733,351749,351763,351773,351803,351829,351847,351859,351887,351913,351929,351959]
def pmScanUBlock43 : List ℕ := [352007,352043,352049,352057,352069,352097,352109,352123,352133,352193,352217,352229,352237,352249,352267,352273,352309,352327,352333,352349,352357,352369,352399,352403,352459,352483,352489,352523,352543,352579,352589,352607,352637,352739,352753,352757,352813,352817,352819,352837,352853,352867,352883,352909,352939,352949,352973]
def pmScanUBlock44 : List ℕ := [353047,353057,353069,353099,353117,353147,353149,353173,353237,353293,353317,353329,353359,353429,353443,353453,353489,353527,353567,353603,353629,353653,353657,353677,353687,353699,353737,353747,353777,353783,353797,353807,353813,353819,353833,353867,353897,353917,353929,353939]
def pmScanUBlock45 : List ℕ := [354007,354023,354037,354043,354073,354097,354139,354143,354149,354163,354169,354209,354247,354253,354259,354307,354317,354323,354329,354337,354353,354373,354377,354443,354463,354469,354479,354533,354539,354553,354587,354619,354643,354647,354667,354689,354703,354727,354737,354743,354763,354779,354799,354829,354833,354839,354847,354869,354877,354883,354953,354973,354983,354997]
def pmScanUBlock46 : List ℕ := [355007,355009,355037,355039,355049,355057,355063,355073,355087,355093,355099,355109,355193,355297,355339,355343,355379,355417,355427,355457,355463,355483,355499,355507,355513,355519,355529,355549,355609,355633,355669,355679,355697,355717,355723,355753,355763,355777,355799,355819,355847,355913,355933,355939,355967,355969]
def pmScanUBlock47 : List ℕ := [356023,356039,356093,356113,356123,356129,356137,356143,356173,356197,356219,356243,356263,356299,356327,356333,356387,356443,356449,356453,356467,356479,356509,356549,356563,356579,356647,356663,356737,356803,356869,356887,356893,356927,356929,356933,356947,356969,356989,356999]
def pmScanUBlock48 : List ℕ := [357047,357073,357079,357083,357103,357107,357109,357139,357179,357229,357263,357283,357293,357319,357349,357353,357359,357377,357389,357437,357473,357503,357509,357517,357559,357563,357583,357587,357593,357613,357619,357649,357653,357667,357677,357683,357689,357703,357727,357733,357737,357739,357767,357779,357787,357793,357809,357817,357823,357829,357839,357859,357913,357977,357983,357989,357997]
def pmScanUBlock49 : List ℕ := [358069,358073,358103,358109,358153,358157,358159,358213,358223,358229,358243,358273,358277,358279,358297,358313,358327,358349,358417,358427,358447,358459,358483,358487,358573,358607,358613,358637,358669,358697,358703,358727,358733,358747,358769,358783,358829,358847,358859,358867,358879,358903,358907,358909,358973,358979,358987,358993,358999]
def pmScanUBlock50 : List ℕ := [359027,359063,359069,359137,359147,359153,359167,359207,359209,359243,359263,359267,359279,359299,359323,359327,359357,359377,359389,359407,359417,359449,359477,359483,359509,359539,359587,359599,359657,359663,359713,359719,359747,359753,359767,359783,359837,359869,359897,359929,359987]
def pmScanUBlock51 : List ℕ := [360007,360023,360037,360049,360089,360163,360167,360169,360187,360197,360223,360229,360257,360287,360289,360293,360317,360323,360337,360407,360439,360457,360497,360509,360589,360593,360637,360649,360653,360749,360769,360779,360803,360817,360827,360853,360863,360869,360947,360953,360959,360979,360989]
def pmScanUBlock52 : List ℕ := [361003,361013,361069,361093,361183,361213,361217,361219,361223,361237,361279,361337,361349,361357,361363,361373,361409,361433,361447,361463,361469,361499,361507,361549,361577,361637,361643,361679,361687,361723,361727,361763,361769,361793,361799,361807,361843,361877,361903,361909,361919,361927,361967,361973,361979,361993]
def pmScanUBlock53 : List ℕ := [362003,362053,362059,362093,362099,362107,362137,362143,362147,362177,362203,362213,362233,362303,362309,362333,362339,362347,362353,362357,362393,362407,362429,362443,362449,362459,362473,362569,362599,362633,362693,362707,362717,362723,362743,362753,362759,362863,362903,362927,362953,362969,362977,362983,362987]
def pmScanUBlock54 : List ℕ := [363017,363019,363037,363043,363047,363059,363067,363149,363157,363173,363179,363199,363257,363269,363277,363313,363317,363359,363367,363373,363379,363397,363403,363437,363439,363463,363523,363529,363533,363557,363569,363577,363589,363619,363659,363677,363683,363719,363757,363767,363773,363799,363809,363829,363887,363947,363949,363967,363977,363989]
def pmScanUBlock55 : List ℕ := [364027,364069,364073,364079,364103,364129,364187,364193,364213,364223,364289,364313,364333,364349,364373,364417,364423,364433,364447,364459,364499,364513,364523,364537,364543,364583,364607,364627,364643,364657,364669,364699,364717,364739,364753,364759,364829,364853,364873,364879,364909,364919,364937,364943,364979,364993,364997]
def pmScanUBlock56 : List ℕ := [365003,365017,365039,365063,365069,365089,365119,365129,365137,365147,365159,365173,365179,365213,365249,365257,365293,365297,365327,365333,365357,365369,365377,365419,365423,365467,365473,365479,365489,365507,365509,365537,365557,365567,365587,365627,365669,365683,365689,365699,365747,365749,365759,365773,365797,365809,365837,365839,365903,365929,365969,365983]
def pmScanUBlock57 : List ℕ := [366013,366019,366029,366053,366077,366097,366103,366127,366133,366139,366167,366169,366173,366193,366217,366239,366259,366277,366287,366293,366307,366313,366329,366343,366347,366383,366397,366419,366433,366439,366463,366467,366497,366517,366547,366593,366599,366607,366677,366683,366697,366713,366727,366733,366853,366859,366869,366889,366907,366917,366923,366953,366973]
def pmScanUBlock58 : List ℕ := [367007,367019,367027,367033,367049,367069,367097,367127,367139,367163,367219,367229,367243,367259,367273,367307,367309,367313,367357,367369,367397,367427,367453,367457,367469,367519,367547,367573,367597,367603,367637,367649,367663,367673,367687,367699,367733,367777,367789,367819,367849,367853,367867,367883,367889,367909,367957]
def pmScanUBlock59 : List ℕ := [368029,368059,368083,368099,368107,368129,368149,368153,368189,368197,368227,368233,368273,368279,368287,368293,368323,368359,368363,368399,368443,368507,368513,368539,368597,368609,368633,368647,368653,368689,368717,368729,368737,368773,368783,368833,368857,368899,368939,368947]
def pmScanUBlock60 : List ℕ := [369007,369023,369029,369067,369077,369079,369119,369133,369137,369143,369169,369197,369247,369253,369263,369269,369283,369319,369353,369407,369469,369487,369539,369553,369637,369647,369659,369673,369703,369709,369739,369793,369827,369829,369833,369877,369893,369913,369917,369947,369959,369983,369997]
def pmScanUBlock61 : List ℕ := [370003,370009,370033,370057,370067,370103,370159,370169,370193,370199,370207,370213,370247,370373,370387,370423,370439,370463,370477,370493,370529,370537,370547,370597,370603,370613,370619,370663,370673,370687,370723,370759,370793,370813,370837,370873,370879,370883,370897,370919,370949]
def pmScanUBlock62 : List ℕ := [371027,371069,371083,371087,371143,371153,371177,371179,371213,371227,371233,371237,371249,371257,371299,371303,371339,371353,371359,371383,371387,371389,371417,371447,371453,371479,371509,371513,371549,371573,371587,371627,371633,371639,371663,371669,371699,371719,371737,371779,371797,371837,371843,371857,371873,371927,371929,371957]
def pmScanUBlock63 : List ℕ := [372013,372049,372059,372067,372137,372167,372173,372179,372223,372263,372269,372277,372293,372299,372313,372353,372367,372377,372397,372409,372413,372473,372497,372523,372539,372607,372613,372629,372637,372677,372689,372707,372719,372733,372763,372769,372773,372797,372803,372809,372817,372829,372833,372839,372847,372859,372917,372943,372973,372979]
def pmScanUBlock64 : List ℕ := [373007,373019,373049,373063,373127,373187,373193,373207,373229,373273,373327,373343,373349,373357,373363,373379,373393,373447,373453,373459,373463,373487,373489,373517,373567,373613,373649,373657,373669,373693,373753,373757,373777,373783,373823,373837,373859,373903,373909,373937,373943,373963,373987,373999]
def pmScanUBlock65 : List ℕ := [374009,374029,374047,374063,374069,374083,374089,374093,374117,374149,374159,374173,374177,374189,374203,374239,374287,374299,374317,374359,374399,374443,374447,374483,374537,374587,374603,374639,374653,374677,374687,374713,374719,374729,374783,374789,374797,374807,374819,374839,374849,374887,374903,374909,374929,374939,374953,374987,374989,374993]
def pmScanUBlock66 : List ℕ := [375017,375029,375043,375049,375059,375083,375097,375113,375119,375127,375149,375157,375163,375169,375203,375209,375223,375227,375233,375247,375253,375259,375283,375359,375367,375373,375407,375413,375443,375449,375457,375527,375533,375553,375559,375563,375569,375623,375643,375647,375667,375673,375703,375707,375709,375743,375757,375779,375787,375799,375833,375857,375899,375923,375967,375979,375983,375997]
def pmScanUBlock67 : List ℕ := [376003,376009,376039,376049,376063,376099,376127,376133,376147,376183,376199,376283,376297,376373,376393,376399,376463,376469,376477,376483,376529,376547,376577,376583,376589,376603,376609,376627,376633,376639,376679,376687,376709,376729,376757,376759,376787,376793,376807,376819,376823,376837,376847,376889,376897,376927,376933,376949,376963,376969]
def pmScanUBlock68 : List ℕ := [377059,377099,377123,377129,377137,377173,377183,377197,377219,377257,377263,377297,377339,377347,377353,377369,377387,377393,377459,377477,377513,377527,377537,377543,377557,377563,377593,377599,377617,377633,377653,377687,377717,377737,377779,377789,377809,377827,377843,377873,377887,377963,377999]
def pmScanUBlock69 : List ℕ := [378019,378023,378083,378089,378137,378149,378163,378167,378179,378193,378223,378229,378269,378277,378283,378317,378353,378439,378467,378493,378503,378509,378523,378559,378569,378583,378593,378619,378629,378667,378683,378713,378739,378779,378793,378809,378817,378823,378893,378919,378929,378949,378977,378997]
def pmScanUBlock70 : List ℕ := [379007,379013,379033,379039,379073,379087,379097,379123,379133,379147,379157,379187,379189,379199,379207,379273,379277,379283,379307,379319,379333,379343,379369,379397,379417,379433,379439,379459,379549,379573,379579,379607,379633,379649,379663,379679,379693,379699,379703,379727,379777,379787,379817,379837,379853,379859,379889,379903,379909,379913,379927,379963,379979,379993,379997,379999]
def pmScanUBlock71 : List ℕ := [380047,380117,380147,380179,380189,380197,380203,380207,380267,380299,380309,380327,380329,380333,380363,380377,380383,380417,380447,380453,380459,380483,380503,380533,380557,380623,380629,380707,380713,380729,380753,380777,380797,380803,380819,380837,380839,380867,380869,380909,380917,380929,380957,380977]
def pmScanUBlock72 : List ℕ := [381019,381037,381047,381077,381097,381103,381167,381169,381209,381223,381233,381239,381253,381287,381289,381343,381373,381377,381383,381413,381419,381439,381443,381467,381509,381523,381527,381533,381559,381569,381607,381629,381637,381659,381673,381707,381713,381737,381749,381757,381793,381817,381853,381859,381917,381937,381943]
def pmScanUBlock73 : List ℕ := [382003,382037,382069,382073,382087,382163,382189,382253,382267,382303,382357,382363,382373,382427,382429,382457,382463,382493,382519,382549,382553,382567,382583,382589,382643,382693,382703,382709,382727,382763,382769,382777,382807,382813,382843,382847,382867,382883,382919,382933,382939,382979]
def pmScanUBlock74 : List ℕ := [383023,383029,383077,383107,383113,383143,383147,383179,383219,383267,383297,383303,383347,383393,383399,383417,383429,383459,383483,383519,383527,383533,383549,383557,383609,383623,383627,383633,383659,383683,383693,383723,383729,383753,383759,383767,383777,383807,383813,383833,383837,383869,383917,383963,383969,383983]
def pmScanUBlock75 : List ℕ := [384017,384029,384067,384079,384089,384107,384113,384143,384157,384173,384187,384193,384227,384247,384253,384257,384277,384289,384299,384317,384359,384367,384383,384403,384407,384437,384473,384479,384487,384509,384533,384547,384577,384589,384599,384619,384673,384697,384719,384733,384737,384757,384773,384779,384817,384827,384907,384913,384919]
def pmScanUBlock76 : List ℕ := [385013,385027,385039,385069,385079,385087,385109,385129,385139,385153,385159,385193,385199,385223,385249,385279,385289,385327,385397,385403,385417,385433,385493,385537,385559,385573,385579,385597,385607,385639,385657,385663,385709,385739,385783,385793,385817,385843,385859,385877,385907,385927,385943,385997]
def pmScanUBlock77 : List ℕ := [386017,386039,386047,386083,386117,386119,386129,386143,386153,386159,386173,386227,386237,386249,386263,386279,386297,386299,386329,386333,386339,386363,386369,386383,386413,386437,386489,386537,386543,386549,386587,386609,386629,386647,386677,386689,386693,386713,386719,386747,386777,386809,386839,386887,386927,386963,386977,386987,386993]
def pmScanUBlock78 : List ℕ := [387007,387047,387077,387083,387089,387109,387137,387173,387187,387197,387203,387253,387263,387307,387313,387329,387397,387403,387433,387449,387463,387503,387509,387529,387587,387623,387659,387677,387679,387683,387707,387727,387743,387749,387763,387799,387839,387853,387917,387953,387967,387973,387977]
def pmScanUBlock79 : List ℕ := [388009,388099,388117,388133,388159,388163,388169,388177,388183,388187,388237,388253,388259,388273,388313,388363,388369,388373,388477,388483,388489,388499,388519,388567,388573,388657,388673,388693,388699,388727,388757,388777,388789,388793,388813,388859,388897,388903,388933,388937]
def pmScanUBlock80 : List ℕ := [389003,389023,389027,389029,389057,389083,389099,389149,389189,389219,389227,389269,389273,389287,389297,389303,389357,389399,389437,389447,389479,389483,389507,389513,389527,389533,389539,389563,389567,389569,389629,389659,389687,389699,389713,389723,389743,389749,389773,389783,389797,389819,389839,389849,389867,389897,389903,389923,389927,389947,389953,389989]
def pmScanUBlock81 : List ℕ := [390043,390067,390077,390107,390109,390113,390119,390157,390193,390199,390263,390289,390323,390343,390347,390353,390359,390367,390373,390389,390407,390413,390437,390449,390463,390479,390487,390493,390527,390539,390553,390653,390673,390703,390707,390737,390739,390743,390763,390809,390829,390877,390883,390889,390893,390953,390959,390967,390989]
def pmScanUBlock82 : List ℕ := [391009,391019,391057,391067,391073,391103,391117,391159,391163,391177,391199,391219,391247,391249,391283,391337,391367,391373,391379,391393,391397,391403,391453,391487,391519,391537,391579,391613,391619,391627,391639,391717,391733,391739,391753,391789,391817,391823,391873,391879,391907,391939,391967,391999]
def pmScanUBlock83 : List ℕ := [392033,392059,392069,392087,392143,392149,392153,392159,392177,392209,392213,392233,392263,392269,392279,392297,392299,392333,392339,392347,392363,392383,392389,392437,392443,392467,392473,392489,392503,392543,392549,392569,392593,392599,392629,392647,392663,392669,392699,392723,392737,392759,392767,392803,392807,392809,392837,392849,392857,392879,392893,392923,392927,392929,392957,392963,392969,392983]
def pmScanUBlock84 : List ℕ := [393007,393013,393017,393059,393073,393077,393083,393097,393103,393109,393137,393143,393157,393187,393203,393209,393257,393287,393299,393377,393383,393403,393413,393473,393479,393487,393517,393539,393557,393577,393587,393593,393629,393637,393649,393677,393683,393697,393713,393727,393739,393749,393797,393847,393853,393857,393859,393929,393997]
def pmScanUBlock85 : List ℕ := [394007,394019,394039,394049,394063,394099,394123,394153,394169,394187,394223,394249,394259,394319,394327,394357,394363,394369,394393,394453,394489,394523,394529,394579,394637,394673,394699,394727,394729,394733,394739,394747,394813,394817,394819,394837,394879,394897,394943,394963,394967,394987,394993]
def pmScanUBlock86 : List ℕ := [395023,395027,395047,395069,395089,395093,395107,395113,395119,395147,395159,395173,395189,395243,395273,395287,395293,395303,395323,395377,395407,395429,395443,395449,395453,395509,395513,395533,395537,395597,395657,395677,395687,395719,395737,395749,395803,395849,395873,395887,395897,395909,395953,395959]
def pmScanUBlock87 : List ℕ := [396029,396043,396079,396107,396119,396157,396199,396203,396217,396239,396247,396259,396269,396293,396323,396349,396353,396373,396377,396379,396413,396427,396437,396443,396449,396479,396527,396533,396547,396563,396577,396619,396623,396629,396637,396647,396667,396679,396703,396709,396713,396833,396883,396919,396947,396953,396983,396997]
def pmScanUBlock88 : List ℕ := [397037,397057,397063,397073,397093,397099,397127,397183,397217,397253,397259,397283,397289,397297,397303,397337,397357,397373,397379,397427,397429,397459,397469,397493,397519,397543,397547,397549,397567,397589,397597,397633,397673,397687,397697,397723,397729,397753,397757,397759,397763,397799,397807,397829,397849,397897,397907,397939,397963]
def pmScanUBlock89 : List ℕ := [398023,398029,398033,398039,398053,398059,398087,398113,398117,398129,398143,398149,398207,398213,398219,398227,398249,398267,398303,398323,398339,398347,398353,398369,398393,398407,398423,398459,398467,398473,398477,398509,398543,398549,398557,398569,398627,398669,398683,398729,398759,398813,398857,398863,398887,398933,398969,398977,398989]
def pmScanUBlock90 : List ℕ := [399023,399059,399067,399079,399097,399107,399137,399149,399163,399173,399227,399263,399277,399283,399353,399389,399403,399409,399433,399439,399473,399493,399499,399523,399557,399577,399583,399587,399613,399643,399647,399667,399677,399689,399719,399727,399739,399769,399787,399793,399853,399887,399899,399913,399937,399979,399983,399989]
def pmScanUBlock91 : List ℕ := [400033,400067,400069,400087,400109,400123,400157,400187,400199,400207,400217,400237,400243,400249,400277,400297,400307,400313,400339,400409,400417,400523,400559,400579,400607,400619,400643,400657,400679,400703,400739,400753,400759,400823,400837,400853,400903,400927,400943,400949,400963,400997]
def pmScanUBlock92 : List ℕ := [401029,401039,401053,401057,401069,401077,401113,401119,401173,401179,401209,401237,401243,401279,401287,401309,401329,401347,401393,401407,401417,401473,401477,401519,401537,401539,401567,401587,401593,401627,401629,401669,401707,401743,401809,401813,401827,401839,401867,401887,401903,401909,401917,401939,401953,401957,401959,401987,401993]
def pmScanUBlock93 : List ℕ := [402023,402029,402037,402049,402089,402107,402133,402139,402197,402223,402239,402253,402299,402307,402313,402329,402343,402359,402379,402383,402419,402443,402503,402517,402527,402559,402583,402587,402593,402757,402763,402769,402797,402803,402817,402847,402859,402863,402869,402923,402943,402947]
def pmScanUBlock94 : List ℕ := [403003,403037,403043,403049,403057,403063,403097,403133,403163,403219,403253,403267,403289,403309,403339,403363,403387,403433,403483,403499,403547,403549,403553,403567,403577,403603,403679,403687,403703,403717,403729,403757,403783,403787,403829,403849,403867,403877,403889,403933,403969,403979,403993]
def pmScanUBlock95 : List ℕ := [404009,404017,404029,404099,404113,404119,404123,404177,404197,404213,404249,404267,404269,404273,404309,404323,404357,404387,404389,404399,404423,404429,404449,404483,404497,404507,404513,404527,404533,404539,404557,404597,404693,404773,404779,404819,404827,404837,404843,404849,404959,404969,404977,404983]
def pmScanUBlock96 : List ℕ := [405029,405037,405047,405073,405089,405143,405157,405179,405199,405227,405239,405247,405253,405269,405277,405323,405347,405407,405437,405439,405473,405487,405499,405527,405529,405577,405599,405607,405659,405667,405677,405683,405689,405703,405709,405719,405767,405799,405827,405829,405857,405863,405869,405893,405947,405949,405967,405989,405997]
def pmScanUBlock97 : List ℕ := [406013,406027,406037,406067,406073,406093,406117,406123,406177,406207,406247,406313,406327,406339,406349,406397,406403,406423,406447,406499,406507,406513,406517,406559,406573,406577,406579,406583,406633,406649,406697,406699,406717,406739,406789,406807,406817,406837,406859,406873]

def pmScanUBlocks : List (List ℕ) := [pmScanUBlock0,pmScanUBlock1,pmScanUBlock2,pmScanUBlock3,pmScanUBlock4,pmScanUBlock5,pmScanUBlock6,pmScanUBlock7,pmScanUBlock8,pmScanUBlock9,pmScanUBlock10,pmScanUBlock11,pmScanUBlock12,pmScanUBlock13,pmScanUBlock14,pmScanUBlock15,pmScanUBlock16,pmScanUBlock17,pmScanUBlock18,pmScanUBlock19,pmScanUBlock20,pmScanUBlock21,pmScanUBlock22,pmScanUBlock23,pmScanUBlock24,pmScanUBlock25,pmScanUBlock26,pmScanUBlock27,pmScanUBlock28,pmScanUBlock29,pmScanUBlock30,pmScanUBlock31,pmScanUBlock32,pmScanUBlock33,pmScanUBlock34,pmScanUBlock35,pmScanUBlock36,pmScanUBlock37,pmScanUBlock38,pmScanUBlock39,pmScanUBlock40,pmScanUBlock41,pmScanUBlock42,pmScanUBlock43,pmScanUBlock44,pmScanUBlock45,pmScanUBlock46,pmScanUBlock47,pmScanUBlock48,pmScanUBlock49,pmScanUBlock50,pmScanUBlock51,pmScanUBlock52,pmScanUBlock53,pmScanUBlock54,pmScanUBlock55,pmScanUBlock56,pmScanUBlock57,pmScanUBlock58,pmScanUBlock59,pmScanUBlock60,pmScanUBlock61,pmScanUBlock62,pmScanUBlock63,pmScanUBlock64,pmScanUBlock65,pmScanUBlock66,pmScanUBlock67,pmScanUBlock68,pmScanUBlock69,pmScanUBlock70,pmScanUBlock71,pmScanUBlock72,pmScanUBlock73,pmScanUBlock74,pmScanUBlock75,pmScanUBlock76,pmScanUBlock77,pmScanUBlock78,pmScanUBlock79,pmScanUBlock80,pmScanUBlock81,pmScanUBlock82,pmScanUBlock83,pmScanUBlock84,pmScanUBlock85,pmScanUBlock86,pmScanUBlock87,pmScanUBlock88,pmScanUBlock89,pmScanUBlock90,pmScanUBlock91,pmScanUBlock92,pmScanUBlock93,pmScanUBlock94,pmScanUBlock95,pmScanUBlock96,pmScanUBlock97]
def pmScanUKeys : List ℕ := pmScanUBlocks.flatten

def pmScanUBlockStart (i : ℕ) : ℕ := 309000+1000*i
def pmScanUBlockLen (i : ℕ) : ℕ := min 1000 (406904-pmScanUBlockStart i)
def pmScanUBlockValid (i : ℕ) : Prop :=
    (List.range' (pmScanUBlockStart i) (pmScanUBlockLen i)).filter pmScanGcdGate = pmScanUBlocks[i]!



set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof0 : pmScanUBlockValid 0 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof1 : pmScanUBlockValid 1 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof2 : pmScanUBlockValid 2 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof3 : pmScanUBlockValid 3 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof4 : pmScanUBlockValid 4 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof5 : pmScanUBlockValid 5 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof6 : pmScanUBlockValid 6 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof7 : pmScanUBlockValid 7 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof8 : pmScanUBlockValid 8 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof9 : pmScanUBlockValid 9 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof10 : pmScanUBlockValid 10 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof11 : pmScanUBlockValid 11 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof12 : pmScanUBlockValid 12 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof13 : pmScanUBlockValid 13 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof14 : pmScanUBlockValid 14 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof15 : pmScanUBlockValid 15 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof16 : pmScanUBlockValid 16 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof17 : pmScanUBlockValid 17 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof18 : pmScanUBlockValid 18 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof19 : pmScanUBlockValid 19 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof20 : pmScanUBlockValid 20 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof21 : pmScanUBlockValid 21 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof22 : pmScanUBlockValid 22 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof23 : pmScanUBlockValid 23 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof24 : pmScanUBlockValid 24 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof25 : pmScanUBlockValid 25 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof26 : pmScanUBlockValid 26 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof27 : pmScanUBlockValid 27 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof28 : pmScanUBlockValid 28 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof29 : pmScanUBlockValid 29 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof30 : pmScanUBlockValid 30 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof31 : pmScanUBlockValid 31 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof32 : pmScanUBlockValid 32 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof33 : pmScanUBlockValid 33 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof34 : pmScanUBlockValid 34 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof35 : pmScanUBlockValid 35 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof36 : pmScanUBlockValid 36 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof37 : pmScanUBlockValid 37 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof38 : pmScanUBlockValid 38 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof39 : pmScanUBlockValid 39 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof40 : pmScanUBlockValid 40 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof41 : pmScanUBlockValid 41 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof42 : pmScanUBlockValid 42 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof43 : pmScanUBlockValid 43 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof44 : pmScanUBlockValid 44 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof45 : pmScanUBlockValid 45 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof46 : pmScanUBlockValid 46 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof47 : pmScanUBlockValid 47 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof48 : pmScanUBlockValid 48 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof49 : pmScanUBlockValid 49 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof50 : pmScanUBlockValid 50 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof51 : pmScanUBlockValid 51 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof52 : pmScanUBlockValid 52 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof53 : pmScanUBlockValid 53 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof54 : pmScanUBlockValid 54 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof55 : pmScanUBlockValid 55 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof56 : pmScanUBlockValid 56 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof57 : pmScanUBlockValid 57 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof58 : pmScanUBlockValid 58 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof59 : pmScanUBlockValid 59 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof60 : pmScanUBlockValid 60 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof61 : pmScanUBlockValid 61 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof62 : pmScanUBlockValid 62 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof63 : pmScanUBlockValid 63 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof64 : pmScanUBlockValid 64 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof65 : pmScanUBlockValid 65 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof66 : pmScanUBlockValid 66 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof67 : pmScanUBlockValid 67 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof68 : pmScanUBlockValid 68 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof69 : pmScanUBlockValid 69 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof70 : pmScanUBlockValid 70 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof71 : pmScanUBlockValid 71 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof72 : pmScanUBlockValid 72 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof73 : pmScanUBlockValid 73 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof74 : pmScanUBlockValid 74 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof75 : pmScanUBlockValid 75 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof76 : pmScanUBlockValid 76 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof77 : pmScanUBlockValid 77 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof78 : pmScanUBlockValid 78 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof79 : pmScanUBlockValid 79 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof80 : pmScanUBlockValid 80 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof81 : pmScanUBlockValid 81 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof82 : pmScanUBlockValid 82 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof83 : pmScanUBlockValid 83 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof84 : pmScanUBlockValid 84 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof85 : pmScanUBlockValid 85 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof86 : pmScanUBlockValid 86 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof87 : pmScanUBlockValid 87 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof88 : pmScanUBlockValid 88 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof89 : pmScanUBlockValid 89 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof90 : pmScanUBlockValid 90 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof91 : pmScanUBlockValid 91 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof92 : pmScanUBlockValid 92 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof93 : pmScanUBlockValid 93 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof94 : pmScanUBlockValid 94 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof95 : pmScanUBlockValid 95 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof96 : pmScanUBlockValid 96 := by
  unfold pmScanUBlockValid
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockProof97 : pmScanUBlockValid 97 := by
  unfold pmScanUBlockValid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanUBlockValidAll (i : ℕ) (hi : i<98) : pmScanUBlockValid i := by
  by_cases h49 : i<49
  ·
    by_cases h24 : i<24
    ·
      by_cases h12 : i<12
      ·
        by_cases h6 : i<6
        ·
          by_cases h3 : i<3
          ·
            by_cases h1 : i<1
            ·
              have he : i=0 := by omega
              subst i
              exact pmScanUBlockProof0
            ·
              by_cases h2 : i<2
              ·
                have he : i=1 := by omega
                subst i
                exact pmScanUBlockProof1
              ·
                have he : i=2 := by omega
                subst i
                exact pmScanUBlockProof2
          ·
            by_cases h4 : i<4
            ·
              have he : i=3 := by omega
              subst i
              exact pmScanUBlockProof3
            ·
              by_cases h5 : i<5
              ·
                have he : i=4 := by omega
                subst i
                exact pmScanUBlockProof4
              ·
                have he : i=5 := by omega
                subst i
                exact pmScanUBlockProof5
        ·
          by_cases h9 : i<9
          ·
            by_cases h7 : i<7
            ·
              have he : i=6 := by omega
              subst i
              exact pmScanUBlockProof6
            ·
              by_cases h8 : i<8
              ·
                have he : i=7 := by omega
                subst i
                exact pmScanUBlockProof7
              ·
                have he : i=8 := by omega
                subst i
                exact pmScanUBlockProof8
          ·
            by_cases h10 : i<10
            ·
              have he : i=9 := by omega
              subst i
              exact pmScanUBlockProof9
            ·
              by_cases h11 : i<11
              ·
                have he : i=10 := by omega
                subst i
                exact pmScanUBlockProof10
              ·
                have he : i=11 := by omega
                subst i
                exact pmScanUBlockProof11
      ·
        by_cases h18 : i<18
        ·
          by_cases h15 : i<15
          ·
            by_cases h13 : i<13
            ·
              have he : i=12 := by omega
              subst i
              exact pmScanUBlockProof12
            ·
              by_cases h14 : i<14
              ·
                have he : i=13 := by omega
                subst i
                exact pmScanUBlockProof13
              ·
                have he : i=14 := by omega
                subst i
                exact pmScanUBlockProof14
          ·
            by_cases h16 : i<16
            ·
              have he : i=15 := by omega
              subst i
              exact pmScanUBlockProof15
            ·
              by_cases h17 : i<17
              ·
                have he : i=16 := by omega
                subst i
                exact pmScanUBlockProof16
              ·
                have he : i=17 := by omega
                subst i
                exact pmScanUBlockProof17
        ·
          by_cases h21 : i<21
          ·
            by_cases h19 : i<19
            ·
              have he : i=18 := by omega
              subst i
              exact pmScanUBlockProof18
            ·
              by_cases h20 : i<20
              ·
                have he : i=19 := by omega
                subst i
                exact pmScanUBlockProof19
              ·
                have he : i=20 := by omega
                subst i
                exact pmScanUBlockProof20
          ·
            by_cases h22 : i<22
            ·
              have he : i=21 := by omega
              subst i
              exact pmScanUBlockProof21
            ·
              by_cases h23 : i<23
              ·
                have he : i=22 := by omega
                subst i
                exact pmScanUBlockProof22
              ·
                have he : i=23 := by omega
                subst i
                exact pmScanUBlockProof23
    ·
      by_cases h36 : i<36
      ·
        by_cases h30 : i<30
        ·
          by_cases h27 : i<27
          ·
            by_cases h25 : i<25
            ·
              have he : i=24 := by omega
              subst i
              exact pmScanUBlockProof24
            ·
              by_cases h26 : i<26
              ·
                have he : i=25 := by omega
                subst i
                exact pmScanUBlockProof25
              ·
                have he : i=26 := by omega
                subst i
                exact pmScanUBlockProof26
          ·
            by_cases h28 : i<28
            ·
              have he : i=27 := by omega
              subst i
              exact pmScanUBlockProof27
            ·
              by_cases h29 : i<29
              ·
                have he : i=28 := by omega
                subst i
                exact pmScanUBlockProof28
              ·
                have he : i=29 := by omega
                subst i
                exact pmScanUBlockProof29
        ·
          by_cases h33 : i<33
          ·
            by_cases h31 : i<31
            ·
              have he : i=30 := by omega
              subst i
              exact pmScanUBlockProof30
            ·
              by_cases h32 : i<32
              ·
                have he : i=31 := by omega
                subst i
                exact pmScanUBlockProof31
              ·
                have he : i=32 := by omega
                subst i
                exact pmScanUBlockProof32
          ·
            by_cases h34 : i<34
            ·
              have he : i=33 := by omega
              subst i
              exact pmScanUBlockProof33
            ·
              by_cases h35 : i<35
              ·
                have he : i=34 := by omega
                subst i
                exact pmScanUBlockProof34
              ·
                have he : i=35 := by omega
                subst i
                exact pmScanUBlockProof35
      ·
        by_cases h42 : i<42
        ·
          by_cases h39 : i<39
          ·
            by_cases h37 : i<37
            ·
              have he : i=36 := by omega
              subst i
              exact pmScanUBlockProof36
            ·
              by_cases h38 : i<38
              ·
                have he : i=37 := by omega
                subst i
                exact pmScanUBlockProof37
              ·
                have he : i=38 := by omega
                subst i
                exact pmScanUBlockProof38
          ·
            by_cases h40 : i<40
            ·
              have he : i=39 := by omega
              subst i
              exact pmScanUBlockProof39
            ·
              by_cases h41 : i<41
              ·
                have he : i=40 := by omega
                subst i
                exact pmScanUBlockProof40
              ·
                have he : i=41 := by omega
                subst i
                exact pmScanUBlockProof41
        ·
          by_cases h45 : i<45
          ·
            by_cases h43 : i<43
            ·
              have he : i=42 := by omega
              subst i
              exact pmScanUBlockProof42
            ·
              by_cases h44 : i<44
              ·
                have he : i=43 := by omega
                subst i
                exact pmScanUBlockProof43
              ·
                have he : i=44 := by omega
                subst i
                exact pmScanUBlockProof44
          ·
            by_cases h47 : i<47
            ·
              by_cases h46 : i<46
              ·
                have he : i=45 := by omega
                subst i
                exact pmScanUBlockProof45
              ·
                have he : i=46 := by omega
                subst i
                exact pmScanUBlockProof46
            ·
              by_cases h48 : i<48
              ·
                have he : i=47 := by omega
                subst i
                exact pmScanUBlockProof47
              ·
                have he : i=48 := by omega
                subst i
                exact pmScanUBlockProof48
  ·
    by_cases h73 : i<73
    ·
      by_cases h61 : i<61
      ·
        by_cases h55 : i<55
        ·
          by_cases h52 : i<52
          ·
            by_cases h50 : i<50
            ·
              have he : i=49 := by omega
              subst i
              exact pmScanUBlockProof49
            ·
              by_cases h51 : i<51
              ·
                have he : i=50 := by omega
                subst i
                exact pmScanUBlockProof50
              ·
                have he : i=51 := by omega
                subst i
                exact pmScanUBlockProof51
          ·
            by_cases h53 : i<53
            ·
              have he : i=52 := by omega
              subst i
              exact pmScanUBlockProof52
            ·
              by_cases h54 : i<54
              ·
                have he : i=53 := by omega
                subst i
                exact pmScanUBlockProof53
              ·
                have he : i=54 := by omega
                subst i
                exact pmScanUBlockProof54
        ·
          by_cases h58 : i<58
          ·
            by_cases h56 : i<56
            ·
              have he : i=55 := by omega
              subst i
              exact pmScanUBlockProof55
            ·
              by_cases h57 : i<57
              ·
                have he : i=56 := by omega
                subst i
                exact pmScanUBlockProof56
              ·
                have he : i=57 := by omega
                subst i
                exact pmScanUBlockProof57
          ·
            by_cases h59 : i<59
            ·
              have he : i=58 := by omega
              subst i
              exact pmScanUBlockProof58
            ·
              by_cases h60 : i<60
              ·
                have he : i=59 := by omega
                subst i
                exact pmScanUBlockProof59
              ·
                have he : i=60 := by omega
                subst i
                exact pmScanUBlockProof60
      ·
        by_cases h67 : i<67
        ·
          by_cases h64 : i<64
          ·
            by_cases h62 : i<62
            ·
              have he : i=61 := by omega
              subst i
              exact pmScanUBlockProof61
            ·
              by_cases h63 : i<63
              ·
                have he : i=62 := by omega
                subst i
                exact pmScanUBlockProof62
              ·
                have he : i=63 := by omega
                subst i
                exact pmScanUBlockProof63
          ·
            by_cases h65 : i<65
            ·
              have he : i=64 := by omega
              subst i
              exact pmScanUBlockProof64
            ·
              by_cases h66 : i<66
              ·
                have he : i=65 := by omega
                subst i
                exact pmScanUBlockProof65
              ·
                have he : i=66 := by omega
                subst i
                exact pmScanUBlockProof66
        ·
          by_cases h70 : i<70
          ·
            by_cases h68 : i<68
            ·
              have he : i=67 := by omega
              subst i
              exact pmScanUBlockProof67
            ·
              by_cases h69 : i<69
              ·
                have he : i=68 := by omega
                subst i
                exact pmScanUBlockProof68
              ·
                have he : i=69 := by omega
                subst i
                exact pmScanUBlockProof69
          ·
            by_cases h71 : i<71
            ·
              have he : i=70 := by omega
              subst i
              exact pmScanUBlockProof70
            ·
              by_cases h72 : i<72
              ·
                have he : i=71 := by omega
                subst i
                exact pmScanUBlockProof71
              ·
                have he : i=72 := by omega
                subst i
                exact pmScanUBlockProof72
    ·
      by_cases h85 : i<85
      ·
        by_cases h79 : i<79
        ·
          by_cases h76 : i<76
          ·
            by_cases h74 : i<74
            ·
              have he : i=73 := by omega
              subst i
              exact pmScanUBlockProof73
            ·
              by_cases h75 : i<75
              ·
                have he : i=74 := by omega
                subst i
                exact pmScanUBlockProof74
              ·
                have he : i=75 := by omega
                subst i
                exact pmScanUBlockProof75
          ·
            by_cases h77 : i<77
            ·
              have he : i=76 := by omega
              subst i
              exact pmScanUBlockProof76
            ·
              by_cases h78 : i<78
              ·
                have he : i=77 := by omega
                subst i
                exact pmScanUBlockProof77
              ·
                have he : i=78 := by omega
                subst i
                exact pmScanUBlockProof78
        ·
          by_cases h82 : i<82
          ·
            by_cases h80 : i<80
            ·
              have he : i=79 := by omega
              subst i
              exact pmScanUBlockProof79
            ·
              by_cases h81 : i<81
              ·
                have he : i=80 := by omega
                subst i
                exact pmScanUBlockProof80
              ·
                have he : i=81 := by omega
                subst i
                exact pmScanUBlockProof81
          ·
            by_cases h83 : i<83
            ·
              have he : i=82 := by omega
              subst i
              exact pmScanUBlockProof82
            ·
              by_cases h84 : i<84
              ·
                have he : i=83 := by omega
                subst i
                exact pmScanUBlockProof83
              ·
                have he : i=84 := by omega
                subst i
                exact pmScanUBlockProof84
      ·
        by_cases h91 : i<91
        ·
          by_cases h88 : i<88
          ·
            by_cases h86 : i<86
            ·
              have he : i=85 := by omega
              subst i
              exact pmScanUBlockProof85
            ·
              by_cases h87 : i<87
              ·
                have he : i=86 := by omega
                subst i
                exact pmScanUBlockProof86
              ·
                have he : i=87 := by omega
                subst i
                exact pmScanUBlockProof87
          ·
            by_cases h89 : i<89
            ·
              have he : i=88 := by omega
              subst i
              exact pmScanUBlockProof88
            ·
              by_cases h90 : i<90
              ·
                have he : i=89 := by omega
                subst i
                exact pmScanUBlockProof89
              ·
                have he : i=90 := by omega
                subst i
                exact pmScanUBlockProof90
        ·
          by_cases h94 : i<94
          ·
            by_cases h92 : i<92
            ·
              have he : i=91 := by omega
              subst i
              exact pmScanUBlockProof91
            ·
              by_cases h93 : i<93
              ·
                have he : i=92 := by omega
                subst i
                exact pmScanUBlockProof92
              ·
                have he : i=93 := by omega
                subst i
                exact pmScanUBlockProof93
          ·
            by_cases h96 : i<96
            ·
              by_cases h95 : i<95
              ·
                have he : i=94 := by omega
                subst i
                exact pmScanUBlockProof94
              ·
                have he : i=95 := by omega
                subst i
                exact pmScanUBlockProof95
            ·
              by_cases h97 : i<97
              ·
                have he : i=96 := by omega
                subst i
                exact pmScanUBlockProof96
              ·
                have he : i=97 := by omega
                subst i
                exact pmScanUBlockProof97

theorem pmScanUKeysBlockComplete (u : ℕ) (huL : 309000≤u) (huH : u < 406904)
    (hprime : pmScanPrimeGate u) : u ∈ pmScanUBlocks[(u-309000)/1000]! := by
  have hbound : (u-309000)/1000 < 98 := by omega
  rw [←pmScanUBlockValidAll _ hbound]
  apply List.mem_filter.mpr
  refine ⟨?_,pmScanPrimeInGcd u (by omega) hprime⟩
  apply List.mem_range'.mpr
  simp only [pmScanUBlockStart, pmScanUBlockLen]
  have hDivision := Nat.mod_add_div (u-309000) 1000
  refine ⟨(u-309000) % 1000, ?_, ?_⟩
  · omega
  · simp only [Nat.one_mul]
    omega

theorem pmScanUKeysComplete (u : ℕ) (huL : 309000≤u) (huH : u < 406904)
    (hprime : pmScanPrimeGate u) : u ∈ pmScanUKeys := by
  change u ∈ pmScanUBlocks.flatten
  apply List.mem_flatten.mpr
  have hbound : (u-309000)/1000 < pmScanUBlocks.length := by
    change (u-309000)/1000 < 98
    omega
  refine ⟨pmScanUBlocks[(u-309000)/1000]!,?_,pmScanUKeysBlockComplete u huL huH hprime⟩
  rw [getElem!_pos pmScanUBlocks _ hbound]
  exact List.getElem_mem hbound


def pmScan2Test (s v : ℕ) : Bool :=
  let f := 1692576*(s-1)*(v-1)
  let e := f-1692565*s*v
  let h := 2*f/e
  decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)

def pmScan2Cut (w : ℕ → Bool) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) 26 0

def pmScan2Top (t : ℕ) : ℕ :=
  let A := 1692576*(t-1)
  let B := 1692565*t
  min 653999 (min (17*A/(8*(A-B))) (pmScan2Cut (pmScan2Test t)))


abbrev pmScanDWordData := ℕ × ℕ × ℕ × ℕ × ℕ

def pmScanDDecode (n : ℕ) : pmScanDWordData :=
  let a := n / 2
  if n % 2 = 0 then (a,0,0,0,0)
  else
    let r := a % 1152921504606846976
    let q := a / 1152921504606846976
    let s := q % 128
    let h := (q / 128) % 32
    let bs := q / 4096
    (s,r,1,h,bs)

def pmScanDWordCheck (t u n : ℕ) : Bool :=
  let c := pmScanDDecode n
  pmScanPackedCell (1692576*(t-1)*(u-1)) (1692565*t*u) u
    c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2

theorem pmScanDWordSound (t u n : ℕ) (h : pmScanDWordCheck t u n = true) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true :=
  pmScanPackedCellSound _ _ _ _ _ _ _ _ h

theorem pmScanDZipSound (t : ℕ) (keys packed : List ℕ) (hlen : keys.length=packed.length)
    (h : (keys.zip packed).all (fun z => pmScanDWordCheck t z.1 z.2) = true)
    (u : ℕ) (hu : u∈keys) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  obtain ⟨i,hi,hui⟩ := List.mem_iff_getElem.mp hu
  have hiz : i < (keys.zip packed).length := by simpa only [List.length_zip, ←hlen,min_self] using hi
  have his : i < packed.length := by rwa [←hlen]
  have hc := List.all_eq_true.mp h ((keys.zip packed)[i]'hiz) (List.getElem_mem hiz)
  have hf : ((keys.zip packed)[i]'hiz).1 = u := by
    simpa only [List.getElem_zip] using hui
  exact hf ▸ pmScanDWordSound t _ _ hc


theorem pmDListGroupMem (U : List (List ℕ)) (i : ℕ) (hi : i<U.length) :
    U[i] ∈ (U.drop (3*(i/3))).take 3 := by
  have hmod : Nat.mod i 3<3 := Nat.mod_lt _ (by decide)
  have hdiv : Nat.mod i 3 + 3*(i/3) = i := Nat.mod_add_div i 3
  have hin : Nat.mod i 3<((U.drop (3*(i/3))).take 3).length := by
    simp only [List.length_take,List.length_drop]
    omega
  apply List.mem_iff_getElem.mpr
  refine ⟨Nat.mod i 3,hin,?_⟩
  simp only [List.getElem_take,List.getElem_drop]
  congr 1
  omega

def pmDGroupKeys (t m g : ℕ) : List ℕ :=
  ((pmScanUBlocks.drop (3*g)).take 3).flatten.filter
    (fun u => decide (t<u ∧ u≤m ∧ ¬pmScan2AllSkipU u))

theorem pmDGroupKeysMem (t m u : ℕ) (hu0 : 309000≤u) (hu1 : u<406904)
    (ht : t<u) (hm : u≤m) (hs : ¬pmScan2AllSkipU u)
    (hp : pmScanPrimeGate u) :
    u ∈ pmDGroupKeys t m (((u-309000)/1000)/3) := by
  let i := (u-309000)/1000
  have hi : i < pmScanUBlocks.length := by
    change (u-309000)/1000<98
    omega
  have mu := pmScanUKeysBlockComplete u hu0 hu1 hp
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatten.mpr ⟨pmScanUBlocks[i]'hi, pmDListGroupMem _ i hi, ?_⟩,
    decide_eq_true ⟨ht,hm,hs⟩⟩
  change u ∈ pmScanUBlocks[i]! at mu
  rwa [getElem!_pos pmScanUBlocks i hi] at mu

def pmDGroupCertOK (t m g : ℕ) (words : List ℕ) : Bool :=
  let ks := pmDGroupKeys t m g
  decide (ks.length=words.length) &&
    (ks.zip words).all (fun z => pmScanDWordCheck t z.1 z.2)

theorem pmDGroupCertSound (t m g : ℕ) (words : List ℕ) (h : pmDGroupCertOK t m g words = true)
    (u : ℕ) (hu : u ∈ pmDGroupKeys t m g) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  simp only [pmDGroupCertOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact pmScanDZipSound _ _ _ h.1 h.2 _ hu

theorem pmDRowFromGroup (t m : ℕ) (W : List (List ℕ)) (ht0 : 311600≤t)
    (ht1 : t≤313200) (hm : m<406904)
    (hG : ∀ g<33, pmDGroupCertOK t m g W[g]! = true)
    (u : ℕ) (hU : t<u ∧ u≤m) (hP : pmScanPrimeGate u) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  by_cases hs : pmScan2AllSkipU u
  · exact pmScan2AllSkipSound t u ht0 ht1 hs
  · have h : ((u-309000)/1000)/3 < 33 := by omega
    exact pmDGroupCertSound _ _ _ _ (hG _ h) _ (pmDGroupKeysMem _ _ _ (by omega) (by omega) hU.1 hU.2 hs hP)


def a312703_0 : List ℕ := []
def a312703_1 : List ℕ := [0x260844108821104230847194d2114ef0aa878b3,0x44108821104220848108832925318b0f0e582497,0x440884118822104420887192ce5c9b1bcbc983b,0x443090411882210443088729221b55ce97c2ccf7,0x821104220844108c21104329246f2c18941e18d3,0x420886110c24104620885192da12e88d82aee33,0x4110c22184a209c411083192f82f4287f96cc2f,0x41108223044308c4118831904afba26b210b337,0x420944110822104430885190c27db4008ce8d8b,0x4120822104440886118831901b852a0f3ba0647,0x22284620904110822204519012f796901a1a4ff,0x4108c211042208441088318e46671de302aff6b,0x4108c211042208441088318e48189a68ad14637,0x220844108c2128422084518e86653f40754fddf,0x20884110c2218482094508e971be88bbf3ea43,0x21184220844108821184318c28d397d1753e76f,0x23084410882110424084718c294a30eee6d589b,0x23104420884111422104718c56ef5ac24d2a463,0x1104220844108821184308c7b4148c44c56b87,0x1108222044308c41208308a59c0a1d41aae313,0x2098411082210445088508a6ec6bcc1902f1f7,0x108821104220846108c308a464b3456802fbeb,0x6111023104620884110c318a1adbaadd135d4a3,0x1104270844108821104308acf39095e9470bcf,0x22044308c4120822104508a5c886ec465de52f,0x110422084410882118430885259fd6cb96e7d7,0x20844108821184230845088640e63a2f25907f,0x10882110422084610903088765673e4153a43b,0x882110422084610882f89262e2cad25ffe9f,0x108821104220846109030887ac7720cbdcfb4b,0x308c41208221044408870881e28ca2aaff1bab,0x208441088211842208450887cc1df0b9554f5b,0x118424084410882110430860cf29dff29f2253,0x308861208231044208870861c0f9054ff9c587,0x1188221044308881188308654771b474210343,0x846108821104220844f86c7ce921f5d38c6f,0x108c2120422084410883086625c157091b9c57,0x308861188241044208890840bf2d3b7c4e8ffb,0x110427084410882110430841e30468c41a12b3,0x982110422084410882f84a49556c769bdd3f,0x8c2110422084410a42f8280c57b20f5813b7,0x20846108c21104220845082199caa3ac1db063,0x1082218443098411882f82662c3aeae17b55b,0x844108821104220846f825d70f2163001ec7,0x1048208841110221846f823e1896dd10cc127,0x3046208c41108221844f827afdc3fce099853,0x882110425084410882f82e591a8fa7537e83,0x1042408461088211042f82957c4b0b4b2757f,0x108223844508c411882f8263784d6a33578df,0x10823104420884110c2f8032f051038abac73,0x942118422084410882f804d5dcdae5f821f7,0x104220844108c212842f80509e1cc5273eb33,0x2044308c41288221044f80fb0a120a1b3bb67,0x8c2110422084410882f804e48e3f0f9bcb53,0x1044508861188261044f809a6cd50e4ce0eaf,0x2882310442088611102f7e754c641635a7b3f,0x42208441088211842e7f2208673cc7a4a9b,0x104420886110c241048f7e5f5b45c0a3be4f3,0x942118422084410882f7e4cbb5209e6820cb,0x8821104220848108c2f7c89dd1b8749aeb97,0x104118822104430886e7d0efa0c71eff430f,0x44308881188231044e7cc8736410715733b,0x4220844108c211042e7ceafd48c9d84ddeb,0x82110426084610882e7ca2c8c9b0f1b4963,0x44309041188221044e7d1f6ce6ee2764cc3,0x4220844108c211842e7ce20a195c5187f1b,0x42308441088211042e7b1e659d532c99e7f,0x86110823104420884e7a8c8f8d31c288ee3,0x886128823104420886f7a0b9b409d3c6a1df,0x42508441088211042e7a8918790101ca62f,0x4410882110422084ee790fe63968b8fe24f,0x44108821104230846e78a6ee41e7ac4207b,0x8222044208c411082e787c001c32a2ae9b3,0x823104420886110c2e7827408267bfa12db,0x44108821104230844e780eabfa30c49ab8b,0x82218443090411882e78ceac47bc06bbea7,0xc2118422084410882e78ef248a903af0803,0x41108222844308c4d78d34c74608f02df3,0x8208841110223846d790379341a777cbef,0x46108821104220844e7878c56c12ec4051f,0x2110422085010902d771ec395f1e1929cb,0x821104220846108c2e76d1e7170ea62c287,0x4110c222846208c4d770911cf22425f87f,0x4108821104250844d76f5f58a809d835db,0x422084a1094211042e7680e720ac6191097,0x44208c41108221044e762799ca9130af00f,0x46108821104220846e769dee90c2c749ecf,0x84110c222048208c4e766ebe444c248c8bf,0x21104220844108c2d74f9c1af54f8b12d7,0x4108821104220846d74b1ea9722f14f3f7,0x221844408c412882d74f65525033530857,0x26104620884110c2d749e4ec5c4d994e93,0x2110422084410902d74b0def63a5f61fbf,0x42088c110c231046d72a44149b31ea5bdb,0x2208441088212042d72b89331280324947,0x4110c222046208c4d7290583ca941303a7,0x8110c23104820884d72e1d91bb17371ad3,0x6108c21104220844d72dfe348918bf99ab,0x4110822104440884d730b340bf5b0a5ef3,0x4109021204220844d7312eccfadc3e3877,0x4120822104440886d7282edd7116875cef,0x4110822184420904d7309b2d02b58c457f,0x4108821204230844d70c06d2a7f53141c7,0x210443088412082c70ef8f7cfc681b14f,0x2308441088211042d6e004e8ed37daa80f,0x110822184420904c6f21225bd44900957,0x6138823104420886d6e904e995f0f9af03,0x2308441088211042d6e0479506495f682f,0xa208841114221846d6e03b1af219169d87,0x4208c41108221044d6c2e5fd11b974a8a7,0x2218443094411882d6c501276c9c114bd3,0x110426084610882c6cf1be783826d22ab,0x4118822104420886d6c21b662d17ea5963,0x110426084610882c6cd97a7da55d4d577,0x108c21184220844c6d1431224f5cc3423]
def a312703_2 : List ℕ := [0x108821284230844c6c7b29320374396b3,0x208441088211842c6ce01a6ff01e13243,0x110823104420884c6cf348a2838abfaf7,0x309041208221044c6cdacb325b14d8c9f,0x138422084410882c6d09fb5c987c7bccf,0x6148823104420886d6a26956195a787a2f,0x10882110422084ac6aea379cf3e1caa0b,0x208441088211842c6a6feaaf3a13e26c7,0x4108821184240844d6a0463639b3e74af3,0x309041188221044c6a7a533052086c26f,0x108821104240846c6a1d546c87469384b,0x208441090211842c6a22a3ca69be86107,0x308441088211042c6ace99e14b2d1ab17,0x308441088211042c6863046fe333a0427,0x110823104420884c681bad342fcf7c1cb,0x21846208c411082c68a4b99f6994b9cb3,0x308481088211042c6843e7e340278ae9b,0x108821104270846c684fb85263477cb93,0x308461088211042c6880991e691742523,0x110823104420884c680717d1ffc51a01b,0x1104220844108c2c6621c381ee2bab0db,0x118822104420886c66b692edf084b32a3,0x8841110221046b6715ec0358da7872f,0x1104220844108c2c667201bf5b95803f3,0x8821104230844b66db0ccf2151fc383,0x21844208c411082c661c8682d9973da37,0x108c21484220844c661159c754b45482b,0x9821184220844b650a8d12eda0a1ef7,0x1108222044308c4c646092cba68b8149b,0x2044308c411882b650e7b1e41075f1ab,0x110822184430944c6487481d37c85b867,0x8441088212842b64d3c0460219acbc3,0x1104220850108c2c6427925ba42224a4f,0x8841108221844b64c70e517e2185143,0x8821104260844b648cbe483b579979b,0x8c21184220844b645a15c452323be57,0x8821184240844b62828fa580d524a8f,0x8c41108221844b6314dbbd8bc30a07f,0x10444088c11882b6230088bde4d4780f,0x18422084410882b6217126780bb3b8d3,0x10443088411882b63263f648e1804b5b,0x18443090411882b627ce54bf06b64e53,0x8c41188221044b623174a976ffef44f,0x8c21104220844b611f1c26976a6e33b,0x846108c211042b611181f69dc2136a3,0x8841108222044b60e16a69a15321aab,0x18422084410882b601f7f14a958933bf,0x104220844108c2b60acc1582e0a50d7b,0x88a1108231044b604beeefcfae5613f,0xc22184620984a60d6b4b13836710eb,0x10423084410882b60850678088e0a357,0x10462088411082b5ed700303745b0efb,0x10c22184a20904b5ebd0a5bcbbf89463,0x881188241044a5f084bb1bd3e622f3,0x10c24104620884b5ea87a494f68a00ef,0x441088211042a5ef5cdc782cf046cb,0x821204230844a5f125f1ee96424d43,0x8861188241044b5e39a10d26c1fa93b,0x422084410882a5ed197f09432151d3,0x104a2088411102b5ea5a97f8ce57dd07,0x8821204230844b5e2db70d876aa8a5f,0x3841188221044a5f26a185ee8be45bf,0x10422084410902b5c1dd18c034f6ba2b,0x844108c212842b5c75e30f1d2bdda9f,0x44308c412082a5cd71a4b99a967957,0x1021104220844a5ce384c5ac7c1442f,0x823104420886a5ce080515d488501f,0x441088212842a5c598fed1093a1f37,0x4420886110c2a5d0f4bf5960df1397,0x425084410882a5c93d80dd9bfed673,0x18446090411882b5c2b1a26b0db85fd3,0x8221844508c4a5ad815788268c5d63,0x821104220846a5a6d4d6f06c5b208f,0x422084410882a5aaed05312feab297,0x841188221044a5af5ecf0a1c41f23b,0x429084410882a5a6d79a9929332e0b,0xc41108221044a5a633f91c6d9253c3,0x824104420888a5a7a06ca0ba26e66b,0x4220846108c2a5aa581105ad9520d7,0x841208221044a59023f32704eee78b,0x423084610882a58c07931ebfbd950f,0x1041188221044a58c6c011c9f1f7c47,0x8821104240844b581af2c4a1c2100a3,0x4220844108c2a589f662e3184ce05b,0x461088211042a58867659cd6e13f17,0x48208c411082a58db605b606f796bb,0x441088211842a58fd4c53ec154596b,0x821104220846a58112ba2988c74827,0x462088411082a586d6e870c33bf1db,0x481088211042a58f1d9f30df1663df,0x841108221844a5844bcf70b0140da7,0x46088c11882958e193ff4ead4c8d3,0x823104420886a588a9862154240acf,0x422084410882a58525cf3eb4ccfe67,0x2208441088295709452ea0ed5be77,0x442088611082a56d83423b60643aef,0x841108222044a56cd5faf41822592b,0x410902110429571038a0bdfe3ff43,0x46108c211042a5664aa3dd597027f3,0x441088211842a5609d3114ff34f1d7,0x1023104620884a560e2093cd2bdd637,0x4108c211042956825b87203ee8013,0x46108c211042a566473daf4fc23e3b,0x22184a208c4954ff1e336536be3ff,0x861188241044a541611100a5050477,0x821184250844a5419d3b51c0a22a4f,0x811882310449549969196b6a459b3,0xa1088211042955148d5172d3251e3,0x422084410882a54008001bbf18f38b,0x821104230844a540dbd923c3d9b8ab,0x422084610982a544ab42a06daebb67,0x420884110c2954c813c4003dd6a5f,0x221848208c4954d41e00296d7ddc7,0x22084410882954ea0340125273aaf,0x442088611082a5400617ac5085fce7,0x1041188221044a5405d03116ef08e13,0x420886110c2952a9fb82981e13e9f,0x23104420886952d32b2a92260b217,0x211042208449528e738c3b860a6ef,0x6128824104495318c80695f107fe3,0xc23104820884a52412edea800ae2df,0x4508c41188295326f6859eba4146f,0x43098411882952595617e0c06a19b,0x220844108829523b9f90ba8a93b07,0x220846108c295323b4f26ae055fbf,0x21104230844952a81ba0d39da4d53,0x61088211042953188aa9f1cef65df,0x211842308449529002c351bc72c8b,0x4108821104295081c10b299c80547,0x22084410882951156fd389fb2049b,0x420886110c2950814a2304033dec7,0x4408c4118829506230d91ee206683,0x620884110c295000c2a9f4cb24d3b,0x211842408449501150bb360eaa6a7,0xa1108231044950a6ed7505bb6b85b,0x11882510448511796c67917e2f17,0x8208c4110829505d84147c6d96ec3,0x61088211042950c47831d7254d1f3,0x21104220844950a2197177791187f,0x41088211042950cfa3c9cdce5ece7,0x2118422084494e884ab9d1ee77c07,0x2210444089694ec35353d34fc3267,0x6108c21104294e3dfca1465afb0bf,0x308841488284eda5a430964cdbb3,0x2120423084494e5b5ab119eaa9737,0x4118822104494e00666648f4cd9af,0x110c22104684ec131b774551ba3f]
def a312703_3 : List ℕ := [0x108821104284f28b5a8560bad857,0x4110822184494e9077cfd79464cb7,0x110822184484f1f1937ddf4fe783,0x110423084884f1531de892c77297,0x118822104484ee42ff5471e4aa0f,0x110822204484cbb284d129b51fc3,0x210446088684cf31766e2411b64f,0x210446088684d1fc7dbef656807b,0x4108c21384294c00b6ac7e3871313,0x4308881208294c25b6a8569f88b8b,0x20844108c284d1c54dbd16be65f7,0x308441088284ca553c3e16459f9f,0x110823104484ccf4220054510f67,0x118422084484cdf88770d283045b,0x310482088484c7ab3508eaaaea8f,0x4109021184294c49ae65d76729d6b,0x208841110284c987c0ad18080d1f,0x20844108c284d1e76c8bd784c37b,0x310442088484d0f9a2174a48c6eb,0x4208861108294a316efeaf0dd91b7,0xa110c23104694a33bde00bdc1015f,0x2210444088694a1bf55bc4b147aef,0x110425084484ae55362ff279accb,0x2310442088494a2c82d7ad5dc737f,0x208c41108284b0ddfe6f64a47bf7,0x4108821184294a2e3578f843089cf,0x20844108c284b122c23f676c37c7,0x118824104484a7ad1d08a76d036b,0x208441088284af803ca88c764383,0x210443088e84ac2f47812307f173,0x110822204484a30ae1b432ede103,0x2088411102849189255b12a4a993,0x1184260844849147aacef3a7b017,0x21844309448488d89749630492cb,0x11082218448486778d263319bedb,0x111c2220468483c071e69f774197,0x1208231044848bc425ad9d490943,0x20844108c28486e0d6c10d9086bb,0x12082310448483088419e51db11b,0x3088c1188284866d5590cbd598e7,0x30844108828483e5ed32ebc4273f,0x3084810882848518f75289bcf2eb,0x22044208c48487f793bdb0c41633,0x10882110428485a78a2a3b6ca1b7,0x108821104284718bf0d468c99f7f,0x10882110428469eacb8f4a4d099f,0x2088a11082846604c36c49279a03,0x20884110c284624b7a99b74562ab,0x8821204274721576a0f88a965b,0x20844108c28463e2dd7a55d6acc3,0x20844108c2846667c48612c07153,0x31044208848469e1bbe94bbc3bcb,0x104420886746fb14b5930146a97,0x1088211842846a311a52a855108b,0x2104430888846bd21bec6f485243,0x84410882746dd9b0c93bc98f6f,0x188241044746b6436e04e3656fb,0x104250846746b13eda3b18ee067,0x11882310448460115032bb1668d7,0x884110c27470fdcf7416f9550f,0x844109427467dbd7cdf4c2b6a7,0x2104440886844a279c9bd1f6e84b,0x8821104274524cc306f3acc7ef,0x884110c2744e9fc70dcd964c27,0x1042208447451d7c7119b70ad83,0x184220844744dd574063d2ab80f,0x1088211042844148bfb19310fcf7,0x110822104484424e8495f72ed5ff,0x108221844744962e7b1a9868bab,0x98411882744ce7a065dbadf523,0x104240844744e0d0e58db566a53,0x84410882744b3fbc56391c784f,0x84410882744c0cbb35253a1e7b,0x30886120828445315c26d1e021af,0x88211042745227a58d02918a47,0x108221044744dc812e7963e79cf,0x104220844744e994e206dbca567,0x108221044744dbebca3c39f530b,0x1082218447451f2660fca50b3f3,0xa02110427431a15e67a4b78697,0x308c412082842515245c542ce14b,0x884110c274301a2d88b4ecb607,0x84410882742b3e10fc059ebfb7,0x882118427428f9acd26fbb535f,0x3044208c474324eee18001f2527,0x104220846742b0e1b92950ba61b,0x104420884742c40a644d7b245e3,0x184430944742a2adb2c2ee0d4df,0x208461090284223f5613044a312f,0x848108c2742b0e3f03ade3016b,0x9041188274203e47ebdee382af,0x8c211042742ee7be3a74f3828b,0x1082218447424bb7064a77f51a7,0xa0211042742bcfc2443a474157,0x904110827420cc53885d3268fb,0x8c411082741179fc948cdf4cc7,0x884110c2740e7dc2c9c412a4f3,0x10882110428401b9a665397590cb,0x11c2218487404208e350704512b,0x444088664125de7eadf3247f7,0x2042308447410fedf2388dd13d3,0x11022104674033b50b4bb453a4b,0x2046208c4740d88e459d7e9b707,0x104220844740de751222bd035ef,0x882110427402061d40642d2f1b,0x184220844740d96e329550ae9d7,0x84610902740c8ece79e2ed36e7,0x1042208447400a1a81837f0d013,0x422084464115fbb739bcf3c9f,0x8c411082740091183892f96d93,0x104440886740a57b262e91ea38f,0x184230844740e4f02ff405a0527,0x104420888740264b7fad9283baf,0x4220846640f755d3ed65b89e3,0x88118826410213b92564656a7,0x4410882640db4e740933b4003,0x846108c273ed2d32217d98a0ab,0x10442088673e6e71dae6cf7e25f,0x10443088473ecf7069b480fa47f,0x821104263f0afd70a72058cb3,0x10822184473e13de87d8a524c3b,0x422084863f2a871ff6c09f4fb,0x482088463ef17afaecfbeadc3,0x8861188273e39f2dcbf50bc4bf,0x824104463efccce206140367b,0x821104263ef46d3ef5de3f113,0x8c21104273e1b046f7452acf0f,0x8441088273e6a5f2398732fd9f,0x822104463ead45e4de069f0bb,0x10444088473e01faca18ff23f1f,0x441094263ee7b0ff70b6ad637,0x10422084473e893010bb1b345df,0x84110c263effa279387830e43,0x823104463ea6e60b3d0197ba7,0x1850208c473e5fce92998a64ad3,0x10c22184a73c896dfbef3d428d7,0x9821104273c55c02503e7e1387,0x422084463d23da799aec3bdfb,0x18822104473c14fbe5da9f0a52f,0x1021284263d055418d1b70447f,0x10462088473c1042a5044049347,0x461088263ce1a32048ff74f4b]
def a312703_4 : List ℕ := [0x8a1108263c88046ccafa018cb,0x84c1088273c2da4c8a86fbabe3,0x442088663c2df59d92f3c5797,0x10443088673c3f1082297543f43,0x46108c263c9e3a47adccc359b,0x441088263d01c155438c9b293,0x88c1188273a3e01033a4b261d7,0x425084663af47fbb07a4a0caf,0x441088263adeba3d18860d7db,0x10422084473a2cba7f2baf9e13f,0x821104263a686d7cd560288eb,0x10422084473a0230bd6bced8fa7,0x841108263ad15e884d704c22f,0xc41188263a42ee01a344df417,0x423084463a890266771341ac7,0x1821104263aba9983b7a637f2b,0x18424084473a3efda2e99d9e13b,0x821104263ab523f31583ab5f7,0x442088663a409cd9517d7e26f,0x1844608c473a09a4886dcde6767,0x441088263af5858979855e717,0x441088263ad80aed54a1edf53,0x461088263af2a6cb05950314f,0xc41188263a0fe86dcc89f6b3f,0x822104463ad5c7a84e7fa0eeb,0x841108263adffbc7b2fc6cacf,0xc23104863a795a73a591a80f3,0x22084653b24c47371b4d9daf,0x44308c463893094df3073673b,0x8211042638dc5e02b9bf311eb,0x84110c2638478e48ba72c4e4b,0x8221844638d31621d831e125b,0x8211042638fb0aa606146785f,0x82210446388cd36755ee43e27,0x422084463862acb2b994a05a3,0x422084463845fd618a9df6833,0xc2218466388cfec600db85067,0x2308445391142c90448a93c3,0x84110c2638bd679b9ebbf321f,0x6108825390dbab3cd6146937,0x1021104263817d36c474073f8b,0x4220844638fd49f7c8258b847,0x211042538f5e375491d72c73,0x8411882638835910a2b95600f,0x2118425390db14d40a66f443,0x41114253902db045cc3c8007,0x423084663815b17eeb3110c0b,0x620884538e752b4ba2f291c3,0x4420a04636f47a00ee1461653,0x4610882636118a5f7bd33eed7,0x412082536ecb1c566eb55edf,0x6208c453719af65da82be58b,0x44208886365258e0232cd9a47,0x42208466368e392b80c5f8ea3,0x2310445371473fa46c192d9b,0x462088463681cade240e9d203,0x41388253712d7f3c2d9a3c8f,0x241044537271eb21e554efdb,0x821184263661b5febea2db573,0xc2310466369d98e616e5646d3,0x44108826369efabc95281f503,0x211042536ed3b54ccb89efff,0x2220445371a898ea7b6407b7,0x8211042636a927d85abd60dab,0x8120825370f3f2d7901fd5e7,0x610882536ba81d1191983197,0x220844536cd7bcb688fb983f,0x22104453700e45cec4332ca3,0x841108263662a5dab52c43ac3,0x4620904636347e218523cedbf,0x4110c2536c8b3c5128934d6b,0x230844536f7348f1b25a051b,0x410882536b5d589f228bb583,0x4420886636552d0642174237b,0x220846536da50fd5f8c9380f,0x423084463460940425820275b,0x611882534a7a3af0f74a098f,0x61088253516ee9468d52706b,0xc211042634137d6630c27ea53,0x6130825352c60da931ba3987,0x211042534fb486d08fa72fe3,0x8110c25349ef926436f8f797,0x4208c4534c7b966a9f3d5ca7,0xc4110826341c3c93037717fd3,0x220844534f552ed839e3c4ff,0x42308446344453a39feaf66ab,0x221846534f50eb843bc8db0b,0x260846534feace1ab7e2e823,0x42088653496f35c4961fac13,0x822204463469147fae5601ef7,0x4108825351f169ae45a3e8cf,0x82210446341175c33cfb78d5b,0x44108826343adb255e7ef9ac7,0x42208446344ca78a9e67bacd7,0x422084463422014213c1fc53b,0x4308c4534be8fe4a5ce7126f,0x81108253527230b7313be403,0x231046534ef1435e51e9b777,0x8211042634126e06e729447df,0x2208445345698a05c46d3a8b,0x2210445345e87265af8ee8d3,0x2118425347690d4e426f0957,0x420888534d133d555e95fecf,0x2710445329c9b9139e60b95f,0x21184253276c522fb88b6923,0x410882532b4394e49407c3b3,0x44108826322061523284e7daf,0x61108253285169a1cc51bfe7,0x221044532aec0e609224899f,0x82110426326007470acf8f3fb,0x4120825327191e4479af6237,0x221848532f666aa1732f876f,0x4308865326fc1b1c0f48489b,0x2210445327351575fc8415ab,0xa11882533009440206c119b3,0x23104a5330d068cf15f8cbaf,0x221044532ad585618aec1beb,0x211042532bda20b5ba060b9b,0x2118425323eee01a62cdba57,0x22084a5322aa1bf64aa3d093,0x211042532298fb7f5913328f,0x220844532fa0d384bd490aaf,0x2208505327aba30055784ddb,0x4208845322ca445f6bb5aa9f,0x61088253307fdce4ecbe34d3,0x4208c4532c0fb055b97b3f5b,0x8118825325a65e4e18dd75c3,0x20888433102a5b030f33327,0x43088853048079086ff0ec4f,0x211042530f8ae450ecfc13e7,0x220844530c03ed90607e13f7,0x230844530cd348600e0bd707,0x22304653039c96bb5970df1f,0x410882530cb8ec879bb15f4f,0x411082530869f61dec4a4ab3,0x41108253052f65c9dffc33a7,0x410882531030628a71494757,0x510444310e4ec484ad9d863,0x22084453017cf4f51db7d993,0x2308485301e3c60797aeaf8f,0x411102531011698908bfa0ef,0x620884530a3df25a21978683,0x430886530c188596ea6565f7,0x41108253004489b06476a507,0x4108825307245ac85d8e4a5f,0x231044530bfaa0fd6f108b17,0x2310445304a4c8539327f353,0x221044530970e13bc11b4fdf]
def a312703_5 : List ℕ := [0x811882530b30cc4f47eeff93,0x10882431002e761642ed8bf,0x4208865300ea12e2a69c80cb,0x22084e5302a9354c08398a7b,0x4408c4530073d230ffbc3cdb,0x1288243125627ed028bf397,0x43088a52edc0591285d6bc5f,0x4308c452e93a4dcf2aa26f1b,0x41088252e7e988625dfa53cb,0x121088252e5e23066d1b3f487,0x61118252e6dde676b01eb6e7,0x42088652e8d0a2d22af9fc33,0x22104452e5b7ea02593aba2f,0x41088252e20022e1ae3ccac7,0x6208c452e91e8d64053dba6b,0x21104252e573c1eaa73f4ca3,0x21204252e0a50202f08d2b9f,0x62088452ea4f87721b0622ff,0x23084452e6ef662ab37c6d2f,0x61090252e0fb128cebb56f17,0x2104442f08da260c4524abb,0x22084652e71ecad0bf828753,0x43094452ec86a78deb2de9cb,0x22104452e42f352331e425db,0x4104642f0504793bafa8c97,0x21104252e3d8de8345632373,0x22084452e134af45d4f8796f,0x4084442ec8f07441d49a69b,0x1108242f1c264b625bc1a63,0x2104442f1c9c6d9f41d16ef,0x1104242ef4f7fd204d97d23,0x3088642f127ea3a3171181b,0x41208252e033592b0b0a4d2b,0x23084452e1bd6de1bf07b343,0x2084e42f1e823bedc9797fb,0x1088242e919765030aa4b0b,0x42088652e44b4c4dde4467bf,0x21104252e0455b2720d92383,0x41110252e2d5ef61241caa37,0x21104252e2a2affa272c0413,0x1088242ebf0909ebd00be0f,0x21104252e015b59350611e07,0x23104652e3ddffd7bbb149ab,0x43088852c0e21508c48cac77,0x1184242cd83e1ce7b25f527,0x1108242c971c731b07375b3,0x1088242cec978912ecb078b,0x41110252ca89dc2f5dea8943,0x1094242cc6215ee795ac493,0x1208242cd409cd3f263a10b,0x1108242cf18f658fea7611b,0x3084842c9ad40ce90ff7d1f,0x22184452c1a809855b894c0f,0x1104242cfe02b0e85e67b3f,0x41188252c0a51c6d589f369f,0x1088242c960e706454811b7,0x2304642cf8bf460344d6e17,0x2084442d227bc2c269e24f3,0x41108252c71ef9d6244e23e3,0x1184242c97e65ec888abb3b,0x4104442cd1c53b30984786f,0x2088442c6d5bf6fbdd978ff,0x1090242ce5d81b440e89133,0x61108252c306996656b9dcbb,0x22084452c56b5d1ba6c9afbf,0x61188252c4101573ba0f9423,0x2104442cf08f7fa0fff50cf,0x21184252c27673b40cdd9503,0x3104442d197944c67088ac7,0x2104442c886650c730b5af3,0x2184642ca2db1f30d363907,0x1088242cb0e22ff17bd16b7,0x3088642c7e507dd3989ff17,0x2084442cdf2700ed441b5f3,0x1088242a792f22ef508d22b,0x2104642b128b92cf2c4b4e3,0x1088242b1add14ec611c43b,0x1088242afa5e1431fe235c3,0x1108242ad3a26d8434c2e77,0x42088652a215ba6fad4159af,0x61108252a1b7ff2fa3a1ea3f,0x1110242acea742677db11eb,0x41088252a56ef074725dce03,0x3088842ac11b75d9b8fa563,0x1184242a5cf7281a03ccc8f,0x23084452a22fdc2fe63fe8bb,0x1104242aa0ff47e9669771f,0x3105042aa99ae76408d682b,0x2084442b0f414ec669f83db,0x41090252a11707259a4b5297,0x21104252a1fcd0aa2c9207a7,0x2084442b21de234a84db2d3,0x2084442ad62d6e08f4cf60b,0x2104442ac7adc99bda46853,0x41188252a3e3f83af84c4e4f,0x4104442a89a1a875f46347b,0x2084442a71997da733bc39f,0x208c442ad3cbb79ea99ae57,0x23084452a10af17c3b42fb33,0x108c242ada966eeb85a35bf,0x108c242a8555316a35c816b,0x1204242a73fc6d1dcdee827,0x4084842a874117c16e6cc37,0x2088442b07a33076c747aeb,0x1110242a78a235ca0f8e9a7,0x108c242aefe24e2ad1be5ff,0x2088442a3e46f6a9e0ba9b7,0x1208242a4f4f9b6bab5f55f,0x1088242aa295ad27c03b1bb,0x2084442aa62ad5db7e9c187,0x2104642a7a3872c4b59477f,0x1104242a252ab4fdf4ab3b3,0x2088642af9f71d14d21712b,0x1188242a619df7b0b311ea3,0x2084642a1705094d345d1cf,0x6104442a41310e4e5eae72f,0x2090442900e1cec0ec92d73,0x1088242888f0c413ebf709f,0x211042528202cb839143215b,0x1088242836da00d7bbd2873,0x108c242878685f1d238539b,0x1088242819ba311d5e4f767,0x108824290985686392dbabb,0x12042428fb51780f7126f77,0x20844428ad8940ebf6712af,0x111024290594e146170ee13,0x21044428fea5204183fd8f7,0x1108242855f6ec59f3aba33,0x3104842827065245064875b,0x2084642825ae290adc7d80b,0x51046428df9526dc052c06b,0x208c442857ccd3b82ecc67b,0x10882428a68024bdba4db7f,0x11102428573405c6cb08647,0x110c2428b94652e99149673,0x11042428657e4ca6c42259f,0x10882428f663f3037044a5b,0x118424281e6c8131a6f8553,0x20844428361da585d037b4f,0x11042428cbaee41f789e867,0x1044328f1c9c6cfdb28b5f,0x108824283b4793ac0b5b993,0x309044288a48067705d20d7,0x844328ce85843020dafaf,0x110824287260c0366467d0f,0x1088242888dc48c6d54383f,0x104232928154b5bb4932b7,0x110c2428899879152a1505b]
def a312703_6 : List ℕ := [0x20904428ca31100b8f2196b,0x41046428a1353e2387d3027,0x114232931f69444544fbdf,0x1088242701f2f30a595d0f7,0x1088242652e6f1b62f10617,0x110424264bc4b8beb1521c3,0x1088242655cb5c79524b04f,0x23846426481839178d405af,0x5084442669e6b483f737d8b,0x118824264cc2eb6b74a2a3f,0x108824263158082176c4167,0x210444268b7d15fee2a73c7,0x20844426a45c1ba960c0423,0x4084642696b6f96e5d72bcb,0x110824262db5904515ca013,0x8443271a7a852c7135a97,0x108c24263532935d81468eb,0x10882426115676c0c9c73a7,0x11082426a9c490502c1149f,0x110824265f4d05b8dc47527,0x882326ea0e7fef57a7a1b,0x30904426b2ccced43b10cdf,0x1042326d8f62264a6fcdf7,0x1088242620ff1f81e9194a3,0x2184642697e7a7eb14b6b9b,0x11182426aa53ae0130eb657,0x40844426b9892007c6dcf33,0x12042426751bb72fee7592f,0x108824265e4bc0ae313256b,0x84a326e760dc0173f9b7b,0x2184442659216ad7af28cb3,0x108c2426314ad01e8213347,0x118424265042948e95155ff,0x2088442630a33720ec464c7,0x108c24260e8af251f9bf41f,0x1044326ff7ce7caa6de52b,0x8c4326cf96f8ca892ef0f,0x3104442657f4d69e67ade4b,0x882326d0bf761cdbf69cf,0x11042426b1950b620381563,0x8c4326fa63d1e573e57bf,0x844327335deddcdfe19d7,0x120824265a17dda4a38217b,0x1842326c1e3f2b1f4422e7,0x208844263767d3cc0eca5df,0x30846426374c39e4f050c13,0x1044326ee75db28818b903,0x848326827aab062ae655b,0x8c43267be1a744e773b23,0x8863251b83b59f92156db,0x844325197f0591d03c847,0x2104442407648933e8beaa7,0x884324c382f67d55f59f3,0x90432531db16bd836607f,0x11842424476d065a9b3ec43,0x8c4324ebda2fe3d0cd8f7,0x308c4424346ea6ab1b973a3,0x308844248ecede49bbaec07,0x844325163164b5e0ea8fb,0x108824243a8291a0b0f8c1b,0x2084442483cfa61a002ed13,0x50846424acfa232d01d299f,0x11842424021438a64503a4b,0x104432515549db573a6a93,0x904324a95bcf5550d108f,0x84432525bc27af4460a27,0x10882424121ce6cb8b0fa37,0x844324a0719ef5bad76e3,0x20823249a2f5e330ea2ed3,0x1182324ce884cd108bb0cf,0x888324938c45e5f5f3463,0x2042324af5963afd95d723,0x208232518f7a487ee68cd7,0x84432518c25020a15f1fb,0x50844424057a4754692bab7,0x844324f5378974172c5c7,0x18423250f68585fd52387f,0x8c4324618bc42fd8e6ce3,0x884324a3faa9b8d0ae16f,0x2842324f9f5cdf890bd34b,0x9423243e7f32516956007,0x1882324e8ab63f9e90d98f,0x8823246e532c524b67f27,0x1842324c7f164bb6f3299b,0x108232518a9abb64bfcc5f,0x84632518b67e3e2484693,0x104232495550bee6417023,0x10443253220bb04659a383,0x844324a23d5e7262beab3,0x1842324f48abbff566ebdb,0x1882324a6071900c7a109f,0x8443246a220a84dd7bafb,0x88a322983e0d3ce1c6817,0x10c232292ef8a0585a2f9b,0x18443231d08bbca7cc6aff,0x108824222fd463245a05ec3,0x104232270dd32629bc2dbf,0x8c2322dc100d8c0b4114f,0x108824224a243ea8c7dbf7b,0x1044322d850cf031ab033f,0x844322b0a54698b957157,0x1842322c927a2416d22667,0x8843232581426eb4d140b,0x8c4322efc4d1847fe26d7,0x1042322cd353f25eb718cb,0x8443224d82f7f4eba94db,0x3104442232e32fba89af30f,0x844323194fb2c84bfb5eb,0x8c2322aee1c90861283d3,0x104232286f842d493dd963,0x110824220c0de398f67865b,0x1042322feca193b1c20c5f,0x1042322555e7c40273aff3,0x884322aa680a9b68ee953,0x10423230255eb1918d067f,0x11023226bcd96fd0293f6f,0x882322ebea16836204e2f,0x882322537cc8216c5887b,0x208884221df23e5ee7c7adb,0x8c23230c9945ae50a5047,0x90232276138e077fb4093,0x8463232aa7757456dad1f,0x20884422213934e37fe480f,0x3842322576133f8fabb843,0x10c2322a174bb5eed098f7,0x30443223d7c53f59be6b4b,0x88432237801b3777e3007,0x882322b8e4ade474cea63,0x84432307f53b7ee44715f,0x1044322a27a2b0899e5a53,0x10463224309a5f5860c04f,0x88232247237ba3c5ee2a3,0x1042322daba2b364aef19f,0x1082322f4d585967238e03,0x10423226f667e92124ff2f,0x1042322547ea8599852e37,0x904322fff8042dfbf48af,0x1142322bfafa9eed2463db,0x882322f3acda88b608f6f,0x848322a09cea22640278f,0x10c232275cfead8eaf36f3,0x88a3221e1383a4c9c161b,0x10423227a6582e31f12acb,0x10c232101c7678a00b3b2b,0x108232032e6ad4be9aa5e7]
def a312703_7 : List ℕ := [0x18443201a2ef405191ad3b,0x844320340bb9b78ff883f,0x1044320e9fe6c405210d07,0x2184442012b931a810cb333,0x844320cb1fbafe62dbe5f,0x84432061246237af6f91b,0x104232120914a11242a7d7,0x1842320651d09670a57a13,0x1842320d31d73e9d184c0f,0x210444201481818126cad57,0x18423210743890db0fa617,0x886320eb3a3612f6fad8f,0x84432068b194f42dee46b,0x284432104d8effc9ceb01f,0x88232085f3a1e7990f653,0x104432120f65aeff5228a7,0x8c2320a43f3d79893aaab,0x904320271c4b564105f0b,0x1882320d289db657ffa1ef,0x10443205d1dc428ca982e7,0x886320d4cd7259be80013,0x84a3211c9fe386f7f00eb,0x10c2320d496e9fa7c791a3,0x8823202cf1f19cdef70cf,0x104232032bce223f525efb,0x8443204d3983c12f2d7b7,0x84432052477feaf9c52f3,0x10443201011619adf1f9e3,0x48221066c61f91d71003,0x10c23209cbd78488441aff,0x884320012f2fe8092268f,0x20423201a2204844d2b427,0x1046320aaafc5510263287,0x84432044b27d38d8a6bdf,0x844320e1d543efaa35157,0x1846320224a8da25441acf,0x10823204f69bd5392be4fb,0x844320cf93ccabac853ab,0x8c2320459f0809c96c267,0x10c232031ec14766710cc7,0x8c43207d3f956ed4f8083,0x10823204d96e9445a09fe7,0x882320207fdbb0a3f023f,0x8c23205452019da0e44b7,0x48220fa17f0865b18117,0x10222109d95741e85ebf3,0xc22211355e685f02536b,0x8443201535eb042eea1ef,0x8843202b4b1835b34fe37,0x184632041ec06600b6addf,0x104232078cfb2bfc59d20f,0xc2220ec7958b319d2173,0x422213402e7484699e07,0x884320a5968ef00404477,0x882320d98bb7e967d4853,0x188232024f6ead3ea9bdb3,0x90232002088b65de348df,0x884320aaf880d6751e83f,0xc2220f4d152efe6f7257,0x422210355354e3e2b28f,0x44220c2b51f81cefa3d7,0x844320a767ba561fc3aaf,0x1042320afd632d4eb361db,0x42220d291b7294396097,0x84431e3231feee966f9a7,0x88231e0f4c6f53e8a5db7,0x104431e243d3b4afcbd35b,0x8221f28cf0ab58f6141b,0x104431e8dcadc4dc55fc4f,0x88431ecda5bb88693ebe3,0x88431e9051053fdc33c6f,0x90431e9d7c9b7763c7857,0x184231e8485bab075d3133,0x108231e7e67f018874b2ab,0x88a31e89262adeb247293,0x84831e2f8eeb33af9af6b,0x88231e2619413afad7a37,0x84631e57e6f036d5cefbb,0x4221ed48a120635fdf87,0x10c231e7a6181ef3938d7f,0x84431e189c2984d7deadb,0xc221f20a420add1b3997,0x88431e7368dc6dd17190f,0x10c231e45577e877f0513b,0x84431eb974ca387befbcf,0x88431ea39472519741733,0x4221f0a5006aba050e5f,0x104231eaf8a7e77c491d0b,0x184431e22773d26f8bf2c3,0x88231ebd3a38cfbfdbce7,0x4221ef52e4c07b1eb7a3,0x8421f2cb9d4c6aedce9b,0x8621ef25d0a1ff9b9d8f,0x84431eb943c1b1156986b,0x104a31eddc9d9493a374cb,0x84e31e5a6561c44a33e7b,0x84431e2e5c4844fca206f,0x108231ea5109823cd33def,0x204431ec0eecf33c08c31b,0x8221ec33f7b769b4d7cb,0xc421f27320bf2721d27f,0x8c231e6800ad4b28232b3,0x8421f1aaec2bbacb9a3b,0x8221f0d4c9b91e78def7,0x88231ebe16ac17ada02d3,0x88831e1d2c0521e8f2e07,0x8421ef54365527023033,0x84631e4fd27861116c6c7,0x188231e7477bc77139ee6b,0x4621edaca83972993c73,0x188231e164c6daec3216ff,0x88431e70f5c6ac320e493,0x108231e22823c86a21e11f,0x104431e21c500758a63a87,0x88631e4760f7532d64897,0x98231e6fac59d5ff1496f,0x4621f1073e38bfcf72cf,0x8221ebb5f30af8870c1b,0x88231ea17d86722113d87,0x204631e883aac372f693e7,0x88631e45bc85cc0bee513,0x184231e32465ad82644f43,0x88431e4956296d0d9876b,0x204431e3243a08a0bb5e27,0x88431e32538d581822d47,0x84e31e188c26affe22c9f,0x4421f1847a61db0ead03,0x88631c3b6b65cc3167dab,0x84631c2cd9dc07ab30fc3,0x8221cf70b71c1c10c7bb,0x188231c3abf756a918c197,0x8c231c97eddcbb5e73b8b,0x8221cdd3796f06fe4543,0x104231c0766f2dbe5ca0ab,0x88231c7c4b44b24f13767,0x8421cad9eaf397e61ce7,0x8221cc7f3e008cd63c0f,0x10c231c200902a7cd7434b,0x4421ced3b5c0399565b7,0x404231c192f0d586b59263,0x84431c12e33906212037f,0x4421d2ed9573dee976ab,0x84431c5a1cf8b48bd9d17,0xc421d2dd74dc35edc977,0x8221cfafe04c681372b3,0x8221cc375339f3b4fddf,0x184431c36e9e268a7044cf,0x104231c68460c781a1a103,0x104431c5d86a3b321d9afb]
def a312703_8 : List ℕ := [0x8221d196ecbfcfe036c7,0x104631c3a48aacc7153ef3,0x4421ca672e6599db82cb,0x4421d353d09c08e89feb,0x88431c6b576e2ba732f9f,0xc221cd718b3e4128f65f,0x104c31c4957ff5dfda58e3,0x104631c3058e1e07f15a8b,0x88431c373bfc0728ae16f,0x8621c5f621d74a9cb29b,0x4421cd5ef540d77a6e33,0x88431c00baf2283014793,0x4421cc860d03fec898bf,0xc421cb409c69acc9a277,0x10421d338186c1f64b1af,0x88231c0f5b3dad104cd8b,0x10221d128091ac888aa73,0x4221d20ed7d603470457,0x4621ca7c4debf944a5ef,0x4221d24bf4fdd51c671f,0x8221ca8d4427d048fbcb,0x8621ce18944fbf9bfc2b,0x4221cbbabb44b2d7b7db,0x88431c37532c19b668af7,0x104231c1d818deaea6e6d3,0x8421c548110dfab2c54b,0x8221d105291b877e4a07,0x4421cce879db0d3cbc63,0x108231c3c7fd57fad29fc3,0x4421d331bec1ddcb3ebf,0x108231c55cb23124e2a64f,0x4221d076646b8e8ffb13,0x8221c7976b8ea9a03257,0x4421c6c10e62ba8ff767,0x4421c7f08fb7e6c5656b,0xc221c6cb4bafb07d0427,0x4421ccc0172695b15ddb,0x8221c8749ea8e848eeeb,0x4221d164a9483b4af303,0x4621cb2c698db2eb6bab,0x4621cde9b42d0100695f,0x4421c64bf79887c8cd8f,0x4421cc695fc59a0125bb,0x8221c40cebf13dadc73b,0x4421d0d13303b9fdbbbf,0x8421cd3d54c52ddcd237,0x8221a951e62a6d62bc13,0x88431a0afa92e2d899973,0x8221ac09dd1979977da3,0x8421ab50d3653adcc78f,0x4621ad16a306375aebbb,0x8221a52585a914075e6b,0x88231a6d3e60a5fdf7de3,0x8221b397bf37e44988df,0x8421ae38b47f4f9a66a7,0x104631a108ff31f715bdd3,0x104431a1c5ab8a9eb95363,0x104231a4a74a0d2a97aebb,0x4221afa40ea266250777,0x84831a3a3ed3ef8c80e23,0x90431a4bcd76267cce3d7,0x88431a0bafbf3f03570f7,0xc421a858835abe81fb5b,0x4421a9d4de07f1fa4c0b,0x10c231a473af8216986b27,0x108231a42126df85b5546f,0x84431a05679c11db9a59f,0x4221abc2dff8d4a87a4b,0x88431a2d6b4f8069658ff,0x4421ac2054f1b97b6d17,0x4421b110fb4e76514c8f,0x4221ae4ddffdc4a36cc3,0x8221b2d6242976652697,0x4621b2e10b10f0c96243,0x4221ac1e1267cad6476f,0x4221a6d98cf48c1e309b,0x8421b11c7cddee3f035f,0x4621ab6b3afe2c2ced93,0x4621b1ff7b5254d8afaf,0x4621b2d7abc559d0ad0f,0x8421a9d381ce0bcdbca3,0x4421a8c524e951d6212f,0x4421ac57ac7b3a77cdf3,0x8221a6a4b09930aabd83,0x18221a59c30a1bb7f9c3b,0x4421b1247adbbce71cf7,0x4421b32a1142310b99ff,0x8221a1f8cbb3892f73ab,0x104231a335177ce309844f,0x114231a10536cac7cb8b43,0xc421a923596942e929eb,0x4221a5112a689680d99b,0x4221a847c776d910771f,0x8221aff020ad32274383,0x4221a5d18bfb478a10af,0xc421b0187bf2407de23b,0x4221b1c77914347db2d3,0x10221ae769f381f83194b,0x4421a73b6f1c003103b7,0x8421ad4dd05cea0f4d5b,0x4421a98805a5f10ece1b,0x4221ad4f4bec9f01957f,0x4421a542b699a6bae32b,0x8221ad6d94124466dde3,0x8621afec331cc9bd08df,0x4421b24d8f7f8c8b38a3,0xc221a97884a98aaa9b33,0x8421ae3bb0e23c453377,0x8621a64fb87b47b0ee23,0x8421a739b4e47efca1db,0x18221b38499534d8e89ff,0x4221a7ea1a39a4d8798f,0x411b383101160dc841f,0x18221a14e6ef660420797,0x8621a99bea6c7397c24b,0x8221a4eb7fa371998133,0x4221a91da03a63bbc70b,0x10221ad010da674fe34c3,0x8221aa0e606247ba4bbf,0x4221b10b9ad07794d71b,0x8221b2ade5b7d72e7953,0x4421aaceb33d056621df,0x4421aae5117c90fce947,0x4421a6e7b8f182aff6f7,0x8221ac95fd4fd5fc6433,0x8221a330ee12174a178f,0x8821a0c4e6767bbc2adb,0x44219118dfd6cd7af073,0x822180f3b5619f42c2a7,0x82219381dfdfde2021d3,0x8221883eb423f5ee98ab,0x42218afeac93ddfbf777,0xc2218f15b47d313bfd1b,0x422183d871864e752e87,0xc221920c15bece94587f,0x822186b8e6ad88cd6407,0x4221896acb786008dcfb,0xc421905a0a1e364a3cbf,0x204231808740985dbde01b,0x4621836d6d259c6d8b37,0x1022181fa9141c6505113,0x84218772a73de024598b,0x442188c121ce45cae25b,0x842190da6306a808a693,0x46218bb91ac75c9a8c87]
def a312703_9 : List ℕ := [0xc2218b6a08896d7aa4cf,0x442180b4bc8be02cfc67,0x102218c0cf7ae61b9a477,0x822185ea263de6c76de7,0x46218cc2499919477943,0x44218c9190f9f061903f,0x4221870e50ff84691eb7,0xc22181b90d810601a1c7,0x82218fe90b2d18b3e5bf,0x44218f66a3fd33bc53d7,0xc22186a6dcdccbbee037,0xc221845e623fb161129f,0x862188311d7a56969f03,0x1022187c85770d1f521bb,0x44218184dcd54bae4653,0x42219086bc7daf9a1be3,0x442190a5ab322c051edf,0x4421871ce5c659af1e3f,0x84218cfa03272f753bd3,0x44218d86d23fefa4271f,0x48218afbf08183274dd7,0x862187c21ee2cf5312e7,0x46218463210e765effdb,0xc119177b58449cd8c9f,0x422186af0abc8485eefb,0x104218ef56a5f8dbc5e2f,0xc2218c0010859dc7f15b,0x121191712bbd0b7fe017,0xc22180bc85b1231f7af3,0x422185f551910755517f,0x442189ae4347d8bdc72b,0x8221887290bc5296d1e3,0x442185f42ed30315750f,0x44218f50ecd5190f5e6f,0x44218b89092560e6039b,0x48218661a2285c6e4907,0x44218a2987bb589a9317,0x822183b9694cb5a4ea87,0x44218abf36526471737b,0x41191357cf484d4bcb3,0x82218a3925f1dbf1ae8b,0x44218b66cd00ba86c73f,0x44218048150047eed157,0x42218b9a142763b34303,0x4421882dd09e8ab5580b,0x41191c8e34742d08cc7,0x82218d16a2f797ce82d7,0x4421834e480e67ca5b7f,0x48218e129994063c4f3b,0xc42185836d4d85df1a5b,0xa1192ef61933aaa6d17,0x8e2187d2a17229f490c3,0x462183647983397cad53,0x211922aaed8da178ee7,0x482182cb579e3749b48b,0x21192e6b33665abfda3,0x44218f6cf02ffa79b9ab,0x42218196264d82f53c7b,0xc22183dd79e29017c473,0x1022187a71a4cce13ec03,0x82218de2059e5ed13dfb,0x8221885dfd32ce8ecab7,0x822189889e055c761183,0x21190aa8f8a203ac687,0x44218cd298655eb4e47f,0x104218a26a0ec5650d83b,0xa118d1ccafb8e0099a7,0x42218b2f03fd17e0fecf,0x44218a94bec276e4c807,0x611934a26e3cbaa5e33,0x462189658b9e9030c40b,0xc42181dde1d812c6ee53,0x82218657bc4fa9cd7edf,0x8221807ab8c1d16bfea3,0x4118d07dc45a7bdb167,0x2118f70c0bb451ca65b,0x4119321c3b0567e8c23,0x4118de480b6a0983bcb,0x822183cf3142704f057b,0x462185ac9d1a7dae3e37,0x4a216f6d5c78ee257fb7,0xc2216ecbecea34a2b5ab,0x442160bac7a047623f8f,0x42216b6e987924ad7fbb,0x46216d67c45b704f09b3,0xc4216299ac7dd1da613b,0x61173464496bc5089c7,0x44216a681f6e3f0bf68b,0x42216340dd20eb4c6fa3,0x862163ceba053c23f303,0x92216c39001a26001dff,0x442166d69327a082602f,0x442169a9a57f6a51af5b,0x4221669f22dbdde73b27,0x442167f31c2e8013501f,0xc2216412989c24566343,0x21171ebca3a9e696673,0x82216ea5d9e2f92d419b,0x41172abf682c3a927d3,0x442164e23e258d78b967,0x44216dd600118a6819ef,0x2117071eb911b0c27b7,0x8221668d7ee9336f160b,0x822165d350771fe1fe6b,0x21172b1e4e44e0a2927,0x442169545dba836e8cd7,0x82216a528dc2ef856137,0x42216cc5dc4c7e305713,0x21171f27c2dec92710f,0x102216193cf3a8034ec47,0x4421641566e6aa8af403,0x8221615a4110b18edf17,0x82216ea05e449471ee8f,0x2116cb517f786303777,0x2117354db492aedc027,0x4421693146800309cb53,0xc42165a01ccbe32960b3,0x2116effff99afb647df,0x4621667964da5e19a16f,0x84216013e8f7d06318fb,0x46216a919bfa24b4b667,0x42216693790429cc7f93,0xc2216d42647997ed2677,0x822162838546dd16b123,0xc116f011a379cc82cdb,0x422164d405904a05cdeb,0x42216229608a6ebddbfb,0x6117186840c6bf7fe27,0x82216ac258732b69fe37,0x462161dc3c6cfe37cee3,0x442163a660b6ebfc25df,0xc42166f0c42c742e109b,0x4221645a8b14af615abf,0x8221606f5d373b4ccf23,0x4117068e5f9a4633a4f,0x442169ea5f7ea5a25b87,0x502162bf601ff085a0df,0x411719da98d779cdbcf,0x211714c71ba28a9e1fb,0x442164b19ec2fab6350b,0x41170b9f80a1c3bb51f,0xc22167a5d8c0066f9c97,0x4421633e47d0295f729f,0x2116ebde79ad9f30a63,0x8116d7b8a0e73ebe5c3,0xc22161d7b6bc2697f7e7,0x882165c60aaffda0199b,0x8221634649e96af47857]
def a312703_10 : List ℕ := [0x44216176e7d63acbdd67,0x42216027ff7948b8736b,0x2116b8a85636e0fa947,0x2116d159a93bda4953f,0x44216910972cde170b57,0x4421698fee3742e05fff,0xc4216b5af10e0d4da6f3,0x4221626d1fb0e5dc6e1f,0x822165e80de68475d997,0x10221666f3e929cd7ddf7,0x44216a99fa49eed0bea7,0x10221638c2fc726e93c4b,0x4116b64ace218ef410b,0x21168df10984b4d1fef,0x822166c5a1bf39a7a54f,0x21173aff9e414364ba3,0x4821665f95c5c4ec0f93,0x2117364000e61da5c6b,0x82216b4bb1bf355849af,0x2116bb5d5fcda77ca03,0x1c22164ff31f9febb40b7,0x4116e183b448d619c5f,0x422165a0e11216127087,0x2116d1c4bd396df3eb3,0x44216a1d446177060e3b,0x2116bf303d634ef5ed3,0x4116bac2957119fb6fb,0x6116d27d5d17c4b5c33,0x411686db78f5cbf462f,0x21171beb005b2798a0b,0x4116f07ad803b2af6c7,0x2116cbd3f36d27d964f,0x6116bd23eff11c73de7,0x6116f5b3bb9a91bb073,0x8221660260abdff8d84b,0xc22165a9b0566b12c317,0x8221414230d52dc3656b,0x8221413918939e0f591f,0xc4214d121842acdc0687,0x411510e771212f7f497,0x822145159690d1b60da7,0x21152cd3be08ff58a77,0x41153eca27d83f07ed7,0x8421414b40d59edaa7f7,0x2114bee9925523825cf,0x46214aab1b7b4d1fdd33,0x4115215a5b78c04625b,0x21152b473580e79730b,0x211520179ab468a37c7,0x462143fb73718a26ab6b,0x2114e4834668f150a27,0x8421428560d50d3df547,0x822141aecd227d5fda3b,0x482149a68e5b1aafb1ab,0x4221429fa9921ef13017,0x21153a736fd3b3465e3,0x822141b82ef72964226f,0x4621434f008ab59ca3cf,0x2114fdebe7937ba44ab,0x2114ddb43779ae2c91b,0x2115114d350f7cf1d1f,0x21152084639dbbd773f,0x422140ffe3cfd9e4caeb,0x811523e552ea048674b,0x822141a94c22f0886663,0x21152962752e8ca28c7,0x2114f6c7a849d5d5483,0x1422142681bf598fcd7f7,0x1042147566bd9d1bb4d67,0x4821450b7dfe684aa4c3,0x4114dcf65c8c6b484bb,0x4115315afc7c8340d77,0x48214306b7396faed4af,0x42214840be032b43888b,0xc22140ebc39b3f2c6d3f,0x8221412737be034c209b,0x21153b14731b91da467,0xc2214885fb7bb5948593,0x21153e6c631d0057af3,0x2114ea99647d366221f,0x84214705a32f7bea2313,0x21153dcee21936dc3eb,0x8821462fddaf14c0fb9f,0x611498c20322963104b,0x2114cd85e0598d6d25f,0x211511b96dce011b51b,0x8421442842b3c2dd74e3,0x21148cdb9bd2d0a3e8b,0x462144dbb80898adac3b,0x44214476c868026b48f7,0x2114e20e3615d85d7a3,0x14221408444adc1a7669b,0x2114b61d81b7289d407,0x182214637c8370128f233,0x82214307fded52af83ab,0x822146dd460ecbcfa42f,0x41149b175012ca1e41f,0x2114d2c73857a39818b,0x1442141bca39ccc1a97fb,0x2114c9db1796d08e4ff,0x822142983b28db4f7cb7,0x61147edcb05bfbaa3c7,0xa11507abe70595a827f,0x41149b1132f9ce630cf,0x4421417f41c631b4735f,0x2115125363112eb92bf,0x4114fc059199c4488ef,0x2114aae34d9d6ca1e1b,0x4221402cece4f17d3f13,0x2115253e7608281d78b,0x44214107f960209c09f7,0x4821457c5be8d0d18257,0x8115288871183a9bd2f,0x86214451cdd46ea23c93,0x4114acdbbefe0a9268f,0x4221477553b7c6347dbf,0x611535193cede59b623,0xc22145cbb19f3346ada7,0x61149018951e413b5ff,0x822140cb753e6e3bf55f,0x211482f9317489c24f3,0x4114ce44326a64cf37f,0x4421421a55c1f068e7f7,0x211471bdbc9b46063d3,0x82214362d4af20e723fb,0x822140c59baed006c4c3,0x6114a08868cdb4c3bbf,0x44214073e582537e271b,0x822144c24d14e17415d7,0x2114e751e13f0667ae7,0x411521b5c6b7ac7cb57,0x41148fa419892e5dfbb,0x1c2214353ad30c6713527,0x6114fe53135eaaa5453,0x2114f43099f61e239e3,0x4114aaeca7545e2badb,0x211498986bef56961d3,0x2114bcdba8f0d5036ff,0x4114b045f3638794f77,0x84214658c5e35d846bd7,0x4114514b400a50214f7,0x21148aebd1cb4d076cf,0x822140dd045f29c3ecfb,0x41152876d46b4cde9b7,0x4114fed6cb30f7d6c2f,0x611471ed894f58e50c7]
def a312703_11 : List ℕ := [0x4221417ba432e40ec913,0x4114fdafac915ea9a47,0x4a21427f60f016c9bc6f,0x4114fd9ad1c9b909e4b,0x41152d3febc28eef08f,0xa1150918e981e709087,0x411515600e40a40153f,0x411452d3b831902776f,0x411441e68a5a42aead3,0x81149a102976e15660b,0x611541aeac2c735f2c7,0x411491940b5a2ccf61b,0x442144157cea70c643af,0x2114fc80f9c675e050f,0x4621421d83acdfc69aa7,0x422141ef428f0cc835fb,0x4114c98cdae3a2ee92f,0x6114c94f14fe4bbf317,0x211438bcdad13b409f3,0x2114eed82913d112fef,0x61146214553eed5bb53,0x482124046db327196a9b,0x4112b644450101da1ff,0x41126798e112b2f3587,0x4421204c555e9bb00deb,0x442128e7863491b4bbfb,0x411313acd3a181e1cb7,0x4421234f680a14096167,0x41129ea2481c6cd09d7,0x442125e8cb3a06c3c783,0x8221227336f5afaaea7f,0x462123f22a8126496fdb,0x411341765c2a6db10eb,0x4421222c9b2646916463,0x211291854aca721daf3,0x2113232a95b29c455e7,0x4112dc89ae9bef6b8df,0x2113377c7f90ef5ab67,0xe11309546695d188093,0x442120076e794f28051f,0x21125a03e2219b735db,0x2112f27a64085de1373,0x811289050e405eaea63,0x2112f3d0ffd1968f2ef,0x442120844a4e3ee80883,0x2112aab2fc03b52df3b,0x21127c56caf44b22ca7,0x211328af8b6b246cb1b,0xc42120f83b0b5b5ef34f,0x2113258b89e7eb2e02b,0x8a2122b2b7452fc7148b,0x2112a2d890682518147,0x2112b50ad825570149f,0x2112f078a2c0e1d5833,0x21125949556f8841e2f,0x411245a1d7ad778a2cb,0x211322987dfb8bdd537,0x411317ce619275963af,0x862120431c1863479edb,0x2112f36a669e3805847,0x2113089d5f3c4555c73,0x4112a3b9020aafd2b63,0x21132e1ed2811677687,0x21122d816a16677462b,0x442120b3fa9df9e810fb,0x611305500404a12a9c3,0x2112a08453f61e67c6b,0x2112d1ddaad1c1162d7,0x4c212253e55d16f41337,0x4221205224e69b9c0f0f,0x2112c350d96e9f3f72f,0x611340129e49e7bc517,0x41126fcfe537b6c4cbb,0x21133c134663546771f,0x4421246c6849bd3d7243,0x211293d1b47b363bfa7,0x2112754dbe8c8872a0b,0x84212441a85ca24dfcef,0x411281f2f7865b1df2b,0x211308d600700dd65e7,0x2113308b4175a7ccb13,0x6112dc5064de11fb56b,0x61130e6ea6021d54583,0x41129e8b856e2bbc837,0x2112fd68d4173df180f,0x442122e2335fe3fccb03,0x4421210467db48229f5b,0x82212103ee0ac9648a77,0x211306e4d8eed1f1a53,0x2112a5df873c8242edf,0x41125df286518fa1fd3,0xc42121af34cfda1e830b,0x211270fe9155ce2ed77,0x2112d191ae56ab05823,0x8112d8ab2874e3ffb83,0x4112f19c0b7863ee2e7,0x2112ac196dea48b93db,0x41129b336ebd92f2c13,0x411231c194e42f885a3,0x4112a81136f6572149f,0x41126fac60582b9a2fb,0x41128fa420649f35bb7,0x2113285e9963351f863,0x6112cd147f188cd255b,0x4112cbde32195ad9ef3,0x411240932a7f5f39d37,0x4112d5cdfcba4a4e50f,0x21130b3d450d687fd3b,0x6112318018f1c08126f,0x4112b9925678b415ebb,0x41127ca8562b0cc6f77,0x411251ac63c2a0690b3,0x81130cc6ccce59c2b47,0x4421229ad6643397c33f,0x42212192e5830081ba9b,0x133cec22c083d94c7,0x4112c6798363ecff2d7,0x411314f4be047daa9af,0x41125f2f097796a2797,0x41133e3245b4d63ebd3,0x41129b60e64622285ef,0x4112516d0535ffceae7,0x21122c777e4b79311a3,0x4112a06986782d8809b,0x4113103f953b030ab57,0x211306516e56da037c3,0x611241a5ce4de6cba1f,0x4112d9d7c655651dfaf,0x41127d93ca476bacb8b,0x4112679d771e78d93eb,0x2113167c1d3edc6ea57,0x2112698a36bae2ec803,0x4112348d71bb5ff6f63,0x41126d15ec846dd6093,0x411336a54462ad6d583,0x8221208f3ab6bedf2e87,0x411305faadb2607e47f,0x411228a0d2cba062a2b,0x4112c952acb026c240f]
def a312703_12 : List ℕ := [0x4112c1c7a2194cd8acf,0x4112785dfa4e922da17,0x4112fed368fffbd76ef,0x132e742a1026a767b,0x2112c7d4432d6f7d113,0x411282cdaf446652aa3,0x4112b3441fd9c80459f,0x4112ed698c4c8e2c36b,0x2112fae66cb803e2ae3,0x21133f4352169b9ef6f,0x21122f07b9efacb4ba7,0x4112cd738d74f611f8f,0x21131d27d0927f4be1b,0x21131e1ee268c63e83f,0x211287c0926d2613333,0x2112af0f8ba33dcb3d7,0x2113218d7119ee13f7b,0x211302e55660623fce7,0x2112c525f5fb3e733a3,0x41129542e617c291f03,0x61121360c0bec1a682f,0x2110693c16c398cc987,0x211120d5b607933d337,0x4110c6418b6d1dfb273,0x21102a3b7dd8a2ab46f,0x41107c1f938f3ae59cf,0x2110724b2fb77fcc2ab,0x2110c1d56e19c79a167,0x211073864858fdd61ef,0x81102dc67f3596f8087,0x10221026693012597beb3,0x21105b4b8171319a8af,0x822101e331fd58fad013,0x211055f44f4fb329243,0x2111414f1b180e718eb,0x21110feac610a6d7a0b,0x21113f250c9782102c7,0x8110b205bfef57b5a83,0x21109a26d75d3feb1e3,0x44210117f07f12cc6c47,0x822100479b4f94cb613b,0x41111b293bd6e930f9f,0x4110ce7d8deabc7feff,0x4111337744fec906c5b,0x4110716f8fe8b5602bb,0x2110b436363b06f7d4f,0x41110dffa8ecdfed043,0x21107e53ff81761aacf,0x8110c51005eaeb308c7,0x411118f57592e4a901b,0x2111169b53cdc542fb3,0x6110e64350324b36113,0x2110de050227e949b0f,0x21108b5dcd23ff7063f,0x8110faa1af6f4a25e4b,0x21107257ab28e01032f,0x4110f28a40cffdfdb6b,0x41109485e3c1522be27,0x1144d2b005ca80ddf,0x2110a999a1b8b87d607,0x21112248affba37a033,0x41106e346b9748fcbbb,0x2110fc1acbde1053323,0x2110ffdaa9df0bc147b,0x21104474375b929c5b3,0x4110853fd0cc1949f8b,0x4111330df566fc55943,0x21110db8c3c570e1c47,0x2110bbdf280b08b7403,0x41107409ae7e8a095fb,0x2110d65ef4a727daeb7,0x411122f3c4c46e34f67,0x4110628c922382c7493,0x41102a75a0032edd29f,0x4110bfe1f1d853e174b,0x6110d1d9d8a62356007,0x4110bd3dcebcff709c3,0x41100bddd9f3dd15b27,0x2110cb09a9038bf2be7,0x41108042595ab48358b,0x4110905845d5594b33b,0x411061325625fac8c6f,0x2110f9c2a7a86bd232f,0x21104701cfab59e04af,0x611075309617605d0eb,0x6110d8906a3118e57bb,0x211134ffba669c00e1f,0x2110425d7584b7546cb,0x411063f6ee945a19a83,0x2110da9511434481d97,0x6110b8ddeea7108f1d3,0x21101746ce927958bcf,0x21103b9644042cead07,0x4110981bb1d6022194f,0x211036e68808013d69b,0x2110111aba2d2cab29f,0x611089ffc79d26ae957,0x4110fb92d78ad5d9b03,0x2110be96063d994498f,0x411047e40e8d9ddaccb,0x21104e55d4ae671a737,0x21109c89ef1827b8a47,0x411114f8865d96ee9eb,0x81110bef3c89790b0a7,0x4110ea638819912f603,0x2110387bea386df348f,0x6110b6ab5260e9e60bb,0x21107e5947ba1efdd77,0x21110377333b41fea97,0x2110df32766eb92423b,0x41111e5cf6669a012d3,0x4110d781e7218b56afb,0x2110b302a738694b2c7,0x41109eafda9a3aea0a3,0x6110e760c2b583c3f9f,0x112b8296d1aabe6bb,0x11317ef01c3adf5cb,0x61103b31b50ce362a87,0x21105648a634e06a8e3,0x21104d0b330aaeadfdf,0x21107447f259d92ed6f,0x41106e9b78c9e2dadff,0x2111284f3f7c4b3840b,0x21105d57e09cb24d123,0x2110b742a5c78748dcf,0x1114bbafbe4475133,0x21107719c2d91b7765b,0x1126b6611166b9227,0x211029356150c32cf83,0x21103b01492cd9e0a7f,0x211076b41d29b9c2573,0x211102bc3b8a968d5ab,0x81106eeebb7f1fdba4f,0x4110f8436010202ed43,0x2110d4c27e57b75b657,0x1132bddff729939fb,0x2110753826ab41dff67,0x4110bea7ee2cf9b925f,0x21100ded74c01458893,0x41102a4449b3ad29d0b]
def a312703_13 : List ℕ := [0x1132830709d53bd1b,0x411101da54aefe952af,0x1141557b6f0e7a613,0x4110b39ee2d273f47a3,0x211095efc80d41f6a53,0x411053a6d9f8a1cb37f,0x41108e2674adf194e4b,0x4110e1c38be30e48967,0x2110d6feab3956aed17,0x112e72cffaa9ac0c3,0x2110f2689b53f47e3bf,0x113869dddd257d023,0x11281fca222521087,0x4110597f5dceb19cd3f,0x41107bc1d551bc802fb,0x21102e01f013a6b4c67,0x2110c4648a8a4dccef3,0x411095f7f659ef5d0d7,0x4110595221e4d979f13,0x111dfc5973589650f,0x211076fdf7e807c47eb,0x1104713bd032ac2a7,0x41102978325685d2ab7,0x1127148662fa2a427,0x4110cee7672bc96787f,0x4110ab4a1542f83de2b,0x113049a680f1b87df,0x11187469bdf985cf7,0x4110cb4721c3473e7ab,0x2110b1f9994d3b6d9c3,0x2110b1e52a051086a73,0x8110b023b583695e0ff,0x2110eef0693824b5a93,0x411038389ae943d3def,0x611042b9a759b527e0f,0x411017f7ffda4e3e63b,0x11468379eef4bab5f,0x2110d6e59b1673e520b,0x11374393603a68453,0x61107988938a73474d7,0x21105d3fd40cf13d313,0x411069561d3870b6003,0x21107c424274c4d6027,0x4110827470314ed7d1f,0x21100ec4e2f1772b097,0x21109606c254cfc8373,0x41108aa1c4ebbe8916f,0x21100530bab0bd184d3,0x113069a4d74a98ccb,0x2110742bd74bd2c8187,0x113be59e7cbd2b37f,0x113cb494833c42be7,0x11388f9fb101e25d7,0x4110a186be68448197b,0x2110ce5991a4b5a448b,0x211074d96d058ac294b,0x1123aa79fd8bf9103,0x210ebc9a5d6c8101bff,0x210ee4da5eaa9b1462f,0x610e060858226826193,0x410ee945ce33c6d6b8f,0xf2ce43c5f77b53bb,0x410efb6a3adbb2a5927,0x210ecd115d305e1ec73,0x210e8714d3614755dd3,0x410ed8373c889e233cf,0x410e6356a79d6f5b2ff,0x410ec38254aa0de4f67,0xf382f38fde3e910b,0x410e66752cc6abf56af,0x410f0390baab89ed213,0x210e955a42c03ffc33f,0x410e790ec67c82584c7,0x410e396c5887a4ba4bf,0x410e29ac30bfb49e27b,0xf40a54b66df433e3,0x410e5afaf9a1e243513,0x210e68aaa730d423b3b,0x410ef3581b158f2d24b,0x410efe5c44a61242307,0x410e2b784e92e85d08f,0x1010e70854a3b70c1cbb,0x410e690063ad77fa153,0x810eb898228bbd956b3,0x410e0aeb4962f575ee3,0xf44657b87e8ca08b,0x410e3fb54aceaf2a75f,0x810e709036e72a26a0b,0x210e737532882b3f6c7,0x210e0443d1003b85877,0x210e5ff88d60b22a723,0xf3dc8e458433ca1f,0xf46e2643861e2283,0xf419c92606b2c7af,0x210f018c5fbfa0a7de7,0xf1eaaf097451bb9f,0x410f01f54378fbcac5b,0x410e608c51268944b17,0xf02ee3d601913437,0xf3c6151ad22f922b,0xf1986a8ef6a87ce3,0x210e473f2d5ba48c40f,0x210ed9702b556ac4b4b,0x410eb34dc611845ae67,0x210eddff09cb2eac0bf,0x610f0eb0f5336996fb3,0x1010e420c35633b841af,0x410e71d61bf83e20b43,0x410eb81bb856d8241eb,0xf0b9ac1ac6d3419b,0x210eb42b75cb3bcf693,0x210ee337dce3f6ce8af,0x210e8d9faf559ca94eb,0x210e7a7de68aa267c17,0xf1e16a650e936bc3,0x210e19ddaeda85e4ef3,0xf3c611c348eebcef,0xf27ac1c1c6cf9527,0x210e2fac101a04cd853,0x410e7b3b91bf1c67a4f,0x210e74a0a7d125785f7,0x610ed20a6f3fa282493,0x610e933f809efccddbf,0x610ea7760aa4f31bd4f,0x210e9f9af09baa9b77b,0x210e114c0ea419ecf73,0x410e90db5b68abfb8fb,0x610e8255eaf0397c9b7,0x210e0ffe06c2e904793,0x210ec8be8456cbe82ef,0x210eb67b4055cf26587,0xefb7f224e7552cdb,0xa10e702cf119873d30f,0x210e5433d28d1cdf4a7,0xa10e099ea1008a64307,0x610e087466297017933,0xf49353a84a83d05f,0x410e9b4f6db2c48df0b,0x410e517e8c219e88f4f,0xeebc2edbf4fedaf7,0x210e71b615153cd249f,0x410ecb582be8ef0febf,0xf482c0aecdda4a1f,0x210e6143043ab3ed9e3]
def a312703_14 : List ℕ := [0xf3cb3af27bfc4eb7,0x410ee89d16cf1bd2f63,0x210eef5fab7ffafee5f,0x410e6d01283e17455f3,0xf08a2e2be397c9cb,0x210eb19aeec31f4c043,0x410ef5bbb178c3d9cd3,0xef0b79d18a04582f,0x210e924c94f6d17e81b,0xf31f2cb7af06bed7,0x210e5b746b801d70883,0x410eb03f6cf8321c18b,0xf432759b3f6a130f,0x410e43ce0b54a98ae73,0x410e42ff99e2ed79457,0xeea364ccf593ae03,0x410e2d4530c247f2227,0x410eda9fd381188571f,0x810e9e6f319a8afa697,0x210e41ba74f576fe173,0xed344e57a3367ad3,0x410e4a895d6add7e863,0x610e64064e90f272323,0x210e8f5b595d3797cd7,0x410e2260e9ee97ab32b,0xf3551e6c11c3dde7,0x410ee8e866d6c787943,0x610e53cb0df8551dfeb,0xed4f1663377e512f,0x210ec18307ee5a845bf,0x410e2b6145303d96c27,0xf32ede978fbbec0f,0x410eb4f9c5f8618398f,0x210e252cc02711e0727,0x610e14c0c7704eb0653,0x410e8e752ad70bc0bb3,0x210e2b249857e4f6adf,0x810eb7930179e327743,0x410ec7ecf5b11a82dcf,0xefd1bdd6fa7dc293,0x210e71ff4626e43f177,0xf1e89778230c131f,0xf2f136a6c9ee42e7,0x210e11eef3191d538eb,0x210e4ba40e488f1f54b,0xedd4e6123936c817,0xf18f0b7bfe6dad37,0x410eddbca26b5cfb26f,0x410e5ac90d20994ab9b,0x210e17c98c86815a84b,0x210e62a464184649733,0xed1a13461bd692bb,0xf088c9983f2b9223,0x210e1eb320fd0be614f,0xf2d567f6dd61ccb3,0x410e1e66c3e1d2fdcfb,0xf40b81772b6ed00b,0xecacf68881c490f3,0x210e35fac5a8e7dd523,0xa10e24ad6d2bf6614cb,0x210e586eabf812779af,0x210e8f75808457370db,0xeffa0b34a630bfd3,0x210e0623ef585ae4cb7,0xec37d874e90ee563,0xee094949d17578c3,0xeca30b66953c93f3,0xee04b37e5bc9831b,0x210ea7ace37c1c59ee7,0xef4a129d136169df,0xf0bd9ec7a236fe2f,0x210e780db81a52feebf,0x210eae7fcfb931f0e6b,0xef7146240522efaf,0x210e76930196bca7c47,0x410e4f341e43134aeff,0xf2aa22e5714b1b63,0xefa18a115f991dc7,0x410e946dda772700183,0xf4649b4081e854bf,0xebb488de12938c1b,0xed58fa86e28dee53,0xf0d8567098c59ea3,0x410e48c8057f131bd9b,0x410e3bb78dfc9e6199f,0xf43b6b3db9cfa133,0xed7e73d37d546a93,0x410e4438cf13e1eb3bf,0x210e5a6b684b61e7f1f,0x210e0b576185886a6e3,0xf371d539308fdb6f,0xeea3f04674cfced3,0x610e45a0762c3415463,0x210e941d098a3691997,0x810e37eb0d65a47893b,0x410e494fa06bc999ca3,0x210ebc9e5232174ed2f,0x210ea6e008416af82c3,0x410e8806f16b92a854f,0x210e640f3dffa7a9d83,0x210e7b83e21f445b613,0xf2896ef6b7f7bb93,0x610e2df5017ef3bdfe3,0x210e427daceba954e73,0xeeb26df7c2f8699b,0xf1aecd49ad131567,0xf37b43e77fcca413,0xec9c20f92bb6f93f,0x410e19de08a119f65a3,0xebe0286d31bd3d5b,0x410e0e9adcfeff930d7,0x410e9578cdbafed2847,0xeba88441c8713aff,0xec1a1579ed762ec3,0x810e765ab5e0bfdfb53,0x210e4df75bc80a735cb,0xf1de82382abf98e3,0x410e40b2e6652ee3897,0x210e84794c4035d273f,0x210e51b424cd194bfab,0x210e0daf01afa7f9d5f,0xe9186c5d9b29a41b,0x410e76d329978029ad7,0x210e233738efaf643b3,0x410e8a3a58f497c53e7,0xf21055123b25d513,0x810e3e3b459d0aa5f0f,0xedcdc4dde0f615eb,0x410e1170f5c9857c32f,0xeb3a82ddb0425f6b,0xf273d049cc3e0783,0xf3cd38f16d4edc2b,0x810e5056284e1dc6ddf]
def a312703_15 : List ℕ := [0xeba60d3897d56817,0x210e481c3c7f3692c77,0x210e6d775137160dc53,0xec5fb6ce09191e4f,0xedb638d5cc38038b,0xee871588af0abb9b,0xf0bba4a29705da8f,0x210e5c62bcd210835c7,0x210e32b6832ead285f3,0xe10e461d0fd83018d1f,0x410c92574ec3d7c11cb,0x410c1ed9c149629a43b,0xcea92cdd5b2a81b7,0xd08196e360cfaa63,0x210c0b2b9796dc1ed5f,0xd1c55aff6174ff7f,0x410c8338b0d79473fe3,0x810c7636f42b2382edf,0xcf569ea3f50af98b,0xd0ea2bc8cdc9673b,0x210c6af65723aaf419b,0xcef117143a178533,0xd1cf443db5b4deab,0xd40d56ecf23a40af,0x210cb9148cc70e0f947,0x210cbafaf31a3358973,0x810ca945b54e62333a7,0x210c68002955c5d5ef3,0x410c4e693ea4d97c4ef,0x210c42e0f9624bdfacb,0x410c0f075715c65f90f,0xc10c717ff9216618bcf,0x210c21ee0161be5365f,0xcdb0f5ac92820717,0x410c2d2ce8c7c377fef,0x210c9044eda6d9f177b,0xd3b05b499f83b8e7,0x210c5a171bead5cc8f7,0x410c564e848ce4eca9b,0xccfdfd4b27933157,0x210c8094cae18b3882f,0x210c6ed7305f6bfb98f,0x610c4c3080b0212eb27,0x210c817d2b929665be3,0x610c475b6d75094acdb,0xd122363f22f68b97,0xcae529ad37cabe47,0x610c37a538c23b5e3d3,0x210c877ae2366141203,0x410c6589820b3c220ff,0x610c7c23a7aa463542b,0xcadb9467b7c44243,0xccabdc621d0282f7,0xcd823e85a90a7ed3,0xceca5169fd057a07,0xd286978ee2611efb,0xd10a8d8a818de7c3,0x210c3fda4ae045502c7,0x410c81273cc4cbdba6b,0x210c371233ab6f4a21b,0x410c4abd121184014d7,0xce5cfe56fa5be07b,0xcbe5f80ea233c1e7,0xd431892ccb80cb13,0xd2247148e33a150f,0x410c925a973b0aea873,0x210c473df6edb7109cb,0x210c9f7154174049dbb,0xca9021b10ced69af,0xcd4fe6351e319be7,0x810c954174ba863cd9f,0x210c5c6a52b5bd9bb0b,0xcf36edd1b3cc63bf,0xce5321871f63a97b,0xd1d8fdb5a16abe37,0x210cbcf9439f042620f,0xd3d03734a5785f6f,0xd26d5ea8d908489f,0xd0ff64daa5f0794b,0x610c349786717d75207,0x410c28c5eaa2d29c9ab,0xd2f3f914b53d13c3,0x210c5b7723d9e9d078b,0xcbf0d39aa48b5f9b,0xd0a167221ab73493,0x210cab19935ca8f71c7,0xcba29adce4c9111b,0xc9dc89d3f8b1a8b3,0x210c56820884df142af,0xcccca7f8001002eb,0x610c0e895b111639a9f,0x210c653f4e1648c30fb,0x810c4daadb8717d0617,0x210c91ab05a22825aef,0xd0d278659ffdaf37,0x410c5643f97f105f2ab,0xd0e53dea78bb34c3,0x610ca729999dae26bbf,0x410c4337f7190636887,0x210c18588a27f42b57b,0xcf9ddd4b6047e757,0x410c78622ca126f1fb7,0x610c811223e98bf7a83,0x210c6f4089e2de8aadb,0xd1b73b6f3b69810f,0xd02378eaada6913b,0x210c900d2a993799beb,0xd3da3c90709b42a7,0x210c1767be3aab15f63,0x410c7511af2afef75f3,0x410c770e5ffca3c554f,0x210c8f86604c4c9e3df,0x610c4ce58f690447cf7,0x210c0af0e6455be602f,0xcdff8705a489f677,0x210c877e9f6b7fe1d23,0xd3cdee142e0a023f,0x610c2d5d8a26e05788f,0xd1d210ada3c778bb,0xd1b854419ba98bf3,0xd3e70705795b671f,0xd3ac4b94c43fd087,0xcad65a0f6cbbee43,0xcb9b1bbfcdcf5033,0x210c92a2bbee899575f,0x610c2b28bfae49956bf,0xd23e7caed0bf91f7,0x810c673deacd02fbe57,0xcfb9730bb8fc477b,0xce85a10e8e527dff,0x210c84a45dffedfa3b3,0xd1dff45d1725cf97,0xccb1fa55fbb93743,0x410c7810205e2ff4707,0xccd86975f86e0bfb,0xd055abbf8be13133,0x210c13651d8dbde5c5f,0xd15613de9662876b,0x210c80d88915a058f83,0x410c74af57df43b0a37]
def a312703_16 : List ℕ := [0x210c12a7f845bdf2f57,0x810c2a613ec307c515b,0x210c464596b51de7817,0x410c343cd3a17f2cf8f,0xd1c4be78d6f1e927,0xcd8182458681521f,0xca2374a01c81bc53,0xd0f45dc144fa64df,0xca2039a49bcf8fcf,0xd3f21cf9ab1c6a23,0xccb2f9d7c97c38e7,0xc86a9be810a9ff3f,0xca11f8df230087a3,0xd1c1536b1a1cfdb7,0xcefb14f1bab230f3,0xca100519da32406b,0xc927e8b6c6864327,0xd3566a0a917b967b,0xca102c792dce3fe3,0xd321ecf6e1564603,0xa10c4b01b0e090e10bb,0x210c0c16e1c34e00887,0xcb483f8f680cb2b3,0x210c338a9faeced72e3,0x210c1a3eba953a09757,0x210c64b9522053aa8cf,0xce1f4d337b155067,0xcdbe350a9c068f5f,0xcfa02f4aea888e0b,0xcd282f7d81781b23,0xced259606d475a1f,0xce788a37eaec4edb,0xd1d5c4abf1dfb713,0xd18d06946e9b403f,0xd39527a4ff7308a3,0xcbf63ffe8fe79f9f,0x410c00c9603023c4c4b,0xc997f7c79695bab7,0xc9a27bd2dda379c7,0xd45787db5ce6a1f3,0x410c1af3b5c7cf1296b,0xcfec8befe329abef,0x1610c33082523e8e9037,0x410c09f68d7ec7907df,0x210c3d8e2e613eb180f,0xd0b3fb01b70bb83b,0xc8eb65e4a269f29b,0x210c0442b5fb3964f4b,0x410c5c9b4f6487fc407,0xd0f081bc26690633,0xcf263f44459c6a67,0xc9e57bfce2b5e4bf,0xcffa3a7a85a8ad8b,0x410c5ba5bc46c71c70b,0xd11ddd262f6e83c7,0xc85f3da205fd07f3,0x410c39c023cc4f92423,0x210c6cd5f667bec26d3,0xd1c5cbf48ab6d54b,0xd41042ebb8adc017,0xce1e0ca8d29f7fc3,0x210c0a6e71b0e8ecf2b,0xcc9bc1035d18a9e3,0x210c39a807669f90de7,0xc5e28db73e9b6733,0xd0df5ae13d84cb67,0xcdcb337fdc1ba093,0xcfa5f43a121729bf,0xcd89ae4e1e486b7b,0xcaab9468fb67e4b3,0xcd50ea93534da837,0x210c496620fb6a9768b,0xd03ce3e5a9b8feeb,0x210c0fc542df0db1157,0xd2610caf45af8a63,0xd4275f15146500db,0xc812aeb50dd6c70f,0x410c0e8c227e46918a7,0xce2ca99df9925dcf,0xd186e824ab48045f,0x410c3be4fffafad4117,0xc6ffa3c2554c35a3,0x410c6c9e9b9e3cc5067,0xcc657a55e63b6993,0xcc97c7f9c85a0323,0xd512c4073c3b65e3,0xd165da5c2be357eb,0xcd5b946fbf7d66a7,0xcc6657e7d8cf06b7,0xce4559020ab3f363,0x410c196c891b1e73e8f,0xd1e0a9484710191b,0xcdd47d53d305fa87,0xd21d6c0cc6631ba3,0xd0c86f77e2bcb407,0xd4157e11e84d602f,0xcff8ea51e1f6915f,0xd1227ffd784940c7,0xc7de4ec8191dc6d7,0x410c07f5734ff3ce44f,0xceb320768a5d4483,0xcaa6314ec5abca03,0xc57fe3a1177adcff,0x210c00a820594376f2f,0xd075cbfa3ac39e5b,0xd108daea1b9fd517,0xc7f707916b872f1f,0xcd1d72a9559ab697,0xc930968cc4e8b243,0xc80e21eeeb1cb7bb,0x610c16573d1239818ef,0xd3f8e63ab536021b,0xd43cd12dae74d787,0xd21f78cf9aa599f7,0xd075a81878c003eb,0xd35af72a0cea892f,0xcc07c2844aa721c7,0xcda876746c6a35bf,0x410c45c410800749027,0xc68f430df8d9cc7f,0xce49901d17b4880f,0xcce375c04f51d347,0x210c69fa098be449303,0xcb542f44aa49075b,0x210c22cfc4450a22dc3,0xcd20d1fb180e1727,0x410c0dbc2640ec8fccb,0x210c31328a535b6f18b,0x610c0b117965507dfd3,0xcdfecf5ca7f431cf,0xd1828337ecdc0e93,0xca3aa17368baab1f,0x610c229a69fdc69b93f,0xc86c51b4fb85afa7,0xc40c2ad65066066b,0xc62e8b159071e927,0xd05e597e74e6253b,0x410c3104953cc5d69f7,0xc492079c24a6beff,0xcd2b11891e102cab,0x410c392d31c19edf717,0xca6376dbf8d0fb77,0x210c55fb8a3834fec43,0xd388eb02b08fbf03,0xc65f32a6e104040b,0xccbb5bf5814e68cb,0xcd84e223ec851d9f]
def a312703_17 : List ℕ := [0xc459cdbbc45834b7,0xcdcde4b2ee80b517,0x210c23aae4378e3a7f3,0xd4511c884f49d71b,0xd241a2b1ebdb808b,0xc47882179f4feebf,0xd27fd611c7d26877,0xc60eae0b1214126b,0xd3d3f93baa4b8e4f,0xc5a23619918cd9b3,0x210c28d897597c8e047,0xd42b3c5cf76ef873,0xc8cfcc04b22e59fb,0xc53fb8b4fa2d6dc7,0xcf76a7e629f612bb,0xd50f7af7b9cad5f3,0x410c43367a48dcf4583,0xc8e3bfee97e1f07f,0x210c40ca02dfb462ddb,0xae64d2b9fc24b617,0x210a48dd6e0a09e6ed7,0xb22929001332452b,0x210a546bfa77456119b,0xaa0afcfded1bae03,0x610a03fb4d2c55842e3,0x210a376657434b2b3db,0xaac556ac6e7c2903,0x810a32491e13ec101ab,0xb3d2a8a5392a6863,0xaacc617efb6e20a3,0x610a4f03f64278665fb,0xa7e1ac9690d7092f,0xb2189960486b7dbf,0xa700aca58b2d291b,0xa9998f1cfe55414f,0x210a59f83f736919a13,0xb43e6cfd1e3e1b47,0xabfd058e120d9773,0x210a033b83758bad41f,0xa9e9c19bdc3a60cb,0xb4e941a32ac0dd87,0xabe47475178ebadf,0xb127ea54fe2c8f43,0xa10a6eb48520c4b6c6f,0x410a1b140121331ebd3,0xabc507dd93e77423,0x210a10e3519630bbeb3,0x610a425c2f5ccf7dec7,0xafc6f8b03a4f7283,0x410a1f0504a6360707b,0xb1b69aec8d6a117f,0xb38cb5437c085137,0xa9803cdf1bbb7b13,0xaf2f1fdc9984a507,0xaeab83f76a3439cb,0x210a2e222802a3b5cb3,0x210a2093f8ce58074e3,0xa78e95f8a72c33df,0x410a22976954d81b043,0xadb3ff084aedb4fb,0xaca65dab207bb80b,0x210a34b37b463ae2677,0xb4681b565b3ac2d7,0x810a439b34bb6329083,0xa60e2e4700616f0f,0x210a2352e4511b3da3f,0xaf919db1215b3563,0xa888a3f39d57e36b,0x410a2aa0c2a4c729973,0x810a1f5eae3e4626b6f,0xb2a49c421edf5c67,0x210a12ec16c027f6c17,0x410a52229d24b26f64f,0xb024975612b59787,0xb32fcf73a34fe43f,0xb0bcae2435ae6feb,0x410a39b8d904945fdfb,0x210a26ded17a44e02b7,0x210a278196cbcfeff67,0xb0a92c5333639d1f,0x210a0b06f1c781ffa13,0xb31de583bfce05a7,0x410a2e40aae351358d3,0xa4df3748134e8807,0x410a1f32aa9cabb61b7,0xa9fffbe85b84cb27,0xb1d4509ae9b86653,0xa79ac0601efe704f,0xaec8a34d25c7192b,0xab6361e8dacd8edf,0xb00baf7eb7c6a933,0xa81891ae22ec872f,0x210a33cafcb76236423,0x410a025131017b0a31f,0xb2724d860882334f,0x210a2e26cd8017cb08b,0xa644603b2d017947,0xb02457cbf2f7093f,0xb28ee4391b27c6fb,0xa98ac831ab4d378f,0xa8410424b3c40af3,0xa8ca21bd66ffdecb,0x410a0969cbaf5a5f907,0x610a2d4a07e6bc13733,0xa88a40e2fa2bd2c3,0xac412025808979bf,0x210a00519e0868a6bef,0xaae889b5ef612d1b,0xab058b27c1ca8753,0x410a1040dadd494968b,0xa6c4cc2634a38cf7,0xaac30ba66e022b03,0xa8895fa496efec2f,0xaa0156f887bfef5b,0xa93304c1a3cec58f,0xa6e261d35b42086b,0x210a39b95a0ae8e6eab,0x210a06aca00f919f977,0xac7567022230b82b,0xc10a3df30e9d2b86833,0xa6ca0d77f915a75f,0xb102953b56d86bc3,0xa8f66170751686bf,0x210a11a72708dbdbcd7,0x410a42c763604db947b,0xaa360e3cc0937137,0x210a569f7b9b7a53027,0xb11082d6cc859897,0xa7ceb2c16fdf31a7,0xb40537e310ed27ab,0xa98bccc08ddfec0b,0xad303406dd7191bb,0xa9c8292822397e77,0xa68ee982f084d2ef]
def a312703_18 : List ℕ := [0xa3f5e30c42f5712b,0x210a39002c1c300b5af,0xb180c6687ed42f43,0xa9661fa45bb0563f,0xaacf204f13cdfbf7,0xae36d680d438ed9f,0xb22efcc718986dcf,0xa6d2f9bef4441ee3,0xaba0f75527834813,0xb1d37cba2325b573,0x410a0d42e7aab9a576f,0xb2dd732e90e4de07,0xa725b78f113f46cb,0xab1bc12c0677b1b3,0xab56f9d2f9b039e3,0xb08c814943d2739b,0xabe75b9d14f371d3,0xb2d8b3be0d3e65c7,0x210a48b1190d3c55f77,0x210a0cf9c8a0de3d223,0xab4d9d09ad7f711f,0xb4d5b9fa63b83cb3,0xaa32e60668da52af,0xaab1f43adc8977a3,0xa8a109c8f80c9da7,0xa9623d8b73464db7,0xa742a6dc3406277f,0x210a23dc42d14abfd2b,0xb1648edf4f1bafe3,0xa84e1c70e2bb0e73,0xa2926370f134f99b,0xb157ca017a03564b,0xb4f031e18b9e4d33,0xb3bdb88ce2662bbf,0xb434dcdbda224caf,0xa5caa50d6d082e43,0xaa40277804a5a53f,0xb312b48111f6f3b7,0xabb4a6df74421b23,0xab01f0425df46cd7,0x210a110df38672ad683,0xa96db681bfbe3197,0xb0ce3d155d16c53b,0xa457a6f202c2c5d3,0xb5361e0a2af7f427,0xa73cca770f124d6f,0xb2c9c48f54b5dba3,0x210a3cb293462779407,0xb1e71ab17bc59fab,0xa45b9c8cd763e793,0xb2f5c81145ee9c4f,0xa3c895037ae8ea73,0xb4a811ef1b8eb5eb,0xab63ff486cb180a7,0xa47e68768bdb88b7,0xa482047eac8facbb,0xb29ba589fcbf960f,0x210a446d6834ef9ce3b,0xa9329f00c1524ed3,0x410a30f64eb2c276a07,0xace5c8bf1b9cb87b,0xaedb3b843c26b38b,0xa70ab59cc09cc4a3,0xb02483a8dbeb2003,0xa2b21176d7289093,0xa7da665a87abfb7b,0xaf5ec98c1ae7a437,0xa88c17694cf52ddb,0x210a14d68d50e45bf47,0xac28f44104a4b56f,0xb3943b682fdfd95f,0xae2d5b11b0c075bb,0xaa2f8419fcf01eef,0xa98a90924239c4cb,0xac1e62212ae96d87,0xa5a3d10556dc2bf7,0xaac89fc101097b07,0xb2e76330deeb745f,0xa54847a831f7f7bf,0xa486271bc4e8631b,0xb5689ab685d5db83,0xa6604216711fa60f,0xa209b7fd268465a3,0xb34c738fe1babbff,0xa6acbf9ec4e9655b,0xadba69641c0a3817,0xa2da2a4a8ca3e943,0xa976137821a8edd3,0xa7472a54ab6194ab,0x810a25015d647df8f67,0xa35ee47f9d51f623,0xab486c910fbf23d7,0xb441843962d92e2b,0xb4eeca4b5c71b8e7,0xb3c8bf4c9bc69a9f,0xaa6a0830865688fb,0xa8d7022e2ec91633,0xa2a218e694f9982f,0xb42b871e40a91c0b,0xa723273cb1b5e327,0xb01ef486bd879737,0x410a1b5b7e0d29c1be3,0xb273d90fe136a33b,0xafaee53626931307,0xa60899bfb03ceaab,0xae6471ccd975ee5b,0xa332f030d1f5108f,0xad0f27f55c26b177,0xaa2f5692ff8d7153,0xa4eb7bfcaae4c34f,0xa4a747b5a3e3c243,0x210a0ffa85837750efb,0xa58e355c88800dab,0xace20bdbf7f6d723,0xad6b1df5d75e921b,0x410a0dea5e1395145e7,0xad2832e172c47b13,0xa9e7fc14270204a3,0xb3203bccc6e6204b,0xb274e4fd572d51fb,0xa1ef2186c2b3f3ef,0xadb467edbd067027,0xb285ad692724440f,0xae91baeefff86c3b,0xae037fecb965a0f7,0xb0386907ab72069b,0xb151fd9af079c1ff,0xaa250bbe1f249233,0xa0e528c049cb8dbb,0xb17a0f40ab710253,0xaafaad9021257987,0xa4d7752cbdc602df,0xa8233e841e3669cf,0xaca86fc977ca33f3,0xab942d03f35daf1f,0xa65e24503fa65fcb,0xab6571b1fbe24a7f,0xa421137e2fce609f,0xa4effcf9da9dfad3,0xb4c0d31bb94a2e07,0xab7a4933ae112863,0xa53f3383f9bf56f3,0x210a278cc7fad74be1b,0xb0dc93dbf4957de3,0xa57dc2c23fd029e7,0xa8f3d8cc0678ab67,0xabb2cd588c87b96b,0xb4297d2abeaf91db,0xb0d2ced8c0f75347]
def a312703_19 : List ℕ := [0xa39126fb8a3fb703,0x410a0e358aa4a4645ff,0xa79b8244c644d663,0xa10a0a549d70479dcf3,0xa61e05c173e1e483,0xa42ad6c6f135b4db,0xb548a2e7e89e7397,0xa3d2a325c93994a7,0xa298d60c143663d3,0xa5627c388d1b25cf,0xad54127079082917,0xa924897f0a83870b,0xa3e5d4447c4f14c3,0xb05649b001bd671b,0xa66e17c6423edc2b,0xa,0xa80b086319dea09f,0xa612b2ac79aa5433,0xa2bf3e9b36865867,0xb1e61639559bfd93,0x210a05baf5b6183d2bf,0xb0e877268e8e826b,0xb0a571a8f6f3becb,0xb11b6c925addd937,0xa112f90894aad7af,0xa70eba15bce5d6a7,0xa99f4be595690803,0xa,0xa8ec95b46f1222bb,0xb0e2bc872f4e3377,0xb0a1ec6ef72cbe87,0xac5a2388191de07f,0xa2b65ccff828043b,0xa,0xa30414d14b20055f,0xa,0xb46f4f939a70cf37,0xa,0xa164a6a006599693,0xb3bd49f1adfefc8f,0xa4ec9a22b0e01b6b,0xa992a0951f39c7cb,0xa,0xa90d47b13319dae3,0x810a0548317ddd58db3,0xb47d7b00214aebaf,0xa,0xb0668311ac7867eb,0x210a046db892e0e17cf,0xaa76f135cdfe1333,0xa31ec02c6ba4a92f,0xadac0c3244fab16b,0xa,0x210a06890875cdaaf47,0xe10a0354c5a8361816f,0xaecc37b8c7f9369f,0xabcdc8753d74e74b,0xb4289a9b7f1727ab,0xa98d83fc05a8c1c3,0xa5b547ac368aa0cb,0xa86d793204b9b397,0xb10f172aecbe1a3f,0xa,0x210a0664b3f661a771f,0x410a061cc998b544783,0xaf7201e41ef414af,0xa,0xa236ddaf6b7350eb,0xa,0xa361323b6184a463,0xad4293598180e15b,0xa899e3cfe8b6c283,0xa2e0a2fff666272b,0xa,0xb3576c04a779e2ff,0xb4caf6fba6e0eac3,0xa,0xa1a4adb08fba3a23,0xaab79628f593b347,0xa,0xa903dbde808ceb93,0xa,0xa,0x410a0601b803298e913,0xa65dd71a42ff9f3b,0xa,0xa,0xad6a9dc1863c20b7,0xb1a1dbd465b14c5f,0xaa39f7634e67b553,0xa1a1df7c1fe5623b,0xa386f756000ed5a3,0xb48b2c531727d22f,0x210a01e15ed8397066b,0xb002c7bcd387ab23,0xa,0xa2cf15ec3cda2faf,0xa,0xa7e935ea27d79c73,0xa4ce6958fa551493,0xb18efedc16594c43,0xb2e5b4de6d15bacf,0xa,0xb130bf49de5b7cbf,0xaf32fcfa8b5f06ef,0xa4660271794f927b,0xb405e1568620d513,0xb0f88b8f9c8bfd8b,0xa,0xa,0xa26d02f8ea3d73bf,0xa677a5217eca3f6b,0xa,0xa,0xaba002b03e4bc947,0xad9d46bd5e3b6d73,0xa,0xa,0xa,0xa,0xaba81b4bdb3f4bcf,0xa,0xa,0xa,0xa,0xa,0xac3152621aacb4cb,0xa,0xa,0xa,0xa,0xa20a8879ff2a530b,0xa,0xa,0xb40ff371d024b2e7,0x83e9e02efaf762fb,0x8f2eb685e156360b,0x8e25e5f011d7597f,0x8b9f6ff0ce33fe6f,0x8d43f3a2d26d6b9f]
def a312703_20 : List ℕ := [0x88f629b0c140c027,0x8fbd80163641be87,0x21081180a22bfcd28b3,0x90fb709eb0fe256f,0x83c78df5ba0e90d3,0x881923dcec404157,0x915538de0ae81cc7,0x879c28dcded34123,0x8e99c77310e1ac1b,0x86d7872b1bcf6ad7,0x8c7f6dec02797cdb,0x8eaca8f56d5a3ea3,0x8c6e511553684fc7,0x8479c7c39b639ff3,0x8901f132360faa27,0x210832e3de3aab28153,0x91bdd92eac56427f,0x8bf542f0c7903ef7,0x8a48e1a801d68dab,0x819cfafcd0462387,0x949bce1423c14803,0x9438835ebfc7ff67,0x936078222467c87f,0x8df97323845545db,0x2108083cd146857b8f3,0x8ffa45a59635f327,0x88fa0277b2bbbc4f,0x924722cca31fad2b,0x81b287e9aebf13f7,0x8c890a8c1845daa3,0x8ab91fe842a0db2f,0x8b6a80234de6f97b,0x93392bc1d810dd3f,0x8667efb41d7a6973,0x8b80a2876a6a2ceb,0x87930bf03af18193,0x94165a15c60d3ef3,0x8eb9220fccd0d2cb,0x859d127819d66e83,0x41081cfd80757f63d0f,0x94f0af0b12d809f7,0x92b60ab118bfd507,0x94be4d7817e7eb63,0x8e52db97d9a8fa5f,0x8,0x83a6ebc8c81d211b,0x8592bd5fdc00f62b,0x8,0x41080c5e1f58c233157,0x86003517ed931f27,0x8f5ec275077de8cb,0x8ec2439dfb0b74db,0xa10817a504e8cd3f397,0x92586751a6bfee47,0x878d669ddae8f273,0x880ffc23f35918b7,0x840efed958d2ec33,0x8a0f4dc816a2c35f,0x41081150e06ba7d88d7,0x95a34cd46c0b7137,0x8,0x83d25afacec1cca3,0x41080dd3f018ccaa803,0x919e5c25d55b42bb,0x832dcb472771756b,0x8fb24a8ee4e6651f,0x927bfb2191e4a373,0x8d95689423b8dd6f,0x9467b5315a2dfcd3,0x8,0x92cb0706feb4a677,0x8a70819a8efef01b,0x81a1e00db6008d87,0x8,0x948b36c178ba04b7,0x937243bb3815fb6b,0x80b804017630cb83,0x810769c9cd679c13,0x8b3f267f2db9914b,0x8,0x8217512647b7ebff,0x916d4d5cee9d555b,0x8adc09c504ed3877,0x8,0x93a0e34a4f6e3a5f,0x957d07a7c7423183,0x8,0x8,0x8efd80bae1cdddb7,0x8c76d29329177b5b,0x84a30be6be75b46b,0x9303d4667e3756ef,0x829ef3b921c6bbe3,0x92d4f950fae6970f,0x8b5ed9b1c830333b,0x8,0x8,0x41080a523bffceafa4b,0x8265a972183ebfbf,0x8,0x91bcb62fb7aa94af,0x8,0x885737f129cced47,0x892157b8a2469f57,0x8,0x8515ecc935475d03,0x8f522462dd9f320b,0x8,0x857819b8da4e8283,0x82a911ea27973197,0x8,0x8,0x91f08554a8c1dac3,0x8,0x832c76c97860b87f,0x8,0x835866f41043369b,0x8,0x8f14c94431ce2267,0x8,0x839c0a06d9f7801f,0x8d82ac1d34e94737,0x8525beb1e32bb18b,0x862b974bdc245cff,0x906611cdc5173693,0x914fc7a1920f3b83,0x866264d9319ace7f,0x8,0x8,0x8a1ab1465c0a3c17,0x8,0x8c303c28457bc053]
def a312703_21 : List ℕ := [0x8d749f90c45940a3,0x8abc219917a3d05b,0x88a66f86a3b69e8f,0x8,0x8,0x946a5e4ee39ee5b7,0x833201fe2cbf3663,0x8,0x8a9606647dc15d87,0x8,0x953c4eaf65e696a3,0x8,0x89f01d1a25ffc133,0x8,0x8,0x8,0x94e62b323ae412e7,0x8,0x8,0x8a39fd269de8054b,0x8f81d804f2f16503,0x8,0x8aabe495759feadb,0x8,0x85a0df6b53f9c7cf,0x8,0x924d2b8fe1a12cb3,0x8,0x8,0x8,0x95b7101a255b3f5b,0x8,0x8,0x8,0x846cca8dcf4ad30f,0x8f169cc6d0e3173b,0x8,0x8,0x8,0x8,0x8,0x8ce98e933b36d8c3,0x827fc5e12a91f8bb,0x844aed2a21a79577,0x82afb39684621627,0x8,0x8fdef60b4f9182d3,0x92b26987e6f6b867,0x8,0x8,0x95176aaf8a1ef5e7,0x8,0x8,0x8874c5d4952f4ab7,0x8e740e87b10c8037,0x8,0x92da1eb3686d17ab,0x8,0x210808cc99848309923,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x887c17817d1c3fb7,0x8,0x8,0x8,0x8,0x8,0x8,0x833896779a44c907,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x210807deef6f10aaee7,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8eee7e4b2f423cab,0x8,0x8,0x8,0x8,0x8,0x837fc6b25dbd383b,0x8,0x8,0x9201d837d6b140c7,0x8,0x8f39b9800085cf0f,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8]
def a312703_22 : List ℕ := [0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8]
def a312703_23 : List ℕ := [0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8,0x8]
def a312703_24 : List ℕ := [0x8,0x8,0x8,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6,0x6]
def a312703_25 : List ℕ := []
def a312703_26 : List ℕ := []
def a312703_27 : List ℕ := []
def a312703_28 : List ℕ := []
def a312703_29 : List ℕ := []
def a312703_30 : List ℕ := []
def a312703_31 : List ℕ := []
def a312703_32 : List ℕ := []
def w312703 : List (List ℕ) := [a312703_0,a312703_1,a312703_2,a312703_3,a312703_4,a312703_5,a312703_6,a312703_7,a312703_8,a312703_9,a312703_10,a312703_11,a312703_12,a312703_13,a312703_14,a312703_15,a312703_16,a312703_17,a312703_18,a312703_19,a312703_20,a312703_21,a312703_22,a312703_23,a312703_24,a312703_25,a312703_26,a312703_27,a312703_28,a312703_29,a312703_30,a312703_31,a312703_32]
set_option maxRecDepth 4096 in
theorem c312703_0 : pmDGroupCertOK 312703 400805 0 w312703[0]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_1 : pmDGroupCertOK 312703 400805 1 w312703[1]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_2 : pmDGroupCertOK 312703 400805 2 w312703[2]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_3 : pmDGroupCertOK 312703 400805 3 w312703[3]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_4 : pmDGroupCertOK 312703 400805 4 w312703[4]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_5 : pmDGroupCertOK 312703 400805 5 w312703[5]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_6 : pmDGroupCertOK 312703 400805 6 w312703[6]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_7 : pmDGroupCertOK 312703 400805 7 w312703[7]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_8 : pmDGroupCertOK 312703 400805 8 w312703[8]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_9 : pmDGroupCertOK 312703 400805 9 w312703[9]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_10 : pmDGroupCertOK 312703 400805 10 w312703[10]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_11 : pmDGroupCertOK 312703 400805 11 w312703[11]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_12 : pmDGroupCertOK 312703 400805 12 w312703[12]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_13 : pmDGroupCertOK 312703 400805 13 w312703[13]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_14 : pmDGroupCertOK 312703 400805 14 w312703[14]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_15 : pmDGroupCertOK 312703 400805 15 w312703[15]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_16 : pmDGroupCertOK 312703 400805 16 w312703[16]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_17 : pmDGroupCertOK 312703 400805 17 w312703[17]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_18 : pmDGroupCertOK 312703 400805 18 w312703[18]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_19 : pmDGroupCertOK 312703 400805 19 w312703[19]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_20 : pmDGroupCertOK 312703 400805 20 w312703[20]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_21 : pmDGroupCertOK 312703 400805 21 w312703[21]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_22 : pmDGroupCertOK 312703 400805 22 w312703[22]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_23 : pmDGroupCertOK 312703 400805 23 w312703[23]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_24 : pmDGroupCertOK 312703 400805 24 w312703[24]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_25 : pmDGroupCertOK 312703 400805 25 w312703[25]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_26 : pmDGroupCertOK 312703 400805 26 w312703[26]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_27 : pmDGroupCertOK 312703 400805 27 w312703[27]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_28 : pmDGroupCertOK 312703 400805 28 w312703[28]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_29 : pmDGroupCertOK 312703 400805 29 w312703[29]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_30 : pmDGroupCertOK 312703 400805 30 w312703[30]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_31 : pmDGroupCertOK 312703 400805 31 w312703[31]! = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem c312703_32 : pmDGroupCertOK 312703 400805 32 w312703[32]! = true := by decide +kernel
set_option maxHeartbeats 400000 in
theorem g312703 (g : ℕ) (hg : g<33) : pmDGroupCertOK 312703 400805 g w312703[g]! = true := by
  interval_cases g
  · exact c312703_0
  · exact c312703_1
  · exact c312703_2
  · exact c312703_3
  · exact c312703_4
  · exact c312703_5
  · exact c312703_6
  · exact c312703_7
  · exact c312703_8
  · exact c312703_9
  · exact c312703_10
  · exact c312703_11
  · exact c312703_12
  · exact c312703_13
  · exact c312703_14
  · exact c312703_15
  · exact c312703_16
  · exact c312703_17
  · exact c312703_18
  · exact c312703_19
  · exact c312703_20
  · exact c312703_21
  · exact c312703_22
  · exact c312703_23
  · exact c312703_24
  · exact c312703_25
  · exact c312703_26
  · exact c312703_27
  · exact c312703_28
  · exact c312703_29
  · exact c312703_30
  · exact c312703_31
  · exact c312703_32

theorem top312703 : pmScan2Top 312703 = 400805 := by decide +kernel

theorem q312703 (u : ℕ) (hu : u ∈ List.range' (312703+1) (pmScan2Top 312703-312703))
    (hp : pmScanPrimeGate u) :
    pmScanInner (1692576*(312703-1)*(u-1)) (1692565*312703*u) u = true := by
  rw [top312703] at hu
  obtain ⟨i,hi,he⟩ := List.mem_range'.mp hu
  simp only [Nat.one_mul] at he
  exact pmDRowFromGroup 312703 400805 w312703 (by decide) (by decide) (by decide) g312703
    u (by omega) hp


#print axioms q312703
