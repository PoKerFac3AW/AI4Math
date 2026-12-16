import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Prime.Factorial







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
  by_cases h49 : i < 49
  ·
    by_cases h24 : i < 24
    ·
      by_cases h12 : i < 12
      ·
        by_cases h6 : i < 6
        ·
          by_cases h3 : i < 3
          ·
            by_cases h1 : i < 1
            ·
              have hi' : i = 0 := by omega
              subst i
              exact pmScanUBlockProof0
            ·
              by_cases h2 : i < 2
              ·
                have hi' : i = 1 := by omega
                subst i
                exact pmScanUBlockProof1
              ·
                have hi' : i = 2 := by omega
                subst i
                exact pmScanUBlockProof2
          ·
            by_cases h4 : i < 4
            ·
              have hi' : i = 3 := by omega
              subst i
              exact pmScanUBlockProof3
            ·
              by_cases h5 : i < 5
              ·
                have hi' : i = 4 := by omega
                subst i
                exact pmScanUBlockProof4
              ·
                have hi' : i = 5 := by omega
                subst i
                exact pmScanUBlockProof5
        ·
          by_cases h9 : i < 9
          ·
            by_cases h7 : i < 7
            ·
              have hi' : i = 6 := by omega
              subst i
              exact pmScanUBlockProof6
            ·
              by_cases h8 : i < 8
              ·
                have hi' : i = 7 := by omega
                subst i
                exact pmScanUBlockProof7
              ·
                have hi' : i = 8 := by omega
                subst i
                exact pmScanUBlockProof8
          ·
            by_cases h10 : i < 10
            ·
              have hi' : i = 9 := by omega
              subst i
              exact pmScanUBlockProof9
            ·
              by_cases h11 : i < 11
              ·
                have hi' : i = 10 := by omega
                subst i
                exact pmScanUBlockProof10
              ·
                have hi' : i = 11 := by omega
                subst i
                exact pmScanUBlockProof11
      ·
        by_cases h18 : i < 18
        ·
          by_cases h15 : i < 15
          ·
            by_cases h13 : i < 13
            ·
              have hi' : i = 12 := by omega
              subst i
              exact pmScanUBlockProof12
            ·
              by_cases h14 : i < 14
              ·
                have hi' : i = 13 := by omega
                subst i
                exact pmScanUBlockProof13
              ·
                have hi' : i = 14 := by omega
                subst i
                exact pmScanUBlockProof14
          ·
            by_cases h16 : i < 16
            ·
              have hi' : i = 15 := by omega
              subst i
              exact pmScanUBlockProof15
            ·
              by_cases h17 : i < 17
              ·
                have hi' : i = 16 := by omega
                subst i
                exact pmScanUBlockProof16
              ·
                have hi' : i = 17 := by omega
                subst i
                exact pmScanUBlockProof17
        ·
          by_cases h21 : i < 21
          ·
            by_cases h19 : i < 19
            ·
              have hi' : i = 18 := by omega
              subst i
              exact pmScanUBlockProof18
            ·
              by_cases h20 : i < 20
              ·
                have hi' : i = 19 := by omega
                subst i
                exact pmScanUBlockProof19
              ·
                have hi' : i = 20 := by omega
                subst i
                exact pmScanUBlockProof20
          ·
            by_cases h22 : i < 22
            ·
              have hi' : i = 21 := by omega
              subst i
              exact pmScanUBlockProof21
            ·
              by_cases h23 : i < 23
              ·
                have hi' : i = 22 := by omega
                subst i
                exact pmScanUBlockProof22
              ·
                have hi' : i = 23 := by omega
                subst i
                exact pmScanUBlockProof23
    ·
      by_cases h36 : i < 36
      ·
        by_cases h30 : i < 30
        ·
          by_cases h27 : i < 27
          ·
            by_cases h25 : i < 25
            ·
              have hi' : i = 24 := by omega
              subst i
              exact pmScanUBlockProof24
            ·
              by_cases h26 : i < 26
              ·
                have hi' : i = 25 := by omega
                subst i
                exact pmScanUBlockProof25
              ·
                have hi' : i = 26 := by omega
                subst i
                exact pmScanUBlockProof26
          ·
            by_cases h28 : i < 28
            ·
              have hi' : i = 27 := by omega
              subst i
              exact pmScanUBlockProof27
            ·
              by_cases h29 : i < 29
              ·
                have hi' : i = 28 := by omega
                subst i
                exact pmScanUBlockProof28
              ·
                have hi' : i = 29 := by omega
                subst i
                exact pmScanUBlockProof29
        ·
          by_cases h33 : i < 33
          ·
            by_cases h31 : i < 31
            ·
              have hi' : i = 30 := by omega
              subst i
              exact pmScanUBlockProof30
            ·
              by_cases h32 : i < 32
              ·
                have hi' : i = 31 := by omega
                subst i
                exact pmScanUBlockProof31
              ·
                have hi' : i = 32 := by omega
                subst i
                exact pmScanUBlockProof32
          ·
            by_cases h34 : i < 34
            ·
              have hi' : i = 33 := by omega
              subst i
              exact pmScanUBlockProof33
            ·
              by_cases h35 : i < 35
              ·
                have hi' : i = 34 := by omega
                subst i
                exact pmScanUBlockProof34
              ·
                have hi' : i = 35 := by omega
                subst i
                exact pmScanUBlockProof35
      ·
        by_cases h42 : i < 42
        ·
          by_cases h39 : i < 39
          ·
            by_cases h37 : i < 37
            ·
              have hi' : i = 36 := by omega
              subst i
              exact pmScanUBlockProof36
            ·
              by_cases h38 : i < 38
              ·
                have hi' : i = 37 := by omega
                subst i
                exact pmScanUBlockProof37
              ·
                have hi' : i = 38 := by omega
                subst i
                exact pmScanUBlockProof38
          ·
            by_cases h40 : i < 40
            ·
              have hi' : i = 39 := by omega
              subst i
              exact pmScanUBlockProof39
            ·
              by_cases h41 : i < 41
              ·
                have hi' : i = 40 := by omega
                subst i
                exact pmScanUBlockProof40
              ·
                have hi' : i = 41 := by omega
                subst i
                exact pmScanUBlockProof41
        ·
          by_cases h45 : i < 45
          ·
            by_cases h43 : i < 43
            ·
              have hi' : i = 42 := by omega
              subst i
              exact pmScanUBlockProof42
            ·
              by_cases h44 : i < 44
              ·
                have hi' : i = 43 := by omega
                subst i
                exact pmScanUBlockProof43
              ·
                have hi' : i = 44 := by omega
                subst i
                exact pmScanUBlockProof44
          ·
            by_cases h47 : i < 47
            ·
              by_cases h46 : i < 46
              ·
                have hi' : i = 45 := by omega
                subst i
                exact pmScanUBlockProof45
              ·
                have hi' : i = 46 := by omega
                subst i
                exact pmScanUBlockProof46
            ·
              by_cases h48 : i < 48
              ·
                have hi' : i = 47 := by omega
                subst i
                exact pmScanUBlockProof47
              ·
                have hi' : i = 48 := by omega
                subst i
                exact pmScanUBlockProof48
  ·
    by_cases h73 : i < 73
    ·
      by_cases h61 : i < 61
      ·
        by_cases h55 : i < 55
        ·
          by_cases h52 : i < 52
          ·
            by_cases h50 : i < 50
            ·
              have hi' : i = 49 := by omega
              subst i
              exact pmScanUBlockProof49
            ·
              by_cases h51 : i < 51
              ·
                have hi' : i = 50 := by omega
                subst i
                exact pmScanUBlockProof50
              ·
                have hi' : i = 51 := by omega
                subst i
                exact pmScanUBlockProof51
          ·
            by_cases h53 : i < 53
            ·
              have hi' : i = 52 := by omega
              subst i
              exact pmScanUBlockProof52
            ·
              by_cases h54 : i < 54
              ·
                have hi' : i = 53 := by omega
                subst i
                exact pmScanUBlockProof53
              ·
                have hi' : i = 54 := by omega
                subst i
                exact pmScanUBlockProof54
        ·
          by_cases h58 : i < 58
          ·
            by_cases h56 : i < 56
            ·
              have hi' : i = 55 := by omega
              subst i
              exact pmScanUBlockProof55
            ·
              by_cases h57 : i < 57
              ·
                have hi' : i = 56 := by omega
                subst i
                exact pmScanUBlockProof56
              ·
                have hi' : i = 57 := by omega
                subst i
                exact pmScanUBlockProof57
          ·
            by_cases h59 : i < 59
            ·
              have hi' : i = 58 := by omega
              subst i
              exact pmScanUBlockProof58
            ·
              by_cases h60 : i < 60
              ·
                have hi' : i = 59 := by omega
                subst i
                exact pmScanUBlockProof59
              ·
                have hi' : i = 60 := by omega
                subst i
                exact pmScanUBlockProof60
      ·
        by_cases h67 : i < 67
        ·
          by_cases h64 : i < 64
          ·
            by_cases h62 : i < 62
            ·
              have hi' : i = 61 := by omega
              subst i
              exact pmScanUBlockProof61
            ·
              by_cases h63 : i < 63
              ·
                have hi' : i = 62 := by omega
                subst i
                exact pmScanUBlockProof62
              ·
                have hi' : i = 63 := by omega
                subst i
                exact pmScanUBlockProof63
          ·
            by_cases h65 : i < 65
            ·
              have hi' : i = 64 := by omega
              subst i
              exact pmScanUBlockProof64
            ·
              by_cases h66 : i < 66
              ·
                have hi' : i = 65 := by omega
                subst i
                exact pmScanUBlockProof65
              ·
                have hi' : i = 66 := by omega
                subst i
                exact pmScanUBlockProof66
        ·
          by_cases h70 : i < 70
          ·
            by_cases h68 : i < 68
            ·
              have hi' : i = 67 := by omega
              subst i
              exact pmScanUBlockProof67
            ·
              by_cases h69 : i < 69
              ·
                have hi' : i = 68 := by omega
                subst i
                exact pmScanUBlockProof68
              ·
                have hi' : i = 69 := by omega
                subst i
                exact pmScanUBlockProof69
          ·
            by_cases h71 : i < 71
            ·
              have hi' : i = 70 := by omega
              subst i
              exact pmScanUBlockProof70
            ·
              by_cases h72 : i < 72
              ·
                have hi' : i = 71 := by omega
                subst i
                exact pmScanUBlockProof71
              ·
                have hi' : i = 72 := by omega
                subst i
                exact pmScanUBlockProof72
    ·
      by_cases h85 : i < 85
      ·
        by_cases h79 : i < 79
        ·
          by_cases h76 : i < 76
          ·
            by_cases h74 : i < 74
            ·
              have hi' : i = 73 := by omega
              subst i
              exact pmScanUBlockProof73
            ·
              by_cases h75 : i < 75
              ·
                have hi' : i = 74 := by omega
                subst i
                exact pmScanUBlockProof74
              ·
                have hi' : i = 75 := by omega
                subst i
                exact pmScanUBlockProof75
          ·
            by_cases h77 : i < 77
            ·
              have hi' : i = 76 := by omega
              subst i
              exact pmScanUBlockProof76
            ·
              by_cases h78 : i < 78
              ·
                have hi' : i = 77 := by omega
                subst i
                exact pmScanUBlockProof77
              ·
                have hi' : i = 78 := by omega
                subst i
                exact pmScanUBlockProof78
        ·
          by_cases h82 : i < 82
          ·
            by_cases h80 : i < 80
            ·
              have hi' : i = 79 := by omega
              subst i
              exact pmScanUBlockProof79
            ·
              by_cases h81 : i < 81
              ·
                have hi' : i = 80 := by omega
                subst i
                exact pmScanUBlockProof80
              ·
                have hi' : i = 81 := by omega
                subst i
                exact pmScanUBlockProof81
          ·
            by_cases h83 : i < 83
            ·
              have hi' : i = 82 := by omega
              subst i
              exact pmScanUBlockProof82
            ·
              by_cases h84 : i < 84
              ·
                have hi' : i = 83 := by omega
                subst i
                exact pmScanUBlockProof83
              ·
                have hi' : i = 84 := by omega
                subst i
                exact pmScanUBlockProof84
      ·
        by_cases h91 : i < 91
        ·
          by_cases h88 : i < 88
          ·
            by_cases h86 : i < 86
            ·
              have hi' : i = 85 := by omega
              subst i
              exact pmScanUBlockProof85
            ·
              by_cases h87 : i < 87
              ·
                have hi' : i = 86 := by omega
                subst i
                exact pmScanUBlockProof86
              ·
                have hi' : i = 87 := by omega
                subst i
                exact pmScanUBlockProof87
          ·
            by_cases h89 : i < 89
            ·
              have hi' : i = 88 := by omega
              subst i
              exact pmScanUBlockProof88
            ·
              by_cases h90 : i < 90
              ·
                have hi' : i = 89 := by omega
                subst i
                exact pmScanUBlockProof89
              ·
                have hi' : i = 90 := by omega
                subst i
                exact pmScanUBlockProof90
        ·
          by_cases h94 : i < 94
          ·
            by_cases h92 : i < 92
            ·
              have hi' : i = 91 := by omega
              subst i
              exact pmScanUBlockProof91
            ·
              by_cases h93 : i < 93
              ·
                have hi' : i = 92 := by omega
                subst i
                exact pmScanUBlockProof92
              ·
                have hi' : i = 93 := by omega
                subst i
                exact pmScanUBlockProof93
          ·
            by_cases h96 : i < 96
            ·
              by_cases h95 : i < 95
              ·
                have hi' : i = 94 := by omega
                subst i
                exact pmScanUBlockProof94
              ·
                have hi' : i = 95 := by omega
                subst i
                exact pmScanUBlockProof95
            ·
              by_cases h97 : i < 97
              ·
                have hi' : i = 96 := by omega
                subst i
                exact pmScanUBlockProof96
              ·
                have hi' : i = 97 := by omega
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

#print axioms pmScanUBlockValidAll
#print axioms pmScanUKeysBlockComplete
#print axioms pmScanUKeysComplete
def pmScan1Test (s v : ℕ) : Bool :=
  let f := 1692576*(s-1)*(v-1)
  let e := f-1692565*s*v
  let h := 2*f/e
  decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)

def pmScan1Cut (w : ℕ → Bool) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) 26 0

def pmScan1Top (t : ℕ) : ℕ :=
  let A := 1692576*(t-1)
  let B := 1692565*t
  min 653999 (min (17*A/(8*(A-B))) (pmScan1Cut (pmScan1Test t)))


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

#print axioms pmScanPackedCellSound


def pmScanStoredPacked (t : ℕ) (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  pmScanPackedCell (1692576*(t-1)*(p.1-1)) (1692565*t*p.1) p.1
    p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

theorem pmScanStoredPackedSound (t : ℕ) (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : pmScanStoredPacked t p = true) :
    pmScanInner (1692576*(t-1)*(p.1-1)) (1692565*t*p.1) p.1 = true :=
  pmScanPackedCellSound _ _ _ _ _ _ _ _ h

#print axioms pmScanStoredPackedSound

def pmScan1Row (t : ℕ) : Bool :=
  !(decide (pmScanPrimeGate t)) ||
  ((List.range' (t+1) (pmScan1Top t-t)).all fun u =>
    !(decide (pmScanPrimeGate u)) ||
      pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u)


def pmScanWBlockCert (t top i : ℕ) (data : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Prop :=
    data.map Prod.fst = pmScanUBlocks[i]!.filter (fun u => decide (t<u ∧ u≤top)) ∧
    data.all (pmScanStoredPacked t) = true

theorem pmScanWBlockSound (t top i : ℕ) (data : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (h : pmScanWBlockCert t top i data)
    (u : ℕ) (hu : u ∈ pmScanUBlocks[i]!) (hlo : t<u) (hhi : u≤top) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  unfold pmScanWBlockCert at h
  have huf : u ∈ pmScanUBlocks[i]!.filter (fun u => decide (t<u ∧ u≤top)) :=
    List.mem_filter.mpr ⟨hu, decide_eq_true ⟨hlo,hhi⟩⟩
  rw [← h.1] at huf
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp huf
  exact pmScanStoredPackedSound t c (List.all_eq_true.mp h.2 c hc)

theorem pmScan1StoredRowSound (t : ℕ) (ht : 310200≤t) (htop : pmScan1Top t≤404862)
    (D : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hCert : ∀ i < 98, pmScanWBlockCert t (pmScan1Top t) i (D i)) :
    pmScan1Row t = true := by
  unfold pmScan1Row
  rw [Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro u hu
  obtain ⟨i,hilen,heq⟩ := List.mem_range'.mp hu
  simp only [Nat.one_mul] at heq
  by_cases h : pmScanPrimeGate u
  · have hul : t < u := by omega
    have huh : u ≤ pmScan1Top t := by omega
    set j := (u-309000)/1000 with hje
    have hj : j < 98 := by omega
    have huj : u ∈ pmScanUBlocks[j]! :=
      pmScanUKeysBlockComplete u (by omega) (by omega) h
    rw [Bool.or_eq_true]
    exact Or.inr (pmScanWBlockSound t _ j _ (hCert j hj) u huj hul huh)
  · simp [h]

#print axioms pmScan1StoredRowSound
theorem pmScan1AdmissibleBandSound (lo len : ℕ) (hlo : 310200≤lo)
    (hhi : lo+len≤311600)
    (hCert : ∀ t ∈ (List.range' lo len).filter pmScanGcdGate, pmScan1Row t = true) :
    (List.range' lo len).all pmScan1Row = true := by
  apply List.all_eq_true.mpr
  intro t ht
  by_cases hp : pmScanPrimeGate t
  · have hl : 640 < t := by
      obtain ⟨i,hi,heq⟩ := List.mem_range'.mp ht
      simp only [Nat.one_mul] at heq
      omega
    exact hCert t (List.mem_filter.mpr ⟨ht,pmScanPrimeInGcd t hl hp⟩)
  · simp [pmScan1Row,hp]

theorem pmScanBandScan1TKeys :
    (List.range' 310900 175).filter pmScanGcdGate = [310987,311009,311027,311033] := by
  decide +kernel


def pmScanW310987_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW310987_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW310987_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(311009,139,135287488645920649,1,34,95093279499607259832877849165247719825634465219651),(311027,138,540357038789608243,1,33,3015870593058867702923443318718074456997615405121),(311033,138,253398978500505073,1,33,1555747462698219496122813030821214055121557718082),(311099,136,28148652310410667,1,33,3061538340515374256110473882986032351061095778497),(311153,134,316111893831373177,1,32,138535065853568419703104217553538369343268620385),(311173,134,114123922150661525,1,32,49999753050332635436458964113017492265281586211),(311177,133,532403848826271457,1,32,92907738455117127501919312273636381854056614977),(311183,133,136236798515686279,1,33,7400371323619234657234407632812779863576338796609),(311189,133,696579148860805,1,33,4477368048957428820827231395511352164932426698817),(311197,133,362164529406907709,1,32,229834312612922848190348820053815819616696435809),(311203,133,96818775834689411,1,32,47189816959058088179839699654806969726771693601),(311237,132,344948300404828501,1,32,48617109570407329130018569827688847512926554146),(311279,130,473305015832800807,1,31,2901973030147502069251901265119378173870539906),(311293,130,204852799273236701,1,32,92819927909725607733082005008252290657087947841),(311299,130,49064469743942435,1,32,48572548913769641435523963677738806942675043362),(311303,130,28061333614220047,1,32,48617109570324374071025814377726703736919754786),(311323,129,419985674177194187,1,31,1474681779969267181410192610584043627858658401),(311329,129,513575382230422601,1,31,1474681779969267260633519421569922704704832577),(311359,128,10901604530805335,1,31,2900622747178925241658812656507884083033998370),(311407,127,524721811261270439,1,30,135247312375870343838764366151218545090922529),(311419,127,60749681535499883,1,31,1517890792508910360842827253451368233645934625),(311447,126,114707623487321599,1,31,1608488973460925969936346050041967236208429345),(311453,126,323631674327620669,1,30,47564757022771576773775581991938832143025218),(311533,123,605998571796560621,1,29,1482315226978354373786006093383086610940962),(311537,123,377519824273114105,1,30,47651911843999202137767915440413210350519365),(311539,123,261788878422421811,1,30,47434087263307339961152194988258771550110785),(311567,123,405990326359349767,1,29,1527235199407551217792968376710998522925090),(311569,123,447245800955836121,1,29,2832596866246093678080758442962048539198529),(311603,122,623495101303498483,1,29,2876155667708531428420938911445620790199362),(311609,122,140536027162936753,1,29,1483676439524055553484136733022098732189730),(311653,120,297097597992177077,1,29,1482315227018917955053270148850707288097826),(311659,120,156325062020456315,1,29,1440118925751237520526795082458744050715681),(311677,120,184480429627434845,1,29,1440118925755040472327479770663234294549537),(311687,120,301999012680632719,1,29,2876155667870790706459078094416645751637090),(311713,119,45465071143155401,1,29,1482315226978355611726045378763361510163490),(311737,118,139554437529766193,1,29,1482315226978354373823785025246043772650531),(311743,118,182084913242354903,1,29,1440118925751237481843530038032045282723873),(311747,118,268935889060682083,1,29,5621593763907751205498288132645923034531905),(311749,118,597115263829578581,1,28,88519981298184974415857319839718142182434),(311803,117,314344563919962347,1,28,49044609778441043202893495638339030648865),(311807,117,548938156227162775,1,28,46407425330333718588247332392890315869249),(311827,116,130365092567449619,1,28,88519981338749793623160660687613718496290),(311867,115,24172608548476075,1,28,175716016382164574006052329809302448571462),(311869,115,172294441966623389,1,28,88518652070189189651100143414117764498472),(311897,115,28827560566452625,1,28,133435966044663313566443977726103441707043),(311957,113,77101600564529797,1,28,133441282955379344191873904856653402016802)]
def pmScanW310987_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(312007,112,264148853362974287,1,27,1447574761999490780445748431192234951745),(312023,112,367336408597166527,1,27,1448902772972710501449352278342967034978),(312029,112,469410215953412605,1,26,86486833879143700986553964353699220545),(312043,111,287122884758252027,1,27,1447573463846049193150396575569420518497),(312073,111,355980833455523681,1,26,45236670746426939546303410304281871394),(312083,110,402027492891092755,1,26,45278212923047841177453523152049080362),(312107,110,173377102629147067,1,27,1450237152779761698437294369229602096194),(312197,108,340532145492383125,1,26,172845154528585518720683002472735769667),(312199,108,556425273950840207,1,26,86443996162296548222717760471522378849),(312203,108,309561827655107419,1,26,86490728101748916481047694126715277377),(312209,108,252198033128591449,1,26,45278211655397203170292258698452600867),(312217,107,204921677003907665,1,26,43948944361244350250202610494621125665),(312233,107,118686961610619841,1,26,87773264726612111482157634787286811714),(312253,107,524492861483089181,1,25,2701374882547571652666964650209969186),(312269,106,89908066435117069,1,26,45278212923047803398521660194887370787),(312283,106,599686355623620875,1,25,1413647228437756462823714935154968609),(312289,106,224343731652733577,1,26,86443996162296548222717760471522378881),(312343,105,56460369876562559,1,26,45236670745188999508170951533989528610),(312349,105,350372250446465213,1,25,1373404432059514579021855650069120065),(312353,105,326522534958796873,1,25,1414944153845243856203801881090230337),(312407,104,439577568080020543,1,25,2702672995139593429748567806352393283),(312413,104,271987852234345597,1,25,2702956947638484475874898753068532866),(312427,103,618879783747719291,1,24,43000019378214474255666044829008930),(312469,102,321602205536555141,1,25,1373404471673595762367048152003937345),(312517,102,585849315955944533,1,24,42918890977777685791213486810956835),(312527,101,227812548589563463,1,25,2784456701687314354142861107731236899),(312553,101,377056428741180545,1,24,42918888501973165084178851336094756),(312563,101,478065430025761075,1,24,84459798710063491562818648652449829),(312583,100,264275454799069199,1,24,42918888501859829441511484457813026),(312589,100,63279947565108941,1,24,42918888501859828288625164223054882),(312617,100,163883780199122497,1,24,46813190375132427141581248587170882),(312619,100,81483977222799803,1,24,42918893453619985430111079447495714),(312623,100,629115463963198183,1,23,1381781322869422936722155269851170),(312643,99,587293943386656227,1,23,1341215265683119670047233889306657),(312673,99,345861017443757321,1,23,2638061406320085089804619155014721),(312679,99,5138552577599663,1,24,167494714738797603746996518428641313),(312703,98,21082473255102743,1,24,44176475888679889463241091724641345),(312709,98,150951552323070869,1,24,44176436274598632335575894577939521),(312727,98,352865087939508479,1,23,2638101022819120074226379439244417),(312737,98,322875000084894409,1,23,1422346142076726421755607666198562),(312743,97,542442898198640239,1,23,5274775892772548981062928064119874),(312757,97,531864711691216229,1,23,1341215265684300297696748319574049),(312773,97,501637406668539733,1,23,2639527166014512640013269858289729),(312779,97,449546126322708763,1,23,2639329095607083281037815516792897),(312839,96,145045641357673231,1,23,2639368709690664702958800181692481),(312857,95,491225584833438673,1,23,2640596746207311511565212160395329),(312863,95,247747031742646135,1,23,2640596746207274618075965296773185),(312899,95,654793414648976611,1,22,82518648318977331814873916572738),(312937,94,318653521172178689,1,23,1502208091203117282960062542840866),(312967,94,553175481972830351,1,22,43141051049412762915709318629409),(312979,93,283168059451946387,1,22,123004238154803694061280711214114),(312989,93,159799513808478781,1,23,1381781322870603528378057053243426)]
def pmScanW310987_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(313003,93,259314250162636859,1,22,82439418947502659056394348594210),(313009,93,69144955797340217,1,23,1341215265683119706076030908270625),(313037,92,366296281636665613,1,22,82480272215649098444466993333317),(313087,92,551203099751994263,1,21,3843882442337615441614079035425),(313109,91,98334025338987013,1,22,83714535874771150225174403581986),(313127,91,350620890647469295,1,22,82479034313279217384314684638276),(313129,91,502568738846966849,1,21,5111533042565844840911758985249),(313133,91,609254005526310061,1,21,2615847132439912904266222700609),(313147,91,239044142721272747,1,22,43141321849976912183465333526561),(313163,90,61451261335928731,1,22,82481510117835663859589985698882),(313207,90,396957639992482847,1,21,1309780532894824509469480780834),(313219,90,145444909868301731,1,21,2576231845651160900070519375905),(313249,89,173189930678583497,1,21,1309780532893671517597203498018),(313267,89,323908674274409075,1,21,1309780608452688165015060022307),(313273,89,55334196569357105,1,21,1309780608451535243510453175332),(313289,89,515674522194243745,1,21,1349395823114670836642729755714),(313297,88,31103004191074841,1,22,41912978261744669106589841523809),(313333,88,19505608552205093,1,21,1427386007808412052775194625089),(313343,88,563279963424898711,1,20,84221103000752762304277382210),(313373,87,499401366460159165,1,21,5112771058164146903791000684580),(313387,87,286847043132006587,1,21,1309780532894824474285108692002),(313399,87,353549372150456159,1,21,1348157845294149966981463311425),(313409,87,315894766654565161,1,20,159774096748221211460880074817),(313477,86,146006444519586965,1,20,40969327279154903058536762401),(313507,85,312022817320039043,1,20,43367910483659359331487450147),(313543,85,1066277073637967,1,21,1309780532893671517597203498018),(313549,85,501729048338189069,1,20,42129970444373979056588260388),(313553,85,159625454795165977,1,20,81746431811108128238382154850),(313567,84,573964808810066615,1,20,80507245065920565519119844417),(313583,84,500665290948019495,1,20,42168657251229297804187863075),(313589,84,568977912713366053,1,20,82983162998360870176797328450),(313597,84,59482363504276445,1,20,42129970447832743570408801315),(313603,84,123833217465251363,1,20,40930642833518855642290358305),(313619,84,259383314958753043,1,20,80545931909667123878466455617),(313637,84,359666685095563765,1,20,81745260666527345507701949507),(313639,84,556907717374573295,1,19,1355246022022734261697683489),(313669,83,394825114507081685,1,20,80507245065918313753665897537),(313679,83,120259073958519751,1,20,42168620652889090748775991330),(313717,82,659628293078628773,1,19,1279082662335566433566622785),(313739,82,465971728932542299,1,19,1317769358510420738908915777),(313763,82,152392716778226563,1,20,199388178005353380257652049985),(313777,82,38437178180863289,1,20,40930644014146505156720625697),(313829,81,131095185596526901,1,19,2554539395756921952004016162),(313849,81,262644584992686833,1,19,1316560395795069426641963041),(313879,80,236105741623814783,1,19,1279082588547464238821573697),(313883,80,642954283804100299,1,19,1433826237192299274100052033),(313889,80,267949457095334473,1,19,4992940486488424710733431874),(313897,80,517823868697112897,1,19,1279082551653976125765354561),(313933,80,612270157013574029,1,18,39971332045029762070021154),(313949,79,395671498157473405,1,19,2517060372177097586842338370),(313969,79,312169386296966777,1,19,1282709329112819978926589025),(313987,79,108169692871031459,1,19,1280291477473590720581370977),(313997,79,174040702166951245,1,19,1356454984738088906859253825)]
def pmScanW310987_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(314003,79,170499504333063571,1,19,1317769395402784085899249729),(314059,78,598087942318398491,1,18,41142512368595816505443393),(314107,78,263888869771143659,1,18,39971329739257122674246690),(314113,77,426849428678081129,1,18,41142512368595988302038081),(314117,77,120515241017354773,1,19,5030493851599755812910762019),(314129,77,122780534159035609,1,19,2517135928889027827746276419),(314137,77,440985686424798929,1,18,42351438188210445679101025),(314159,77,327516822635556583,1,18,79829356117403811000125505),(314173,77,576599851368951197,1,18,78620356545714650226919457),(314213,76,44910921924981685,1,19,2554651551960854921739307044),(314219,76,656694294300750715,1,17,2494667378668903453492290),(314227,76,47148409749617843,1,18,41142659943674306086601793),(314233,76,328998665625918833,1,18,39971329739221937228416034),(314239,76,261451019446070039,1,18,78620356509685853241509921),(314243,76,619000130797420963,1,18,41180292453450648090903618),(314257,76,529328917204162649,1,17,1285703511553804711560226),(314263,76,206961081633459455,1,18,40009108671049710018036771),(314267,76,307288147947170635,1,18,118514945452708666319870017),(314299,75,520265950717527851,1,17,2456886140927682913797185),(314339,75,498577348111181635,1,17,2494667378668937813230658),(314359,75,591082251185507231,1,17,2456886140927682919040065),(314407,74,63942861104061935,1,18,117305982737353986865663009),(314423,74,530684461779935071,1,17,2494703119235477546337346),(314453,74,74569918827438277,1,18,46015995731873983637816418),(314467,73,346464266217654467,1,17,2456886140927820353799233),(314513,73,103513126878941017,1,17,4875918443836352256575649),(314527,73,107777967428743415,1,17,1323484749224585641133091),(314543,73,131240498805334375,1,17,1362442002895147598153763),(314549,73,368574389253728869,1,17,2458066769704196862150721),(314569,72,575436374937293729,1,17,1249104054349586093869089),(314597,72,229636368255735349,1,17,3668173251871237515282529),(314599,72,314835045357592367,1,17,1249104090378383045724193),(314603,72,576160411794264571,1,16,77958319556803089762338),(314627,72,395899774651112995,1,17,2532446311657760522044484),(314719,71,468384772988228663,1,16,40178234736056363681825),(314747,70,285579537314001259,1,17,3703592045397144748754018),(314779,70,440423201701555019,1,16,40178234734956885608481),(314807,70,535958874080304607,1,16,76815739474829477217346),(314813,70,442771938515634973,1,16,76814586588440522982466),(314827,70,247702104238239515,1,16,114560082531461073273891),(314879,69,332735046813041815,1,16,40215129349072898528321),(314927,69,573771217808857063,1,16,115737251418660773398566),(314933,69,565040125422025957,1,16,77958355583403232921634),(314953,68,104364099547745825,1,16,40178234734956919162913),(314957,68,634403642282981773,1,16,114667307609123591423043),(314983,68,245607592650754991,1,16,39071395186571982439489),(314989,68,277042479612325229,1,16,39034503950224377021505)]
def pmScanW310987_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(315013,68,186597259580204693,1,16,41358826355674263357473),(315037,68,588758138280509,1,16,39034501698424564384897),(315047,67,422729905451489647,1,16,81501247373445279321122),(315059,67,483958816820339059,1,15,1256725043957268022339),(315067,67,198982613152405547,1,16,41358826355674263360545),(315083,67,436200911652548635,1,15,2436198611981317474369),(315097,67,495589217659578641,1,15,2399338901896220936225),(315103,67,480396199105158839,1,15,2399302871999690347553),(315109,67,37864047914170421,1,16,39034501698424564384833),(315179,66,42026151816451003,1,16,76888373494366615995458),(315193,66,215117374929432497,1,15,2399374929593728272417),(315199,66,652025581989122903,1,15,2399302874198713600033),(315223,66,493223568228524351,1,15,1292463323614820729921),(315247,66,52003783032904871,1,16,40178270767052405901345),(315257,66,150223752018307441,1,16,77958427642095708768290),(315269,65,590845155757257109,1,15,1256723918057361179718),(315313,65,589448971792588601,1,15,2399302873099201972257),(315349,65,476258999041488197,1,15,1255569835467401626753),(315373,64,323395554889764845,1,15,2399302871999723898913),(315377,64,73791436978502905,1,16,114598131192981633434691),(315409,64,593129062503022553,1,15,2399302873099201972257),(315437,64,540212721704619949,1,14,75158359834632423521),(315467,64,55522606847739547,1,15,3616789106833151267905),(315493,63,80397681730670261,1,15,1366250299909658936385),(315517,63,429006134584085597,1,15,7121669354869335559201),(315527,63,416478055102496911,1,15,1293616280305947247746),(315529,63,354369426686854625,1,15,2399302871999690345505),(315559,63,383788942918208879,1,14,74979340649897165889),(315569,63,49776446439007801,1,15,4761639105308937750562),(315593,63,301875317119954849,1,14,41578430264134144034),(315599,63,331648317123557959,1,14,39272587254954002467),(315613,62,65016704812746749,1,15,1220981099580374451234),(315643,62,146038871887357931,1,15,1219828178075767669794),(315677,62,650003741154854845,1,14,40425508759560851491),(315697,62,243501932567638457,1,14,74978214818710848577),(315703,62,256941946385690207,1,14,38155659361886701601),(315739,61,334742013890746763,1,14,39236557358356464674),(315779,61,588626276895053731,1,14,75014244646556567617),(315803,61,53693448603785035,1,14,75015370546494867521),(315829,61,655181685971192165,1,13,3495990715544044578),(315857,60,467542796800462873,1,14,113025785487369012292),(315893,60,608523075504801061,1,13,1227271650251147329),(315899,60,465952589205399787,1,14,39380673647051081762),(315937,60,447567644197401161,1,14,38155660461398329377),(315949,60,116547711258976685,1,14,74978214818709800001),(315977,60,219639346569163297,1,14,75014244680915261505)]
def pmScanW310987_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(316003,59,546164456697814211,1,13,1226143516960262177),(316033,59,314021926144943849,1,14,74978214784350061633),(316067,59,341786027731988611,1,13,1263299347758483585),(316073,59,602276792993725633,1,13,1227268351717312577),(316087,59,36828431391009503,1,14,38119632763924547617),(316097,59,18994458144316585,1,14,75015370615247899713),(316109,59,221431044488671501,1,14,39272622439292536866),(316133,58,465895132169769013,1,13,1227268351717312577),(316139,58,563850808192061947,1,13,2451156703686756386),(316153,58,303017128615741937,1,14,38191688158905665569),(316189,58,508614078905998781,1,13,2343104395309286434),(316193,58,240291722779658569,1,13,3532020612108194850),(316213,58,119112898798982117,1,14,38155659361886701601),(316223,58,121795614119143255,1,14,76132297339949876292),(316243,58,133617243987901139,1,13,1191238489511855169),(316259,57,311155771776250819,1,13,2345321045111669827),(316297,57,366825175984159457,1,13,1191238489515000897),(316339,57,283768572939874931,1,13,1226142417448634401),(316343,57,565127234792960479,1,13,1227268386076003393),(316363,57,515852280215588123,1,13,1226142417448634401),(316403,56,298314239231744563,1,13,1227268351717312577),(316423,56,363595904725393679,1,13,11566441247791973410),(316439,56,618299292151105663,1,12,38352135991198786),(316453,56,536048639102971637,1,13,1191238455152116929),(316469,56,335476857494880997,1,13,2415127905594050594),(316493,56,55615676781356941,1,13,2344195145204892738),(316507,56,303021581267052683,1,13,2343069210937230375),(316567,55,261429042090951167,1,13,3496025899916133410),(316577,55,29198226763860937,1,13,3532126165224460322),(316633,55,197492280296368913,1,13,1191238455153165377),(316637,55,33557488299741181,1,13,2415129006179584034),(316649,55,477219781034466433,1,12,73257197799311394),(316663,55,528624136634671775,1,12,73220912908896289),(316697,54,317889284921474257,1,13,3532090980852372514),(316699,54,387627009574191563,1,13,1226143516960262177),(316703,54,385545848944124023,1,12,73291282659739682),(316717,54,389538931968806573,1,12,39442850452112449),(316753,54,627467426542715033,1,12,73220912841787425),(316759,54,485611444288160063,1,12,37226201723569186),(316769,54,588809373334600969,1,12,39478035897975875),(316777,54,444151932048093185,1,12,41694718985274433),(316783,54,228899344443443879,1,12,73220912841788449),(316817,54,438009389972856409,1,12,181377674790373410),(316819,54,106635196263678611,1,12,73220912841787425),(316847,53,350637989656286311,1,12,110376743640008801),(316853,53,153156796688435557,1,13,2415127907741534242),(316859,53,648479546200208683,1,12,38352135991166018),(316879,53,502522080635396423,1,12,73223111865042977),(316903,53,388851050220232751,1,12,73222012353415201),(316907,53,548051767889253115,1,12,73256098321208355),(316937,53,646212992424993889,1,12,109320080752445474),(316957,53,658174774593577661,1,11,1164418315487265)]
def pmScanW310987_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(317029,52,173283087911649461,1,12,38316950546318401),(317047,52,660688669143599903,1,11,1168816395552801),(317063,52,626158334423873167,1,11,2289253071489185),(317077,52,328859001182226053,1,12,37226201723536420),(317089,52,530441961627130313,1,12,73225310888298529),(317123,52,314444177042510947,1,12,146404441147344993),(317159,51,614706089871948079,1,11,1198504283277347),(317179,51,221179794394881515,1,12,38316984905008193),(317189,51,622812802955878933,1,11,2323338972234818),(317197,51,49522668417046733,1,12,73222012386969633),(317209,51,186576670726384337,1,12,109249709860751393),(317257,51,238489227130572065,1,12,37226201723503652),(317263,51,331825191518180807,1,11,1197405778281506),(317267,51,196017485952351955,1,12,39478070257714243),(317279,51,518960838833009719,1,11,1198504283277348),(317323,50,103070545325149019,1,12,38316984905008193),(317327,50,198651444392113543,1,12,73258297344690211),(317333,50,303229769757486469,1,12,73256098287651874),(317363,50,621151470737707123,1,11,1233688621811746),(317399,50,589058688983344831,1,11,1339241738078242),(317419,50,430493072079493883,1,11,1164418315487265),(317453,50,173015515011014605,1,12,75472747184031809),(317459,50,20413621544851987,1,12,253400084456212514),(317483,50,165166931831212219,1,11,2289459229921345),(317489,50,506785933171839673,1,11,2323338972202050),(317503,49,49190528736972887,1,12,109249709860751393),(317539,49,344171198163465923,1,11,1164418315487265),(317557,49,57386458733086373,1,12,39442850452112449),(317587,49,55129359120219539,1,12,37261387169334306),(317593,49,190425913399862609,1,11,1197404704539682),(317599,49,477228315564759287,1,11,2288153526305889),(317617,49,654538619981381177,1,11,2288222246831169),(317663,49,198784345368185527,1,11,2289253071489121),(317693,48,159774236712075229,1,11,2289321790967873),(317729,48,51726803012752201,1,11,2428892089484354),(317743,48,617532714881180903,1,11,1163318803859489),(317777,48,247347341394660505,1,11,3415187438735425),(317783,48,7527386140364095,1,11,1198504451049507),(317789,48,258295724851580797,1,11,1198505323464738),(317797,48,59710202586959285,1,11,5665887606572097),(317827,48,205788600913338275,1,11,1197404704539687),(317839,48,245238324569540999,1,11,1197404704539683),(317887,47,484291251632985815,1,11,1197404704539684),(317903,47,469651432693751623,1,11,2358523345306690),(317923,47,599186858464520003,1,10,106689169785890),(317957,47,47674970045022997,1,11,1268872993902626),(317959,47,259875689511333647,1,11,2288153526305985),(317963,47,497804288941871323,1,10,142973087057954),(317987,47,88083414445853443,1,11,4575138785920067)]
def pmScanW310987_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(318007,47,332842668449819999,1,11,1232595519079458),(318023,47,223354952807568079,1,11,2323407691646018),(318077,46,348266461712679517,1,11,2393742077133890),(318103,46,73095059374537727,1,11,1163318803859489),(318107,46,620698792299810379,1,10,107789788710946),(318173,46,469884690009006589,1,10,72604342881314),(318203,46,520700400019603435,1,10,37453291358273),(318209,46,589003604774611561,1,10,212276648936514),(318229,46,74738804523035141,1,11,2288153527354433),(318233,46,158210548853352145,1,10,72604443543587),(318247,46,437090318375484143,1,10,38518442199073),(318259,45,650694943417584371,1,10,106689169785890),(318287,45,146531320617765319,1,11,2358526566532194),(318289,45,310858564586527385,1,10,71504797697058),(318299,45,248048117704875403,1,10,74803366234146),(318313,45,515023640948867585,1,10,37419064789025),(318323,45,25592243425519795,1,11,3415153011886145),(318337,45,244964089494435305,1,10,36388072358977),(318377,45,253913575810388929,1,10,37453259901025),(318407,45,383318860563777871,1,10,73704928282658),(318419,45,484215255397927507,1,10,72606490363938),(318443,45,576203237199727867,1,10,71540232225986),(318457,45,9305484795345137,1,10,37418897017889),(318467,44,35052763755684643,1,11,1199603862046755),(318503,44,585881883383940079,1,10,71573518222402),(318523,44,523945473489659051,1,10,38518408644641),(318559,44,357673940014845239,1,10,37418930571297),(318569,44,607871888805724417,1,10,72605416622114),(318589,44,82380378188718173,1,10,71504797729826),(318629,44,158179880355854965,1,10,37487617543233),(318653,44,364857062063393821,1,10,38552769431617),(318677,44,489200196575073349,1,10,106725679105122),(318679,44,595951666149687743,1,9,1169340531777),(318713,43,442569376292153329,1,10,72604342881314),(318737,43,193149140119816921,1,10,73707075766306),(318743,43,541325528526261631,1,9,1170414339138),(318749,43,267638997939749821,1,10,282645392065602),(318817,43,174662324369413385,1,10,71504797697060),(318833,43,658630611707855737,1,9,2236672444450),(318863,43,381956575968551815,1,9,2268919269441),(318883,43,238896375368556419,1,10,37418897025057),(318889,43,277795206691105217,1,9,1169340531809),(318917,42,408780456159256405,1,9,2303279009857),(318919,42,185904010190828879,1,10,36353712620609),(318979,42,105661232987788067,1,10,36353712620737)]
def pmScanW310987_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(319027,42,185298763350130163,1,10,71504797762595),(319037,42,495896413382435485,1,9,2235665812517),(319049,42,200436115084596769,1,9,1170414306372),(319057,42,296088872516579225,1,9,2234558483489),(319069,42,215023189827227261,1,10,106689169785890),(319093,42,42884061865533605,1,10,36353712620609),(319097,42,506101682501493361,1,9,1172561822818),(319127,42,303076092858927103,1,9,3335143917604),(319129,42,220841474662311761,1,9,1169341580353),(319133,42,115591451271888445,1,9,1170414306372),(319147,41,188617342940196923,1,10,36353712620609),(319169,41,386798076409540777,1,9,1179004240994),(319183,41,232514578701230663,1,9,1169341580353),(319223,41,344849637271269535,1,9,2235632257059),(319259,41,50529793796441035,1,9,1204774044738),(319279,41,328805377454687975,1,9,2234524929057),(319289,41,11758283290824625,1,10,71573518222402),(319339,41,546975200923723643,1,9,3334036555809),(319343,41,398823511983079591,1,9,4434621990946),(319357,41,396190406333372765,1,9,2234558483489),(319387,40,423540732977616203,1,9,1169340531777),(319399,40,134817663233388143,1,9,3334036555809),(319427,40,254951600281657699,1,9,2236672444450),(319433,40,545248384296827041,1,9,3368397342785),(319469,40,191346871700191213,1,9,3368397342785),(319477,40,432855211265748773,1,9,1136053552163),(319483,40,38809404450969323,1,9,1169343677505),(319489,40,635894661331017065,1,8,35501674529),(319499,40,172072120128818395,1,9,2303245456449),(319519,40,454986013370131319,1,9,1136053519397),(319547,40,66074500947143851,1,9,3368397342817),(319567,40,547378443566605511,1,8,37615666210),(319577,40,552672848332862353,1,8,70902711363),(319589,40,537484662231089845,1,8,36575448098),(319639,39,281459459228645375,1,9,1238060008513),(319673,39,465152218150826545,1,9,1170414306371),(319679,39,490773997475951575,1,9,1204774044738),(319687,39,213816076498757711,1,9,5533059811361),(319699,39,116860492542510419,1,9,1169340531777),(319727,39,266279168472726823,1,9,4467942524993),(319729,39,402133712170324985,1,9,2234524929057),(319757,39,6235164371753677,1,9,2235598705698),(319763,39,200284473761440531,1,9,3335110395938),(319819,39,278272203173668763,1,9,1136053584930),(319849,39,512937804639867905,1,8,36541891618),(319883,39,390660996210349915,1,8,36676110371),(319897,39,186728778887189585,1,9,2234558483489),(319919,38,343628382130432615,1,8,138581939265),(319927,38,503352688706041823,1,8,36541924387),(319937,38,655104257382856105,1,8,104255754305),(319967,38,129053744964944311,1,9,1171488080994),(319973,38,667147423836830005,1,8,36743219235),(319993,38,497143806538201841,1,8,35501672481)]
def pmScanW310987_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(320009,38,49354261460742241,1,9,2235598702626),(320039,38,397366653268098031,1,8,70903727170),(320053,38,313441571907153125,1,8,36541891619),(320057,38,580790871703168177,1,8,276021939265),(320063,38,468625752599374423,1,8,36575447074),(320107,38,433348441391867003,1,8,36541924388),(320113,38,391203659522819705,1,8,69828904001),(320119,38,589650670662357791,1,8,69831001153),(320143,38,122045211780042887,1,9,1169340531841),(320149,38,434494720286370437,1,8,69828904033),(320179,38,68472703839672179,1,9,1169340531777),(320213,37,437827640027700805,1,8,70902678595),(320219,37,331026658597918219,1,8,36609001510),(320239,37,424834141375873319,1,8,35568781345),(320267,37,423114649645322203,1,8,70902711364),(320269,37,453136719052490957,1,8,35501672481),(320303,37,231823920188712679,1,8,36575448098),(320317,37,383993645731360157,1,8,36541891618),(320329,37,566094661194993953,1,8,36541924386),(320339,37,429769886846859475,1,8,138581937217),(320387,37,550546801681824163,1,8,70902711364),(320389,37,450517003305236885,1,8,104188642369),(320417,37,138104226650801353,1,8,36609034275),(320449,37,431690892404679593,1,8,69828904001),(320477,36,350625025944788221,1,8,73050195042),(320483,36,76176078863971651,1,9,3335110428706),(320513,36,581817532224780649,1,8,105262416962),(320533,36,468835567162554629,1,8,35501673505),(320539,36,139373591013124811,1,8,35501672481),(320563,36,598634832984132083,1,8,69829952577),(320609,36,477915975080760841,1,8,36575447074),(320627,36,213134423513507251,1,8,71976518754),(320647,36,501539710052326031,1,8,69828904097),(320659,36,485939996884858259,1,8,69828904001),(320669,36,175718276775831613,1,8,36575479842),(320687,36,570398268256019815,1,7,2183201859),(320693,36,252565309857365605,1,8,36642555941),(320759,36,248197185886690975,1,8,207301413953),(320767,36,88872727335630743,1,8,69828904001),(320833,35,435875842466661929,1,8,36541891618),(320843,35,194025465197669275,1,8,69896013889),(320899,35,352142888639725475,1,8,35501674529),(320927,35,550660198006051831,1,7,3289483298),(320953,35,629362503108910385,1,7,1109427265)]
def pmScanW310987_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(321017,35,271953348669396721,1,8,75197678690),(321037,35,398960213987414477,1,7,2182153250),(321047,35,269343095769905791,1,7,1142982753),(321053,35,270441647981622973,1,7,1146128449),(321073,35,336664461204759737,1,7,1109427297),(321109,34,314376684125173445,1,8,35501674529),(321143,34,526561717164207391,1,7,2183234626),(321163,34,74124784459901531,1,8,69828904001),(321169,34,351052425843639641,1,8,35501672481),(321187,34,291756182956059779,1,8,69829952609),(321193,34,219200270577062081,1,8,69828904001),(321199,34,87305510953026407,1,8,37615633442),(321227,34,656828380919584795,1,7,2183201859),(321239,34,431662850207004607,1,7,4363192354),(321247,34,461819611215345335,1,7,2182153251),(321289,34,282317408622955361,1,7,2182153250),(321313,34,504969199553271113,1,7,2182153250),(321319,34,14954744667553007,1,8,37615633442),(321323,34,539442290107271611,1,7,2215807010),(321359,34,658241636199448519,1,7,1210091585),(321367,34,365054225817358655,1,7,1109427265),(321397,34,355115364819105701,1,7,4329767970),(321403,34,589165041696452459,1,7,1109427265),(321443,33,401746187312735107,1,7,3289450530),(321449,33,243889546026133441,1,7,1144031297),(321467,33,425722758766853419,1,7,3289450530),(321509,33,304999524593089333,1,7,1142982721),(321547,33,360821173574151899,1,7,1110475905),(321569,33,469121689407507529,1,7,2282817571),(321577,33,50793637662929729,1,8,35501672481),(321593,33,673095239543396017,1,7,4363192354),(321617,33,607751964798735769,1,7,3259040866),(321619,33,273281437106514899,1,7,1175488545),(321647,33,16594970365140391,1,8,37649254434),(321709,33,568227961814688557,1,7,1141934113),(321733,33,524637150110875733,1,7,2182153250),(321743,33,522762165993936967,1,7,3256943778),(321757,33,91894354310377469,1,7,3255895074),(321779,32,404493215058341683,1,7,1142982721),(321799,32,108193420928760335,1,7,1109427265),(321817,32,132628006775482577,1,7,1112572993),(321823,32,399014206426108535,1,7,2182153251),(321829,32,12187067986872821,1,8,35501672481),(321947,32,417405613849617739,1,7,3289450530),(321949,32,488724760219906877,1,7,1109427329),(321983,32,482062798533807319,1,7,2215712802)]
def pmScanW310987_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(322009,32,451650439655505425,1,7,1141937185),(322013,32,232143377135341309,1,7,1142983745),(322037,32,190779265377096997,1,7,1144033345),(322039,32,64781780041859999,1,7,1175488545),(322067,32,13845478810808851,1,7,3256976546),(322073,32,41164358601560017,1,7,1142982817),(322079,32,558918493611976567,1,6,69240961),(322093,32,204984653362390445,1,7,1109427265),(322097,32,649477289690562745,1,6,102796353),(322109,32,464876926609596061,1,7,2192639042),(322139,32,287594603555621515,1,7,1142983745),(322193,31,281494075161432409,1,7,1142985793),(322213,31,216017008840337525,1,7,1109427265),(322229,31,67188417802714213,1,7,1142982721),(322237,31,558320154928716317,1,6,34669602),(322243,31,643094971011785315,1,6,101746721),(322247,31,666241636066306639,1,6,73435233),(322249,31,418748807225044385,1,7,2182153250),(322319,31,241234966671063559,1,7,2417035299),(322327,31,17889204008946047,1,7,1110475841),(322339,31,390090087491836931,1,6,37782593),(322349,31,479560619889437869,1,7,2183201859),(322397,31,237327258732175741,1,7,1142982817),(322403,31,158192774241569731,1,7,1142982721),(322409,31,542924270035855873,1,6,69240897),(322417,31,297241453628704121,1,7,1109427297),(322429,31,235199736758803805,1,7,2182153250),(322433,31,122208663510148585,1,7,2183201859),(322459,31,100280867135088971,1,7,2182153250),(322513,31,560377412315276825,1,6,303073313),(322523,31,648823658744016139,1,6,68227106),(322537,31,67940028193641857,1,7,1110475841),(322549,30,629658779154602789,1,6,34669605),(322559,30,677098543850451607,1,6,68225058),(322573,30,35054642954172365,1,7,2182153251),(322583,30,104171275345457791,1,7,1142982721),(322607,30,413196813799494631,1,6,35751010),(322613,30,246377936498655973,1,7,1146128449),(322627,30,100820164145017571,1,7,1109427297),(322633,30,388388418062041121,1,6,68192289),(322649,30,352204480351301521,1,6,70289473),(322669,30,638537962235862893,1,6,34702370),(322709,30,223625551705697413,1,7,2183332930),(322727,30,584834845165663087,1,6,68226082),(322747,30,574389457290941483,1,6,101746721),(322769,30,471751960072912153,1,6,68257826),(322783,30,380646661366983863,1,6,34669602),(322807,30,622992630301833887,1,6,37782593),(322849,30,130737935271771977,1,6,68192289),(322859,30,589019225199494587,1,6,68225058),(322877,30,564451384177530781,1,6,35751042),(322919,30,350121636531666607,1,6,69240961),(322963,29,51074776832408723,1,7,1110475841),(322969,29,619520568969992273,1,6,34767906),(322997,29,390623886676544869,1,6,68225058),(322999,29,151326309689672159,1,7,1109427265)]
def pmScanW310987_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(323003,29,298489184968750891,1,6,69240897),(323027,29,322306483272227923,1,6,136349761),(323053,29,118685045862704621,1,7,1141934113),(323077,29,333884982047827733,1,6,34702371),(323083,29,391894605930520283,1,6,34669602),(323087,29,454890108268206343,1,6,35783747),(323123,29,414642300090538483,1,6,70289473),(323137,29,301862679751611689,1,6,68192289),(323207,29,469423622082334351,1,6,35783810),(323243,29,164316840981701179,1,6,69241921),(323249,29,465099726719150137,1,6,69240929),(323273,29,522900354439985569,1,6,68232226),(323333,29,276275704203269653,1,6,37815362),(323339,29,45081698056827355,1,6,35718210),(323369,29,387342467225596993,1,6,69240897),(323377,29,352042988070642617,1,6,68193313),(323383,29,676263960458010719,1,5,1084449),(323413,28,514526892140488133,1,6,36734017),(323419,28,591533988390683531,1,6,68192289),(323467,28,642956283745387355,1,6,101747745),(323473,28,668062598106055769,1,5,2131009),(323507,28,455377269132652147,1,6,68226082),(323509,28,190621028939732837,1,6,68192289),(323537,28,211848657353974297,1,6,36766786),(323549,28,609856272816135421,1,6,70289473),(323567,28,647124763304051239,1,6,70289505),(323579,28,157210536101125867,1,6,69240961),(323599,28,240895374680781575,1,6,34669602),(323623,28,484850200550305775,1,6,135301153),(323647,28,600051663238567511,1,6,34735138),(323699,28,246714292847450035,1,6,69242945),(323707,28,22419562605585515,1,6,34669603),(323717,28,596278702495542421,1,6,69240929),(323759,28,318374123341133671,1,6,70289473),(323767,28,354325459653832415,1,6,34669606),(323789,28,410018464261190413,1,6,68257826),(323797,28,253497022798315589,1,6,34669602),(323803,28,212320866752845835,1,6,168855585),(323819,28,52622047978785787,1,6,35718242),(323837,28,224732036368680925,1,6,35718212),(323879,27,16833944851598575,1,6,35718210),(323903,27,570334169969788759,1,5,1117218),(323923,27,243586536969851603,1,6,36734017),(323927,27,325508144973733183,1,6,101812260),(323957,27,636920594881035685,1,5,2137153),(323987,27,156918114646867603,1,6,101812262)]
def pmScanW310987_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(324053,27,128219946720978757,1,6,68225058),(324067,27,83093188238793539,1,6,34669602),(324089,27,435024779322923761,1,6,68225058),(324097,27,525214179804478313,1,5,2131009),(324113,27,61467710627683801,1,6,35816514),(324119,27,657388420512608383,1,5,2196546),(324179,27,232842166551173587,1,6,68225058),(324209,27,184674933736453753,1,6,69240897),(324217,27,107458170630612593,1,6,34735139),(324223,27,588461342044895255,1,5,1115173),(324239,27,596424896012030599,1,5,2132033),(324293,27,443085234641373781,1,5,2196546),(324299,27,67603127978655259,1,6,35718214),(324319,27,448200549909842615,1,5,1084449),(324329,27,440012034958442113,1,5,2294850),(324397,26,584719125620137133,1,5,1083425),(324403,26,387117304758115571,1,5,1147938),(324419,26,23998591380716515,1,6,35718210),(324427,26,668509100092463003,1,5,1147939),(324439,26,220882416652317503,1,6,35685441),(324449,26,198579777742941961,1,6,39912514),(324469,26,194156096140557221,1,6,34669602),(324473,26,42019071128262001,1,6,69240897),(324497,26,584031541920763993,1,5,2132033),(324503,26,169100797924887295,1,6,135333923),(324517,26,227789186135697269,1,6,68192289),(324523,26,76245411882928955,1,6,35685441),(324529,26,348345249824344889,1,5,1115171),(324557,26,383290095604543501,1,5,1148962),(324587,26,109179686256989947,1,6,39912514),(324589,26,652954592175298541,1,5,5276737),(324593,26,639924613858871545,1,5,2163779),(324617,26,625394551738824289,1,5,4261058),(324637,26,270145798571814077,1,6,34669602),(324673,26,379193928321064745,1,5,1115172),(324697,26,345183543632138129,1,5,3179617),(324707,26,202042620107276995,1,6,35718213),(324733,26,74723647527200861,1,6,68192289),(324743,26,664931105165720719,1,5,2135105),(324757,26,167206601304761477,1,5,1086497),(324763,26,467093907471528011,1,5,2131009),(324799,26,42785338302919127,1,6,35685473),(324809,26,292757773877203873,1,5,1148962),(324839,26,21755675289466159,1,6,102795329),(324847,26,163804576460236583,1,5,1147940),(324869,26,175982512901899285,1,5,1117218),(324889,25,178092964065733841,1,6,41976897),(324893,25,247986614893712317,1,5,2163970),(324949,25,200826522844008389,1,6,35685441),(324953,25,18174682163725969,1,6,68226082),(324977,25,166092683678755705,1,5,2133057),(324979,25,520511106166123187,1,5,2131105)]
def pmScanW310987_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(325019,25,286011549507152203,1,5,1148962),(325027,25,334612673963714435,1,5,1084449),(325043,25,678413082993050227,1,5,2132065),(325063,25,657318363095433551,1,5,1083425),(325079,25,244840151130554047,1,5,1116194),(325093,25,95853667657837877,1,6,68192289),(325133,25,493652846431613389,1,5,2134081),(325153,25,134018194097565257,1,5,1083425),(325163,25,290347445999660731,1,5,1148962),(325187,25,460446947306951395,1,5,1118244),(325189,25,63954381562463957,1,6,35685473),(325217,25,145707943623783433,1,5,2132033),(325219,25,242856320042998979,1,5,1115171),(325229,25,426151359145232749,1,5,1116196),(325307,25,605001475723945003,1,5,2196548),(325309,25,351247634171902493,1,5,1083425),(325343,25,514861086927004855,1,5,1116199),(325349,25,241943349191281717,1,5,1116194),(325439,24,371475100723100503,1,5,2196546),(325447,24,78520573022567375,1,6,34669604),(325463,24,290245042647352639,1,5,2163778),(325477,24,259003309928993717,1,5,1115170),(325513,24,137501536658722529,1,5,1084449),(325517,24,15487658835823693,1,6,135432227),(325537,24,131332945086845129,1,5,5276769),(325597,24,296712360351969533,1,5,1246243),(325607,24,109469611969593391,1,5,1181730),(325643,24,167326218111127771,1,5,2132033),(325667,24,605437472632426243,1,5,2132033),(325673,24,424395154072107841,1,5,2132033),(325693,24,301882230767236253,1,5,4228161),(325709,24,631283153960299405,1,5,2134081),(325723,24,208675541984710283,1,5,1083425),(325729,24,510386295167066633,1,5,2131009),(325747,24,532591340883761075,1,5,1085473),(325769,24,77254531063803361,1,5,1116194),(325777,24,3750614358946649,1,5,1083425),(325783,24,341414286792285695,1,5,1083425),(325807,24,86236345354345319,1,5,3179617),(325813,24,279968500921910885,1,5,2131009),(325849,24,568624926869266193,1,4,33857),(325877,24,624106616389019173,1,4,99395),(325883,24,574232222106044395,1,5,2163779),(325889,24,13381060284095593,1,5,1148962),(325939,24,258290804392838387,1,5,2131073),(325943,24,395215537048359007,1,5,2163842),(325957,24,60524175417123797,1,5,1115170),(325987,24,428180508183651779,1,5,1115170),(325993,24,482978601615145985,1,4,34849),(325999,24,82305645992110247,1,5,1115170)]
def pmScanW310987_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(326023,24,295361785273877903,1,5,1115170),(326057,23,310336285007259073,1,5,2196547),(326063,23,197625041384249959,1,5,2133057),(326083,23,399428444214312803,1,5,7373889),(326087,23,631567547463171919,1,4,66658),(326099,23,341573597647983187,1,5,2132065),(326113,23,585867447264199817,1,5,2131137),(326143,23,47060615608336535,1,5,2131009),(326147,23,290297290093794595,1,5,2163779),(326149,23,364263390186497813,1,5,1147938),(326153,23,47749944392349793,1,5,1116194),(326189,23,117919915172116909,1,5,2132033),(326203,23,501984887158120619,1,5,1084449),(326219,23,156404945342717083,1,5,1148962),(326309,23,120923512342773877,1,5,2132065),(326323,23,178573047954576755,1,5,1115171),(326353,23,173604437070171929,1,5,1084449),(326437,23,680467916633073653,1,4,164900),(326449,23,57375804503639993,1,5,1213474),(326479,23,191866783347163079,1,5,1083425),(326497,23,49985385347794697,1,5,1085473),(326503,23,467953375025700527,1,4,34849),(326539,23,335777371259028827,1,5,2131073),(326549,23,675864721558105477,1,4,34913),(326567,23,48999700860367471,1,5,2132065),(326597,23,390262021531028821,1,4,132194),(326609,23,485386993892636185,1,4,40001),(326617,23,370648651693827089,1,4,34849),(326633,23,25427739837582721,1,5,2196546),(326657,23,3622732606759273,1,5,2196549),(326659,23,530526472310110499,1,4,34849),(326687,22,70496314826939767,1,5,3183681),(326693,22,85903215401122549,1,5,1120290),(326707,22,196153326405966323,1,5,1083425),(326737,22,611865739066433945,1,4,66595),(326773,22,245120332725913253,1,5,1083425),(326779,22,636980393787041387,1,4,33889),(326863,22,307615853394968135,1,4,33857),(326867,22,135978400195686739,1,5,7406690),(326869,22,432668496902706245,1,4,33857),(326903,22,258589890153154207,1,5,2163810),(326923,22,7101451055428571,1,5,1147938),(326939,22,73097298545213899,1,5,2132033),(326947,22,375897828935699459,1,4,34849),(326983,22,635879149430246351,1,4,34849),(326993,22,48088164621887641,1,5,2132033)]
def pmScanW310987_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(327017,22,10281706011248641,1,5,1148962),(327023,22,77789577373757095,1,5,2132033),(327059,22,33573542882369683,1,5,1148962),(327079,22,13708576169233007,1,5,2131073),(327127,22,477095518658748095,1,4,35873),(327133,22,151328887039450877,1,5,2131105),(327163,22,412837033785547499,1,4,33857),(327179,22,247806354838784731,1,4,67618),(327193,22,115389753801530321,1,5,2131009),(327203,22,271779175885627651,1,4,34881),(327247,22,638195371324397255,1,4,66595),(327263,22,101897494040339767,1,5,2163810),(327277,22,655634976040627565,1,4,35873),(327289,22,226248087192347249,1,4,66595),(327317,22,91838948614252165,1,5,2133057),(327319,22,245557142140666367,1,4,34849),(327337,22,176064932294748353,1,4,33857),(327343,22,17227769374338407,1,5,1083425),(327347,22,676505378313759091,1,4,34913),(327407,21,29194568963438887,1,5,7375937),(327409,21,272309212524529145,1,4,35873),(327443,21,77151912353231635,1,5,2132033),(327463,21,543441729747692783,1,4,66594),(327469,21,541186991795079341,1,4,34849),(327473,21,450789388233655225,1,4,66627),(327479,21,371974476822794335,1,4,66626),(327493,21,520030454696136149,1,4,33857),(327499,21,47048919343287707,1,5,2131297),(327529,21,244691888897850881,1,4,66594),(327553,21,359022913747988969,1,4,66594),(327557,21,553539742795083157,1,4,66626),(327583,21,78496266619590647,1,5,1115170),(327619,21,106510385843582819,1,5,2131009),(327647,21,208651877468370871,1,4,34977),(327667,21,666515960564616755,1,4,33857),(327689,21,670210021902230113,1,4,100386),(327707,21,518418009857770699,1,4,66658),(327737,21,121640409311108785,1,4,68644),(327739,21,631969637215150763,1,4,33857),(327757,21,590276905797506957,1,4,66594),(327779,21,379583436751337155,1,4,68642),(327799,21,222227514507720479,1,4,34849),(327809,21,478094174720018665,1,4,36929),(327823,21,72801105374259335,1,4,33857),(327827,21,553193642210222995,1,4,66628),(327829,21,10364265077340293,1,4,33857),(327869,21,264783899812035613,1,4,100386),(327889,21,13861271492475161,1,5,3179585),(327917,21,668397343589114605,1,4,66627),(327953,21,55248305519556313,1,4,67618),(327967,21,136090012296605303,1,4,34849),(327983,21,217733496077701351,1,4,197698)]
def pmScanW310987_19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(328037,21,471938252108786101,1,4,34945),(328067,21,516807224322297763,1,4,34881),(328093,21,334476206556904253,1,4,34849),(328103,21,140675163795094639,1,4,37953),(328109,21,646672102798380589,1,3,2113),(328127,21,110832626363313367,1,4,66626),(328129,21,621690211862074793,1,4,33857),(328177,20,664550522840439545,1,4,33857),(328213,20,446128053316151045,1,4,66595),(328243,20,213615538650444275,1,4,66595),(328249,20,455122188161580209,1,4,34849),(328277,20,479501439325526725,1,4,66627),(328283,20,331573815941170315,1,4,66628),(328303,20,119337791378920871,1,4,33857),(328327,20,319545766743578255,1,4,35873),(328333,20,204312567382369613,1,4,66594),(328373,20,576261910253167717,1,4,67618),(328379,20,265398648807337003,1,4,100386),(328397,20,9356936796572941,1,4,99458),(328429,20,584383910592152813,1,4,33857),(328439,20,129500574229623967,1,4,66658),(328513,20,469436911835363369,1,4,35873),(328519,20,397055004564386255,1,4,35873),(328543,20,342030741424445495,1,4,66595),(328579,20,61219344340009379,1,4,33857),(328589,20,625583245395433549,1,3,1092),(328619,20,608421074196908347,1,3,2145),(328633,20,341191061024098097,1,4,34849),(328639,20,105531602711920343,1,4,33857),(328667,20,364047065915450635,1,4,66629),(328687,20,25516296131277863,1,4,34849),(328753,20,505756226568218297,1,4,66594),(328787,20,303447738760559059,1,4,66658),(328789,20,360730346287967429,1,4,33857),(328813,20,353907003641151341,1,4,33857),(328829,20,418624999096468573,1,4,100386),(328837,20,585701744558702741,1,3,2081),(328849,20,480337088151721817,1,3,1185),(328883,20,486749591500452211,1,3,2113),(328897,20,593595229000473257,1,3,7201),(328919,20,13140660884717503,1,4,100386)]
def pmScanW310987_20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(329009,19,244993645436530105,1,4,35905),(329027,19,91140239117632483,1,4,34881),(329053,19,420430386482009981,1,4,33857),(329059,19,465625074385942979,1,4,66596),(329083,19,10230888963719531,1,4,33857),(329089,19,300160374794927081,1,4,34849),(329123,19,497405231389699459,1,3,3137),(329143,19,512071164965686751,1,4,34849),(329167,19,489612723689626439,1,4,33889),(329177,19,434083543765015057,1,4,68642),(329207,19,530872702216768927,1,4,66626),(329209,19,280169279979091697,1,4,33889),(329233,19,8498616759368153,1,4,66594),(329243,19,459940839609477835,1,3,2113),(329257,19,93478681388377409,1,4,66594),(329269,19,315554242578138341,1,4,33857),(329293,19,416114567857546637,1,4,66594),(329297,19,656855573350000537,1,3,3106),(329299,19,98752419345483731,1,4,66594),(329317,19,111568570442251445,1,4,36897),(329333,19,418750290273089701,1,4,100386),(329347,19,628552987356260003,1,3,2081),(329387,19,682286231936371771,1,3,2082),(329419,19,581689241040823835,1,3,1089),(329473,19,74112735119662697,1,4,33921),(329489,19,40073157832507609,1,4,34881),(329503,19,481452907236384887,1,3,1121),(329557,19,393374433054194117,1,4,66594),(329587,19,285152431590580403,1,4,99363),(329627,19,448844275326583627,1,3,1090),(329629,19,227147418543870269,1,4,33857),(329639,19,389893415892716143,1,4,99394),(329657,19,251908853641329457,1,4,66626),(329663,19,481888854760583383,1,3,2113),(329677,19,196176838107157517,1,4,66594),(329683,19,263473288465956947,1,4,33889),(329717,19,681386473607808805,1,3,3137),(329723,19,122383345932669163,1,4,67618),(329773,19,236205806139596717,1,4,66594),(329779,19,637275581847392243,1,3,2081),(329789,19,159724196372969629,1,4,34881),(329803,19,440471312663422619,1,3,1058),(329863,18,349694940420905615,1,4,66595),(329867,18,516611846033845339,1,3,2145),(329873,18,214509533509911385,1,4,67621),(329899,18,501512509942298171,1,3,1058),(329947,18,269995237873486859,1,4,66594),(329957,18,229128473364210229,1,4,34913),(329969,18,555718609945766905,1,3,1090),(329977,18,329905222093945841,1,4,132130),(329993,18,459508679853787489,1,3,1090),(329999,18,289406084910947335,1,4,35905)]
def pmScanW310987_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(330017,18,96276694636733257,1,4,66626),(330019,18,664368999889407491,1,3,1089),(330047,18,462858879301575511,1,3,2082),(330053,18,677100428565816277,1,3,2082),(330067,18,31704524182526675,1,4,66599),(330097,18,603418587070773113,1,3,1089),(330103,18,382069318534289951,1,3,2081),(330133,18,347104972655725445,1,4,33857),(330139,18,116373060548551499,1,4,34849),(330167,18,425220127156355551,1,3,2082),(330199,18,37085758928455871,1,4,33857),(330203,18,347522540520858379,1,3,1090),(330217,18,520861927296552833,1,3,1089),(330227,18,420359838934340659,1,3,2145),(330229,18,66656669782266149,1,4,34849),(330287,18,263092149596423143,1,4,99395),(330313,18,415571486341048865,1,3,2081),(330329,18,408779856512657809,1,3,2113),(330347,18,77263913291028091,1,4,34945),(330383,18,530815174365497479,1,3,1090),(330389,18,386882694775721605,1,3,3106),(330409,18,20709576296455361,1,4,34849),(330413,18,493405817366050093,1,3,2082),(330427,18,123614944898970155,1,4,66596),(330433,18,467469560573584553,1,3,1058),(330439,18,174427736723656271,1,4,33857),(330469,18,38037340943173685,1,4,66594),(330509,18,612045299627974861,1,3,2082),(330557,18,355760843140260253,1,3,2083),(330563,18,35239257098772451,1,4,132162),(330587,18,193021480922192779,1,4,66722),(330607,18,649657282778694311,1,3,1121),(330623,18,197940617805678871,1,3,1090),(330643,18,449599806195746963,1,3,2081),(330679,18,27990333088988639,1,4,34849),(330683,18,651201533684855083,1,3,2082),(330689,18,36185524791688105,1,4,35905),(330697,18,658994249719680161,1,3,1058),(330703,18,339666187283966279,1,3,1089),(330719,18,489058208646818743,1,3,2113),(330749,18,5483706939128029,1,4,66627),(330767,18,68735954073742087,1,4,66626),(330787,18,41166322139894531,1,4,33921),(330823,18,155578818639833807,1,3,1058),(330839,17,170119943240853055,1,4,66626),(330853,17,263261953020493493,1,3,1089),(330857,17,633924426499297537,1,3,1090),(330859,17,676462697169791099,1,3,2081),(330887,17,419953796977329295,1,3,1094),(330899,17,550400674499429779,1,3,2083),(330907,17,245369701692907595,1,3,1089),(330917,17,655572228564104821,1,3,2082),(330943,17,644984091735061463,1,3,1089),(330983,17,664812325209578287,1,3,1218),(330997,17,10932571477938725,1,4,33857)]
def pmScanW310987_22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(331013,17,277800692897606677,1,3,2082),(331027,17,303610373642734355,1,3,3105),(331043,17,474889066598763523,1,3,1090),(331063,17,220070219511782495,1,3,1059),(331099,17,642625125401418635,1,3,1058),(331127,17,296593379535767071,1,3,2305),(331147,17,527820405237163355,1,3,1089),(331153,17,4569063708403289,1,4,33857),(331159,17,503343090529913087,1,3,2081),(331183,17,586541872198369895,1,3,1059),(331207,17,267464338616724815,1,3,6177),(331217,17,155530293022602265,1,3,1091),(331249,17,618944088135761657,1,3,1058),(331259,17,437730934492145899,1,3,1091),(331277,17,618898354840153549,1,3,2241),(331307,17,586183754177401531,1,3,2082),(331319,17,135656036205646687,1,3,2082),(331333,17,48863287698460373,1,4,33857),(331337,17,492586382877382177,1,3,3137),(331349,17,544687165088265925,1,3,3137),(331369,17,661265159137470209,1,3,1089),(331399,17,355420907737350287,1,3,2081),(331489,17,462393496966064009,1,3,2081),(331519,17,383202246896614295,1,3,1058),(331523,17,563925104094442531,1,3,1090),(331537,17,324917245878581465,1,3,1060),(331543,17,382091487061838207,1,3,1121),(331547,17,521234474654292427,1,3,1090),(331553,17,51467935985233225,1,4,67619),(331579,17,204749093688390059,1,3,1061),(331589,17,538387122457071061,1,3,2113),(331603,17,96005295520451795,1,3,1089),(331609,17,175395675269119121,1,3,1058),(331613,17,18727699264961917,1,4,67618),(331663,17,634789070688502151,1,3,1058),(331693,17,66712913025683501,1,3,2081),(331697,17,138803342898470713,1,3,1092),(331739,17,409097790590138635,1,3,4130),(331753,17,218101724652667265,1,3,2081),(331769,17,153859128760138993,1,3,1090),(331777,17,454821663195802985,1,3,1089),(331819,17,256155396315031739,1,3,2081),(331883,17,280768925719191163,1,3,2082),(331889,17,530468500504934521,1,3,2113),(331897,17,126283295768236145,1,3,1089),(331907,17,192337856510280355,1,3,1097),(331909,17,198974641525122197,1,3,2081),(331937,16,190344002054549449,1,3,1122),(331943,16,217612383618519919,1,3,3137),(331957,16,210959674322281061,1,3,1058),(331967,16,116320257734103511,1,3,2145),(331973,16,321263789054810197,1,3,1122),(331999,16,477346538512890551,1,3,2081)]
def pmScanW310987_23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(332009,16,237137098016862337,1,3,2145),(332069,16,385231822105575925,1,3,3137),(332099,16,34377852106235875,1,4,36929),(332117,16,359778959162099653,1,3,1092),(332147,16,396349943743771315,1,3,3137),(332159,16,549924973403106583,1,3,2082),(332183,16,392179993385189119,1,3,4130),(332203,16,571710967905679163,1,3,2081),(332219,16,356227234004498731,1,3,1090),(332273,16,79627908545510137,1,3,1122),(332287,16,126206383484664983,1,3,1089),(332303,16,601703918914439431,1,3,2113),(332309,16,628004833080382213,1,3,2113),(332317,16,519789107490617021,1,3,1121),(332393,16,439117469600705281,1,3,2082),(332399,16,101813603148446119,1,3,1091),(332447,16,169308936733401847,1,3,3106),(332467,16,392141989108989299,1,3,2081),(332477,16,494035248339849757,1,3,1090),(332489,16,525603329199072673,1,3,1090),(332509,16,322581188854779389,1,3,1059),(332513,16,582693482921321353,1,2,65),(332567,16,256763599408098175,1,3,1091),(332569,16,414256357071238865,1,3,1058),(332573,16,653780615591114173,1,2,65),(332617,16,349168532176937249,1,3,1153),(332623,16,372131419995418055,1,3,1059),(332687,16,685777513148654983,1,2,65),(332699,16,292282286405417803,1,3,1090),(332729,16,346516201517578033,1,3,1090),(332743,16,172516150522733903,1,3,2081),(332749,16,499923700968272909,1,3,2081),(332803,16,557871051854162723,1,2,33),(332873,16,488365581450618913,1,3,2113),(332887,16,433163555810344511,1,3,2081),(332903,16,338222583582088111,1,3,2113),(332933,16,192226750833035413,1,3,2113),(332947,16,521701642093608851,1,3,1121),(332987,16,460429480123926571,1,3,1186),(332989,16,568900753632958493,1,2,34),(332993,16,440157504611289769,1,3,4161)]
def pmScanW310987_24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(333023,16,172179724000436407,1,3,1186),(333029,16,377402090051248693,1,3,2082),(333049,16,297759088365707249,1,3,1089),(333097,16,584630506762292801,1,2,34),(333107,16,99206184821131507,1,3,1090),(333139,15,574013117544296147,1,3,1121),(333197,15,429928023212854861,1,3,1122),(333209,15,278957437800773713,1,3,2082),(333227,15,612581521279658299,1,2,34),(333233,15,455326314965735737,1,3,1122),(333253,15,285697160354932565,1,3,1089),(333269,15,120585895140564805,1,3,3137),(333283,15,209484263707697987,1,3,1058),(333287,15,452253647522063407,1,3,3106),(333323,15,163118137911491803,1,3,2082),(333337,15,613955313161491409,1,2,161),(333349,15,255657102535803125,1,3,1058),(333367,15,305915028695206751,1,3,1058),(333419,15,191715343292379259,1,3,2113),(333427,15,437722836292138931,1,3,2081),(333433,15,464663909132407409,1,3,1089),(333449,15,543122391152328673,1,2,34),(333457,15,325421958866490713,1,3,2081),(333479,15,162453687645888367,1,3,2082),(333493,15,652763846487343205,1,2,65),(333497,15,256194734177934385,1,3,3137),(333503,15,634197942215299543,1,2,66),(333517,15,465984272971745549,1,3,1153),(333533,15,391929410248740349,1,3,1090),(333539,15,549777508495580227,1,2,34),(333563,15,344778533267666923,1,3,2082),(333589,15,30372220611835397,1,3,1058),(333623,15,620036272005363295,1,2,65),(333647,15,79518023939640775,1,3,3107),(333673,15,576462097760808449,1,2,65),(333679,15,157873868668941479,1,3,1059),(333713,15,561970023534845017,1,2,130),(333737,15,563585566393937857,1,2,65),(333757,15,579809888404370717,1,2,34),(333769,15,386568635789058209,1,3,1059),(333779,15,256445046459878995,1,3,4130),(333787,15,67840043182538507,1,3,3105),(333793,15,82683601928541833,1,3,1058),(333857,15,140235513732824137,1,3,4161),(333923,15,411808663122087619,1,2,34),(333959,15,249565961198434447,1,3,1154),(333973,15,624704943024406661,1,2,34),(333989,15,263300435463705205,1,3,5154),(333997,15,141898746938422061,1,3,1121)]
def pmScanW310987_25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(334043,15,145481742187222027,1,3,2082),(334049,15,56671707632291209,1,3,2083),(334057,15,480707597676148865,1,2,35),(334093,15,240545408595729101,1,3,1089),(334099,15,226305443764814099,1,3,2081),(334127,15,145300233588654823,1,3,2084),(334133,15,370099018901682661,1,2,34),(334157,15,673102797083571853,1,2,65),(334177,15,256066509457881353,1,3,1089),(334183,15,343549208780930735,1,3,1061),(334189,15,428774874016373357,1,2,34),(334199,15,331121700272271391,1,2,65),(334247,15,272122391954530927,1,3,3106),(334289,15,70890564742428697,1,3,2082),(334297,15,338408142760140305,1,2,33),(334319,15,533751750983200807,1,2,34),(334379,15,526033796348478139,1,2,65),(334387,15,48367898484065267,1,3,1089),(334393,15,223255570254458033,1,3,1058),(334403,15,370078095520299235,1,2,35),(334423,15,33939606699710015,1,3,1059),(334427,15,4278331906796683,1,3,2113),(334429,15,69618971887892093,1,3,2081),(334487,14,659773020338671615,1,2,67),(334493,14,416990431140794941,1,2,66),(334507,14,287108395611575867,1,3,3105),(334513,14,698013240073665593,1,2,34),(334547,14,650902383310414675,1,2,67),(334549,14,277996741393241669,1,3,1059),(334603,14,371649992647340507,1,3,2081),(334619,14,530144183823739339,1,2,67),(334637,14,501127055914235053,1,2,70),(334667,14,406451923665744283,1,2,65),(334693,14,663595338633832373,1,2,65),(334717,14,549092768200554845,1,2,65),(334753,14,242437562475416777,1,3,1121),(334759,14,253499960216164463,1,3,1058),(334787,14,486259027026450787,1,2,65),(334793,14,445469765878541473,1,2,34),(334843,14,514064784742308587,1,2,33),(334877,14,147014232310540477,1,3,3137),(334889,14,336377905559328577,1,3,1218),(334897,14,692653355030478521,1,2,34),(334963,14,398731813017568691,1,2,65),(334973,14,47566165574751325,1,3,1091),(334987,14,205863293191080539,1,3,2081)]
def pmScanW310987_26 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(335009,14,147157854499275721,1,3,2082),(335029,14,67497506895045221,1,3,1058),(335033,14,650440585394597425,1,2,65),(335047,14,278113300272653903,1,3,1061),(335057,14,604796378892987673,1,2,68),(335089,14,146187157460146169,1,3,1089),(335107,14,300141150198328355,1,3,1061),(335113,14,49250365163117921,1,3,1058),(335117,14,99224044275635917,1,3,3137),(335123,14,513136261405030675,1,2,40),(335149,14,381534423638358701,1,2,33),(335173,14,366964048139228117,1,2,33),(335207,14,372093230138414767,1,2,65),(335213,14,403523966313389677,1,2,98),(335249,14,551065371318924889,1,2,65),(335299,14,30819208067083619,1,3,1060),(335323,14,194415616421089547,1,3,1185),(335347,14,96252535823493683,1,3,2081),(335383,14,620920913908202111,1,2,34),(335417,14,644031680843776177,1,2,66),(335429,14,17176745189990101,1,3,2113),(335449,14,275882904779480465,1,2,33),(335453,14,23094241961070205,1,3,2113),(335459,14,44326220024843971,1,3,2082),(335473,14,452017449134176889,1,2,34),(335477,14,232675437546923173,1,3,2113),(335507,14,446915531837250451,1,2,34),(335519,14,637099532107131127,1,2,193),(335527,14,261747021333688175,1,2,35),(335557,14,651061869700579925,1,2,65),(335579,14,691175176021541899,1,2,35),(335633,14,11363758839245017,1,3,2145),(335653,14,460489363726646261,1,2,65),(335663,14,680736613777875175,1,2,65),(335669,14,559705779176015845,1,2,66),(335689,14,257298338309248289,1,2,33),(335719,14,274949523858041519,1,2,33),(335729,14,702674347980603769,1,2,65),(335743,14,359581626001768727,1,2,97),(335747,14,257607476986281379,1,2,97),(335807,14,657620332202250967,1,2,65),(335809,14,459414615743694761,1,2,33),(335843,14,94557088755258691,1,3,2082),(335857,14,478032423097134329,1,2,33),(335879,14,244381890914379535,1,2,65),(335893,14,440078084417531141,1,2,65),(335897,14,636525699644926417,1,2,34),(335953,13,486124384347717017,1,2,129),(335957,13,240853418472056005,1,3,1096),(335999,13,515432381311801879,1,2,65)]
def pmScanW310987_27 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(336059,13,370246334488336939,1,2,67),(336079,13,407115227755078727,1,2,33),(336103,13,243364881711820079,1,2,33),(336143,13,162347602815521287,1,3,2145),(336157,13,607483302593648573,1,2,35),(336163,13,348803274908945411,1,2,34),(336199,13,195017745915296207,1,2,34),(336223,13,212622428815324727,1,3,2081),(336227,13,48015106302943171,1,3,2082),(336247,13,565168956414631967,1,2,34),(336263,13,404446800719026063,1,2,66),(336307,13,83596610622564467,1,3,3105),(336317,13,88647695192837917,1,3,1090),(336353,13,70715937356168329,1,3,3137),(336373,13,326134065304937765,1,2,33),(336397,13,510317155833631181,1,2,33),(336403,13,24434506827669011,1,3,1058),(336419,13,586561864476586243,1,2,34),(336437,13,341713186247310565,1,2,68),(336499,13,255916420346922419,1,2,65),(336503,13,578892603427836703,1,2,65),(336527,13,447014579216521351,1,2,130),(336529,13,222384154751621465,1,2,34),(336563,13,118893873054375283,1,3,2082),(336577,13,604161507021294761,1,2,33),(336587,13,125386998075781147,1,3,3106),(336593,13,197618716050073369,1,2,65),(336599,13,85550932849625023,1,2,65),(336613,13,569105451721589813,1,2,33),(336643,13,277691068947965987,1,2,97),(336649,13,515988790057858913,1,2,65),(336653,13,433646182727817421,1,2,34),(336667,13,476013496944859595,1,2,37),(336683,13,372459723050841019,1,2,65),(336689,13,226174817112342457,1,2,34),(336703,13,375868139236173143,1,2,34),(336727,13,189549616448774975,1,2,37),(336767,13,453797066068544791,1,2,34),(336769,13,513370821722467817,1,2,34),(336773,13,250968202277558677,1,2,130),(336793,13,349810477785999953,1,2,65),(336803,13,213233625369197443,1,2,34),(336823,13,213836875059382751,1,2,34),(336829,13,89725962046601501,1,2,34),(336857,13,38621872317486097,1,3,5154),(336863,13,249491807966486455,1,2,35),(336887,13,535327706071391647,1,2,34),(336899,13,178144014147902755,1,2,66),(336929,13,413407606350311497,1,2,98),(336977,13,685832206217472409,1,2,98),(336983,13,465837667052483647,1,2,129),(336989,13,492726812401645693,1,2,65)]
def pmScanW310987_28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(337013,13,22078089699802789,1,2,65),(337039,13,696759077918277767,1,2,34),(337049,13,268373821349781841,1,2,34),(337069,13,440410061973344045,1,2,34),(337097,13,216473957490293665,1,2,35),(337153,13,310563405422170217,1,2,34),(337189,13,448665636230636021,1,2,33),(337213,13,675363645473874845,1,2,35),(337217,13,482222860002199081,1,2,34),(337223,13,555984398213562319,1,2,65),(337277,13,232685811808879453,1,2,67),(337279,13,116621370302488343,1,2,34),(337283,13,391878805465434019,1,2,65),(337313,13,484772658985620169,1,2,66),(337327,13,511027022710339175,1,2,35),(337339,13,194415515885227307,1,2,33),(337343,13,6183593095287511,1,3,2082),(337349,13,600944172370017109,1,2,65),(337369,13,641089604431084049,1,2,35),(337397,13,710314569175064869,1,1,1),(337427,13,666589825002759187,1,2,65),(337453,13,110560531368363437,1,2,34),(337487,13,115953882924773575,1,2,67),(337489,13,170540112733771673,1,2,33),(337517,13,640362719039796589,1,1,2),(337529,13,579710166834119281,1,2,66),(337537,13,698692390524400361,1,1,1),(337543,13,395437047928140431,1,2,34),(337607,13,407108915046850639,1,2,97),(337609,13,202289184483553697,1,2,34),(337627,13,161988675671032331,1,2,33),(337633,13,688152823071231881,1,2,33),(337669,12,534700013637289493,1,2,65),(337697,12,87939365689963849,1,3,2177),(337759,12,26614416649203767,1,3,1058),(337817,12,431922558230660689,1,2,34),(337837,12,190574161524721709,1,2,33),(337853,12,619569410133514525,1,2,65),(337859,12,64035533791900003,1,3,1090),(337867,12,120986356594357019,1,2,34),(337873,12,476259774147430937,1,2,34),(337903,12,645302492246002727,1,2,34),(337907,12,484871604018964531,1,2,34),(337949,12,98925126676077757,1,2,34),(337957,12,305549139360010997,1,2,65),(337969,12,109438691503514297,1,2,34),(337973,12,407209140685782757,1,2,97),(337999,12,538264065401046215,1,2,65)]
def pmScanW310987_29 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(338027,12,201599243566657147,1,2,66),(338119,12,481013953136859215,1,2,33),(338137,12,485946500308670225,1,2,65),(338153,12,603850308636829825,1,2,35),(338159,12,490975668574484263,1,2,65),(338167,12,702095795818228895,1,1,1),(338183,12,591516115556964367,1,2,98),(338197,12,129048974507394053,1,2,33),(338203,12,590503130362854347,1,2,161),(338207,12,311539123688385655,1,2,65),(338237,12,131078808118911901,1,2,34),(338263,12,648780382287886655,1,1,1),(338267,12,405524051099699083,1,2,67),(338279,12,677481489619035823,1,1,1),(338287,12,53701418774908583,1,2,38),(338293,12,559245080234604965,1,2,35),(338309,12,397829957127803797,1,2,130),(338323,12,112850656069849235,1,2,33),(338347,12,134547791601851195,1,2,65),(338369,12,414261118640467369,1,2,65),(338383,12,191007253593242951,1,2,34),(338389,12,301344559617355589,1,2,65),(338407,12,603724538670446639,1,2,33),(338413,12,355045647676755437,1,2,129),(338449,12,236826529094489561,1,2,65),(338473,12,281983141695039809,1,2,33),(338497,12,102894262328391977,1,2,33),(338543,12,592485806067225511,1,2,34),(338567,12,650354616503842447,1,1,1),(338573,12,576991888217451853,1,2,66),(338579,12,315965611330382227,1,2,98),(338609,12,132502046079290425,1,2,34),(338659,12,32365425200358467,1,2,34),(338669,12,68288476472123629,1,2,68),(338683,12,1616198634043883,1,2,65),(338687,12,425503828416134551,1,2,97),(338707,12,640759512949807379,1,2,33),(338747,12,25846204127175595,1,2,68),(338753,12,698761543816220713,1,1,2),(338777,12,460066127051569297,1,2,34),(338803,12,299982327619694771,1,2,33),(338839,12,287500328085400319,1,2,35),(338867,12,659404021768765555,1,1,5),(338893,12,619560688006850573,1,1,1),(338909,12,440603923488252157,1,2,97),(338959,12,279350790793927943,1,2,34),(338993,12,524711096686845625,1,2,67),(338999,12,174748758010711903,1,2,65)]
def pmScanW310987_30 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(339023,12,140787867536743111,1,2,34),(339049,12,284276098901053697,1,2,97),(339103,12,704031783079140599,1,1,1),(339107,12,11035678767941251,1,2,98),(339127,12,648617644060787423,1,1,3),(339139,12,87082181636937827,1,2,97),(339173,12,104231862148504117,1,2,129),(339187,12,592373230083718451,1,2,97),(339223,12,163498454260106111,1,2,65),(339239,12,128895674107575535,1,2,66),(339247,12,96494182523408615,1,2,65),(339257,12,373990840263500209,1,2,162),(339289,12,602011441683523217,1,1,1),(339307,12,559375936200184187,1,1,2),(339323,12,377906067690731371,1,2,65),(339373,12,348662076505949741,1,2,34),(339413,12,189721948728955717,1,2,97),(339433,12,73765018723187585,1,2,65),(339467,12,546801081323057371,1,1,2),(339517,12,96537432867572381,1,2,34),(339527,12,432077805355162831,1,2,34),(339539,12,631240237695291859,1,1,3),(339583,12,336426784093751831,1,2,33),(339589,12,311861825665694357,1,2,97),(339617,11,651768968901870025,1,2,65),(339637,11,515383769512375397,1,2,34),(339649,11,279541691168530601,1,2,34),(339653,11,19010901896034901,1,2,66),(339659,11,156757996486465051,1,2,66),(339673,11,314058639328416017,1,2,34),(339679,11,342468672630731447,1,2,34),(339707,11,362589530737936363,1,2,65),(339727,11,628014618124420103,1,2,35),(339749,11,198410601730062325,1,2,34),(339769,11,101222295097221041,1,2,34),(339799,11,386178723497265983,1,2,33),(339817,11,405099214943925761,1,2,129),(339827,11,684217756065456307,1,1,2),(339839,11,342498049279490839,1,2,71),(339863,11,352406931511814911,1,2,34),(339887,11,568514383210472551,1,2,130),(339943,11,329050200960927791,1,2,65),(339959,11,670200874538505631,1,1,2)]
def pmScanW310987_31 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(340007,11,272986139358268399,1,2,194),(340027,11,230767044178617515,1,2,33),(340037,11,87852521852376277,1,2,66),(340049,11,165370836718820761,1,2,65),(340057,11,147248165354347409,1,2,97),(340063,11,634879885628120375,1,1,1),(340073,11,58479848729197825,1,2,65),(340079,11,70157510004667303,1,2,34),(340127,11,139784132135213815,1,2,65),(340129,11,93478526059278281,1,2,65),(340169,11,373474543380633505,1,2,65),(340183,11,177150843980818367,1,2,34),(340237,11,530660882014346957,1,2,33),(340267,11,520661762376106427,1,1,1),(340283,11,600321892195228075,1,1,1),(340297,11,669260562538871585,1,1,1),(340337,11,376138153112473465,1,2,65),(340339,11,302654069969052851,1,2,33),(340387,11,169062090922943363,1,2,35),(340393,11,175829372259038657,1,2,97),(340409,11,124491277984864561,1,2,34),(340429,11,272752698659358221,1,2,33),(340447,11,141689688675941303,1,2,65),(340477,11,630136772729443037,1,1,1),(340519,11,257811169996768751,1,2,65),(340559,11,708909205575738055,1,1,1),(340573,11,23536309135154813,1,2,34),(340577,11,593893488656939017,1,1,2),(340583,11,565707475113932719,1,1,2),(340619,11,465233443328724571,1,2,66),(340633,11,433360176648790865,1,2,65),(340643,11,116291411262313603,1,2,66),(340657,11,42600556001494073,1,2,65),(340687,11,446516757723950663,1,2,65),(340693,11,151826133245319749,1,2,34),(340709,11,181047235126771765,1,2,34),(340723,11,717277829365456691,1,1,1),(340757,11,506164616542845445,1,1,3),(340777,11,552770027279450177,1,1,1),(340787,11,55593409201829107,1,2,34),(340793,11,675880672125006769,1,1,2),(340819,11,41208460735418579,1,2,35),(340849,11,360461665121013113,1,2,34),(340877,11,52327133513302093,1,2,67),(340889,11,43180656945066577,1,2,97),(340897,11,560692708275983561,1,1,1),(340903,11,528705668327550575,1,1,1),(340909,11,213480172046600237,1,2,33),(340913,11,689321119011494713,1,1,2),(340927,11,660679475069863127,1,1,1),(340933,11,72322628159877461,1,2,33),(340937,11,582279382443693217,1,1,2),(340939,11,467619690276628763,1,2,33),(340979,11,110351185685036083,1,2,65)]
def pmScanW310987_32 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(341017,11,376728118129071569,1,2,33),(341057,11,412653522182774569,1,2,34),(341059,11,35002609910080739,1,2,35),(341063,11,659648923395676879,1,1,1),(341087,11,662817438824060215,1,1,1),(341123,11,552293687480366755,1,1,4),(341179,11,713980592378701355,1,1,1),(341203,11,228611536088227667,1,2,34),(341219,11,29611803284603971,1,2,65),(341227,11,16131474997106171,1,2,193),(341233,11,486680318939934713,1,1,2),(341269,11,265408739687611397,1,2,33),(341273,11,586966308513207505,1,1,1),(341287,11,358569591408877295,1,2,33),(341303,11,93333288312591967,1,2,34),(341323,11,152338151132446619,1,2,33),(341333,11,43758234298036165,1,2,65),(341339,11,415127652232158091,1,1,1),(341347,11,194042142925974467,1,2,34),(341357,11,710224805344421485,1,1,1),(341423,11,402671484364405351,1,1,2),(341443,11,631934451339015011,1,1,1),(341459,11,264983380939435603,1,2,65),(341477,11,419875353566663989,1,1,2),(341507,11,692182344363363619,1,1,2),(341543,11,224101970725069807,1,2,34),(341557,11,397405882730696933,1,1,1),(341569,11,380037540039019817,1,2,161),(341597,11,533131125817283197,1,1,2),(341603,11,355882880229766339,1,1,2),(341617,11,341099996478919289,1,1,1),(341623,11,466686396786421535,1,1,1),(341647,11,396658535739705479,1,1,1),(341687,11,241520674731149023,1,2,69),(341729,11,266518721411579785,1,2,65),(341743,11,613576059330848039,1,1,1),(341749,11,374407891764395045,1,2,33),(341773,11,342650358581463245,1,1,3),(341777,11,281978518483452121,1,2,98),(341813,11,357459199764692965,1,1,4),(341827,11,486421131892804067,1,1,2),(341863,10,569077248732969647,1,1,1),(341879,10,459215410401950239,1,2,35),(341927,10,642671444940286063,1,1,1),(341947,10,524616329249407787,1,1,1),(341953,10,141697156640288681,1,2,33),(341959,10,332924787297780047,1,2,34),(341963,10,230772110830995739,1,2,66),(341983,10,293938379211614135,1,2,33)]
def pmScanW310987_33 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(342037,10,388759789101885701,1,2,33),(342047,10,499950937455409015,1,1,3),(342059,10,480483414210805435,1,1,2),(342073,10,510432702158270129,1,1,1),(342107,10,623350776948387979,1,1,1),(342143,10,333782038617307159,1,2,66),(342179,10,255434939726285443,1,2,34),(342187,10,584444127426468923,1,1,1),(342197,10,163665602696506981,1,2,34),(342233,10,3823808248700689,1,2,65),(342239,10,606726149545526455,1,1,2),(342257,10,444628718734883833,1,1,3),(342283,10,522997827370071515,1,1,1),(342299,10,151721258372523979,1,2,35),(342319,10,277064937933718247,1,2,97),(342337,10,557081862665802281,1,1,1),(342347,10,195701875157613979,1,2,34),(342359,10,524428533200959807,1,1,1),(342373,10,57617035818074549,1,2,65),(342379,10,348121252487350139,1,2,33),(342389,10,86236444669667749,1,2,65),(342449,10,320170706111653177,1,2,34),(342467,10,331340994214203235,1,2,65),(342527,10,648660415362290839,1,1,2),(342569,10,558771774717583681,1,1,1),(342593,10,353609230992075049,1,2,34),(342599,10,247855410760582351,1,2,65),(342607,10,318768903857153735,1,1,3),(342647,10,54596042330031391,1,2,34),(342653,10,127493678167544413,1,2,34),(342659,10,208079200390686883,1,2,34),(342673,10,518969296047288665,1,1,3),(342697,10,522227284574080193,1,1,1),(342733,10,54144284291491085,1,2,65),(342757,10,658943280024244277,1,1,2),(342799,10,444621452342250503,1,1,2),(342803,10,268309667967325459,1,2,66),(342863,10,632009838065528263,1,1,1),(342869,10,433137112245726661,1,1,1),(342899,10,170792480409041587,1,2,34),(342929,10,243613738124564569,1,2,65),(342949,10,463381280777579381,1,1,2),(342989,10,302003747868275725,1,1,2)]
def pmScanW310987_34 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(343019,10,178164994286459131,1,2,34),(343037,10,268530410423530717,1,2,65),(343073,10,365279102664677449,1,1,1),(343087,10,252917282255791079,1,2,33),(343153,10,158992241037995129,1,2,33),(343163,10,46725348632063083,1,2,34),(343177,10,74914051674812897,1,2,33),(343193,10,277928654875828561,1,2,34),(343199,10,177121425942856951,1,2,34),(343219,10,401885580765267827,1,1,2),(343237,10,236093897419073621,1,1,2),(343243,10,123191120553944603,1,2,33),(343289,10,534423426275909617,1,1,1),(343303,10,12320638131163151,1,2,34),(343307,10,431136591238794715,1,1,1),(343313,10,259099115764210393,1,1,1),(343327,10,642142500234980471,1,1,1),(343333,10,20264015870434805,1,2,65),(343373,10,356220806373497485,1,1,6),(343423,10,162137807610782999,1,2,34),(343433,10,401664586729634017,1,1,2),(343489,10,689716353139980713,1,1,1),(343517,10,1083795357160189,1,2,34),(343529,10,276439269457845121,1,1,1),(343543,10,545808679220156831,1,1,2),(343559,10,638165561748412687,1,1,2),(343579,10,498437270336598731,1,1,2),(343627,10,394160188374475931,1,1,1),(343639,10,252264606480624191,1,1,2),(343649,10,58553543952305161,1,2,34),(343667,10,154940771714663347,1,2,65),(343709,10,240435899251800637,1,1,2),(343727,10,473453076349539175,1,1,4),(343769,10,310827548105580817,1,1,1),(343787,10,147482045595455995,1,2,37),(343817,10,333891941995223905,1,1,1),(343823,10,614588181600299527,1,1,2),(343829,10,509099235816908293,1,1,1),(343913,10,129824461366322689,1,2,34),(343933,10,535626010156537181,1,1,1),(343943,10,310046219390232463,1,1,2),(343963,10,682857007438221131,1,1,1),(343997,10,30774707617352989,1,2,98)]
def pmScanW310987_35 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(344017,10,183823289170178585,1,1,1),(344039,10,317858253617913391,1,1,2),(344053,10,565177447656792869,1,1,1),(344083,10,318372718051451411,1,1,2),(344117,10,427084976545881829,1,1,2),(344153,10,143710343582159761,1,2,66),(344167,10,674753370366503855,1,1,1),(344173,10,327170794475629421,1,1,1),(344189,10,354613814764828765,1,1,2),(344207,10,586806820745887879,1,1,2),(344209,10,174636953998154585,1,2,34),(344213,10,599069716383086725,1,1,4),(344237,10,173534275553321773,1,2,65),(344243,10,603395596474447219,1,1,2),(344257,10,153639408031186601,1,2,33),(344263,10,49108647848504399,1,2,34),(344269,10,180268304745279245,1,1,2),(344273,10,588054432894654745,1,1,1),(344293,10,321807959244397109,1,1,1),(344327,10,140297941312337935,1,2,35),(344347,10,128689260197556683,1,2,65),(344353,10,574418090488613705,1,1,1),(344363,10,376706687737288123,1,1,2),(344417,10,273640182631084297,1,1,2),(344423,10,612953225263469743,1,1,2),(344453,10,325927955139102613,1,1,2),(344479,10,47674432016861687,1,2,33),(344483,10,711134252859127171,1,1,2),(344497,10,10704200353758521,1,2,34),(344543,9,142909069469892535,1,2,35),(344567,9,400478262951234463,1,1,1),(344587,9,483530618412686555,1,1,1),(344599,9,52895248801302143,1,2,65),(344629,9,582552407343324389,1,1,1),(344683,9,184452391979436155,1,2,33),(344719,9,542199632752514183,1,1,2),(344749,9,195531300854800685,1,2,34),(344753,9,470105333228459065,1,1,5),(344759,9,409391724474356959,1,1,3),(344797,9,128228827031697917,1,2,34),(344819,9,589932703113400627,1,1,2),(344843,9,75678029142826459,1,2,65),(344857,9,87365915999596241,1,2,33),(344873,9,231682102870876225,1,2,65),(344887,9,617013246442311263,1,1,1),(344893,9,72033223895276957,1,2,33),(344909,9,413272344039749773,1,1,1),(344917,9,363174816801060293,1,1,1),(344957,9,14337352843595101,1,2,34),(344959,9,30036996490101527,1,2,34),(344963,9,492875554232032675,1,1,5),(344969,9,360089303892667105,1,1,2),(344987,9,207888220206003019,1,1,2)]
def pmScanW310987_36 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(345019,9,496769185655177003,1,1,1),(345047,9,500790805827329215,1,1,4),(345067,9,105156845257949435,1,2,33),(345089,9,630535237153511785,1,1,2),(345109,9,635328646598141189,1,1,4),(345133,9,509274234393164717,1,1,2),(345139,9,421867819171834355,1,1,1),(345193,9,587658416677398785,1,1,1),(345229,9,642902101410829133,1,1,1),(345259,9,454238602009463867,1,1,1),(345263,9,604418683176879463,1,1,1),(345307,9,363883736188690955,1,1,1),(345329,9,314125910941011961,1,1,2),(345379,9,105469917708056579,1,2,35),(345413,9,121858985616336853,1,1,1),(345463,9,31308935749909535,1,2,65),(345473,9,151821677312769001,1,1,1),(345487,9,595209574649694599,1,1,1),(345517,9,635119646674778669,1,1,1),(345533,9,656855848347598621,1,1,2),(345547,9,562550058289580315,1,1,1),(345599,9,693292143486197911,1,1,2),(345607,9,235651403282342159,1,1,1),(345637,9,127764904261619957,1,2,65),(345643,9,561659874708209339,1,1,1),(345659,9,532937050896604843,1,1,2),(345673,9,130741423516136993,1,1,1),(345679,9,99892256301434567,1,1,1),(345707,9,681807541147003003,1,1,3),(345727,9,209353687589320727,1,1,1),(345733,9,339848125702255253,1,1,1),(345739,9,434853339521818715,1,1,2),(345749,9,531647276830385797,1,1,1),(345757,9,44029168867141181,1,2,289),(345769,9,295150436726382785,1,1,2),(345817,9,302997840526088465,1,1,1),(345823,9,378234804993302711,1,1,2),(345853,9,246617578089614813,1,1,1),(345869,9,77041066903932109,1,2,35),(345887,9,353393486429989495,1,1,1),(345889,9,232838279736063305,1,1,2),(345907,9,367760393086175987,1,1,2),(345923,9,669331939878818275,1,1,1),(345937,9,70049987042025113,1,2,33),(345953,9,638679299392658185,1,1,3),(345979,9,37837084338380651,1,2,33)]
def pmScanW310987_37 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(346013,9,638982381148452157,1,1,1),(346043,9,499071175512023851,1,1,2),(346079,9,674012727417876919,1,1,3),(346097,9,540433135679509753,1,1,4),(346117,9,33983822158769429,1,2,97),(346133,9,141768523850887429,1,1,1),(346139,9,430044574211638987,1,1,1),(346147,9,323792360224121603,1,1,1),(346169,9,574073699671885489,1,1,4),(346187,9,620255236738542235,1,1,3),(346217,9,119774923771587841,1,1,2),(346223,9,489952279235890087,1,1,1),(346259,9,457471017613412755,1,1,2),(346303,9,453678469492017623,1,1,1),(346309,9,552139549047973973,1,1,2),(346337,9,275398403362192777,1,1,2),(346349,9,177833458732532461,1,1,1),(346369,9,232336112846228585,1,1,2),(346373,9,117040362487745557,1,1,2),(346393,9,668254306326767825,1,1,1),(346397,9,147163083720682429,1,1,2),(346399,9,412493813409590903,1,1,1),(346429,9,380621459983695773,1,1,1),(346433,9,137558787396108841,1,1,2),(346439,9,78995509770538447,1,1,2),(346447,9,488738313037468103,1,1,3),(346453,9,558431724484188101,1,1,1),(346547,9,469692396271065715,1,1,1),(346553,9,44332445802408241,1,2,34),(346559,9,165083077642479319,1,1,3),(346589,9,533414616658752253,1,1,2),(346607,9,446287020799831591,1,1,2),(346639,9,27596688329006855,1,1,1),(346649,9,141238551661658065,1,1,1),(346657,9,579607324585810505,1,1,3),(346667,9,247346669677988539,1,1,2),(346699,9,725451108641882267,1,1,1),(346763,9,542438429054079067,1,1,2),(346793,9,294681605315196097,1,1,2),(346849,9,182506714354969481,1,1,1),(346867,9,426948599051619635,1,1,5),(346873,9,504194476125143537,1,1,2),(346877,9,640220947042570717,1,1,2),(346903,9,595795546492952447,1,1,1),(346933,9,31607131854129125,1,1,1),(346939,9,293438756333335979,1,1,1),(346943,9,54748132543477591,1,2,66)]
def pmScanW310987_38 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(347003,9,279399525569537899,1,1,2),(347057,9,84937155063747385,1,1,3),(347059,9,688892189429851763,1,0,0),(347063,9,253400035628068831,1,1,2),(347069,9,121110884301694237,1,1,2),(347099,9,14072131093209355,1,2,34),(347129,9,208310778896658673,1,1,2),(347143,9,462021231086236943,1,1,1),(347167,9,301854152487049079,1,1,2),(347177,9,100531217227548481,1,1,1),(347183,9,304860433456464871,1,1,1),(347197,9,543697222537735325,1,1,1),(347227,9,445721052633657995,1,1,1),(347233,9,316512729298382345,1,1,1),(347239,9,587433853717956527,1,1,1),(347287,9,538806928762082303,1,1,3),(347297,9,409894664035349449,1,1,2),(347317,9,611937691574865509,1,1,2),(347329,9,593424172741825193,1,1,1),(347359,9,417236610125401271,1,1,1),(347437,9,688698125245862573,1,1,1),(347443,9,523035157261602035,1,1,1),(347489,9,14881697212695817,1,2,129),(347513,9,584919444420209521,1,1,2),(347519,9,494157781119395095,1,1,2),(347533,9,176322291905803853,1,1,1),(347539,9,688205977416375443,1,0,0),(347563,9,206557466394915131,1,1,1),(347587,9,591097326337715555,1,1,4),(347609,9,75743947768449553,1,1,1),(347629,9,516195385845456365,1,1,2),(347707,8,552888539765814443,1,1,1),(347717,8,489533596598107861,1,1,1),(347729,8,427141643918360473,1,1,1),(347759,8,624957098006387623,1,1,2),(347773,8,262486640334391901,1,1,1),(347779,8,82830955519192739,1,2,35),(347813,8,719724805972391029,1,1,1),(347849,8,273033856944640417,1,1,2),(347899,8,137608352183825387,1,1,1),(347933,8,365764509029517757,1,1,2),(347959,8,3473339575150175,1,2,34),(347969,8,602810995934563369,1,1,3),(347983,8,122340979278104519,1,1,2),(347987,8,54240139505529043,1,2,67),(347989,8,111401849365514693,1,1,1),(347993,8,503317375607110801,1,1,2)]
def pmScanW310987_39 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(348017,8,69233887465877881,1,2,34),(348043,8,155476134548654939,1,1,1),(348053,8,541122223928413573,1,1,2),(348077,8,87698855189072941,1,2,34),(348149,8,652593638405038885,1,1,2),(348163,8,88379719051056419,1,1,1),(348217,8,346204385985537713,1,1,1),(348239,8,382275465938714311,1,1,2),(348247,8,618532450130269247,1,1,1),(348253,8,37270589135241341,1,1,1),(348259,8,323320105969509059,1,1,1),(348269,8,446607530836151149,1,1,1),(348287,8,87447416890012183,1,1,3),(348323,8,432499655734716547,1,1,1),(348353,8,65323936975842985,1,1,4),(348367,8,84656516412460103,1,1,1),(348389,8,251449519078340149,1,1,6),(348407,8,434811652210336927,1,1,2),(348437,8,404495462221460485,1,1,3),(348443,8,520176371343117259,1,1,1),(348457,8,26230840900551233,1,2,37),(348463,8,479541824264808167,1,1,1),(348487,8,558743195515679183,1,1,1),(348527,8,340594703649685159,1,1,1),(348547,8,466917150792599459,1,1,1),(348553,8,718124492883965153,1,1,1),(348563,8,654380641750452883,1,1,2),(348583,8,239374956778976879,1,1,1),(348617,8,254903830355875489,1,1,2),(348637,8,503873679436947197,1,1,2),(348709,8,549339730929411317,1,1,1),(348739,8,198954711185665763,1,1,2),(348757,8,63873817995920069,1,1,1),(348779,8,669693402060488827,1,1,1),(348827,8,6742107724364875,1,1,4),(348833,8,688643620617600457,1,0,0),(348883,8,106906938241142099,1,1,1),(348889,8,698089443313095953,1,0,0),(348917,8,78497867788784677,1,1,2),(348919,8,556270772804939423,1,1,2),(348949,8,560082125198725637,1,1,2),(348989,8,661063836136826269,1,1,3)]
def pmScanW310987_40 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(349039,8,286841040725219495,1,1,1),(349043,8,279921627589288627,1,1,2),(349079,8,313058874618525439,1,1,3),(349093,8,195506727628732277,1,1,1),(349099,8,110463126431108411,1,1,1),(349109,8,295031466942904165,1,1,2),(349177,8,233162999253876977,1,1,1),(349183,8,195292495102506647,1,1,1),(349187,8,542925482406152995,1,1,3),(349199,8,568725832753218823,1,1,2),(349303,8,20687712129861407,1,1,1),(349313,8,70073310990587113,1,1,2),(349337,8,235984819736543569,1,1,2),(349369,8,672836390387736113,1,0,0),(349373,8,675072411122352157,1,0,0),(349379,8,157225234655474275,1,1,2),(349387,8,424334282959465499,1,1,1),(349397,8,436013375967923269,1,1,1),(349403,8,160582986727442443,1,1,1),(349409,8,202057821971329417,1,1,2),(349423,8,512830216735403303,1,1,2),(349477,8,585714636947527157,1,1,1),(349493,8,391753744450135525,1,1,1),(349499,8,127113154407649195,1,1,1),(349507,8,90667493935281635,1,1,3),(349519,8,700069868298490823,1,0,0),(349529,8,305386464191030929,1,1,4),(349579,8,569847737097999707,1,1,2),(349589,8,599822297277279109,1,1,3),(349603,8,734693716288880003,1,0,0),(349663,8,531427074007297463,1,1,1),(349667,8,146721639473614147,1,1,2),(349697,8,589852499954726761,1,1,2),(349709,8,449216550210554317,1,1,1),(349717,8,179024521979456261,1,1,2),(349729,8,517609887954849353,1,1,1),(349753,8,694780751022491825,1,0,0),(349759,8,116738573563437143,1,1,2),(349787,8,622352625006867595,1,0,0),(349793,8,112739843104494601,1,1,1),(349813,8,121670673930371237,1,1,1),(349829,8,288261421091694229,1,1,3),(349837,8,649905589202014541,1,0,0),(349849,8,335217207192072017,1,1,1),(349907,8,153683051657152339,1,1,2),(349913,8,211031616760066321,1,1,2),(349919,8,172088607252054199,1,1,5),(349927,8,582641849657846063,1,1,1),(349933,8,635995879561158893,1,0,0),(349939,8,259822999247471411,1,1,1),(349949,8,278722249376626141,1,1,2),(349963,8,736715431824342491,1,0,0),(349967,8,658054453726315015,1,0,0)]
def pmScanW310987_41 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(350003,8,141296391302995699,1,1,1),(350033,8,593374369481035417,1,0,0),(350039,8,62563301094185791,1,1,2),(350087,8,680957097827960719,1,0,0),(350089,8,63355230844530401,1,1,1),(350093,8,149290979064522829,1,1,2),(350107,8,645499288421077835,1,1,1),(350137,8,100599254648572721,1,1,1),(350159,8,435486734714918215,1,1,1),(350179,8,533872007797855043,1,1,1),(350213,8,424556294765943061,1,1,1),(350219,8,469104199487601883,1,1,2),(350237,8,34316015964753085,1,1,1),(350249,8,670020261199758145,1,0,0),(350257,8,442440826563003065,1,1,1),(350293,8,39832159851095237,1,1,2),(350347,8,482496809347820123,1,1,1),(350377,8,73191111295358657,1,1,2),(350423,8,139068719470947775,1,1,3),(350429,8,63151752627982333,1,1,2),(350437,8,393317409418578485,1,1,1),(350443,8,725132532869595131,1,0,0),(350447,8,92683997000583463,1,1,1),(350453,8,728245237597472293,1,0,0),(350459,8,516731954479221739,1,1,4),(350503,8,27053101011591407,1,1,1),(350549,8,367436746337734597,1,1,1),(350563,8,633153958665381827,1,0,0),(350587,8,125825131979937131,1,1,2),(350593,8,713760678367184873,1,0,0),(350629,8,642378312293724533,1,0,0),(350657,8,381047678929354153,1,1,3),(350663,8,91747779937653583,1,1,1),(350677,8,236855752731346757,1,1,1),(350699,8,547392122878486267,1,1,2),(350719,8,690379506012564119,1,0,0),(350737,8,417217662155130329,1,1,1),(350747,8,158766955719755467,1,1,2),(350767,8,132918962018760167,1,1,1),(350783,8,185635600955929687,1,1,2),(350789,8,609538233589358293,1,0,0),(350803,8,223381101316204499,1,1,1),(350809,8,382137048458465681,1,1,2),(350843,8,408916166299332715,1,1,1),(350887,8,313341625262919023,1,1,3),(350899,8,669672457590625139,1,0,0),(350947,8,316791200167003715,1,1,1),(350963,8,288291053320278835,1,1,3),(350989,8,51597433449481421,1,1,1)]
def pmScanW310987_42 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(351047,8,638406929596077007,1,0,0),(351053,8,360686738399617165,1,1,1),(351059,8,129609258358686931,1,1,2),(351077,8,436336611708669877,1,1,2),(351097,8,711070303827694961,1,0,0),(351133,8,553628768634197309,1,0,0),(351157,8,315431929945980773,1,1,1),(351179,8,338965872775617307,1,1,1),(351217,8,112484968213704953,1,1,1),(351223,8,269335113625773983,1,1,1),(351229,8,686278472829422813,1,0,0),(351257,8,232198042494807505,1,1,3),(351259,8,175782560103523019,1,1,3),(351269,8,310077199303478005,1,1,1),(351287,8,598436830197898591,1,0,0),(351293,8,10483143832725661,1,1,2),(351343,8,237632228505674663,1,1,1),(351347,8,42412179292680115,1,1,4),(351383,8,62912982516027391,1,1,1),(351397,8,41918345170861685,1,1,3),(351413,8,164442608275713637,1,1,2),(351437,8,610684336364335885,1,0,0),(351469,8,623307911418403565,1,0,0),(351479,8,177233289054377119,1,1,3),(351497,8,463664783693825377,1,1,2),(351503,8,556432202716177927,1,0,0),(351517,8,275818014515887037,1,1,1),(351529,8,162117340727643713,1,1,1),(351563,7,655113421126884763,1,1,1),(351587,7,123708844921528771,1,1,2),(351599,7,56020074259928743,1,1,2),(351643,7,571418865822030155,1,1,5),(351707,7,529989822493524235,1,1,3),(351727,7,442698651333453863,1,1,1),(351733,7,576426039352154405,1,1,3),(351749,7,307206654234693397,1,1,2),(351763,7,298509656080402451,1,1,1),(351773,7,46238555335738045,1,1,1),(351803,7,346450260293610667,1,1,2),(351829,7,615748853514730181,1,0,0),(351847,7,610180887508053935,1,0,0),(351859,7,379026815844692915,1,1,1),(351887,7,590096577626380423,1,0,0),(351913,7,380653849642565825,1,1,1),(351929,7,721096337200180273,1,0,0),(351959,7,155503938148764607,1,1,2)]
def pmScanW310987_43 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(352007,7,678277428072418831,1,1,1),(352043,7,550861757486304187,1,1,1),(352049,7,203469548512011193,1,1,2),(352057,7,284781675725887409,1,1,1),(352069,7,292142260625453525,1,1,1),(352097,7,369925021841122057,1,1,2),(352109,7,42820560538957933,1,1,1),(352123,7,519835870214545259,1,1,1),(352133,7,481545986273103253,1,1,2),(352193,7,258135090942183337,1,1,2),(352217,7,235347741437917201,1,1,1),(352229,7,512640100719282997,1,1,2),(352237,7,385267946186962925,1,1,1),(352249,7,506514029130001649,1,1,1),(352267,7,194293300360956635,1,1,1),(352273,7,160368885081694169,1,1,2),(352309,7,541674654144862949,1,1,1),(352327,7,475698620343827663,1,1,1),(352333,7,634402878404588429,1,0,0),(352349,7,558629973356712061,1,1,2),(352357,7,329542313236374197,1,1,1),(352369,7,666780527366207609,1,0,0),(352399,7,110677133652328583,1,1,1),(352403,7,564792677728669075,1,1,7),(352459,7,656589395297638427,1,0,0),(352483,7,378928522242760259,1,1,1),(352489,7,245269677814808705,1,1,2),(352523,7,501139010275509211,1,1,1),(352543,7,430298857394700407,1,1,2),(352579,7,733881036843822563,1,0,0),(352589,7,264119463049653901,1,1,2),(352607,7,308380196968805431,1,1,2),(352637,7,28471488365907805,1,1,3),(352739,7,454936378416496963,1,1,2),(352753,7,397729765027425017,1,1,2),(352757,7,539825091814332709,1,1,1),(352813,7,705753751099400621,1,0,0),(352817,7,655489272810641593,1,0,0),(352819,7,33413040168556019,1,1,1),(352837,7,140108895647641301,1,1,1),(352853,7,534433076488366789,1,1,1),(352867,7,9668608103120579,1,1,1),(352883,7,482875499124438451,1,1,2),(352909,7,69016189342678349,1,1,1),(352939,7,511521521830915643,1,1,1),(352949,7,184168897462025317,1,1,2),(352973,7,350228283985102093,1,1,2)]
def pmScanW310987_44 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(353047,7,612874742854264703,1,0,0),(353057,7,262899555007060297,1,1,2),(353069,7,43917258746759341,1,1,2),(353099,7,674150557169898907,1,0,0),(353117,7,280711804000147837,1,1,1),(353147,7,56298649690014571,1,1,2),(353149,7,403042976338847069,1,1,6),(353173,7,628750589835780485,1,0,0),(353237,7,302768775663796549,1,1,2),(353293,7,698127643683279821,1,0,0),(353317,7,5025225139257077,1,1,2),(353329,7,226893415542757049,1,1,4),(353359,7,706637877995398343,1,0,0),(353429,7,317546687775464581,1,1,2),(353443,7,388369971620244611,1,1,2),(353453,7,416341826400330541,1,1,2),(353489,7,18669272285091097,1,1,1),(353527,7,526038242146073759,1,0,0),(353567,7,188551105832634487,1,1,2),(353603,7,520270281929452003,1,0,0),(353629,7,731351197974273917,1,0,0),(353653,7,710600998185813413,1,0,0),(353657,7,238162630223090545,1,1,4),(353677,7,296524622538112589,1,1,1),(353687,7,380870592751338751,1,1,2),(353699,7,153572955445585795,1,1,2),(353737,7,18781616825498273,1,1,3),(353747,7,36237416161565779,1,1,2),(353777,7,197869038435268345,1,1,3),(353783,7,13828094440466335,1,1,1),(353797,7,516511502516102933,1,1,4),(353807,7,82974795294485767,1,1,2),(353813,7,420136121389971205,1,1,1),(353819,7,220639623603424459,1,1,3),(353833,7,624525851076758849,1,0,0),(353867,7,280047526965914779,1,1,2),(353897,7,36340563181152001,1,1,2),(353917,7,151962657576720989,1,1,1),(353929,7,150175660680910817,1,1,2),(353939,7,712621217565037459,1,0,0)]
def pmScanW310987_45 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(354007,7,481622654605424063,1,1,6),(354023,7,643493357383653679,1,0,0),(354037,7,722048835455696933,1,0,0),(354043,7,81505253809359851,1,1,1),(354073,7,73164406109231825,1,1,3),(354097,7,77642395612662713,1,1,1),(354139,7,536409598265311115,1,0,0),(354143,7,408780968865741367,1,1,1),(354149,7,130320818221732789,1,1,1),(354163,7,331871221636347059,1,1,2),(354169,7,181863693161941361,1,1,2),(354209,7,430298049685553353,1,0,0),(354247,7,348417300438167375,1,1,1),(354253,7,578501171230019597,1,0,0),(354259,7,518627083725327443,1,0,0),(354307,7,544301961577152803,1,0,0),(354317,7,561350090415597517,1,0,0),(354323,7,375383639609968147,1,1,2),(354329,7,650767313578854865,1,0,0),(354337,7,357084203209108553,1,1,1),(354353,7,108866606629909177,1,1,2),(354373,7,331348605616772309,1,1,1),(354377,7,520199921024736289,1,0,0),(354443,7,219068474685838939,1,1,2),(354463,7,688497479238119159,1,0,0),(354469,7,592042114085161589,1,0,0),(354479,7,631175967141879655,1,0,0),(354533,7,366797028950501941,1,1,2),(354539,7,106912465172262907,1,1,1),(354553,7,647165651270792177,1,0,0),(354587,7,319026139936316875,1,1,3),(354619,7,245898029147171243,1,1,1),(354643,7,36372349254271187,1,1,1),(354647,7,550579545801961279,1,0,0),(354667,7,374793452964846971,1,1,1),(354689,7,445846913365358569,1,1,9),(354703,7,421056426827209607,1,0,0),(354727,7,215478408582456431,1,1,1),(354737,7,378285355960317241,1,1,2),(354743,7,530478960449973727,1,0,0),(354763,7,600208473749695259,1,0,0),(354779,7,146726568940798219,1,1,3),(354799,7,707729869694033447,1,0,0),(354829,7,392134646445914573,1,1,1),(354833,7,215821984358270425,1,1,1),(354839,7,682344047937272959,1,0,0),(354847,7,580327787814883703,1,0,0),(354869,7,229129161632013541,1,1,2),(354877,7,309378671679740573,1,1,1),(354883,7,52036479560085731,1,1,2),(354953,7,393339201357605857,1,1,1),(354973,7,249475760887320125,1,1,1),(354983,7,519698856256905583,1,0,0),(354997,7,616520010233515109,1,0,0)]
def pmScanW310987_46 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(355007,7,137564110260687319,1,1,1),(355009,7,476780719488025769,1,0,0),(355037,7,52564438468668925,1,1,3),(355039,7,4128806484454583,1,1,1),(355049,7,284130901988204161,1,1,1),(355057,7,179448868927498745,1,1,3),(355063,7,713659019650955423,1,0,0),(355073,7,737442218360625769,1,0,0),(355087,7,95565287847920135,1,1,4),(355093,7,335100191338857989,1,1,1),(355099,7,314144974664189387,1,1,2),(355109,7,223270175028716533,1,1,2),(355193,7,369324455418232177,1,1,2),(355297,7,347485046835872393,1,1,4),(355339,7,222675472826564315,1,1,1),(355343,7,715522394121547015,1,0,0),(355379,7,156003907260125683,1,1,2),(355417,7,442626351401965457,1,0,0),(355427,7,459902886403462339,1,0,0),(355457,7,303787855740566761,1,1,2),(355463,7,587536343995790479,1,0,0),(355483,7,143541551854244939,1,1,1),(355499,7,479927019375342139,1,0,0),(355507,7,483547190082619763,1,0,0),(355513,7,277845719220018737,1,1,1),(355519,7,207027701861616599,1,1,1),(355529,7,237349652614505377,1,1,2),(355549,7,14871883729544189,1,1,1),(355609,7,253444060181978321,1,1,2),(355633,7,105350206924780985,1,1,1),(355669,7,622000163425979333,1,0,0),(355679,7,431335373318049847,1,0,0),(355697,7,702986502580667257,1,0,0),(355717,7,236215458616410005,1,1,1),(355723,7,51691108758867803,1,1,1),(355753,7,212994182786058689,1,1,1),(355763,7,39686383435226227,1,1,1),(355777,7,126614048595020201,1,1,1),(355799,7,478662707958186175,1,0,0),(355819,7,146893587881278715,1,1,2),(355847,7,80409828715163407,1,1,2),(355913,7,622561500719314465,1,0,0),(355933,7,444379313202409085,1,0,0),(355939,7,60138876208654019,1,1,1),(355967,7,475699724496493591,1,0,0),(355969,7,344461698187897577,1,1,1)]
def pmScanW310987_47 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(356023,7,728163078496778975,1,0,0),(356039,7,660046606508101711,1,0,0),(356093,7,413610049701954013,1,0,0),(356113,7,267525653206116569,1,1,1),(356123,7,239549915230761931,1,1,2),(356129,7,545032188790590793,1,0,0),(356137,7,329614124662324289,1,0,0),(356143,7,158773282237480679,1,1,1),(356173,7,659951141091197069,1,0,0),(356197,7,420604308304790453,1,0,0),(356219,7,634554914257585003,1,0,0),(356243,7,629201417268816019,1,0,0),(356263,7,724740962191719023,1,0,0),(356299,7,280849955132046107,1,1,2),(356327,7,76494549237579823,1,1,4),(356333,7,39691312839262189,1,1,2),(356387,6,84195645438697219,1,1,2),(356443,6,687389656441666187,1,0,0),(356449,6,16774324071893513,1,1,1),(356453,6,176272888491794101,1,1,2),(356467,6,667639360680102323,1,0,0),(356479,6,413386282732208663,1,1,2),(356509,6,353786754061284413,1,1,2),(356549,6,313245889774909525,1,1,2),(356563,6,702951017669306195,1,0,0),(356579,6,510394532045483587,1,0,0),(356647,6,446981314624251119,1,0,0),(356663,6,32134322340462175,1,1,4),(356737,6,546095062786994153,1,0,0),(356803,6,325284359858534243,1,1,2),(356869,6,452576829589573397,1,0,0),(356887,6,648318623072180351,1,0,0),(356893,6,498216307573724861,1,1,1),(356927,6,638218953410612311,1,0,0),(356929,6,549927955320467753,1,0,0),(356933,6,339960698771484373,1,1,2),(356947,6,65828340971194835,1,1,1),(356969,6,380404465040216833,1,1,1),(356989,6,551950704741618269,1,0,0),(356999,6,146379086719938703,1,1,2)]
def pmScanW310987_48 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(357047,6,244000088230843615,1,1,5),(357073,6,254157190182065945,1,1,1),(357079,6,200636136536983487,1,1,1),(357083,6,216456179093143051,1,1,2),(357103,6,337350716926770983,1,1,1),(357107,6,229175786419011379,1,1,2),(357109,6,496824731345262629,1,0,0),(357139,6,311113847499955475,1,1,1),(357179,6,112716597077026219,1,1,3),(357229,6,255703445868854381,1,1,1),(357263,6,352545448216504711,1,1,2),(357283,6,163589781480595331,1,1,2),(357293,6,11464717294938157,1,1,2),(357319,6,258423119599821647,1,1,1),(357349,6,629633570080138037,1,0,0),(357353,6,584487688776207745,1,0,0),(357359,6,49044001976645671,1,1,2),(357377,6,582652885359864169,1,0,0),(357389,6,480964463340599245,1,0,0),(357437,6,264086208001210525,1,1,5),(357473,6,575192602280748553,1,0,0),(357503,6,142375329606811159,1,1,2),(357509,6,294425780878493845,1,1,2),(357517,6,634122915551048525,1,0,0),(357559,6,303448191611611871,1,1,1),(357563,6,304550026010072107,1,1,2),(357583,6,192506186363106887,1,1,1),(357587,6,142284709612870483,1,1,4),(357593,6,410135580787245841,1,1,2),(357613,6,129727479641721581,1,1,1),(357619,6,52529540232832307,1,1,2),(357649,6,524168426507793113,1,0,0),(357653,6,607989902148936709,1,0,0),(357667,6,424327262760848387,1,0,0),(357677,6,361847746723971757,1,1,2),(357683,6,272983126942724851,1,1,1),(357689,6,181191432305117617,1,1,2),(357703,6,183879776514799055,1,1,3),(357727,6,735632802080194103,1,0,0),(357733,6,352359055806493109,1,1,1),(357737,6,475402430012829697,1,0,0),(357739,6,641338221043883387,1,0,0),(357767,6,413916598388049295,1,0,0),(357779,6,598522478254597267,1,0,0),(357787,6,3442491121187147,1,1,2),(357793,6,623189504402916041,1,0,0),(357809,6,154263691075971385,1,1,1),(357817,6,84941221842681137,1,1,1),(357823,6,503634666262239959,1,0,0),(357829,6,651677361616630613,1,0,0),(357839,6,337105044647059783,1,1,2),(357859,6,665094157877723459,1,0,0),(357913,6,566885302088031185,1,0,0),(357977,6,660559260239289745,1,0,0),(357983,6,255760695129702199,1,1,2),(357989,6,649523943993812149,1,0,0),(357997,6,320119437618260333,1,1,1)]
def pmScanW310987_49 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(358069,6,589111259837310053,1,0,0),(358073,6,691748658092768305,1,0,0),(358103,6,700410460185285055,1,0,0),(358109,6,575045509957001725,1,0,0),(358153,6,592865934032835425,1,0,0),(358157,6,493522612299362509,1,0,0),(358159,6,683320761248421383,1,0,0),(358213,6,485592213619465685,1,0,0),(358223,6,407581443756553159,1,0,0),(358229,6,211210992777156037,1,1,2),(358243,6,28767185509653443,1,1,1),(358273,6,148729871652387305,1,1,4),(358277,6,236814876630719893,1,1,1),(358279,6,426613513982820239,1,0,0),(358297,6,399774457295773265,1,0,0),(358313,6,138834239922030529,1,1,2),(358327,6,533924384900957663,1,0,0),(358349,6,32133329792222221,1,1,2),(358417,6,350292904113895385,1,0,0),(358427,6,94111477025203915,1,1,3),(358447,6,181469570826209255,1,1,3),(358459,6,248526798389530283,1,1,1),(358483,6,388515016678496723,1,0,0),(358487,6,89201317816109119,1,1,2),(358573,6,537954970296603437,1,0,0),(358607,6,280974636860963911,1,1,2),(358613,6,698468456480422981,1,0,0),(358637,6,135680604767102701,1,1,1),(358669,6,678676349825424077,1,0,0),(358697,6,149427804258908737,1,1,1),(358703,6,142790054841618151,1,1,2),(358727,6,481204237825891279,1,0,0),(358733,6,637045920910872205,1,0,0),(358747,6,370910420563731851,1,0,0),(358769,6,100682343634278265,1,1,2),(358783,6,428460117575712023,1,0,0),(358829,6,699611520215801389,1,0,0),(358847,6,129305264722695895,1,1,7),(358859,6,58138825064084251,1,1,2),(358867,6,80075677652857427,1,1,1),(358879,6,464960547888583607,1,0,0),(358903,6,483462769119135647,1,0,0),(358907,6,373522442705957611,1,0,0),(358909,6,192058407892714205,1,1,1),(358973,6,273839325230347933,1,0,0),(358979,6,708892780882222819,1,0,0),(358987,6,66534766464201371,1,1,1),(358993,6,615434818450166681,1,0,0),(358999,6,252267151846366271,1,1,2)]
def pmScanW310987_50 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(359027,6,362164301402826163,1,1,3),(359063,6,289562506506991615,1,1,1),(359069,6,534386522077165117,1,0,0),(359137,6,380312801674353545,1,0,0),(359147,6,600236686293634555,1,0,0),(359153,6,143633581926390265,1,1,3),(359167,6,322426106556610967,1,1,1),(359207,6,651230038883230447,1,0,0),(359209,6,180340310298445889,1,1,1),(359243,6,614876318229368731,1,0,0),(359263,6,635393449311531575,1,0,0),(359267,6,436420303207340995,1,0,0),(359279,6,739111970227600039,1,0,0),(359299,6,400436780094540707,1,0,0),(359323,6,11434729221626699,1,1,1),(359327,6,21318817109466103,1,1,3),(359357,6,453735270937726237,1,0,0),(359377,6,247273500025546265,1,1,1),(359389,6,290228339891015933,1,1,1),(359407,6,172660216398722087,1,1,1),(359417,6,740757037863039217,1,0,0),(359449,6,617191138572809681,1,0,0),(359477,6,37645308546799333,1,1,3),(359483,6,32401902172699819,1,1,2),(359509,6,654683315958420677,1,0,0),(359539,6,188098076172341171,1,1,1),(359587,6,474217664078919299,1,0,0),(359599,6,215908970737084775,1,1,1),(359657,6,540319773280347265,1,0,0),(359663,6,282808598706098983,1,1,1),(359713,6,75790894447185737,1,1,1),(359719,6,655777571267683055,1,0,0),(359747,6,171416563205268451,1,1,2),(359753,6,349263685991591713,1,0,0),(359767,6,273959616570688319,1,1,1),(359783,6,221957888836806319,1,1,2),(359837,6,110317633355247421,1,1,2),(359869,6,414590106128149277,1,0,0),(359897,6,534763634338394641,1,0,0),(359929,6,739707648638152433,1,0,0),(359987,6,604709639258220019,1,0,0)]
def pmScanW310987_51 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(360007,6,169542871868509391,1,1,2),(360023,6,146498389259995711,1,1,1),(360037,6,435403084847328437,1,0,0),(360049,6,301850583463565945,1,0,0),(360089,6,666014360907954001,1,0,0),(360163,6,254803362664886339,1,0,0),(360167,6,196402185847132975,1,1,3),(360169,6,269267492616505985,1,0,0),(360187,6,565361476293309419,1,0,0),(360197,6,572444359010536981,1,0,0),(360223,6,209033192522552951,1,1,1),(360229,6,204259084516311029,1,1,1),(360257,6,320867161557933097,1,0,0),(360287,6,407693411624045623,1,0,0),(360289,6,51543422286824201,1,1,1),(360293,6,440136434861934517,1,0,0),(360317,6,316372980655079773,1,0,0),(360323,6,721417256325942691,1,0,0),(360337,6,453283368396530777,1,0,0),(360407,6,718367963336656063,1,0,0),(360439,6,644029166661041567,1,0,0),(360457,6,308448858092767841,1,0,0),(360497,6,225773968756316857,1,1,1),(360509,6,133398208529848477,1,1,2),(360589,6,78347312221603661,1,1,2),(360593,6,127057060994079577,1,1,2),(360637,6,70053813310851101,1,1,1),(360649,6,123265709209151393,1,1,2),(360653,6,11389667048123149,1,1,2),(360749,6,494963795337834157,1,0,0),(360769,6,227708642849180201,1,1,2),(360779,6,244800792447223195,1,0,0),(360803,6,746129180564547523,1,0,0),(360817,6,239023606808649593,1,1,1),(360827,6,80760204440520043,1,1,1),(360853,6,338536104611646341,1,0,0),(360863,6,732323110953754615,1,0,0),(360869,6,203451536563142005,1,0,0),(360947,6,269184302953702963,1,0,0),(360953,6,263659944410829553,1,0,0),(360959,6,651768141430295191,1,0,0),(360979,6,624827234219345939,1,0,0),(360989,6,660437219724349117,1,0,0)]
def pmScanW310987_52 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(361003,6,108285091680724667,1,1,1),(361013,6,107860450019177701,1,1,2),(361069,6,400323864144915821,1,0,0),(361093,6,734330213608337045,1,0,0),(361183,6,268808674334752439,1,0,0),(361213,6,665824673728732637,1,0,0),(361217,6,338791853704282729,1,0,0),(361219,6,740193065846203427,1,0,0),(361223,6,38707778429988367,1,1,1),(361237,6,667692777017971205,1,0,0),(361279,6,126833255683387223,1,1,1),(361337,6,465709679617015153,1,0,0),(361349,6,426731775767016853,1,0,0),(361357,6,207542634549587021,1,0,0),(361363,6,319837204049875091,1,0,0),(361373,6,514753568334301501,1,0,0),(361409,6,99681230639924137,1,1,1),(361433,6,417321616223863825,1,0,0),(361447,6,415587080723318831,1,0,0),(361463,6,209655284956780447,1,1,1),(361469,6,372412720537278685,1,0,0),(361499,6,114636397676039371,1,1,1),(361507,6,569502128685749507,1,0,0),(361549,6,417466774222970765,1,0,0),(361577,6,478349967164819713,1,0,0),(361637,6,531284402947049077,1,0,0),(361643,6,214926043128963643,1,0,0),(361679,6,330127150804456519,1,0,0),(361687,6,257295868439067071,1,0,0),(361723,6,702739334595643883,1,0,0),(361727,6,83716526972532631,1,1,2),(361763,6,749820503068005379,1,0,0),(361769,6,3955218179632705,1,1,2),(361793,6,135273436096816681,1,1,1),(361799,6,322358124823718863,1,0,0),(361807,6,35236401487655879,1,1,1),(361843,6,661756626573284531,1,0,0),(361877,6,248419063108224901,1,0,0),(361903,6,553560216646535783,1,0,0),(361909,6,439767265310978405,1,0,0),(361919,6,333523132095767767,1,0,0),(361927,6,659556955161698639,1,0,0),(361967,6,108494964763436071,1,1,2),(361973,6,511393785319756069,1,0,0),(361979,6,706730820311507179,1,0,0),(361993,6,492486235188051041,1,0,0)]
def pmScanW310987_53 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(362003,6,671257327752893971,1,0,0),(362053,6,348594292545371861,1,0,0),(362059,6,426995118310593179,1,0,0),(362093,6,320716140036943213,1,0,0),(362099,6,684706071448127923,1,0,0),(362107,6,309444839298922091,1,0,0),(362137,6,72523569332619089,1,1,1),(362143,6,743299480903808759,1,0,0),(362147,6,717006919648552579,1,0,0),(362177,6,454698146193377449,1,0,0),(362203,6,30101315206980107,1,1,1),(362213,6,351259145182653493,1,0,0),(362233,6,34101182037532145,1,1,1),(362303,6,508333517593955671,1,0,0),(362309,6,476451639293977045,1,0,0),(362333,6,642550989826656637,1,0,0),(362339,6,302964452491478467,1,0,0),(362347,6,691685105312673659,1,0,0),(362353,6,688325858562963833,1,0,0),(362357,6,321872754960315301,1,0,0),(362393,6,551615328893410897,1,0,0),(362407,6,10459151386152047,1,1,2),(362429,6,17825415236279581,1,1,2),(362443,6,306386302080405275,1,0,0),(362449,6,159721107053115929,1,1,1),(362459,6,616936468291407115,1,0,0),(362473,6,568535867714892161,1,0,0),(362569,6,482892597307440161,1,0,0),(362599,6,190490152859005871,1,0,0),(362633,6,215206699431054817,1,0,0),(362693,5,366110023945396309,1,0,0),(362707,5,556465488774674771,1,0,0),(362717,5,647004641934072829,1,0,0),(362723,5,336224568011172931,1,1,2),(362743,5,156237150395526815,1,1,1),(362753,5,90782138534825065,1,1,3),(362759,5,440005817419280911,1,0,0),(362863,5,404341952987967143,1,0,0),(362903,5,124984365149718271,1,1,2),(362927,5,78089973702740071,1,1,2),(362953,5,665185882641907361,1,0,0),(362969,5,119970096547532305,1,1,1),(362977,5,386029435812222089,1,0,0),(362983,5,289885124889268271,1,0,0),(362987,5,288728691842209531,1,1,2)]
def pmScanW310987_54 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(363017,5,85289267705794657,1,1,2),(363019,5,445401910292085467,1,0,0),(363037,5,434422977643119293,1,0,0),(363043,5,205361084936499971,1,1,1),(363047,5,173953876153853935,1,1,1),(363059,5,174591721560909811,1,1,2),(363067,5,235547360439661739,1,1,1),(363149,5,65938180597298509,1,1,3),(363157,5,69871423681919621,1,1,1),(363173,5,156577665759302773,1,1,2),(363179,5,202473266871388219,1,1,4),(363199,5,160924662637233623,1,1,1),(363257,5,447927149846540785,1,0,0),(363269,5,197062744661409301,1,1,2),(363277,5,395052952235140301,1,0,0),(363313,5,119939103575799737,1,1,1),(363317,5,158468589986922469,1,1,1),(363359,5,440742355515216439,1,0,0),(363367,5,265011596667389615,1,1,3),(363373,5,514803601369962605,1,0,0),(363379,5,211758459276312755,1,1,1),(363397,5,754350692801878421,1,0,0),(363403,5,562759735887493979,1,0,0),(363437,5,13687855631988781,1,1,2),(363439,5,559963130168171111,1,0,0),(363463,5,338784547563440975,1,0,0),(363523,5,60702952159685411,1,1,2),(363529,5,116166909689603681,1,1,1),(363533,5,580221895037765581,1,0,0),(363557,5,553609922968643317,1,0,0),(363569,5,145197341895958201,1,1,1),(363577,5,377930878977516209,1,0,0),(363589,5,290113756908210389,1,0,0),(363619,5,743720408304211139,1,0,0),(363659,5,174594017910583387,1,1,2),(363677,5,374597828133104701,1,0,0),(363683,5,214578220519880323,1,1,2),(363719,5,480259175203519567,1,0,0),(363757,5,732581977018841837,1,0,0),(363767,5,496648341283933855,1,0,0),(363773,5,474053590919841757,1,0,0),(363799,5,651276672017587583,1,0,0),(363809,5,659221408498106185,1,0,0),(363829,5,175573560831363557,1,0,0),(363887,5,736281473170245799,1,0,0),(363947,5,330549648908013883,1,0,0),(363949,5,264566341569728045,1,0,0),(363967,5,564198347987908823,1,0,0),(363977,5,72596372124181153,1,1,3),(363989,5,422501661933937477,1,0,0)]
def pmScanW310987_55 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(364027,5,750272793312661739,1,0,0),(364069,5,675944368439513333,1,0,0),(364073,5,602460819612286273,1,0,0),(364079,5,180142277697895399,1,0,0),(364103,5,267718057987712719,1,1,2),(364129,5,138107362832841737,1,1,1),(364187,5,508299386626960459,1,0,0),(364193,5,218610806805234121,1,1,2),(364213,5,332681509113378917,1,0,0),(364223,5,11346927770588119,1,1,1),(364289,5,117295634317448809,1,1,3),(364313,5,469539765558418129,1,0,0),(364333,5,391996277337458861,1,0,0),(364349,5,179346290890204573,1,0,0),(364373,5,121673739487025605,1,1,3),(364417,5,173528745025053161,1,1,1),(364423,5,352333949220838799,1,0,0),(364433,5,165234206478992473,1,1,2),(364447,5,363655541033802743,1,0,0),(364459,5,474828350776124219,1,0,0),(364499,5,537750450172227667,1,0,0),(364513,5,517667769120652937,1,0,0),(364523,5,183573522734578939,1,1,1),(364537,5,138343165855046897,1,1,2),(364543,5,621295137130174103,1,0,0),(364583,5,57969784616976367,1,1,2),(364607,5,373868447442380887,1,0,0),(364627,5,642351352115807699,1,0,0),(364643,5,201768190901131459,1,0,0),(364657,5,311703830670530681,1,0,0),(364669,5,391177042547406941,1,0,0),(364699,5,191109822111225419,1,1,3),(364717,5,311334581974099757,1,0,0),(364739,5,122128994730723427,1,1,1),(364753,5,686590483277199641,1,0,0),(364759,5,453461052364860863,1,0,0),(364829,5,566750598770361277,1,0,0),(364853,5,31119726032664037,1,1,2),(364873,5,78821621214563105,1,1,1),(364879,5,117124861937523143,1,1,2),(364909,5,19053385255863917,1,1,2),(364919,5,720228427535648287,1,0,0),(364937,5,557102241189674209,1,0,0),(364943,5,199828049329473415,1,1,1),(364979,5,244445469873371251,1,0,0),(364993,5,199252034592261545,1,1,1),(364997,5,336849074947059541,1,0,0)]
def pmScanW310987_56 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(365003,5,204297011397951259,1,1,1),(365017,5,571161376328891921,1,0,0),(365039,5,742290386990311975,1,0,0),(365063,5,437068972962676495,1,0,0),(365069,5,581514453708477901,1,0,0),(365089,5,361530512702517833,1,0,0),(365119,5,363788098027483223,1,0,0),(365129,5,407555401854593569,1,0,0),(365137,5,258006809087683481,1,0,0),(365147,5,474393313867373707,1,0,0),(365159,5,185573394643545007,1,0,0),(365173,5,452479845790103717,1,0,0),(365179,5,673987485596051051,1,0,0),(365213,5,104297222076728893,1,1,2),(365249,5,394031749180824745,1,0,0),(365257,5,48952265184828833,1,1,1),(365293,5,215029767676888301,1,1,2),(365297,5,65428332060340729,1,1,2),(365327,5,248434908759555079,1,0,0),(365333,5,359582880963628549,1,0,0),(365357,5,408772086296373421,1,0,0),(365369,5,357126661445000113,1,0,0),(365377,5,63492073568348201,1,1,2),(365419,5,492079620388799867,1,0,0),(365423,5,763715054147459239,1,0,0),(365467,5,454587375398031179,1,0,0),(365473,5,284820658683770057,1,0,0),(365479,5,371480510262970991,1,0,0),(365489,5,70399534426225465,1,1,2),(365507,5,541685828906731363,1,0,0),(365509,5,655721434883853653,1,0,0),(365537,5,120619283438746249,1,0,0),(365557,5,306986429525841701,1,0,0),(365567,5,237099839320879255,1,1,1),(365587,5,50375733578228243,1,1,3),(365627,5,685561360018587307,1,0,0),(365669,5,351849336436305589,1,0,0),(365683,5,707844331138072499,1,0,0),(365689,5,106864251313628273,1,1,2),(365699,5,173092611654864547,1,0,0),(365747,5,599658936120821107,1,0,0),(365749,5,419844873130652261,1,0,0),(365759,5,87516729863811031,1,1,2),(365773,5,71708798937945869,1,1,1),(365797,5,366037193551990325,1,0,0),(365809,5,341662563080318969,1,0,0),(365837,5,565422352354445005,1,0,0),(365839,5,546470415054952967,1,0,0),(365903,5,200224609948911559,1,0,0),(365929,5,486374745659613185,1,0,0),(365969,5,615863821946564185,1,0,0),(365983,5,509258147816239607,1,0,0)]
def pmScanW310987_57 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(366013,5,448336938561159965,1,0,0),(366019,5,61868028119133539,1,1,1),(366029,5,279429468185719309,1,0,0),(366053,5,495153415862250805,1,0,0),(366077,5,93381079090087645,1,1,3),(366097,5,320563341441657305,1,0,0),(366103,5,429611842202105471,1,0,0),(366127,5,554690918714720231,1,0,0),(366133,5,279132243426955493,1,0,0),(366139,5,529994004725442731,1,0,0),(366167,5,376411317198470719,1,0,0),(366169,5,701117114730894737,1,0,0),(366173,5,665665344049432189,1,0,0),(366193,5,593769430955418233,1,0,0),(366217,5,124527186784923617,1,1,2),(366239,5,204694163212841719,1,1,3),(366259,5,529392660432843635,1,0,0),(366277,5,242945785240568405,1,0,0),(366287,5,494138295251817031,1,0,0),(366293,5,272410731467485765,1,0,0),(366307,5,598415321638205507,1,0,0),(366313,5,429534695043502721,1,0,0),(366329,5,673852632034823665,1,0,0),(366343,5,250035370714397711,1,0,0),(366347,5,303896677737858523,1,0,0),(366383,5,428855327986065127,1,0,0),(366397,5,405955345678602653,1,0,0),(366419,5,560509035979736275,1,0,0),(366433,5,549750572587133705,1,0,0),(366439,5,552063932637325487,1,0,0),(366463,5,310028602506073367,1,0,0),(366467,5,32162301529157539,1,1,2),(366497,5,529103665426493641,1,0,0),(366517,5,211726481797712741,1,0,0),(366547,5,333591249716768339,1,0,0),(366593,5,455001750431622505,1,0,0),(366599,5,667765915396758799,1,0,0),(366607,5,234369532930363655,1,0,0),(366677,5,134433263057266885,1,0,0),(366683,5,351201415105204363,1,0,0),(366697,5,297325379013479681,1,0,0),(366713,5,743646639282679921,1,0,0),(366727,5,489635350771756175,1,0,0),(366733,5,119153720240886605,1,0,0),(366853,5,417027760162986005,1,0,0),(366859,5,248543376690831323,1,0,0),(366869,5,308492559176784901,1,0,0),(366889,5,721191850677293633,1,0,0),(366907,5,428069260821872555,1,0,0),(366917,5,428978411340019669,1,0,0),(366923,5,119785412892529051,1,1,1),(366953,5,35611529004794881,1,1,1),(366973,5,756773667710653277,1,0,0)]
def pmScanW310987_58 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(367007,5,15651753886872055,1,1,3),(367019,5,97652263227888955,1,1,1),(367027,5,446761344011842163,1,0,0),(367033,5,154613911412791601,1,0,0),(367049,5,468024608320147105,1,0,0),(367069,5,207879891557166845,1,0,0),(367097,5,679763110959764209,1,0,0),(367127,5,183309218130731647,1,0,0),(367139,5,614381581938355459,1,0,0),(367163,5,255962948423485099,1,0,0),(367219,5,630830293200810419,1,0,0),(367229,5,581722404028437085,1,0,0),(367243,5,685083303666247259,1,0,0),(367259,5,376428616978854475,1,0,0),(367273,5,544607019255780545,1,0,0),(367307,5,495767223961752091,1,0,0),(367309,5,709585453432974605,1,0,0),(367313,5,331258001803177753,1,0,0),(367357,5,700838913894972893,1,0,0),(367369,5,723146245593472865,1,0,0),(367397,5,694448460882051061,1,0,0),(367427,5,706195584694033891,1,0,0),(367453,5,649492021666021757,1,0,0),(367457,5,520117251324716809,1,0,0),(367469,5,142423490875561069,1,0,0),(367519,5,430923795746776055,1,0,0),(367547,5,177773767679739691,1,0,0),(367573,5,299946494710933829,1,0,0),(367597,5,650118199009984493,1,0,0),(367603,5,263418080154561587,1,0,0),(367637,5,765108467938985221,1,0,0),(367649,5,748848973597022281,1,0,0),(367663,5,504403902633384935,1,0,0),(367673,5,721001293221872305,1,0,0),(367687,5,209127224793556175,1,0,0),(367699,5,632079130765211603,1,0,0),(367733,5,330479727461787301,1,0,0),(367777,5,573346641809826761,1,0,0),(367789,5,376701727648484141,1,0,0),(367819,5,634972480045907483,1,0,0),(367849,5,330307796170210433,1,0,0),(367853,5,632319550777134829,1,0,0),(367867,5,75885053675287019,1,1,1),(367883,5,78834244781143003,1,1,1),(367889,5,272858641979558617,1,0,0),(367909,5,718396660223652341,1,0,0),(367957,5,289946054394514373,1,0,0)]
def pmScanW310987_59 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(368029,5,15841155188965181,1,1,2),(368059,5,254031968916262187,1,0,0),(368083,5,540947184805526099,1,0,0),(368099,5,679053547387849027,1,0,0),(368107,5,763116087596174075,1,0,0),(368129,5,239158570268880745,1,0,0),(368149,5,331328226437766917,1,0,0),(368153,5,597156134260429777,1,0,0),(368189,5,344086356998831773,1,0,0),(368197,5,240291962522254037,1,0,0),(368227,5,190195535642085059,1,0,0),(368233,5,244159199403579137,1,0,0),(368273,5,562052416599473497,1,0,0),(368279,5,435933015377137663,1,0,0),(368287,5,561898570960499447,1,0,0),(368293,5,166812418027225205,1,0,0),(368323,5,542013339706001507,1,0,0),(368359,5,172652121948241199,1,0,0),(368363,5,756004556466227707,1,0,0),(368399,5,331112732325456391,1,0,0),(368443,5,51324085825883051,1,1,1),(368507,5,650151014342789995,1,0,0),(368513,5,601982175344103913,1,0,0),(368539,5,505786857884041547,1,0,0),(368597,5,651050205759384901,1,0,0),(368609,5,713750417300819593,1,0,0),(368633,5,264430431847259377,1,0,0),(368647,5,426368935246496015,1,0,0),(368653,5,168972483596011469,1,0,0),(368689,5,732981609801177785,1,0,0),(368717,5,110918574595165069,1,0,0),(368729,5,178127014217675665,1,0,0),(368737,5,121824324444813833,1,0,0),(368773,5,14867524426481813,1,0,0),(368783,5,351652537524974215,1,0,0),(368833,5,81006080943513257,1,0,0),(368857,5,223527769596946193,1,0,0),(368899,5,689623491858839075,1,0,0),(368939,5,657349942680481723,1,0,0),(368947,5,641383911820009715,1,0,0)]
def pmScanW310987_60 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(369007,5,0,0,0,0),(369023,5,318102949447602967,1,0,0),(369029,5,69280570796522389,1,1,1),(369067,5,218554009706396987,1,0,0),(369077,5,21720422372666725,1,1,1),(369079,5,554173583524692959,1,0,0),(369119,5,0,0,0,0),(369133,5,377978032402272749,1,0,0),(369137,5,128897586460928761,1,0,0),(369143,5,0,0,0,0),(369169,5,0,0,0,0),(369197,5,0,0,0,0),(369247,5,163720015951876919,1,0,0),(369253,5,755118514552253621,1,0,0),(369263,5,152563285250460583,1,0,0),(369269,5,360095712167932069,1,0,0),(369283,5,498124216464193187,1,0,0),(369319,5,426028318975401839,1,0,0),(369353,5,696495466694788513,1,0,0),(369407,5,664025864691882391,1,0,0),(369469,5,337003163198537117,1,0,0),(369487,5,0,0,0,0),(369539,5,258307337407289251,1,0,0),(369553,5,477193581447266393,1,0,0),(369637,5,0,0,0,0),(369647,5,0,0,0,0),(369659,5,649579375299531499,1,0,0),(369673,5,0,0,0,0),(369703,5,376625017085863919,1,0,0),(369709,5,121218688725062573,1,0,0),(369739,5,489148435964683931,1,0,0),(369793,5,0,0,0,0),(369827,5,220530232317704323,1,0,0),(369829,5,0,0,0,0),(369833,5,134553427188269761,1,0,0),(369877,5,528702565886612549,1,0,0),(369893,5,407526416010114613,1,0,0),(369913,5,0,0,0,0),(369917,5,14120229502801885,1,0,0),(369947,5,0,0,0,0),(369959,5,395809661549903599,1,0,0),(369983,5,734032451299168087,1,0,0),(369997,5,0,0,0,0)]
def pmScanW310987_61 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(370003,5,0,0,0,0),(370009,5,0,0,0,0),(370033,5,553584769770552185,1,0,0),(370057,5,373188769100011745,1,0,0),(370067,5,388999155296960659,1,0,0),(370103,5,118009931298758623,1,0,0),(370159,5,578733313481552423,1,0,0),(370169,5,0,0,0,0),(370193,5,0,0,0,0),(370199,5,627309781149309055,1,0,0),(370207,5,660431892297739127,1,0,0),(370213,5,0,0,0,0),(370247,5,0,0,0,0),(370373,5,421714289583131221,1,0,0),(370387,5,447540642453285203,1,0,0),(370423,5,396664819131037343,1,0,0),(370439,5,0,0,0,0),(370463,5,611986224652619383,1,0,0),(370477,5,151765434349289645,1,0,0),(370493,5,0,0,0,0),(370529,5,0,0,0,0),(370537,5,0,0,0,0),(370547,5,298787321124704947,1,0,0),(370597,5,261365302113069941,1,0,0),(370603,5,81451058139931451,1,0,0),(370613,5,0,0,0,0),(370619,5,245174283691457323,1,0,0),(370663,5,0,0,0,0),(370673,5,459470443752088825,1,0,0),(370687,5,156987347131196567,1,0,0),(370723,5,0,0,0,0),(370759,5,0,0,0,0),(370793,5,276427562965216513,1,0,0),(370813,5,0,0,0,0),(370837,5,0,0,0,0),(370873,5,0,0,0,0),(370879,5,434995142101439447,1,0,0),(370883,5,0,0,0,0),(370897,5,0,0,0,0),(370919,5,0,0,0,0),(370949,5,672302564758288405,1,0,0)]
def pmScanW310987_62 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(371027,5,0,0,0,0),(371069,5,234294225044716381,1,0,0),(371083,5,0,0,0,0),(371087,5,0,0,0,0),(371143,5,537758791172516687,1,0,0),(371153,5,0,0,0,0),(371177,5,291007197120413569,1,0,0),(371179,5,209930901523367675,1,0,0),(371213,4,271069210656847309,1,0,0),(371227,4,237306835888334027,1,0,0),(371233,4,725439682992626249,1,0,0),(371237,4,694237697466518773,1,0,0),(371249,4,487235366682730681,1,0,0),(371257,4,392063111674981553,1,0,0),(371299,4,729252776057277635,1,0,0),(371303,4,31733874515660719,1,1,2),(371339,4,294313154445318235,1,0,0),(371353,4,68195867566181201,1,1,1),(371359,4,386362386388219127,1,0,0),(371383,4,410077725006922463,1,0,0),(371387,4,777353846810559019,1,0,0),(371389,4,463384082793002525,1,0,0),(371417,4,765970876695676177,1,0,0),(371447,4,669657702480893599,1,0,0),(371453,4,32992813370350045,1,1,3),(371479,4,286237357776233855,1,0,0),(371509,4,564888058826037221,1,0,0),(371513,4,614722006596457393,1,0,0),(371549,4,755125117965571453,1,0,0),(371573,4,405949717371305893,1,0,0),(371587,4,91650404042485667,1,0,0),(371627,4,239822844493038907,1,0,0),(371633,4,375652917119157049,1,0,0),(371639,4,387351727858098655,1,0,0),(371663,4,89168506503805255,1,1,1),(371669,4,96596206789543237,1,0,0),(371699,4,129190205743687219,1,0,0),(371719,4,86620741713057551,1,0,0),(371737,4,160201580451200465,1,0,0),(371779,4,122921291794143971,1,0,0),(371797,4,459511705887384773,1,0,0),(371837,4,497093178530283613,1,0,0),(371843,4,370543896608618659,1,0,0),(371857,4,356070055539564377,1,0,0),(371873,4,79635257365787593,1,0,0),(371927,4,341364211555530175,1,0,0),(371929,4,601994451770364689,1,0,0),(371957,4,262878260386134565,1,0,0)]
def pmScanW310987_63 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(372013,4,513333975931061933,1,0,0),(372049,4,732795790294968473,1,0,0),(372059,4,205346035171051915,1,0,0),(372067,4,361112069517350339,1,0,0),(372137,4,484862882782306753,1,0,0),(372167,4,289973587449391951,1,0,0),(372173,4,494189802897999373,1,0,0),(372179,4,602007515672189011,1,0,0),(372223,4,321174129349104791,1,0,0),(372263,4,423131058667763695,1,0,0),(372269,4,696069486860253613,1,0,0),(372277,4,487067303417734373,1,0,0),(372293,4,74528895275095765,1,0,0),(372299,4,72751363787677339,1,1,1),(372313,4,508246009421626769,1,0,0),(372353,4,229251813949139689,1,0,0),(372367,4,28314056117382791,1,1,1),(372377,4,379868849951614801,1,0,0),(372397,4,427380949741803821,1,0,0),(372409,4,180527294839137329,1,0,0),(372413,4,703988643127871005,1,0,0),(372473,4,688922901081316849,1,0,0),(372497,4,220384422708148441,1,0,0),(372523,4,682204850763602363,1,0,0),(372539,4,386308219991352235,1,0,0),(372607,4,224414358866674967,1,0,0),(372613,4,479226478150228373,1,0,0),(372629,4,0,0,0,0),(372637,4,234690154432665917,1,0,0),(372677,4,248580961032738133,1,0,0),(372689,4,205410140775080473,1,0,0),(372707,4,478314015738921283,1,0,0),(372719,4,26712843777075751,1,1,2),(372733,4,661841554438081757,1,0,0),(372763,4,320648086807133387,1,0,0),(372769,4,0,0,0,0),(372773,4,202297665956168437,1,0,0),(372797,4,640619705250496669,1,0,0),(372803,4,60912953499009763,1,0,0),(372809,4,351616816280710177,1,0,0),(372817,4,730174777930870169,1,0,0),(372829,4,276660963558660221,1,0,0),(372833,4,678634048949946889,1,0,0),(372839,4,29529458655643567,1,1,2),(372847,4,82582834545286055,1,0,0),(372859,4,481791954752113259,1,0,0),(372917,4,695356602485702245,1,0,0),(372943,4,630231437417690183,1,0,0),(372973,4,637526873325613805,1,0,0),(372979,4,455432498885130035,1,0,0)]
def pmScanW310987_64 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(373007,4,188227949408916487,1,0,0),(373019,4,680832812646365131,1,0,0),(373049,4,646086984532903345,1,0,0),(373063,4,584482716029236175,1,0,0),(373127,4,34139857411714447,1,1,2),(373187,4,130111072121326435,1,0,0),(373193,4,124418233090324129,1,0,0),(373207,4,133249495804113599,1,0,0),(373229,4,508246151516971501,1,0,0),(373273,4,516635039907420113,1,0,0),(373327,4,771332318411092679,1,0,0),(373343,4,0,0,0,0),(373349,4,581861184659027125,1,0,0),(373357,4,75935620913596781,1,0,0),(373363,4,0,0,0,0),(373379,4,496604223753730723,1,0,0),(373393,4,754080038158223705,1,0,0),(373447,4,0,0,0,0),(373453,4,538174105558312205,1,0,0),(373459,4,641462873968548179,1,0,0),(373463,4,770069736067075519,1,0,0),(373487,4,524811368303192359,1,0,0),(373489,4,106464599264088569,1,0,0),(373517,4,0,0,0,0),(373567,4,608851336593564503,1,0,0),(373613,4,0,0,0,0),(373649,4,0,0,0,0),(373657,4,193413225693211217,1,0,0),(373669,4,304523091477961589,1,0,0),(373693,4,124805887213362461,1,0,0),(373753,4,0,0,0,0),(373757,4,47120362944097501,1,0,0),(373777,4,0,0,0,0),(373783,4,0,0,0,0),(373823,4,0,0,0,0),(373837,4,678750575852359565,1,0,0),(373859,4,737239391653451971,1,0,0),(373903,4,0,0,0,0),(373909,4,443916788703929477,1,0,0),(373937,4,441896432124723769,1,0,0),(373943,4,551530405762684639,1,0,0),(373963,4,768659752825390619,1,0,0),(373987,4,498535805917057091,1,0,0),(373999,4,94529574361999655,1,0,0)]
def pmScanW310987_65 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(374009,4,0,0,0,0),(374029,4,138149498180489933,1,0,0),(374047,4,398129684037368951,1,0,0),(374063,4,79107363088983271,1,0,0),(374069,4,546268288021895653,1,0,0),(374083,4,362767152426179555,1,0,0),(374089,4,290387010660937505,1,0,0),(374093,4,15320794500344461,1,1,2),(374117,4,121097963877767605,1,0,0),(374149,4,0,0,0,0),(374159,4,256734324891757447,1,0,0),(374173,4,175795697370300221,1,0,0),(374177,4,0,0,0,0),(374189,4,119244808945345069,1,0,0),(374203,4,154159273231196459,1,0,0),(374239,4,514196078844392375,1,0,0),(374287,4,0,0,0,0),(374299,4,0,0,0,0),(374317,4,153357175129755053,1,0,0),(374359,4,148292134856069183,1,0,0),(374399,4,732310067441738263,1,0,0),(374443,4,0,0,0,0),(374447,4,0,0,0,0),(374483,4,0,0,0,0),(374537,4,0,0,0,0),(374587,4,93502223372626859,1,0,0),(374603,4,0,0,0,0),(374639,4,407789129844202663,1,0,0),(374653,4,462473744073100637,1,0,0),(374677,4,739321964235353477,1,0,0),(374687,4,226686872492543479,1,0,0),(374713,4,263492650422151985,1,0,0),(374719,4,130802589975292631,1,0,0),(374729,4,0,0,0,0),(374783,4,779631010963194007,1,0,0),(374789,4,317495930419464469,1,0,0),(374797,4,0,0,0,0),(374807,4,0,0,0,0),(374819,4,447469885192254211,1,0,0),(374839,4,0,0,0,0),(374849,4,0,0,0,0),(374887,4,0,0,0,0),(374903,4,0,0,0,0),(374909,4,663900281215120477,1,0,0),(374929,4,337374209565168473,1,0,0),(374939,4,612780855274040395,1,0,0),(374953,4,0,0,0,0),(374987,4,0,0,0,0),(374989,4,278631387518861069,1,0,0),(374993,4,0,0,0,0)]
def pmScanW310987_66 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(375017,4,0,0,0,0),(375029,4,0,0,0,0),(375043,4,325368137414559779,1,0,0),(375049,4,180933086294944097,1,0,0),(375059,4,0,0,0,0),(375083,4,0,0,0,0),(375097,4,0,0,0,0),(375113,4,0,0,0,0),(375119,4,0,0,0,0),(375127,4,0,0,0,0),(375149,4,0,0,0,0),(375157,4,227706436954664357,1,0,0),(375163,4,0,0,0,0),(375169,4,0,0,0,0),(375203,4,0,0,0,0),(375209,4,0,0,0,0),(375223,4,0,0,0,0),(375227,4,0,0,0,0),(375233,4,789313359741885865,1,0,0),(375247,4,350598371223171911,1,0,0),(375253,4,0,0,0,0),(375259,4,0,0,0,0),(375283,4,137321258981322803,1,0,0),(375359,4,213906809018338903,1,0,0),(375367,4,621850155808942799,1,0,0),(375373,4,649614023238028685,1,0,0),(375407,4,0,0,0,0),(375413,4,0,0,0,0),(375443,4,0,0,0,0),(375449,4,0,0,0,0),(375457,4,382012279336392137,1,0,0),(375527,4,0,0,0,0),(375533,4,319074986172141805,1,0,0),(375553,4,0,0,0,0),(375559,4,0,0,0,0),(375563,4,0,0,0,0),(375569,4,0,0,0,0),(375623,4,0,0,0,0),(375643,4,0,0,0,0),(375647,4,204844459694699575,1,0,0),(375667,4,0,0,0,0),(375673,4,0,0,0,0),(375703,4,0,0,0,0),(375707,4,0,0,0,0),(375709,4,0,0,0,0),(375743,4,323435867468747479,1,0,0),(375757,4,0,0,0,0),(375779,4,0,0,0,0),(375787,4,274695364271012603,1,0,0),(375799,4,0,0,0,0),(375833,4,0,0,0,0),(375857,4,0,0,0,0),(375899,4,0,0,0,0),(375923,4,0,0,0,0),(375967,4,0,0,0,0),(375979,4,747814822130528315,1,0,0),(375983,4,0,0,0,0),(375997,4,0,0,0,0)]
def pmScanW310987_67 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(376003,4,0,0,0,0),(376009,4,0,0,0,0),(376039,4,0,0,0,0),(376049,4,0,0,0,0),(376063,4,305959373120379287,1,0,0),(376099,4,0,0,0,0),(376127,4,51372564595922263,1,0,0),(376133,4,0,0,0,0),(376147,4,0,0,0,0),(376183,4,0,0,0,0),(376199,4,0,0,0,0),(376283,4,0,0,0,0),(376297,4,0,0,0,0),(376373,4,638988126851546341,1,0,0),(376393,4,0,0,0,0),(376399,4,0,0,0,0),(376463,4,0,0,0,0),(376469,4,0,0,0,0),(376477,4,211665882606283325,1,0,0),(376483,4,0,0,0,0),(376529,4,297093955494206233,1,0,0),(376547,4,0,0,0,0),(376577,4,3302235901224553,1,1,5),(376583,4,0,0,0,0),(376589,4,0,0,0,0),(376603,4,0,0,0,0),(376609,4,0,0,0,0),(376627,4,0,0,0,0),(376633,4,0,0,0,0),(376639,4,0,0,0,0),(376679,4,0,0,0,0),(376687,4,0,0,0,0),(376709,4,0,0,0,0),(376729,4,0,0,0,0),(376757,4,0,0,0,0),(376759,4,0,0,0,0),(376787,4,290651022710265427,1,0,0),(376793,4,0,0,0,0),(376807,4,0,0,0,0),(376819,4,0,0,0,0),(376823,4,0,0,0,0),(376837,4,0,0,0,0),(376847,4,277170280500837127,1,0,0),(376889,4,0,0,0,0),(376897,4,590700196906021673,1,0,0),(376927,4,0,0,0,0),(376933,4,0,0,0,0),(376949,4,0,0,0,0),(376963,4,0,0,0,0),(376969,4,0,0,0,0)]
def pmScanW310987_68 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(377059,4,0,0,0,0),(377099,4,0,0,0,0),(377123,4,0,0,0,0),(377129,4,0,0,0,0),(377137,4,0,0,0,0),(377173,4,0,0,0,0),(377183,4,0,0,0,0),(377197,4,0,0,0,0),(377219,4,0,0,0,0),(377257,4,0,0,0,0),(377263,4,0,0,0,0),(377297,4,0,0,0,0),(377339,4,0,0,0,0),(377347,4,0,0,0,0),(377353,4,0,0,0,0),(377369,4,0,0,0,0),(377387,4,0,0,0,0),(377393,4,0,0,0,0),(377459,4,0,0,0,0),(377477,4,0,0,0,0),(377513,4,0,0,0,0),(377527,4,0,0,0,0),(377537,4,0,0,0,0),(377543,4,0,0,0,0),(377557,4,0,0,0,0),(377563,4,0,0,0,0),(377593,4,0,0,0,0),(377599,4,0,0,0,0),(377617,4,0,0,0,0),(377633,4,0,0,0,0),(377653,4,0,0,0,0),(377687,4,0,0,0,0),(377717,4,0,0,0,0),(377737,4,0,0,0,0),(377779,4,0,0,0,0),(377789,4,0,0,0,0),(377809,4,0,0,0,0),(377827,4,0,0,0,0),(377843,4,0,0,0,0),(377873,4,0,0,0,0),(377887,4,0,0,0,0),(377963,4,0,0,0,0),(377999,4,0,0,0,0)]
def pmScanW310987_69 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(378019,4,0,0,0,0),(378023,4,0,0,0,0),(378083,4,0,0,0,0),(378089,4,0,0,0,0),(378137,4,0,0,0,0),(378149,4,0,0,0,0),(378163,4,0,0,0,0),(378167,4,0,0,0,0),(378179,4,0,0,0,0),(378193,4,0,0,0,0),(378223,4,0,0,0,0),(378229,4,0,0,0,0),(378269,4,0,0,0,0),(378277,4,0,0,0,0),(378283,4,0,0,0,0),(378317,4,0,0,0,0),(378353,4,0,0,0,0),(378439,4,0,0,0,0),(378467,4,0,0,0,0),(378493,4,0,0,0,0),(378503,4,0,0,0,0),(378509,4,0,0,0,0),(378523,4,0,0,0,0),(378559,4,0,0,0,0),(378569,4,0,0,0,0),(378583,4,0,0,0,0),(378593,4,0,0,0,0),(378619,4,0,0,0,0),(378629,4,0,0,0,0),(378667,4,0,0,0,0),(378683,4,0,0,0,0),(378713,4,0,0,0,0),(378739,4,0,0,0,0),(378779,4,0,0,0,0),(378793,4,0,0,0,0),(378809,4,0,0,0,0),(378817,4,0,0,0,0),(378823,4,0,0,0,0),(378893,4,0,0,0,0),(378919,4,0,0,0,0),(378929,4,0,0,0,0),(378949,4,0,0,0,0),(378977,4,0,0,0,0),(378997,4,0,0,0,0)]
def pmScanW310987_70 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(379007,4,0,0,0,0),(379013,4,0,0,0,0),(379033,4,0,0,0,0),(379039,4,0,0,0,0),(379073,4,0,0,0,0),(379087,4,0,0,0,0),(379097,4,0,0,0,0),(379123,4,0,0,0,0),(379133,4,0,0,0,0),(379147,4,0,0,0,0),(379157,4,0,0,0,0),(379187,4,0,0,0,0),(379189,4,0,0,0,0),(379199,4,0,0,0,0),(379207,4,0,0,0,0),(379273,4,0,0,0,0),(379277,4,0,0,0,0),(379283,4,0,0,0,0),(379307,4,0,0,0,0),(379319,4,0,0,0,0),(379333,4,0,0,0,0),(379343,4,0,0,0,0),(379369,4,0,0,0,0),(379397,4,0,0,0,0),(379417,4,0,0,0,0),(379433,4,0,0,0,0),(379439,4,0,0,0,0),(379459,4,0,0,0,0),(379549,4,0,0,0,0),(379573,4,0,0,0,0),(379579,4,0,0,0,0),(379607,4,0,0,0,0),(379633,4,0,0,0,0),(379649,4,0,0,0,0),(379663,4,0,0,0,0),(379679,4,0,0,0,0),(379693,4,0,0,0,0),(379699,4,0,0,0,0),(379703,4,0,0,0,0),(379727,4,0,0,0,0),(379777,4,0,0,0,0),(379787,4,0,0,0,0),(379817,4,0,0,0,0),(379837,4,0,0,0,0),(379853,4,0,0,0,0),(379859,4,0,0,0,0),(379889,4,0,0,0,0),(379903,4,0,0,0,0),(379909,4,0,0,0,0),(379913,4,0,0,0,0),(379927,4,0,0,0,0),(379963,4,0,0,0,0),(379979,4,0,0,0,0),(379993,4,0,0,0,0),(379997,4,0,0,0,0),(379999,4,0,0,0,0)]
def pmScanW310987_71 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(380047,4,0,0,0,0),(380117,4,0,0,0,0),(380147,4,0,0,0,0),(380179,4,0,0,0,0),(380189,4,0,0,0,0),(380197,4,0,0,0,0),(380203,4,0,0,0,0),(380207,4,0,0,0,0),(380267,4,0,0,0,0),(380299,4,0,0,0,0),(380309,4,0,0,0,0),(380327,4,0,0,0,0),(380329,4,0,0,0,0),(380333,4,0,0,0,0),(380363,4,0,0,0,0),(380377,4,0,0,0,0),(380383,4,0,0,0,0),(380417,4,0,0,0,0),(380447,4,0,0,0,0),(380453,4,0,0,0,0),(380459,4,0,0,0,0),(380483,4,0,0,0,0),(380503,4,0,0,0,0),(380533,4,0,0,0,0),(380557,4,0,0,0,0),(380623,4,0,0,0,0),(380629,4,0,0,0,0),(380707,4,0,0,0,0),(380713,4,0,0,0,0),(380729,4,0,0,0,0),(380753,4,0,0,0,0),(380777,4,0,0,0,0),(380797,4,0,0,0,0),(380803,4,0,0,0,0),(380819,4,0,0,0,0),(380837,4,0,0,0,0),(380839,4,0,0,0,0),(380867,4,0,0,0,0),(380869,4,0,0,0,0),(380909,4,0,0,0,0),(380917,4,0,0,0,0),(380929,4,0,0,0,0),(380957,4,0,0,0,0),(380977,4,0,0,0,0)]
def pmScanW310987_72 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(381019,4,0,0,0,0),(381037,4,0,0,0,0),(381047,4,0,0,0,0),(381077,4,0,0,0,0),(381097,4,0,0,0,0),(381103,4,0,0,0,0),(381167,4,0,0,0,0),(381169,4,0,0,0,0),(381209,4,0,0,0,0),(381223,4,0,0,0,0),(381233,4,0,0,0,0),(381239,4,0,0,0,0),(381253,4,0,0,0,0),(381287,4,0,0,0,0),(381289,4,0,0,0,0),(381343,4,0,0,0,0),(381373,4,0,0,0,0),(381377,4,0,0,0,0),(381383,4,0,0,0,0),(381413,4,0,0,0,0),(381419,4,0,0,0,0),(381439,4,0,0,0,0),(381443,4,0,0,0,0),(381467,4,0,0,0,0),(381509,4,0,0,0,0),(381523,4,0,0,0,0),(381527,4,0,0,0,0),(381533,4,0,0,0,0),(381559,4,0,0,0,0),(381569,4,0,0,0,0),(381607,4,0,0,0,0),(381629,4,0,0,0,0),(381637,4,0,0,0,0),(381659,4,0,0,0,0),(381673,4,0,0,0,0),(381707,4,0,0,0,0),(381713,4,0,0,0,0),(381737,4,0,0,0,0),(381749,4,0,0,0,0),(381757,4,0,0,0,0),(381793,4,0,0,0,0),(381817,4,0,0,0,0),(381853,4,0,0,0,0),(381859,4,0,0,0,0),(381917,4,0,0,0,0),(381937,4,0,0,0,0),(381943,4,0,0,0,0)]
def pmScanW310987_73 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(382003,4,0,0,0,0),(382037,4,0,0,0,0),(382069,4,0,0,0,0),(382073,4,0,0,0,0),(382087,4,0,0,0,0),(382163,4,0,0,0,0),(382189,4,0,0,0,0),(382253,4,0,0,0,0),(382267,4,0,0,0,0),(382303,4,0,0,0,0),(382357,4,0,0,0,0),(382363,4,0,0,0,0),(382373,4,0,0,0,0),(382427,4,0,0,0,0),(382429,4,0,0,0,0),(382457,4,0,0,0,0),(382463,4,0,0,0,0),(382493,4,0,0,0,0),(382519,4,0,0,0,0),(382549,4,0,0,0,0),(382553,4,0,0,0,0),(382567,4,0,0,0,0),(382583,4,0,0,0,0),(382589,4,0,0,0,0),(382643,4,0,0,0,0),(382693,4,0,0,0,0),(382703,4,0,0,0,0),(382709,4,0,0,0,0),(382727,4,0,0,0,0),(382763,4,0,0,0,0),(382769,4,0,0,0,0),(382777,4,0,0,0,0),(382807,4,0,0,0,0),(382813,4,0,0,0,0),(382843,4,0,0,0,0),(382847,4,0,0,0,0),(382867,4,0,0,0,0),(382883,4,0,0,0,0),(382919,4,0,0,0,0),(382933,4,0,0,0,0),(382939,4,0,0,0,0),(382979,4,0,0,0,0)]
def pmScanW310987_74 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(383023,4,0,0,0,0),(383029,4,0,0,0,0),(383077,4,0,0,0,0),(383107,4,0,0,0,0),(383113,4,0,0,0,0),(383143,4,0,0,0,0),(383147,4,0,0,0,0),(383179,4,0,0,0,0),(383219,4,0,0,0,0),(383267,4,0,0,0,0),(383297,4,0,0,0,0),(383303,4,0,0,0,0),(383347,4,0,0,0,0),(383393,4,0,0,0,0),(383399,4,0,0,0,0),(383417,4,0,0,0,0),(383429,4,0,0,0,0),(383459,4,0,0,0,0),(383483,4,0,0,0,0),(383519,4,0,0,0,0),(383527,4,0,0,0,0),(383533,4,0,0,0,0),(383549,4,0,0,0,0),(383557,4,0,0,0,0),(383609,3,0,0,0,0),(383623,3,0,0,0,0),(383627,3,0,0,0,0),(383633,3,0,0,0,0),(383659,3,0,0,0,0),(383683,3,0,0,0,0),(383693,3,0,0,0,0),(383723,3,0,0,0,0),(383729,3,0,0,0,0),(383753,3,0,0,0,0),(383759,3,0,0,0,0),(383767,3,0,0,0,0),(383777,3,0,0,0,0),(383807,3,0,0,0,0),(383813,3,0,0,0,0),(383833,3,0,0,0,0),(383837,3,0,0,0,0),(383869,3,0,0,0,0),(383917,3,0,0,0,0),(383963,3,0,0,0,0),(383969,3,0,0,0,0),(383983,3,0,0,0,0)]
def pmScanW310987_75 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(384017,3,0,0,0,0),(384029,3,0,0,0,0),(384067,3,0,0,0,0),(384079,3,0,0,0,0),(384089,3,0,0,0,0),(384107,3,0,0,0,0),(384113,3,0,0,0,0),(384143,3,0,0,0,0),(384157,3,0,0,0,0),(384173,3,0,0,0,0),(384187,3,0,0,0,0),(384193,3,0,0,0,0),(384227,3,0,0,0,0),(384247,3,0,0,0,0),(384253,3,0,0,0,0),(384257,3,0,0,0,0),(384277,3,0,0,0,0),(384289,3,0,0,0,0),(384299,3,0,0,0,0),(384317,3,0,0,0,0),(384359,3,0,0,0,0),(384367,3,0,0,0,0),(384383,3,0,0,0,0),(384403,3,0,0,0,0),(384407,3,0,0,0,0),(384437,3,0,0,0,0),(384473,3,0,0,0,0),(384479,3,0,0,0,0),(384487,3,0,0,0,0),(384509,3,0,0,0,0),(384533,3,0,0,0,0),(384547,3,0,0,0,0),(384577,3,0,0,0,0),(384589,3,0,0,0,0),(384599,3,0,0,0,0),(384619,3,0,0,0,0),(384673,3,0,0,0,0),(384697,3,0,0,0,0),(384719,3,0,0,0,0),(384733,3,0,0,0,0),(384737,3,0,0,0,0),(384757,3,0,0,0,0),(384773,3,0,0,0,0),(384779,3,0,0,0,0),(384817,3,0,0,0,0),(384827,3,0,0,0,0),(384907,3,0,0,0,0),(384913,3,0,0,0,0),(384919,3,0,0,0,0)]
def pmScanW310987_76 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(385013,3,0,0,0,0),(385027,3,0,0,0,0),(385039,3,0,0,0,0),(385069,3,0,0,0,0),(385079,3,0,0,0,0),(385087,3,0,0,0,0),(385109,3,0,0,0,0),(385129,3,0,0,0,0),(385139,3,0,0,0,0),(385153,3,0,0,0,0),(385159,3,0,0,0,0),(385193,3,0,0,0,0),(385199,3,0,0,0,0),(385223,3,0,0,0,0),(385249,3,0,0,0,0),(385279,3,0,0,0,0),(385289,3,0,0,0,0),(385327,3,0,0,0,0),(385397,3,0,0,0,0),(385403,3,0,0,0,0),(385417,3,0,0,0,0),(385433,3,0,0,0,0),(385493,3,0,0,0,0),(385537,3,0,0,0,0),(385559,3,0,0,0,0),(385573,3,0,0,0,0),(385579,3,0,0,0,0),(385597,3,0,0,0,0),(385607,3,0,0,0,0),(385639,3,0,0,0,0),(385657,3,0,0,0,0),(385663,3,0,0,0,0),(385709,3,0,0,0,0),(385739,3,0,0,0,0),(385783,3,0,0,0,0),(385793,3,0,0,0,0),(385817,3,0,0,0,0),(385843,3,0,0,0,0),(385859,3,0,0,0,0),(385877,3,0,0,0,0),(385907,3,0,0,0,0),(385927,3,0,0,0,0),(385943,3,0,0,0,0),(385997,3,0,0,0,0)]
def pmScanW310987_77 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(386017,3,0,0,0,0),(386039,3,0,0,0,0),(386047,3,0,0,0,0),(386083,3,0,0,0,0),(386117,3,0,0,0,0),(386119,3,0,0,0,0),(386129,3,0,0,0,0),(386143,3,0,0,0,0),(386153,3,0,0,0,0),(386159,3,0,0,0,0),(386173,3,0,0,0,0),(386227,3,0,0,0,0),(386237,3,0,0,0,0),(386249,3,0,0,0,0),(386263,3,0,0,0,0),(386279,3,0,0,0,0),(386297,3,0,0,0,0),(386299,3,0,0,0,0),(386329,3,0,0,0,0),(386333,3,0,0,0,0),(386339,3,0,0,0,0),(386363,3,0,0,0,0),(386369,3,0,0,0,0),(386383,3,0,0,0,0),(386413,3,0,0,0,0),(386437,3,0,0,0,0),(386489,3,0,0,0,0),(386537,3,0,0,0,0),(386543,3,0,0,0,0),(386549,3,0,0,0,0),(386587,3,0,0,0,0),(386609,3,0,0,0,0),(386629,3,0,0,0,0),(386647,3,0,0,0,0),(386677,3,0,0,0,0),(386689,3,0,0,0,0),(386693,3,0,0,0,0),(386713,3,0,0,0,0),(386719,3,0,0,0,0),(386747,3,0,0,0,0),(386777,3,0,0,0,0),(386809,3,0,0,0,0),(386839,3,0,0,0,0),(386887,3,0,0,0,0),(386927,3,0,0,0,0),(386963,3,0,0,0,0),(386977,3,0,0,0,0),(386987,3,0,0,0,0),(386993,3,0,0,0,0)]
def pmScanW310987_78 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(387007,3,0,0,0,0),(387047,3,0,0,0,0),(387077,3,0,0,0,0),(387083,3,0,0,0,0),(387089,3,0,0,0,0),(387109,3,0,0,0,0),(387137,3,0,0,0,0),(387173,3,0,0,0,0),(387187,3,0,0,0,0),(387197,3,0,0,0,0),(387203,3,0,0,0,0),(387253,3,0,0,0,0),(387263,3,0,0,0,0),(387307,3,0,0,0,0),(387313,3,0,0,0,0),(387329,3,0,0,0,0),(387397,3,0,0,0,0),(387403,3,0,0,0,0),(387433,3,0,0,0,0),(387449,3,0,0,0,0),(387463,3,0,0,0,0),(387503,3,0,0,0,0),(387509,3,0,0,0,0),(387529,3,0,0,0,0),(387587,3,0,0,0,0),(387623,3,0,0,0,0),(387659,3,0,0,0,0),(387677,3,0,0,0,0),(387679,3,0,0,0,0),(387683,3,0,0,0,0),(387707,3,0,0,0,0),(387727,3,0,0,0,0),(387743,3,0,0,0,0),(387749,3,0,0,0,0),(387763,3,0,0,0,0),(387799,3,0,0,0,0),(387839,3,0,0,0,0),(387853,3,0,0,0,0),(387917,3,0,0,0,0),(387953,3,0,0,0,0),(387967,3,0,0,0,0),(387973,3,0,0,0,0),(387977,3,0,0,0,0)]
def pmScanW310987_79 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(388009,3,0,0,0,0),(388099,3,0,0,0,0),(388117,3,0,0,0,0),(388133,3,0,0,0,0),(388159,3,0,0,0,0),(388163,3,0,0,0,0),(388169,3,0,0,0,0),(388177,3,0,0,0,0),(388183,3,0,0,0,0),(388187,3,0,0,0,0),(388237,3,0,0,0,0),(388253,3,0,0,0,0),(388259,3,0,0,0,0),(388273,3,0,0,0,0),(388313,3,0,0,0,0),(388363,3,0,0,0,0),(388369,3,0,0,0,0),(388373,3,0,0,0,0),(388477,3,0,0,0,0),(388483,3,0,0,0,0),(388489,3,0,0,0,0),(388499,3,0,0,0,0),(388519,3,0,0,0,0),(388567,3,0,0,0,0),(388573,3,0,0,0,0),(388657,3,0,0,0,0),(388673,3,0,0,0,0),(388693,3,0,0,0,0),(388699,3,0,0,0,0),(388727,3,0,0,0,0),(388757,3,0,0,0,0),(388777,3,0,0,0,0),(388789,3,0,0,0,0),(388793,3,0,0,0,0),(388813,3,0,0,0,0),(388859,3,0,0,0,0),(388897,3,0,0,0,0),(388903,3,0,0,0,0),(388933,3,0,0,0,0),(388937,3,0,0,0,0)]
def pmScanW310987_80 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(389003,3,0,0,0,0),(389023,3,0,0,0,0),(389027,3,0,0,0,0),(389029,3,0,0,0,0),(389057,3,0,0,0,0),(389083,3,0,0,0,0),(389099,3,0,0,0,0),(389149,3,0,0,0,0),(389189,3,0,0,0,0),(389219,3,0,0,0,0),(389227,3,0,0,0,0),(389269,3,0,0,0,0),(389273,3,0,0,0,0),(389287,3,0,0,0,0),(389297,3,0,0,0,0),(389303,3,0,0,0,0),(389357,3,0,0,0,0),(389399,3,0,0,0,0),(389437,3,0,0,0,0),(389447,3,0,0,0,0),(389479,3,0,0,0,0),(389483,3,0,0,0,0),(389507,3,0,0,0,0),(389513,3,0,0,0,0),(389527,3,0,0,0,0),(389533,3,0,0,0,0),(389539,3,0,0,0,0),(389563,3,0,0,0,0),(389567,3,0,0,0,0),(389569,3,0,0,0,0),(389629,3,0,0,0,0),(389659,3,0,0,0,0),(389687,3,0,0,0,0),(389699,3,0,0,0,0),(389713,3,0,0,0,0),(389723,3,0,0,0,0),(389743,3,0,0,0,0),(389749,3,0,0,0,0),(389773,3,0,0,0,0),(389783,3,0,0,0,0),(389797,3,0,0,0,0),(389819,3,0,0,0,0),(389839,3,0,0,0,0),(389849,3,0,0,0,0),(389867,3,0,0,0,0),(389897,3,0,0,0,0),(389903,3,0,0,0,0),(389923,3,0,0,0,0),(389927,3,0,0,0,0),(389947,3,0,0,0,0),(389953,3,0,0,0,0),(389989,3,0,0,0,0)]
def pmScanW310987_81 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(390043,3,0,0,0,0),(390067,3,0,0,0,0),(390077,3,0,0,0,0),(390107,3,0,0,0,0),(390109,3,0,0,0,0),(390113,3,0,0,0,0),(390119,3,0,0,0,0),(390157,3,0,0,0,0),(390193,3,0,0,0,0),(390199,3,0,0,0,0),(390263,3,0,0,0,0),(390289,3,0,0,0,0),(390323,3,0,0,0,0),(390343,3,0,0,0,0),(390347,3,0,0,0,0),(390353,3,0,0,0,0),(390359,3,0,0,0,0),(390367,3,0,0,0,0),(390373,3,0,0,0,0),(390389,3,0,0,0,0),(390407,3,0,0,0,0),(390413,3,0,0,0,0),(390437,3,0,0,0,0),(390449,3,0,0,0,0),(390463,3,0,0,0,0),(390479,3,0,0,0,0),(390487,3,0,0,0,0),(390493,3,0,0,0,0),(390527,3,0,0,0,0),(390539,3,0,0,0,0),(390553,3,0,0,0,0),(390653,3,0,0,0,0),(390673,3,0,0,0,0),(390703,3,0,0,0,0),(390707,3,0,0,0,0),(390737,3,0,0,0,0),(390739,3,0,0,0,0),(390743,3,0,0,0,0),(390763,3,0,0,0,0),(390809,3,0,0,0,0),(390829,3,0,0,0,0),(390877,3,0,0,0,0),(390883,3,0,0,0,0),(390889,3,0,0,0,0),(390893,3,0,0,0,0),(390953,3,0,0,0,0),(390959,3,0,0,0,0),(390967,3,0,0,0,0),(390989,3,0,0,0,0)]
def pmScanW310987_82 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(391009,3,0,0,0,0),(391019,3,0,0,0,0),(391057,3,0,0,0,0),(391067,3,0,0,0,0),(391073,3,0,0,0,0),(391103,3,0,0,0,0),(391117,3,0,0,0,0),(391159,3,0,0,0,0),(391163,3,0,0,0,0),(391177,3,0,0,0,0),(391199,3,0,0,0,0),(391219,3,0,0,0,0),(391247,3,0,0,0,0),(391249,3,0,0,0,0),(391283,3,0,0,0,0),(391337,3,0,0,0,0),(391367,3,0,0,0,0),(391373,3,0,0,0,0),(391379,3,0,0,0,0),(391393,3,0,0,0,0),(391397,3,0,0,0,0),(391403,3,0,0,0,0),(391453,3,0,0,0,0),(391487,3,0,0,0,0),(391519,3,0,0,0,0),(391537,3,0,0,0,0),(391579,3,0,0,0,0),(391613,3,0,0,0,0),(391619,3,0,0,0,0),(391627,3,0,0,0,0),(391639,3,0,0,0,0),(391717,3,0,0,0,0),(391733,3,0,0,0,0),(391739,3,0,0,0,0),(391753,3,0,0,0,0),(391789,3,0,0,0,0),(391817,3,0,0,0,0),(391823,3,0,0,0,0),(391873,3,0,0,0,0),(391879,3,0,0,0,0),(391907,3,0,0,0,0),(391939,3,0,0,0,0),(391967,3,0,0,0,0),(391999,3,0,0,0,0)]
def pmScanW310987_83 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(392033,3,0,0,0,0),(392059,3,0,0,0,0),(392069,3,0,0,0,0),(392087,3,0,0,0,0),(392143,3,0,0,0,0),(392149,3,0,0,0,0),(392153,3,0,0,0,0),(392159,3,0,0,0,0),(392177,3,0,0,0,0),(392209,3,0,0,0,0),(392213,3,0,0,0,0),(392233,3,0,0,0,0),(392263,3,0,0,0,0),(392269,3,0,0,0,0),(392279,3,0,0,0,0),(392297,3,0,0,0,0),(392299,3,0,0,0,0),(392333,3,0,0,0,0),(392339,3,0,0,0,0),(392347,3,0,0,0,0),(392363,3,0,0,0,0),(392383,3,0,0,0,0),(392389,3,0,0,0,0),(392437,3,0,0,0,0),(392443,3,0,0,0,0),(392467,3,0,0,0,0),(392473,3,0,0,0,0),(392489,3,0,0,0,0),(392503,3,0,0,0,0),(392543,3,0,0,0,0),(392549,3,0,0,0,0),(392569,3,0,0,0,0),(392593,3,0,0,0,0),(392599,3,0,0,0,0),(392629,3,0,0,0,0),(392647,3,0,0,0,0),(392663,3,0,0,0,0),(392669,3,0,0,0,0),(392699,3,0,0,0,0),(392723,3,0,0,0,0),(392737,3,0,0,0,0),(392759,3,0,0,0,0),(392767,3,0,0,0,0),(392803,3,0,0,0,0),(392807,3,0,0,0,0),(392809,3,0,0,0,0),(392837,3,0,0,0,0),(392849,3,0,0,0,0),(392857,3,0,0,0,0),(392879,3,0,0,0,0),(392893,3,0,0,0,0),(392923,3,0,0,0,0),(392927,3,0,0,0,0),(392929,3,0,0,0,0),(392957,3,0,0,0,0),(392963,3,0,0,0,0),(392969,3,0,0,0,0),(392983,3,0,0,0,0)]
def pmScanW310987_84 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(393007,3,0,0,0,0),(393013,3,0,0,0,0),(393017,3,0,0,0,0),(393059,3,0,0,0,0),(393073,3,0,0,0,0),(393077,3,0,0,0,0),(393083,3,0,0,0,0),(393097,3,0,0,0,0),(393103,3,0,0,0,0),(393109,3,0,0,0,0),(393137,3,0,0,0,0),(393143,3,0,0,0,0),(393157,3,0,0,0,0),(393187,3,0,0,0,0),(393203,3,0,0,0,0),(393209,3,0,0,0,0),(393257,3,0,0,0,0),(393287,3,0,0,0,0),(393299,3,0,0,0,0),(393377,3,0,0,0,0),(393383,3,0,0,0,0),(393403,3,0,0,0,0),(393413,3,0,0,0,0),(393473,3,0,0,0,0),(393479,3,0,0,0,0),(393487,3,0,0,0,0),(393517,3,0,0,0,0),(393539,3,0,0,0,0),(393557,3,0,0,0,0),(393577,3,0,0,0,0),(393587,3,0,0,0,0),(393593,3,0,0,0,0),(393629,3,0,0,0,0),(393637,3,0,0,0,0),(393649,3,0,0,0,0),(393677,3,0,0,0,0),(393683,3,0,0,0,0),(393697,3,0,0,0,0),(393713,3,0,0,0,0),(393727,3,0,0,0,0),(393739,3,0,0,0,0),(393749,3,0,0,0,0),(393797,3,0,0,0,0),(393847,3,0,0,0,0),(393853,3,0,0,0,0),(393857,3,0,0,0,0),(393859,3,0,0,0,0),(393929,3,0,0,0,0),(393997,3,0,0,0,0)]
def pmScanW310987_85 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(394007,3,0,0,0,0),(394019,3,0,0,0,0),(394039,3,0,0,0,0),(394049,3,0,0,0,0),(394063,3,0,0,0,0),(394099,3,0,0,0,0),(394123,3,0,0,0,0),(394153,3,0,0,0,0),(394169,3,0,0,0,0),(394187,3,0,0,0,0),(394223,3,0,0,0,0),(394249,3,0,0,0,0),(394259,3,0,0,0,0),(394319,3,0,0,0,0),(394327,3,0,0,0,0),(394357,3,0,0,0,0),(394363,3,0,0,0,0),(394369,3,0,0,0,0),(394393,3,0,0,0,0),(394453,3,0,0,0,0),(394489,3,0,0,0,0),(394523,3,0,0,0,0),(394529,3,0,0,0,0),(394579,3,0,0,0,0),(394637,3,0,0,0,0),(394673,3,0,0,0,0),(394699,3,0,0,0,0),(394727,3,0,0,0,0),(394729,3,0,0,0,0),(394733,3,0,0,0,0),(394739,3,0,0,0,0),(394747,3,0,0,0,0),(394813,3,0,0,0,0),(394817,3,0,0,0,0),(394819,3,0,0,0,0),(394837,3,0,0,0,0),(394879,3,0,0,0,0),(394897,3,0,0,0,0),(394943,3,0,0,0,0),(394963,3,0,0,0,0),(394967,3,0,0,0,0),(394987,3,0,0,0,0),(394993,3,0,0,0,0)]
def pmScanW310987_86 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(395023,3,0,0,0,0),(395027,3,0,0,0,0),(395047,3,0,0,0,0),(395069,3,0,0,0,0),(395089,3,0,0,0,0),(395093,3,0,0,0,0),(395107,3,0,0,0,0),(395113,3,0,0,0,0),(395119,3,0,0,0,0),(395147,3,0,0,0,0),(395159,3,0,0,0,0),(395173,3,0,0,0,0),(395189,3,0,0,0,0),(395243,3,0,0,0,0),(395273,3,0,0,0,0),(395287,3,0,0,0,0),(395293,3,0,0,0,0),(395303,3,0,0,0,0),(395323,3,0,0,0,0),(395377,3,0,0,0,0),(395407,3,0,0,0,0),(395429,3,0,0,0,0),(395443,3,0,0,0,0),(395449,3,0,0,0,0),(395453,3,0,0,0,0),(395509,3,0,0,0,0),(395513,3,0,0,0,0),(395533,3,0,0,0,0),(395537,3,0,0,0,0),(395597,3,0,0,0,0),(395657,3,0,0,0,0),(395677,3,0,0,0,0),(395687,3,0,0,0,0),(395719,3,0,0,0,0),(395737,3,0,0,0,0),(395749,3,0,0,0,0),(395803,3,0,0,0,0),(395849,3,0,0,0,0),(395873,3,0,0,0,0),(395887,3,0,0,0,0),(395897,3,0,0,0,0),(395909,3,0,0,0,0),(395953,3,0,0,0,0),(395959,3,0,0,0,0)]
def pmScanW310987_87 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(396029,3,0,0,0,0),(396043,3,0,0,0,0),(396079,3,0,0,0,0),(396107,3,0,0,0,0),(396119,3,0,0,0,0),(396157,3,0,0,0,0),(396199,3,0,0,0,0),(396203,3,0,0,0,0),(396217,3,0,0,0,0),(396239,3,0,0,0,0),(396247,3,0,0,0,0),(396259,3,0,0,0,0),(396269,3,0,0,0,0),(396293,3,0,0,0,0),(396323,3,0,0,0,0),(396349,3,0,0,0,0),(396353,3,0,0,0,0),(396373,3,0,0,0,0),(396377,3,0,0,0,0),(396379,3,0,0,0,0),(396413,3,0,0,0,0),(396427,3,0,0,0,0),(396437,3,0,0,0,0),(396443,3,0,0,0,0),(396449,3,0,0,0,0),(396479,3,0,0,0,0),(396527,3,0,0,0,0),(396533,3,0,0,0,0),(396547,3,0,0,0,0),(396563,3,0,0,0,0),(396577,3,0,0,0,0),(396619,3,0,0,0,0),(396623,3,0,0,0,0),(396629,3,0,0,0,0),(396637,3,0,0,0,0),(396647,3,0,0,0,0),(396667,3,0,0,0,0),(396679,3,0,0,0,0),(396703,3,0,0,0,0),(396709,3,0,0,0,0),(396713,3,0,0,0,0),(396833,3,0,0,0,0),(396883,3,0,0,0,0),(396919,3,0,0,0,0),(396947,3,0,0,0,0),(396953,3,0,0,0,0),(396983,3,0,0,0,0),(396997,3,0,0,0,0)]
def pmScanW310987_88 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(397037,3,0,0,0,0),(397057,3,0,0,0,0),(397063,3,0,0,0,0),(397073,3,0,0,0,0),(397093,3,0,0,0,0),(397099,3,0,0,0,0),(397127,3,0,0,0,0),(397183,3,0,0,0,0),(397217,3,0,0,0,0),(397253,3,0,0,0,0),(397259,3,0,0,0,0),(397283,3,0,0,0,0),(397289,3,0,0,0,0),(397297,3,0,0,0,0),(397303,3,0,0,0,0),(397337,3,0,0,0,0),(397357,3,0,0,0,0),(397373,3,0,0,0,0),(397379,3,0,0,0,0),(397427,3,0,0,0,0),(397429,3,0,0,0,0),(397459,3,0,0,0,0),(397469,3,0,0,0,0),(397493,3,0,0,0,0),(397519,3,0,0,0,0),(397543,3,0,0,0,0),(397547,3,0,0,0,0),(397549,3,0,0,0,0),(397567,3,0,0,0,0),(397589,3,0,0,0,0),(397597,3,0,0,0,0),(397633,3,0,0,0,0),(397673,3,0,0,0,0),(397687,3,0,0,0,0),(397697,3,0,0,0,0),(397723,3,0,0,0,0),(397729,3,0,0,0,0),(397753,3,0,0,0,0),(397757,3,0,0,0,0),(397759,3,0,0,0,0),(397763,3,0,0,0,0),(397799,3,0,0,0,0),(397807,3,0,0,0,0),(397829,3,0,0,0,0),(397849,3,0,0,0,0),(397897,3,0,0,0,0),(397907,3,0,0,0,0),(397939,3,0,0,0,0),(397963,3,0,0,0,0)]
def pmScanW310987_89 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(398023,3,0,0,0,0),(398029,3,0,0,0,0),(398033,3,0,0,0,0),(398039,3,0,0,0,0),(398053,3,0,0,0,0),(398059,3,0,0,0,0),(398087,3,0,0,0,0),(398113,3,0,0,0,0),(398117,3,0,0,0,0),(398129,3,0,0,0,0),(398143,3,0,0,0,0),(398149,3,0,0,0,0),(398207,3,0,0,0,0),(398213,3,0,0,0,0),(398219,3,0,0,0,0),(398227,3,0,0,0,0),(398249,3,0,0,0,0),(398267,3,0,0,0,0),(398303,3,0,0,0,0),(398323,3,0,0,0,0),(398339,3,0,0,0,0),(398347,3,0,0,0,0),(398353,3,0,0,0,0),(398369,3,0,0,0,0),(398393,3,0,0,0,0),(398407,3,0,0,0,0),(398423,3,0,0,0,0),(398459,3,0,0,0,0),(398467,3,0,0,0,0),(398473,3,0,0,0,0),(398477,3,0,0,0,0),(398509,3,0,0,0,0),(398543,3,0,0,0,0),(398549,3,0,0,0,0),(398557,3,0,0,0,0),(398569,3,0,0,0,0),(398627,3,0,0,0,0),(398669,3,0,0,0,0),(398683,3,0,0,0,0),(398729,3,0,0,0,0),(398759,3,0,0,0,0),(398813,3,0,0,0,0),(398857,3,0,0,0,0),(398863,3,0,0,0,0),(398887,3,0,0,0,0),(398933,3,0,0,0,0),(398969,3,0,0,0,0),(398977,3,0,0,0,0),(398989,3,0,0,0,0)]
def pmScanW310987_90 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(399023,3,0,0,0,0),(399059,3,0,0,0,0),(399067,3,0,0,0,0),(399079,3,0,0,0,0),(399097,3,0,0,0,0),(399107,3,0,0,0,0),(399137,3,0,0,0,0),(399149,3,0,0,0,0),(399163,3,0,0,0,0),(399173,3,0,0,0,0),(399227,3,0,0,0,0),(399263,3,0,0,0,0),(399277,3,0,0,0,0),(399283,3,0,0,0,0),(399353,3,0,0,0,0),(399389,3,0,0,0,0),(399403,3,0,0,0,0),(399409,3,0,0,0,0),(399433,3,0,0,0,0),(399439,3,0,0,0,0),(399473,3,0,0,0,0),(399493,3,0,0,0,0),(399499,3,0,0,0,0),(399523,3,0,0,0,0),(399557,3,0,0,0,0),(399577,3,0,0,0,0),(399583,3,0,0,0,0),(399587,3,0,0,0,0),(399613,3,0,0,0,0),(399643,3,0,0,0,0),(399647,3,0,0,0,0),(399667,3,0,0,0,0),(399677,3,0,0,0,0),(399689,3,0,0,0,0),(399719,3,0,0,0,0),(399727,3,0,0,0,0),(399739,3,0,0,0,0),(399769,3,0,0,0,0),(399787,3,0,0,0,0),(399793,3,0,0,0,0),(399853,3,0,0,0,0),(399887,3,0,0,0,0),(399899,3,0,0,0,0),(399913,3,0,0,0,0),(399937,3,0,0,0,0),(399979,3,0,0,0,0),(399983,3,0,0,0,0),(399989,3,0,0,0,0)]
def pmScanW310987_91 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(400033,3,0,0,0,0),(400067,3,0,0,0,0),(400069,3,0,0,0,0),(400087,3,0,0,0,0),(400109,3,0,0,0,0),(400123,3,0,0,0,0),(400157,3,0,0,0,0),(400187,3,0,0,0,0),(400199,3,0,0,0,0),(400207,3,0,0,0,0),(400217,3,0,0,0,0),(400237,3,0,0,0,0),(400243,3,0,0,0,0),(400249,3,0,0,0,0),(400277,3,0,0,0,0),(400297,3,0,0,0,0),(400307,3,0,0,0,0),(400313,3,0,0,0,0),(400339,3,0,0,0,0),(400409,3,0,0,0,0),(400417,3,0,0,0,0),(400523,3,0,0,0,0),(400559,3,0,0,0,0),(400579,3,0,0,0,0),(400607,3,0,0,0,0),(400619,3,0,0,0,0),(400643,3,0,0,0,0),(400657,3,0,0,0,0),(400679,3,0,0,0,0),(400703,3,0,0,0,0),(400739,3,0,0,0,0),(400753,3,0,0,0,0),(400759,3,0,0,0,0),(400823,3,0,0,0,0),(400837,3,0,0,0,0),(400853,3,0,0,0,0),(400903,3,0,0,0,0),(400927,3,0,0,0,0),(400943,3,0,0,0,0),(400949,3,0,0,0,0),(400963,3,0,0,0,0),(400997,3,0,0,0,0)]
def pmScanW310987_92 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(401029,3,0,0,0,0),(401039,3,0,0,0,0),(401053,3,0,0,0,0),(401057,3,0,0,0,0),(401069,3,0,0,0,0),(401077,3,0,0,0,0),(401113,3,0,0,0,0),(401119,3,0,0,0,0),(401173,3,0,0,0,0),(401179,3,0,0,0,0),(401209,3,0,0,0,0),(401237,3,0,0,0,0),(401243,3,0,0,0,0),(401279,3,0,0,0,0),(401287,3,0,0,0,0),(401309,3,0,0,0,0),(401329,3,0,0,0,0),(401347,3,0,0,0,0),(401393,3,0,0,0,0),(401407,3,0,0,0,0),(401417,3,0,0,0,0),(401473,3,0,0,0,0),(401477,3,0,0,0,0),(401519,3,0,0,0,0),(401537,3,0,0,0,0),(401539,3,0,0,0,0),(401567,3,0,0,0,0),(401587,3,0,0,0,0),(401593,3,0,0,0,0),(401627,3,0,0,0,0),(401629,3,0,0,0,0),(401669,3,0,0,0,0),(401707,3,0,0,0,0),(401743,3,0,0,0,0),(401809,3,0,0,0,0),(401813,3,0,0,0,0),(401827,3,0,0,0,0),(401839,3,0,0,0,0),(401867,3,0,0,0,0),(401887,3,0,0,0,0),(401903,3,0,0,0,0),(401909,3,0,0,0,0),(401917,3,0,0,0,0),(401939,3,0,0,0,0),(401953,3,0,0,0,0),(401957,3,0,0,0,0),(401959,3,0,0,0,0),(401987,3,0,0,0,0),(401993,3,0,0,0,0)]
def pmScanW310987_93 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(402023,3,0,0,0,0),(402029,3,0,0,0,0),(402037,3,0,0,0,0),(402049,3,0,0,0,0),(402089,3,0,0,0,0),(402107,3,0,0,0,0),(402133,3,0,0,0,0),(402139,3,0,0,0,0),(402197,3,0,0,0,0),(402223,3,0,0,0,0),(402239,3,0,0,0,0),(402253,3,0,0,0,0),(402299,3,0,0,0,0),(402307,3,0,0,0,0),(402313,3,0,0,0,0),(402329,3,0,0,0,0),(402343,3,0,0,0,0),(402359,3,0,0,0,0),(402379,3,0,0,0,0),(402383,3,0,0,0,0),(402419,3,0,0,0,0),(402443,3,0,0,0,0),(402503,3,0,0,0,0),(402517,3,0,0,0,0),(402527,3,0,0,0,0),(402559,3,0,0,0,0),(402583,3,0,0,0,0),(402587,3,0,0,0,0),(402593,3,0,0,0,0),(402757,3,0,0,0,0),(402763,3,0,0,0,0),(402769,3,0,0,0,0),(402797,3,0,0,0,0),(402803,3,0,0,0,0),(402817,3,0,0,0,0),(402847,3,0,0,0,0),(402859,3,0,0,0,0),(402863,3,0,0,0,0),(402869,3,0,0,0,0),(402923,3,0,0,0,0),(402943,3,0,0,0,0),(402947,3,0,0,0,0)]
def pmScanW310987_94 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(403003,3,0,0,0,0),(403037,3,0,0,0,0),(403043,3,0,0,0,0),(403049,3,0,0,0,0),(403057,3,0,0,0,0),(403063,3,0,0,0,0),(403097,3,0,0,0,0),(403133,3,0,0,0,0),(403163,3,0,0,0,0),(403219,3,0,0,0,0),(403253,3,0,0,0,0),(403267,3,0,0,0,0),(403289,3,0,0,0,0),(403309,3,0,0,0,0),(403339,3,0,0,0,0),(403363,3,0,0,0,0),(403387,3,0,0,0,0),(403433,3,0,0,0,0),(403483,3,0,0,0,0),(403499,3,0,0,0,0),(403547,3,0,0,0,0),(403549,3,0,0,0,0),(403553,3,0,0,0,0),(403567,3,0,0,0,0),(403577,3,0,0,0,0)]
def pmScanW310987_95 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW310987_96 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW310987_97 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanData310987 : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := [pmScanW310987_0,pmScanW310987_1,pmScanW310987_2,pmScanW310987_3,pmScanW310987_4,pmScanW310987_5,pmScanW310987_6,pmScanW310987_7,pmScanW310987_8,pmScanW310987_9,pmScanW310987_10,pmScanW310987_11,pmScanW310987_12,pmScanW310987_13,pmScanW310987_14,pmScanW310987_15,pmScanW310987_16,pmScanW310987_17,pmScanW310987_18,pmScanW310987_19,pmScanW310987_20,pmScanW310987_21,pmScanW310987_22,pmScanW310987_23,pmScanW310987_24,pmScanW310987_25,pmScanW310987_26,pmScanW310987_27,pmScanW310987_28,pmScanW310987_29,pmScanW310987_30,pmScanW310987_31,pmScanW310987_32,pmScanW310987_33,pmScanW310987_34,pmScanW310987_35,pmScanW310987_36,pmScanW310987_37,pmScanW310987_38,pmScanW310987_39,pmScanW310987_40,pmScanW310987_41,pmScanW310987_42,pmScanW310987_43,pmScanW310987_44,pmScanW310987_45,pmScanW310987_46,pmScanW310987_47,pmScanW310987_48,pmScanW310987_49,pmScanW310987_50,pmScanW310987_51,pmScanW310987_52,pmScanW310987_53,pmScanW310987_54,pmScanW310987_55,pmScanW310987_56,pmScanW310987_57,pmScanW310987_58,pmScanW310987_59,pmScanW310987_60,pmScanW310987_61,pmScanW310987_62,pmScanW310987_63,pmScanW310987_64,pmScanW310987_65,pmScanW310987_66,pmScanW310987_67,pmScanW310987_68,pmScanW310987_69,pmScanW310987_70,pmScanW310987_71,pmScanW310987_72,pmScanW310987_73,pmScanW310987_74,pmScanW310987_75,pmScanW310987_76,pmScanW310987_77,pmScanW310987_78,pmScanW310987_79,pmScanW310987_80,pmScanW310987_81,pmScanW310987_82,pmScanW310987_83,pmScanW310987_84,pmScanW310987_85,pmScanW310987_86,pmScanW310987_87,pmScanW310987_88,pmScanW310987_89,pmScanW310987_90,pmScanW310987_91,pmScanW310987_92,pmScanW310987_93,pmScanW310987_94,pmScanW310987_95,pmScanW310987_96,pmScanW310987_97]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_0 : pmScanWBlockCert 310987 403597 0 pmScanData310987[0]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_1 : pmScanWBlockCert 310987 403597 1 pmScanData310987[1]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_2 : pmScanWBlockCert 310987 403597 2 pmScanData310987[2]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_3 : pmScanWBlockCert 310987 403597 3 pmScanData310987[3]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_4 : pmScanWBlockCert 310987 403597 4 pmScanData310987[4]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_5 : pmScanWBlockCert 310987 403597 5 pmScanData310987[5]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_6 : pmScanWBlockCert 310987 403597 6 pmScanData310987[6]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_7 : pmScanWBlockCert 310987 403597 7 pmScanData310987[7]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_8 : pmScanWBlockCert 310987 403597 8 pmScanData310987[8]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_9 : pmScanWBlockCert 310987 403597 9 pmScanData310987[9]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_10 : pmScanWBlockCert 310987 403597 10 pmScanData310987[10]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_11 : pmScanWBlockCert 310987 403597 11 pmScanData310987[11]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_12 : pmScanWBlockCert 310987 403597 12 pmScanData310987[12]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_13 : pmScanWBlockCert 310987 403597 13 pmScanData310987[13]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_14 : pmScanWBlockCert 310987 403597 14 pmScanData310987[14]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_15 : pmScanWBlockCert 310987 403597 15 pmScanData310987[15]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_16 : pmScanWBlockCert 310987 403597 16 pmScanData310987[16]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_17 : pmScanWBlockCert 310987 403597 17 pmScanData310987[17]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_18 : pmScanWBlockCert 310987 403597 18 pmScanData310987[18]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_19 : pmScanWBlockCert 310987 403597 19 pmScanData310987[19]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_20 : pmScanWBlockCert 310987 403597 20 pmScanData310987[20]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_21 : pmScanWBlockCert 310987 403597 21 pmScanData310987[21]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_22 : pmScanWBlockCert 310987 403597 22 pmScanData310987[22]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_23 : pmScanWBlockCert 310987 403597 23 pmScanData310987[23]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_24 : pmScanWBlockCert 310987 403597 24 pmScanData310987[24]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_25 : pmScanWBlockCert 310987 403597 25 pmScanData310987[25]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_26 : pmScanWBlockCert 310987 403597 26 pmScanData310987[26]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_27 : pmScanWBlockCert 310987 403597 27 pmScanData310987[27]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_28 : pmScanWBlockCert 310987 403597 28 pmScanData310987[28]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_29 : pmScanWBlockCert 310987 403597 29 pmScanData310987[29]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_30 : pmScanWBlockCert 310987 403597 30 pmScanData310987[30]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_31 : pmScanWBlockCert 310987 403597 31 pmScanData310987[31]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_32 : pmScanWBlockCert 310987 403597 32 pmScanData310987[32]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_33 : pmScanWBlockCert 310987 403597 33 pmScanData310987[33]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_34 : pmScanWBlockCert 310987 403597 34 pmScanData310987[34]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_35 : pmScanWBlockCert 310987 403597 35 pmScanData310987[35]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_36 : pmScanWBlockCert 310987 403597 36 pmScanData310987[36]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_37 : pmScanWBlockCert 310987 403597 37 pmScanData310987[37]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_38 : pmScanWBlockCert 310987 403597 38 pmScanData310987[38]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_39 : pmScanWBlockCert 310987 403597 39 pmScanData310987[39]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_40 : pmScanWBlockCert 310987 403597 40 pmScanData310987[40]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_41 : pmScanWBlockCert 310987 403597 41 pmScanData310987[41]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_42 : pmScanWBlockCert 310987 403597 42 pmScanData310987[42]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_43 : pmScanWBlockCert 310987 403597 43 pmScanData310987[43]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_44 : pmScanWBlockCert 310987 403597 44 pmScanData310987[44]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_45 : pmScanWBlockCert 310987 403597 45 pmScanData310987[45]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_46 : pmScanWBlockCert 310987 403597 46 pmScanData310987[46]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_47 : pmScanWBlockCert 310987 403597 47 pmScanData310987[47]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_48 : pmScanWBlockCert 310987 403597 48 pmScanData310987[48]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_49 : pmScanWBlockCert 310987 403597 49 pmScanData310987[49]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_50 : pmScanWBlockCert 310987 403597 50 pmScanData310987[50]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_51 : pmScanWBlockCert 310987 403597 51 pmScanData310987[51]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_52 : pmScanWBlockCert 310987 403597 52 pmScanData310987[52]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_53 : pmScanWBlockCert 310987 403597 53 pmScanData310987[53]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_54 : pmScanWBlockCert 310987 403597 54 pmScanData310987[54]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_55 : pmScanWBlockCert 310987 403597 55 pmScanData310987[55]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_56 : pmScanWBlockCert 310987 403597 56 pmScanData310987[56]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_57 : pmScanWBlockCert 310987 403597 57 pmScanData310987[57]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_58 : pmScanWBlockCert 310987 403597 58 pmScanData310987[58]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_59 : pmScanWBlockCert 310987 403597 59 pmScanData310987[59]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_60 : pmScanWBlockCert 310987 403597 60 pmScanData310987[60]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_61 : pmScanWBlockCert 310987 403597 61 pmScanData310987[61]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_62 : pmScanWBlockCert 310987 403597 62 pmScanData310987[62]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_63 : pmScanWBlockCert 310987 403597 63 pmScanData310987[63]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_64 : pmScanWBlockCert 310987 403597 64 pmScanData310987[64]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_65 : pmScanWBlockCert 310987 403597 65 pmScanData310987[65]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_66 : pmScanWBlockCert 310987 403597 66 pmScanData310987[66]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_67 : pmScanWBlockCert 310987 403597 67 pmScanData310987[67]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_68 : pmScanWBlockCert 310987 403597 68 pmScanData310987[68]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_69 : pmScanWBlockCert 310987 403597 69 pmScanData310987[69]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_70 : pmScanWBlockCert 310987 403597 70 pmScanData310987[70]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_71 : pmScanWBlockCert 310987 403597 71 pmScanData310987[71]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_72 : pmScanWBlockCert 310987 403597 72 pmScanData310987[72]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_73 : pmScanWBlockCert 310987 403597 73 pmScanData310987[73]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_74 : pmScanWBlockCert 310987 403597 74 pmScanData310987[74]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_75 : pmScanWBlockCert 310987 403597 75 pmScanData310987[75]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_76 : pmScanWBlockCert 310987 403597 76 pmScanData310987[76]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_77 : pmScanWBlockCert 310987 403597 77 pmScanData310987[77]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_78 : pmScanWBlockCert 310987 403597 78 pmScanData310987[78]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_79 : pmScanWBlockCert 310987 403597 79 pmScanData310987[79]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_80 : pmScanWBlockCert 310987 403597 80 pmScanData310987[80]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_81 : pmScanWBlockCert 310987 403597 81 pmScanData310987[81]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_82 : pmScanWBlockCert 310987 403597 82 pmScanData310987[82]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_83 : pmScanWBlockCert 310987 403597 83 pmScanData310987[83]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_84 : pmScanWBlockCert 310987 403597 84 pmScanData310987[84]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_85 : pmScanWBlockCert 310987 403597 85 pmScanData310987[85]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_86 : pmScanWBlockCert 310987 403597 86 pmScanData310987[86]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_87 : pmScanWBlockCert 310987 403597 87 pmScanData310987[87]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_88 : pmScanWBlockCert 310987 403597 88 pmScanData310987[88]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_89 : pmScanWBlockCert 310987 403597 89 pmScanData310987[89]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_90 : pmScanWBlockCert 310987 403597 90 pmScanData310987[90]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_91 : pmScanWBlockCert 310987 403597 91 pmScanData310987[91]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_92 : pmScanWBlockCert 310987 403597 92 pmScanData310987[92]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_93 : pmScanWBlockCert 310987 403597 93 pmScanData310987[93]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_94 : pmScanWBlockCert 310987 403597 94 pmScanData310987[94]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_95 : pmScanWBlockCert 310987 403597 95 pmScanData310987[95]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_96 : pmScanWBlockCert 310987 403597 96 pmScanData310987[96]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987_97 : pmScanWBlockCert 310987 403597 97 pmScanData310987[97]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof310987All (i : ℕ) (hi : i<98) :
    pmScanWBlockCert 310987 403597 i pmScanData310987[i]! := by
  by_cases h49 : i < 49
  ·
    by_cases h24 : i < 24
    ·
      by_cases h12 : i < 12
      ·
        by_cases h6 : i < 6
        ·
          by_cases h3 : i < 3
          ·
            by_cases h1 : i < 1
            ·
              have hi' : i = 0 := by omega
              subst i
              exact pmScanStoredProof310987_0
            ·
              by_cases h2 : i < 2
              ·
                have hi' : i = 1 := by omega
                subst i
                exact pmScanStoredProof310987_1
              ·
                have hi' : i = 2 := by omega
                subst i
                exact pmScanStoredProof310987_2
          ·
            by_cases h4 : i < 4
            ·
              have hi' : i = 3 := by omega
              subst i
              exact pmScanStoredProof310987_3
            ·
              by_cases h5 : i < 5
              ·
                have hi' : i = 4 := by omega
                subst i
                exact pmScanStoredProof310987_4
              ·
                have hi' : i = 5 := by omega
                subst i
                exact pmScanStoredProof310987_5
        ·
          by_cases h9 : i < 9
          ·
            by_cases h7 : i < 7
            ·
              have hi' : i = 6 := by omega
              subst i
              exact pmScanStoredProof310987_6
            ·
              by_cases h8 : i < 8
              ·
                have hi' : i = 7 := by omega
                subst i
                exact pmScanStoredProof310987_7
              ·
                have hi' : i = 8 := by omega
                subst i
                exact pmScanStoredProof310987_8
          ·
            by_cases h10 : i < 10
            ·
              have hi' : i = 9 := by omega
              subst i
              exact pmScanStoredProof310987_9
            ·
              by_cases h11 : i < 11
              ·
                have hi' : i = 10 := by omega
                subst i
                exact pmScanStoredProof310987_10
              ·
                have hi' : i = 11 := by omega
                subst i
                exact pmScanStoredProof310987_11
      ·
        by_cases h18 : i < 18
        ·
          by_cases h15 : i < 15
          ·
            by_cases h13 : i < 13
            ·
              have hi' : i = 12 := by omega
              subst i
              exact pmScanStoredProof310987_12
            ·
              by_cases h14 : i < 14
              ·
                have hi' : i = 13 := by omega
                subst i
                exact pmScanStoredProof310987_13
              ·
                have hi' : i = 14 := by omega
                subst i
                exact pmScanStoredProof310987_14
          ·
            by_cases h16 : i < 16
            ·
              have hi' : i = 15 := by omega
              subst i
              exact pmScanStoredProof310987_15
            ·
              by_cases h17 : i < 17
              ·
                have hi' : i = 16 := by omega
                subst i
                exact pmScanStoredProof310987_16
              ·
                have hi' : i = 17 := by omega
                subst i
                exact pmScanStoredProof310987_17
        ·
          by_cases h21 : i < 21
          ·
            by_cases h19 : i < 19
            ·
              have hi' : i = 18 := by omega
              subst i
              exact pmScanStoredProof310987_18
            ·
              by_cases h20 : i < 20
              ·
                have hi' : i = 19 := by omega
                subst i
                exact pmScanStoredProof310987_19
              ·
                have hi' : i = 20 := by omega
                subst i
                exact pmScanStoredProof310987_20
          ·
            by_cases h22 : i < 22
            ·
              have hi' : i = 21 := by omega
              subst i
              exact pmScanStoredProof310987_21
            ·
              by_cases h23 : i < 23
              ·
                have hi' : i = 22 := by omega
                subst i
                exact pmScanStoredProof310987_22
              ·
                have hi' : i = 23 := by omega
                subst i
                exact pmScanStoredProof310987_23
    ·
      by_cases h36 : i < 36
      ·
        by_cases h30 : i < 30
        ·
          by_cases h27 : i < 27
          ·
            by_cases h25 : i < 25
            ·
              have hi' : i = 24 := by omega
              subst i
              exact pmScanStoredProof310987_24
            ·
              by_cases h26 : i < 26
              ·
                have hi' : i = 25 := by omega
                subst i
                exact pmScanStoredProof310987_25
              ·
                have hi' : i = 26 := by omega
                subst i
                exact pmScanStoredProof310987_26
          ·
            by_cases h28 : i < 28
            ·
              have hi' : i = 27 := by omega
              subst i
              exact pmScanStoredProof310987_27
            ·
              by_cases h29 : i < 29
              ·
                have hi' : i = 28 := by omega
                subst i
                exact pmScanStoredProof310987_28
              ·
                have hi' : i = 29 := by omega
                subst i
                exact pmScanStoredProof310987_29
        ·
          by_cases h33 : i < 33
          ·
            by_cases h31 : i < 31
            ·
              have hi' : i = 30 := by omega
              subst i
              exact pmScanStoredProof310987_30
            ·
              by_cases h32 : i < 32
              ·
                have hi' : i = 31 := by omega
                subst i
                exact pmScanStoredProof310987_31
              ·
                have hi' : i = 32 := by omega
                subst i
                exact pmScanStoredProof310987_32
          ·
            by_cases h34 : i < 34
            ·
              have hi' : i = 33 := by omega
              subst i
              exact pmScanStoredProof310987_33
            ·
              by_cases h35 : i < 35
              ·
                have hi' : i = 34 := by omega
                subst i
                exact pmScanStoredProof310987_34
              ·
                have hi' : i = 35 := by omega
                subst i
                exact pmScanStoredProof310987_35
      ·
        by_cases h42 : i < 42
        ·
          by_cases h39 : i < 39
          ·
            by_cases h37 : i < 37
            ·
              have hi' : i = 36 := by omega
              subst i
              exact pmScanStoredProof310987_36
            ·
              by_cases h38 : i < 38
              ·
                have hi' : i = 37 := by omega
                subst i
                exact pmScanStoredProof310987_37
              ·
                have hi' : i = 38 := by omega
                subst i
                exact pmScanStoredProof310987_38
          ·
            by_cases h40 : i < 40
            ·
              have hi' : i = 39 := by omega
              subst i
              exact pmScanStoredProof310987_39
            ·
              by_cases h41 : i < 41
              ·
                have hi' : i = 40 := by omega
                subst i
                exact pmScanStoredProof310987_40
              ·
                have hi' : i = 41 := by omega
                subst i
                exact pmScanStoredProof310987_41
        ·
          by_cases h45 : i < 45
          ·
            by_cases h43 : i < 43
            ·
              have hi' : i = 42 := by omega
              subst i
              exact pmScanStoredProof310987_42
            ·
              by_cases h44 : i < 44
              ·
                have hi' : i = 43 := by omega
                subst i
                exact pmScanStoredProof310987_43
              ·
                have hi' : i = 44 := by omega
                subst i
                exact pmScanStoredProof310987_44
          ·
            by_cases h47 : i < 47
            ·
              by_cases h46 : i < 46
              ·
                have hi' : i = 45 := by omega
                subst i
                exact pmScanStoredProof310987_45
              ·
                have hi' : i = 46 := by omega
                subst i
                exact pmScanStoredProof310987_46
            ·
              by_cases h48 : i < 48
              ·
                have hi' : i = 47 := by omega
                subst i
                exact pmScanStoredProof310987_47
              ·
                have hi' : i = 48 := by omega
                subst i
                exact pmScanStoredProof310987_48
  ·
    by_cases h73 : i < 73
    ·
      by_cases h61 : i < 61
      ·
        by_cases h55 : i < 55
        ·
          by_cases h52 : i < 52
          ·
            by_cases h50 : i < 50
            ·
              have hi' : i = 49 := by omega
              subst i
              exact pmScanStoredProof310987_49
            ·
              by_cases h51 : i < 51
              ·
                have hi' : i = 50 := by omega
                subst i
                exact pmScanStoredProof310987_50
              ·
                have hi' : i = 51 := by omega
                subst i
                exact pmScanStoredProof310987_51
          ·
            by_cases h53 : i < 53
            ·
              have hi' : i = 52 := by omega
              subst i
              exact pmScanStoredProof310987_52
            ·
              by_cases h54 : i < 54
              ·
                have hi' : i = 53 := by omega
                subst i
                exact pmScanStoredProof310987_53
              ·
                have hi' : i = 54 := by omega
                subst i
                exact pmScanStoredProof310987_54
        ·
          by_cases h58 : i < 58
          ·
            by_cases h56 : i < 56
            ·
              have hi' : i = 55 := by omega
              subst i
              exact pmScanStoredProof310987_55
            ·
              by_cases h57 : i < 57
              ·
                have hi' : i = 56 := by omega
                subst i
                exact pmScanStoredProof310987_56
              ·
                have hi' : i = 57 := by omega
                subst i
                exact pmScanStoredProof310987_57
          ·
            by_cases h59 : i < 59
            ·
              have hi' : i = 58 := by omega
              subst i
              exact pmScanStoredProof310987_58
            ·
              by_cases h60 : i < 60
              ·
                have hi' : i = 59 := by omega
                subst i
                exact pmScanStoredProof310987_59
              ·
                have hi' : i = 60 := by omega
                subst i
                exact pmScanStoredProof310987_60
      ·
        by_cases h67 : i < 67
        ·
          by_cases h64 : i < 64
          ·
            by_cases h62 : i < 62
            ·
              have hi' : i = 61 := by omega
              subst i
              exact pmScanStoredProof310987_61
            ·
              by_cases h63 : i < 63
              ·
                have hi' : i = 62 := by omega
                subst i
                exact pmScanStoredProof310987_62
              ·
                have hi' : i = 63 := by omega
                subst i
                exact pmScanStoredProof310987_63
          ·
            by_cases h65 : i < 65
            ·
              have hi' : i = 64 := by omega
              subst i
              exact pmScanStoredProof310987_64
            ·
              by_cases h66 : i < 66
              ·
                have hi' : i = 65 := by omega
                subst i
                exact pmScanStoredProof310987_65
              ·
                have hi' : i = 66 := by omega
                subst i
                exact pmScanStoredProof310987_66
        ·
          by_cases h70 : i < 70
          ·
            by_cases h68 : i < 68
            ·
              have hi' : i = 67 := by omega
              subst i
              exact pmScanStoredProof310987_67
            ·
              by_cases h69 : i < 69
              ·
                have hi' : i = 68 := by omega
                subst i
                exact pmScanStoredProof310987_68
              ·
                have hi' : i = 69 := by omega
                subst i
                exact pmScanStoredProof310987_69
          ·
            by_cases h71 : i < 71
            ·
              have hi' : i = 70 := by omega
              subst i
              exact pmScanStoredProof310987_70
            ·
              by_cases h72 : i < 72
              ·
                have hi' : i = 71 := by omega
                subst i
                exact pmScanStoredProof310987_71
              ·
                have hi' : i = 72 := by omega
                subst i
                exact pmScanStoredProof310987_72
    ·
      by_cases h85 : i < 85
      ·
        by_cases h79 : i < 79
        ·
          by_cases h76 : i < 76
          ·
            by_cases h74 : i < 74
            ·
              have hi' : i = 73 := by omega
              subst i
              exact pmScanStoredProof310987_73
            ·
              by_cases h75 : i < 75
              ·
                have hi' : i = 74 := by omega
                subst i
                exact pmScanStoredProof310987_74
              ·
                have hi' : i = 75 := by omega
                subst i
                exact pmScanStoredProof310987_75
          ·
            by_cases h77 : i < 77
            ·
              have hi' : i = 76 := by omega
              subst i
              exact pmScanStoredProof310987_76
            ·
              by_cases h78 : i < 78
              ·
                have hi' : i = 77 := by omega
                subst i
                exact pmScanStoredProof310987_77
              ·
                have hi' : i = 78 := by omega
                subst i
                exact pmScanStoredProof310987_78
        ·
          by_cases h82 : i < 82
          ·
            by_cases h80 : i < 80
            ·
              have hi' : i = 79 := by omega
              subst i
              exact pmScanStoredProof310987_79
            ·
              by_cases h81 : i < 81
              ·
                have hi' : i = 80 := by omega
                subst i
                exact pmScanStoredProof310987_80
              ·
                have hi' : i = 81 := by omega
                subst i
                exact pmScanStoredProof310987_81
          ·
            by_cases h83 : i < 83
            ·
              have hi' : i = 82 := by omega
              subst i
              exact pmScanStoredProof310987_82
            ·
              by_cases h84 : i < 84
              ·
                have hi' : i = 83 := by omega
                subst i
                exact pmScanStoredProof310987_83
              ·
                have hi' : i = 84 := by omega
                subst i
                exact pmScanStoredProof310987_84
      ·
        by_cases h91 : i < 91
        ·
          by_cases h88 : i < 88
          ·
            by_cases h86 : i < 86
            ·
              have hi' : i = 85 := by omega
              subst i
              exact pmScanStoredProof310987_85
            ·
              by_cases h87 : i < 87
              ·
                have hi' : i = 86 := by omega
                subst i
                exact pmScanStoredProof310987_86
              ·
                have hi' : i = 87 := by omega
                subst i
                exact pmScanStoredProof310987_87
          ·
            by_cases h89 : i < 89
            ·
              have hi' : i = 88 := by omega
              subst i
              exact pmScanStoredProof310987_88
            ·
              by_cases h90 : i < 90
              ·
                have hi' : i = 89 := by omega
                subst i
                exact pmScanStoredProof310987_89
              ·
                have hi' : i = 90 := by omega
                subst i
                exact pmScanStoredProof310987_90
        ·
          by_cases h94 : i < 94
          ·
            by_cases h92 : i < 92
            ·
              have hi' : i = 91 := by omega
              subst i
              exact pmScanStoredProof310987_91
            ·
              by_cases h93 : i < 93
              ·
                have hi' : i = 92 := by omega
                subst i
                exact pmScanStoredProof310987_92
              ·
                have hi' : i = 93 := by omega
                subst i
                exact pmScanStoredProof310987_93
          ·
            by_cases h96 : i < 96
            ·
              by_cases h95 : i < 95
              ·
                have hi' : i = 94 := by omega
                subst i
                exact pmScanStoredProof310987_94
              ·
                have hi' : i = 95 := by omega
                subst i
                exact pmScanStoredProof310987_95
            ·
              by_cases h97 : i < 97
              ·
                have hi' : i = 96 := by omega
                subst i
                exact pmScanStoredProof310987_96
              ·
                have hi' : i = 97 := by omega
                subst i
                exact pmScanStoredProof310987_97

set_option maxRecDepth 4096 in
theorem pmScan1Row310987Checked : pmScan1Row 310987 = true := by
  have htop : pmScan1Top 310987 = 403597 := by decide +kernel
  apply pmScan1StoredRowSound (t := 310987) (ht := by omega)
    (htop := by rw [htop]; omega) (D := fun i => pmScanData310987[i]!)
  rw [htop]
  exact pmScanStoredProof310987All
#print axioms pmScan1Row310987Checked
def pmScanW311009_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW311009_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW311009_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(311027,137,299725452134060177,1,33,2970193092981951853896094940319879221393071573025),(311033,137,272772817349502587,1,33,1510074273358287719395240358893131014385135846434),(311099,135,649679493955564217,1,32,47189818320353709363066667992454403033886918689),(311153,134,484755699186058835,1,32,92818534155689889656896868005717623575140140097),(311173,133,266140941341998855,1,32,95673116654715711666887667195172349146912851012),(311177,133,444785842222917323,1,32,48572505357626675556638580403921514446636287010),(311183,133,547064296176491693,1,32,47189816959099631625310379188752818584740202529),(311189,132,328341390346775639,1,32,47234423893931481786269909064981417499867252769),(311197,132,287970005920288831,1,32,92907738455115829427627303772499050741839726657),(311203,132,293571036891629569,1,32,139917751531248919251063140914008540945266574530),(311237,131,262606705928349767,1,32,47189818320146017488725274887313182081206487073),(311279,130,605431497383939981,1,31,2900622748508153237443728528258804823079584802),(311293,129,500869820224444447,1,31,2902016587620953533780102592650663531698521154),(311299,129,11225299478644705,1,32,95675860691719965967465670730286497466356433990),(311303,129,383509105947298949,1,31,2900579192365390181416441731860371526802015266),(311323,129,192617932555300633,1,31,1520678470689079425582380654928403941466081345),(311329,128,191458854210064195,1,31,4330614604498921283382172972580979884293194819),(311359,128,162399320451100573,1,31,4372560403738887990898197835410847953813834788),(311407,126,256125462788648461,1,31,2989783534330317176197969959041360874964060194),(311419,126,638306322089378041,1,30,47564759681227607957688580320070915421439042),(311447,125,270722880493729493,1,30,90643100010642354125934389143092950431991841),(311453,125,250311500533581119,1,30,47434087263307339963570046627488029899523201),(311533,123,447417142298613967,1,29,1527233870179555394191470398157309258830882),(311537,123,124947395351642579,1,30,47434129798603165464378870779041803654956097),(311539,123,114444579747199633,1,30,90730213335075319864740925688028205650349091),(311567,122,619189168747427885,1,29,1525871369944233259169279910675582649697314),(311569,122,431161900714487155,1,29,4270035983980393924243627687197752132994115),(311603,121,75880132859858897,1,30,46127363096233475327156593971500568741479458),(311609,121,562408386336680891,1,29,1440118925751237520529156265700178873324577),(311653,120,13105270720923751,1,29,4269950913429226041379651524458639704327298),(311659,120,182738257303640233,1,29,1570788683921242723121817547224505442700323),(311677,119,164865155297060767,1,29,2835319166721064136526419374333492881033473),(311687,119,567903652729982981,1,28,88525298210168114079348935032774891471906),(311713,118,105155081822911171,1,29,5622912358075766891452413018103406779205729),(311737,118,492455368143004219,1,28,46407422736720551835663749262467674441793),(311743,118,355461228832668445,1,28,46407424032259503954540425260266334228545),(311747,118,302220569486890145,1,28,45003717727800385941243433844865018922049),(311749,117,444135602472677959,1,28,92603411403138070374648510719741890988066),(311803,116,574444087643805817,1,28,133441282955378879964358019917545707998242),(311807,116,319114958767252061,1,28,88519981298184974415857319804533770093602),(311827,116,259036289397032497,1,28,88561188745297776355376592628769057997922),(311867,115,515237685689360825,1,27,2766207877193450857500740666955125525537),(311869,115,568780758352207711,1,27,2768866373751077875551003906298692570146),(311897,114,538083800394838619,1,27,1406366138428942891139448322713617237027),(311957,113,457271174762806103,1,27,2766332492318017007737597731832947836961)]
def pmScanW311009_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(312007,112,399136811062306885,1,26,86486833879143700986553964353699220545),(312023,111,640385514414875669,1,26,47895167301578038556166527232039257122),(312029,111,409322805224307839,1,26,46565979870612329986603568065187742754),(312043,111,144315110893371433,1,27,2767578685400249069576888123772307146787),(312073,110,621460126605915211,1,26,86651689304328437325692834341596465313),(312083,110,233301667394345777,1,26,43948941825943150974335428218391142433),(312107,109,396683199482724713,1,26,86443996162294130444865507508011172929),(312197,107,653900944401879815,1,25,1374702506274148212142012048032695361),(312199,107,371903788811004421,1,26,51924350366787202588077646537221542946),(312203,107,540209732731043657,1,26,86445294276122845335117832702748820545),(312209,107,2622437772953075,1,26,45236670746426977325235273261443843107),(312217,107,270930579797121691,1,26,86485535844465778464915284942264502337),(312233,107,4872890291073131,1,26,44073556950509300030636901175821109281),(312253,106,354950563362565855,1,26,299163319542944556166083559248453733441),(312269,106,277143248222394671,1,25,5359830871641523321056845278695457826),(312283,106,39316611827886553,1,26,130308560590491554933660058155495949379),(312289,106,647857785648360451,1,25,1417540302313196896245735297205177409),(312343,104,130724717734241365,1,26,129022131011872923521478649545790361665),(312349,104,43288779206041279,1,25,1414944193460534039227642901076936801),(312353,104,158328028820390723,1,25,1621339102779149567964936987347028001),(312407,103,254589578039080853,1,25,2701374881309631613381584375310812194),(312413,103,77503485174574079,1,25,1413645960787160956996825105082386465),(312427,103,143495124122060713,1,25,1456482449485358819269576787698419777),(312469,102,593069219708814679,1,24,84580225517050936235024012960401442),(312517,101,494318427802870087,1,24,44257567152199984202582636317705314),(312527,101,387492891279555821,1,24,84417965002241542282127095549167649),(312553,100,50063905540108459,1,25,4072183083233381587117536766992648226),(312563,100,435934333516615313,1,24,44176436274598706119174489695618113),(312583,100,267912764599995781,1,24,44298133209347363722298953138570338),(312589,100,36559183212323695,1,24,44217003569799389085840348115207236),(312617,99,437195487551980523,1,24,44176436274598779905024884626981953),(312619,99,601650016993430377,1,23,2639329098024934956296970396797057),(312623,99,303207268593606605,1,24,84420500342126444376977505168430113),(312643,99,7521137416039969,1,24,44257725608525012731293007779791970),(312673,98,232056922232707,1,24,84458531136797918601608605813772322),(312679,98,505307462205119077,1,23,2639329098024934956295870885169249),(312703,98,151321505571710941,1,23,1422348617955624328733392410642466),(312709,98,280258523167087879,1,23,2759796717209923647390541332677730),(312727,97,66733652763023317,1,24,44257567152199984202582636317705314),(312737,97,154736303068032707,1,23,1461643271995813942041799296091170),(312743,97,341898890496456101,1,23,1341215265683119670048333400934433),(312757,97,239051765161336567,1,23,2719192283921363174338669978911842),(312773,96,481557240077846087,1,23,1380513633581208413302698196141090),(312779,96,307391100759022217,1,23,1341215265683119670048333400934433),(312839,95,334797329060747909,1,23,2638101021610194254611750264538305),(312857,95,354653335902489371,1,23,1341215265684300225639154281646113),(312863,95,212606242189219325,1,23,1380513633618987345130470985761827),(312899,94,202818263502283553,1,23,1342483187082731457096868741290017),(312937,94,71264824142300203,1,23,2678628701445283979720858089391170),(312967,93,350509934160548101,1,22,43220280423250888693552017082433),(312979,93,564609728829408433,1,22,84974797633727843513635823489059),(312989,93,14982760452129599,1,23,2638140635691451386780547036513409)]
def pmScanW311009_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(313003,93,653397126541972201,1,21,2615849550217801182728217987169),(313009,93,502608409299214483,1,22,46983656825943490281878488910913),(313037,92,123680724342724655,1,22,41912977052597488563110511936577),(313087,91,136375962804712285,1,22,83707146920163971444772208450594),(313109,91,421668579469291991,1,22,43141128421845773842797380537377),(313127,91,501433889739036965,1,21,2576270527735613706051876066337),(313129,91,570923433898548715,1,21,5114008998203432285165411469347),(313133,91,654284476952149007,1,21,1387771926551279884115861603393),(313147,90,563900174651923129,1,21,3883497732557462962822562482241),(313163,90,136541325410501129,1,22,42071434586551836852892420047969),(313207,89,80929186702914613,1,22,82480272177796378479315086574658),(313219,89,355959290346878305,1,21,1351871741007916278557956047939),(313249,89,126772902107048131,1,21,2577624563618870252294972181538),(313267,89,305170274619676753,1,21,2578707759968041619214809794594),(313273,88,398815934499221563,1,21,5151148332859479341713615521857),(313289,88,290595840667537931,1,21,2576425271421115999303649758241),(313297,88,321574247264704819,1,21,3845120457935917502294297479208),(313333,88,393054590455822903,1,20,43406635069446545434295273507),(313343,87,656989588553363549,1,20,159736616506002265907668223073),(313373,87,295844087722898111,1,21,1348160263182680432587418141825),(313387,87,84119203571260009,1,21,3845120495714849365251459188771),(313399,87,257282532426137077,1,21,2615848341291981569198554908865),(313409,86,65270593698424547,1,21,1348159054330647794253081642081),(313477,85,332612072011779079,1,20,81745260664221502464128517190),(313507,85,597174704546211073,1,20,47120379629438958145612384290),(313543,85,239394905681737285,1,20,42246028505990477080784079907),(313549,84,201293800360329775,1,20,80545931909669373479290439745),(313553,84,149933072582415923,1,20,43368023820454948202972546083),(313567,84,230283317373466045,1,20,42207305099678024485190045730),(313583,84,188123793578415245,1,20,80507245065922817318933529665),(313589,84,216877070161313591,1,20,41008014085974191909471554593),(313597,84,61424898843800863,1,20,43406559511582818420426639394),(313603,84,387912307518727393,1,20,82983238519332233843608486979),(313619,83,372357968052099377,1,20,80512080879877236643902555233),(313637,83,53297614014043943,1,20,43367872704727496374325707810),(313639,83,142305858924983077,1,20,82984371997967461102957724834),(313669,83,405646983163881415,1,19,1317769395405035885746489409),(313679,83,193009791099023213,1,20,80507245065920565519119844417),(313717,82,196856746263871927,1,20,42168619472405521239123232802),(313739,82,86734943814098249,1,20,42129932665442221653616559138),(313763,82,583449299493976577,1,19,1509989707525027513471372321),(313777,81,343326234221336467,1,19,2519478222663405272939168898),(313829,81,567532667661091559,1,19,1280291477473590720578225249),(313849,80,635092156898547067,1,19,1318978395189518995006982241),(313879,80,258894589569102421,1,19,2709281902973437495580101666),(313883,80,22415513591316761,1,19,1316560395903159116233738273),(313889,80,243098362311242051,1,19,2515851415227511514667746338),(313897,80,3234376668005611,1,19,2517060371024211197891249218),(313933,79,303782593901797807,1,19,2593225025443354599415155746),(313949,79,374309435194354175,1,19,1279082588549716038635258945),(313969,79,536483189136729427,1,18,43598402347061764738352226),(313987,79,338621016454640737,1,18,78658136630534298515081250),(313997,79,227656441597908719,1,19,2515889187241810259816285219)]
def pmScanW311009_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(314003,79,90932423692581041,1,19,3753791447595327580774958114),(314059,78,375008868056576905,1,18,41218255853845057881867332),(314107,77,231663030931015033,1,18,41180329346903611136902210),(314113,77,474567197624120995,1,18,117381542906958095815085092),(314117,77,336212556538038407,1,18,39971329739186755003810850),(314129,77,63097235282284403,1,19,1355246022022734261764787233),(314137,77,304701295372364827,1,18,78658136630534300662564898),(314159,77,107641662644211149,1,18,78621537137335367638222881),(314173,76,650058296550112351,1,18,82247207792665164903385377),(314213,76,569406745154042471,1,17,1249104090379482557351969),(314219,76,644062150517885609,1,17,3665811960542312089552097),(314227,76,472311350246307601,1,18,41180292453450648093000770),(314233,76,44280556667451643,1,18,79829356118529710974076993),(314239,76,493166072955213277,1,18,42389255166518241385383010),(314243,76,316732475067279713,1,18,78620356509690251288021025),(314257,75,552064048087231987,1,18,78658136630534298515081250),(314263,75,453079944091026901,1,18,78658136630535399100483618),(314267,75,273392120161704089,1,18,41142512370847616317031489),(314299,75,348558699678966073,1,18,117381544059879600455486499),(314339,75,478959020339892545,1,17,2456923037793530052379713),(314359,74,364130154563391157,1,18,78658136630535401247967266),(314407,74,476509384132876837,1,17,3666992768336911157725281),(314423,74,532261886087696885,1,17,1323485902146090247980067),(314453,73,289125854983056407,1,17,1285704664475308244665378),(314467,73,17481941396884417,1,18,44807069912259352315626594),(314513,73,481969484108311283,1,17,1249104054350685605496865),(314527,72,112285343734346365,1,17,2458066768578399967415361),(314543,72,469768939459561805,1,17,1249104054349586060315681),(314549,72,453171535956984311,1,17,1285704664510492616754210),(314569,72,499483864804021003,1,17,1324664223953695043295267),(314597,72,352363335720448487,1,17,3665811960542312087454817),(314599,72,98222514821942245,1,17,2532482053350234521732164),(314603,72,147766300137288233,1,17,2456959929029877657797697),(314627,71,230165953635104993,1,17,2456923034415830331851841),(314719,70,127791972317245,1,17,2532482055602034335482947),(314747,70,461678590668857849,1,16,39034502824324470178881),(314779,70,473653963577655961,1,16,80320655752727868017698),(314807,70,41528587528177013,1,17,1249104054350685538388001),(314813,70,551778047262933215,1,16,40178234734956885609505),(314827,69,642812340316717705,1,16,40215129349072898526273),(314879,69,442779630437146205,1,16,40178234736056397236257),(314927,68,255669900991096013,1,16,39145182162866820645953),(314933,68,85152339732236663,1,16,114556623766947252798501),(314953,68,287974106497009291,1,16,77958355584504892065826),(314957,68,62439950914925999,1,16,39034502824324470178881),(314983,68,627457540336471909,1,15,1256722827342904362082),(314989,68,394764380478919759,1,16,76814586658810340901986)]
def pmScanW311009_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(315013,68,234621121121561095,1,16,115738404339065868587043),(315037,67,538788979377941311,1,16,76814586553256150893634),(315047,67,563885650263116453,1,15,1366250299909658936385),(315059,67,163751985555901265,1,16,39071398564271702967361),(315067,67,123058405654122553,1,16,40288916326432888621121),(315083,67,426950333397477257,1,15,1222134056269353387042),(315097,67,421825985529914587,1,15,2436233514878396041377),(315103,67,348812173395854269,1,16,79138947239303942572066),(315109,67,629529448371043303,1,15,1262488525614755152963),(315179,66,371818294302874985,1,15,1366251425809565779009),(315193,66,631393777431044539,1,15,4761675134108104198178),(315199,66,585128541531554461,1,15,1259028775938517173314),(315223,66,426694573678151317,1,15,1257875819283897975874),(315247,65,334538114634137869,1,15,2400455828689776609315),(315257,65,440561587490909435,1,15,1220981099580374451234),(315269,65,584250389026672391,1,15,1220981134764746540066),(315313,65,175985541685036435,1,15,1257876839596327765059),(315349,65,372940664040971671,1,15,5943383647530955901986),(315373,64,170866515291935695,1,15,2436198612015710768193),(315377,64,655178119333565651,1,15,1219828248444511781922),(315409,64,179252614556024947,1,15,2400491858587347421218),(315437,64,546734650334574863,1,14,38119631664379365409),(315467,63,462096332529659657,1,15,1219828178076841346082),(315493,63,650211422007571303,1,14,111909985693332441153),(315517,63,192587265481687711,1,15,1256722862526201660482),(315527,63,72736454336803589,1,15,1255570961367308469313),(315529,63,503600123966555083,1,14,78438140383523308611),(315559,63,520852638015333541,1,14,77284128197742494786),(315569,63,663508878204224147,1,14,39236557359430108194),(315593,62,317140453144889099,1,15,1255569835467402675297),(315599,62,599461241680664813,1,14,74979340718616642625),(315613,62,44822333264159359,1,15,1256722827345049748578),(315643,62,225217477603492729,1,14,76131241809863050338),(315677,62,419096460177756095,1,14,74978214853069538369),(315697,62,619412332955156755,1,14,77284093013369357378),(315703,62,186921800071410421,1,14,113024659588535911586),(315739,61,564200272803208537,1,14,39344645951691261986),(315779,61,553076855837812577,1,14,39236557360503817250),(315803,61,251957480924157593,1,14,111872828797316269121),(315829,60,341437381135637239,1,14,75050273443574483041),(315857,60,226712447653296947,1,14,38191688158905665569),(315893,60,307616700831886391,1,14,111871702897409426529),(315899,60,245152006371494009,1,14,39236698100139623458),(315937,60,200365144787081539,1,14,76134549139763561539),(315949,60,555956369536639759,1,13,2344230331725448322),(315977,59,393874902551362187,1,14,38155659361886701601)]
def pmScanW311009_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(316003,59,397452777511676353,1,14,222589324235716462657),(316033,59,187353331354480675,1,14,75015370580921715777),(316067,59,568208634439202561,1,13,2343174764053464098),(316073,59,180558511905239915,1,14,74979340718616642625),(316087,59,402032466176083573,1,13,2344195145204859970),(316097,58,518786555488941923,1,13,2343069210937230370),(316109,58,333206475656254511,1,14,74978214784351110209),(316133,58,178630646089666535,1,14,74979340821695857729),(316139,58,204099134881689641,1,14,74978214784351110209),(316153,58,107185679942937211,1,14,113024659588535944290),(316189,58,179590101921642943,1,13,1229520185923246145),(316193,58,166573143440848451,1,13,1191238455152116961),(316213,58,295433761695375991,1,13,2344195147352343650),(316223,58,11987527566562973,1,14,185659805092154475585),(316243,57,392983097670791281,1,13,1299327045265819745),(316259,57,513036520810954433,1,13,3495990715544044579),(316297,57,462092875484523211,1,13,1227268351717312577),(316339,57,485432432736793681,1,13,3532055796480281634),(316343,57,653997268950930293,1,12,73222012521187361),(316363,57,163734203276533897,1,13,3532055796480281634),(316403,56,464325840180038033,1,13,1193490254965802049),(316423,56,367262818692501637,1,13,1227268386077056065),(316439,56,416837198442320981,1,13,3496061084288222242),(316453,56,285468298374917671,1,13,1299327045265819745),(316469,56,545046613256513399,1,12,38316950548415585),(316493,56,371117176346571695,1,13,1192364389418697793),(316507,56,438739727871011929,1,13,2379099107635562531),(316567,55,295322591192963797,1,13,2415127906667792418),(316577,55,203066230771868099,1,13,1226142417482188833),(316633,55,290526699117425371,1,13,2344195146278601954),(316637,55,653510515977369215,1,12,73220912841788449),(316649,55,200584362073800875,1,13,1192364355058959425),(316663,54,530864828662137781,1,12,109287095403644962),(316697,54,446565503914356251,1,12,73220912841787425),(316699,54,465090232079136793,1,12,75472781443107905),(316703,54,73534322694498557,1,13,1191238489512903745),(316717,54,618594556166070799,1,12,76598646956656705),(316753,54,220286796971528371,1,12,109285995892017186),(316759,54,327096419853956245,1,12,75476045584697409),(316769,54,45733566135052163,1,13,1192364389418697793),(316777,54,487283075884926763,1,12,73258297310939170),(316783,54,552189422420954893,1,12,39478035898008644),(316817,53,203269125535518707,1,12,38316950545269921),(316819,53,412717909148868529,1,12,145348878845151266),(316847,53,506480758362680909,1,12,39442850452112449),(316853,53,239767262449102583,1,12,41694650265797697),(316859,53,221416260116099897,1,12,38316950545269889),(316879,53,411124506307086829,1,12,110375644129429601),(316903,53,647542529422713061,1,12,38352137065038946),(316907,53,372551596950224681,1,12,37261386095592482),(316937,53,432973329634618187,1,12,38316950545269889),(316957,53,392643790172395711,1,12,74346847110465601)]
def pmScanW311009_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(317029,52,191710882264813927,1,12,109287097551128610),(317047,52,281998883317094197,1,12,38352137064875106),(317063,52,589872086002172165,1,11,1163318870969377),(317077,52,134444199632641879,1,12,73256098321205289),(317089,52,197068679065705411,1,12,73291282659740706),(317123,52,196583499096157601,1,12,38316950545269857),(317159,51,248181094166769125,1,12,37226201723569191),(317179,51,463180939487215993,1,12,39478070257714243),(317189,51,261221376541328519,1,12,289393694955571233),(317197,51,574035440638762351,1,11,2358523348452418),(317209,51,216362774108538907,1,12,38352137064940642),(317257,51,164339567086074763,1,12,74347946621044801),(317263,51,535715752280794477,1,11,2428926449222722),(317267,51,458166635132519537,1,11,1197405778281506),(317279,51,461675085094025789,1,11,2288153527354497),(317323,50,199770474177577801,1,12,110377843151636673),(317327,50,357509814395581613,1,12,38316950545269825),(317333,50,95600986773447767,1,12,37296570467681314),(317363,50,235765434682689617,1,12,38316984907105345),(317399,50,637018083631510805,1,11,4539953339991105),(317419,50,146911314622425385,1,12,39478035898008644),(317453,50,659378955016581743,1,11,1167716883925025),(317459,50,315625401077183537,1,11,1164418315487265),(317483,49,354172471002753641,1,11,1197405778347042),(317489,49,13926841475083283,1,12,73220912875344929),(317503,49,231627042937685917,1,11,1233688621812770),(317539,49,538472646342240193,1,11,3449273238750275),(317557,49,663679550038838455,1,11,2323373331907650),(317587,49,172858846726250161,1,11,2358523348452418),(317593,49,340487129970232219,1,11,2289253076732001),(317599,49,276552485777698429,1,11,2358528714015842),(317617,49,512419718175206035,1,11,2289287431229505),(317663,48,37853479105439165,1,12,37226201723503651),(317693,48,568551436208047391,1,11,1197405778314274),(317729,48,250238629895873603,1,11,1197404704539683),(317743,48,377517676828091341,1,11,2290352583116897),(317777,48,414783969759151283,1,11,2288153526305857),(317783,48,422713019287554197,1,11,1232589076628514),(317789,48,599730725286561023,1,10,37418930572321),(317797,48,35712508508799079,1,11,1198504417495075),(317827,48,579648199443509089,1,10,71539158484035),(317839,48,202864870416363181,1,11,2289287432278081),(317887,47,325220850410984221,1,11,2289253072537665),(317903,47,643131333508578797,1,10,106689169785890),(317923,47,199938998956037953,1,11,4542152430356545),(317957,47,216298080509162375,1,11,1197404704539682),(317959,47,180884515646750341,1,11,2289287432277057),(317963,47,243425358499246025,1,11,1163318837414945),(317987,47,656041089069409409,1,10,37418930571297)]
def pmScanW311009_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(318007,47,199699686640404469,1,11,4541053086500929),(318023,47,179675297517554117,1,11,2288187887092801),(318077,46,163482370861896863,1,11,1165517827115041),(318103,46,436226502372370645,1,10,72604409990179),(318107,46,121536849235461017,1,11,1163318803859489),(318173,46,126760397184087167,1,11,1163318803860513),(318203,46,131581041473222009,1,11,2288153527354465),(318209,46,453919178091792035,1,10,38518475753505),(318229,46,249274089912817111,1,10,37625057545281),(318233,46,593121269859630107,1,10,36422433145921),(318247,45,442662928945741093,1,10,71539158516802),(318259,45,210721898121466321,1,11,2358660784260162),(318287,45,306403392812931437,1,10,71506945180706),(318289,45,197817093049532083,1,10,72604376435749),(318299,45,360051005776703321,1,10,212242286052386),(318313,45,252127111869928747,1,10,37487619640385),(318323,45,121013753474270993,1,10,36353712620609),(318337,45,188439121516819747,1,10,37453257803873),(318377,45,154197669972830315,1,10,37418897017889),(318407,45,109318505895415109,1,10,36353712620609),(318419,45,439793612655731441,1,10,37418897017889),(318443,44,31847521775099177,1,11,2288222246831169),(318457,44,433263931251310459,1,10,71539158484035),(318467,44,291124945814639585,1,10,36388072358977),(318503,44,585296995605924389,1,10,141876763100194),(318523,44,587797920321930169,1,9,2268886763617),(318559,44,43450861149580093,1,10,72604376435747),(318569,44,487703953613300267,1,10,38518408644641),(318589,44,469503826408734367,1,9,3368397342817),(318629,44,155160493317679271,1,10,36422437340225),(318653,44,294408377846242271,1,10,38518408644641),(318677,43,581883904783589015,1,9,1238060008513),(318679,43,485383096624821781,1,10,107788714970146),(318713,43,344509689453882491,1,10,71505871471650),(318737,43,346246255198378355,1,10,36456791835713),(318743,43,441899009069820245,1,10,36388072358977),(318749,43,376174572601658303,1,10,71504797697060),(318817,43,13793544688471939,1,10,71539158484037),(318833,43,133492836682263635,1,10,71504797697059),(318863,43,657177878399550125,1,9,1341139223617),(318883,43,370265400849661441,1,9,1176856790114),(318889,42,330834047843205739,1,10,37453258852481),(318917,42,472953923006627399,1,9,1136053519395),(318919,42,397804174563338053,1,9,2235632260132),(318979,42,552938362576567777,1,9,1171488113762)]
def pmScanW311009_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(319027,42,578151492509216977,1,9,2268885715041),(319037,42,250005589198990175,1,9,2234524932129),(319049,42,235944628022580875,1,9,1169340531777),(319057,42,224306554654913971,1,9,1170415354946),(319069,42,233578415067516415,1,9,3368565114945),(319093,42,71351643385653943,1,10,38552903649345),(319097,42,545657666804273147,1,9,1169340531809),(319127,41,258155053611072725,1,9,1136053519394),(319129,41,444987944433572251,1,9,1204778239042),(319133,41,73248040972532543,1,10,71504797762597),(319147,41,615765204968295145,1,9,1204774044738),(319169,41,620617034161787747,1,9,1169340531841),(319183,41,173350550344052461,1,9,1172561822850),(319223,41,103327582464746933,1,9,4433581738017),(319259,41,525710593633569305,1,9,7732150175777),(319279,41,206356244245680589,1,9,2236672444450),(319289,41,149186537108287931,1,9,1306780533825),(319339,41,179457324277771945,1,9,1170414371907),(319343,41,458077299268620557,1,9,2234524929057),(319357,41,93284062650031519,1,9,2235665811491),(319387,40,638451388374056089,1,9,1170414306372),(319399,40,398962010604038053,1,9,2235632259107),(319427,40,58161483935599265,1,9,2234524930081),(319433,40,623344890471123467,1,9,1203701318721),(319469,40,60762550483166159,1,9,1137127261218),(319477,40,246178980035768887,1,9,2268885715073),(319483,40,18794382525279865,1,9,2235665815587),(319489,40,471392286400632739,1,9,2237746186274),(319499,40,455701226481520073,1,9,1136053519395),(319519,40,492376363365074941,1,9,1239134831682),(319547,40,573882493065631673,1,8,36541924386),(319567,40,506282038906071661,1,8,69867702337),(319577,40,95281873730762843,1,9,1136053584930),(319589,40,520551874997273447,1,8,69828904033),(319639,39,379092958444984021,1,9,2371965979713),(319673,39,524188246915355963,1,8,36541989923),(319679,39,540688052331363869,1,8,37615633442),(319687,39,312250308179103301,1,9,1170415354946),(319699,39,274186145811106801,1,9,2371965979713),(319727,39,222001266622303373,1,9,1169340531777),(319729,39,418006142554481107,1,8,38722963490),(319757,39,558488964388122479,1,8,35535226913),(319763,39,347319745285337393,1,9,1136053552166),(319819,39,301425180440445961,1,9,1204775093314),(319849,39,49158906078389035,1,9,1170414339139),(319883,38,211281036907951433,1,9,1136053584931),(319897,38,416000307325165723,1,8,36575479842),(319919,38,662596616503749197,1,8,35501672481),(319927,38,355840546367834485,1,8,36575450146),(319937,38,12661397409147491,1,9,1169342628929),(319967,38,356318560536939197,1,8,35501672481),(319973,38,252627498981096167,1,9,1238061057089),(319993,38,606237826203798907,1,8,139623203906)]
def pmScanW311009_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(320009,38,36916307370706763,1,9,1203700270145),(320039,38,638269503449012261,1,8,35501673505),(320053,38,14737809433554295,1,9,1204774044739),(320057,38,445124627772995771,1,8,69833098305),(320063,38,136947554041571741,1,9,1169340531841),(320107,38,241877424920714665,1,8,104222207041),(320113,38,385068852680351059,1,8,37649188898),(320119,38,168389559580455733,1,8,36609002532),(320143,38,580406139444409261,1,8,69862459489),(320149,38,600390389908118359,1,8,39796672546),(320179,37,293717760793407313,1,8,105262416963),(320213,37,125252854176726167,1,9,2234524929057),(320219,37,212746314690036953,1,9,1136053519396),(320239,37,581362761851037325,1,8,70902776900),(320267,37,227826678318980297,1,8,38689375266),(320269,37,170936265092733295,1,9,3368430897217),(320303,37,624003296818677197,1,8,35501673505),(320317,37,550378670998565983,1,8,69862459457),(320329,37,267818960131102603,1,8,172975230017),(320339,37,442399363788054641,1,8,36541891618),(320387,37,673523873609417057,1,7,3255895074),(320389,37,63111035364520711,1,8,172942724161),(320417,37,346517719872804035,1,8,104188642369),(320449,36,622301858082350179,1,8,71982711970),(320477,36,353973956154888575,1,8,36541891618),(320483,36,387408966435178817,1,8,104189690945),(320513,36,375218098687855523,1,8,35535226913),(320533,36,425440853568209623,1,8,70902711363),(320539,36,405189302334186265,1,8,36609067043),(320563,36,273235672855711441,1,8,69862459489),(320609,36,122020175314082435,1,8,35568781345),(320627,36,668268575060960273,1,7,1109427265),(320647,36,509135796934194949,1,7,2249263142),(320659,36,455769506898557617,1,8,71976453346),(320669,36,111905393639766335,1,8,36541924388),(320687,36,522497969170104653,1,8,69828904001),(320693,36,372613531042707959,1,8,69833098337),(320759,35,413813815539405749,1,8,35501672481),(320767,35,609577289162815837,1,7,1142982753),(320833,35,607756242848673763,1,7,1277200449),(320843,35,138117230603810825,1,8,36541891619),(320899,35,504238077573163873,1,7,2249264163),(320927,35,265199568662579069,1,8,36541891621),(320953,35,39491515655796283,1,8,36609034276)]
def pmScanW311009_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(321017,35,406395263680086395,1,7,1141935137),(321037,35,542933688724756591,1,7,1144031297),(321047,35,285977388241182293,1,7,2182218786),(321053,35,149182093138471103,1,8,69828904001),(321073,34,322218056850276883,1,8,36609034276),(321109,34,446204490546392599,1,7,3257992290),(321143,34,589637516119263029,1,7,1141934113),(321163,34,93434686525263433,1,8,70902711363),(321169,34,294742474781940979,1,8,37649188898),(321187,34,296696916122548993,1,7,2183234626),(321193,34,104782609098995563,1,8,69896013889),(321199,34,639666782896954189,1,7,4332782690),(321227,34,240255265767767945,1,7,1109427265),(321239,34,361126818801735701,1,7,2182153250),(321247,34,585792300957006781,1,7,1144031297),(321289,34,90593839081031755,1,8,36642588707),(321313,34,438899727156755011,1,7,3289483298),(321319,34,192791462930290981,1,7,2187396162),(321323,34,415887500793263465,1,7,1343261729),(321359,34,203069735771919725,1,7,2182186021),(321367,34,140207463966047893,1,7,2183234626),(321397,34,193159550701819831,1,7,2185299010),(321403,33,102970598541919225,1,8,105262416963),(321443,33,50567654265008129,1,8,38689375266),(321449,33,609740643510027371,1,7,1110475841),(321467,33,592880705854385465,1,7,1141937185),(321509,33,18106289969666279,1,8,69831001185),(321547,33,88598330085897673,1,8,69862459457),(321569,33,165687986476537667,1,7,1109427297),(321577,33,442383250113809131,1,7,2185299010),(321593,33,312254748503574203,1,7,2182218787),(321617,33,623174460772243379,1,7,1109427265),(321619,33,106750095301151089,1,7,6479217762),(321647,33,68873036754425357,1,7,4329636898),(321709,33,88049657080224655,1,7,2249295907),(321733,33,303212694095844679,1,7,3257992322),(321743,33,465770622277406957,1,7,1141936161),(321757,32,45263614243478143,1,8,70902711362),(321779,32,469318323288400529,1,7,1112573057),(321799,32,668164367322669445,1,7,1176537153),(321817,32,209761913626210843,1,7,2215741474),(321823,32,60789188821331197,1,7,2215709730),(321829,32,63151661330806567,1,7,3289581602),(321947,32,406053712062508697,1,7,1141934113),(321949,32,655916356313072191,1,6,68226082),(321983,32,112664646842991389,1,7,1113621601)]
def pmScanW311009_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(322009,32,559392272038224859,1,7,3289450530),(322013,32,251943054769442687,1,7,1110475841),(322037,32,455592825727673399,1,7,1175488545),(322039,32,40096556827849909,1,7,4363192354),(322067,32,16510035327381041,1,7,1141934113),(322073,32,141456494223482651,1,7,1109427393),(322079,32,76378473654430205,1,7,1175488545),(322093,32,62096733989559055,1,7,1176539201),(322097,32,478427308413548051,1,7,1141934113),(322109,32,657681547983972191,1,6,68193313),(322139,31,34472352826415705,1,7,2182218787),(322193,31,558343686659625203,1,6,34735139),(322213,31,100790544512069287,1,7,2215709730),(322229,31,584605288188778487,1,6,34702370),(322237,31,638146209927791071,1,6,40961090),(322243,31,213240592567005601,1,7,3289483298),(322247,31,93192033900474437,1,7,1141934113),(322249,31,569827867620432139,1,6,36766882),(322319,31,211685029221857837,1,7,4329669666),(322327,31,124952044804341589,1,7,2249263139),(322339,31,443950160862579073,1,6,35718211),(322349,31,340903282284179471,1,7,2182153250),(322397,31,12192235485085439,1,7,1109427265),(322403,31,64578487437956801,1,7,1141934113),(322409,31,144484299531563,1,7,1109427265),(322417,31,529736176583000659,1,6,136349761),(322429,31,604466661036595615,1,6,35750986),(322433,31,642689768308720931,1,6,35685505),(322459,31,60026783224871065,1,7,1210091585),(322513,31,295030388029910323,1,6,102795329),(322523,30,404101526701634009,1,7,1110476065),(322537,30,378249059710069675,1,7,2183201858),(322549,30,590686932233252407,1,6,35751010),(322559,30,262369668916143197,1,7,4329669666),(322573,30,584079183623165551,1,6,35849442),(322583,30,550367582578551893,1,6,135301153),(322607,30,306586615880960717,1,6,35685473),(322613,30,218424668325289847,1,7,2182153250),(322627,30,160587438340079905,1,7,1142984769),(322633,30,236278795202055307,1,7,2215709730),(322649,30,480416403025466459,1,6,34669602),(322669,30,467025778550622799,1,6,70289505),(322709,30,209282992547581271,1,6,68193313),(322727,30,678911430427725989,1,6,269518881),(322747,30,496079173812454969,1,6,35718211),(322769,30,302398249742051891,1,6,34669602),(322783,30,522455366927813053,1,6,35750980),(322807,30,299978376445287349,1,6,169904193),(322849,30,284393434651846723,1,6,35718211),(322859,30,86655675881026409,1,7,3255895074),(322877,30,384180704853935711,1,6,34669602),(322919,30,441706553381257829,1,6,34669602),(322963,29,25243112819799985,1,7,2249266211),(322969,29,197694028832930971,1,7,2215709730),(322997,29,524353106565408503,1,6,35685441),(322999,29,216660157199189365,1,7,2183234627)]
def pmScanW311009_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(323003,29,49435775278918457,1,7,1141935137),(323027,29,452638967996652785,1,6,68195361),(323053,29,667079636306577871,1,6,69240961),(323077,29,550386805277775751,1,6,37815362),(323083,29,481387863308432329,1,6,36766818),(323087,29,108225958263599405,1,7,1141935137),(323123,29,569413091853066449,1,6,68192289),(323137,29,107679289633879267,1,7,3289450530),(323207,29,142978268789356805,1,6,34669602),(323243,29,10879237753035497,1,7,1141935137),(323249,29,483278396683839635,1,6,35685441),(323273,29,552382105339759883,1,6,34735139),(323333,29,179638080129023111,1,6,34735138),(323339,29,471663125944064201,1,6,34669602),(323369,28,34111478738888171,1,7,1141938209),(323377,28,207014840365704979,1,6,101779491),(323383,28,219987145201031413,1,6,35750980),(323413,28,365515485822556951,1,6,69240961),(323419,28,151047835851592537,1,6,69240929),(323467,28,573633067085937481,1,6,70289473),(323473,28,170250239971983859,1,6,68225058),(323507,28,26850767272411217,1,6,68192289),(323509,28,557256136723230967,1,6,35882082),(323537,28,439249647156650291,1,6,68192289),(323549,28,418481361214492031,1,6,34669602),(323567,28,525291439407267725,1,6,35685441),(323579,28,286268738084462201,1,6,36734017),(323599,28,128908825013881645,1,6,101845028),(323623,28,548123144723172901,1,6,68257826),(323647,28,378682813889388445,1,6,35718210),(323699,28,519389394838339601,1,5,1115170),(323707,28,396854497024233721,1,6,68225058),(323717,28,323113835848668167,1,6,34669602),(323759,28,392341634270330189,1,6,37782625),(323767,28,289863564449950837,1,6,69241025),(323789,28,523569477092166191,1,5,4228161),(323797,28,526531293140451991,1,5,1116194),(323803,28,431748109336251097,1,6,68229154),(323819,28,261096657518691881,1,6,37782593),(323837,27,665492420519820575,1,5,1084449),(323879,27,636746953606568741,1,5,7373889),(323903,27,41193266782035101,1,6,68192289),(323923,27,678677663717410417,1,5,3184705),(323927,27,343658541891035285,1,6,68193313),(323957,27,251137653062060471,1,6,68192289),(323987,27,556769527645473713,1,5,1213474)]
def pmScanW311009_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(324053,27,229294668846663575,1,6,34669603),(324067,27,327962170360368961,1,6,68225058),(324089,27,213699849007897979,1,6,38831233),(324097,27,457367476259742115,1,5,2163778),(324113,27,197891430188915315,1,6,35685441),(324119,27,102556772561525333,1,6,35685441),(324179,27,232721824898931569,1,6,36734049),(324209,27,671953138995572051,1,5,1115170),(324217,27,403932983984378875,1,5,1119266),(324223,27,475118025165504733,1,5,2132033),(324239,27,571940600446059437,1,5,1311778),(324293,27,599525395884132167,1,5,3179585),(324299,27,196593447462820745,1,6,35685441),(324319,27,34374432270374845,1,6,169904193),(324329,26,529505817970198187,1,5,1083425),(324397,26,553746757115729935,1,5,2133057),(324403,26,461178546191116753,1,5,1148967),(324419,26,534535693606999073,1,5,1115171),(324427,26,627398232367422985,1,5,1117218),(324439,26,308350654521072277,1,6,68257826),(324449,26,237082674959682947,1,6,34702370),(324469,26,533659039110419383,1,5,2163780),(324473,26,191790461590192379,1,6,36734049),(324497,26,151331602888816115,1,6,68193313),(324503,26,260099585344531925,1,6,34669603),(324517,26,423880573763779495,1,5,2163778),(324523,26,561316774176420841,1,5,2229346),(324529,26,682989974785776019,1,5,1116194),(324557,26,208222315893033263,1,6,68192289),(324587,26,461562992822727977,1,5,2131041),(324589,26,440049590808577999,1,5,1116194),(324593,26,51729937337805011,1,6,68192289),(324617,26,506728820600172875,1,5,2131009),(324637,26,69724640476647103,1,6,69240897),(324673,26,33224439042564835,1,6,35718212),(324697,26,15978564480629851,1,6,70289473),(324707,26,638096083479114689,1,5,2131009),(324733,26,585838513813468831,1,5,2196706),(324743,26,622702769780500229,1,5,3179617),(324757,26,482423872013890903,1,5,2229314),(324763,26,395240136586233241,1,5,1148962),(324799,26,110050203817206301,1,5,1118242),(324809,26,403087057635957515,1,5,1083425),(324839,26,30382733656454117,1,6,68192289),(324847,26,414057637372776589,1,5,1116195),(324869,25,117790400980753031,1,6,68198433),(324889,25,631229103464631835,1,5,2132033),(324893,25,5009776072852415,1,6,34669603),(324949,25,319229725097605399,1,5,3180641),(324953,25,21197459647211867,1,6,68194337),(324977,25,266764619770831955,1,5,1115170),(324979,25,261806071374014737,1,5,2132065)]
def pmScanW311009_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(325019,25,128900938005326489,1,6,34669602),(325027,25,359566388013159937,1,5,2163810),(325043,25,670716309547294289,1,5,1083425),(325063,25,101443932086681413,1,6,35783747),(325079,25,78378540115000085,1,6,202410017),(325093,25,86754540549906151,1,5,2229442),(325133,25,3993463354763375,1,6,35685441),(325153,25,282163593968971075,1,5,2134081),(325163,25,672786599009140841,1,5,1083425),(325187,25,286284311277572897,1,5,2131041),(325189,25,594127542447433927,1,5,1148962),(325217,25,225585638706373763,1,5,1147938),(325219,25,184820087976861121,1,5,3212354),(325229,25,4107495598136399,1,6,34669602),(325307,25,65372327886116921,1,5,1083425),(325309,25,652283001675742687,1,4,34913),(325343,25,473810513123404733,1,5,1083425),(325349,25,271564682836558823,1,5,1084449),(325439,24,104843800139713181,1,5,6325313),(325447,24,156330232014299845,1,5,2163778),(325463,24,133317763158806165,1,5,1115171),(325477,24,177896352502371943,1,5,2229314),(325513,24,633515062939598539,1,5,1116194),(325517,24,555781122362017775,1,5,2131009),(325537,24,194384758141081795,1,5,2163778),(325597,24,216141541742425471,1,5,7406658),(325607,24,116612168653077221,1,5,1115170),(325643,24,168690737252992457,1,5,1084449),(325667,24,47472757125741185,1,5,1115170),(325673,24,681768621028285163,1,5,1147939),(325693,24,494672227782888799,1,5,1116194),(325709,24,507646140586993583,1,5,1086497),(325723,24,106807398600384601,1,5,1148962),(325729,24,231812235218329219,1,5,1116194),(325747,24,654669095466395665,1,5,2163778),(325769,24,67248869705583563,1,5,1115171),(325777,24,577714345772918515,1,4,36929),(325783,24,367031145092099797,1,5,3181633),(325807,24,189916340002678093,1,5,1148962),(325813,24,277165940628921847,1,5,3181633),(325849,24,582177459158058715,1,5,2132033),(325877,24,550841158885240631,1,4,33857),(325883,24,430761179518462841,1,5,2131041),(325889,24,284756038540389539,1,5,1115170),(325939,24,342352934503335889,1,5,3180641),(325943,24,545202256650017525,1,4,35873),(325957,24,371165200508606407,1,5,2163810),(325987,24,79121474325716161,1,5,5277761),(325993,24,328867781350300459,1,5,1116194),(325999,24,623083624930542349,1,4,66658)]
def pmScanW311009_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(326023,23,165368082607327237,1,5,1117218),(326057,23,534304707941199467,1,4,66594),(326063,23,50353092110172749,1,5,1115170),(326083,23,75096590615973025,1,5,2163779),(326087,23,429444123530965829,1,5,1115171),(326099,23,80066540991625457,1,5,1083425),(326113,23,377290307757394435,1,5,1119267),(326143,23,28193921260477021,1,5,2132161),(326147,23,259704887517030881,1,5,1083425),(326149,23,324523828312478599,1,5,3180641),(326153,23,594444897966833483,1,4,99363),(326189,23,152595178949618447,1,5,1083425),(326203,23,522429222163265977,1,4,70690),(326219,23,376313495172702473,1,5,2131009),(326309,23,588764329770647207,1,4,34849),(326323,23,289099169820059473,1,5,1148965),(326353,23,589101205816115251,1,4,99458),(326437,23,505977919219028263,1,4,99394),(326449,23,461058551544496915,1,4,100388),(326479,23,278707732449278317,1,5,2132065),(326497,23,344151720476800387,1,4,67618),(326503,23,52111226474289253,1,5,2132033),(326539,23,13692308398421833,1,5,1117220),(326549,23,517250389719062615,1,4,99369),(326567,23,537852357249930149,1,4,33857),(326597,23,666345653255377991,1,4,34849),(326609,23,545415724243926323,1,4,66595),(326617,23,325782675016388059,1,5,2163779),(326633,23,421667873745681323,1,4,132131),(326657,23,538881583845671843,1,4,132130),(326659,23,657669210695349217,1,4,34913),(326687,22,402900947662263293,1,5,2131009),(326693,22,309245679190963751,1,5,2131041),(326707,22,607572948466321105,1,4,35905),(326737,22,187665272045804467,1,5,2132065),(326773,22,102383571189760183,1,5,2132033),(326779,22,534483055523802361,1,4,36929),(326863,22,110184481990030573,1,5,1214499),(326867,22,166868109780973553,1,5,2131009),(326869,22,259122610165120663,1,5,2134081),(326903,22,161732081506675637,1,5,1084449),(326923,22,335698898654305993,1,4,34881),(326939,22,31137893881102361,1,5,1115170),(326947,22,448153315364750209,1,4,67619),(326983,22,566781403351814341,1,4,133154),(326993,22,549909291081455795,1,4,36897)]
def pmScanW311009_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(327017,22,72579498556215083,1,5,1246242),(327023,22,189235136612243213,1,5,1147942),(327059,22,686041240424146865,1,4,34849),(327079,22,120146728028335525,1,5,2132033),(327127,22,131543974486688533,1,5,2196546),(327133,22,499234905060275071,1,4,100386),(327163,22,370473758683456633,1,4,99396),(327179,22,28900193060815817,1,5,1246242),(327193,22,328757851967021851,1,4,100386),(327203,22,71982739356072065,1,5,2131009),(327247,22,137109822406865005,1,5,2135105),(327263,22,89859069645751613,1,5,1180707),(327277,22,631455090112349263,1,4,428066),(327289,22,119452667336454139,1,5,1116194),(327317,22,519576708107888471,1,4,33857),(327319,22,476639720492711125,1,4,34881),(327337,22,389902494649134955,1,4,66626),(327343,22,109054758218781517,1,4,35905),(327347,22,316480372497988433,1,4,33857),(327407,21,357235126325736077,1,4,66594),(327409,21,430368874592585683,1,4,68643),(327443,21,321677128681269041,1,4,34849),(327463,21,110198920380748069,1,5,1116194),(327469,21,38888933756474383,1,5,2163779),(327473,21,301460913010915091,1,4,99362),(327479,21,222516735208335605,1,4,99363),(327493,21,177193539783505351,1,4,100386),(327499,21,113388535331060233,1,5,2163779),(327529,21,12373296888375595,1,5,2132033),(327553,21,301876605248407843,1,4,34881),(327557,21,323547420246818567,1,4,33889),(327583,21,113501389915470205,1,5,2163779),(327619,21,426585958272363169,1,4,67618),(327647,21,268604002441932989,1,4,34849),(327667,21,656539703256212881,1,4,67618),(327689,21,192503151450164555,1,4,197668),(327707,21,620930353098149657,1,4,33953),(327737,21,155374975954894523,1,4,33857),(327739,21,451754359095588793,1,4,40001),(327757,21,222351744446402479,1,4,34881),(327779,21,220707470663954369,1,4,66594),(327799,21,472304798634490165,1,4,132163),(327809,21,655971919738529315,1,4,33857),(327823,21,164436222683208109,1,4,67618),(327827,21,441016320427509425,1,4,36897),(327829,21,191050065130205527,1,4,99426),(327869,21,402303010724188127,1,4,34849),(327889,21,634903396225314355,1,4,99397),(327917,21,76943611935611087,1,4,34849),(327953,21,90748452758302067,1,4,35873),(327967,21,525356539097761021,1,4,67618),(327983,21,503354874726075341,1,4,99362)]
def pmScanW311009_19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(328037,21,370370745639503975,1,4,35873),(328067,21,270622918862403425,1,4,33857),(328093,21,54742912604027455,1,4,68643),(328103,21,422496506411057573,1,4,34849),(328109,21,115185907022260367,1,4,132130),(328127,20,426165419599780637,1,4,33889),(328129,20,402882821195713123,1,4,66627),(328177,20,645996078325022419,1,4,34881),(328213,20,143868747938060503,1,4,34881),(328243,20,284963003107386577,1,4,66626),(328249,20,369825097850001595,1,4,100387),(328277,20,559891119324068375,1,4,66594),(328283,20,512712703285203545,1,4,33857),(328303,20,68239278954571789,1,4,67618),(328327,20,5765577562799365,1,4,66626),(328333,20,674609925830864623,1,3,2083),(328373,20,310298805709623287,1,4,39969),(328379,20,478032967315174457,1,4,132130),(328397,20,292123610946192431,1,4,33857),(328429,20,167698373413044943,1,4,70691),(328439,20,377244400984455605,1,4,34849),(328513,20,524561022800451043,1,4,133155),(328519,20,65222449673051845,1,4,100388),(328543,20,460298438260053565,1,4,66627),(328579,20,522990992269476193,1,4,35905),(328589,20,216773313058604015,1,4,164899),(328619,20,654813410509259753,1,3,1089),(328633,20,367149201819794491,1,4,99426),(328639,20,485590603828851997,1,4,100386),(328667,20,686621086683113945,1,3,1089),(328687,20,686433447925769101,1,3,1090),(328753,20,690227542164547603,1,3,2113),(328787,20,541077682059220337,1,3,2081),(328789,20,126432620224185367,1,4,35041),(328813,20,244127518629462607,1,4,68642),(328829,20,283805555486475935,1,4,33857),(328837,20,263985317669320711,1,4,67618),(328849,20,377494779528348403,1,4,66628),(328883,20,634051931172886865,1,3,1089),(328897,20,478093059131302243,1,3,2113),(328919,20,403210723880844821,1,3,1058)]
def pmScanW311009_20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(329009,19,368489042575107347,1,4,33889),(329027,19,605016409352728097,1,3,1058),(329053,19,265008272263536895,1,4,68644),(329059,19,36959338937186497,1,4,100386),(329083,19,261365476961483257,1,4,70690),(329089,19,141126383659726627,1,4,99426),(329123,19,253989694249420289,1,4,66594),(329143,19,589835450659814773,1,3,2113),(329167,19,339451523160324589,1,4,34881),(329177,19,595342972864057307,1,3,1058),(329207,19,627937593740296373,1,3,1058),(329209,19,579778932064788859,1,3,1122),(329233,19,181567149410410099,1,4,34913),(329243,19,652967685956939033,1,3,2081),(329257,19,482854511476887787,1,4,34913),(329269,19,278569745869349239,1,4,34913),(329293,19,283698665983511983,1,4,99397),(329297,19,126423037520903603,1,4,33857),(329299,19,82505826245074801,1,4,35905),(329317,19,89256100444602727,1,4,67618),(329333,19,600378068879291063,1,3,1089),(329347,19,152805597541367905,1,4,35905),(329387,19,415056342054277865,1,4,66594),(329419,19,486706844377989001,1,3,3137),(329473,19,47011131278885539,1,4,34913),(329489,19,650895776983325555,1,3,1059),(329503,19,91514637905736445,1,4,35905),(329557,19,510059459016839959,1,3,1091),(329587,19,301037642905641745,1,4,69666),(329627,19,523033480654324889,1,3,1063),(329629,19,667171090138200127,1,3,1122),(329639,19,391982508021485477,1,3,1058),(329657,19,1620195883561019,1,4,66596),(329663,19,650348761651104029,1,3,2081),(329677,19,156237468015570223,1,4,34881),(329683,19,274737386145332977,1,4,68642),(329717,19,602695042305751607,1,3,1121),(329723,19,137783325249361529,1,4,34849),(329773,19,64180672353227023,1,4,100387),(329779,19,237788414172611281,1,4,36929),(329789,19,527396032757636447,1,3,1058),(329803,19,521989720772101897,1,3,1090),(329863,18,312666280824081157,1,4,35905),(329867,18,107777081154033737,1,4,33889),(329873,18,252368923216770803,1,4,99363),(329899,18,390836579709861097,1,4,133154),(329947,18,27626616755028697,1,4,67618),(329957,18,680882233500704231,1,3,2081),(329969,18,390137819132701139,1,3,1153),(329977,18,604465449405933691,1,3,1090),(329993,18,593783424162447947,1,3,1058),(329999,18,152250333686792237,1,4,34849)]
def pmScanW311009_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(330017,18,213752333511660611,1,4,66594),(330019,18,509007203704979329,1,3,1218),(330047,18,612977102422463645,1,3,1089),(330053,18,614096697401894855,1,3,3105),(330067,18,179738825500769905,1,4,35905),(330097,18,486570272605988947,1,3,2145),(330103,18,279548583075941941,1,4,99426),(330133,18,183443200592191063,1,4,133155),(330139,18,632867936493440665,1,3,1091),(330167,18,320028074314191221,1,4,33857),(330199,18,200995298440724245,1,4,100387),(330203,18,399400902183200729,1,3,2081),(330217,18,505652442994667947,1,3,2177),(330227,18,312901232465893265,1,3,1089),(330229,18,510601234957157431,1,3,1090),(330287,18,264549471512719565,1,3,3105),(330313,18,584257012522996363,1,3,2113),(330329,18,411319419745851995,1,3,1060),(330347,18,284806297325946281,1,3,1089),(330383,18,528818352162823085,1,3,3105),(330389,18,472480240664453975,1,3,1061),(330409,18,654852765106129771,1,3,3106),(330413,18,75640687236408719,1,4,33889),(330427,18,438121991267851321,1,3,2113),(330433,18,140077689627152227,1,4,35905),(330439,18,281125907522375749,1,3,2145),(330469,18,626111224348878823,1,3,3108),(330509,18,155236911386435951,1,4,35873),(330557,18,619040125158816863,1,3,1089),(330563,18,186152043142310945,1,3,1059),(330587,18,330207042013781849,1,3,2081),(330607,18,688872751577836813,1,3,2082),(330623,18,196325235821376989,1,4,34849),(330643,18,327003801528315313,1,3,2113),(330679,18,83241851075382133,1,4,68645),(330683,18,43211247319220537,1,4,33857),(330689,18,532434523486088291,1,3,1058),(330697,18,21819914052388363,1,4,100386),(330703,18,637554015133804525,1,3,3107),(330719,18,359099521099812029,1,3,1185),(330749,18,641425643947070495,1,3,1089),(330767,18,369365898522629933,1,3,2081),(330787,18,210660602064100993,1,3,1090),(330823,17,217320473025991621,1,4,100386),(330839,17,527128559455141781,1,3,1089),(330853,17,416760136760467303,1,3,1091),(330857,17,70777684045992491,1,4,34849),(330859,17,676990341900832681,1,3,3106),(330887,17,245210068641906437,1,4,34849),(330899,17,198072994604606129,1,3,1058),(330907,17,574540874608623001,1,3,2113),(330917,17,366771668866603175,1,3,1089),(330943,17,694477916487260701,1,3,2082),(330983,17,57440014029310949,1,4,33889),(330997,17,408778128485585719,1,3,2083)]
def pmScanW311009_22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(331013,17,280434294908031623,1,3,2081),(331027,17,616680995487853873,1,3,2113),(331043,17,6346190542844801,1,4,33889),(331063,17,649255926373654261,1,3,2145),(331099,17,605994933684791641,1,3,3137),(331127,17,56434526263558709,1,4,33857),(331147,17,694477989719527753,1,3,2082),(331153,17,685280143912970227,1,3,1090),(331159,17,509469537120567253,1,3,1091),(331183,17,506573441547077197,1,3,1090),(331207,17,13766941805311813,1,4,34881),(331217,17,592189748739114803,1,3,1058),(331249,17,194900991337339603,1,3,3137),(331259,17,315233495692555385,1,3,2081),(331277,17,124539557869445231,1,4,33857),(331307,17,374302703483181161,1,3,1089),(331319,17,85949054464666613,1,3,1059),(331333,17,509938369168613575,1,3,1091),(331337,17,430872201500755595,1,3,1089),(331349,17,369601188759614999,1,3,1153),(331369,17,651121704873471019,1,3,1154),(331399,17,151962310840563973,1,3,3109),(331489,17,614436236113783555,1,3,1091),(331519,17,122880661702728541,1,3,1090),(331523,17,260502003665142497,1,3,3105),(331537,17,319540524036883315,1,3,3137),(331543,17,181151954536895317,1,3,1090),(331547,17,378829607522073113,1,3,2081),(331553,17,359756382900077123,1,3,1089),(331579,17,387218120950506169,1,3,1122),(331589,17,90405071778235847,1,3,1121),(331603,17,181668019354459249,1,3,2082),(331609,17,217183316123007835,1,3,1091),(331613,17,154260486730494719,1,3,2081),(331663,17,201085494867774637,1,3,3106),(331693,17,4034831893270159,1,3,2082),(331697,17,632173386456761747,1,3,1153),(331739,17,553868747605411289,1,3,1058),(331753,17,208321000267169707,1,3,3137),(331769,17,147521419944747899,1,3,1121),(331777,17,273294440806107043,1,3,2113),(331819,17,479850616842150505,1,3,2113),(331883,17,220385098918888361,1,3,1058),(331889,16,303194017726255955,1,3,2081),(331897,16,127867330219252219,1,3,2084),(331907,16,607671966411936353,1,3,1058),(331909,16,100557165026079751,1,4,66626),(331937,16,255259941619084739,1,3,1059),(331943,16,380402593199056037,1,3,1058),(331957,16,291504247451080183,1,3,2082),(331967,16,138098243447827997,1,3,1121),(331973,16,13374073680862535,1,4,66595),(331999,16,671880062495997373,1,3,1091)]
def pmScanW311009_23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(332009,16,562262120649903275,1,3,2081),(332069,16,457236006473662247,1,3,1217),(332099,16,8341434529499681,1,4,35873),(332117,16,283815585382925591,1,3,1058),(332147,16,108211103459185937,1,3,1153),(332159,16,190114406904742877,1,3,1058),(332183,16,272537184479351765,1,3,3105),(332203,16,500701899904264681,1,3,2082),(332219,16,662856916144201529,1,3,1121),(332273,16,532284042246524627,1,3,1089),(332287,16,236139010665771613,1,3,1090),(332303,16,552890945186612525,1,3,3105),(332309,16,433526976798370007,1,3,2081),(332317,16,475624521765979327,1,3,1186),(332393,16,167128316497223723,1,3,1089),(332399,16,21999541524060173,1,3,1059),(332447,16,377350654371446909,1,3,1089),(332467,16,25869625885638481,1,3,2082),(332477,16,288559655848200671,1,3,1089),(332489,16,59362019878068491,1,3,3105),(332509,16,366603718378491007,1,3,1122),(332513,16,542229822009188099,1,3,1121),(332567,16,113551075455764309,1,3,2081),(332569,16,673044228890924059,1,2,130),(332573,16,521999286142761407,1,3,1089),(332617,16,584968466103175051,1,3,2082),(332623,16,348680193806373229,1,3,1122),(332687,16,152008311621992621,1,3,2081),(332699,16,265245644996305049,1,3,1058),(332729,16,291582711333571643,1,3,1089),(332743,16,339908001970210117,1,3,1090),(332749,16,441393838296033583,1,3,1092),(332803,16,142464238248602593,1,3,2083),(332873,16,82383185502524555,1,3,1089),(332887,16,603344922395633557,1,2,130),(332903,16,26681499723005285,1,3,3105),(332933,16,314559621593319431,1,3,1185),(332947,16,219899381503797937,1,3,2145),(332987,16,43877238645206585,1,3,1089),(332989,16,124164487342978015,1,3,2083),(332993,16,15161328612389219,1,3,1058)]
def pmScanW311009_24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(333023,16,672797950038864317,1,2,65),(333029,16,337187519505947111,1,3,1058),(333049,16,484112292213228667,1,2,98),(333097,15,3690886207575019,1,3,1091),(333107,15,216764157968266193,1,3,1089),(333139,15,622085649195178609,1,2,97),(333197,15,188871741440065007,1,3,1185),(333209,15,653074831734408347,1,2,33),(333227,15,639584599900003817,1,2,34),(333233,15,130037129701880723,1,3,1062),(333253,15,142968165842556487,1,3,3106),(333269,15,106839565800700823,1,3,1089),(333283,15,481458137836815169,1,3,2145),(333287,15,497220521593962725,1,3,1058),(333323,15,276997261916003273,1,3,1059),(333337,15,486870845603289883,1,3,2082),(333349,15,357699927877728295,1,3,2113),(333367,15,654896494469354485,1,2,66),(333419,15,698222663713751465,1,2,65),(333427,15,306923817783426577,1,3,1154),(333433,15,323021377545676795,1,3,1095),(333449,15,241566691108327883,1,3,1089),(333457,15,415791026579983603,1,3,1090),(333479,15,122592910310658725,1,3,2081),(333493,15,254032748589282295,1,3,1091),(333497,15,638843855692665659,1,2,33),(333503,15,545837476362943517,1,2,34),(333517,15,48457312876931119,1,3,2113),(333533,15,169699653962014847,1,3,3105),(333539,15,489046473687423041,1,2,65),(333563,15,410675129417515385,1,3,1059),(333589,15,286441005674758615,1,3,2084),(333623,15,647152458098884853,1,2,35),(333647,15,9570477914121581,1,3,1089),(333673,15,517114962382168363,1,3,1091),(333679,15,654002501719279885,1,2,35),(333713,15,499577117613820403,1,3,2081),(333737,15,693165688909821035,1,2,33),(333757,15,653335443873551071,1,2,66),(333769,15,559166772657906187,1,2,34),(333779,15,25844121967595249,1,3,2081),(333787,15,90043723018505689,1,3,2113),(333793,15,120400569563361283,1,3,1092),(333857,15,387273944803002179,1,3,1089),(333923,15,351681024676579265,1,3,1059),(333959,15,629289106392595205,1,2,33),(333973,15,609696665070299479,1,2,97),(333989,15,190864242160260263,1,3,1063),(333997,15,532525867795270543,1,2,65)]
def pmScanW311009_25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(334043,15,344562316761412313,1,2,65),(334049,15,1185018465539,1,3,1153),(334057,15,172265853965710507,1,3,2082),(334093,15,268296416969099119,1,3,1122),(334099,15,544382148771080497,1,2,130),(334127,15,688033382365660109,1,2,36),(334133,15,441002805508276343,1,2,33),(334157,15,477991965249756335,1,2,65),(334177,15,39405104999979907,1,3,2145),(334183,15,443435580892364389,1,2,97),(334189,15,364512449323580239,1,2,193),(334199,15,322780202141572661,1,3,1089),(334247,15,666464288964524453,1,2,34),(334289,15,694184414624670515,1,2,36),(334297,15,291036676580627419,1,3,2084),(334319,15,608644652803637645,1,2,33),(334379,15,502182121486939241,1,2,34),(334387,15,607461989476318417,1,2,34),(334393,15,116891525250207931,1,3,2082),(334403,15,141094555161298721,1,3,1058),(334423,14,352847046685054357,1,3,1090),(334427,14,107167342610238041,1,3,1058),(334429,14,127247618304375295,1,3,1091),(334487,14,396480177316948181,1,3,1089),(334493,14,552909960759945023,1,2,33),(334507,14,313879787782715113,1,3,2113),(334513,14,355805839079793811,1,2,129),(334547,14,484626479966555633,1,2,65),(334549,14,257242822582785175,1,3,2083),(334603,14,117411370456118473,1,3,2083),(334619,14,342945227008529945,1,3,2081),(334637,14,135648483906068495,1,3,1058),(334667,14,46882044565767689,1,3,1059),(334693,14,401607213380455015,1,2,65),(334717,14,80921498298747295,1,3,1090),(334753,14,136024198514732227,1,3,6209),(334759,14,184106737094349733,1,3,3137),(334787,14,390477574557562529,1,2,33),(334793,14,326120742531798539,1,3,1058),(334843,14,151861430024944249,1,3,1122),(334877,14,540049114214880959,1,2,33),(334889,14,477014522227519211,1,2,33),(334897,14,85587093569888275,1,3,3137),(334963,14,376359063301618705,1,3,4132),(334973,14,421460274808913567,1,2,33),(334987,14,10212729562537033,1,3,2082)]
def pmScanW311009_26 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(335009,14,538107711368268227,1,2,33),(335029,14,414052326353457655,1,2,67),(335033,14,486947099581227323,1,2,33),(335047,14,176825674557545029,1,3,2085),(335057,14,105977606259186227,1,3,2081),(335089,14,487392999195635155,1,2,37),(335107,14,248576378596083937,1,3,1122),(335113,14,306378902989522507,1,3,3106),(335117,14,330013828116962159,1,2,37),(335123,14,275182943700557105,1,2,65),(335149,14,686393412644096527,1,2,129),(335173,14,91242620776188871,1,3,2145),(335207,14,641967592915333733,1,2,34),(335213,14,532861238797684559,1,2,34),(335249,14,275083328060553203,1,2,35),(335299,14,405211325258719393,1,2,65),(335323,14,344304662934498265,1,2,36),(335347,14,113606579584162705,1,3,1090),(335383,14,305312166846715477,1,2,34),(335417,14,286564429559170235,1,2,65),(335429,14,684942158373793991,1,2,65),(335449,14,703881003803401819,1,2,34),(335453,14,489172418583154175,1,2,33),(335459,14,72277365687199169,1,3,2081),(335473,14,19007409493289299,1,3,1122),(335477,14,560762026399083191,1,2,65),(335507,14,486214749140237489,1,2,65),(335519,14,14888923105139837,1,3,1058),(335527,14,635617405399145125,1,2,66),(335557,14,645201145958654791,1,2,65),(335579,14,361473471679025369,1,2,161),(335633,14,180720338459448179,1,2,33),(335653,14,506086263433135399,1,2,34),(335663,14,621744988688904653,1,2,33),(335669,14,184249322115079799,1,3,2081),(335689,14,610294540602090379,1,2,130),(335719,14,212369725145517157,1,3,1154),(335729,14,539591256154744403,1,2,65),(335743,14,534842972012296669,1,2,97),(335747,14,151753917715885409,1,2,37),(335807,14,599708918346015005,1,2,33),(335809,14,690157120310751331,1,2,66),(335843,14,381438101654377793,1,2,37),(335857,14,122664745305007315,1,2,34),(335879,14,500880944868060293,1,2,65),(335893,14,541428641374105303,1,2,65),(335897,14,39119046122528027,1,3,1058),(335953,13,106213928406429619,1,3,2209),(335957,13,131186478742573079,1,3,1060),(335999,13,275762258182264541,1,2,65)]
def pmScanW311009_27 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(336059,13,464641451394607673,1,2,65),(336079,13,347805375827200237,1,2,34),(336103,13,485846592966012901,1,2,98),(336143,13,322050986637891629,1,2,129),(336157,13,228874312572592063,1,3,2113),(336163,13,294212041190881153,1,2,67),(336199,13,462500175594890437,1,2,97),(336223,13,71798629714959421,1,3,2177),(336227,13,655098293789762753,1,2,34),(336247,13,283833245414925877,1,2,193),(336263,13,339576291212587013,1,2,33),(336307,13,550658496728619601,1,2,65),(336317,13,606627256513045727,1,2,33),(336353,13,2650081830654467,1,3,3105),(336373,13,339693323474943031,1,2,34),(336397,13,277818782311367791,1,2,65),(336403,13,81694292348806705,1,3,3107),(336419,13,58840569617239169,1,3,2081),(336437,13,247666399331069303,1,2,65),(336499,13,294408276258601489,1,2,97),(336503,13,588221236306883381,1,2,34),(336527,13,345184633460528045,1,2,34),(336529,13,466100284929550579,1,2,194),(336563,13,428217225789443921,1,2,34),(336577,13,327068338521884515,1,2,66),(336587,13,538106717594905481,1,2,34),(336593,13,250917012135544883,1,2,33),(336599,13,135048183503258645,1,3,1089),(336613,13,237671591211474919,1,2,161),(336643,13,110630983892551393,1,3,2083),(336649,13,461248228164047947,1,2,34),(336653,13,166446913885641071,1,2,33),(336667,13,662994136167980569,1,2,67),(336683,13,666762552787837289,1,2,34),(336689,13,151429603912960787,1,2,34),(336703,13,586072884768204445,1,2,35),(336727,13,365937127403219605,1,2,66),(336767,13,442436458775113181,1,2,65),(336769,13,621091102214462755,1,2,69),(336773,13,133907791198204679,1,2,97),(336793,13,172336399281126043,1,2,65),(336803,13,451060270693497857,1,2,33),(336823,13,270508491794170741,1,2,97),(336829,13,126401403159498463,1,2,67),(336857,13,224564809193854427,1,2,33),(336863,13,228285560032240829,1,2,129),(336887,13,217412215722608309,1,2,65),(336899,13,628279520568892385,1,2,65),(336929,13,83784751640781635,1,2,65),(336977,13,70013244140889011,1,2,65),(336983,13,603833651622000533,1,2,33),(336989,13,248372179843550207,1,2,97)]
def pmScanW311009_28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(337013,13,305407978265200823,1,2,33),(337039,13,100431498772483501,1,2,66),(337049,13,341963074600118171,1,2,65),(337069,13,524332372958840719,1,2,98),(337097,13,314622829030460171,1,2,65),(337153,13,282992639634106531,1,2,129),(337189,13,79069516515648295,1,2,65),(337213,13,644739270625582687,1,2,65),(337217,13,277702732980465635,1,2,33),(337223,13,135955618364627141,1,2,129),(337277,13,167439953934031775,1,2,65),(337279,13,41907618702403549,1,2,98),(337283,13,527150419657861985,1,2,33),(337313,13,181587201502547651,1,2,97),(337327,13,643177569070734925,1,2,34),(337339,13,295800551896982329,1,2,98),(337343,13,279291182201024285,1,2,65),(337349,13,193874942660863559,1,2,34),(337369,13,638997189059833819,1,2,130),(337397,13,297327483241910327,1,2,97),(337427,13,405453491248732721,1,2,33),(337453,13,52738087450658575,1,2,65),(337487,13,685378059235563629,1,2,33),(337489,13,484627856521600435,1,2,65),(337517,13,138065057000344655,1,2,33),(337529,13,425935926011164667,1,2,34),(337537,13,73052781312816163,1,2,34),(337543,13,449579353953390853,1,2,67),(337607,13,322870729627974725,1,2,65),(337609,13,406339721016927499,1,2,97),(337627,12,374279172428372185,1,2,34),(337633,12,204451833069003523,1,2,65),(337669,12,532700799907468423,1,2,67),(337697,12,21497137486297667,1,3,2081),(337759,12,7404046451501629,1,3,1154),(337817,12,476787615791328923,1,2,65),(337837,12,703339988162872975,1,1,2),(337853,12,606080600501314271,1,2,97),(337859,12,544096411617489569,1,2,97),(337867,12,100227779948168329,1,2,65),(337873,12,583823319155423539,1,2,98),(337903,12,232074907885254541,1,2,34),(337907,12,661993913992301969,1,2,65),(337949,12,264816834252624575,1,2,65),(337957,12,68280257074811431,1,3,1090),(337969,12,641950445830487059,1,2,34),(337973,12,591453645829786487,1,2,65),(337999,12,83068056122454637,1,3,1122)]
def pmScanW311009_29 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(338027,12,397195011316579241,1,2,33),(338119,12,633694900692940357,1,2,97),(338137,12,384048692976973531,1,2,34),(338153,12,168485724908881067,1,2,65),(338159,12,136896182757979277,1,2,34),(338167,12,611069311879923637,1,2,98),(338183,12,421435559624442245,1,2,38),(338197,12,109543859837819863,1,2,65),(338203,12,102381156037917721,1,2,34),(338207,12,68882060159184125,1,2,34),(338237,12,707859298747789919,1,1,3),(338263,12,568949115673991317,1,2,65),(338267,12,228877084916618585,1,2,65),(338279,12,87084451461164645,1,2,33),(338287,12,430759617191793421,1,2,65),(338293,12,443811121484833207,1,2,65),(338309,12,355280282605621511,1,2,34),(338323,12,38663105016759217,1,2,34),(338347,12,236356658619744745,1,2,65),(338369,12,363098327852569187,1,2,97),(338383,12,121459543846579693,1,2,67),(338389,12,51614951167958935,1,2,67),(338407,12,34115733441119461,1,2,65),(338413,12,238061001215309263,1,2,65),(338449,12,637110341593625203,1,2,35),(338473,12,55830155890369771,1,2,34),(338497,12,364652141609418979,1,2,65),(338543,12,178389602178912269,1,2,33),(338567,12,254261686036948229,1,2,65),(338573,12,9417486661056239,1,2,34),(338579,12,666022674269812913,1,1,1),(338609,12,445552591132439699,1,2,97),(338659,12,362495139983400001,1,2,34),(338669,12,536991681126206159,1,2,97),(338683,12,136135670579053945,1,2,69),(338687,12,333003627772766045,1,2,34),(338707,12,383499095593747249,1,2,65),(338747,12,680690676484419257,1,1,1),(338753,12,547859813185609187,1,2,34),(338777,12,567509095766337371,1,1,1),(338803,12,480760556432357137,1,2,66),(338839,12,54898097939088853,1,2,67),(338867,12,584458073514110033,1,2,34),(338893,12,105367621172125999,1,2,98),(338909,12,296645498620017023,1,2,33),(338959,12,22974772736694061,1,2,66),(338993,12,406533844571729939,1,2,34),(338999,12,536847637817938421,1,1,1)]
def pmScanW311009_30 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(339023,12,69633427998221933,1,2,35),(339049,12,414230849479782955,1,2,69),(339103,12,687088904508273277,1,1,1),(339107,12,515772591844227329,1,2,35),(339127,12,440448869966264437,1,2,34),(339139,12,700790508218563489,1,1,2),(339173,12,496127402052112871,1,2,34),(339187,12,697483068517750417,1,1,2),(339223,12,220046622654667093,1,2,68),(339239,12,193304529604265765,1,2,65),(339247,12,443292126675675085,1,2,66),(339257,12,11532541641844667,1,2,33),(339289,12,553655671363469659,1,1,1),(339307,12,657598006498366633,1,1,2),(339323,12,574780118063104505,1,1,1),(339373,12,27523056335651983,1,2,68),(339413,12,294785740250952599,1,2,129),(339433,12,655379637072676267,1,1,1),(339467,12,141274287301112777,1,2,33),(339517,12,20960346872281951,1,2,34),(339527,12,445469543556083141,1,2,33),(339539,12,397902555684038513,1,2,35),(339583,11,343809700187147485,1,2,67),(339589,11,584426516927236615,1,1,3),(339617,11,112663864207414211,1,2,33),(339637,11,128248977097747447,1,2,98),(339649,11,517019346181956451,1,2,66),(339653,11,202863920131044167,1,2,34),(339659,11,637563989714470793,1,2,33),(339673,11,145372270066336987,1,2,34),(339679,11,129505962571105213,1,2,65),(339707,11,634504900960426361,1,1,2),(339727,11,520970110030417453,1,2,34),(339749,11,458551846197499175,1,2,65),(339769,11,500955313689018811,1,2,34),(339799,11,602473818817422997,1,2,34),(339817,11,694562072954132779,1,1,1),(339827,11,129400131914386193,1,2,34),(339839,11,401332681700993501,1,2,34),(339863,11,276338505755736533,1,2,33),(339887,11,266015688280989773,1,2,33),(339943,11,271664067743593189,1,2,98),(339959,11,327646599967294133,1,2,33)]
def pmScanW311009_31 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(340007,11,541570451978022437,1,2,97),(340027,11,178339857237534649,1,2,69),(340037,11,490775981588892359,1,2,33),(340049,11,550093296607362995,1,2,33),(340057,11,34782024488159323,1,2,34),(340063,11,548784615175008061,1,1,1),(340073,11,518016481716528683,1,2,33),(340079,11,275609919077965325,1,2,65),(340127,11,582095369470920317,1,1,2),(340129,11,317993860896869827,1,2,34),(340169,11,571801508347832075,1,1,3),(340183,11,473244925684152853,1,2,37),(340237,11,66804115190988655,1,2,66),(340267,11,111722244851222377,1,2,97),(340283,11,494706783952604345,1,1,1),(340297,11,394019233315589515,1,2,34),(340337,11,416044975670980691,1,2,34),(340339,11,108783630545696017,1,2,97),(340387,11,540071866650911233,1,1,2),(340393,11,581915954554685035,1,1,3),(340409,11,476444022951449147,1,1,1),(340429,11,213928532238458671,1,2,65),(340447,11,330664045358201533,1,2,65),(340477,11,312533498995536415,1,2,65),(340519,11,701793122518026277,1,1,2),(340559,11,222091528056018029,1,2,33),(340573,11,393540677152027135,1,2,35),(340577,11,696094590087377027,1,1,1),(340583,11,667768846747878245,1,1,3),(340619,11,678099527610116681,1,1,1),(340633,11,501446257376927131,1,1,1),(340643,11,224331323872605953,1,2,65),(340657,11,708157778102852755,1,1,1),(340687,11,426866890230223597,1,2,161),(340693,11,559081483205250199,1,1,1),(340709,11,102440858679226343,1,2,35),(340723,11,436192940545717393,1,2,67),(340757,11,666240158521970135,1,1,1),(340777,11,340772628039637483,1,2,65),(340787,11,24460544897608145,1,2,65),(340793,11,402036496332518843,1,2,35),(340819,11,188725797357203569,1,2,97),(340849,11,516326307874892371,1,1,1),(340877,11,16449185218524143,1,2,65),(340889,11,524360284518173339,1,1,2),(340897,11,711341616423937219,1,1,4),(340903,11,205268974900308901,1,2,34),(340909,11,432743804304360079,1,2,130),(340913,11,431225406868461971,1,1,1),(340927,11,542525935664555293,1,1,1),(340933,11,30372635278748743,1,2,69),(340937,11,333454593883098635,1,2,65),(340939,11,683163598054400137,1,1,1),(340979,11,576970828240865681,1,1,2)]
def pmScanW311009_32 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(341017,11,315566235701305627,1,2,34),(341057,11,635479219819356899,1,1,1),(341059,11,185016987501472033,1,2,65),(341063,11,141205086802213829,1,2,129),(341087,11,509016370897175357,1,1,1),(341123,11,132018891644135009,1,2,33),(341179,11,217676038915436089,1,2,97),(341203,11,138783703252062193,1,2,67),(341219,11,51403779354570305,1,2,33),(341227,11,239087351858952745,1,2,65),(341233,11,174738040990279123,1,2,41),(341269,11,249877409217877975,1,2,65),(341273,11,234994385957195291,1,2,97),(341287,11,486316175615807269,1,1,3),(341303,11,82221712473908981,1,2,97),(341323,11,617237454604085257,1,1,1),(341333,11,224307661349058839,1,2,225),(341339,11,207100113786220889,1,2,129),(341347,11,97585277452363969,1,2,71),(341357,11,202430256702359375,1,2,65),(341423,11,384209046363827789,1,1,1),(341443,11,264147791764699297,1,2,65),(341459,11,18287769785992433,1,2,65),(341477,11,266111350584499943,1,2,33),(341507,11,685692302236079585,1,1,1),(341543,11,461218516043938853,1,1,1),(341557,11,154885256831832439,1,2,67),(341569,11,256516202932296931,1,2,65),(341597,11,559568083957679615,1,1,2),(341603,11,288045639108246977,1,1,1),(341617,11,491764701961216339,1,1,1),(341623,11,200013705265329973,1,2,35),(341647,11,401375506632751021,1,1,2),(341687,11,672581926435928693,1,1,1),(341729,11,167014484589228803,1,2,65),(341743,11,231211307001424525,1,2,67),(341749,11,676235239215015223,1,1,4),(341773,11,457271815663205743,1,1,3),(341777,11,121418919221463923,1,2,34),(341813,11,45483703874213495,1,2,65),(341827,10,251406895160854561,1,2,65),(341863,10,607264193905108069,1,1,2),(341879,10,330780750123131957,1,2,33),(341927,10,343535251326787493,1,2,34),(341947,10,640146474556308793,1,1,2),(341953,10,1781427421898851,1,2,129),(341959,10,564734614991345989,1,1,2),(341963,10,595906586657903753,1,1,4),(341983,10,664315928413751485,1,1,3)]
def pmScanW311009_33 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(342037,10,429855368312055511,1,2,34),(342047,10,53904438577332221,1,2,34),(342059,10,253522099639487081,1,2,33),(342073,10,286238548679923387,1,2,34),(342107,10,567767879759831129,1,1,1),(342143,10,129755741998370525,1,2,33),(342179,10,694307000891643137,1,1,1),(342187,10,28841324323196137,1,2,97),(342197,10,643897312508943863,1,1,1),(342233,10,246198684160509659,1,2,34),(342239,10,612783122246002109,1,1,1),(342257,10,297425520179485139,1,2,33),(342283,10,451399536561957577,1,2,65),(342299,10,273302697103387673,1,2,33),(342319,10,560475820161909709,1,1,2),(342337,10,607938851858936803,1,1,2),(342347,10,425537141633260553,1,1,1),(342359,10,338689151313733781,1,2,33),(342373,10,107148918770393191,1,2,193),(342379,10,546218553168113833,1,1,3),(342389,10,471165448133423543,1,1,3),(342449,10,385232681359411091,1,2,33),(342467,10,381909929189207201,1,1,2),(342527,10,170162459124775517,1,2,97),(342569,10,511648269646001387,1,1,1),(342593,10,497731910679711971,1,1,2),(342599,10,31130165653416389,1,2,97),(342607,10,569284977451269229,1,1,3),(342647,10,152024915481742133,1,2,34),(342653,10,131591816188114079,1,2,97),(342659,10,70994828809102433,1,2,35),(342673,10,438058229065572595,1,1,3),(342697,10,371184848317037419,1,1,4),(342733,10,393842751551937583,1,1,4),(342757,10,461092991764207591,1,1,2),(342799,10,482217782924503597,1,1,1),(342803,10,550076953871233841,1,1,2),(342863,10,205663653060262253,1,2,65),(342869,10,598509840092501783,1,1,1),(342899,10,670253822245783313,1,1,1),(342929,10,136686459543657971,1,2,34),(342949,10,518899145101403047,1,1,2),(342989,10,297091384736706863,1,1,1)]
def pmScanW311009_34 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(343019,10,486626628267244841,1,1,2),(343037,10,9773545780495391,1,2,65),(343073,10,575712669407599427,1,1,1),(343087,10,172148190399380173,1,2,66),(343153,10,245786426424053587,1,1,1),(343163,10,49911698761100537,1,2,65),(343177,10,17794283997757387,1,2,98),(343193,10,117631083498299291,1,2,97),(343199,10,213305408623477373,1,2,65),(343219,10,97097703667691857,1,2,34),(343237,10,213934688356071751,1,2,65),(343243,10,622511907359853961,1,1,2),(343289,10,392041576723844219,1,1,2),(343303,10,122636313921078661,1,2,98),(343307,10,425677401703825097,1,1,2),(343313,10,333933196743702899,1,1,1),(343327,10,31373846948180221,1,2,65),(343333,10,179238653593656103,1,2,65),(343373,10,131499980459561135,1,2,65),(343423,10,548431537623662557,1,1,2),(343433,10,101553018218892491,1,2,129),(343489,10,450405661294859875,1,1,1),(343517,10,624330323210531711,1,1,2),(343529,10,677958302318237099,1,1,1),(343543,10,689426361554122933,1,1,3),(343559,10,69687536991654533,1,2,33),(343579,10,431712036929611033,1,1,4),(343627,10,128488339076281609,1,2,67),(343639,10,407811861522639253,1,1,3),(343649,10,649420070834801795,1,1,1),(343667,10,24623046009964049,1,2,65),(343709,10,116407964534872895,1,2,35),(343727,10,411505716029018957,1,1,1),(343769,10,420085807902872795,1,1,1),(343787,10,643346913237494825,1,1,1),(343817,10,406583989307801675,1,1,1),(343823,10,20398366354308653,1,2,33),(343829,10,26219796126206423,1,2,35),(343913,10,502987021195880747,1,1,2),(343933,10,619837827865329055,1,1,1),(343943,10,470821573277898245,1,1,1),(343963,10,240547728344956057,1,1,2),(343997,10,163308024409660127,1,1,1)]
def pmScanW311009_35 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(344017,10,660295560795255091,1,1,2),(344039,10,421652475486495461,1,1,1),(344053,10,333933734165156407,1,1,2),(344083,10,316576482205596721,1,1,2),(344117,10,696459894688973687,1,1,1),(344153,10,627977179124193371,1,1,1),(344167,10,673706926563998053,1,1,2),(344173,10,99207785322229327,1,2,66),(344189,10,254755203870339743,1,1,3),(344207,10,184938651305621933,1,1,1),(344209,10,151926208763154163,1,2,35),(344213,10,480505125937131863,1,1,3),(344237,10,228612663041790863,1,1,1),(344243,10,297055014258672977,1,1,1),(344257,10,510870652910153059,1,1,3),(344263,10,417580351615069765,1,1,3),(344269,10,334389854496725551,1,1,2),(344273,10,458773784208485939,1,1,2),(344293,10,612582620948198887,1,1,2),(344327,10,656994978516253061,1,1,1),(344347,10,90714406197728281,1,2,66),(344353,10,287814772805200963,1,1,1),(344363,10,56267432689121129,1,2,34),(344417,10,546209556577444739,1,1,1),(344423,10,71263196578850405,1,2,35),(344453,10,389374961194617095,1,1,1),(344479,9,614462270208512893,1,1,1),(344483,9,86297326122144257,1,2,65),(344497,9,474958732178124691,1,1,2),(344543,9,585232515101706941,1,1,1),(344567,9,102715168740994229,1,2,36),(344587,9,564706937240704969,1,1,3),(344599,9,513034422863915605,1,1,4),(344629,9,450697724951858551,1,1,2),(344683,9,633673142857457065,1,1,3),(344719,9,421273811235247021,1,1,2),(344749,9,357710321897504143,1,1,4),(344753,9,327887135468285075,1,1,1),(344759,9,591614451365017205,1,1,1),(344797,9,258889449767550079,1,2,35),(344819,9,78555622419309713,1,2,35),(344843,9,506431674429578441,1,1,1),(344857,9,119452956431156251,1,2,34),(344873,9,218907602919549419,1,2,97),(344887,9,622894170282908917,1,1,2),(344893,9,163149888447976543,1,2,67),(344909,9,529380800396807855,1,1,1),(344917,9,243303077536874263,1,2,66),(344957,9,193076738771931551,1,2,65),(344959,9,359229991148391901,1,1,1),(344963,9,462828517318041953,1,1,1),(344969,9,459486710215187147,1,1,1),(344987,9,579391354591539353,1,1,1)]
def pmScanW311009_36 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(345019,9,264028823730616633,1,1,1),(345047,9,43104952944947477,1,2,34),(345067,9,661739834957587753,1,1,2),(345089,9,609199225669495715,1,1,1),(345109,9,287655704734409431,1,1,1),(345133,9,520785608293481743,1,1,1),(345139,9,64575802236473041,1,2,34),(345193,9,460778743305300523,1,1,1),(345229,9,382733451436120303,1,1,1),(345259,9,643950643773606121,1,1,1),(345263,9,508901555927392589,1,1,2),(345307,9,405126928004550361,1,1,1),(345329,9,270919051981157843,1,1,3),(345379,9,470569532981562241,1,1,2),(345413,9,54563177063306183,1,2,35),(345463,9,148628806519290421,1,1,2),(345473,9,633882597317441315,1,1,1),(345487,9,290698466150861485,1,1,2),(345517,9,366567097595804815,1,1,2),(345533,9,531097324533815519,1,1,2),(345547,9,151568609584085641,1,2,65),(345599,9,284583310322980445,1,1,1),(345607,9,199333289662978693,1,1,2),(345637,9,450745024900802599,1,1,3),(345643,9,434604593945669737,1,1,2),(345659,9,313445659764897209,1,1,1),(345673,9,658674585157885579,1,1,2),(345679,9,149222506663557229,1,2,97),(345707,9,269902779324666281,1,1,1),(345727,9,523340694823396573,1,1,2),(345733,9,50144951773708807,1,2,34),(345739,9,585815110314339913,1,1,3),(345749,9,147463977220853591,1,1,2),(345757,9,570132950819898175,1,1,2),(345769,9,455302052826863467,1,1,2),(345817,9,84009488317398235,1,2,66),(345823,9,569858510565850045,1,1,1),(345853,9,466255610636520223,1,1,3),(345869,9,437566135529590127,1,1,1),(345887,9,349878520810631933,1,1,1),(345889,9,21534303035890243,1,2,35),(345907,9,169957280948104657,1,1,2),(345923,9,419477317618939937,1,1,1),(345937,9,585919910692879027,1,1,2),(345953,9,28790126070370691,1,2,97),(345979,9,124494433999225849,1,2,97)]
def pmScanW311009_37 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(346013,9,364506578420774975,1,1,1),(346043,9,384875911877733689,1,1,2),(346079,9,705036114807314621,1,1,1),(346097,9,433666578778614995,1,1,2),(346117,9,698819395236796807,1,1,2),(346133,9,513719036690118359,1,1,1),(346139,9,449828524815005465,1,1,1),(346147,9,689221802421512833,1,1,2),(346169,9,349556359061169851,1,1,1),(346187,9,550045848935982857,1,1,1),(346217,9,228983594754809387,1,1,2),(346223,9,248561784012920333,1,1,1),(346259,9,267050464054742705,1,1,1),(346303,9,31922688112764445,1,2,65),(346309,9,515396564776465735,1,1,1),(346337,9,579435727574416643,1,1,2),(346349,9,61576558564278479,1,2,33),(346369,9,216126078256020643,1,1,1),(346373,9,87950328116493959,1,1,1),(346393,9,19441207897887259,1,2,98),(346397,9,71334075629627327,1,1,1),(346399,9,4115115209911549,1,2,98),(346429,9,306377639500517983,1,1,3),(346433,9,494882023636452323,1,1,1),(346439,9,612495076150201541,1,1,1),(346447,9,282230978993729389,1,1,1),(346453,9,436366290597256471,1,1,2),(346547,9,439986880870711889,1,1,1),(346553,9,241387997891971643,1,1,3),(346559,9,252985598026875677,1,1,1),(346589,9,305913333599547263,1,1,3),(346607,9,237522733493088653,1,1,1),(346639,9,685894646529555757,1,1,2),(346649,9,450175626429480731,1,1,1),(346657,9,566502883554554179,1,1,4),(346667,9,505977520857801833,1,1,2),(346699,9,617584826117198089,1,1,2),(346763,9,438865117781172809,1,1,1),(346793,9,112464802561887083,1,1,1),(346849,9,288556251362981635,1,1,1),(346867,9,116127248042265745,1,1,1),(346873,9,79543289740722811,1,1,1),(346877,9,238159909939355423,1,1,1),(346903,9,164259638291218261,1,1,1),(346933,9,134784879099181687,1,1,1),(346939,9,548247510237367993,1,1,1),(346943,9,99810805015719581,1,1,2)]
def pmScanW311009_38 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(347003,9,269508356582037497,1,1,1),(347057,9,140962071070462355,1,1,1),(347059,9,40323668422675537,1,1,2),(347063,9,169842608785591157,1,1,2),(347069,9,127743314455025375,1,1,1),(347099,9,135147746365551065,1,1,1),(347129,9,139058872868990843,1,1,3),(347143,9,396082381095438469,1,1,2),(347167,9,123429203890004989,1,1,1),(347177,9,434612108720824043,1,1,2),(347183,9,635270056471046861,1,1,2),(347197,9,598381304952205663,1,1,1),(347227,9,48134144432546905,1,1,2),(347233,9,722616603330257539,1,1,2),(347239,9,311414578613515621,1,1,1),(347287,9,114902671260717781,1,1,2),(347297,9,489798892490881475,1,1,1),(347317,9,404055074050359799,1,1,3),(347329,9,192878868335954275,1,1,3),(347359,9,205262847234804157,1,1,2),(347437,9,338281372972415503,1,1,2),(347443,9,390437501574589393,1,1,6),(347489,9,488926510328725379,1,1,1),(347513,9,555803615466951419,1,1,2),(347519,9,724477199577935837,1,1,2),(347533,9,543571453453260271,1,1,2),(347539,9,33455060628150193,1,1,3),(347563,9,463813188106753513,1,1,4),(347587,9,56228986710118561,1,1,2),(347609,9,254975132622944219,1,1,2),(347629,9,108150699089160655,1,1,3),(347707,8,49186338210233785,1,2,34),(347717,8,507885552585416903,1,1,1),(347729,8,580370026930316723,1,1,1),(347759,8,121858280125588493,1,2,35),(347773,8,89983186658449567,1,2,34),(347779,8,186517372690237537,1,1,2),(347813,8,535177382496674471,1,1,1),(347849,8,346941872838438155,1,1,3),(347899,8,7047793855601017,1,2,130),(347933,8,220812951063127487,1,1,2),(347959,8,718268998917847285,1,1,3),(347969,8,37023639094882787,1,1,1),(347983,8,138481719717469549,1,1,2),(347987,8,617656068684831857,1,1,2),(347989,8,669426637632322327,1,1,1),(347993,8,351989793942109019,1,1,2)]
def pmScanW311009_39 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(348017,8,590715274239088211,1,1,1),(348043,8,194774658632473417,1,1,1),(348053,8,523992600423726167,1,1,2),(348077,8,211571331044642447,1,1,1),(348149,8,520801605707178551,1,1,1),(348163,8,452643395990460385,1,1,4),(348217,8,610437322376793787,1,1,1),(348239,8,550189717889571437,1,1,1),(348247,8,644487343679517589,1,1,1),(348253,8,75988293830813695,1,1,1),(348259,8,443098277976629185,1,1,3),(348269,8,668153733214125647,1,1,1),(348287,8,412051875646539485,1,1,1),(348323,8,394745032530742529,1,1,1),(348353,8,10269354184637795,1,2,33),(348367,8,359662708097628397,1,1,2),(348389,8,616284777486386663,1,1,3),(348407,8,573994740712853429,1,1,3),(348437,8,525465368059995095,1,1,1),(348443,8,164939819743249433,1,1,1),(348457,8,633026301725974507,1,1,1),(348463,8,361689619095927757,1,1,1),(348487,8,11524385747563717,1,1,1),(348527,8,719079706112211725,1,1,1),(348547,8,128114483837126497,1,1,2),(348553,8,491266297016176843,1,1,1),(348563,8,3146510726482865,1,1,1),(348583,8,48796241993257381,1,1,1),(348617,8,65613859085669387,1,1,1),(348637,8,603141321881294719,1,1,1),(348709,8,605901694404600871,1,1,2),(348739,8,386375612171165473,1,1,3),(348757,8,245441001278638615,1,1,2),(348779,8,725442355164712361,1,1,1),(348827,8,253765754182081433,1,1,2),(348833,8,195469176849770435,1,1,3),(348883,8,713817406980752881,1,1,2),(348889,8,625045361392408795,1,1,5),(348917,8,353894690338566455,1,1,2),(348919,8,370412088739850677,1,1,2),(348949,8,508771219886992855,1,1,1),(348989,8,577549633700521055,1,1,1)]
def pmScanW311009_40 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(349039,8,190257449807443213,1,1,3),(349043,8,366032512672349969,1,1,1),(349079,8,323919136308653525,1,1,1),(349093,8,35776908858497959,1,1,1),(349099,8,712963053107352553,1,0,0),(349109,8,643126732858615031,1,1,2),(349177,8,673674283538732923,1,0,0),(349183,8,49877551036828765,1,1,3),(349187,8,533031450944695265,1,1,1),(349199,8,280848135376551725,1,1,3),(349303,8,150570445810662709,1,1,1),(349313,8,554121510098299427,1,1,1),(349337,8,497367789341120411,1,1,2),(349369,8,362479999934396731,1,1,2),(349373,8,19638019853530079,1,1,1),(349379,8,246707301615453089,1,1,1),(349387,8,34642158349493641,1,1,2),(349397,8,333569761155348119,1,1,1),(349403,8,634431163459018457,1,0,0),(349409,8,341941867705637123,1,1,1),(349423,8,372930828806238349,1,1,2),(349477,8,84648721290072871,1,1,2),(349493,8,164641438461275255,1,1,1),(349499,8,607083893290746041,1,1,2),(349507,8,415587536559611425,1,1,2),(349519,8,230918152077355885,1,1,4),(349529,8,331485431346825563,1,1,3),(349579,8,486367068856506697,1,1,2),(349589,8,301372353419876951,1,1,1),(349603,8,715632844763297281,1,0,0),(349663,8,55989700215115453,1,1,3),(349667,8,205038607007613761,1,1,1),(349697,8,287661027299669411,1,1,2),(349709,8,272504424628422767,1,1,2),(349717,8,30197725352852695,1,1,1),(349729,8,267916396993203523,1,1,1),(349753,8,535493890826394811,1,1,1),(349759,8,465377314525801885,1,1,4),(349787,8,217781391127524953,1,1,2),(349793,8,257163656036533379,1,1,1),(349813,8,400635886872560311,1,1,1),(349829,8,657672477045543431,1,1,1),(349837,8,436841852267778799,1,1,3),(349849,8,473172377794834843,1,1,3),(349907,8,442642909564459505,1,1,2),(349913,8,644870748978154715,1,0,0),(349919,8,208220739526437821,1,1,2),(349927,8,242679248288624101,1,1,1),(349933,8,708644516796376783,1,0,0),(349939,8,199044011434125457,1,1,1),(349949,8,672180346666720031,1,1,1),(349963,8,354323453480575177,1,1,2),(349967,8,547883400230532653,1,1,1)]
def pmScanW311009_41 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(350003,8,408175969306656209,1,1,2),(350033,8,493504338939234995,1,1,1),(350039,8,5538229596901013,1,1,1),(350087,8,12586949546307077,1,1,2),(350089,8,308733407875243723,1,1,4),(350093,8,388338865963018223,1,1,1),(350107,8,30875666338960537,1,1,2),(350137,8,695008383952732219,1,0,0),(350159,8,182326936926618605,1,1,1),(350179,8,4550606940286273,1,1,3),(350213,8,407929755140270471,1,1,1),(350219,8,504202412757493193,1,1,1),(350237,8,472112305750737599,1,1,1),(350249,8,154688542703188715,1,1,4),(350257,8,381525023751908371,1,1,2),(350293,8,280606849143449623,1,1,3),(350347,8,636385612260083785,1,1,2),(350377,8,183055930826309995,1,1,1),(350423,8,212549356709192213,1,1,3),(350429,8,435088340361906815,1,1,3),(350437,8,245436882306395623,1,1,2),(350443,8,284138704510504489,1,1,2),(350447,8,564714209736320141,1,1,1),(350453,8,479817419269345079,1,1,2),(350459,8,497518404341525369,1,1,2),(350503,8,728366502349947685,1,0,0),(350549,8,686945148957633815,1,0,0),(350563,8,650858369937964225,1,0,0),(350587,8,140314050008645113,1,1,2),(350593,8,597108193215888163,1,1,1),(350629,8,158187147311774119,1,1,1),(350657,8,434692090859766371,1,1,1),(350663,8,74761949805327173,1,1,1),(350677,8,124074192171470743,1,1,2),(350699,8,292467815574860585,1,1,1),(350719,8,407227745788148317,1,1,1),(350737,8,80141494264521331,1,1,2),(350747,8,174253294956613913,1,1,1),(350767,8,296311090475753677,1,1,1),(350783,8,457866206809694621,1,1,1),(350789,8,13966619793218759,1,1,1),(350803,8,717762580539245425,1,0,0),(350809,8,43643102507788891,1,1,2),(350843,8,699582939598603001,1,0,0),(350887,8,2076856419550885,1,1,2),(350899,8,715257882146096977,1,0,0),(350947,8,731060647272885313,1,0,0),(350963,8,430615727775849617,1,1,1),(350989,8,491151382576558447,1,1,2)]
def pmScanW311009_42 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(351047,8,633150414826280645,1,0,0),(351053,8,490738011303659183,1,0,0),(351059,8,423820237481244785,1,1,1),(351077,8,478407814919899751,1,1,2),(351097,8,334156133494262011,1,1,2),(351133,8,465561108170742847,1,1,2),(351157,8,174069508389473527,1,1,2),(351179,8,524231358949607561,1,0,0),(351217,8,246986775048597715,1,1,1),(351223,8,219730152415821493,1,1,3),(351229,8,1875635827663903,1,1,4),(351257,8,291187418073229595,1,1,1),(351259,8,564171274341858073,1,0,0),(351269,8,519932063430841895,1,0,0),(351287,8,527322029518143989,1,1,3),(351293,8,698183443873317215,1,0,0),(351343,8,324118321240644109,1,1,2),(351347,8,330063615908428817,1,1,1),(351383,8,452955723696882389,1,1,1),(351397,8,497118046284769447,1,1,2),(351413,8,143808713069580791,1,1,1),(351437,8,229614404990658095,1,1,1),(351469,8,444254278653273295,1,1,1),(351479,8,128399625635056565,1,1,1),(351497,8,696976163001468491,1,0,0),(351503,8,140056684782986285,1,1,3),(351517,7,280109555205737407,1,1,2),(351529,7,190240100213668843,1,1,4),(351563,7,698907717073547273,1,0,0),(351587,7,607002685141086401,1,1,2),(351599,7,303760966562379533,1,1,1),(351643,7,729803059761582745,1,0,0),(351707,7,403427067135060953,1,1,1),(351727,7,270212258874160525,1,1,2),(351733,7,343315293433718839,1,1,1),(351749,7,641670170302678919,1,0,0),(351763,7,737838067618386481,1,0,0),(351773,7,268072363972608191,1,1,1),(351803,7,424018535245934009,1,1,2),(351829,7,259601821577954839,1,1,1),(351847,7,376885802078773093,1,1,2),(351859,7,701464423890060817,1,0,0),(351887,7,178090386147475373,1,1,1),(351913,7,121017202874683243,1,1,4),(351929,7,55448161810594619,1,1,1),(351959,7,415952572604788757,1,1,2)]
def pmScanW311009_43 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(352007,7,595731741807239045,1,0,0),(352043,7,629153711280434537,1,0,0),(352049,7,50295338012972819,1,1,2),(352057,7,338163368655958459,1,1,1),(352069,7,386515262355559879,1,1,2),(352097,7,365788966604982659,1,1,1),(352109,7,493128130124642639,1,1,2),(352123,7,154107267373300729,1,1,2),(352133,7,285525776541212423,1,1,1),(352193,7,376328385503916131,1,1,2),(352217,7,605077239551893979,1,1,1),(352229,7,668385379780063463,1,0,0),(352237,7,260128321782440911,1,1,2),(352249,7,31798939609330555,1,1,1),(352267,7,140441612049558985,1,1,2),(352273,7,370149700740599923,1,1,1),(352309,7,227245712693289847,1,1,1),(352327,7,636090547587520453,1,0,0),(352333,7,581952294385168303,1,1,1),(352349,7,612045259373574143,1,0,0),(352357,7,229582547348915047,1,1,2),(352369,7,53185039790564179,1,1,2),(352399,7,175686502654941613,1,1,3),(352403,7,475189598234330801,1,1,1),(352459,7,605345107545702793,1,1,3),(352483,7,394786260938091073,1,1,3),(352489,7,99070148296858795,1,1,1),(352523,7,266906541928452809,1,1,1),(352543,7,580054136585708797,1,0,0),(352579,7,222137588005345825,1,1,1),(352589,7,650932148209730735,1,0,0),(352607,7,98517872026762301,1,1,1),(352637,7,494153394883676063,1,1,1),(352739,7,615309204664508225,1,0,0),(352753,7,82721954667142867,1,1,2),(352757,7,690323467461458999,1,0,0),(352813,7,108747414378115855,1,1,1),(352817,7,210149777368780307,1,1,1),(352819,7,189243607638238417,1,1,1),(352837,7,396213979244774599,1,1,5),(352853,7,686094741079841303,1,0,0),(352867,7,615868427074918849,1,0,0),(352883,7,523655693622090257,1,1,1),(352909,7,532164881475161839,1,1,1),(352939,7,519630910190337769,1,1,1),(352949,7,519602139046719479,1,0,0),(352973,7,442667692726182959,1,1,1)]
def pmScanW311009_44 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(353047,7,739791941975627605,1,0,0),(353057,7,485413613017220675,1,1,1),(353069,7,478275452336359439,1,1,2),(353099,7,738232642530881033,1,0,0),(353117,7,660970668018276095,1,0,0),(353147,7,679300206557884409,1,0,0),(353149,7,125316577695756703,1,1,3),(353173,7,556196429320708183,1,1,3),(353237,7,11838633107964311,1,1,1),(353293,7,244958383806639727,1,1,1),(353317,7,86131397125520935,1,1,1),(353329,7,563803843553495059,1,0,0),(353359,7,593692100471840365,1,0,0),(353429,7,646663845090190679,1,0,0),(353443,7,489232273322234113,1,1,4),(353453,7,191045082368001935,1,1,1),(353489,7,628318811380826675,1,0,0),(353527,7,563301969732293557,1,0,0),(353567,7,144454045903624445,1,1,1),(353603,7,536594135151947297,1,0,0),(353629,7,646454336681623807,1,0,0),(353653,7,152064442518605239,1,1,2),(353657,7,568460072726776571,1,0,0),(353677,7,349274171312917999,1,1,3),(353687,7,616288924901210069,1,0,0),(353699,7,315993733526906369,1,1,1),(353737,7,517633104639186955,1,0,0),(353747,7,428094334618768625,1,1,1),(353777,7,277234982235312851,1,1,2),(353783,7,545316037919850677,1,0,0),(353797,7,207631873720512391,1,1,2),(353807,7,37755882959522093,1,1,1),(353813,7,316130796928257239,1,1,1),(353819,7,91555196449778969,1,1,1),(353833,7,208607131517399275,1,1,3),(353867,7,249956396667428105,1,1,1),(353897,7,451745269248664619,1,0,0),(353917,7,44643758823215263,1,1,1),(353929,7,28478341286306251,1,1,2),(353939,7,255866246110635185,1,1,1)]
def pmScanW311009_45 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(354007,7,309925279668631573,1,1,2),(354023,7,714747797872672229,1,0,0),(354037,7,591739364183758135,1,0,0),(354043,7,367304748535452025,1,1,6),(354073,7,664384794851792923,1,0,0),(354097,7,245988377084821267,1,1,2),(354139,7,113811240146660185,1,1,3),(354143,7,653574949363976765,1,0,0),(354149,7,514712666988004967,1,1,1),(354163,7,39325279870608145,1,1,6),(354169,7,148306890022888699,1,1,2),(354209,7,653529518918371523,1,0,0),(354247,7,584217419501070661,1,0,0),(354253,7,55944609286491439,1,1,2),(354259,7,301288752377790193,1,1,4),(354307,7,300626215659868129,1,1,3),(354317,7,651383226155336303,1,0,0),(354323,7,547749989515961393,1,0,0),(354329,7,342522681905579291,1,1,2),(354337,7,379158168465725251,1,1,1),(354353,7,250063952075324435,1,1,1),(354373,7,714486000288391879,1,0,0),(354377,7,422374322916333707,1,0,0),(354443,7,666925869660903497,1,0,0),(354463,7,473796919272275581,1,0,0),(354469,7,332164453942682791,1,1,2),(354479,7,608594648874890573,1,0,0),(354533,7,171576961610153447,1,1,1),(354539,7,121791891859693097,1,1,2),(354553,7,540353469845358715,1,0,0),(354587,7,497841252930559001,1,0,0),(354619,7,228429613345768633,1,1,4),(354643,7,495642463087206001,1,0,0),(354647,7,621452403794000021,1,0,0),(354667,7,113021767494254761,1,1,2),(354689,7,666855958940584739,1,0,0),(354703,7,492620199821270701,1,0,0),(354727,7,508838464903342501,1,0,0),(354737,7,463478686350047123,1,0,0),(354743,7,675897059767226741,1,0,0),(354763,7,114859088853397129,1,1,2),(354779,7,606529612997912537,1,0,0),(354799,7,102418490140397965,1,1,5),(354829,7,286450232695204975,1,1,1),(354833,7,199546504632382067,1,1,1),(354839,7,124616547734884949,1,1,1),(354847,7,271881936566405629,1,1,1),(354869,7,582645852586579319,1,0,0),(354877,7,51585722169894751,1,1,2),(354883,7,717848724293334817,1,0,0),(354953,7,168154768380351947,1,1,1),(354973,7,739076024901269311,1,0,0),(354983,7,106305940475238053,1,1,1),(354997,7,513908913614510071,1,0,0)]
def pmScanW311009_46 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(355007,7,355397637078810653,1,1,2),(355009,7,243067790177988451,1,1,2),(355037,7,717512926813226111,1,0,0),(355039,7,71040652586749885,1,1,3),(355049,7,603335368658083499,1,0,0),(355057,7,50488951599956947,1,1,2),(355063,7,529241080097128885,1,0,0),(355073,7,126849309841446563,1,1,6),(355087,7,541706604918340141,1,0,0),(355093,7,683306374008743383,1,0,0),(355099,7,172084800790881817,1,1,2),(355109,7,138379149459079463,1,1,3),(355193,7,721097227315796219,1,0,0),(355297,7,468380718739600387,1,0,0),(355339,7,315057589592697289,1,1,1),(355343,7,440736578289088301,1,0,0),(355379,7,178919660087465681,1,1,1),(355417,7,304163044513158235,1,1,1),(355427,7,715019883439385537,1,0,0),(355457,7,252034835296068131,1,1,2),(355463,7,193843618997346053,1,1,3),(355483,7,514623718894304665,1,0,0),(355499,7,233957501456560361,1,1,1),(355507,7,399725577636987217,1,0,0),(355513,7,268995287547031867,1,1,2),(355519,7,240339477873383965,1,1,1),(355529,7,593478219109036811,1,0,0),(355549,7,434040521411636863,1,0,0),(355609,7,91291009587111451,1,1,2),(355633,7,353060505497038099,1,1,1),(355669,7,694762543332954391,1,0,0),(355679,7,108232498175998013,1,1,1),(355697,7,515215323903409235,1,0,0),(355717,7,297560534863422727,1,1,2),(355723,7,416515296549663049,1,0,0),(355753,7,652382988723868267,1,0,0),(355763,7,326572977511044689,1,1,1),(355777,7,391943463074236003,1,0,0),(355799,7,14920668124836629,1,1,2),(355819,7,598056100410660649,1,0,0),(355847,7,87856426770760325,1,1,1),(355913,7,194259782219851403,1,1,1),(355933,7,472102210310790655,1,0,0),(355939,7,294798130309060033,1,1,5),(355967,7,46635815672638685,1,1,1),(355969,7,615603430348774435,1,0,0)]
def pmScanW311009_47 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(356023,7,360945170396476021,1,1,2),(356039,7,121764455435519045,1,1,3),(356093,7,126145165343888159,1,1,1),(356113,7,200766023419061107,1,1,2),(356123,7,396071504220281369,1,0,0),(356129,7,212547833389064771,1,1,2),(356137,7,19856458486228459,1,1,3),(356143,7,720254531051995597,1,0,0),(356173,7,567013033595644591,1,0,0),(356197,7,439717001010507367,1,0,0),(356219,7,415040921997757433,1,0,0),(356243,7,635904663466295729,1,0,0),(356263,7,155386113500493733,1,1,1),(356299,7,431341271953550473,1,0,0),(356327,7,36540952077554405,1,1,1),(356333,7,111012992634024911,1,1,1),(356387,6,265441937860768385,1,1,2),(356443,6,249788735840270425,1,1,3),(356449,6,310716765321213571,1,1,1),(356453,6,522324338327032679,1,0,0),(356467,6,305386795981021201,1,1,2),(356479,6,69061338425411293,1,1,3),(356509,6,481240551590163775,1,1,1),(356549,6,564561916704226631,1,0,0),(356563,6,399717731571555313,1,1,4),(356579,6,633646238670518849,1,0,0),(356647,6,750764445532355365,1,0,0),(356663,6,323608079322075893,1,1,1),(356737,6,26997103227859747,1,1,2),(356803,6,259543650021131425,1,1,1),(356869,6,119698973918735239,1,1,2),(356887,6,218016759284611669,1,1,3),(356893,6,533017345208001727,1,0,0),(356927,6,180329180415818141,1,1,1),(356929,6,504849665446455523,1,0,0),(356933,6,689072815560266951,1,0,0),(356947,6,279658262235896689,1,1,1),(356969,6,385702548905476139,1,0,0),(356989,6,439299729955376287,1,1,2),(356999,6,721161912913882373,1,0,0)]
def pmScanW311009_48 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(357047,6,557069530679019125,1,0,0),(357073,6,492053319655364659,1,0,0),(357079,6,256971263148110869,1,1,1),(357083,6,729584663932736729,1,0,0),(357103,6,319173898620573325,1,1,4),(357107,6,278335953281520785,1,1,1),(357109,6,736595000394371383,1,0,0),(357139,6,335942247789964081,1,1,2),(357179,6,416894133363021497,1,1,1),(357229,6,55935663833554255,1,1,3),(357263,6,398597881477669037,1,1,2),(357283,6,233717865260461057,1,1,2),(357293,6,260183429039768207,1,1,2),(357319,6,468324380211766597,1,0,0),(357349,6,351721159092720871,1,1,2),(357353,6,752170426796135339,1,0,0),(357359,6,243098721613919117,1,1,1),(357377,6,471481624111520675,1,0,0),(357389,6,321731747973086831,1,1,1),(357437,6,630139370531404127,1,0,0),(357473,6,669829814977374851,1,0,0),(357503,6,460763012956494557,1,0,0),(357509,6,256549857315186695,1,1,4),(357517,6,435238266093799663,1,1,2),(357559,6,441517063706779765,1,1,3),(357563,6,374079701487849017,1,1,1),(357583,6,222600912526732525,1,1,4),(357587,6,56808672017321969,1,1,1),(357593,6,87994883214398171,1,1,2),(357613,6,58272961783880911,1,1,1),(357619,6,72206214498295441,1,1,2),(357649,6,673321740385636723,1,0,0),(357653,6,689766772672681943,1,0,0),(357667,6,118905254253427585,1,1,1),(357677,6,28512799630197263,1,1,2),(357683,6,409481037273773009,1,0,0),(357689,6,390327334886936507,1,0,0),(357703,6,56176618020694213,1,1,1),(357727,6,665845431814914109,1,0,0),(357733,6,150973449822440551,1,1,2),(357737,6,54190580664854315,1,1,1),(357739,6,369041293201357993,1,0,0),(357767,6,51096029318796293,1,1,2),(357779,6,692066124964208561,1,0,0),(357787,6,607496502489172633,1,0,0),(357793,6,434446307644415683,1,0,0),(357809,6,747399054589547411,1,0,0),(357817,6,72665483295360571,1,1,2),(357823,6,509398171529355037,1,0,0),(357829,6,669438071642306119,1,0,0),(357839,6,192158503635405293,1,1,4),(357859,6,621159287290438465,1,0,0),(357913,6,19484494185528091,1,1,2),(357977,6,369843606415496795,1,1,1),(357983,6,707268767067331901,1,0,0),(357989,6,671663023977197927,1,0,0),(357997,6,673202660380793935,1,0,0)]
def pmScanW311009_49 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(358069,6,242850501599220727,1,1,1),(358073,6,164623015466201915,1,1,3),(358103,6,68731003622918165,1,1,4),(358109,6,234827419191967871,1,1,2),(358153,6,268072509111851083,1,1,3),(358157,6,443464994231139695,1,0,0),(358159,6,547268628995634733,1,0,0),(358213,6,262101130604236231,1,1,2),(358223,6,580797907362088301,1,0,0),(358229,6,200838805082604311,1,1,2),(358243,6,597141539750638273,1,0,0),(358273,6,156284265728352547,1,1,1),(358277,6,358137040162641671,1,0,0),(358279,6,550450626918534661,1,0,0),(358297,6,595236771904798363,1,0,0),(358313,6,255822909808530539,1,1,2),(358327,6,678560827895490421,1,0,0),(358349,6,623989736169184559,1,0,0),(358417,6,190489500784330867,1,1,2),(358427,6,570965876750599961,1,0,0),(358447,6,580781965909280461,1,0,0),(358459,6,719010842681118649,1,0,0),(358483,6,146139458265217393,1,1,3),(358487,6,690850369797987221,1,0,0),(358573,6,479678597331446671,1,0,0),(358607,6,558639993327141101,1,0,0),(358613,6,266012904241326743,1,1,3),(358637,6,115430936342343887,1,1,1),(358669,6,499605257684707183,1,0,0),(358697,6,639519523465766891,1,0,0),(358703,6,493531546198516685,1,0,0),(358727,6,433968152400288965,1,0,0),(358733,6,647545809536662703,1,0,0),(358747,6,317353252330833241,1,1,2),(358769,6,725380450216089683,1,0,0),(358783,6,556404298806733789,1,0,0),(358829,6,609541175526211727,1,0,0),(358847,6,297543645053940509,1,0,0),(358859,6,20861907968736905,1,1,1),(358867,6,357075490405177585,1,0,0),(358879,6,34942380050899645,1,1,4),(358903,6,472638948347520181,1,0,0),(358907,6,317400814105686137,1,1,1),(358909,6,580975202562071071,1,0,0),(358973,6,482771406209578847,1,0,0),(358979,6,658015664764077857,1,0,0),(358987,6,218335666810773769,1,1,3),(358993,6,365453224996544947,1,0,0),(358999,6,548530018672424341,1,0,0)]
def pmScanW311009_50 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(359027,6,386600636538302993,1,0,0),(359063,6,147336107194837205,1,1,1),(359069,6,262731731611305791,1,1,2),(359137,6,730820596654991107,1,0,0),(359147,6,10730316444088361,1,1,1),(359153,6,48632258194002899,1,1,2),(359167,6,111236129474508637,1,1,2),(359207,6,60354120777563429,1,1,1),(359209,6,478443701008744939,1,0,0),(359243,6,419424084322772489,1,0,0),(359263,6,88695912997572157,1,1,2),(359267,6,524614653337675457,1,0,0),(359279,6,418431067201060109,1,0,0),(359299,6,63364059655240033,1,1,1),(359323,6,26237584667453593,1,1,5),(359327,6,626514715253605757,1,0,0),(359357,6,173890172760508127,1,1,2),(359377,6,392011339594349875,1,0,0),(359389,6,735195567830485375,1,0,0),(359407,6,372750607981288333,1,0,0),(359417,6,154819500993011579,1,1,3),(359449,6,305202396719647003,1,1,1),(359477,6,624327718591147895,1,0,0),(359483,6,322141730531156921,1,0,0),(359509,6,261769702715005975,1,0,0),(359539,6,532918770183044113,1,0,0),(359587,6,601130278918621441,1,0,0),(359599,6,415172543987857741,1,0,0),(359657,6,77449385742092459,1,1,1),(359663,6,360508588300064909,1,0,0),(359713,6,351993685005219907,1,0,0),(359719,6,327315926821377829,1,1,2),(359747,6,588950998591374881,1,0,0),(359753,6,334957860518947211,1,0,0),(359767,6,349284680085503125,1,0,0),(359783,6,730765293650612837,1,0,0),(359837,6,454038120728110655,1,0,0),(359869,6,207013183160463583,1,1,5),(359897,6,292841346021648347,1,0,0),(359929,6,174663238626294139,1,1,2),(359987,6,3102210168754385,1,1,2)]
def pmScanW311009_51 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(360007,6,208664446301683141,1,1,2),(360023,6,363797238971427221,1,0,0),(360037,6,293724704167713127,1,1,2),(360049,6,537010542647806291,1,0,0),(360089,6,253422564915280283,1,1,3),(360163,6,654057228184174657,1,0,0),(360167,6,87126685893719525,1,1,1),(360169,6,234897803994325675,1,1,1),(360187,6,651968544832194937,1,0,0),(360197,6,387234390477409415,1,0,0),(360223,6,433414369113770749,1,0,0),(360229,6,515229291789198631,1,0,0),(360257,6,32436418870796771,1,1,2),(360287,6,493583138271322685,1,0,0),(360289,6,514667033828190595,1,0,0),(360293,6,835773429644903,1,1,1),(360317,6,267319655031553439,1,0,0),(360323,6,44099246015794529,1,1,1),(360337,6,92289096204276211,1,1,1),(360407,6,568607856543186197,1,0,0),(360439,6,721436457962648245,1,0,0),(360457,6,314821167896399179,1,0,0),(360497,6,276870302184911891,1,1,1),(360509,6,251571167342916959,1,0,0),(360589,6,576791515923203311,1,0,0),(360593,6,126952539944095475,1,1,1),(360637,6,579393338864029663,1,0,0),(360649,6,202399341826307851,1,1,2),(360653,6,78221435106728495,1,1,1),(360749,6,207904891176336911,1,0,0),(360769,6,110634058317044707,1,1,2),(360779,6,241933391011398665,1,1,1),(360803,6,342959859381339329,1,0,0),(360817,6,17669286393577555,1,1,2),(360827,6,576255666232296953,1,0,0),(360853,6,390300058688058967,1,0,0),(360863,6,124598290102113149,1,1,2),(360869,6,707773690450215335,1,0,0),(360947,6,492870714644049809,1,0,0),(360953,6,728523856314723707,1,0,0),(360959,6,133693372394644061,1,1,1),(360979,6,384603744539321905,1,0,0),(360989,6,547980754013648063,1,0,0)]
def pmScanW311009_52 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(361003,6,335771945747577961,1,0,0),(361013,6,76135124807159159,1,1,1),(361069,6,13051668725717071,1,1,2),(361093,6,538419796827434503,1,0,0),(361183,6,371085995974485949,1,0,0),(361213,6,120015365662160671,1,1,2),(361217,6,538211507127914147,1,0,0),(361219,6,82141816113456865,1,1,3),(361223,6,16340270772540293,1,1,1),(361237,6,199796537096854999,1,0,0),(361279,6,364487658955040413,1,0,0),(361337,6,128079920310030587,1,1,2),(361349,6,181753990996628231,1,0,0),(361357,6,175448184336417775,1,1,2),(361363,6,331173206123283889,1,0,0),(361373,6,50499408167035967,1,1,2),(361409,6,658919790320190563,1,0,0),(361433,6,74611494556399067,1,1,2),(361447,6,708151502280292069,1,0,0),(361463,6,195696089699641013,1,1,4),(361469,6,347023875471109151,1,0,0),(361499,6,176617997101048601,1,1,1),(361507,6,618012144053188225,1,0,0),(361549,6,460911377522860975,1,0,0),(361577,6,199765413745437227,1,0,0),(361637,6,572065490936377511,1,0,0),(361643,6,68418190896236777,1,1,2),(361679,6,308586017307475181,1,0,0),(361687,6,21190253668662805,1,1,2),(361723,6,112008612364527481,1,1,1),(361727,6,377542317016889693,1,0,0),(361763,6,313777902815013761,1,0,0),(361769,6,747310906089522155,1,0,0),(361793,6,383682704353497059,1,0,0),(361799,6,13438008900384965,1,1,3),(361807,6,396653100911917933,1,0,0),(361843,6,429042620379732241,1,0,0),(361877,6,248408335128201815,1,0,0),(361903,6,129765340866395725,1,1,3),(361909,6,320962922097778423,1,0,0),(361919,6,361200073181875997,1,0,0),(361927,6,369427721838718789,1,0,0),(361967,6,544883944823078285,1,0,0),(361973,6,68141220103008311,1,1,1),(361979,6,463418951676390521,1,0,0),(361993,6,6469185472584523,1,1,3)]
def pmScanW311009_53 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(362003,6,309957887297632817,1,0,0),(362053,6,705108126984321223,1,0,0),(362059,6,731598778878631177,1,0,0),(362093,6,475614504889461839,1,0,0),(362099,6,6786528310758929,1,1,1),(362107,6,454586591903416057,1,0,0),(362137,6,537370254786027931,1,0,0),(362143,6,6428650981680253,1,1,3),(362147,6,91838541801306881,1,1,1),(362177,6,103223791983663971,1,1,1),(362203,6,436789610159167705,1,0,0),(362213,6,213423524752413671,1,0,0),(362233,6,312899896300670587,1,0,0),(362303,6,593088274984442525,1,0,0),(362309,6,357380441916399047,1,0,0),(362333,6,115081503109516031,1,1,2),(362339,6,92534977030775489,1,1,1),(362347,6,595516883724547753,1,0,0),(362353,6,289607730047315539,1,0,0),(362357,6,216056771177379767,1,0,0),(362393,6,680221667571076763,1,0,0),(362407,6,462330884196233125,1,0,0),(362429,6,395983173270242015,1,0,0),(362443,6,548633088544400521,1,0,0),(362449,6,260592486139238707,1,0,0),(362459,6,300553056411909593,1,0,0),(362473,6,146309463689910187,1,1,1),(362569,6,641039758549432459,1,0,0),(362599,6,525995645045604709,1,0,0),(362633,5,105271717934881739,1,1,2),(362693,5,207996862710674759,1,1,2),(362707,5,620282927941202929,1,0,0),(362717,5,267994110782192255,1,0,0),(362723,5,513720810231943745,1,0,0),(362743,5,721612054765275061,1,0,0),(362753,5,232753713500732579,1,1,1),(362759,5,426308846642160005,1,0,0),(362863,5,351764757451961101,1,0,0),(362903,5,227276283231710165,1,1,1),(362927,5,239770623419380301,1,1,1),(362953,5,377989561230470155,1,0,0),(362969,5,262278710647391195,1,1,1),(362977,5,94979633863596547,1,1,1),(362983,5,685039243277337829,1,0,0),(362987,5,675201910293578537,1,0,0)]
def pmScanW311009_54 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(363017,5,515968047976943435,1,0,0),(363019,5,638271491857252297,1,0,0),(363037,5,449931812312505535,1,0,0),(363043,5,484178106082260097,1,0,0),(363047,5,534773973076295717,1,0,0),(363059,5,138905573273521361,1,1,1),(363067,5,24144865619225017,1,1,1),(363149,5,532387134988949231,1,0,0),(363157,5,554283538570486615,1,0,0),(363173,5,107134348544429735,1,1,1),(363179,5,408732214902056681,1,0,0),(363199,5,721083845475074077,1,0,0),(363257,5,271394746429588091,1,1,2),(363269,5,396520095756683399,1,0,0),(363277,5,721560844078178671,1,0,0),(363313,5,453561108300534547,1,0,0),(363317,5,402541919505234551,1,0,0),(363359,5,20404721116446269,1,1,1),(363367,5,508441166713088101,1,0,0),(363373,5,570943576476112207,1,0,0),(363379,5,710646321098643217,1,0,0),(363397,5,473151277767801607,1,0,0),(363403,5,387066594409350985,1,0,0),(363437,5,621453335859214991,1,0,0),(363439,5,445267490622540877,1,0,0),(363463,5,119966042687610181,1,1,2),(363523,5,608203695866921953,1,0,0),(363529,5,712709841664911691,1,0,0),(363533,5,146454938646083183,1,1,1),(363557,5,549273489842243111,1,0,0),(363569,5,278719093167099923,1,0,0),(363577,5,388305794554256059,1,0,0),(363589,5,47991831799715527,1,1,2),(363619,5,433891468961606593,1,0,0),(363659,5,445117820303199305,1,0,0),(363677,5,497953765004443967,1,0,0),(363683,5,66529321775806721,1,1,2),(363719,5,85479120379497029,1,1,1),(363757,5,725251115864200399,1,0,0),(363767,5,321188457436298165,1,0,0),(363773,5,714695990098200863,1,0,0),(363799,5,532833068021455189,1,0,0),(363809,5,184163104728451139,1,0,0),(363829,5,256275521718010999,1,0,0),(363887,5,633415215540045581,1,0,0),(363947,5,661820234126382569,1,0,0),(363949,5,188322450537178255,1,1,1),(363967,5,306940375815198493,1,0,0),(363977,5,354024958718533643,1,0,0),(363989,5,501608416435327895,1,0,0)]
def pmScanW311009_55 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(364027,5,184635837200741497,1,1,1),(364069,5,413075532310024231,1,0,0),(364073,5,5683827687012587,1,1,1),(364079,5,241813694710703309,1,1,1),(364103,5,363883677369322949,1,0,0),(364129,5,625043357419904131,1,0,0),(364187,5,187827828215777177,1,1,2),(364193,5,399065290882151363,1,0,0),(364213,5,344414351148239863,1,0,0),(364223,5,99646114025542685,1,1,1),(364289,5,226426041731607203,1,0,0),(364313,5,639630709865996315,1,0,0),(364333,5,364509461027021839,1,0,0),(364349,5,343443497045004383,1,0,0),(364373,5,93643087103982359,1,1,2),(364417,5,624007724577937699,1,0,0),(364423,5,285652606486251013,1,0,0),(364433,5,274676411048501747,1,1,1),(364447,5,516849312343312765,1,0,0),(364459,5,528338316952879081,1,0,0),(364499,5,291353210130253553,1,0,0),(364513,5,243715916496750595,1,0,0),(364523,5,621692743130513705,1,0,0),(364537,5,538219060918313851,1,0,0),(364543,5,2992643707893853,1,1,3),(364583,5,563521206375837221,1,0,0),(364607,5,37969941233254301,1,1,1),(364627,5,197957509693567345,1,0,0),(364643,5,40330568337145793,1,1,1),(364657,5,79613171744854867,1,1,1),(364669,5,10566988112347807,1,1,2),(364699,5,55017427258872217,1,1,2),(364717,5,637446758042084239,1,0,0),(364739,5,518783076099248033,1,0,0),(364753,5,720546728021999155,1,0,0),(364759,5,598625735011236373,1,0,0),(364829,5,117793076601376703,1,1,1),(364853,5,262000491725641847,1,0,0),(364873,5,713870489006665099,1,0,0),(364879,5,608124600503818093,1,0,0),(364909,5,625024582433231695,1,0,0),(364919,5,64891996807042613,1,1,3),(364937,5,250073696885379275,1,0,0),(364943,5,575054329690597037,1,0,0),(364979,5,433456814443555409,1,0,0),(364993,5,390795555119471203,1,0,0),(364997,5,439434212097311303,1,0,0)]
def pmScanW311009_56 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(365003,5,588120545869223561,1,0,0),(365017,5,615917388240382939,1,0,0),(365039,5,465675513192135053,1,0,0),(365063,5,433499823918741125,1,0,0),(365069,5,588597446990885999,1,0,0),(365089,5,202708808806897987,1,0,0),(365119,5,294753280870971805,1,0,0),(365129,5,555508230197394059,1,0,0),(365137,5,474637964544465331,1,0,0),(365147,5,172052508156904025,1,0,0),(365159,5,317239624057430885,1,0,0),(365173,5,676735946890997431,1,0,0),(365179,5,2800358960937721,1,1,2),(365213,5,207973412557553471,1,0,0),(365249,5,155492462459123555,1,0,0),(365257,5,731687615202058507,1,0,0),(365293,5,517983444559254223,1,0,0),(365297,5,238498832999779283,1,0,0),(365327,5,671238115189236269,1,0,0),(365333,5,350356479981120983,1,0,0),(365357,5,180934512509450255,1,0,0),(365369,5,723770359773484475,1,0,0),(365377,5,139467673245427171,1,1,1),(365419,5,138397468466238121,1,0,0),(365423,5,499449925563405581,1,0,0),(365467,5,410742456374837401,1,0,0),(365473,5,577901187159393475,1,0,0),(365479,5,649321071880580005,1,0,0),(365489,5,141572269314242963,1,1,1),(365507,5,428388018251927201,1,0,0),(365509,5,417741490991516743,1,0,0),(365537,5,712733797615287299,1,0,0),(365557,5,626912614468990519,1,0,0),(365567,5,410172177551068253,1,0,0),(365587,5,501127952135897137,1,0,0),(365627,5,672706151834966969,1,0,0),(365669,5,78246128862218087,1,1,1),(365683,5,204587826573022225,1,0,0),(365689,5,722857466916294139,1,0,0),(365699,5,601281012989773409,1,0,0),(365747,5,7393231410768209,1,1,3),(365749,5,35849429013457399,1,1,1),(365759,5,654647843665125917,1,0,0),(365773,5,605704167401635375,1,0,0),(365797,5,505535888399800807,1,0,0),(365809,5,243945197649659347,1,0,0),(365837,5,297905067843253103,1,0,0),(365839,5,63118120787516461,1,1,2),(365903,5,422042871436405613,1,0,0),(365929,5,271422255975270187,1,0,0),(365969,5,55218513717301235,1,1,3),(365983,5,194136438387824509,1,0,0)]
def pmScanW311009_57 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(366013,5,325763796990535903,1,0,0),(366019,5,467553576979724449,1,0,0),(366029,5,731193023716479791,1,0,0),(366053,5,502158096555851495,1,0,0),(366077,5,629000844672263711,1,0,0),(366097,5,282640360150347379,1,0,0),(366103,5,570621745790946901,1,0,0),(366127,5,613514645856955597,1,0,0),(366133,5,53733055778173303,1,1,4),(366139,5,667115896667456953,1,0,0),(366167,5,7094766708064661,1,1,1),(366169,5,666593186265429595,1,0,0),(366173,5,26483313057080831,1,1,2),(366193,5,274278419925385555,1,0,0),(366217,5,320748286921019851,1,0,0),(366239,5,294390251051062397,1,0,0),(366259,5,315441204862260049,1,0,0),(366277,5,621663817119365959,1,0,0),(366287,5,233721664312698605,1,0,0),(366293,5,286460743607664791,1,0,0),(366307,5,593197113247348801,1,0,0),(366313,5,213291485483965099,1,0,0),(366329,5,407280380998671995,1,0,0),(366343,5,296717972876498821,1,0,0),(366347,5,509855739729821897,1,0,0),(366383,5,228375298205829581,1,0,0),(366397,5,41269956419483743,1,1,1),(366419,5,400786686270489713,1,0,0),(366433,5,408648609316839811,1,0,0),(366439,5,608857195825734757,1,0,0),(366463,5,685848420908610013,1,0,0),(366467,5,532078661170824545,1,0,0),(366497,5,247105673955375299,1,0,0),(366517,5,227196037146163447,1,0,0),(366547,5,452498803569446641,1,0,0),(366593,5,108653740475002787,1,1,2),(366599,5,461957544667055237,1,0,0),(366607,5,330559660537115437,1,0,0),(366677,5,123371456159852567,1,0,0),(366683,5,557974879138578521,1,0,0),(366697,5,102835700260843051,1,0,0),(366713,5,288130797949190651,1,0,0),(366727,5,559671760638900997,1,0,0),(366733,5,552707684312530159,1,0,0),(366853,5,397638161993453191,1,0,0),(366859,5,677729058418387657,1,0,0),(366869,5,14067288093739991,1,1,1),(366889,5,651445630412474347,1,0,0),(366907,5,517002558207177913,1,0,0),(366917,5,363836567697668039,1,0,0),(366923,5,437369119186131977,1,0,0),(366953,5,211083787958598443,1,0,0),(366973,5,620756096589848479,1,0,0)]
def pmScanW311009_58 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(367007,5,593457965610118013,1,0,0),(367019,5,237373791010673129,1,0,0),(367027,5,161492523880976977,1,0,0),(367033,5,452859593471515195,1,0,0),(367049,5,27476369981340683,1,1,1),(367069,5,535695342507458431,1,0,0),(367097,5,683317265850606971,1,0,0),(367127,5,120465707817206357,1,1,2),(367139,5,39086368368075905,1,1,6),(367163,5,561101174382270905,1,0,0),(367219,5,169464141169693201,1,0,0),(367229,5,320938581549962399,1,0,0),(367243,5,676798998313898569,1,0,0),(367259,5,659303316191708057,1,0,0),(367273,5,176381707361196907,1,0,0),(367307,5,140545518759764873,1,0,0),(367309,5,11901559804329007,1,1,2),(367313,5,595923740567969843,1,0,0),(367357,5,318924803356094239,1,0,0),(367369,5,291333924051070027,1,0,0),(367397,5,121751660213825831,1,0,0),(367427,5,729691573909363745,1,0,0),(367453,5,515653145244266239,1,0,0),(367457,5,635286544942896515,1,0,0),(367469,5,354046657952228687,1,0,0),(367519,5,474071020055569789,1,0,0),(367547,5,362858519263056185,1,0,0),(367573,5,561484564463704471,1,0,0),(367597,5,642677277900443599,1,0,0),(367603,5,29748079533363601,1,1,2),(367637,5,429064028855671511,1,0,0),(367649,5,8117537378941763,1,1,1),(367663,5,57930179542424269,1,1,1),(367673,5,401404638708673211,1,0,0),(367687,5,509558766990738373,1,0,0),(367699,5,477951748739648881,1,0,0),(367733,5,509535874727911607,1,0,0),(367777,5,125556675911977411,1,0,0),(367789,5,688862714548887439,1,0,0),(367819,5,33371960197959049,1,1,2),(367849,5,635903407780194475,1,0,0),(367853,5,575173902568678607,1,0,0),(367867,5,318039000721850233,1,0,0),(367883,5,598109340559654601,1,0,0),(367889,5,503106094862457203,1,0,0),(367909,5,292754067868580647,1,0,0),(367957,5,438426740050886935,1,0,0)]
def pmScanW311009_59 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(368029,5,635048750823818815,1,0,0),(368059,5,93922163713719097,1,1,2),(368083,5,621205641340751089,1,0,0),(368099,5,341014069343079233,1,0,0),(368107,5,367593287297820457,1,0,0),(368129,5,400705970894134691,1,0,0),(368149,5,135470320529269975,1,0,0),(368153,5,665963537386570523,1,0,0),(368189,5,459182654603864927,1,0,0),(368197,5,278558185081368775,1,0,0),(368227,5,154145542154913217,1,0,0),(368233,5,239186245690752043,1,0,0),(368273,5,681394073051706611,1,0,0),(368279,5,476692446900804821,1,0,0),(368287,5,255104928710933629,1,0,0),(368293,5,261455535479304871,1,0,0),(368323,5,162761819608511905,1,0,0),(368359,5,82447016424535525,1,0,0),(368363,5,469222621141699625,1,0,0),(368399,5,103467482457603629,1,1,1),(368443,5,16806632635060921,1,1,1),(368507,5,715731531078761465,1,0,0),(368513,5,95952382179879203,1,1,1),(368539,5,626658263601544345,1,0,0),(368597,5,2098914324262295,1,1,2),(368609,5,436548650649491459,1,0,0),(368633,5,401001409047475067,1,0,0),(368647,5,155827718236327045,1,0,0),(368653,5,740695068281477743,1,0,0),(368689,5,700510368007246867,1,0,0),(368717,5,401610885166641071,1,0,0),(368729,5,324282269410146395,1,0,0),(368737,5,217967379703539331,1,0,0),(368773,5,570064950079669255,1,0,0),(368783,5,113093482180524461,1,0,0),(368833,5,0,0,0,0),(368857,5,442107235580743387,1,0,0),(368899,5,771843473162190049,1,0,0),(368939,5,713599776647657321,1,0,0),(368947,5,169747487832870865,1,0,0)]
def pmScanW311009_60 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(369007,5,701117506279975693,1,0,0),(369023,5,336834207242490845,1,0,0),(369029,5,440707296705964295,1,0,0),(369067,5,98646277858982377,1,0,0),(369077,5,442672557237906167,1,0,0),(369079,5,524629107950193013,1,0,0),(369119,5,661965096866998973,1,0,0),(369133,5,398541691931545039,1,0,0),(369137,5,80210008768831187,1,0,0),(369143,5,0,0,0,0),(369169,5,648604800198707827,1,0,0),(369197,5,0,0,0,0),(369247,5,738535029963045181,1,0,0),(369253,5,347102955383278951,1,0,0),(369263,5,32977373523724301,1,0,0),(369269,5,623208561813372599,1,0,0),(369283,5,446862590934764641,1,0,0),(369319,5,222388170763505317,1,0,0),(369353,5,310900644046647563,1,0,0),(369407,5,238180695709654877,1,0,0),(369469,5,0,0,0,0),(369487,5,0,0,0,0),(369539,5,633494563171639649,1,0,0),(369553,5,200130243891521011,1,0,0),(369637,5,676378673927849191,1,0,0),(369647,5,440435948658901901,1,0,0),(369659,5,0,0,0,0),(369673,5,0,0,0,0),(369703,5,746476634393694757,1,0,0),(369709,5,151710416429030671,1,0,0),(369739,5,355760013197308681,1,0,0),(369793,5,769905998582053411,1,0,0),(369827,5,0,0,0,0),(369829,5,701330203031097511,1,0,0),(369833,5,21479384484224363,1,1,1),(369877,5,0,0,0,0),(369893,5,310311736299858407,1,0,0),(369913,5,757720257870582907,1,0,0),(369917,5,98511548308439327,1,0,0),(369947,5,0,0,0,0),(369959,5,0,0,0,0),(369983,5,0,0,0,0),(369997,5,46393082674698415,1,1,2)]
def pmScanW311009_61 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(370003,5,0,0,0,0),(370009,5,0,0,0,0),(370033,5,0,0,0,0),(370057,5,0,0,0,0),(370067,5,0,0,0,0),(370103,5,0,0,0,0),(370159,5,0,0,0,0),(370169,5,354639552801390971,1,0,0),(370193,5,0,0,0,0),(370199,5,546984158175755861,1,0,0),(370207,5,763891980427867645,1,0,0),(370213,5,415743611201947687,1,0,0),(370247,5,0,0,0,0),(370373,5,140647299496889159,1,0,0),(370387,5,0,0,0,0),(370423,5,0,0,0,0),(370439,5,265559887801149317,1,0,0),(370463,5,0,0,0,0),(370477,5,0,0,0,0),(370493,5,0,0,0,0),(370529,5,0,0,0,0),(370537,5,432160604372431147,1,0,0),(370547,5,29367224798651153,1,1,1),(370597,5,0,0,0,0),(370603,5,711766842622236649,1,0,0),(370613,5,0,0,0,0),(370619,5,173072956977114425,1,0,0),(370663,5,477046064228240101,1,0,0),(370673,5,598446293176929491,1,0,0),(370687,5,0,0,0,0),(370723,5,0,0,0,0),(370759,5,0,0,0,0),(370793,5,477548911229926955,1,0,0),(370813,5,0,0,0,0),(370837,5,567874101728065879,1,0,0),(370873,5,0,0,0,0),(370879,5,0,0,0,0),(370883,5,298325683418318753,1,0,0),(370897,5,428969635929912883,1,0,0),(370919,5,0,0,0,0),(370949,5,0,0,0,0)]
def pmScanW311009_62 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(371027,5,0,0,0,0),(371069,5,0,0,0,0),(371083,5,0,0,0,0),(371087,5,0,0,0,0),(371143,5,0,0,0,0),(371153,5,0,0,0,0),(371177,4,411563171741274539,1,0,0),(371179,4,538380859370185513,1,0,0),(371213,4,119299173083737199,1,0,0),(371227,4,729687953561133337,1,0,0),(371233,4,751719629335679299,1,0,0),(371237,4,363043356267650087,1,0,0),(371249,4,115466598299055635,1,1,1),(371257,4,212306616843804859,1,0,0),(371299,4,380728231887086017,1,0,0),(371303,4,192293078448986981,1,0,0),(371339,4,707215455870009929,1,0,0),(371353,4,657760004534416795,1,0,0),(371359,4,501023000898910333,1,0,0),(371383,4,61131086743682677,1,1,2),(371387,4,38354548041251897,1,1,1),(371389,4,503392535521231327,1,0,0),(371417,4,215385197383504091,1,0,0),(371447,4,416814177046094261,1,0,0),(371453,4,705045725458153247,1,0,0),(371479,4,423489243847229269,1,0,0),(371509,4,606233031089609335,1,0,0),(371513,4,125963300731063739,1,0,0),(371549,4,611527364828987135,1,0,0),(371573,4,348142142457621431,1,0,0),(371587,4,660973561278605665,1,0,0),(371627,4,340937050996378601,1,0,0),(371633,4,613315251462812051,1,0,0),(371639,4,726308633925503861,1,0,0),(371663,4,412885382135924717,1,0,0),(371669,4,457594255941691799,1,0,0),(371699,4,246964650953539985,1,0,0),(371719,4,340061639899736197,1,0,0),(371737,4,331846943182190875,1,0,0),(371779,4,493618976568975649,1,0,0),(371797,4,360754470900435991,1,0,0),(371837,4,46710215898762911,1,1,1),(371843,4,459341113315147361,1,0,0),(371857,4,300835857177185011,1,0,0),(371873,4,215281633169201603,1,0,0),(371927,4,102344194897683989,1,1,1),(371929,4,562802770602273499,1,0,0),(371957,4,251738596546884407,1,0,0)]
def pmScanW311009_63 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(372013,4,533271923213687311,1,0,0),(372049,4,592021883124893875,1,0,0),(372059,4,444097211068737881,1,0,0),(372067,4,374364405980725441,1,0,0),(372137,4,723159152659960427,1,0,0),(372167,4,782271412799649605,1,0,0),(372173,4,667047057655106351,1,0,0),(372179,4,638077637022678257,1,0,0),(372223,4,521333061696503389,1,0,0),(372263,4,770919637240566821,1,0,0),(372269,4,700460772788858639,1,0,0),(372277,4,31312759266568567,1,1,2),(372293,4,181258118197854407,1,0,0),(372299,4,146571154199618825,1,0,0),(372313,4,0,0,0,0),(372353,4,474028337569373219,1,0,0),(372367,4,183759447708880813,1,0,0),(372377,4,343672366834018715,1,0,0),(372397,4,0,0,0,0),(372409,4,195957570457979707,1,0,0),(372413,4,476934973822571999,1,0,0),(372473,4,79316260360099451,1,1,2),(372497,4,28689585540604787,1,1,2),(372523,4,243224059934432617,1,0,0),(372539,4,132660365221053113,1,0,0),(372607,4,343951632937781725,1,0,0),(372613,4,741321466839887623,1,0,0),(372629,4,0,0,0,0),(372637,4,579588512947388479,1,0,0),(372677,4,714708115558275143,1,0,0),(372689,4,227685711735071027,1,0,0),(372707,4,353683582098793793,1,0,0),(372719,4,446395179641143181,1,0,0),(372733,4,724502029556533279,1,0,0),(372763,4,353992222642536217,1,0,0),(372769,4,0,0,0,0),(372773,4,375852069219220007,1,0,0),(372797,4,741063407026955615,1,0,0),(372803,4,0,0,0,0),(372809,4,267908823845945483,1,0,0),(372817,4,465823344192552883,1,0,0),(372829,4,668772765624485887,1,0,0),(372833,4,267255347727300227,1,0,0),(372839,4,751273386777356645,1,0,0),(372847,4,693577317986360845,1,0,0),(372859,4,383023172505407737,1,0,0),(372917,4,391670272531903991,1,0,0),(372943,4,372119685103753453,1,0,0),(372973,4,6795267782133967,1,1,2),(372979,4,0,0,0,0)]
def pmScanW311009_64 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(373007,4,483072921258764333,1,0,0),(373019,4,96058083039167513,1,0,0),(373049,4,509863181054581691,1,0,0),(373063,4,641524600841311429,1,0,0),(373127,4,683035007590735877,1,0,0),(373187,4,0,0,0,0),(373193,4,769423892501345291,1,0,0),(373207,4,768850260287252245,1,0,0),(373229,4,325768497668267471,1,0,0),(373273,4,235740768569132827,1,0,0),(373327,4,226126829202502765,1,0,0),(373343,4,76109640403618109,1,0,0),(373349,4,0,0,0,0),(373357,4,634089986532673615,1,0,0),(373363,4,0,0,0,0),(373379,4,541336108870663265,1,0,0),(373393,4,388953402395687155,1,0,0),(373447,4,0,0,0,0),(373453,4,0,0,0,0),(373459,4,372498403061728753,1,0,0),(373463,4,471840449132622869,1,0,0),(373487,4,350278476849264269,1,0,0),(373489,4,378133600088796115,1,0,0),(373517,4,129218899819866479,1,0,0),(373567,4,518376318189270685,1,0,0),(373613,4,195062535649041743,1,0,0),(373649,4,0,0,0,0),(373657,4,624651690348497563,1,0,0),(373669,4,174227386096745383,1,0,0),(373693,4,0,0,0,0),(373753,4,74021673014245243,1,0,0),(373757,4,0,0,0,0),(373777,4,0,0,0,0),(373783,4,0,0,0,0),(373823,4,129562223530996637,1,0,0),(373837,4,143547795071964079,1,0,0),(373859,4,392256877232706497,1,0,0),(373903,4,535335282105294253,1,0,0),(373909,4,0,0,0,0),(373937,4,373774007844837011,1,0,0),(373943,4,0,0,0,0),(373963,4,0,0,0,0),(373987,4,437725608620830273,1,0,0),(373999,4,145694916604481677,1,0,0)]
def pmScanW311009_65 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(374009,4,49313541344470139,1,0,0),(374029,4,206866552361685871,1,0,0),(374047,4,29802918316026109,1,1,4),(374063,4,496869365253386189,1,0,0),(374069,4,579274031094205559,1,0,0),(374083,4,0,0,0,0),(374089,4,0,0,0,0),(374093,4,0,0,0,0),(374117,4,0,0,0,0),(374149,4,725062821011459335,1,0,0),(374159,4,0,0,0,0),(374173,4,0,0,0,0),(374177,4,522769952377102019,1,0,0),(374189,4,0,0,0,0),(374203,4,406976483173937977,1,0,0),(374239,4,0,0,0,0),(374287,4,0,0,0,0),(374299,4,428148792028200217,1,0,0),(374317,4,184381789671151375,1,0,0),(374359,4,0,0,0,0),(374399,4,65042411349218525,1,0,0),(374443,4,754161981228221161,1,0,0),(374447,4,273156861749324621,1,0,0),(374483,4,0,0,0,0),(374537,4,0,0,0,0),(374587,4,0,0,0,0),(374603,4,187463482952577545,1,0,0),(374639,4,0,0,0,0),(374653,4,370396938277279135,1,0,0),(374677,4,0,0,0,0),(374687,4,682252857050132861,1,0,0),(374713,4,568199230870003771,1,0,0),(374719,4,499964821766355229,1,0,0),(374729,4,701732254892032523,1,0,0),(374783,4,450750489961472093,1,0,0),(374789,4,0,0,0,0),(374797,4,413435808476500591,1,0,0),(374807,4,327200899883862101,1,0,0),(374819,4,0,0,0,0),(374839,4,0,0,0,0),(374849,4,0,0,0,0),(374887,4,106245525082870117,1,0,0),(374903,4,0,0,0,0),(374909,4,89169924585671327,1,0,0),(374929,4,0,0,0,0),(374939,4,0,0,0,0),(374953,4,0,0,0,0),(374987,4,0,0,0,0),(374989,4,0,0,0,0),(374993,4,0,0,0,0)]
def pmScanW311009_66 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(375017,4,0,0,0,0),(375029,4,413650365632933687,1,0,0),(375043,4,457420980141675745,1,0,0),(375049,4,580413179652190795,1,0,0),(375059,4,0,0,0,0),(375083,4,386951263281033065,1,0,0),(375097,4,15304204909511611,1,1,2),(375113,4,133015519933265291,1,0,0),(375119,4,0,0,0,0),(375127,4,0,0,0,0),(375149,4,144425214489451343,1,0,0),(375157,4,0,0,0,0),(375163,4,0,0,0,0),(375169,4,578602158083447587,1,0,0),(375203,4,0,0,0,0),(375209,4,327786373325532779,1,0,0),(375223,4,127513147445133685,1,0,0),(375227,4,0,0,0,0),(375233,4,0,0,0,0),(375247,4,0,0,0,0),(375253,4,0,0,0,0),(375259,4,203175870467184601,1,0,0),(375283,4,106804899773335441,1,0,0),(375359,4,25988542628192669,1,1,2),(375367,4,0,0,0,0),(375373,4,0,0,0,0),(375407,4,223050141810245645,1,0,0),(375413,4,0,0,0,0),(375443,4,0,0,0,0),(375449,4,705422993175348635,1,0,0),(375457,4,0,0,0,0),(375527,4,0,0,0,0),(375533,4,0,0,0,0),(375553,4,0,0,0,0),(375559,4,481949574513273733,1,0,0),(375563,4,0,0,0,0),(375569,4,0,0,0,0),(375623,4,0,0,0,0),(375643,4,0,0,0,0),(375647,4,691943956957949501,1,0,0),(375667,4,0,0,0,0),(375673,4,0,0,0,0),(375703,4,0,0,0,0),(375707,4,0,0,0,0),(375709,4,0,0,0,0),(375743,4,0,0,0,0),(375757,4,0,0,0,0),(375779,4,0,0,0,0),(375787,4,481311938583461161,1,0,0),(375799,4,0,0,0,0),(375833,4,733713106705795355,1,0,0),(375857,4,0,0,0,0),(375899,4,0,0,0,0),(375923,4,0,0,0,0),(375967,4,0,0,0,0),(375979,4,0,0,0,0),(375983,4,0,0,0,0),(375997,4,0,0,0,0)]
def pmScanW311009_67 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(376003,4,0,0,0,0),(376009,4,0,0,0,0),(376039,4,377157309616921573,1,0,0),(376049,4,0,0,0,0),(376063,4,0,0,0,0),(376099,4,0,0,0,0),(376127,4,0,0,0,0),(376133,4,0,0,0,0),(376147,4,0,0,0,0),(376183,4,0,0,0,0),(376199,4,0,0,0,0),(376283,4,0,0,0,0),(376297,4,131170964257576363,1,0,0),(376373,4,0,0,0,0),(376393,4,0,0,0,0),(376399,4,0,0,0,0),(376463,4,221801784910323629,1,0,0),(376469,4,0,0,0,0),(376477,4,87089912967191359,1,0,0),(376483,4,0,0,0,0),(376529,4,0,0,0,0),(376547,4,0,0,0,0),(376577,4,0,0,0,0),(376583,4,0,0,0,0),(376589,4,0,0,0,0),(376603,4,0,0,0,0),(376609,4,0,0,0,0),(376627,4,0,0,0,0),(376633,4,0,0,0,0),(376639,4,0,0,0,0),(376679,4,0,0,0,0),(376687,4,0,0,0,0),(376709,4,0,0,0,0),(376729,4,0,0,0,0),(376757,4,0,0,0,0),(376759,4,0,0,0,0),(376787,4,641941204763793137,1,0,0),(376793,4,0,0,0,0),(376807,4,0,0,0,0),(376819,4,0,0,0,0),(376823,4,0,0,0,0),(376837,4,0,0,0,0),(376847,4,0,0,0,0),(376889,4,0,0,0,0),(376897,4,0,0,0,0),(376927,4,0,0,0,0),(376933,4,0,0,0,0),(376949,4,0,0,0,0),(376963,4,0,0,0,0),(376969,4,0,0,0,0)]
def pmScanW311009_68 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(377059,4,0,0,0,0),(377099,4,0,0,0,0),(377123,4,0,0,0,0),(377129,4,0,0,0,0),(377137,4,0,0,0,0),(377173,4,0,0,0,0),(377183,4,0,0,0,0),(377197,4,0,0,0,0),(377219,4,0,0,0,0),(377257,4,0,0,0,0),(377263,4,0,0,0,0),(377297,4,0,0,0,0),(377339,4,0,0,0,0),(377347,4,0,0,0,0),(377353,4,0,0,0,0),(377369,4,0,0,0,0),(377387,4,0,0,0,0),(377393,4,0,0,0,0),(377459,4,0,0,0,0),(377477,4,0,0,0,0),(377513,4,0,0,0,0),(377527,4,0,0,0,0),(377537,4,0,0,0,0),(377543,4,0,0,0,0),(377557,4,0,0,0,0),(377563,4,0,0,0,0),(377593,4,0,0,0,0),(377599,4,0,0,0,0),(377617,4,0,0,0,0),(377633,4,0,0,0,0),(377653,4,0,0,0,0),(377687,4,0,0,0,0),(377717,4,0,0,0,0),(377737,4,0,0,0,0),(377779,4,0,0,0,0),(377789,4,0,0,0,0),(377809,4,0,0,0,0),(377827,4,0,0,0,0),(377843,4,0,0,0,0),(377873,4,0,0,0,0),(377887,4,0,0,0,0),(377963,4,0,0,0,0),(377999,4,0,0,0,0)]
def pmScanW311009_69 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(378019,4,0,0,0,0),(378023,4,0,0,0,0),(378083,4,0,0,0,0),(378089,4,0,0,0,0),(378137,4,0,0,0,0),(378149,4,0,0,0,0),(378163,4,0,0,0,0),(378167,4,0,0,0,0),(378179,4,0,0,0,0),(378193,4,0,0,0,0),(378223,4,0,0,0,0),(378229,4,0,0,0,0),(378269,4,0,0,0,0),(378277,4,0,0,0,0),(378283,4,0,0,0,0),(378317,4,0,0,0,0),(378353,4,0,0,0,0),(378439,4,0,0,0,0),(378467,4,0,0,0,0),(378493,4,0,0,0,0),(378503,4,0,0,0,0),(378509,4,0,0,0,0),(378523,4,0,0,0,0),(378559,4,0,0,0,0),(378569,4,0,0,0,0),(378583,4,0,0,0,0),(378593,4,0,0,0,0),(378619,4,0,0,0,0),(378629,4,0,0,0,0),(378667,4,0,0,0,0),(378683,4,0,0,0,0),(378713,4,0,0,0,0),(378739,4,0,0,0,0),(378779,4,0,0,0,0),(378793,4,0,0,0,0),(378809,4,0,0,0,0),(378817,4,0,0,0,0),(378823,4,0,0,0,0),(378893,4,0,0,0,0),(378919,4,0,0,0,0),(378929,4,0,0,0,0),(378949,4,0,0,0,0),(378977,4,0,0,0,0),(378997,4,0,0,0,0)]
def pmScanW311009_70 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(379007,4,0,0,0,0),(379013,4,0,0,0,0),(379033,4,0,0,0,0),(379039,4,0,0,0,0),(379073,4,0,0,0,0),(379087,4,0,0,0,0),(379097,4,0,0,0,0),(379123,4,0,0,0,0),(379133,4,0,0,0,0),(379147,4,0,0,0,0),(379157,4,0,0,0,0),(379187,4,0,0,0,0),(379189,4,0,0,0,0),(379199,4,0,0,0,0),(379207,4,0,0,0,0),(379273,4,0,0,0,0),(379277,4,0,0,0,0),(379283,4,0,0,0,0),(379307,4,0,0,0,0),(379319,4,0,0,0,0),(379333,4,0,0,0,0),(379343,4,0,0,0,0),(379369,4,0,0,0,0),(379397,4,0,0,0,0),(379417,4,0,0,0,0),(379433,4,0,0,0,0),(379439,4,0,0,0,0),(379459,4,0,0,0,0),(379549,4,0,0,0,0),(379573,4,0,0,0,0),(379579,4,0,0,0,0),(379607,4,0,0,0,0),(379633,4,0,0,0,0),(379649,4,0,0,0,0),(379663,4,0,0,0,0),(379679,4,0,0,0,0),(379693,4,0,0,0,0),(379699,4,0,0,0,0),(379703,4,0,0,0,0),(379727,4,0,0,0,0),(379777,4,0,0,0,0),(379787,4,0,0,0,0),(379817,4,0,0,0,0),(379837,4,0,0,0,0),(379853,4,0,0,0,0),(379859,4,0,0,0,0),(379889,4,0,0,0,0),(379903,4,0,0,0,0),(379909,4,0,0,0,0),(379913,4,0,0,0,0),(379927,4,0,0,0,0),(379963,4,0,0,0,0),(379979,4,0,0,0,0),(379993,4,0,0,0,0),(379997,4,0,0,0,0),(379999,4,0,0,0,0)]
def pmScanW311009_71 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(380047,4,0,0,0,0),(380117,4,0,0,0,0),(380147,4,0,0,0,0),(380179,4,0,0,0,0),(380189,4,0,0,0,0),(380197,4,0,0,0,0),(380203,4,0,0,0,0),(380207,4,0,0,0,0),(380267,4,0,0,0,0),(380299,4,0,0,0,0),(380309,4,0,0,0,0),(380327,4,0,0,0,0),(380329,4,0,0,0,0),(380333,4,0,0,0,0),(380363,4,0,0,0,0),(380377,4,0,0,0,0),(380383,4,0,0,0,0),(380417,4,0,0,0,0),(380447,4,0,0,0,0),(380453,4,0,0,0,0),(380459,4,0,0,0,0),(380483,4,0,0,0,0),(380503,4,0,0,0,0),(380533,4,0,0,0,0),(380557,4,0,0,0,0),(380623,4,0,0,0,0),(380629,4,0,0,0,0),(380707,4,0,0,0,0),(380713,4,0,0,0,0),(380729,4,0,0,0,0),(380753,4,0,0,0,0),(380777,4,0,0,0,0),(380797,4,0,0,0,0),(380803,4,0,0,0,0),(380819,4,0,0,0,0),(380837,4,0,0,0,0),(380839,4,0,0,0,0),(380867,4,0,0,0,0),(380869,4,0,0,0,0),(380909,4,0,0,0,0),(380917,4,0,0,0,0),(380929,4,0,0,0,0),(380957,4,0,0,0,0),(380977,4,0,0,0,0)]
def pmScanW311009_72 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(381019,4,0,0,0,0),(381037,4,0,0,0,0),(381047,4,0,0,0,0),(381077,4,0,0,0,0),(381097,4,0,0,0,0),(381103,4,0,0,0,0),(381167,4,0,0,0,0),(381169,4,0,0,0,0),(381209,4,0,0,0,0),(381223,4,0,0,0,0),(381233,4,0,0,0,0),(381239,4,0,0,0,0),(381253,4,0,0,0,0),(381287,4,0,0,0,0),(381289,4,0,0,0,0),(381343,4,0,0,0,0),(381373,4,0,0,0,0),(381377,4,0,0,0,0),(381383,4,0,0,0,0),(381413,4,0,0,0,0),(381419,4,0,0,0,0),(381439,4,0,0,0,0),(381443,4,0,0,0,0),(381467,4,0,0,0,0),(381509,4,0,0,0,0),(381523,4,0,0,0,0),(381527,4,0,0,0,0),(381533,4,0,0,0,0),(381559,4,0,0,0,0),(381569,4,0,0,0,0),(381607,4,0,0,0,0),(381629,4,0,0,0,0),(381637,4,0,0,0,0),(381659,4,0,0,0,0),(381673,4,0,0,0,0),(381707,4,0,0,0,0),(381713,4,0,0,0,0),(381737,4,0,0,0,0),(381749,4,0,0,0,0),(381757,4,0,0,0,0),(381793,4,0,0,0,0),(381817,4,0,0,0,0),(381853,4,0,0,0,0),(381859,4,0,0,0,0),(381917,4,0,0,0,0),(381937,4,0,0,0,0),(381943,4,0,0,0,0)]
def pmScanW311009_73 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(382003,4,0,0,0,0),(382037,4,0,0,0,0),(382069,4,0,0,0,0),(382073,4,0,0,0,0),(382087,4,0,0,0,0),(382163,4,0,0,0,0),(382189,4,0,0,0,0),(382253,4,0,0,0,0),(382267,4,0,0,0,0),(382303,4,0,0,0,0),(382357,4,0,0,0,0),(382363,4,0,0,0,0),(382373,4,0,0,0,0),(382427,4,0,0,0,0),(382429,4,0,0,0,0),(382457,4,0,0,0,0),(382463,4,0,0,0,0),(382493,4,0,0,0,0),(382519,4,0,0,0,0),(382549,4,0,0,0,0),(382553,4,0,0,0,0),(382567,4,0,0,0,0),(382583,4,0,0,0,0),(382589,4,0,0,0,0),(382643,4,0,0,0,0),(382693,4,0,0,0,0),(382703,4,0,0,0,0),(382709,4,0,0,0,0),(382727,4,0,0,0,0),(382763,4,0,0,0,0),(382769,4,0,0,0,0),(382777,4,0,0,0,0),(382807,4,0,0,0,0),(382813,4,0,0,0,0),(382843,4,0,0,0,0),(382847,4,0,0,0,0),(382867,4,0,0,0,0),(382883,4,0,0,0,0),(382919,4,0,0,0,0),(382933,4,0,0,0,0),(382939,4,0,0,0,0),(382979,4,0,0,0,0)]
def pmScanW311009_74 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(383023,4,0,0,0,0),(383029,4,0,0,0,0),(383077,4,0,0,0,0),(383107,4,0,0,0,0),(383113,4,0,0,0,0),(383143,4,0,0,0,0),(383147,4,0,0,0,0),(383179,4,0,0,0,0),(383219,4,0,0,0,0),(383267,4,0,0,0,0),(383297,4,0,0,0,0),(383303,4,0,0,0,0),(383347,4,0,0,0,0),(383393,4,0,0,0,0),(383399,4,0,0,0,0),(383417,4,0,0,0,0),(383429,4,0,0,0,0),(383459,4,0,0,0,0),(383483,4,0,0,0,0),(383519,4,0,0,0,0),(383527,4,0,0,0,0),(383533,4,0,0,0,0),(383549,4,0,0,0,0),(383557,3,0,0,0,0),(383609,3,0,0,0,0),(383623,3,0,0,0,0),(383627,3,0,0,0,0),(383633,3,0,0,0,0),(383659,3,0,0,0,0),(383683,3,0,0,0,0),(383693,3,0,0,0,0),(383723,3,0,0,0,0),(383729,3,0,0,0,0),(383753,3,0,0,0,0),(383759,3,0,0,0,0),(383767,3,0,0,0,0),(383777,3,0,0,0,0),(383807,3,0,0,0,0),(383813,3,0,0,0,0),(383833,3,0,0,0,0),(383837,3,0,0,0,0),(383869,3,0,0,0,0),(383917,3,0,0,0,0),(383963,3,0,0,0,0),(383969,3,0,0,0,0),(383983,3,0,0,0,0)]
def pmScanW311009_75 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(384017,3,0,0,0,0),(384029,3,0,0,0,0),(384067,3,0,0,0,0),(384079,3,0,0,0,0),(384089,3,0,0,0,0),(384107,3,0,0,0,0),(384113,3,0,0,0,0),(384143,3,0,0,0,0),(384157,3,0,0,0,0),(384173,3,0,0,0,0),(384187,3,0,0,0,0),(384193,3,0,0,0,0),(384227,3,0,0,0,0),(384247,3,0,0,0,0),(384253,3,0,0,0,0),(384257,3,0,0,0,0),(384277,3,0,0,0,0),(384289,3,0,0,0,0),(384299,3,0,0,0,0),(384317,3,0,0,0,0),(384359,3,0,0,0,0),(384367,3,0,0,0,0),(384383,3,0,0,0,0),(384403,3,0,0,0,0),(384407,3,0,0,0,0),(384437,3,0,0,0,0),(384473,3,0,0,0,0),(384479,3,0,0,0,0),(384487,3,0,0,0,0),(384509,3,0,0,0,0),(384533,3,0,0,0,0),(384547,3,0,0,0,0),(384577,3,0,0,0,0),(384589,3,0,0,0,0),(384599,3,0,0,0,0),(384619,3,0,0,0,0),(384673,3,0,0,0,0),(384697,3,0,0,0,0),(384719,3,0,0,0,0),(384733,3,0,0,0,0),(384737,3,0,0,0,0),(384757,3,0,0,0,0),(384773,3,0,0,0,0),(384779,3,0,0,0,0),(384817,3,0,0,0,0),(384827,3,0,0,0,0),(384907,3,0,0,0,0),(384913,3,0,0,0,0),(384919,3,0,0,0,0)]
def pmScanW311009_76 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(385013,3,0,0,0,0),(385027,3,0,0,0,0),(385039,3,0,0,0,0),(385069,3,0,0,0,0),(385079,3,0,0,0,0),(385087,3,0,0,0,0),(385109,3,0,0,0,0),(385129,3,0,0,0,0),(385139,3,0,0,0,0),(385153,3,0,0,0,0),(385159,3,0,0,0,0),(385193,3,0,0,0,0),(385199,3,0,0,0,0),(385223,3,0,0,0,0),(385249,3,0,0,0,0),(385279,3,0,0,0,0),(385289,3,0,0,0,0),(385327,3,0,0,0,0),(385397,3,0,0,0,0),(385403,3,0,0,0,0),(385417,3,0,0,0,0),(385433,3,0,0,0,0),(385493,3,0,0,0,0),(385537,3,0,0,0,0),(385559,3,0,0,0,0),(385573,3,0,0,0,0),(385579,3,0,0,0,0),(385597,3,0,0,0,0),(385607,3,0,0,0,0),(385639,3,0,0,0,0),(385657,3,0,0,0,0),(385663,3,0,0,0,0),(385709,3,0,0,0,0),(385739,3,0,0,0,0),(385783,3,0,0,0,0),(385793,3,0,0,0,0),(385817,3,0,0,0,0),(385843,3,0,0,0,0),(385859,3,0,0,0,0),(385877,3,0,0,0,0),(385907,3,0,0,0,0),(385927,3,0,0,0,0),(385943,3,0,0,0,0),(385997,3,0,0,0,0)]
def pmScanW311009_77 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(386017,3,0,0,0,0),(386039,3,0,0,0,0),(386047,3,0,0,0,0),(386083,3,0,0,0,0),(386117,3,0,0,0,0),(386119,3,0,0,0,0),(386129,3,0,0,0,0),(386143,3,0,0,0,0),(386153,3,0,0,0,0),(386159,3,0,0,0,0),(386173,3,0,0,0,0),(386227,3,0,0,0,0),(386237,3,0,0,0,0),(386249,3,0,0,0,0),(386263,3,0,0,0,0),(386279,3,0,0,0,0),(386297,3,0,0,0,0),(386299,3,0,0,0,0),(386329,3,0,0,0,0),(386333,3,0,0,0,0),(386339,3,0,0,0,0),(386363,3,0,0,0,0),(386369,3,0,0,0,0),(386383,3,0,0,0,0),(386413,3,0,0,0,0),(386437,3,0,0,0,0),(386489,3,0,0,0,0),(386537,3,0,0,0,0),(386543,3,0,0,0,0),(386549,3,0,0,0,0),(386587,3,0,0,0,0),(386609,3,0,0,0,0),(386629,3,0,0,0,0),(386647,3,0,0,0,0),(386677,3,0,0,0,0),(386689,3,0,0,0,0),(386693,3,0,0,0,0),(386713,3,0,0,0,0),(386719,3,0,0,0,0),(386747,3,0,0,0,0),(386777,3,0,0,0,0),(386809,3,0,0,0,0),(386839,3,0,0,0,0),(386887,3,0,0,0,0),(386927,3,0,0,0,0),(386963,3,0,0,0,0),(386977,3,0,0,0,0),(386987,3,0,0,0,0),(386993,3,0,0,0,0)]
def pmScanW311009_78 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(387007,3,0,0,0,0),(387047,3,0,0,0,0),(387077,3,0,0,0,0),(387083,3,0,0,0,0),(387089,3,0,0,0,0),(387109,3,0,0,0,0),(387137,3,0,0,0,0),(387173,3,0,0,0,0),(387187,3,0,0,0,0),(387197,3,0,0,0,0),(387203,3,0,0,0,0),(387253,3,0,0,0,0),(387263,3,0,0,0,0),(387307,3,0,0,0,0),(387313,3,0,0,0,0),(387329,3,0,0,0,0),(387397,3,0,0,0,0),(387403,3,0,0,0,0),(387433,3,0,0,0,0),(387449,3,0,0,0,0),(387463,3,0,0,0,0),(387503,3,0,0,0,0),(387509,3,0,0,0,0),(387529,3,0,0,0,0),(387587,3,0,0,0,0),(387623,3,0,0,0,0),(387659,3,0,0,0,0),(387677,3,0,0,0,0),(387679,3,0,0,0,0),(387683,3,0,0,0,0),(387707,3,0,0,0,0),(387727,3,0,0,0,0),(387743,3,0,0,0,0),(387749,3,0,0,0,0),(387763,3,0,0,0,0),(387799,3,0,0,0,0),(387839,3,0,0,0,0),(387853,3,0,0,0,0),(387917,3,0,0,0,0),(387953,3,0,0,0,0),(387967,3,0,0,0,0),(387973,3,0,0,0,0),(387977,3,0,0,0,0)]
def pmScanW311009_79 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(388009,3,0,0,0,0),(388099,3,0,0,0,0),(388117,3,0,0,0,0),(388133,3,0,0,0,0),(388159,3,0,0,0,0),(388163,3,0,0,0,0),(388169,3,0,0,0,0),(388177,3,0,0,0,0),(388183,3,0,0,0,0),(388187,3,0,0,0,0),(388237,3,0,0,0,0),(388253,3,0,0,0,0),(388259,3,0,0,0,0),(388273,3,0,0,0,0),(388313,3,0,0,0,0),(388363,3,0,0,0,0),(388369,3,0,0,0,0),(388373,3,0,0,0,0),(388477,3,0,0,0,0),(388483,3,0,0,0,0),(388489,3,0,0,0,0),(388499,3,0,0,0,0),(388519,3,0,0,0,0),(388567,3,0,0,0,0),(388573,3,0,0,0,0),(388657,3,0,0,0,0),(388673,3,0,0,0,0),(388693,3,0,0,0,0),(388699,3,0,0,0,0),(388727,3,0,0,0,0),(388757,3,0,0,0,0),(388777,3,0,0,0,0),(388789,3,0,0,0,0),(388793,3,0,0,0,0),(388813,3,0,0,0,0),(388859,3,0,0,0,0),(388897,3,0,0,0,0),(388903,3,0,0,0,0),(388933,3,0,0,0,0),(388937,3,0,0,0,0)]
def pmScanW311009_80 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(389003,3,0,0,0,0),(389023,3,0,0,0,0),(389027,3,0,0,0,0),(389029,3,0,0,0,0),(389057,3,0,0,0,0),(389083,3,0,0,0,0),(389099,3,0,0,0,0),(389149,3,0,0,0,0),(389189,3,0,0,0,0),(389219,3,0,0,0,0),(389227,3,0,0,0,0),(389269,3,0,0,0,0),(389273,3,0,0,0,0),(389287,3,0,0,0,0),(389297,3,0,0,0,0),(389303,3,0,0,0,0),(389357,3,0,0,0,0),(389399,3,0,0,0,0),(389437,3,0,0,0,0),(389447,3,0,0,0,0),(389479,3,0,0,0,0),(389483,3,0,0,0,0),(389507,3,0,0,0,0),(389513,3,0,0,0,0),(389527,3,0,0,0,0),(389533,3,0,0,0,0),(389539,3,0,0,0,0),(389563,3,0,0,0,0),(389567,3,0,0,0,0),(389569,3,0,0,0,0),(389629,3,0,0,0,0),(389659,3,0,0,0,0),(389687,3,0,0,0,0),(389699,3,0,0,0,0),(389713,3,0,0,0,0),(389723,3,0,0,0,0),(389743,3,0,0,0,0),(389749,3,0,0,0,0),(389773,3,0,0,0,0),(389783,3,0,0,0,0),(389797,3,0,0,0,0),(389819,3,0,0,0,0),(389839,3,0,0,0,0),(389849,3,0,0,0,0),(389867,3,0,0,0,0),(389897,3,0,0,0,0),(389903,3,0,0,0,0),(389923,3,0,0,0,0),(389927,3,0,0,0,0),(389947,3,0,0,0,0),(389953,3,0,0,0,0),(389989,3,0,0,0,0)]
def pmScanW311009_81 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(390043,3,0,0,0,0),(390067,3,0,0,0,0),(390077,3,0,0,0,0),(390107,3,0,0,0,0),(390109,3,0,0,0,0),(390113,3,0,0,0,0),(390119,3,0,0,0,0),(390157,3,0,0,0,0),(390193,3,0,0,0,0),(390199,3,0,0,0,0),(390263,3,0,0,0,0),(390289,3,0,0,0,0),(390323,3,0,0,0,0),(390343,3,0,0,0,0),(390347,3,0,0,0,0),(390353,3,0,0,0,0),(390359,3,0,0,0,0),(390367,3,0,0,0,0),(390373,3,0,0,0,0),(390389,3,0,0,0,0),(390407,3,0,0,0,0),(390413,3,0,0,0,0),(390437,3,0,0,0,0),(390449,3,0,0,0,0),(390463,3,0,0,0,0),(390479,3,0,0,0,0),(390487,3,0,0,0,0),(390493,3,0,0,0,0),(390527,3,0,0,0,0),(390539,3,0,0,0,0),(390553,3,0,0,0,0),(390653,3,0,0,0,0),(390673,3,0,0,0,0),(390703,3,0,0,0,0),(390707,3,0,0,0,0),(390737,3,0,0,0,0),(390739,3,0,0,0,0),(390743,3,0,0,0,0),(390763,3,0,0,0,0),(390809,3,0,0,0,0),(390829,3,0,0,0,0),(390877,3,0,0,0,0),(390883,3,0,0,0,0),(390889,3,0,0,0,0),(390893,3,0,0,0,0),(390953,3,0,0,0,0),(390959,3,0,0,0,0),(390967,3,0,0,0,0),(390989,3,0,0,0,0)]
def pmScanW311009_82 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(391009,3,0,0,0,0),(391019,3,0,0,0,0),(391057,3,0,0,0,0),(391067,3,0,0,0,0),(391073,3,0,0,0,0),(391103,3,0,0,0,0),(391117,3,0,0,0,0),(391159,3,0,0,0,0),(391163,3,0,0,0,0),(391177,3,0,0,0,0),(391199,3,0,0,0,0),(391219,3,0,0,0,0),(391247,3,0,0,0,0),(391249,3,0,0,0,0),(391283,3,0,0,0,0),(391337,3,0,0,0,0),(391367,3,0,0,0,0),(391373,3,0,0,0,0),(391379,3,0,0,0,0),(391393,3,0,0,0,0),(391397,3,0,0,0,0),(391403,3,0,0,0,0),(391453,3,0,0,0,0),(391487,3,0,0,0,0),(391519,3,0,0,0,0),(391537,3,0,0,0,0),(391579,3,0,0,0,0),(391613,3,0,0,0,0),(391619,3,0,0,0,0),(391627,3,0,0,0,0),(391639,3,0,0,0,0),(391717,3,0,0,0,0),(391733,3,0,0,0,0),(391739,3,0,0,0,0),(391753,3,0,0,0,0),(391789,3,0,0,0,0),(391817,3,0,0,0,0),(391823,3,0,0,0,0),(391873,3,0,0,0,0),(391879,3,0,0,0,0),(391907,3,0,0,0,0),(391939,3,0,0,0,0),(391967,3,0,0,0,0),(391999,3,0,0,0,0)]
def pmScanW311009_83 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(392033,3,0,0,0,0),(392059,3,0,0,0,0),(392069,3,0,0,0,0),(392087,3,0,0,0,0),(392143,3,0,0,0,0),(392149,3,0,0,0,0),(392153,3,0,0,0,0),(392159,3,0,0,0,0),(392177,3,0,0,0,0),(392209,3,0,0,0,0),(392213,3,0,0,0,0),(392233,3,0,0,0,0),(392263,3,0,0,0,0),(392269,3,0,0,0,0),(392279,3,0,0,0,0),(392297,3,0,0,0,0),(392299,3,0,0,0,0),(392333,3,0,0,0,0),(392339,3,0,0,0,0),(392347,3,0,0,0,0),(392363,3,0,0,0,0),(392383,3,0,0,0,0),(392389,3,0,0,0,0),(392437,3,0,0,0,0),(392443,3,0,0,0,0),(392467,3,0,0,0,0),(392473,3,0,0,0,0),(392489,3,0,0,0,0),(392503,3,0,0,0,0),(392543,3,0,0,0,0),(392549,3,0,0,0,0),(392569,3,0,0,0,0),(392593,3,0,0,0,0),(392599,3,0,0,0,0),(392629,3,0,0,0,0),(392647,3,0,0,0,0),(392663,3,0,0,0,0),(392669,3,0,0,0,0),(392699,3,0,0,0,0),(392723,3,0,0,0,0),(392737,3,0,0,0,0),(392759,3,0,0,0,0),(392767,3,0,0,0,0),(392803,3,0,0,0,0),(392807,3,0,0,0,0),(392809,3,0,0,0,0),(392837,3,0,0,0,0),(392849,3,0,0,0,0),(392857,3,0,0,0,0),(392879,3,0,0,0,0),(392893,3,0,0,0,0),(392923,3,0,0,0,0),(392927,3,0,0,0,0),(392929,3,0,0,0,0),(392957,3,0,0,0,0),(392963,3,0,0,0,0),(392969,3,0,0,0,0),(392983,3,0,0,0,0)]
def pmScanW311009_84 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(393007,3,0,0,0,0),(393013,3,0,0,0,0),(393017,3,0,0,0,0),(393059,3,0,0,0,0),(393073,3,0,0,0,0),(393077,3,0,0,0,0),(393083,3,0,0,0,0),(393097,3,0,0,0,0),(393103,3,0,0,0,0),(393109,3,0,0,0,0),(393137,3,0,0,0,0),(393143,3,0,0,0,0),(393157,3,0,0,0,0),(393187,3,0,0,0,0),(393203,3,0,0,0,0),(393209,3,0,0,0,0),(393257,3,0,0,0,0),(393287,3,0,0,0,0),(393299,3,0,0,0,0),(393377,3,0,0,0,0),(393383,3,0,0,0,0),(393403,3,0,0,0,0),(393413,3,0,0,0,0),(393473,3,0,0,0,0),(393479,3,0,0,0,0),(393487,3,0,0,0,0),(393517,3,0,0,0,0),(393539,3,0,0,0,0),(393557,3,0,0,0,0),(393577,3,0,0,0,0),(393587,3,0,0,0,0),(393593,3,0,0,0,0),(393629,3,0,0,0,0),(393637,3,0,0,0,0),(393649,3,0,0,0,0),(393677,3,0,0,0,0),(393683,3,0,0,0,0),(393697,3,0,0,0,0),(393713,3,0,0,0,0),(393727,3,0,0,0,0),(393739,3,0,0,0,0),(393749,3,0,0,0,0),(393797,3,0,0,0,0),(393847,3,0,0,0,0),(393853,3,0,0,0,0),(393857,3,0,0,0,0),(393859,3,0,0,0,0),(393929,3,0,0,0,0),(393997,3,0,0,0,0)]
def pmScanW311009_85 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(394007,3,0,0,0,0),(394019,3,0,0,0,0),(394039,3,0,0,0,0),(394049,3,0,0,0,0),(394063,3,0,0,0,0),(394099,3,0,0,0,0),(394123,3,0,0,0,0),(394153,3,0,0,0,0),(394169,3,0,0,0,0),(394187,3,0,0,0,0),(394223,3,0,0,0,0),(394249,3,0,0,0,0),(394259,3,0,0,0,0),(394319,3,0,0,0,0),(394327,3,0,0,0,0),(394357,3,0,0,0,0),(394363,3,0,0,0,0),(394369,3,0,0,0,0),(394393,3,0,0,0,0),(394453,3,0,0,0,0),(394489,3,0,0,0,0),(394523,3,0,0,0,0),(394529,3,0,0,0,0),(394579,3,0,0,0,0),(394637,3,0,0,0,0),(394673,3,0,0,0,0),(394699,3,0,0,0,0),(394727,3,0,0,0,0),(394729,3,0,0,0,0),(394733,3,0,0,0,0),(394739,3,0,0,0,0),(394747,3,0,0,0,0),(394813,3,0,0,0,0),(394817,3,0,0,0,0),(394819,3,0,0,0,0),(394837,3,0,0,0,0),(394879,3,0,0,0,0),(394897,3,0,0,0,0),(394943,3,0,0,0,0),(394963,3,0,0,0,0),(394967,3,0,0,0,0),(394987,3,0,0,0,0),(394993,3,0,0,0,0)]
def pmScanW311009_86 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(395023,3,0,0,0,0),(395027,3,0,0,0,0),(395047,3,0,0,0,0),(395069,3,0,0,0,0),(395089,3,0,0,0,0),(395093,3,0,0,0,0),(395107,3,0,0,0,0),(395113,3,0,0,0,0),(395119,3,0,0,0,0),(395147,3,0,0,0,0),(395159,3,0,0,0,0),(395173,3,0,0,0,0),(395189,3,0,0,0,0),(395243,3,0,0,0,0),(395273,3,0,0,0,0),(395287,3,0,0,0,0),(395293,3,0,0,0,0),(395303,3,0,0,0,0),(395323,3,0,0,0,0),(395377,3,0,0,0,0),(395407,3,0,0,0,0),(395429,3,0,0,0,0),(395443,3,0,0,0,0),(395449,3,0,0,0,0),(395453,3,0,0,0,0),(395509,3,0,0,0,0),(395513,3,0,0,0,0),(395533,3,0,0,0,0),(395537,3,0,0,0,0),(395597,3,0,0,0,0),(395657,3,0,0,0,0),(395677,3,0,0,0,0),(395687,3,0,0,0,0),(395719,3,0,0,0,0),(395737,3,0,0,0,0),(395749,3,0,0,0,0),(395803,3,0,0,0,0),(395849,3,0,0,0,0),(395873,3,0,0,0,0),(395887,3,0,0,0,0),(395897,3,0,0,0,0),(395909,3,0,0,0,0),(395953,3,0,0,0,0),(395959,3,0,0,0,0)]
def pmScanW311009_87 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(396029,3,0,0,0,0),(396043,3,0,0,0,0),(396079,3,0,0,0,0),(396107,3,0,0,0,0),(396119,3,0,0,0,0),(396157,3,0,0,0,0),(396199,3,0,0,0,0),(396203,3,0,0,0,0),(396217,3,0,0,0,0),(396239,3,0,0,0,0),(396247,3,0,0,0,0),(396259,3,0,0,0,0),(396269,3,0,0,0,0),(396293,3,0,0,0,0),(396323,3,0,0,0,0),(396349,3,0,0,0,0),(396353,3,0,0,0,0),(396373,3,0,0,0,0),(396377,3,0,0,0,0),(396379,3,0,0,0,0),(396413,3,0,0,0,0),(396427,3,0,0,0,0),(396437,3,0,0,0,0),(396443,3,0,0,0,0),(396449,3,0,0,0,0),(396479,3,0,0,0,0),(396527,3,0,0,0,0),(396533,3,0,0,0,0),(396547,3,0,0,0,0),(396563,3,0,0,0,0),(396577,3,0,0,0,0),(396619,3,0,0,0,0),(396623,3,0,0,0,0),(396629,3,0,0,0,0),(396637,3,0,0,0,0),(396647,3,0,0,0,0),(396667,3,0,0,0,0),(396679,3,0,0,0,0),(396703,3,0,0,0,0),(396709,3,0,0,0,0),(396713,3,0,0,0,0),(396833,3,0,0,0,0),(396883,3,0,0,0,0),(396919,3,0,0,0,0),(396947,3,0,0,0,0),(396953,3,0,0,0,0),(396983,3,0,0,0,0),(396997,3,0,0,0,0)]
def pmScanW311009_88 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(397037,3,0,0,0,0),(397057,3,0,0,0,0),(397063,3,0,0,0,0),(397073,3,0,0,0,0),(397093,3,0,0,0,0),(397099,3,0,0,0,0),(397127,3,0,0,0,0),(397183,3,0,0,0,0),(397217,3,0,0,0,0),(397253,3,0,0,0,0),(397259,3,0,0,0,0),(397283,3,0,0,0,0),(397289,3,0,0,0,0),(397297,3,0,0,0,0),(397303,3,0,0,0,0),(397337,3,0,0,0,0),(397357,3,0,0,0,0),(397373,3,0,0,0,0),(397379,3,0,0,0,0),(397427,3,0,0,0,0),(397429,3,0,0,0,0),(397459,3,0,0,0,0),(397469,3,0,0,0,0),(397493,3,0,0,0,0),(397519,3,0,0,0,0),(397543,3,0,0,0,0),(397547,3,0,0,0,0),(397549,3,0,0,0,0),(397567,3,0,0,0,0),(397589,3,0,0,0,0),(397597,3,0,0,0,0),(397633,3,0,0,0,0),(397673,3,0,0,0,0),(397687,3,0,0,0,0),(397697,3,0,0,0,0),(397723,3,0,0,0,0),(397729,3,0,0,0,0),(397753,3,0,0,0,0),(397757,3,0,0,0,0),(397759,3,0,0,0,0),(397763,3,0,0,0,0),(397799,3,0,0,0,0),(397807,3,0,0,0,0),(397829,3,0,0,0,0),(397849,3,0,0,0,0),(397897,3,0,0,0,0),(397907,3,0,0,0,0),(397939,3,0,0,0,0),(397963,3,0,0,0,0)]
def pmScanW311009_89 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(398023,3,0,0,0,0),(398029,3,0,0,0,0),(398033,3,0,0,0,0),(398039,3,0,0,0,0),(398053,3,0,0,0,0),(398059,3,0,0,0,0),(398087,3,0,0,0,0),(398113,3,0,0,0,0),(398117,3,0,0,0,0),(398129,3,0,0,0,0),(398143,3,0,0,0,0),(398149,3,0,0,0,0),(398207,3,0,0,0,0),(398213,3,0,0,0,0),(398219,3,0,0,0,0),(398227,3,0,0,0,0),(398249,3,0,0,0,0),(398267,3,0,0,0,0),(398303,3,0,0,0,0),(398323,3,0,0,0,0),(398339,3,0,0,0,0),(398347,3,0,0,0,0),(398353,3,0,0,0,0),(398369,3,0,0,0,0),(398393,3,0,0,0,0),(398407,3,0,0,0,0),(398423,3,0,0,0,0),(398459,3,0,0,0,0),(398467,3,0,0,0,0),(398473,3,0,0,0,0),(398477,3,0,0,0,0),(398509,3,0,0,0,0),(398543,3,0,0,0,0),(398549,3,0,0,0,0),(398557,3,0,0,0,0),(398569,3,0,0,0,0),(398627,3,0,0,0,0),(398669,3,0,0,0,0),(398683,3,0,0,0,0),(398729,3,0,0,0,0),(398759,3,0,0,0,0),(398813,3,0,0,0,0),(398857,3,0,0,0,0),(398863,3,0,0,0,0),(398887,3,0,0,0,0),(398933,3,0,0,0,0),(398969,3,0,0,0,0),(398977,3,0,0,0,0),(398989,3,0,0,0,0)]
def pmScanW311009_90 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(399023,3,0,0,0,0),(399059,3,0,0,0,0),(399067,3,0,0,0,0),(399079,3,0,0,0,0),(399097,3,0,0,0,0),(399107,3,0,0,0,0),(399137,3,0,0,0,0),(399149,3,0,0,0,0),(399163,3,0,0,0,0),(399173,3,0,0,0,0),(399227,3,0,0,0,0),(399263,3,0,0,0,0),(399277,3,0,0,0,0),(399283,3,0,0,0,0),(399353,3,0,0,0,0),(399389,3,0,0,0,0),(399403,3,0,0,0,0),(399409,3,0,0,0,0),(399433,3,0,0,0,0),(399439,3,0,0,0,0),(399473,3,0,0,0,0),(399493,3,0,0,0,0),(399499,3,0,0,0,0),(399523,3,0,0,0,0),(399557,3,0,0,0,0),(399577,3,0,0,0,0),(399583,3,0,0,0,0),(399587,3,0,0,0,0),(399613,3,0,0,0,0),(399643,3,0,0,0,0),(399647,3,0,0,0,0),(399667,3,0,0,0,0),(399677,3,0,0,0,0),(399689,3,0,0,0,0),(399719,3,0,0,0,0),(399727,3,0,0,0,0),(399739,3,0,0,0,0),(399769,3,0,0,0,0),(399787,3,0,0,0,0),(399793,3,0,0,0,0),(399853,3,0,0,0,0),(399887,3,0,0,0,0),(399899,3,0,0,0,0),(399913,3,0,0,0,0),(399937,3,0,0,0,0),(399979,3,0,0,0,0),(399983,3,0,0,0,0),(399989,3,0,0,0,0)]
def pmScanW311009_91 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(400033,3,0,0,0,0),(400067,3,0,0,0,0),(400069,3,0,0,0,0),(400087,3,0,0,0,0),(400109,3,0,0,0,0),(400123,3,0,0,0,0),(400157,3,0,0,0,0),(400187,3,0,0,0,0),(400199,3,0,0,0,0),(400207,3,0,0,0,0),(400217,3,0,0,0,0),(400237,3,0,0,0,0),(400243,3,0,0,0,0),(400249,3,0,0,0,0),(400277,3,0,0,0,0),(400297,3,0,0,0,0),(400307,3,0,0,0,0),(400313,3,0,0,0,0),(400339,3,0,0,0,0),(400409,3,0,0,0,0),(400417,3,0,0,0,0),(400523,3,0,0,0,0),(400559,3,0,0,0,0),(400579,3,0,0,0,0),(400607,3,0,0,0,0),(400619,3,0,0,0,0),(400643,3,0,0,0,0),(400657,3,0,0,0,0),(400679,3,0,0,0,0),(400703,3,0,0,0,0),(400739,3,0,0,0,0),(400753,3,0,0,0,0),(400759,3,0,0,0,0),(400823,3,0,0,0,0),(400837,3,0,0,0,0),(400853,3,0,0,0,0),(400903,3,0,0,0,0),(400927,3,0,0,0,0),(400943,3,0,0,0,0),(400949,3,0,0,0,0),(400963,3,0,0,0,0),(400997,3,0,0,0,0)]
def pmScanW311009_92 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(401029,3,0,0,0,0),(401039,3,0,0,0,0),(401053,3,0,0,0,0),(401057,3,0,0,0,0),(401069,3,0,0,0,0),(401077,3,0,0,0,0),(401113,3,0,0,0,0),(401119,3,0,0,0,0),(401173,3,0,0,0,0),(401179,3,0,0,0,0),(401209,3,0,0,0,0),(401237,3,0,0,0,0),(401243,3,0,0,0,0),(401279,3,0,0,0,0),(401287,3,0,0,0,0),(401309,3,0,0,0,0),(401329,3,0,0,0,0),(401347,3,0,0,0,0),(401393,3,0,0,0,0),(401407,3,0,0,0,0),(401417,3,0,0,0,0),(401473,3,0,0,0,0),(401477,3,0,0,0,0),(401519,3,0,0,0,0),(401537,3,0,0,0,0),(401539,3,0,0,0,0),(401567,3,0,0,0,0),(401587,3,0,0,0,0),(401593,3,0,0,0,0),(401627,3,0,0,0,0),(401629,3,0,0,0,0),(401669,3,0,0,0,0),(401707,3,0,0,0,0),(401743,3,0,0,0,0),(401809,3,0,0,0,0),(401813,3,0,0,0,0),(401827,3,0,0,0,0),(401839,3,0,0,0,0),(401867,3,0,0,0,0),(401887,3,0,0,0,0),(401903,3,0,0,0,0),(401909,3,0,0,0,0),(401917,3,0,0,0,0),(401939,3,0,0,0,0),(401953,3,0,0,0,0),(401957,3,0,0,0,0),(401959,3,0,0,0,0),(401987,3,0,0,0,0),(401993,3,0,0,0,0)]
def pmScanW311009_93 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(402023,3,0,0,0,0),(402029,3,0,0,0,0),(402037,3,0,0,0,0),(402049,3,0,0,0,0),(402089,3,0,0,0,0),(402107,3,0,0,0,0),(402133,3,0,0,0,0),(402139,3,0,0,0,0),(402197,3,0,0,0,0),(402223,3,0,0,0,0),(402239,3,0,0,0,0),(402253,3,0,0,0,0),(402299,3,0,0,0,0),(402307,3,0,0,0,0),(402313,3,0,0,0,0),(402329,3,0,0,0,0),(402343,3,0,0,0,0),(402359,3,0,0,0,0),(402379,3,0,0,0,0),(402383,3,0,0,0,0),(402419,3,0,0,0,0),(402443,3,0,0,0,0),(402503,3,0,0,0,0),(402517,3,0,0,0,0),(402527,3,0,0,0,0),(402559,3,0,0,0,0),(402583,3,0,0,0,0),(402587,3,0,0,0,0),(402593,3,0,0,0,0),(402757,3,0,0,0,0),(402763,3,0,0,0,0),(402769,3,0,0,0,0),(402797,3,0,0,0,0),(402803,3,0,0,0,0),(402817,3,0,0,0,0),(402847,3,0,0,0,0),(402859,3,0,0,0,0),(402863,3,0,0,0,0),(402869,3,0,0,0,0),(402923,3,0,0,0,0),(402943,3,0,0,0,0),(402947,3,0,0,0,0)]
def pmScanW311009_94 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(403003,3,0,0,0,0),(403037,3,0,0,0,0),(403043,3,0,0,0,0),(403049,3,0,0,0,0),(403057,3,0,0,0,0),(403063,3,0,0,0,0),(403097,3,0,0,0,0),(403133,3,0,0,0,0),(403163,3,0,0,0,0),(403219,3,0,0,0,0),(403253,3,0,0,0,0),(403267,3,0,0,0,0),(403289,3,0,0,0,0),(403309,3,0,0,0,0),(403339,3,0,0,0,0),(403363,3,0,0,0,0),(403387,3,0,0,0,0),(403433,3,0,0,0,0),(403483,3,0,0,0,0),(403499,3,0,0,0,0),(403547,3,0,0,0,0),(403549,3,0,0,0,0),(403553,3,0,0,0,0)]
def pmScanW311009_95 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW311009_96 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW311009_97 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanData311009 : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := [pmScanW311009_0,pmScanW311009_1,pmScanW311009_2,pmScanW311009_3,pmScanW311009_4,pmScanW311009_5,pmScanW311009_6,pmScanW311009_7,pmScanW311009_8,pmScanW311009_9,pmScanW311009_10,pmScanW311009_11,pmScanW311009_12,pmScanW311009_13,pmScanW311009_14,pmScanW311009_15,pmScanW311009_16,pmScanW311009_17,pmScanW311009_18,pmScanW311009_19,pmScanW311009_20,pmScanW311009_21,pmScanW311009_22,pmScanW311009_23,pmScanW311009_24,pmScanW311009_25,pmScanW311009_26,pmScanW311009_27,pmScanW311009_28,pmScanW311009_29,pmScanW311009_30,pmScanW311009_31,pmScanW311009_32,pmScanW311009_33,pmScanW311009_34,pmScanW311009_35,pmScanW311009_36,pmScanW311009_37,pmScanW311009_38,pmScanW311009_39,pmScanW311009_40,pmScanW311009_41,pmScanW311009_42,pmScanW311009_43,pmScanW311009_44,pmScanW311009_45,pmScanW311009_46,pmScanW311009_47,pmScanW311009_48,pmScanW311009_49,pmScanW311009_50,pmScanW311009_51,pmScanW311009_52,pmScanW311009_53,pmScanW311009_54,pmScanW311009_55,pmScanW311009_56,pmScanW311009_57,pmScanW311009_58,pmScanW311009_59,pmScanW311009_60,pmScanW311009_61,pmScanW311009_62,pmScanW311009_63,pmScanW311009_64,pmScanW311009_65,pmScanW311009_66,pmScanW311009_67,pmScanW311009_68,pmScanW311009_69,pmScanW311009_70,pmScanW311009_71,pmScanW311009_72,pmScanW311009_73,pmScanW311009_74,pmScanW311009_75,pmScanW311009_76,pmScanW311009_77,pmScanW311009_78,pmScanW311009_79,pmScanW311009_80,pmScanW311009_81,pmScanW311009_82,pmScanW311009_83,pmScanW311009_84,pmScanW311009_85,pmScanW311009_86,pmScanW311009_87,pmScanW311009_88,pmScanW311009_89,pmScanW311009_90,pmScanW311009_91,pmScanW311009_92,pmScanW311009_93,pmScanW311009_94,pmScanW311009_95,pmScanW311009_96,pmScanW311009_97]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_0 : pmScanWBlockCert 311009 403561 0 pmScanData311009[0]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_1 : pmScanWBlockCert 311009 403561 1 pmScanData311009[1]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_2 : pmScanWBlockCert 311009 403561 2 pmScanData311009[2]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_3 : pmScanWBlockCert 311009 403561 3 pmScanData311009[3]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_4 : pmScanWBlockCert 311009 403561 4 pmScanData311009[4]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_5 : pmScanWBlockCert 311009 403561 5 pmScanData311009[5]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_6 : pmScanWBlockCert 311009 403561 6 pmScanData311009[6]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_7 : pmScanWBlockCert 311009 403561 7 pmScanData311009[7]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_8 : pmScanWBlockCert 311009 403561 8 pmScanData311009[8]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_9 : pmScanWBlockCert 311009 403561 9 pmScanData311009[9]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_10 : pmScanWBlockCert 311009 403561 10 pmScanData311009[10]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_11 : pmScanWBlockCert 311009 403561 11 pmScanData311009[11]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_12 : pmScanWBlockCert 311009 403561 12 pmScanData311009[12]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_13 : pmScanWBlockCert 311009 403561 13 pmScanData311009[13]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_14 : pmScanWBlockCert 311009 403561 14 pmScanData311009[14]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_15 : pmScanWBlockCert 311009 403561 15 pmScanData311009[15]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_16 : pmScanWBlockCert 311009 403561 16 pmScanData311009[16]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_17 : pmScanWBlockCert 311009 403561 17 pmScanData311009[17]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_18 : pmScanWBlockCert 311009 403561 18 pmScanData311009[18]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_19 : pmScanWBlockCert 311009 403561 19 pmScanData311009[19]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_20 : pmScanWBlockCert 311009 403561 20 pmScanData311009[20]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_21 : pmScanWBlockCert 311009 403561 21 pmScanData311009[21]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_22 : pmScanWBlockCert 311009 403561 22 pmScanData311009[22]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_23 : pmScanWBlockCert 311009 403561 23 pmScanData311009[23]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_24 : pmScanWBlockCert 311009 403561 24 pmScanData311009[24]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_25 : pmScanWBlockCert 311009 403561 25 pmScanData311009[25]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_26 : pmScanWBlockCert 311009 403561 26 pmScanData311009[26]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_27 : pmScanWBlockCert 311009 403561 27 pmScanData311009[27]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_28 : pmScanWBlockCert 311009 403561 28 pmScanData311009[28]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_29 : pmScanWBlockCert 311009 403561 29 pmScanData311009[29]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_30 : pmScanWBlockCert 311009 403561 30 pmScanData311009[30]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_31 : pmScanWBlockCert 311009 403561 31 pmScanData311009[31]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_32 : pmScanWBlockCert 311009 403561 32 pmScanData311009[32]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_33 : pmScanWBlockCert 311009 403561 33 pmScanData311009[33]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_34 : pmScanWBlockCert 311009 403561 34 pmScanData311009[34]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_35 : pmScanWBlockCert 311009 403561 35 pmScanData311009[35]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_36 : pmScanWBlockCert 311009 403561 36 pmScanData311009[36]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_37 : pmScanWBlockCert 311009 403561 37 pmScanData311009[37]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_38 : pmScanWBlockCert 311009 403561 38 pmScanData311009[38]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_39 : pmScanWBlockCert 311009 403561 39 pmScanData311009[39]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_40 : pmScanWBlockCert 311009 403561 40 pmScanData311009[40]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_41 : pmScanWBlockCert 311009 403561 41 pmScanData311009[41]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_42 : pmScanWBlockCert 311009 403561 42 pmScanData311009[42]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_43 : pmScanWBlockCert 311009 403561 43 pmScanData311009[43]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_44 : pmScanWBlockCert 311009 403561 44 pmScanData311009[44]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_45 : pmScanWBlockCert 311009 403561 45 pmScanData311009[45]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_46 : pmScanWBlockCert 311009 403561 46 pmScanData311009[46]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_47 : pmScanWBlockCert 311009 403561 47 pmScanData311009[47]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_48 : pmScanWBlockCert 311009 403561 48 pmScanData311009[48]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_49 : pmScanWBlockCert 311009 403561 49 pmScanData311009[49]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_50 : pmScanWBlockCert 311009 403561 50 pmScanData311009[50]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_51 : pmScanWBlockCert 311009 403561 51 pmScanData311009[51]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_52 : pmScanWBlockCert 311009 403561 52 pmScanData311009[52]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_53 : pmScanWBlockCert 311009 403561 53 pmScanData311009[53]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_54 : pmScanWBlockCert 311009 403561 54 pmScanData311009[54]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_55 : pmScanWBlockCert 311009 403561 55 pmScanData311009[55]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_56 : pmScanWBlockCert 311009 403561 56 pmScanData311009[56]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_57 : pmScanWBlockCert 311009 403561 57 pmScanData311009[57]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_58 : pmScanWBlockCert 311009 403561 58 pmScanData311009[58]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_59 : pmScanWBlockCert 311009 403561 59 pmScanData311009[59]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_60 : pmScanWBlockCert 311009 403561 60 pmScanData311009[60]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_61 : pmScanWBlockCert 311009 403561 61 pmScanData311009[61]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_62 : pmScanWBlockCert 311009 403561 62 pmScanData311009[62]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_63 : pmScanWBlockCert 311009 403561 63 pmScanData311009[63]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_64 : pmScanWBlockCert 311009 403561 64 pmScanData311009[64]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_65 : pmScanWBlockCert 311009 403561 65 pmScanData311009[65]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_66 : pmScanWBlockCert 311009 403561 66 pmScanData311009[66]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_67 : pmScanWBlockCert 311009 403561 67 pmScanData311009[67]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_68 : pmScanWBlockCert 311009 403561 68 pmScanData311009[68]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_69 : pmScanWBlockCert 311009 403561 69 pmScanData311009[69]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_70 : pmScanWBlockCert 311009 403561 70 pmScanData311009[70]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_71 : pmScanWBlockCert 311009 403561 71 pmScanData311009[71]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_72 : pmScanWBlockCert 311009 403561 72 pmScanData311009[72]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_73 : pmScanWBlockCert 311009 403561 73 pmScanData311009[73]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_74 : pmScanWBlockCert 311009 403561 74 pmScanData311009[74]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_75 : pmScanWBlockCert 311009 403561 75 pmScanData311009[75]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_76 : pmScanWBlockCert 311009 403561 76 pmScanData311009[76]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_77 : pmScanWBlockCert 311009 403561 77 pmScanData311009[77]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_78 : pmScanWBlockCert 311009 403561 78 pmScanData311009[78]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_79 : pmScanWBlockCert 311009 403561 79 pmScanData311009[79]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_80 : pmScanWBlockCert 311009 403561 80 pmScanData311009[80]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_81 : pmScanWBlockCert 311009 403561 81 pmScanData311009[81]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_82 : pmScanWBlockCert 311009 403561 82 pmScanData311009[82]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_83 : pmScanWBlockCert 311009 403561 83 pmScanData311009[83]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_84 : pmScanWBlockCert 311009 403561 84 pmScanData311009[84]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_85 : pmScanWBlockCert 311009 403561 85 pmScanData311009[85]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_86 : pmScanWBlockCert 311009 403561 86 pmScanData311009[86]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_87 : pmScanWBlockCert 311009 403561 87 pmScanData311009[87]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_88 : pmScanWBlockCert 311009 403561 88 pmScanData311009[88]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_89 : pmScanWBlockCert 311009 403561 89 pmScanData311009[89]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_90 : pmScanWBlockCert 311009 403561 90 pmScanData311009[90]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_91 : pmScanWBlockCert 311009 403561 91 pmScanData311009[91]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_92 : pmScanWBlockCert 311009 403561 92 pmScanData311009[92]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_93 : pmScanWBlockCert 311009 403561 93 pmScanData311009[93]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_94 : pmScanWBlockCert 311009 403561 94 pmScanData311009[94]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_95 : pmScanWBlockCert 311009 403561 95 pmScanData311009[95]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_96 : pmScanWBlockCert 311009 403561 96 pmScanData311009[96]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009_97 : pmScanWBlockCert 311009 403561 97 pmScanData311009[97]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311009All (i : ℕ) (hi : i<98) :
    pmScanWBlockCert 311009 403561 i pmScanData311009[i]! := by
  by_cases h49 : i < 49
  ·
    by_cases h24 : i < 24
    ·
      by_cases h12 : i < 12
      ·
        by_cases h6 : i < 6
        ·
          by_cases h3 : i < 3
          ·
            by_cases h1 : i < 1
            ·
              have hi' : i = 0 := by omega
              subst i
              exact pmScanStoredProof311009_0
            ·
              by_cases h2 : i < 2
              ·
                have hi' : i = 1 := by omega
                subst i
                exact pmScanStoredProof311009_1
              ·
                have hi' : i = 2 := by omega
                subst i
                exact pmScanStoredProof311009_2
          ·
            by_cases h4 : i < 4
            ·
              have hi' : i = 3 := by omega
              subst i
              exact pmScanStoredProof311009_3
            ·
              by_cases h5 : i < 5
              ·
                have hi' : i = 4 := by omega
                subst i
                exact pmScanStoredProof311009_4
              ·
                have hi' : i = 5 := by omega
                subst i
                exact pmScanStoredProof311009_5
        ·
          by_cases h9 : i < 9
          ·
            by_cases h7 : i < 7
            ·
              have hi' : i = 6 := by omega
              subst i
              exact pmScanStoredProof311009_6
            ·
              by_cases h8 : i < 8
              ·
                have hi' : i = 7 := by omega
                subst i
                exact pmScanStoredProof311009_7
              ·
                have hi' : i = 8 := by omega
                subst i
                exact pmScanStoredProof311009_8
          ·
            by_cases h10 : i < 10
            ·
              have hi' : i = 9 := by omega
              subst i
              exact pmScanStoredProof311009_9
            ·
              by_cases h11 : i < 11
              ·
                have hi' : i = 10 := by omega
                subst i
                exact pmScanStoredProof311009_10
              ·
                have hi' : i = 11 := by omega
                subst i
                exact pmScanStoredProof311009_11
      ·
        by_cases h18 : i < 18
        ·
          by_cases h15 : i < 15
          ·
            by_cases h13 : i < 13
            ·
              have hi' : i = 12 := by omega
              subst i
              exact pmScanStoredProof311009_12
            ·
              by_cases h14 : i < 14
              ·
                have hi' : i = 13 := by omega
                subst i
                exact pmScanStoredProof311009_13
              ·
                have hi' : i = 14 := by omega
                subst i
                exact pmScanStoredProof311009_14
          ·
            by_cases h16 : i < 16
            ·
              have hi' : i = 15 := by omega
              subst i
              exact pmScanStoredProof311009_15
            ·
              by_cases h17 : i < 17
              ·
                have hi' : i = 16 := by omega
                subst i
                exact pmScanStoredProof311009_16
              ·
                have hi' : i = 17 := by omega
                subst i
                exact pmScanStoredProof311009_17
        ·
          by_cases h21 : i < 21
          ·
            by_cases h19 : i < 19
            ·
              have hi' : i = 18 := by omega
              subst i
              exact pmScanStoredProof311009_18
            ·
              by_cases h20 : i < 20
              ·
                have hi' : i = 19 := by omega
                subst i
                exact pmScanStoredProof311009_19
              ·
                have hi' : i = 20 := by omega
                subst i
                exact pmScanStoredProof311009_20
          ·
            by_cases h22 : i < 22
            ·
              have hi' : i = 21 := by omega
              subst i
              exact pmScanStoredProof311009_21
            ·
              by_cases h23 : i < 23
              ·
                have hi' : i = 22 := by omega
                subst i
                exact pmScanStoredProof311009_22
              ·
                have hi' : i = 23 := by omega
                subst i
                exact pmScanStoredProof311009_23
    ·
      by_cases h36 : i < 36
      ·
        by_cases h30 : i < 30
        ·
          by_cases h27 : i < 27
          ·
            by_cases h25 : i < 25
            ·
              have hi' : i = 24 := by omega
              subst i
              exact pmScanStoredProof311009_24
            ·
              by_cases h26 : i < 26
              ·
                have hi' : i = 25 := by omega
                subst i
                exact pmScanStoredProof311009_25
              ·
                have hi' : i = 26 := by omega
                subst i
                exact pmScanStoredProof311009_26
          ·
            by_cases h28 : i < 28
            ·
              have hi' : i = 27 := by omega
              subst i
              exact pmScanStoredProof311009_27
            ·
              by_cases h29 : i < 29
              ·
                have hi' : i = 28 := by omega
                subst i
                exact pmScanStoredProof311009_28
              ·
                have hi' : i = 29 := by omega
                subst i
                exact pmScanStoredProof311009_29
        ·
          by_cases h33 : i < 33
          ·
            by_cases h31 : i < 31
            ·
              have hi' : i = 30 := by omega
              subst i
              exact pmScanStoredProof311009_30
            ·
              by_cases h32 : i < 32
              ·
                have hi' : i = 31 := by omega
                subst i
                exact pmScanStoredProof311009_31
              ·
                have hi' : i = 32 := by omega
                subst i
                exact pmScanStoredProof311009_32
          ·
            by_cases h34 : i < 34
            ·
              have hi' : i = 33 := by omega
              subst i
              exact pmScanStoredProof311009_33
            ·
              by_cases h35 : i < 35
              ·
                have hi' : i = 34 := by omega
                subst i
                exact pmScanStoredProof311009_34
              ·
                have hi' : i = 35 := by omega
                subst i
                exact pmScanStoredProof311009_35
      ·
        by_cases h42 : i < 42
        ·
          by_cases h39 : i < 39
          ·
            by_cases h37 : i < 37
            ·
              have hi' : i = 36 := by omega
              subst i
              exact pmScanStoredProof311009_36
            ·
              by_cases h38 : i < 38
              ·
                have hi' : i = 37 := by omega
                subst i
                exact pmScanStoredProof311009_37
              ·
                have hi' : i = 38 := by omega
                subst i
                exact pmScanStoredProof311009_38
          ·
            by_cases h40 : i < 40
            ·
              have hi' : i = 39 := by omega
              subst i
              exact pmScanStoredProof311009_39
            ·
              by_cases h41 : i < 41
              ·
                have hi' : i = 40 := by omega
                subst i
                exact pmScanStoredProof311009_40
              ·
                have hi' : i = 41 := by omega
                subst i
                exact pmScanStoredProof311009_41
        ·
          by_cases h45 : i < 45
          ·
            by_cases h43 : i < 43
            ·
              have hi' : i = 42 := by omega
              subst i
              exact pmScanStoredProof311009_42
            ·
              by_cases h44 : i < 44
              ·
                have hi' : i = 43 := by omega
                subst i
                exact pmScanStoredProof311009_43
              ·
                have hi' : i = 44 := by omega
                subst i
                exact pmScanStoredProof311009_44
          ·
            by_cases h47 : i < 47
            ·
              by_cases h46 : i < 46
              ·
                have hi' : i = 45 := by omega
                subst i
                exact pmScanStoredProof311009_45
              ·
                have hi' : i = 46 := by omega
                subst i
                exact pmScanStoredProof311009_46
            ·
              by_cases h48 : i < 48
              ·
                have hi' : i = 47 := by omega
                subst i
                exact pmScanStoredProof311009_47
              ·
                have hi' : i = 48 := by omega
                subst i
                exact pmScanStoredProof311009_48
  ·
    by_cases h73 : i < 73
    ·
      by_cases h61 : i < 61
      ·
        by_cases h55 : i < 55
        ·
          by_cases h52 : i < 52
          ·
            by_cases h50 : i < 50
            ·
              have hi' : i = 49 := by omega
              subst i
              exact pmScanStoredProof311009_49
            ·
              by_cases h51 : i < 51
              ·
                have hi' : i = 50 := by omega
                subst i
                exact pmScanStoredProof311009_50
              ·
                have hi' : i = 51 := by omega
                subst i
                exact pmScanStoredProof311009_51
          ·
            by_cases h53 : i < 53
            ·
              have hi' : i = 52 := by omega
              subst i
              exact pmScanStoredProof311009_52
            ·
              by_cases h54 : i < 54
              ·
                have hi' : i = 53 := by omega
                subst i
                exact pmScanStoredProof311009_53
              ·
                have hi' : i = 54 := by omega
                subst i
                exact pmScanStoredProof311009_54
        ·
          by_cases h58 : i < 58
          ·
            by_cases h56 : i < 56
            ·
              have hi' : i = 55 := by omega
              subst i
              exact pmScanStoredProof311009_55
            ·
              by_cases h57 : i < 57
              ·
                have hi' : i = 56 := by omega
                subst i
                exact pmScanStoredProof311009_56
              ·
                have hi' : i = 57 := by omega
                subst i
                exact pmScanStoredProof311009_57
          ·
            by_cases h59 : i < 59
            ·
              have hi' : i = 58 := by omega
              subst i
              exact pmScanStoredProof311009_58
            ·
              by_cases h60 : i < 60
              ·
                have hi' : i = 59 := by omega
                subst i
                exact pmScanStoredProof311009_59
              ·
                have hi' : i = 60 := by omega
                subst i
                exact pmScanStoredProof311009_60
      ·
        by_cases h67 : i < 67
        ·
          by_cases h64 : i < 64
          ·
            by_cases h62 : i < 62
            ·
              have hi' : i = 61 := by omega
              subst i
              exact pmScanStoredProof311009_61
            ·
              by_cases h63 : i < 63
              ·
                have hi' : i = 62 := by omega
                subst i
                exact pmScanStoredProof311009_62
              ·
                have hi' : i = 63 := by omega
                subst i
                exact pmScanStoredProof311009_63
          ·
            by_cases h65 : i < 65
            ·
              have hi' : i = 64 := by omega
              subst i
              exact pmScanStoredProof311009_64
            ·
              by_cases h66 : i < 66
              ·
                have hi' : i = 65 := by omega
                subst i
                exact pmScanStoredProof311009_65
              ·
                have hi' : i = 66 := by omega
                subst i
                exact pmScanStoredProof311009_66
        ·
          by_cases h70 : i < 70
          ·
            by_cases h68 : i < 68
            ·
              have hi' : i = 67 := by omega
              subst i
              exact pmScanStoredProof311009_67
            ·
              by_cases h69 : i < 69
              ·
                have hi' : i = 68 := by omega
                subst i
                exact pmScanStoredProof311009_68
              ·
                have hi' : i = 69 := by omega
                subst i
                exact pmScanStoredProof311009_69
          ·
            by_cases h71 : i < 71
            ·
              have hi' : i = 70 := by omega
              subst i
              exact pmScanStoredProof311009_70
            ·
              by_cases h72 : i < 72
              ·
                have hi' : i = 71 := by omega
                subst i
                exact pmScanStoredProof311009_71
              ·
                have hi' : i = 72 := by omega
                subst i
                exact pmScanStoredProof311009_72
    ·
      by_cases h85 : i < 85
      ·
        by_cases h79 : i < 79
        ·
          by_cases h76 : i < 76
          ·
            by_cases h74 : i < 74
            ·
              have hi' : i = 73 := by omega
              subst i
              exact pmScanStoredProof311009_73
            ·
              by_cases h75 : i < 75
              ·
                have hi' : i = 74 := by omega
                subst i
                exact pmScanStoredProof311009_74
              ·
                have hi' : i = 75 := by omega
                subst i
                exact pmScanStoredProof311009_75
          ·
            by_cases h77 : i < 77
            ·
              have hi' : i = 76 := by omega
              subst i
              exact pmScanStoredProof311009_76
            ·
              by_cases h78 : i < 78
              ·
                have hi' : i = 77 := by omega
                subst i
                exact pmScanStoredProof311009_77
              ·
                have hi' : i = 78 := by omega
                subst i
                exact pmScanStoredProof311009_78
        ·
          by_cases h82 : i < 82
          ·
            by_cases h80 : i < 80
            ·
              have hi' : i = 79 := by omega
              subst i
              exact pmScanStoredProof311009_79
            ·
              by_cases h81 : i < 81
              ·
                have hi' : i = 80 := by omega
                subst i
                exact pmScanStoredProof311009_80
              ·
                have hi' : i = 81 := by omega
                subst i
                exact pmScanStoredProof311009_81
          ·
            by_cases h83 : i < 83
            ·
              have hi' : i = 82 := by omega
              subst i
              exact pmScanStoredProof311009_82
            ·
              by_cases h84 : i < 84
              ·
                have hi' : i = 83 := by omega
                subst i
                exact pmScanStoredProof311009_83
              ·
                have hi' : i = 84 := by omega
                subst i
                exact pmScanStoredProof311009_84
      ·
        by_cases h91 : i < 91
        ·
          by_cases h88 : i < 88
          ·
            by_cases h86 : i < 86
            ·
              have hi' : i = 85 := by omega
              subst i
              exact pmScanStoredProof311009_85
            ·
              by_cases h87 : i < 87
              ·
                have hi' : i = 86 := by omega
                subst i
                exact pmScanStoredProof311009_86
              ·
                have hi' : i = 87 := by omega
                subst i
                exact pmScanStoredProof311009_87
          ·
            by_cases h89 : i < 89
            ·
              have hi' : i = 88 := by omega
              subst i
              exact pmScanStoredProof311009_88
            ·
              by_cases h90 : i < 90
              ·
                have hi' : i = 89 := by omega
                subst i
                exact pmScanStoredProof311009_89
              ·
                have hi' : i = 90 := by omega
                subst i
                exact pmScanStoredProof311009_90
        ·
          by_cases h94 : i < 94
          ·
            by_cases h92 : i < 92
            ·
              have hi' : i = 91 := by omega
              subst i
              exact pmScanStoredProof311009_91
            ·
              by_cases h93 : i < 93
              ·
                have hi' : i = 92 := by omega
                subst i
                exact pmScanStoredProof311009_92
              ·
                have hi' : i = 93 := by omega
                subst i
                exact pmScanStoredProof311009_93
          ·
            by_cases h96 : i < 96
            ·
              by_cases h95 : i < 95
              ·
                have hi' : i = 94 := by omega
                subst i
                exact pmScanStoredProof311009_94
              ·
                have hi' : i = 95 := by omega
                subst i
                exact pmScanStoredProof311009_95
            ·
              by_cases h97 : i < 97
              ·
                have hi' : i = 96 := by omega
                subst i
                exact pmScanStoredProof311009_96
              ·
                have hi' : i = 97 := by omega
                subst i
                exact pmScanStoredProof311009_97

set_option maxRecDepth 4096 in
theorem pmScan1Row311009Checked : pmScan1Row 311009 = true := by
  have htop : pmScan1Top 311009 = 403561 := by decide +kernel
  apply pmScan1StoredRowSound (t := 311009) (ht := by omega)
    (htop := by rw [htop]; omega) (D := fun i => pmScanData311009[i]!)
  rw [htop]
  exact pmScanStoredProof311009All
#print axioms pmScan1Row311009Checked
def pmScanW311027_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW311027_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW311027_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(311033,137,355734462700808249,1,33,1554320171444060108143893660202891956650359424065),(311099,135,434476187799974723,1,32,92822715502875424060974697009929859849695298625),(311153,133,647789206232641025,1,32,52854248435744555198575573830848345495208789028),(311173,132,302262563622160381,1,32,48617108209236282505339290010391831556180314146),(311177,132,595607765606941865,1,32,49999840162618567196705610738069916302550565923),(311183,132,6937780817537279,1,32,48572548913769641435523963677738806942675043362),(311189,132,94991275358044013,1,32,92819927909725607733082004971358802509668844609),(311197,132,415234287924718309,1,32,184296193639823790745396948958985723975788693697),(311203,132,387267571807689691,1,32,48617108209236282504101349971106450181769562146),(311237,131,534254443981211069,1,31,1562496366211297908650904189099143408546514977),(311279,129,299081336087851679,1,31,1517890792425834878756870239624280689603545121),(311293,129,185130977827397509,1,31,2945225598746993814330674853966989510596172834),(311299,129,23976368225207419,1,31,4372429735309989082839017601815328934310512676),(311303,129,369279528085382855,1,31,1474681822504563046522664840228536940037702721),(311323,128,436962400821553507,1,31,2945183403733536182703041445284286892145182754),(311329,128,636448477665993553,1,30,90686657233646549357567049108995819655235618),(311359,127,425879213603212879,1,31,1519284759143224617002371880458280959704336449),(311407,126,333026581018590751,1,30,90688018404693171560966787727167034569689122),(311419,125,192821844449646595,1,31,1519284631539931902467800893504209226622340161),(311447,125,103079341620970295,1,30,47434129801199313893646284593307189258519617),(311453,125,381347487993692645,1,30,47434172333899030581686803700867732625982529),(311533,122,496953416821109269,1,29,1527232540951559609274415749737658216158242),(311537,122,230724217681458305,1,30,90643099719874997737269896402453686844951585),(311539,122,447574382534596363,1,29,4269950913388661213709867446308339905037378),(311567,122,526574285959866239,1,29,2832596866246133294579867214360103659537505),(311569,122,503037114565645921,1,29,1483677727213675232183710506480433162684450),(311603,121,417725725288344779,1,29,1440118925751237636583673765463144822509601),(311609,120,443149871714987513,1,29,1482315226978354373786006093383086610973730),(311653,119,632143172101163293,1,28,89881152305511285836547522854377529346082),(311659,119,169772208124715923,1,29,1483676439524056791424176018402373631313954),(311677,119,239556269401095685,1,29,3006865305270149946044650478517724318336067),(311687,119,524038318543008071,1,28,47683563387507025906282053699851760207905),(311713,118,512717486682683857,1,28,47726016904736237789825492179301819254977),(311737,117,171236209481225593,1,28,89879864617159257776161502246030036568102),(311743,117,77779388881575631,1,29,1483676564139180158319999817755110145132578),(311747,117,643975244182004411,1,28,45003716429726174934350879044241520100449),(311749,117,248563232600883133,1,28,88561188664169374671920270186772122666050),(311803,116,371300651173468291,1,28,88561188664170612611959555567047021823042),(311807,116,477822689517723791,1,27,1406366178995000000703142687926930998306),(311827,115,467367297709627627,1,27,1450233258596731878574858061658734003266),(311867,114,466332632417878595,1,27,2766207878461140143355197736585452884001),(311869,114,79094238583491397,1,28,47726016904736238998751311793930993961089),(311897,114,452411145462065369,1,27,1407695406989546976536761149897758016546),(311957,112,639223380227590253,1,27,1406366138431418771218019083263415518244)]
def pmScanW311027_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(312007,111,18610703827485703,1,27,2936391899677880806684228982927532263489),(312023,111,245849243933808887,1,27,5488466812560919879581581915869718546465),(312029,111,285701683401967013,1,26,86443996162294130444865507508011172929),(312043,110,152991654396440083,1,27,2771524829742609022850022551498467117090),(312073,110,320793774672972073,1,26,89102492759535228496729502684611150914),(312083,109,534586065597516779,1,26,86446592310723397784892796564416791617),(312107,109,62908755472745939,1,26,49224395297362954429070334290172118050),(312197,107,390207013889644541,1,25,2701415447366778956007812545786250274),(312199,107,200110272735075655,1,26,45278210387862622042966920149664336930),(312203,107,161029344489395315,1,26,214049883757646054169845134899992888385),(312209,107,17089181220633569,1,26,45236670745189037285949892986544391203),(312217,107,182933138066554777,1,26,90436913052178679198414761780187300930),(312233,106,34750250658330761,1,26,86443996162294130407972019360592069697),(312253,106,209601470770002373,1,25,1414944114231162599071633084318255169),(312269,106,94817780471424053,1,26,43990480200772742788544384437534623777),(312283,105,22347739758083491,1,26,87773264725374171442872254512387687490),(312289,105,587228312111340433,1,25,2784452898735475890522795859382470690),(312343,104,238480917417932215,1,25,1414945342267680389580622766591215681),(312349,104,367495958036521573,1,25,1456482449485358819269578986721675329),(312353,104,95978485807325009,1,25,2701374880071691582166654632659584034),(312407,103,81817963766580599,1,25,4030643440675814750340929426086233122),(312413,103,261258676060773413,1,25,1373404471673595762367048152003937345),(312427,102,260484248763847315,1,25,2703971068116286991307171265599571011),(312469,102,119465370031001197,1,24,85716078836999991758523823571372161),(312517,101,196916630757594301,1,24,126037471984851448092056233467578402),(312527,101,553779040663319999,1,24,44176475891097741102470350074053729),(312553,100,234189518313717577,1,24,84539660697840091119278782925572130),(312563,100,119355529541005067,1,24,44176436275807558150686924125275233),(312583,100,638977833571317703,1,23,1381781322869422936722155269851170),(312589,99,376403274884418805,1,24,92206449944018449207367798215445569),(312617,99,35263633434439433,1,24,125957607521119210948157343066523681),(312619,99,546186025439784403,1,23,2639329095607083281037815516792897),(312623,99,92694978734737247,1,24,84417965002240361726535175156828193),(312643,98,589043923240540987,1,23,1422346142075545757971743100700706),(312673,98,238743455763272209,1,23,3976701678138842073930372701291586),(312679,98,542163938954926951,1,23,2639368709689484111338082771437633),(312703,97,350210208265190671,1,23,2678629939385249478124838150308930),(312709,97,518774236014191101,1,23,2639368709690664702958800181692481),(312727,97,403293894981623863,1,23,2678628701520768057596377481446468),(312737,97,1831306799510993,1,24,42918889739875425437696169073542183),(312743,97,314113991376030503,1,23,1380513633581207260381193589294114),(312757,96,220005531769716301,1,23,2759758341068742694054982505071714),(312773,96,499524440413857725,1,23,2638061406320011303954224223650881),(312779,96,476731477094174771,1,23,1380513633581207260416377961382946),(312839,95,232963245317160647,1,23,2638061407528937122442953491514497),(312857,95,412535601837229337,1,22,41952591133854620731941644698689),(312863,95,212937407103458927,1,23,1341215265683119706076030908270625),(312899,94,246311010901460027,1,23,1542772910410420623737588301235234),(312937,93,494687225014619593,1,22,44448316939897697299964029339713),(312967,93,656919403650265159,1,22,123083472361983951402763312759906),(312979,93,443907546737956459,1,22,90045361273455516804070115444773),(312989,93,139985882483649509,1,22,41912977052597489688976059040833)]
def pmScanW311027_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(313003,92,644124451493924947,1,22,205401565856445496506111004575778),(313009,92,404498946466239169,1,22,45715967540089036589913488787521),(313037,92,184958932709691701,1,22,43141051049412979088491432413217),(313087,91,343182275183188879,1,22,43259895716975651367927216638049),(313109,91,131969672168997869,1,22,41912977052597489688976059040833),(313127,90,47632812864423335,1,22,41912977052597489689010418779201),(313129,90,341444507538232585,1,22,43180705025258800951522731527233),(313133,90,477550009613357525,1,21,3843882442337615439415055779873),(313147,90,132973074093495619,1,22,43220281632176816394572253923425),(313163,90,446092596936778931,1,21,1311018472932956897871028945954),(313207,89,12447706492160599,1,22,164836746652684038641944164894754),(313219,89,274822174748785915,1,21,1349395823114670836642729755714),(313249,89,132860569183073233,1,21,2578707759968041619214809827362),(313267,88,83253072890979403,1,21,1350633838747562761240218567747),(313273,88,549495342099029881,1,21,1351871703228982163800980587586),(313289,88,228823934476418153,1,21,2576231842109386039017797093409),(313297,88,250700448578687905,1,21,3883536418183690631231030988865),(313333,87,334188507534819853,1,21,2577469821109347893742182402082),(313343,87,239641910571764879,1,21,2576270527735613706051876065313),(313373,87,518223339601024613,1,20,42129932665442151283798639650),(313387,86,503611455751571155,1,20,80584617499002426500403203137),(313399,86,636831978721897879,1,20,42168657251229297804187863077),(313409,86,566829992962554161,1,20,40930642833518855642290358305),(313477,85,6116470502085373,1,21,5115246938242717665440344148003),(313507,85,531310703240085211,1,20,80547140909309743599498332353),(313543,84,567512881069398535,1,20,42168657251229297804187863077),(313549,84,356171166274120501,1,20,120160014310497421946698893377),(313553,84,335381045522920097,1,20,42129932665442116101574034466),(313567,84,509566254718295983,1,20,45882477369085439728464005155),(313583,84,340967894097318815,1,20,80507245065919439584853263425),(313589,84,653345265937514765,1,19,1279082551653976125762208833),(313597,84,316925678318163589,1,20,160974594325372501015225500802),(313603,83,7784445711411067,1,20,81747640736927742866483119234),(313619,83,592970842860620267,1,19,1316560395975210113201899553),(313637,83,87092312137439069,1,20,42129932665442221653616559138),(313639,83,415750712387496871,1,19,2554540576348542669415319586),(313669,83,26819740107853885,1,20,80584617499001300600462806081),(313679,82,307072295725542719,1,20,80507245065920565484760106049),(313717,82,6269865815876749,1,20,121360513068240332219527267554),(313739,82,477177918493044851,1,19,1316565118161548997752293409),(313763,81,345625810997445083,1,19,1279082551653976091403519041),(313777,81,247235408541024193,1,19,3755113820893247354645349443),(313829,80,11911747456887965,1,20,41008012905382571192060251169),(313849,80,277017338197429561,1,19,2554539395756957136376104994),(313879,80,509825454164960695,1,19,2593223842545855688418069538),(313883,80,648832059939601763,1,18,39971329739221937228416034),(313889,80,53024181382887761,1,19,1316562756978307562929686561),(313897,80,117397824828084745,1,19,1356454984738088941218993217),(313933,79,340689444160443829,1,19,1356454984736963006918855745),(313949,79,173415938491821605,1,19,2515851409462868807261422626),(313969,79,286605055304491777,1,19,2519478222663405272939168898),(313987,78,635756903880093691,1,18,83456244292742037312145537),(313997,78,505174951062408053,1,18,41142549263209863829292097)]
def pmScanW311027_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(314003,78,53716664115133547,1,19,1316560395831094925126043681),(314059,78,143930768941008691,1,19,2554539395756957136376104994),(314107,77,493702981699132291,1,18,42389292060006392025678946),(314113,77,513342997268460145,1,18,78733694458231414779349027),(314117,77,15134334735089789,1,19,1280291477473590720582419553),(314129,77,585007234805017697,1,18,42351438188210445678052449),(314137,77,274437712559622169,1,18,82248351490793336850122881),(314159,76,367334029378201439,1,18,40009108671049710018036771),(314173,76,284984469367117381,1,18,41180366240391758556136514),(314213,76,133106453978496797,1,18,39971329739186753930069026),(314219,76,418410094857884051,1,18,41142512368595816504394817),(314227,76,635971063116959371,1,17,1286884175199130845546530),(314233,76,344914166388421561,1,18,78658136594512097492174882),(314239,75,333075507176058127,1,18,44807069912259352315626594),(314243,75,444866930438957819,1,18,41142512368595919582561345),(314257,75,614825541579330529,1,17,1288064766889117489367074),(314263,75,399532903840346167,1,18,82247170935201416456734817),(314267,75,169238076130471907,1,18,41142512368595885223871553),(314299,75,315221451962206915,1,17,2494667378668869093753922),(314339,74,280821184588995995,1,18,233362861420358387570347041),(314359,74,258273499162484695,1,18,117343763975095138619821090),(314407,74,561776917078464679,1,17,3671715026733389748144225),(314423,73,180637378720286615,1,18,40009108671049710018036772),(314453,73,256636784184490157,1,17,1249104090378383045724193),(314467,73,262289641795485979,1,17,1288064766853933117278242),(314513,72,157095945156096737,1,17,1285703511518620339471394),(314527,72,282374704922477551,1,17,1286884175200230357207074),(314543,72,295262354586787295,1,17,1323482443381576427439139),(314549,72,303901944900250445,1,17,1285704664440123872576546),(314569,72,243143524621186921,1,17,1288064730825135024572450),(314597,72,167498631914634653,1,17,1249104054350685605496865),(314599,72,591094054484524519,1,16,229074047006432746866723),(314603,71,420660009021819923,1,17,2456886140927682913797185),(314627,71,115584598481223035,1,17,2456886143179517086172225),(314719,70,651565572397978927,1,16,77958355583402159179810),(314747,70,129472481056683779,1,17,6083663599771570437915745),(314779,70,407206024719957475,1,16,77959472476108673323042),(314807,69,373301530184919575,1,16,39034502824599348085825),(314813,69,292933996356984773,1,16,42539417976391674660897),(314827,69,292116887819782195,1,16,152373608795024601973827),(314879,69,31603409339114639,1,16,39034503950224377021505),(314927,68,151246202049338975,1,16,114557776688451859579939),(314933,68,400783808840399309,1,16,40178234734956852055073),(314953,68,35488406898058729,1,16,77959472476108673324066),(314957,68,627262714577240501,1,16,76777691903993312281634),(314983,68,279449232153640039,1,16,76815739439645104079938),(314989,68,9141986867747989,1,16,114593519506928846308419)]
def pmScanW311027_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(315013,67,592679820565874941,1,15,1330509768452292576322),(315037,67,328053363315410917,1,16,41395720969790311926849),(315047,67,386072519302562855,1,15,1255570961504747422785),(315059,67,428624211696835403,1,15,1219828178075767669794),(315067,67,188425577227781059,1,16,76814586588443744207970),(315083,67,567870087345134387,1,15,1219828178076841346082),(315097,67,72077020975035481,1,16,77958391615497713059874),(315103,67,341848456809183151,1,15,1330509768452292576322),(315109,67,432205090782432157,1,15,1256722792158528078946),(315179,66,356245700694963155,1,15,1255569835501761365057),(315193,66,95161960468852729,1,16,40215129349072898527297),(315199,66,497546927539689295,1,15,2436197486184456293441),(315223,65,567489898019588215,1,15,2436198611981351028801),(315247,65,62460666420840223,1,16,40288917452332829018177),(315257,65,373830247790829497,1,15,3579894492717101653025),(315269,65,68969422370137085,1,16,40178234734956852060193),(315313,65,516488886125275585,1,15,2436198611981384583233),(315349,64,580730641594048813,1,15,1293616280304873473090),(315373,64,419949792490213141,1,15,2400455833087789697058),(315377,64,198653003929290113,1,15,1292464449514727572545),(315409,64,637494585068701537,1,14,76131171442190517346),(315437,64,611140206550056149,1,14,39236592547023356962),(315467,63,134843817557327795,1,15,1220981099580374451237),(315493,63,493850884581267997,1,14,39308616053013153826),(315517,63,440660681012216581,1,14,39308617152524814370),(315527,63,649762171606668359,1,14,38155659361886701601),(315529,63,292161451057103785,1,15,2405067514708170443810),(315559,63,430670891473335847,1,14,39308616053013153826),(315569,62,339995248224753857,1,15,1255569835467401626721),(315593,62,490314741330140009,1,14,74978214784350061633),(315599,62,264203492564623295,1,15,2399302871999690347553),(315613,62,493006774805700517,1,14,39308616058381862946),(315643,62,654641329142307715,1,14,39272587254954002469),(315677,62,69007105454400869,1,15,1255569835467402675329),(315697,61,412546326804193345,1,14,77285218947635938372),(315703,61,486040731445222039,1,14,75014244783993424961),(315739,61,127960815628762147,1,14,39308616053013153826),(315779,61,263678491533407483,1,14,148765191044828529729),(315803,61,245603840470881251,1,14,38119633863402620961),(315829,60,28389818008246861,1,14,75014244646559713345),(315857,60,370321886558960033,1,14,39236557358356366371),(315893,60,16425396193355789,1,14,38119630564867738657),(315899,60,555010759672444547,1,13,1191238455152116833),(315937,60,43188159530840401,1,14,111943762690504165473),(315949,59,249868711203360469,1,14,39272587255054665763),(315977,59,571189790166346217,1,13,1226142417448635425)]
def pmScanW311027_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(316003,59,557081031277521691,1,13,2379101306524633122),(316033,59,4827797841928945,1,14,76132297339949876291),(316067,59,562131261883718363,1,13,1226143517027371041),(316073,58,571507094155950473,1,13,1226142417448634401),(316087,58,239619505540988695,1,14,77285218878916461635),(316097,58,469238773632587441,1,13,2343069212010972194),(316109,58,147121418992969013,1,14,38119631664379365409),(316133,58,266643075821336477,1,13,2343069217379648546),(316139,58,542846448497875475,1,13,3495990715544044578),(316153,58,494904479883983929,1,13,6990785125928733730),(316189,58,631129377820836709,1,13,1228394251690215489),(316193,58,525944233536905297,1,13,1262171214467598369),(316213,57,247509129470392525,1,13,1229520151630612545),(316223,57,495687234088477007,1,13,1334228808505526305),(316243,57,48192675667699627,1,14,75086302240592398433),(316259,57,196284076200576539,1,14,74979340649897165889),(316297,57,373962268621277353,1,13,1228396450679916609),(316339,57,260053680840527947,1,13,2451156702613014562),(316343,57,446124463102135319,1,13,1226142417448635425),(316363,56,182695864892792371,1,13,1227269451227891777),(316403,56,336113571665352203,1,13,1226142417448634401),(316423,56,581748492920233159,1,13,3497116684171412546),(316439,56,511737678060286391,1,13,1191238455153165377),(316453,56,587476960446779485,1,12,75472747049814081),(316469,56,302516390371515341,1,13,1191238455153165377),(316493,55,509050356992998325,1,13,1194616154872644673),(316507,55,476565775972944163,1,13,2379101306558416931),(316567,55,641260494959904055,1,12,73256098321206308),(316577,55,271575374191376081,1,13,1191238455152116833),(316633,55,435341402465818201,1,12,74350145644300353),(316637,55,323199300129997733,1,12,37226201723569187),(316649,54,401839548675798857,1,12,37226202797245474),(316663,54,408268548891770071,1,12,38352135991166018),(316697,54,537873607607770649,1,12,37331755913511970),(316699,54,417046261690472035,1,12,73256098287651874),(316703,54,158991245058333551,1,13,2343069210937230370),(316717,54,319707568377159637,1,12,74346881470206017),(316753,54,319160757956038177,1,12,289428881475176482),(316759,54,295105952563100791,1,12,74346847110465601),(316769,54,598726625688224273,1,12,73225310888298529),(316777,54,563840655459667657,1,12,74346881470204993),(316783,54,53440612349565727,1,13,2344195147352310882),(316817,53,245671290329811425,1,12,73220912875342881),(316819,53,377255953478501227,1,12,110375644128381025),(316847,53,313715666420371679,1,12,37261387169334306),(316853,53,437723978940664397,1,12,109249709860751393),(316859,53,365797645987495619,1,12,73220912875341857),(316879,53,515113811434348735,1,12,74346984548372545),(316903,53,336784840540443367,1,12,145313693399320610),(316907,53,275561706442796819,1,12,38316950550512737),(316937,53,130076570201753129,1,12,37296571541423138),(316957,52,336974888796588133,1,12,73257197832931366)]
def pmScanW311027_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(317029,52,172748028358059037,1,12,38352137064875106),(317047,52,158331593207035735,1,12,73256098354760739),(317063,52,258106358770123847,1,12,38316950545269857),(317077,52,494233450589337709,1,11,2289253072537889),(317089,52,393675452624245969,1,12,75472747083368513),(317123,51,512887760247658427,1,11,1197405778281506),(317159,51,543742448432404967,1,11,1163318803859489),(317179,51,28212901109203843,1,12,73257197799311394),(317189,51,219610194379441277,1,12,37226204944729122),(317197,51,356137388101943029,1,12,38387325732979810),(317209,51,107817274297451545,1,12,74346950188633153),(317257,51,3284033003248873,1,12,73259396856121380),(317263,51,661484220788992831,1,11,1199603761448994),(317267,51,221138268435360683,1,12,73222012386969633),(317279,51,310634477387510063,1,11,2288153526305857),(317323,50,243813142111904371,1,12,73258297310939170),(317327,50,118888955641360127,1,12,37472492328125474),(317333,50,171928857565979501,1,12,38316950545269825),(317363,50,275883281986826315,1,11,3414053433148481),(317399,50,609810501331624439,1,11,3414053433148481),(317419,50,194371121358679315,1,11,2323442051384386),(317453,50,296130509097811445,1,11,3414053433148481),(317459,49,199261119277387499,1,12,73220912875341857),(317483,49,69564325519386323,1,12,37472492328125474),(317489,49,572089885330970945,1,11,1197404704539682),(317503,49,33740534879970895,1,12,73256098455423011),(317539,49,245369633911692571,1,11,1233688621811746),(317557,49,398028044360835469,1,11,2289253072537729),(317587,49,568237544823905899,1,11,2289253072537697),(317593,49,114773776579703449,1,11,2289287431230529),(317599,49,539049170626512367,1,11,1198506397206562),(317617,49,570681166116999361,1,11,2290352583116897),(317663,48,275077226873927087,1,11,1163318803859489),(317693,48,280599057126638213,1,11,1163318803859489),(317729,48,506180798611593809,1,11,1163318837413921),(317743,48,296970715356962143,1,11,1268872993900578),(317777,48,605516998256572961,1,10,36353712620641),(317783,48,329967921467085431,1,11,2288153526305857),(317789,48,521622482339744549,1,11,3414053433148481),(317797,48,290337139975469341,1,11,2290352583116897),(317827,47,115892929583289595,1,11,1198504283278373),(317839,47,163722032962046719,1,11,4575138785854531),(317887,47,231156066734017231,1,11,2290352583116897),(317903,47,268191617857722047,1,11,1163318803859489),(317923,47,77348964952389019,1,11,2323407691646018),(317957,47,232808310068249981,1,11,1197406852056098),(317959,47,306121140931556551,1,11,2289253073586241),(317963,47,346626151830024179,1,10,37418897017889),(317987,47,197082467513896283,1,11,1164418416150561)]
def pmScanW311027_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(318007,47,576274105769846167,1,10,37487618592833),(318023,46,334575797239669895,1,11,1163318904522785),(318077,46,522119466870686981,1,10,36353712620801),(318103,46,229293565187628343,1,11,2289253072537665),(318107,46,403584105793930979,1,10,36353713669217),(318173,46,424447926643951013,1,10,177057913963554),(318203,46,241716989799264131,1,10,36353712620609),(318209,46,115379259364336241,1,10,106689169785890),(318229,45,536747685478900717,1,10,37453257803905),(318233,45,102854123891261465,1,11,3414053433148481),(318247,45,6928293985199527,1,11,1233688621812770),(318259,45,69641076246531787,1,11,2289253071489121),(318287,45,637827398417138495,1,10,71504797697059),(318289,45,490070388830906401,1,10,213341831235618),(318299,45,166415858354325539,1,10,36353712620609),(318313,45,82106956131076297,1,11,1198506397206562),(318323,45,187000658826577547,1,10,36353712620673),(318337,45,256279722771704305,1,10,37625090051137),(318377,45,550357787068115081,1,10,39617920272417),(318407,45,88031535711432455,1,10,37418930572321),(318419,45,311757077907534635,1,10,71504797697058),(318443,44,66263659883045651,1,11,1197404704637986),(318457,44,34570901360829241,1,10,73704928282658),(318467,44,5942334349786235,1,11,1197404704539683),(318503,44,42305864077417127,1,10,71505871438882),(318523,44,657613473833413699,1,9,1307853259842),(318559,44,105366792992732719,1,10,71539158484036),(318569,44,56927873722460105,1,10,37418897017889),(318589,44,172583600565605125,1,10,71573518222402),(318629,44,107535020747699165,1,10,71504797697058),(318653,43,400293115425248453,1,10,106689169785890),(318677,43,178369231811981357,1,10,36491152622657),(318679,43,285139414674035959,1,10,72604376434723),(318713,43,345312411464301113,1,10,37418897016865),(318737,43,64080634534812257,1,10,37418897017889),(318743,43,104747860330917047,1,10,37418897016865),(318749,43,155438822220892517,1,10,37418897016865),(318817,43,16162931552066065,1,10,72604376435749),(318833,43,514067202684178433,1,9,1136053519394),(318863,43,15284306931700991,1,10,38518408644641),(318883,42,386289768812986843,1,10,37453258852417),(318889,42,554770334215499401,1,9,1170415354946),(318917,42,218013639451453373,1,10,36353712620609),(318919,42,662486805088904455,1,9,2235598703650),(318979,42,528545310906542203,1,9,5534133618722)]
def pmScanW311027_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(319027,42,286949244969973195,1,9,2235699366947),(319037,42,593371008836075333,1,9,1136053683235),(319049,42,59577344598005225,1,10,36388072358977),(319057,42,35547412066821409,1,10,107790862452770),(319069,42,624762305208700453,1,9,3335110363170),(319093,42,192395716696128397,1,9,2268885715041),(319097,42,307574690414100665,1,9,2234558484513),(319127,41,93236202203910455,1,10,71504797697059),(319129,41,154533930525303961,1,10,106723532670018),(319133,41,312517399783101413,1,9,2234524928033),(319147,41,477414255793594963,1,9,3335177504803),(319169,41,369532688629009073,1,9,1169340531777),(319183,41,276244360954022335,1,9,1170414306372),(319223,41,330805439170354391,1,9,1136053552162),(319259,41,372355882108150883,1,9,3334036555809),(319279,41,252026237159715679,1,9,2268919269441),(319289,41,552751023114104825,1,9,1203700270145),(319339,41,394383858693418387,1,9,1171488048258),(319343,40,478799194963538207,1,9,1139274744866),(319357,40,369735528002837509,1,9,2268886763617),(319387,40,543943055069982691,1,9,3341552814114),(319399,40,484218474248436007,1,9,2268885715041),(319427,40,465172909305817787,1,9,1136053519394),(319433,40,319538455442797673,1,9,1136053519394),(319469,40,284031193402361621,1,9,1136053519394),(319477,40,304320291948590605,1,9,1204774044739),(319483,40,273690451584140419,1,9,2235598703650),(319489,40,604112414527630705,1,9,2475044146241),(319499,40,599941028171532275,1,8,35501673505),(319519,40,128061755806170223,1,9,1170414339138),(319547,40,286567294914634307,1,9,2234524929057),(319567,40,195201605253898303,1,9,3335177603107),(319577,40,45759757821723353,1,9,3334070110241),(319589,40,597011841124468253,1,8,36541924386),(319639,39,31008007971591991,1,9,2235598702626),(319673,39,415178167646232185,1,9,2234558482465),(319679,39,501974715098643407,1,8,37615633442),(319687,39,577791119033147911,1,8,71976453250),(319699,39,14237875382794795,1,9,2235598703650),(319727,39,286973189107931039,1,9,1169341580417),(319729,39,12044273818215553,1,9,3368397342785),(319757,39,283801367483154677,1,9,1203702367297),(319763,39,226612289974367723,1,9,1136053519394),(319819,39,104031915913516723,1,9,4467908970561),(319849,39,36039867142855369,1,9,2268919269441),(319883,38,235402885168126067,1,9,1137127261218),(319897,38,646933245745035673,1,8,69929568321),(319919,38,205094770448263391,1,9,1136053519394),(319927,38,366699389422380055,1,8,36609002531),(319937,38,153530595011082161,1,9,3334036555809),(319967,38,652795670316941999,1,8,35501672481),(319973,38,530952762439416989,1,8,36541891618),(319993,38,58862426451275065,1,9,1170414306371)]
def pmScanW311027_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(320009,38,566598475566094889,1,8,69828904001),(320039,38,134717205964984487,1,9,1137127261218),(320053,38,251636534594180557,1,8,37649188898),(320057,38,619888641916851449,1,8,35501672481),(320063,38,516422859534220367,1,8,35501672481),(320107,38,481695776064237715,1,8,139622155335),(320113,38,42009242124540673,1,9,2235598702626),(320119,38,173005801860786007,1,8,69862459489),(320143,37,105849800737279999,1,9,1204774044738),(320149,37,385356666121251949,1,8,36609001507),(320179,37,511929062700775243,1,8,69862459457),(320213,37,437164469599018541,1,8,36541924386),(320219,37,123943499788636835,1,9,1136053519394),(320239,37,260983604061062047,1,8,71976420450),(320267,37,617353873339458803,1,8,35568781345),(320269,37,92569127891030773,1,9,1170414404674),(320303,37,390037656186595679,1,8,36541891618),(320317,37,231452819765062213,1,8,70902711363),(320329,37,473509052841654505,1,8,139622155330),(320339,37,511676767544877995,1,8,35501673505),(320387,37,450480308919062267,1,8,35501673505),(320389,37,245422225914809341,1,8,36575447074),(320417,37,450163771501828049,1,8,35501672481),(320449,36,534875223639266737,1,8,39796672546),(320477,36,421947275542996133,1,8,69828904001),(320483,36,504447101407651739,1,8,35501673505),(320513,36,661502207835564401,1,7,1141934113),(320533,36,88637735274181357,1,8,71976420450),(320539,36,178127597885961571,1,8,36575447074),(320563,36,663743447751568843,1,7,2215708706),(320609,36,313651628968747793,1,8,35501672481),(320627,36,450947242985335691,1,8,35501672481),(320647,36,304167447114168391,1,8,37649287202),(320659,36,595631771314764907,1,7,4363192354),(320669,36,437813473015453157,1,8,69828904033),(320687,36,621971390237370335,1,7,1109427265),(320693,36,373029692537396045,1,8,69828904001),(320759,35,401637997998130391,1,8,36541891618),(320767,35,66031636494739855,1,8,138615491649),(320833,35,468878130904280113,1,7,2215708706),(320843,35,610092533742932147,1,7,1141934113),(320899,35,39335202840085243,1,8,69862459457),(320927,35,353377158293147375,1,8,207267857473),(320953,35,45369312693623161,1,8,69862459457)]
def pmScanW311027_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(321017,35,58668148801491257,1,8,35501673505),(321037,35,459574004359071733,1,7,1176537153),(321047,35,127442213545056695,1,8,36541891620),(321053,34,48678569560940645,1,8,35568781345),(321073,34,344047098521398081,1,8,36575479842),(321109,34,418664947101423277,1,8,71976420450),(321143,34,400384399610999639,1,7,2182153250),(321163,34,614641749030774643,1,7,1145079873),(321169,34,561043270274947297,1,7,1142982753),(321187,34,25224559919878363,1,8,70902711364),(321193,34,349530103472567689,1,7,1142985793),(321199,34,1994338624549855,1,8,105262416962),(321227,34,227515789662816563,1,8,36541957155),(321239,34,250534236463109879,1,8,35568781345),(321247,34,547835631825157039,1,7,3257992322),(321289,34,317495639240062249,1,7,2249263140),(321313,34,620646757301939281,1,7,2215741474),(321319,34,346594575172580263,1,7,2215741474),(321323,34,483880575181657043,1,7,2182153250),(321359,34,195009127676947775,1,7,1141935137),(321367,34,550832714097165943,1,7,2249295907),(321397,33,64976916866232973,1,8,70902711363),(321403,33,659128676510324995,1,7,1176537153),(321443,33,320944203830015963,1,7,2182153250),(321449,33,3850795264140425,1,8,35501674529),(321467,33,72864970959824579,1,8,35501672481),(321509,33,593358512376240797,1,7,1141934113),(321547,33,56994002919432691,1,8,69862459521),(321569,33,184933662899911505,1,7,1109427265),(321577,33,74180786593082377,1,7,1144033345),(321593,33,35132679160526585,1,8,69828904001),(321617,33,195745699419847457,1,7,1110475841),(321619,33,560740255175979691,1,7,2215708706),(321647,33,301393693457990687,1,7,1141935137),(321709,33,300443931563722837,1,7,4330685538),(321733,33,563373697120325821,1,7,2215741474),(321743,32,215926260151561151,1,7,1141934113),(321757,32,580686803575900069,1,7,3289450530),(321779,32,7378398226248971,1,8,35501672481),(321799,32,447152252185990087,1,7,1142982785),(321817,32,244657196273134105,1,7,1176538177),(321823,32,338301515732206447,1,7,1142982753),(321829,32,284492901202147165,1,7,2183201858),(321947,32,133964298262019555,1,7,2182153253),(321949,32,346895324355195109,1,7,2282817572),(321983,32,433863285608130767,1,7,3255895074)]
def pmScanW311027_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(322009,32,121192513322346841,1,7,2185299010),(322013,32,247026788324567717,1,7,1109427297),(322037,32,468267860391651341,1,7,1109427393),(322039,32,420942338838113239,1,7,2183201863),(322067,32,232536428928629483,1,7,2182251556),(322073,32,414424767691696409,1,7,1141935137),(322079,32,275090995816985711,1,7,1110475841),(322093,32,123310869777490645,1,7,2183201859),(322097,32,356955539830970177,1,7,2182153250),(322109,31,520101886734237509,1,7,1175488545),(322139,31,403572108282434339,1,7,2182153251),(322193,31,388831917196719329,1,7,1109427265),(322213,31,147108816457400797,1,7,3256943842),(322229,31,617464578571953485,1,6,34669602),(322237,31,349479037112494789,1,7,3257992322),(322243,31,315880300236335035,1,7,2249263139),(322247,31,292610656282766855,1,7,1242599457),(322249,31,602403018630328681,1,6,70289473),(322319,31,605223860027208575,1,6,35685441),(322327,31,463705772267152567,1,6,68227106),(322339,31,283273590701852251,1,7,1146128449),(322349,31,218818129374742997,1,7,1109427297),(322397,31,398616419342503205,1,6,135302177),(322403,31,593094874923393563,1,6,68192289),(322409,31,549427016331776201,1,6,68192289),(322417,31,306195360128782849,1,7,3257992290),(322429,31,182470024725266437,1,7,1142982753),(322433,31,347602688312138225,1,7,1109427265),(322459,31,636771999046935523,1,6,35750978),(322513,30,96562737074958241,1,7,2183234626),(322523,30,640089352905572771,1,6,35685441),(322537,30,40755614231150665,1,7,2249265188),(322549,30,344941524827352589,1,7,1210091585),(322559,30,484182000491208335,1,6,68193313),(322573,30,183514029244945909,1,7,2183201858),(322583,30,129086799992329655,1,7,1109427265),(322607,30,462505217789910623,1,6,35685441),(322613,30,147368558488497101,1,7,1141934113),(322627,30,310972070789497915,1,6,101780516),(322633,30,142352558989965289,1,7,2215710754),(322649,30,282861678836944601,1,6,34669602),(322669,30,400148593058449045,1,6,68226082),(322709,30,215542357669554797,1,6,35685505),(322727,30,69151492675819559,1,7,3255895074),(322747,30,257695691466220483,1,6,101812260),(322769,30,382684717580029601,1,6,38831169),(322783,30,303064085841866671,1,6,69240897),(322807,30,208200843418471639,1,6,70289505),(322849,30,459203056256525905,1,6,69241921),(322859,30,663264572907149267,1,6,34669602),(322877,30,357349645001904197,1,6,68194337),(322919,29,585655352151395687,1,6,68192289),(322963,29,394315189239674731,1,6,69240897),(322969,29,349281858809718169,1,6,35718211),(322997,29,637702675313763917,1,6,68193313),(322999,29,413865010591124503,1,6,68290594)]
def pmScanW311027_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(323003,29,351961799219473091,1,6,35685441),(323027,29,25621404949423403,1,7,1309706273),(323053,29,29396603873393941,1,7,1142982721),(323077,29,396269461090131325,1,6,101781539),(323083,29,135044686398161395,1,6,35718212),(323087,29,529331627669506175,1,6,34669603),(323123,29,589941210270476747,1,6,35685473),(323137,29,601102226486194993,1,6,102795329),(323207,29,532222055286746183,1,6,135301153),(323243,29,584347628594766419,1,6,34669602),(323249,29,425524935185156801,1,6,36734017),(323273,29,511043232153423209,1,6,35685441),(323333,29,221880698475835517,1,6,34669602),(323339,29,329666363392568051,1,6,68192289),(323369,28,534240869796300041,1,6,68192289),(323377,28,6022999410291265,1,7,1176539201),(323383,28,673856411247115927,1,5,1116194),(323413,28,233592175545487789,1,6,68226082),(323419,28,310999055529135139,1,6,35718211),(323467,28,333062414787356275,1,6,35718215),(323473,28,467664216627961825,1,6,35718211),(323507,28,532454101444365899,1,6,68192289),(323509,28,236699562052149325,1,6,68226082),(323537,28,389309931318234017,1,6,34669602),(323549,28,610832502220863653,1,6,34702370),(323567,28,349020783538319519,1,6,36734049),(323579,28,376967138918630531,1,6,36734017),(323599,28,293136731213955199,1,6,169904193),(323623,28,549098428628599975,1,6,101779491),(323647,28,84595642102021711,1,6,35751042),(323699,28,278718592454160779,1,6,34669604),(323707,28,20994181950853123,1,6,102795329),(323717,28,403597506815068925,1,6,34669603),(323759,28,551040757631833055,1,5,2131009),(323767,28,358685714557084951,1,6,69240961),(323789,28,102027180210592565,1,6,34669602),(323797,28,396211624057259053,1,6,269748259),(323803,28,220777457785357987,1,6,69240961),(323819,27,593231992036228115,1,6,68197409),(323837,27,636134091405529733,1,5,1147940),(323879,27,236792008532601767,1,6,68192289),(323903,27,416068020860063567,1,6,34669602),(323923,27,155257818573029803,1,6,71338049),(323927,27,607951432307388023,1,5,1246243),(323957,27,404191786651449485,1,6,135302177),(323987,27,328451758104421739,1,6,34669602)]
def pmScanW311027_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(324053,27,243728219930004269,1,6,34669602),(324067,27,492131809285466011,1,5,1148962),(324089,27,180525381786053945,1,6,34669602),(324097,27,191217043154058097,1,6,72387649),(324113,27,186827397541143905,1,6,34669603),(324119,27,94372448152303031,1,6,34669602),(324179,27,357992101831860395,1,5,2131009),(324209,27,401382452263648001,1,5,1083425),(324217,27,136814005137837241,1,6,35751010),(324223,27,674048031774461455,1,5,1116195),(324239,27,32284008548889599,1,6,34669604),(324293,27,290655766267107005,1,6,101746721),(324299,27,25315286497945907,1,6,68192289),(324319,26,245092372530804655,1,6,69242945),(324329,26,613351787440128329,1,5,2131009),(324397,26,533879798079633877,1,5,1117218),(324403,26,59249998578328267,1,6,35718274),(324419,26,334650759613958459,1,6,34669604),(324427,26,229393050739578547,1,6,68227106),(324439,26,8652038148729463,1,6,69240897),(324449,26,11755055299027985,1,6,68196385),(324469,26,480954243592058509,1,5,2163780),(324473,26,457656018515282873,1,5,1115170),(324497,26,2643465724738529,1,6,68192289),(324503,26,644572443585204791,1,5,1180706),(324517,26,24331314227714269,1,6,68225058),(324523,26,40178774385126739,1,6,35718210),(324529,26,622637173135164865,1,5,2163778),(324557,26,520764617771163701,1,5,2131041),(324587,26,465481016219031827,1,5,3179585),(324589,26,264464850962659093,1,5,1214498),(324593,26,169693125880508801,1,6,68192289),(324617,26,527624701240326185,1,5,1084449),(324637,26,269484674799959653,1,6,136349761),(324673,26,638497665998523697,1,5,2163810),(324697,26,252268388165635801,1,5,1214498),(324707,26,631160273676253979,1,5,1083425),(324733,26,365589265211704069,1,5,2133057),(324743,26,321178472553483335,1,5,2131009),(324757,26,456859786456917613,1,5,2132033),(324763,26,509610837413826787,1,5,1116194),(324799,26,678033432433774543,1,5,2132033),(324809,26,323579487561049961,1,5,1115170),(324839,25,152321100121929191,1,6,34669602),(324847,25,588339547861386655,1,5,2163779),(324869,25,273969250275896957,1,6,34669602),(324889,25,231261296865068569,1,5,2163779),(324893,25,244791260703420773,1,6,68192289),(324949,25,336513774226166701,1,5,3180609),(324953,25,553955826969210329,1,5,1084449),(324977,25,414141961943627777,1,5,3179585),(324979,25,674254761988433035,1,5,2163778)]
def pmScanW311027_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(325019,25,180709272933015011,1,5,3179585),(325027,25,84333964999895515,1,6,202443812),(325043,25,469286546463767627,1,5,1083425),(325063,25,209120611951623943,1,5,3212354),(325079,25,617159082885106679,1,5,1083425),(325093,25,5312453055117469,1,6,69241921),(325133,25,392855612790799349,1,5,2131009),(325153,25,239313703731735889,1,5,2133057),(325163,25,163569106739413715,1,5,1083425),(325187,25,664698946440115259,1,5,1115170),(325189,25,70358346043739965,1,5,1117218),(325217,25,103012772143517969,1,5,1083425),(325219,25,103816267655587099,1,5,2132033),(325229,25,359570225935491221,1,5,1083425),(325307,25,41048045306406851,1,5,1083425),(325309,25,384353168814490309,1,5,1116200),(325343,25,452915103392130479,1,5,1084449),(325349,25,88624016873105309,1,5,1083425),(325439,24,669421050439069007,1,5,1083425),(325447,24,85079397178303879,1,5,3212418),(325463,24,652458846527050871,1,5,1147938),(325477,24,551294947812412189,1,5,6358114),(325513,24,572493449009372329,1,5,2163778),(325517,24,570230503163406965,1,5,1115171),(325537,24,326968436565795793,1,5,2132033),(325597,24,380371519700552869,1,5,4260994),(325607,24,468253205013618407,1,5,1086497),(325643,24,602344415189603315,1,5,1115171),(325667,24,556527529890916187,1,4,33857),(325673,24,69764326772175881,1,5,1147938),(325693,24,31185031165176133,1,5,3180609),(325709,24,636550042475482037,1,4,66594),(325723,24,202101499074464035,1,5,1116195),(325729,24,548397346876034833,1,5,1148962),(325747,24,263352196728953227,1,5,3181633),(325769,24,580278086992618409,1,4,34849),(325777,24,214944859166484193,1,5,2132033),(325783,24,56572772189955895,1,5,2132033),(325807,24,48058179766147039,1,5,4261154),(325813,24,468740852928088909,1,5,2134081),(325849,24,141351444708876889,1,5,1116195),(325877,24,504437302206022925,1,4,35873),(325883,24,181175600492552579,1,5,2131009),(325889,24,48779099791795313,1,5,2131009),(325939,24,442616827030390987,1,4,67618),(325943,24,331247275159384727,1,5,1083425),(325957,24,227980826401397821,1,5,1148962),(325987,24,351115712699418139,1,5,3180641),(325993,24,638180459833377481,1,4,34881),(325999,23,673774344251923231,1,4,66626)]
def pmScanW311027_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(326023,23,494145118226829127,1,5,2132161),(326057,23,652302188227588745,1,4,35873),(326063,23,240325904177262815,1,5,2131009),(326083,23,46490197412985019,1,5,2163778),(326087,23,213060896718747911,1,5,1083425),(326099,23,679527256492241195,1,4,66594),(326113,23,59633084542248337,1,5,1116194),(326143,23,383196271800876175,1,5,2132033),(326147,23,160869100159869563,1,5,1083425),(326149,23,579346201858355581,1,4,67618),(326153,23,175444523361944105,1,5,1083425),(326189,23,308058509310281429,1,5,1083425),(326203,23,3617557515260995,1,5,2132033),(326219,23,572424198107665331,1,4,34849),(326309,23,179683146683918813,1,5,1147938),(326323,23,575303865664830283,1,4,67618),(326353,23,331746223855726753,1,5,3180609),(326437,23,615268784315065693,1,4,133155),(326449,23,278311918114317889,1,5,2132033),(326479,23,622794933137284927,1,4,66658),(326497,23,486635454618205201,1,4,100386),(326503,23,358421995221174631,1,4,100386),(326539,23,544792895848883827,1,4,34913),(326549,23,170999087070491501,1,5,1115170),(326567,23,156759271467951911,1,5,1147938),(326597,23,528130972926841277,1,4,33857),(326609,23,514491456655667105,1,4,36897),(326617,23,16454677486141273,1,5,2196550),(326633,23,180447147044190281,1,5,2131009),(326657,22,24933745995174257,1,5,3179585),(326659,22,73789692107452027,1,5,1116194),(326687,22,683158152814429295,1,4,66595),(326693,22,563407456656733277,1,4,66594),(326707,22,357196605422038987,1,5,1117218),(326737,22,536994200984348449,1,4,66658),(326773,22,499926867921174925,1,4,34881),(326779,22,180634689698194435,1,5,2163778),(326863,22,667928499627620287,1,4,66690),(326867,22,554452679988345899,1,4,33889),(326869,22,240740672534883373,1,5,2294850),(326903,22,221431805921966807,1,5,1115170),(326923,22,294685040768950003,1,5,5277761),(326939,22,89286759043825763,1,5,2131009),(326947,22,415383008168385115,1,4,41025),(326983,22,223992827842875271,1,5,1247266),(326993,22,417039226168944161,1,4,197666)]
def pmScanW311027_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(327017,22,293258468676929225,1,4,35873),(327023,22,288362473102624031,1,4,197666),(327059,22,288222652374619499,1,4,34849),(327079,22,78227886711917863,1,5,1148962),(327127,22,666836291714440183,1,4,100388),(327133,22,606432421822718629,1,4,71714),(327163,22,555087803916749443,1,4,34881),(327179,22,618372978890913779,1,4,66595),(327193,22,662188980161488153,1,4,34881),(327203,22,15028330639121243,1,5,1083425),(327247,22,267326006564572735,1,4,35905),(327263,22,399825393542415407,1,4,66594),(327277,22,572412969701980309,1,4,66658),(327289,22,194247266397870265,1,4,66626),(327317,22,455523905133282413,1,4,33857),(327319,22,181172536872317239,1,5,2163779),(327337,22,308296582609491337,1,4,66626),(327343,21,214703610384644575,1,5,1116195),(327347,21,558981984346458443,1,4,34849),(327407,21,149571163794866591,1,5,1147938),(327409,21,213985013172663937,1,5,2163810),(327443,21,204058165786244075,1,5,1083425),(327463,21,373115855564765095,1,4,67619),(327469,21,103006826773352917,1,5,2132097),(327473,21,322231012927996481,1,4,132130),(327479,21,62987923998386327,1,5,1115170),(327493,21,220420252073740861,1,5,1148962),(327499,21,543865511717888179,1,4,34881),(327529,21,21619027180561609,1,5,2132033),(327553,21,268460544457967089,1,4,68642),(327557,21,610455112201981949,1,4,66594),(327583,21,536553370531162351,1,4,34881),(327619,21,626249323828761787,1,4,66722),(327647,21,307959490609256111,1,4,164898),(327667,21,76077618145028107,1,5,3212354),(327689,21,309324711471430697,1,4,33985),(327707,21,351483122704322915,1,4,33857),(327737,21,526909735558444793,1,4,99363),(327739,21,336977571420692035,1,4,35905),(327757,21,670393650170976181,1,4,99426),(327779,21,113915629914405659,1,4,66595),(327799,21,671500296448870231,1,4,66626),(327809,21,20126237686568177,1,4,33985),(327823,21,185559759903322111,1,4,100386),(327827,21,145151326376752235,1,4,33857),(327829,21,139938376251720301,1,4,67618),(327869,21,402880075896351941,1,4,66594),(327889,21,542569139707497121,1,4,67618),(327917,21,344834085840117269,1,4,33889),(327953,21,575934508359886433,1,4,33857),(327967,21,361002972354160495,1,4,35905),(327983,21,554535758063904095,1,4,33857)]
def pmScanW311027_19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(328037,21,20530116199307549,1,4,33889),(328067,21,160692498916909307,1,4,37921),(328093,20,502586248832879845,1,4,67619),(328103,20,146055080026482983,1,4,66594),(328109,20,583678097513200469,1,4,34849),(328127,20,51617318047136975,1,5,1115176),(328129,20,17140974076172209,1,5,2163779),(328177,20,103326905461707649,1,4,67618),(328213,20,650507303752834285,1,4,66627),(328243,20,367417260242985931,1,4,34881),(328249,20,613847818958992633,1,4,197698),(328277,20,19219324649664173,1,4,99363),(328283,20,51772065716051747,1,4,33985),(328303,20,415976791752010783,1,4,66626),(328327,20,332343123888132679,1,4,66658),(328333,20,545768687149875061,1,4,34881),(328373,20,94696718713036109,1,4,39969),(328379,20,82381888400560067,1,4,34849),(328397,20,488682741446734133,1,4,33857),(328429,20,401132964754898965,1,4,68642),(328439,20,346483961768067287,1,4,33953),(328513,20,680912720212569649,1,3,9281),(328519,20,653847100870687111,1,3,2113),(328543,20,417897824484710191,1,4,100386),(328579,20,20950306940991739,1,4,66627),(328589,20,318467955286214261,1,4,34849),(328619,20,577007286342677843,1,3,2081),(328633,20,604897212859497337,1,3,2241),(328639,20,76289884804377295,1,4,35905),(328667,20,603354211703647139,1,3,1281),(328687,20,347879926170760351,1,4,100386),(328753,20,351589524613160257,1,4,66658),(328787,20,351334511912430251,1,4,34849),(328789,20,404624418044540077,1,4,34945),(328813,20,468218431019760277,1,4,66690),(328829,20,556931314161657605,1,3,1058),(328837,20,632041977628423933,1,3,2113),(328849,20,340314784156535521,1,4,67618),(328883,20,11969435247826763,1,4,34849),(328897,20,437318258791908529,1,4,34945),(328919,19,437838430498330871,1,4,34849)]
def pmScanW311027_20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(329009,19,377474722728938561,1,4,34849),(329027,19,94939063995220283,1,4,99363),(329053,19,366346556843364133,1,4,67618),(329059,19,253120383404876827,1,4,35041),(329083,19,94796674994568451,1,4,99394),(329089,19,237058280164581361,1,4,66626),(329123,19,181787509555196891,1,4,34849),(329143,19,230973195656589847,1,4,66690),(329167,19,101733953151956671,1,4,34913),(329177,19,32833039981141337,1,4,35873),(329207,19,273822086261270999,1,4,33889),(329209,19,487792516930289977,1,4,34913),(329233,19,223488082585260385,1,4,66628),(329243,19,643150890739479395,1,3,2081),(329257,19,141544998446818825,1,4,66627),(329269,19,510252803454028237,1,3,2082),(329293,19,95635216374214069,1,4,66626),(329297,19,7566344163712289,1,4,33889),(329299,19,662055293607692971,1,3,1090),(329317,19,437997498773712925,1,4,69667),(329333,19,325808341105747853,1,4,66594),(329347,19,460199831694457339,1,4,35137),(329387,19,611433799204631123,1,3,2081),(329419,19,528091748529048883,1,3,1090),(329473,19,238630384603788913,1,4,34881),(329489,19,495699878858788961,1,3,2081),(329503,19,382002720537222511,1,4,100386),(329557,19,226328384472915373,1,4,34881),(329587,19,254422313135571595,1,4,69667),(329627,19,588121352855945699,1,3,1058),(329629,19,409332090214534885,1,3,3137),(329639,19,681937820957102375,1,3,1058),(329657,19,490469308207376249,1,3,2081),(329663,19,214831475530585295,1,4,34849),(329677,19,614542513391126581,1,3,2082),(329683,19,522866392384621867,1,3,2082),(329717,19,305748397955855885,1,3,1061),(329723,19,448088285807952515,1,3,1089),(329773,19,48804372164648149,1,4,36929),(329779,19,350824113491931595,1,3,1090),(329789,19,60901563665772869,1,4,66596),(329803,19,483942496026963379,1,3,1090),(329863,18,531518574756617287,1,3,2082),(329867,18,195178546687225715,1,4,33857),(329873,18,620141072803636961,1,3,1089),(329899,18,325136627159475283,1,4,164930),(329947,18,144340486103728291,1,4,132194),(329957,18,290600336547247517,1,4,66594),(329969,18,33179042666151041,1,4,66594),(329977,18,412099208637738553,1,4,100388),(329993,18,267480688612535081,1,4,34849),(329999,18,393361816832319359,1,4,66595)]
def pmScanW311027_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(330017,18,649024867812182609,1,3,1058),(330019,18,52591721046864475,1,4,66626),(330047,18,286944443423937359,1,4,34849),(330053,18,485642063381269565,1,3,2081),(330067,18,270826212547507627,1,4,68642),(330097,18,119521310375076865,1,4,70691),(330103,18,7249972817763415,1,4,67619),(330133,18,232932004621350253,1,4,66626),(330139,18,58190606956586467,1,4,67618),(330167,18,384040781315043863,1,3,2081),(330199,18,365716322651144695,1,3,5185),(330203,18,315820948000873379,1,4,33857),(330217,18,366328207028015689,1,3,2145),(330227,18,689837826835709963,1,3,2081),(330229,18,161044909262573581,1,4,34881),(330287,18,362004878190137951,1,3,1058),(330313,18,458208330441761257,1,3,1122),(330329,18,55719566266925273,1,4,99362),(330347,18,44496470842333331,1,4,33889),(330383,18,566903199378803711,1,3,2081),(330389,18,270261779326738541,1,3,1089),(330409,18,8426321880125833,1,4,34881),(330413,18,581185810581669461,1,3,1058),(330427,18,114871354315864003,1,4,99395),(330433,18,124186946775244465,1,4,66630),(330439,18,91437294145448455,1,4,35905),(330469,18,362488222179226525,1,3,1090),(330509,18,533312872626261749,1,3,1089),(330557,18,273451954612946501,1,3,1153),(330563,18,154111857952543547,1,4,34849),(330587,18,411941183320032803,1,3,1089),(330607,18,608993088758474527,1,3,3106),(330623,18,47862682865156879,1,4,33857),(330643,18,340483246327901035,1,3,2084),(330679,18,154311287342374423,1,3,1090),(330683,18,405559938545729219,1,3,1089),(330689,18,362543673406729649,1,3,2081),(330697,18,431468712132339817,1,3,5185),(330703,18,227248220295686335,1,3,2113),(330719,18,467916346827506351,1,3,1089),(330749,18,376844942660827013,1,3,1089),(330767,18,401934133504785023,1,3,1060),(330787,17,650855850853909339,1,3,2177),(330823,17,455300215376375431,1,3,1090),(330839,17,34959664358663543,1,4,99362),(330853,17,1655069162127901,1,4,99394),(330857,17,109253497920915401,1,4,99362),(330859,17,586015810169901715,1,3,1090),(330887,17,275324310753921095,1,3,1059),(330899,17,143339304213806699,1,4,33857),(330907,17,205672835613093091,1,3,1122),(330917,17,296667921295535069,1,3,1121),(330943,17,233933596663453135,1,4,34881),(330983,17,323492949704850407,1,3,1121),(330997,17,293007442886586637,1,3,10274)]
def pmScanW311027_22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(331013,17,456492912323025533,1,3,1089),(331027,17,360047049758255083,1,3,2084),(331043,17,230624689192874075,1,3,1089),(331063,17,547349449579851415,1,3,1094),(331099,17,664022936030710819,1,3,2083),(331127,17,193508415729408599,1,3,1058),(331147,17,124168949782639219,1,4,67618),(331153,17,312787217028280801,1,3,2082),(331159,17,46574453441375287,1,4,67618),(331183,17,257705247535689439,1,3,1090),(331207,17,473244747132947719,1,3,2082),(331217,17,385055742449638817,1,3,1089),(331249,17,15730302543017857,1,4,67618),(331259,17,417080841032002691,1,3,1058),(331277,17,419431708535729141,1,3,1153),(331307,17,198742634397414611,1,3,1058),(331319,17,3873309597304727,1,4,34849),(331333,17,250468645757667133,1,3,1090),(331337,17,481446139707831785,1,3,4129),(331349,17,410844903896323757,1,3,2081),(331369,17,652699570912705993,1,3,1090),(331399,17,303278883262040647,1,3,2082),(331489,17,544307576274616465,1,3,3137),(331519,17,630560918501681551,1,3,2082),(331523,17,420810222699838331,1,3,1089),(331537,17,218665042092140641,1,3,1122),(331543,17,287169714033856183,1,3,2082),(331547,17,277080770794751075,1,3,1060),(331553,17,665444730056631377,1,3,1058),(331579,17,411028427040965443,1,3,2113),(331589,17,332232430045617725,1,3,1089),(331603,17,14677160426666923,1,3,2082),(331609,17,274738061991310297,1,3,2082),(331613,17,443192735316320549,1,3,3105),(331663,17,459123887636746495,1,3,2113),(331693,17,295204331314421077,1,3,1122),(331697,17,310326630145862081,1,3,2081),(331739,17,457563834776304035,1,3,1089),(331753,17,294069718715145289,1,3,1090),(331769,17,607627363158343481,1,3,2081),(331777,17,219262473886072177,1,3,1090),(331819,17,301254383489513683,1,3,1090),(331883,16,540579699667065491,1,3,1058),(331889,16,636504912720264449,1,3,2081),(331897,16,163829244139945657,1,3,4130),(331907,16,248323195807180283,1,3,2081),(331909,16,698047011002510077,1,3,2145),(331937,16,527002989627185873,1,3,2081),(331943,16,553378552826983463,1,3,1089),(331957,16,135443451326450509,1,3,2082),(331967,16,364890437522224079,1,3,1058),(331973,16,190596716394417341,1,3,1089),(331999,16,322763425328270767,1,3,1154)]
def pmScanW311027_23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(332009,16,112747140857381705,1,3,1058),(332069,16,224623470099744605,1,3,1058),(332099,16,543213938389405499,1,3,2081),(332117,16,363345940597998509,1,3,1058),(332147,16,577784775567264395,1,3,1059),(332159,16,575988711359025935,1,3,1089),(332183,16,85462179275315255,1,3,2081),(332203,16,395916382355309395,1,3,2083),(332219,16,188237668610369219,1,3,1089),(332273,16,672461421913531265,1,3,1089),(332287,16,146252995647987343,1,3,2083),(332303,16,273834682672927871,1,3,1089),(332309,16,152467148296644845,1,3,3105),(332317,16,473347340687209573,1,3,2083),(332393,16,410847900013208009,1,3,3105),(332399,16,18483410772964895,1,3,3105),(332447,16,53263479783024623,1,3,1060),(332467,16,689606253820391755,1,2,67),(332477,16,261777692317423301,1,3,1058),(332489,16,197398834832681321,1,3,2081),(332509,16,208663290361221541,1,3,2082),(332513,16,562278627950156945,1,3,1089),(332567,16,109869774312372407,1,3,4129),(332569,16,80912118368741401,1,3,1090),(332573,16,187352526200958821,1,3,1089),(332617,16,509274074187837673,1,3,2113),(332623,16,17867088407459647,1,3,2145),(332687,16,563037370695552767,1,2,65),(332699,16,683358290128772579,1,2,65),(332729,16,344794331303078777,1,3,1058),(332743,16,181176071343604999,1,3,3106),(332749,16,8242897982873653,1,3,1090),(332803,16,481585762625797243,1,3,2113),(332873,16,383501142347689961,1,3,1089),(332887,16,473252561769457015,1,3,3108),(332903,16,6213701856678503,1,3,1089),(332933,16,425221851145475837,1,3,2081),(332947,16,56812208780845675,1,3,3107),(332987,16,419415538628109251,1,3,1058),(332989,16,405255502151905477,1,3,2082),(332993,16,108921323330303153,1,3,1089)]
def pmScanW311027_24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(333023,16,663609024588002735,1,2,65),(333029,16,467623178131099037,1,2,97),(333049,16,182002150143961657,1,3,2177),(333097,15,485112808879843081,1,3,2209),(333107,15,643749918082139339,1,2,34),(333139,15,566687912960820139,1,2,68),(333197,15,449115005145586805,1,3,5153),(333209,15,636565551590020505,1,2,33),(333227,15,425733460685048147,1,3,1089),(333233,15,219467048929584065,1,3,2081),(333253,15,608205300452805565,1,2,67),(333269,15,129931844724562733,1,3,2081),(333283,15,60808120826397595,1,3,1091),(333287,15,371504157597682919,1,3,1121),(333323,15,60443044073799155,1,3,1089),(333337,15,153501325817990425,1,3,3107),(333349,15,489046363056653917,1,2,97),(333367,15,161739227576779159,1,3,2082),(333419,15,510964871903949971,1,2,65),(333427,15,265986726378104203,1,3,2113),(333433,15,2132650948241593,1,3,2113),(333449,15,530459012986248617,1,3,1058),(333457,15,490674092893837537,1,2,34),(333479,15,105111777850162727,1,3,1121),(333493,15,419826196816190797,1,3,2082),(333497,15,621875541817501817,1,2,34),(333503,15,407275666699113935,1,3,2081),(333517,15,520507860097211701,1,3,2145),(333533,15,248111558017064357,1,3,1058),(333539,15,177741788156731547,1,3,2081),(333563,15,276530447024823683,1,3,1058),(333589,15,546223873063251949,1,2,35),(333623,15,314740676300780183,1,3,1058),(333647,15,293813455644783935,1,3,1089),(333673,15,377393104863327433,1,3,2113),(333679,15,151270949788578079,1,3,2113),(333713,15,122990186192947169,1,3,1058),(333737,15,510239540063616137,1,2,34),(333757,15,637335222775650757,1,2,34),(333769,15,505927317428540521,1,3,2113),(333779,15,142330989034783019,1,3,1089),(333787,15,48345777331314595,1,3,1091),(333793,15,121239093284054929,1,3,3137),(333857,15,257359019165789009,1,3,2081),(333923,15,419232018708528923,1,3,2081),(333959,15,314311342286544455,1,3,1058),(333973,15,62469409406685805,1,3,1091),(333989,15,619916097684557789,1,2,65),(333997,15,350640137734419541,1,3,1122)]
def pmScanW311027_25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(334043,15,271532861774974115,1,3,2081),(334049,15,518169039416948369,1,2,65),(334057,15,426265369359661897,1,3,1090),(334093,15,558391345119316213,1,2,66),(334099,15,609326461755516907,1,2,97),(334127,15,696520655532142943,1,2,35),(334133,15,255384326401560269,1,3,1058),(334157,15,329135898773246645,1,3,4129),(334177,15,359704006962404881,1,3,2082),(334183,15,373418358478729063,1,2,65),(334189,15,348467541779178901,1,3,2113),(334199,15,267470940015452759,1,3,1089),(334247,15,112208940675010343,1,3,1089),(334289,15,505589884550451617,1,2,33),(334297,15,318861438175725913,1,2,35),(334319,15,668372328929200799,1,2,33),(334379,15,7242554734409939,1,3,1062),(334387,15,22390711472600011,1,3,1154),(334393,15,54956198975036665,1,3,1091),(334403,14,471140161009393211,1,2,65),(334423,14,155600027476589431,1,3,2082),(334427,14,284521841095726883,1,3,2081),(334429,14,211857247116627493,1,3,1090),(334487,14,313826904617882423,1,3,2081),(334493,14,413066160057918437,1,2,289),(334507,14,145961640360656467,1,3,3137),(334513,14,77656060502122177,1,3,2145),(334547,14,108154598742590507,1,3,1058),(334549,14,86341816665390637,1,3,1122),(334603,14,189083073464764147,1,3,1122),(334619,14,273430438365999203,1,3,1089),(334637,14,404604685053104597,1,2,65),(334667,14,589764417807155891,1,2,33),(334693,14,318433361832846109,1,3,6178),(334717,14,80336031343345669,1,3,1122),(334753,14,533527113905405905,1,2,68),(334759,14,602618911396536103,1,2,66),(334787,14,541877351521907387,1,2,65),(334793,14,443597760250007657,1,2,34),(334843,14,638804756021470339,1,2,65),(334877,14,187951925956990565,1,3,3105),(334889,14,42394958740643849,1,3,2081),(334897,14,273588844762019137,1,3,1090),(334963,14,346038566149609867,1,2,34),(334973,14,543188108680388357,1,2,33),(334987,14,125356832332350835,1,3,1094)]
def pmScanW311027_26 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(335009,14,66678378974105297,1,3,2081),(335029,14,524196153254989645,1,2,66),(335033,14,188324184973310585,1,3,1089),(335047,14,656028472574200327,1,2,34),(335057,14,576615010434608801,1,2,97),(335089,14,598823878670854273,1,2,66),(335107,14,430613356885742971,1,2,34),(335113,14,383718450018293545,1,2,35),(335117,14,293472092144990453,1,2,33),(335123,14,108364503009645035,1,3,1059),(335149,14,38696188935397333,1,3,2113),(335173,14,490426746247517245,1,2,38),(335207,14,472994497036368743,1,2,37),(335213,14,331438841308999061,1,3,1089),(335249,14,282723582601671137,1,3,1058),(335299,14,520176991442812603,1,2,65),(335323,14,52828818960953251,1,3,1090),(335347,14,262004205031454731,1,2,97),(335383,14,267052305857547703,1,2,34),(335417,14,652190331775613177,1,2,65),(335429,14,47724538129018685,1,3,1089),(335449,14,164099269771730137,1,3,2082),(335453,14,168893551882938917,1,3,1058),(335459,14,390713675232457499,1,2,65),(335473,14,204583031395753729,1,2,66),(335477,14,215473779879453581,1,2,33),(335507,14,323510437467485291,1,2,161),(335519,14,287264622047041007,1,2,34),(335527,14,449721019361741863,1,2,68),(335557,14,521969440729715389,1,2,130),(335579,14,330787464089609891,1,2,34),(335633,14,75429110853990497,1,3,2081),(335653,14,199283792479512925,1,2,65),(335663,14,678107546362184543,1,2,33),(335669,14,168343810006752461,1,2,65),(335689,14,38802697320160489,1,3,2113),(335719,14,561501137982684007,1,2,34),(335729,14,98652146913177089,1,3,2081),(335743,14,336099767889958159,1,2,34),(335747,14,74650859876009723,1,3,2081),(335807,14,640723366000116431,1,2,97),(335809,14,605889965148346801,1,2,65),(335843,14,418534116512605595,1,2,65),(335857,14,39401275586319745,1,3,1092),(335879,14,106632434458889927,1,2,33),(335893,14,498586936523879149,1,2,65),(335897,13,129106736425259801,1,3,1121),(335953,13,46375589833634593,1,3,1090),(335957,13,349686271632688301,1,2,34),(335999,13,257050957030724111,1,2,34)]
def pmScanW311027_27 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(336059,13,413757609488024003,1,2,33),(336079,13,519868911165897151,1,2,66),(336103,13,666624044032749031,1,2,34),(336143,13,512391639342652799,1,2,34),(336157,13,388854718398675301,1,2,34),(336163,13,115897148328334939,1,3,1090),(336199,13,209449127842305415,1,2,66),(336223,13,5627236042836271,1,3,2113),(336227,13,313000650185563163,1,2,33),(336247,13,572378602853017687,1,2,66),(336263,13,355293515350675271,1,2,33),(336307,13,191458862890829899,1,2,98),(336317,13,147152045665051589,1,3,1121),(336353,13,89889279452814737,1,3,1153),(336373,13,473120381446281229,1,2,65),(336397,13,50257573482147829,1,3,2082),(336403,13,161127138125376235,1,3,2113),(336419,13,596349806126670683,1,2,34),(336437,13,488821264145848781,1,2,129),(336499,13,634744191782783371,1,2,66),(336503,13,446884767005338967,1,2,34),(336527,13,237865255064856575,1,2,35),(336529,13,438445378005290209,1,2,36),(336563,13,647344322093375819,1,2,33),(336577,13,563316990405691057,1,2,66),(336587,13,119516278389728051,1,2,225),(336593,13,648992405748000929,1,2,65),(336599,13,536763520842691319,1,2,33),(336613,13,429916887655871389,1,2,34),(336643,13,693022417187598715,1,2,65),(336649,13,99584110976764201,1,3,2082),(336653,13,468156953666877173,1,2,33),(336667,13,147289535136650851,1,2,130),(336683,13,409846716085899731,1,2,34),(336689,13,276463155329687105,1,2,34),(336703,13,548720082590453071,1,2,65),(336727,13,48575117110132855,1,3,4161),(336767,13,41809087280673551,1,3,1121),(336769,13,321085211725144561,1,2,65),(336773,13,531291527916526589,1,2,65),(336793,13,541342757224736665,1,2,35),(336803,13,54576628590770651,1,3,1089),(336823,13,431643923012662807,1,2,34),(336829,13,111981870146339269,1,3,1091),(336857,13,544013984950024025,1,2,33),(336863,13,301076003520317615,1,2,33),(336887,13,29095389668462039,1,3,1121),(336899,13,561440201031526523,1,2,33),(336929,13,197041211763081041,1,2,34),(336977,13,304405311652085537,1,2,34),(336983,13,248100874332132215,1,2,65),(336989,13,639930260259337253,1,2,34)]
def pmScanW311027_28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(337013,13,499612095676266893,1,2,34),(337039,13,484323618982498303,1,2,66),(337049,13,131145864068920985,1,2,34),(337069,13,221133684968042581,1,2,66),(337097,13,396099605438717801,1,2,33),(337153,13,326486996117829745,1,2,65),(337189,13,83211305830682461,1,2,65),(337213,13,296365437654900805,1,2,65),(337217,13,420039207550938161,1,2,97),(337223,13,540497713729752455,1,2,35),(337277,13,83071021404658181,1,2,161),(337279,13,192394751675795215,1,2,65),(337283,13,176290147192131323,1,2,34),(337313,13,75466888121775569,1,2,34),(337327,13,112911352452570847,1,2,65),(337339,13,24498644686237891,1,2,66),(337343,13,688376385462541007,1,2,97),(337349,13,531969144484580285,1,2,34),(337369,13,284864476794207577,1,2,98),(337397,13,334086536446802957,1,2,65),(337427,13,433824686373336299,1,2,34),(337453,13,650502808006870741,1,2,66),(337487,13,511182824581862975,1,2,35),(337489,13,147046756883156257,1,2,34),(337517,13,240426990747365525,1,2,65),(337529,13,478715911382919353,1,2,34),(337537,13,75890840136273649,1,2,98),(337543,13,226523639673628231,1,2,65),(337607,12,440966682417276935,1,2,35),(337609,12,477755272792747369,1,2,35),(337627,12,147179603658793123,1,2,65),(337633,12,502694217922750609,1,2,66),(337669,12,409793909664856189,1,2,67),(337697,12,236149697329630289,1,2,97),(337759,12,669072264780562735,1,2,66),(337817,12,582483591134770073,1,2,36),(337837,12,348442105815637333,1,2,35),(337853,12,562796357833146821,1,2,65),(337859,12,628413662188237499,1,2,36),(337867,12,641901466034298931,1,2,34),(337873,12,85008648038237089,1,2,66),(337903,12,66160963408749727,1,2,97),(337907,12,260513107684575755,1,2,33),(337949,12,380111804689482341,1,2,33),(337957,12,100748606637887581,1,2,129),(337969,12,591993589676136769,1,2,65),(337973,12,445155215766410189,1,2,34),(337999,12,553562870247983167,1,2,98)]
def pmScanW311027_29 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(338027,12,344500389405988499,1,2,34),(338119,12,18725596159432711,1,2,66),(338137,12,390708708838066777,1,2,65),(338153,12,141022089911837513,1,2,34),(338159,12,168758295070692767,1,2,161),(338167,12,649173202530236119,1,1,2),(338183,12,479664564502403015,1,2,65),(338197,12,65342035480366573,1,2,65),(338203,12,658846632005576803,1,2,65),(338207,12,224572828741252463,1,2,33),(338237,12,668194845428854853,1,1,1),(338263,12,452308419978636919,1,2,66),(338267,12,340266726491716643,1,2,33),(338279,12,80176251577880423,1,2,33),(338287,12,622736616851104543,1,2,37),(338293,12,652582938639437965,1,2,67),(338309,12,266682654327180797,1,2,193),(338323,12,350737099753838443,1,2,34),(338347,12,10530154649468755,1,3,3137),(338369,12,6682950704590769,1,3,2081),(338383,12,175896107802607807,1,2,129),(338389,12,708892119886146349,1,2,65),(338407,12,70958336554466023,1,2,41),(338413,12,249044576048391445,1,2,65),(338449,12,298816094586666337,1,2,97),(338473,12,137074112874740233,1,2,65),(338497,12,94044587528206129,1,2,97),(338543,12,570727698181040159,1,2,34),(338567,12,354091009648120391,1,2,33),(338573,12,605074390911746933,1,2,34),(338579,12,685294817386295915,1,1,1),(338609,12,418769128267517633,1,2,33),(338659,12,307860304695919771,1,2,34),(338669,12,501891378120366101,1,2,65),(338683,12,177196092050480515,1,2,67),(338687,12,205163638784241551,1,2,33),(338707,12,386927706891126763,1,2,35),(338747,12,298039449866391875,1,2,65),(338753,12,494311428772742705,1,2,35),(338777,12,118827224451485657,1,2,34),(338803,12,165548834083441291,1,2,34),(338839,12,554964938833059895,1,1,1),(338867,12,519201622954872395,1,2,35),(338893,12,365609492648278069,1,2,66),(338909,12,427892516529984677,1,2,34),(338959,12,602916290531426431,1,1,1),(338993,12,57480296308806977,1,2,33),(338999,12,212922463482893207,1,2,193)]
def pmScanW311027_30 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(339023,12,288694065908240447,1,2,97),(339049,12,37625000449617865,1,2,66),(339103,12,305212427350677487,1,2,98),(339107,12,362195670015674075,1,2,65),(339127,12,129985064308448023,1,2,35),(339139,12,501268374570088891,1,2,66),(339173,12,38204050292896157,1,2,33),(339187,12,220209213825824011,1,2,34),(339223,12,363060296762331319,1,2,66),(339239,12,310793867146974119,1,2,35),(339247,12,367524196449205087,1,2,66),(339257,12,356140090160472569,1,2,161),(339289,12,586158413244407257,1,1,2),(339307,12,275990651655632275,1,2,65),(339323,12,655472530793680643,1,1,1),(339373,12,251682914582668117,1,2,130),(339413,12,20966129848752941,1,2,33),(339433,12,6821137695364681,1,2,66),(339467,12,657983569569755123,1,1,1),(339517,12,125411255382892357,1,2,34),(339527,12,317174452276725383,1,2,65),(339539,12,227407923411876011,1,2,33),(339583,11,13598870140836367,1,2,98),(339589,11,509939630173744381,1,2,66),(339617,11,588507070058241233,1,2,33),(339637,11,71362582294138189,1,2,98),(339649,11,91788673100430001,1,2,66),(339653,11,704773483589705405,1,1,1),(339659,11,395885297874356531,1,2,34),(339673,11,270201119374988377,1,2,194),(339679,11,271669381212408751,1,2,66),(339707,11,368045110770469763,1,2,36),(339727,11,435928012378886527,1,2,66),(339749,11,692959421221313885,1,1,2),(339769,11,564647918433579001,1,1,1),(339799,11,140931772231428727,1,2,97),(339817,11,52789957579531465,1,2,65),(339827,11,259280127763109003,1,2,65),(339839,11,131345989050891023,1,2,33),(339863,11,626267241318274103,1,1,2),(339887,11,25376826056773343,1,2,65),(339943,11,303189641232703207,1,2,34),(339959,11,468602638722228695,1,2,33)]
def pmScanW311027_31 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(340007,11,671637189769599143,1,1,1),(340027,11,178757118835264579,1,2,98),(340037,11,20126484929753405,1,2,37),(340049,11,250328216522965793,1,2,33),(340057,11,545750466556064473,1,2,35),(340063,11,217703551693376047,1,2,97),(340073,11,290905513149754313,1,2,33),(340079,11,503627180469489695,1,2,34),(340127,11,593368172275830767,1,1,1),(340129,11,271544492588489425,1,2,65),(340169,11,189234394501579625,1,2,65),(340183,11,127538229827079415,1,2,65),(340237,11,151307100730401013,1,2,65),(340267,11,229662144533128147,1,2,66),(340283,11,548676263014693187,1,2,33),(340297,11,430425354086652649,1,2,97),(340337,11,610918220186991617,1,1,1),(340339,11,482786642380371595,1,1,2),(340387,11,114207682579252699,1,2,98),(340393,11,362262177525977737,1,2,97),(340409,11,150899968067933561,1,2,33),(340429,11,16479029679575605,1,2,66),(340447,11,31616035972838575,1,2,36),(340477,11,402551230319676805,1,2,67),(340519,11,370688934327477415,1,2,65),(340559,11,495612371573610047,1,1,2),(340573,11,285424089205314085,1,2,65),(340577,11,160134776834266385,1,2,35),(340583,11,355965707397893735,1,2,33),(340619,11,233994723680987507,1,2,34),(340633,11,321927626775937177,1,2,98),(340643,11,111910243503015131,1,2,33),(340657,11,103821157647189697,1,2,66),(340687,11,568934708622841279,1,1,1),(340693,11,585868521888914989,1,1,1),(340709,11,278796150617452445,1,2,34),(340723,11,256964911519198987,1,2,97),(340757,11,218086673324193773,1,2,65),(340777,11,481429336013519113,1,1,3),(340787,11,499965066220419275,1,1,3),(340793,11,283395370871436281,1,2,33),(340819,11,701228001381424555,1,1,2),(340849,11,365685632240343553,1,2,65),(340877,11,145861445677443701,1,2,161),(340889,11,368622199038934937,1,2,97),(340897,11,4212678389041105,1,2,65),(340903,11,213073458484519207,1,2,34),(340909,11,108208649181037909,1,2,36),(340913,11,683653667695236545,1,1,1),(340927,11,477857651739133135,1,2,35),(340933,11,630339140506027453,1,1,1),(340937,11,463022060560117865,1,1,1),(340939,11,394321564262037043,1,2,34),(340979,11,133748634789365771,1,2,33)]
def pmScanW311027_32 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(341017,11,225374121600163609,1,2,97),(341057,11,503848870440226097,1,1,1),(341059,11,242086793252257339,1,2,65),(341063,11,709193827678943879,1,1,1),(341087,11,194040093773058095,1,2,33),(341123,11,708002930314862075,1,1,5),(341179,11,12075203282631619,1,2,67),(341203,11,419350424500445227,1,1,2),(341219,11,466893009406078619,1,1,1),(341227,11,563042534140389907,1,1,2),(341233,11,499733548157735041,1,1,2),(341269,11,76685243147769325,1,2,66),(341273,11,560472083618813465,1,1,3),(341287,11,445200380070961063,1,1,3),(341303,11,150925969266801815,1,2,65),(341323,11,278680256439637171,1,2,65),(341333,11,382126629724687277,1,2,33),(341339,11,677549985689957411,1,1,1),(341347,11,11720715741703195,1,2,65),(341357,11,645900814309228949,1,1,1),(341423,11,439165438866109151,1,1,1),(341443,11,431890282183471291,1,1,2),(341459,11,525485845330653995,1,1,1),(341477,11,202154636492981405,1,2,65),(341507,11,183608904828644987,1,2,65),(341543,11,636694354681136807,1,1,2),(341557,11,356328093931093453,1,1,3),(341569,11,510631278163028785,1,1,1),(341597,11,708174631979580965,1,1,1),(341603,11,100822975823082779,1,2,33),(341617,11,240058089183729409,1,2,97),(341623,11,459054788640067927,1,1,2),(341647,11,170582318088175615,1,2,65),(341687,11,217905969925110551,1,2,34),(341729,11,565311792737499281,1,1,1),(341743,11,279425861783098783,1,2,65),(341749,11,660308349081778957,1,1,1),(341773,11,518574006276622069,1,1,1),(341777,11,463763687011606625,1,1,1),(341813,10,556374934270883021,1,1,2),(341827,10,395541947181038395,1,2,67),(341863,10,172510891546745191,1,2,66),(341879,10,320316109752257111,1,2,65),(341927,10,460505350802607911,1,1,1),(341947,10,565405205536593091,1,1,1),(341953,10,16097498840580529,1,2,65),(341959,10,140321219308155655,1,2,34),(341963,10,313034470042382387,1,2,34),(341983,10,220448177002549423,1,2,66)]
def pmScanW311027_33 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(342037,10,712426301836596973,1,1,3),(342047,10,41678350988054639,1,2,34),(342059,10,672070352843829971,1,1,2),(342073,10,124236668952477433,1,2,65),(342107,10,137937002532205859,1,2,34),(342143,10,201235733829719567,1,2,34),(342179,10,443200837427239643,1,1,1),(342187,10,34361035170088531,1,2,97),(342197,10,96780102552281933,1,2,33),(342233,10,719335980666708569,1,1,2),(342239,10,190248850231869359,1,2,36),(342257,10,61544559543999617,1,2,33),(342283,10,367726068582894835,1,1,1),(342299,10,686762176735302755,1,1,1),(342319,10,100687022413085023,1,2,65),(342337,10,695762787642267697,1,1,2),(342347,10,485310334711227059,1,1,2),(342359,10,285698376701680247,1,2,33),(342373,10,480718670258833693,1,1,1),(342379,10,38996136082606483,1,2,34),(342389,10,213150265954924685,1,2,65),(342449,10,384244821972905921,1,1,1),(342467,10,551145655552881851,1,1,1),(342527,10,369018111702835343,1,2,38),(342569,10,56636587967502857,1,2,129),(342593,10,169290388416554801,1,2,65),(342599,10,525394987904589959,1,1,1),(342607,10,220268317503063103,1,2,35),(342647,10,318549596132654423,1,1,1),(342653,10,453356835415427333,1,1,1),(342659,10,552974937465963515,1,1,1),(342673,10,311629080670532833,1,2,65),(342697,10,699886268100002185,1,1,3),(342733,10,196367201611847989,1,2,65),(342757,10,359908233108023197,1,1,2),(342799,10,92618800001225599,1,2,35),(342803,10,345915720630370283,1,1,2),(342863,10,376746009196601663,1,1,1),(342869,10,630263026885683629,1,1,1),(342899,10,157651765715472011,1,2,33),(342929,10,377909837753177057,1,1,1),(342949,10,421426148305857757,1,1,2),(342989,10,171479665508908085,1,2,34)]
def pmScanW311027_34 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(343019,10,124719448984091411,1,2,33),(343037,10,513267527908121477,1,1,1),(343073,10,626112477050480465,1,1,3),(343087,10,376303193368382047,1,1,2),(343153,10,40050303313252609,1,2,66),(343163,10,712962148815257603,1,1,1),(343177,10,443486639596939177,1,1,2),(343193,10,397344833296352921,1,1,2),(343199,10,361005575795378159,1,1,1),(343219,10,14327430133690699,1,2,69),(343237,10,447467898317784253,1,1,3),(343243,10,536109800919174451,1,1,2),(343289,10,648289787336657465,1,1,1),(343303,10,22390495055028679,1,2,34),(343307,10,5459001206959859,1,2,161),(343313,10,139159515925564001,1,2,65),(343327,10,536668399487531887,1,1,1),(343333,10,1736030916254557,1,2,97),(343373,10,361990105525490357,1,1,1),(343423,10,674170254970689295,1,1,1),(343433,10,231197199470167721,1,1,2),(343489,10,345396840535399345,1,1,1),(343517,10,279796713329203877,1,1,1),(343529,10,389460178487758409,1,1,1),(343543,10,193345136548709335,1,2,65),(343559,10,483116283736683719,1,1,3),(343579,10,44416463782366051,1,2,66),(343627,10,409015260068631475,1,1,4),(343639,10,219084505405358455,1,2,66),(343649,10,685217840884779281,1,1,2),(343667,10,317248806972512651,1,1,1),(343709,10,277305762652937189,1,1,1),(343727,10,634006040085059039,1,1,1),(343769,10,401335762224553049,1,1,1),(343787,10,316460233070262803,1,1,3),(343817,10,192417038155566377,1,2,34),(343823,10,424205230244891519,1,1,1),(343829,10,385355053721112557,1,1,1),(343913,10,627995928550778057,1,1,2),(343933,10,190275843161369605,1,1,3),(343943,10,702497151445646663,1,1,2),(343963,10,367991152851058147,1,1,2),(343997,10,470973336239013317,1,1,1)]
def pmScanW311027_35 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(344017,10,487834672161979297,1,1,2),(344039,10,213113207311292135,1,1,1),(344053,10,566331249996519949,1,1,1),(344083,10,664084207067394283,1,1,1),(344117,10,84948196437576653,1,2,65),(344153,10,211230452523518681,1,1,1),(344167,10,442668250515087463,1,1,3),(344173,10,412458135192791701,1,1,1),(344189,10,114071662450020101,1,2,34),(344207,10,240998193221710847,1,1,2),(344209,10,98139828735209185,1,2,66),(344213,10,558715999533581933,1,1,2),(344237,10,554630406301063253,1,1,1),(344243,10,509723912486551883,1,1,2),(344257,10,382990287328921777,1,1,2),(344263,10,468663947314260487,1,1,2),(344269,10,660360924643310389,1,1,3),(344273,10,33107909895621281,1,2,33),(344293,10,428724904509363613,1,1,2),(344327,10,282329682556490183,1,1,1),(344347,10,249191081113451107,1,1,2),(344353,10,359722806763360849,1,1,1),(344363,10,549102810180767699,1,1,2),(344417,10,75068878461187601,1,2,97),(344423,10,86112502746017639,1,2,34),(344453,9,321765122686581245,1,1,1),(344479,9,508065159097275631,1,1,2),(344483,9,672751295507303387,1,1,1),(344497,9,296985056938989505,1,2,68),(344543,9,377440007089311407,1,1,1),(344567,9,291732723531652055,1,1,5),(344587,9,61019940757237747,1,2,34),(344599,9,710905591904327095,1,1,2),(344629,9,141047068810324429,1,2,65),(344683,9,396716617143052435,1,1,1),(344719,9,718753402999824895,1,1,1),(344749,9,241283960423606869,1,2,67),(344753,9,719614865682167489,1,1,2),(344759,9,600864126331939607,1,1,1),(344797,9,55350720566974885,1,2,65),(344819,9,497994673748692235,1,1,1),(344843,9,648174733461375731,1,1,1),(344857,9,258069212636977177,1,1,2),(344873,9,38540039384645897,1,2,97),(344887,9,529039447973224087,1,1,1),(344893,9,571188878961573445,1,1,1),(344909,9,224116148060216501,1,2,65),(344917,9,225787346590361005,1,2,65),(344957,9,164017941910858757,1,2,33),(344959,9,39762079607871247,1,2,97),(344963,9,521636512380689147,1,1,2),(344969,9,14442488822241449,1,2,37),(344987,9,666184149862446563,1,1,1)]
def pmScanW311027_36 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(345019,9,245566467446132419,1,1,1),(345047,9,264570724474876919,1,1,1),(345067,9,498563292243535123,1,1,1),(345089,9,244024987669662065,1,1,1),(345109,9,310928052792925933,1,1,2),(345133,9,115486521575213269,1,2,65),(345139,9,549682386637094347,1,1,1),(345193,9,274334243132954569,1,1,2),(345229,9,576721752337226101,1,1,1),(345259,9,28314546357708883,1,2,66),(345263,9,590849625160337375,1,1,4),(345307,9,545204302776457891,1,1,2),(345329,9,528034235943317633,1,1,1),(345379,9,582563824428023899,1,1,3),(345413,9,10862838398731325,1,2,33),(345463,9,115137169325430871,1,2,34),(345473,9,338792711323099121,1,1,1),(345487,9,179680014688115455,1,2,65),(345517,9,280704749007548245,1,1,3),(345533,9,703582856807686085,1,1,1),(345547,9,393671975275664947,1,1,1),(345599,9,690422842541638799,1,1,3),(345607,9,317703211373724871,1,1,2),(345637,9,41991473121763933,1,2,35),(345643,9,16769965068034771,1,2,65),(345659,9,721147140153636419,1,1,1),(345673,9,403631154993716713,1,1,2),(345679,9,164616460827814975,1,2,34),(345707,9,518334818779130003,1,1,1),(345727,9,496571047719430159,1,1,2),(345733,9,701785366296444157,1,1,1),(345739,9,61206261737658739,1,2,35),(345749,9,3011765746594925,1,2,33),(345757,9,642130647813357541,1,1,2),(345769,9,555269277369914761,1,1,2),(345817,9,116826313103160409,1,2,130),(345823,9,455474017179056047,1,1,2),(345853,9,218059508053125253,1,1,1),(345869,9,625279126121286389,1,1,1),(345887,9,202676654875050863,1,1,1),(345889,9,42783328351710289,1,2,65),(345907,9,380305838856063691,1,1,2),(345923,9,355955710978447163,1,1,1),(345937,9,96282975122578465,1,2,35),(345953,9,283452009514266641,1,1,2),(345979,9,825000861163267,1,2,98)]
def pmScanW311027_37 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(346013,9,304490787415615205,1,1,1),(346043,9,546426604013475011,1,1,1),(346079,9,478347032241197231,1,1,2),(346097,9,217246273978928513,1,1,1),(346117,9,523086920091033469,1,1,1),(346133,9,608721843244432109,1,1,2),(346139,9,662111133070489955,1,1,1),(346147,9,279147625742201179,1,1,1),(346169,9,105396893016321785,1,2,34),(346187,9,264602794853744051,1,1,1),(346217,9,283077286872425417,1,1,1),(346223,9,74584403748766751,1,1,2),(346259,9,459308927545838699,1,1,1),(346303,9,101615976467741647,1,1,2),(346309,9,4727459335751869,1,2,67),(346337,9,662165026379187857,1,1,2),(346349,9,256940360632252949,1,1,5),(346369,9,608379567086130289,1,1,3),(346373,9,429262400944525949,1,1,2),(346393,9,125877501692133913,1,1,2),(346397,9,80738557038021989,1,2,34),(346399,9,615626712569311087,1,1,2),(346429,9,151845425974184005,1,1,2),(346433,9,564404966011930673,1,1,1),(346439,9,13588374826072967,1,2,97),(346447,9,394531900740888895,1,1,3),(346453,9,49828020524233645,1,2,35),(346547,9,582367869116825675,1,1,6),(346553,9,667820267852258681,1,1,1),(346559,9,502519355155214543,1,1,1),(346589,9,325292617185405605,1,1,1),(346607,9,274936804887793823,1,1,3),(346639,9,145821181901890687,1,1,2),(346649,9,145759356466127129,1,1,1),(346657,9,26084852743821649,1,2,194),(346667,9,496599359119314131,1,1,1),(346699,9,312129076382462899,1,1,1),(346763,9,482086998979673459,1,1,1),(346793,9,715317031066395017,1,1,2),(346849,9,319184757366924433,1,1,1),(346867,9,164565834979098379,1,1,2),(346873,9,439212630637493305,1,1,3),(346877,9,545059669397948549,1,1,1),(346903,9,373756388073274039,1,1,1),(346933,9,167681170828241101,1,1,2),(346939,9,392416990034330947,1,1,2),(346943,9,498474489191407439,1,1,2)]
def pmScanW311027_38 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(347003,9,200681752014825731,1,1,1),(347057,9,76036088748395969,1,1,1),(347059,9,680398250502165067,1,1,2),(347063,9,223682713857719831,1,1,1),(347069,9,527864087715526085,1,1,1),(347099,9,52750425907410851,1,1,1),(347129,9,730557824205118265,1,1,2),(347143,9,431690079149883079,1,1,2),(347167,9,647025879010329199,1,1,1),(347177,9,463169417108965385,1,1,7),(347183,9,193227316305563231,1,1,2),(347197,9,678727830022066501,1,1,2),(347227,9,241225748026559779,1,1,2),(347233,9,359589771838184209,1,1,1),(347239,9,726804641751714919,1,1,1),(347287,9,582283806844814647,1,1,2),(347297,9,609929924833304273,1,1,1),(347317,9,422780386440667981,1,1,2),(347329,9,406105579604393137,1,1,2),(347359,9,706435689331612591,1,0,0),(347437,9,435030815875051477,1,1,2),(347443,9,625227294942776011,1,1,1),(347489,9,391942126531422737,1,1,1),(347513,9,51402959420875193,1,1,1),(347519,9,719186143611859727,1,0,0),(347533,9,384103531702561909,1,1,2),(347539,9,99818109662163307,1,1,2),(347563,9,539434421904787795,1,1,1),(347587,9,331055844194273467,1,1,1),(347609,9,579618011947050329,1,1,4),(347629,8,129080675013940501,1,1,1),(347707,8,641538279224959555,1,1,1),(347717,8,69792092198377277,1,1,2),(347729,8,398937009423914273,1,1,2),(347759,8,472995824855378975,1,1,1),(347773,8,354553479687768325,1,1,3),(347779,8,486162808862369275,1,1,2),(347813,8,93680463515328989,1,1,2),(347849,8,115611335375838569,1,1,1),(347899,8,305657080165754755,1,1,2),(347933,8,448088247448566629,1,1,1),(347959,8,391190901583932055,1,1,2),(347969,8,114478716809142833,1,1,2),(347983,8,601345952464896319,1,1,2),(347987,8,502088465684454827,1,1,1),(347989,8,290349734723624365,1,1,1),(347993,8,515089831131130841,1,1,1)]
def pmScanW311027_39 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(348017,8,67352941645811201,1,1,2),(348043,8,551875844344716403,1,1,1),(348053,8,260308805931143021,1,1,1),(348077,8,100328832155849045,1,2,33),(348149,8,726069184388701709,1,1,3),(348163,8,490621382987186299,1,1,1),(348217,8,219545279062222585,1,1,1),(348239,8,115539062176633919,1,1,1),(348247,8,720549808135896439,1,1,2),(348253,8,127842519161478181,1,1,1),(348259,8,718446910432360219,1,1,3),(348269,8,254883930230828693,1,1,2),(348287,8,733076559101613071,1,0,0),(348323,8,259770228042319067,1,1,1),(348353,8,498629762100181169,1,1,1),(348367,8,352353823644750271,1,1,2),(348389,8,406425546077691293,1,1,1),(348407,8,570331587899174615,1,1,1),(348437,8,232442557680910829,1,1,2),(348443,8,593005096147807331,1,1,1),(348457,8,36246739008484105,1,1,3),(348463,8,444669776694498655,1,1,3),(348487,8,461082282059944327,1,1,1),(348527,8,597728802119419679,1,1,1),(348547,8,391011872610964219,1,1,1),(348553,8,287525621513095849,1,1,2),(348563,8,581167237918831979,1,1,2),(348583,8,532912374608449831,1,1,2),(348617,8,67208838334397033,1,2,36),(348637,8,179361421690293925,1,1,3),(348709,8,553793757492918877,1,1,1),(348739,8,400071357996867643,1,1,1),(348757,8,515666909481960109,1,1,2),(348779,8,443375943749235347,1,1,2),(348827,8,273365951953407203,1,1,4),(348833,8,282807381198452945,1,1,1),(348883,8,400340770141065259,1,1,2),(348889,8,640272842385680473,1,1,2),(348917,8,643019126152143629,1,0,0),(348919,8,96748852657607383,1,1,2),(348949,8,730036383595295725,1,0,0),(348989,8,316315853206002245,1,1,1)]
def pmScanW311027_40 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(349039,8,613858482657952543,1,1,2),(349043,8,227914084351264907,1,1,1),(349079,8,509885505485263415,1,1,2),(349093,8,76100409177138397,1,1,2),(349099,8,146148158158605139,1,1,3),(349109,8,660607324814761037,1,1,1),(349177,8,325308114811040569,1,1,1),(349183,8,334198375440200335,1,1,3),(349187,8,143852092776071291,1,1,2),(349199,8,568656972504282239,1,1,1),(349303,8,113185661530256215,1,1,3),(349313,8,306214603168940273,1,1,1),(349337,8,448313442288277145,1,1,1),(349369,8,265709062350752377,1,1,2),(349373,8,670287129728013509,1,1,1),(349379,8,340227262172876219,1,1,3),(349387,8,171065003042284339,1,1,1),(349397,8,68399011719987245,1,1,3),(349403,8,374869054957998755,1,1,1),(349409,8,548433870743313041,1,1,1),(349423,8,68233607126100895,1,1,3),(349477,8,452391044681919325,1,1,1),(349493,8,520534853695625933,1,1,1),(349499,8,379243859836227395,1,1,2),(349507,8,679295892688381243,1,1,3),(349519,8,359755212896712511,1,1,1),(349529,8,468821997774026201,1,1,1),(349579,8,111363932214220915,1,1,2),(349589,8,405573664026664301,1,1,1),(349603,8,480223782470612443,1,1,2),(349663,8,400661100116263087,1,1,1),(349667,8,371300991183304091,1,1,1),(349697,8,306242814093334385,1,1,1),(349709,8,505216061737102325,1,1,1),(349717,8,406818222390059245,1,1,3),(349729,8,345776496048516433,1,1,2),(349753,8,231145201347199225,1,1,4),(349759,8,264796467298572367,1,1,2),(349787,8,705342343099423523,1,0,0),(349793,8,689712514445889809,1,0,0),(349813,8,730558898769932173,1,0,0),(349829,8,44383125213178109,1,1,1),(349837,8,64019865092636533,1,1,3),(349849,8,20451900723125401,1,1,2),(349907,8,488565607578718763,1,1,4),(349913,8,571998817671890009,1,1,1),(349919,8,257752785631049135,1,1,2),(349927,8,432947152879210471,1,1,2),(349933,8,10213072145351701,1,1,2),(349939,8,141590328442346251,1,1,2),(349949,8,661819672841417861,1,0,0),(349963,8,11672451085195507,1,1,2),(349967,8,474802095321967487,1,1,2)]
def pmScanW311027_41 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(350003,8,701678114288999627,1,0,0),(350033,8,489306266837298209,1,1,1),(350039,8,605559474276082295,1,1,2),(350087,8,587792868703825223,1,1,1),(350089,8,180330959688189097,1,1,1),(350093,8,27732577584215669,1,1,2),(350107,8,542592274017947107,1,1,2),(350137,8,538681837025142649,1,1,1),(350159,8,243076970867904191,1,1,1),(350179,8,30375609620305819,1,1,3),(350213,8,351922935666558845,1,1,1),(350219,8,566277873818946035,1,1,2),(350237,8,723674521155841637,1,0,0),(350249,8,683505239164230665,1,0,0),(350257,8,549612021158152513,1,1,3),(350293,8,147626946463050925,1,1,1),(350347,8,586424051412122995,1,1,1),(350377,8,355071403970257801,1,1,2),(350423,8,16441062185040119,1,1,1),(350429,8,465840142018314149,1,1,3),(350437,8,688982414842502557,1,0,0),(350443,8,31341022334945299,1,1,2),(350447,8,524541664981458335,1,1,3),(350453,8,677219881776746765,1,0,0),(350459,8,679448523172438403,1,0,0),(350503,8,496446758892512167,1,1,2),(350549,8,240406763563878317,1,1,2),(350563,8,409528922740218907,1,1,2),(350587,8,369848073014690563,1,1,1),(350593,8,515496382168517617,1,1,1),(350629,8,609778587128712925,1,0,0),(350657,8,179259071673237425,1,1,1),(350663,8,156640569647731463,1,1,1),(350677,8,561734169825127213,1,1,1),(350699,8,387871456521306899,1,1,1),(350719,8,681132708145379983,1,0,0),(350737,8,213973510546537825,1,1,4),(350747,8,698516422383157091,1,0,0),(350767,8,277988496920798815,1,1,3),(350783,8,271875236234613839,1,1,1),(350789,8,19769298858496829,1,1,1),(350803,8,678034254351066283,1,0,0),(350809,8,267161310224855257,1,1,1),(350843,8,268987697559282179,1,1,2),(350887,8,328742668370108455,1,1,1),(350899,8,121269670199190859,1,1,1),(350947,8,152399136486422683,1,1,6),(350963,8,440963824717734155,1,1,3),(350989,8,269386629213297397,1,1,2)]
def pmScanW311027_42 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(351047,8,398556291270827399,1,1,1),(351053,8,157208057625545909,1,1,2),(351059,8,346213621926573995,1,1,1),(351077,8,111090000780746525,1,1,3),(351097,8,612672452980626361,1,0,0),(351133,8,132216034165028581,1,1,2),(351157,8,484388925017590861,1,1,1),(351179,8,686062549035693107,1,0,0),(351217,8,497540116212455809,1,1,2),(351223,8,381770020375202263,1,1,1),(351229,8,187289195553955717,1,1,2),(351257,8,627240358971330329,1,0,0),(351259,8,665737869312355171,1,0,0),(351269,8,449977706415214685,1,1,1),(351287,8,609015334960444823,1,0,0),(351293,8,305867060264139077,1,1,1),(351343,8,102526651193574943,1,1,2),(351347,8,270780514193524619,1,1,1),(351383,8,538130722148427575,1,0,0),(351397,8,419550704601467869,1,1,1),(351413,8,65431868327387981,1,1,2),(351437,8,163679826891940661,1,1,1),(351469,8,16117311923514901,1,1,1),(351479,8,57957189786751703,1,1,1),(351497,7,474504055794097961,1,1,1),(351503,7,261402599176601471,1,1,2),(351517,7,101237006710946149,1,1,1),(351529,7,179369691184903945,1,1,1),(351563,7,526045297792963763,1,1,2),(351587,7,589790190435353627,1,1,1),(351599,7,573741292311538463,1,1,1),(351643,7,509952631661733859,1,1,2),(351707,7,119628512951811491,1,1,1),(351727,7,217627818360829087,1,1,2),(351733,7,351239480497367053,1,1,2),(351749,7,209675395015842173,1,1,1),(351763,7,128664374510083819,1,1,1),(351773,7,654322395654601829,1,0,0),(351803,7,656315171593329731,1,1,2),(351829,7,705535828129659565,1,0,0),(351847,7,704652171046895719,1,0,0),(351859,7,645335124111554443,1,0,0),(351887,7,390902625673291775,1,1,4),(351913,7,645312751662472585,1,0,0),(351929,7,183270462895691897,1,1,1),(351959,7,565924007171968247,1,1,2)]
def pmScanW311027_43 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(352007,7,655327816213555655,1,0,0),(352043,7,38813822239685075,1,1,1),(352049,7,15816458259694145,1,1,2),(352057,7,606588748688795641,1,0,0),(352069,7,526421396245194301,1,1,1),(352097,7,171342848885815313,1,1,1),(352109,7,431333200029217685,1,1,2),(352123,7,404561138787294979,1,1,2),(352133,7,678454089763036157,1,1,1),(352193,7,8374259170957745,1,1,3),(352217,7,200464103220161369,1,1,1),(352229,7,679310175769073309,1,0,0),(352237,7,413529690209527573,1,1,3),(352249,7,392740565455376185,1,1,2),(352267,7,281187729769471987,1,1,2),(352273,7,182001999606642529,1,1,2),(352309,7,680022842703075277,1,0,0),(352327,7,592052929087072903,1,0,0),(352333,7,271658521446568885,1,1,4),(352349,7,622985546034635813,1,0,0),(352357,7,691387035967304221,1,0,0),(352369,7,291119704976030977,1,1,2),(352399,7,571519958449181695,1,0,0),(352403,7,432970437684073067,1,1,2),(352459,7,184156962365330227,1,1,2),(352483,7,196435007665771675,1,1,1),(352489,7,694791934957646665,1,0,0),(352523,7,607632921405045491,1,0,0),(352543,7,509479650050301295,1,1,3),(352579,7,444315356260191547,1,1,1),(352589,7,375204424253967029,1,1,3),(352607,7,412337850938217263,1,1,1),(352637,7,721340094397702661,1,0,0),(352739,7,208457578405187483,1,1,2),(352753,7,388517647812961153,1,1,2),(352757,7,375009735452594189,1,1,1),(352813,7,261780339600506581,1,1,2),(352817,7,247356586328301377,1,1,1),(352819,7,42261259976110027,1,1,1),(352837,7,369690277563077437,1,1,2),(352853,7,27473961598600877,1,1,1),(352867,7,249232664700659995,1,1,3),(352883,7,260456189967149963,1,1,1),(352909,7,8659998887428981,1,1,2),(352939,7,517061730559009363,1,1,2),(352949,7,244643040726791501,1,1,2),(352973,7,283336505638861109,1,1,2)]
def pmScanW311027_44 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(353047,7,546064182525494455,1,1,4),(353057,7,189185056752300113,1,1,1),(353069,7,22521641468001749,1,1,1),(353099,7,250010858184129203,1,1,1),(353117,7,406379045356545317,1,1,1),(353147,7,693668305586380547,1,0,0),(353149,7,415816350257466373,1,1,2),(353173,7,512444064199895917,1,0,0),(353237,7,569071154915206445,1,0,0),(353293,7,302725676885079541,1,1,2),(353317,7,582304174376313949,1,0,0),(353329,7,709541322179956033,1,0,0),(353359,7,648973211573380159,1,0,0),(353429,7,407651678911039085,1,1,2),(353443,7,337477285745812699,1,1,2),(353453,7,725741468181376085,1,0,0),(353489,7,736473314471057057,1,0,0),(353527,7,694260117841916119,1,0,0),(353567,7,40465337454804335,1,1,3),(353603,7,64560317135844155,1,1,1),(353629,7,486028205200426789,1,1,3),(353653,7,688931757720282253,1,0,0),(353657,7,633439833482154425,1,0,0),(353677,7,609090282777158773,1,0,0),(353687,7,332847310666253879,1,1,2),(353699,7,468207667905868763,1,1,1),(353737,7,696256333022097001,1,0,0),(353747,7,675899298736610603,1,0,0),(353777,7,590673520763387777,1,0,0),(353783,7,518511848792651735,1,1,1),(353797,7,717589325556601213,1,0,0),(353807,7,342759359342173823,1,1,1),(353813,7,79456782048017645,1,1,1),(353819,7,347254183604597603,1,1,1),(353833,7,603851487433014793,1,0,0),(353867,7,346484247319513523,1,1,1),(353897,7,618419158309338569,1,0,0),(353917,7,340352068130311429,1,1,1),(353929,7,30823947051994537,1,1,1),(353939,7,705744524050729067,1,0,0)]
def pmScanW311027_45 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(354007,7,66100895144853751,1,1,2),(354023,7,516697412974725095,1,0,0),(354037,7,551995015991768845,1,0,0),(354043,7,466426603087423363,1,1,1),(354073,7,371601140663098393,1,1,1),(354097,7,718885835865410113,1,0,0),(354139,7,578162977147880995,1,0,0),(354143,7,298083963936868655,1,1,1),(354149,7,266941391570541341,1,1,2),(354163,7,469005548224922251,1,1,1),(354169,7,361626345502248889,1,1,3),(354209,7,259389087054730193,1,1,1),(354247,7,627462556382194951,1,0,0),(354253,7,713889449687158837,1,0,0),(354259,7,393849332167418155,1,1,2),(354307,7,661156439160673915,1,0,0),(354317,7,242580996149098997,1,1,2),(354323,7,236151230820501227,1,1,2),(354329,7,85034825382953753,1,1,1),(354337,7,153813335099374417,1,1,2),(354353,7,476189415715776833,1,1,2),(354373,7,593965425637969213,1,0,0),(354377,7,85517917600310249,1,1,1),(354443,7,364989412746570611,1,1,2),(354463,7,581855967396926959,1,0,0),(354469,7,339110998891800541,1,1,1),(354479,7,171281401547263967,1,1,2),(354533,7,379317868112483741,1,1,2),(354539,7,659449531629216275,1,0,0),(354553,7,59414286359107129,1,1,2),(354587,7,640139634451375715,1,0,0),(354619,7,502392297852522307,1,0,0),(354643,7,162208921521411499,1,1,2),(354647,7,301277138029939319,1,1,2),(354667,7,186938709322706323,1,1,3),(354689,7,498624280650300401,1,0,0),(354703,7,444974523348292351,1,0,0),(354727,7,171987985874519335,1,1,3),(354737,7,383089082607472577,1,0,0),(354743,7,426118978413603863,1,1,1),(354763,7,171272284980325939,1,1,2),(354779,7,638739916800960419,1,0,0),(354799,7,92775547187972767,1,1,1),(354829,7,105442832646088693,1,1,1),(354833,7,468939270357593441,1,0,0),(354839,7,348322635242729399,1,1,8),(354847,7,33582342553973359,1,1,1),(354869,7,255278915476215245,1,1,1),(354877,7,422334815563799365,1,1,3),(354883,7,205082168253271099,1,1,1),(354953,7,202230513815366057,1,1,1),(354973,7,564759782650783717,1,0,0),(354983,7,690352282991896103,1,0,0),(354997,7,267578887442922829,1,1,2)]
def pmScanW311027_46 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(355007,7,697835670133648847,1,0,0),(355009,7,567629396075593393,1,0,0),(355037,7,344429353887564197,1,1,2),(355039,7,364118082564706735,1,1,2),(355049,7,109099727821148489,1,1,1),(355057,7,237354012990691969,1,1,1),(355063,7,177564690663478999,1,1,2),(355073,7,532259612379271793,1,0,0),(355087,7,180004693202986879,1,1,2),(355093,7,194753756448674797,1,1,2),(355099,7,495037467501310051,1,0,0),(355109,7,603680737985895773,1,0,0),(355193,7,581976215948170169,1,0,0),(355297,7,572752624854356881,1,0,0),(355339,7,162271322449539571,1,1,1),(355343,7,677366575321245311,1,0,0),(355379,7,708794072539498955,1,0,0),(355417,7,114433027019411161,1,1,2),(355427,7,74471863339655963,1,1,1),(355457,7,466010583553927409,1,0,0),(355463,7,203000550347773511,1,1,1),(355483,7,681908846036305123,1,0,0),(355499,7,652338652000441427,1,0,0),(355507,7,727216811343615307,1,0,0),(355513,7,555639762836882041,1,0,0),(355519,7,189265592940873679,1,1,1),(355529,7,386702657462654825,1,0,0),(355549,7,571095362139987877,1,0,0),(355609,7,453223986807940633,1,0,0),(355633,7,326607396793877569,1,1,2),(355669,7,120888166884274093,1,1,2),(355679,7,74747763569861423,1,1,2),(355697,7,397151070298243073,1,0,0),(355717,7,468059255951093245,1,0,0),(355723,7,276884949158430835,1,1,3),(355753,7,731359316331206281,1,0,0),(355763,7,619358004927220811,1,0,0),(355777,7,260861944042892209,1,1,1),(355799,7,110749794593262071,1,1,2),(355819,7,247508327289502483,1,1,2),(355847,7,689067969832640711,1,0,0),(355913,7,273312473681049065,1,1,4),(355933,7,156704277104202277,1,1,2),(355939,7,578817190027819291,1,0,0),(355967,7,712088335490958863,1,0,0),(355969,7,34146268244313841,1,1,1)]
def pmScanW311027_47 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(356023,7,110698978367982871,1,1,1),(356039,7,350509595905819655,1,1,2),(356093,7,276335779168811141,1,1,2),(356113,7,99248606955264097,1,1,2),(356123,7,669139868758180451,1,0,0),(356129,7,196997943545529425,1,1,1),(356137,7,99810190679934217,1,1,1),(356143,7,593963002875010399,1,0,0),(356173,7,202598129326937269,1,1,2),(356197,7,704174443556253469,1,0,0),(356219,7,74182749980308739,1,1,1),(356243,7,225104155992816491,1,1,1),(356263,7,326560978505366311,1,0,0),(356299,7,298288540812230707,1,0,0),(356327,6,656470967615676647,1,0,0),(356333,6,5080049908340501,1,1,1),(356387,6,648295389505785179,1,0,0),(356443,6,143613073932862243,1,1,2),(356449,6,307240322801866513,1,1,2),(356453,6,7189611032449565,1,1,3),(356467,6,466793575457606539,1,0,0),(356479,6,206340875547435535,1,1,2),(356509,6,107934372390250981,1,1,2),(356549,6,248660326170795197,1,1,2),(356563,6,179488800198147115,1,1,3),(356579,6,514492803912339611,1,0,0),(356647,6,79411896734198695,1,1,1),(356663,6,359459769323424407,1,1,1),(356737,6,511484007286617073,1,0,0),(356803,6,220314638943536827,1,1,1),(356869,6,262631668908525949,1,1,4),(356887,6,403365371170271671,1,0,0),(356893,6,395660226069005413,1,1,2),(356927,6,185786031118061135,1,1,1),(356929,6,585108172637482801,1,0,0),(356933,6,517205435615335229,1,0,0),(356947,6,50165525201668267,1,1,2),(356969,6,196790871557792201,1,1,1),(356989,6,523994106888521989,1,0,0),(356999,6,342728876473701959,1,1,3)]
def pmScanW311027_48 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(357047,6,634407186922629911,1,0,0),(357073,6,449277980472633505,1,0,0),(357079,6,217783917084251383,1,1,1),(357083,6,660960429503313059,1,0,0),(357103,6,160016016877148575,1,1,3),(357107,6,181053012564737291,1,1,1),(357109,6,375727444661530381,1,1,1),(357139,6,712355211126095851,1,0,0),(357179,6,208996598692185923,1,1,2),(357229,6,4563621095638933,1,1,2),(357263,6,545328220926710015,1,0,0),(357283,6,468224023148834779,1,0,0),(357293,6,300943995983748437,1,1,2),(357319,6,243396395320726279,1,1,3),(357349,6,564338812766384797,1,0,0),(357353,6,445993001751648329,1,0,0),(357359,6,531817720197914783,1,0,0),(357377,6,60220957961050481,1,1,1),(357389,6,234632388569397749,1,1,1),(357437,6,684890999978690885,1,0,0),(357473,6,84927666743907089,1,1,1),(357503,6,312098459423820815,1,1,1),(357509,6,64092961004334845,1,1,1),(357517,6,712030625916233077,1,0,0),(357559,6,541622681574066967,1,0,0),(357563,6,141020785545973187,1,1,1),(357583,6,56123538707529151,1,1,2),(357587,6,569539805480077355,1,0,0),(357593,6,27877053057130073,1,1,2),(357613,6,465853319997050389,1,0,0),(357619,6,663163970140878091,1,0,0),(357649,6,585422142580216417,1,0,0),(357653,6,426020361642696173,1,1,1),(357667,6,308875238355846235,1,1,1),(357677,6,731558832132691925,1,0,0),(357683,6,556209606208169675,1,0,0),(357689,6,84724440887271929,1,1,1),(357703,6,130724645093858695,1,1,3),(357727,6,190548931766395183,1,1,1),(357733,6,431744030524567837,1,0,0),(357737,6,241125087128528585,1,1,1),(357739,6,524663700521920915,1,0,0),(357767,6,570583883876228423,1,0,0),(357779,6,468400743352870763,1,0,0),(357787,6,494625640041500131,1,0,0),(357793,6,493401282130355665,1,0,0),(357809,6,544055127715288001,1,0,0),(357817,6,597167479926481273,1,0,0),(357823,6,739117985340280015,1,0,0),(357829,6,68255057145494461,1,1,2),(357839,6,143431185817550015,1,1,1),(357859,6,29827842670391707,1,1,1),(357913,6,57133931823365401,1,1,1),(357977,6,152680978201418969,1,1,2),(357983,6,719714353658850863,1,0,0),(357989,6,341183285410415645,1,1,2),(357997,6,266511287659409557,1,1,2)]
def pmScanW311027_49 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(358069,6,315064856430232909,1,1,4),(358073,6,246208907934589049,1,1,2),(358103,6,36272210023102199,1,1,2),(358109,6,379161650968929701,1,1,2),(358153,6,140557131079030057,1,1,2),(358157,6,718718561408359157,1,0,0),(358159,6,626928870115214719,1,0,0),(358213,6,532005492184837693,1,0,0),(358223,6,388124826450782015,1,0,0),(358229,6,691252845423921581,1,0,0),(358243,6,175021059079985179,1,1,1),(358273,6,53489258707291633,1,1,2),(358277,6,453365879123323901,1,0,0),(358279,6,224007494863569223,1,1,1),(358297,6,394475310526782361,1,0,0),(358313,6,381066480677403785,1,1,1),(358327,6,198823762334649367,1,1,2),(358349,6,322493065332667445,1,1,2),(358417,6,138123925096247137,1,1,2),(358427,6,415263224905035107,1,0,0),(358447,6,181953178475935327,1,1,2),(358459,6,664465112906370115,1,0,0),(358483,6,420756738757481131,1,0,0),(358487,6,710931516946674551,1,0,0),(358573,6,259394652302002261,1,1,1),(358607,6,152980842231222719,1,1,1),(358613,6,681176802307604525,1,0,0),(358637,6,199032404680692245,1,1,4),(358669,6,350757939776749813,1,1,2),(358697,6,220812132999250697,1,1,2),(358703,6,741079530228465503,1,0,0),(358727,6,418656217599826823,1,0,0),(358733,6,710547337365684917,1,0,0),(358747,6,558341491756089379,1,0,0),(358769,6,353182612731372545,1,0,0),(358783,6,368571379668658447,1,0,0),(358829,6,363867776263946069,1,1,1),(358847,6,556193917512378575,1,0,0),(358859,6,395575748799031859,1,0,0),(358867,6,445844738503568683,1,0,0),(358879,6,257631665578521775,1,1,1),(358903,6,669768559563627991,1,0,0),(358907,6,500973669313483907,1,0,0),(358909,6,259093206849557893,1,1,2),(358973,6,323919029599779653,1,1,1),(358979,6,525934944779403323,1,0,0),(358987,6,20048221730970547,1,1,1),(358993,6,707104180900288801,1,0,0),(358999,6,496831941813064567,1,0,0)]
def pmScanW311027_50 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(359027,6,83437733213840267,1,1,2),(359063,6,252924550422316343,1,1,2),(359069,6,215857739435008997,1,1,2),(359137,6,241865705640858769,1,1,2),(359147,6,213715627391727635,1,1,1),(359153,6,373073607750507137,1,0,0),(359167,6,341376537536315791,1,0,0),(359207,6,588247770857979815,1,0,0),(359209,6,57166812195385609,1,1,3),(359243,6,559961287561147571,1,0,0),(359263,6,507499438367833903,1,0,0),(359267,6,239935759428689435,1,1,1),(359279,6,18715568733223199,1,1,1),(359299,6,254089106217422587,1,1,2),(359323,6,711242908769711587,1,0,0),(359327,6,586524212205355247,1,0,0),(359357,6,561959642406524357,1,0,0),(359377,6,234052064149008289,1,1,2),(359389,6,179712980101243045,1,1,2),(359407,6,316589638670160031,1,0,0),(359417,6,397736714104599353,1,0,0),(359449,6,526966852246460185,1,0,0),(359477,6,417403601831266253,1,0,0),(359483,6,395451968315596355,1,0,0),(359509,6,144495566896548013,1,1,1),(359539,6,448799891190651787,1,0,0),(359587,6,259094356642401499,1,0,0),(359599,6,757086116728691167,1,0,0),(359657,6,98006490209920841,1,1,1),(359663,6,245841328572470687,1,1,1),(359713,6,621348197159245393,1,0,0),(359719,6,438850793062663591,1,0,0),(359747,6,682214079427924283,1,0,0),(359753,6,191224859805728489,1,1,1),(359767,6,697360462726851703,1,0,0),(359783,6,134166337751716199,1,1,1),(359837,6,518819388407228645,1,0,0),(359869,6,30579933523924933,1,1,2),(359897,6,738096564638459225,1,0,0),(359929,6,699876454189320505,1,0,0),(359987,6,362705555944092107,1,0,0)]
def pmScanW311027_51 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(360007,6,658792469967070855,1,0,0),(360023,6,184903977329844599,1,1,1),(360037,6,273166340357712925,1,1,1),(360049,6,305148179781185281,1,0,0),(360089,6,92129856700968089,1,1,1),(360163,6,294785757328385179,1,1,1),(360167,6,228445524256720871,1,0,0),(360169,6,755957825613993289,1,0,0),(360187,6,245611111656525187,1,0,0),(360197,6,46789467636842621,1,1,2),(360223,6,55060433146130287,1,1,1),(360229,6,325701074903989597,1,0,0),(360257,6,565206905433043505,1,0,0),(360287,6,723292067720004911,1,0,0),(360289,6,137608130454542353,1,1,2),(360293,6,386928759740597021,1,0,0),(360317,6,453410484446914565,1,0,0),(360323,6,601375996155341051,1,0,0),(360337,6,595418101392244705,1,0,0),(360407,6,164492291140574711,1,1,1),(360439,6,242737154969315287,1,0,0),(360457,6,615227549634833449,1,0,0),(360497,6,633850811606823233,1,0,0),(360509,6,405310260287042885,1,0,0),(360589,6,365101627297972597,1,0,0),(360593,6,305443808624508641,1,0,0),(360637,6,262900429870005445,1,0,0),(360649,6,82184826869236585,1,1,2),(360653,6,753914060705655605,1,0,0),(360749,6,575696888507135957,1,0,0),(360769,6,39537220364046385,1,1,2),(360779,6,598891583401978547,1,0,0),(360803,6,164837590182182939,1,1,1),(360817,6,62822553590037505,1,1,3),(360827,6,709401560613617411,1,0,0),(360853,6,454767562098078061,1,0,0),(360863,6,39786223892565743,1,1,1),(360869,6,353320298455838429,1,0,0),(360947,6,210479251179661835,1,1,3),(360953,6,242924280506611001,1,0,0),(360959,6,532812916365736079,1,0,0),(360979,6,661145019154581739,1,0,0),(360989,6,578364807744669797,1,0,0)]
def pmScanW311027_52 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(361003,6,568173377698236115,1,0,0),(361013,6,456481967905972685,1,0,0),(361069,6,715607627651357845,1,0,0),(361093,6,309950918000277757,1,0,0),(361183,6,357893616069597103,1,0,0),(361213,6,595447761200769157,1,0,0),(361217,6,523508934083000945,1,0,0),(361219,6,614890320095625595,1,0,0),(361223,6,564441077989770695,1,0,0),(361237,6,398776747047925741,1,0,0),(361279,6,441888927232606543,1,0,0),(361337,6,691943719545164729,1,0,0),(361349,6,495591959729662973,1,0,0),(361357,6,700730035868485237,1,0,0),(361363,6,47811806445231979,1,1,2),(361373,6,270493606358402789,1,0,0),(361409,6,146927519070893489,1,0,0),(361433,6,102050863001306969,1,1,2),(361447,6,605675343179475175,1,0,0),(361463,6,34591835651439575,1,1,1),(361469,6,749288310752644997,1,0,0),(361499,6,489351553001276771,1,0,0),(361507,6,680780998459693915,1,0,0),(361549,6,384415398073430965,1,0,0),(361577,6,278089203976507337,1,0,0),(361637,6,104668994789923805,1,1,1),(361643,6,177426759815470163,1,1,1),(361679,6,406749423751296959,1,0,0),(361687,6,207106723814062327,1,0,0),(361723,6,602551349095100803,1,0,0),(361727,6,497299541932830095,1,0,0),(361763,6,667212691341391451,1,0,0),(361769,6,743744141462021897,1,0,0),(361793,6,222067071867243569,1,0,0),(361799,6,7210113578314631,1,1,1),(361807,6,53805192410175295,1,1,3),(361843,6,295439943656641675,1,0,0),(361877,6,269606384026331501,1,0,0),(361903,6,303064139129490655,1,0,0),(361909,6,11275246523185741,1,1,1),(361919,6,626614831097508047,1,0,0),(361927,6,658692994588347655,1,0,0),(361967,6,413419146557992607,1,0,0),(361973,6,588267799674526733,1,0,0),(361979,6,127591434203718275,1,1,2),(361993,6,202354066096352809,1,0,0)]
def pmScanW311027_53 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(362003,6,600535457063340779,1,0,0),(362053,6,388506077761269565,1,0,0),(362059,6,632542982982676915,1,0,0),(362093,6,168129541892355221,1,1,1),(362099,6,141489159677758859,1,1,1),(362107,6,106014298478553091,1,1,2),(362137,6,27297393280654489,1,1,1),(362143,6,260255984534424559,1,0,0),(362147,6,602508389443338971,1,0,0),(362177,6,488630690196824753,1,0,0),(362203,6,577039845706051747,1,0,0),(362213,6,556802877937402781,1,0,0),(362233,6,601267255978467385,1,0,0),(362303,6,512644501088816975,1,0,0),(362309,6,585892718252303933,1,0,0),(362333,6,710775764467799333,1,0,0),(362339,6,552539890466777627,1,0,0),(362347,6,470689696081481107,1,0,0),(362353,6,207784651323213313,1,0,0),(362357,6,186422648898045581,1,1,2),(362393,6,232709350441792409,1,0,0),(362407,6,711407609635747111,1,0,0),(362429,6,82129905502749125,1,1,1),(362443,6,400375887525844531,1,0,0),(362449,6,504380854536446881,1,0,0),(362459,6,25187639696704931,1,1,1),(362473,6,511538905973959753,1,0,0),(362569,6,581130899361518569,1,0,0),(362599,6,742692091577375335,1,0,0),(362633,5,147295656103943081,1,1,1),(362693,5,216268437762406589,1,1,1),(362707,5,80176467430814251,1,1,1),(362717,5,672136599115846565,1,0,0),(362723,5,164616773359938203,1,1,2),(362743,5,127029402484390615,1,1,3),(362753,5,201977649567372401,1,1,2),(362759,5,411724731860976071,1,0,0),(362863,5,630341846879440159,1,0,0),(362903,5,192085721217653303,1,1,2),(362927,5,66202585301713631,1,1,2),(362953,5,547999679037194857,1,0,0),(362969,5,746212328839768409,1,0,0),(362977,5,457329153553077649,1,0,0),(362983,5,437949297364110055,1,0,0),(362987,5,589288784315617043,1,0,0)]
def pmScanW311027_54 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(363017,5,6175100403823145,1,1,3),(363019,5,546145195453465075,1,0,0),(363037,5,433511221067377765,1,0,0),(363043,5,674420302498523995,1,0,0),(363047,5,482582021187374759,1,0,0),(363059,5,206691979549262795,1,1,1),(363067,5,170802088867703875,1,1,3),(363149,5,279269312473002869,1,0,0),(363157,5,248662405825600621,1,1,2),(363173,5,685349793170767325,1,0,0),(363179,5,97587898058371667,1,1,1),(363199,5,25896022631095759,1,1,1),(363257,5,144352946696907833,1,1,3),(363269,5,158839018377621629,1,1,3),(363277,5,614178873387169525,1,0,0),(363313,5,65905469412111937,1,1,2),(363317,5,481683993846034637,1,0,0),(363359,5,569933947713849647,1,0,0),(363367,5,193557522428779879,1,1,1),(363373,5,263738318479463317,1,0,0),(363379,5,164207693719336075,1,1,2),(363397,5,730988230000254973,1,0,0),(363403,5,132408369407516275,1,1,3),(363437,5,148000970381709653,1,1,1),(363439,5,96783644023320799,1,1,3),(363463,5,489389275906775815,1,0,0),(363523,5,374160005912240251,1,0,0),(363529,5,121822993731024937,1,1,2),(363533,5,263509581438602741,1,0,0),(363557,5,81522070706809949,1,1,1),(363569,5,358565839244801345,1,0,0),(363577,5,494136129478413049,1,0,0),(363589,5,653774062341361981,1,0,0),(363619,5,252324729286983451,1,0,0),(363659,5,279076767008030579,1,0,0),(363677,5,212388349498595813,1,1,1),(363683,5,545853933733611227,1,0,0),(363719,5,48814306796211719,1,1,1),(363757,5,575744904047179285,1,0,0),(363767,5,311040521496957143,1,1,1),(363773,5,608445062623822469,1,0,0),(363799,5,87775748085363895,1,1,2),(363809,5,197196668874581585,1,0,0),(363829,5,470647188274466509,1,0,0),(363887,5,439986641256889631,1,0,0),(363947,5,230919217128997715,1,1,3),(363949,5,476163282201825109,1,0,0),(363967,5,742296610396254415,1,0,0),(363977,5,186431213111209577,1,0,0),(363989,5,670099395499932461,1,0,0)]
def pmScanW311027_55 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(364027,5,168639344941998211,1,1,2),(364069,5,543080289701566045,1,0,0),(364073,5,656285043194306057,1,0,0),(364079,5,518433980626741343,1,0,0),(364103,5,175873328511317639,1,1,2),(364129,5,698099618700089617,1,0,0),(364187,5,60868361135659235,1,1,1),(364193,5,727931544730893521,1,0,0),(364213,5,306596196652589389,1,0,0),(364223,5,61132529583848399,1,1,1),(364289,5,591558536768220785,1,0,0),(364313,5,543358983005799449,1,0,0),(364333,5,647600111603829205,1,0,0),(364349,5,236737506422219333,1,0,0),(364373,5,154591521960415661,1,0,0),(364417,5,560087815791310321,1,0,0),(364423,5,599170479697721671,1,0,0),(364433,5,211925115644522465,1,0,0),(364447,5,359167598226079471,1,0,0),(364459,5,434528218167118675,1,0,0),(364499,5,760550523684956459,1,0,0),(364513,5,188399841334865809,1,0,0),(364523,5,528229174704737555,1,0,0),(364537,5,310800343672598329,1,0,0),(364543,5,54383691432717967,1,1,1),(364583,5,477456672522069671,1,0,0),(364607,5,595786654500147791,1,0,0),(364627,5,54551479609552555,1,1,4),(364643,5,15592084656581915,1,1,1),(364657,5,237334604030041345,1,0,0),(364669,5,189518832973461253,1,1,1),(364699,5,605194733371812067,1,0,0),(364717,5,435242990571104341,1,0,0),(364739,5,526060773959915963,1,0,0),(364753,5,741769819280394913,1,0,0),(364759,5,697546173708223735,1,0,0),(364829,5,262714014016849253,1,0,0),(364853,5,317866190857838285,1,0,0),(364873,5,655495644780049129,1,0,0),(364879,5,495171474193462591,1,0,0),(364909,5,165739708941457813,1,1,1),(364919,5,286829351314617431,1,0,0),(364937,5,138929559857826473,1,0,0),(364943,5,11804478333248255,1,1,4),(364979,5,460839239976959051,1,0,0),(364993,5,88745891855255473,1,1,2),(364997,5,617719870728336317,1,0,0)]
def pmScanW311027_56 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(365003,5,34056176597124659,1,1,1),(365017,5,734747744119834969,1,0,0),(365039,5,392872178117914271,1,0,0),(365063,5,655686364902515399,1,0,0),(365069,5,133613145253067765,1,1,1),(365089,5,396585932423393617,1,0,0),(365119,5,345995120948481103,1,0,0),(365129,5,523568582608364009,1,0,0),(365137,5,535620141525098785,1,0,0),(365147,5,458799254690662691,1,0,0),(365159,5,242798725026408551,1,0,0),(365173,5,361856044245038989,1,0,0),(365179,5,539196934362483715,1,0,0),(365213,5,441746683691758565,1,0,0),(365249,5,282382030216812209,1,0,0),(365257,5,456969139974494569,1,0,0),(365293,5,372252264545185813,1,0,0),(365297,5,260795467464782465,1,0,0),(365327,5,442940558207748479,1,0,0),(365333,5,449470038280396781,1,0,0),(365357,5,366140449992414677,1,0,0),(365369,5,366236001418632185,1,0,0),(365377,5,167197877666766385,1,1,3),(365419,5,620893343093814163,1,0,0),(365423,5,716088853633318175,1,0,0),(365467,5,379792791540251107,1,0,0),(365473,5,245953531641833425,1,0,0),(365479,5,649186002513706279,1,0,0),(365489,5,398118601851061697,1,0,0),(365507,5,357978832559843003,1,0,0),(365509,5,120704960305047997,1,1,2),(365537,5,25321807190739857,1,1,2),(365557,5,238725177414486541,1,0,0),(365567,5,28745357950267535,1,1,3),(365587,5,34940519108926699,1,1,2),(365627,5,493231387239212099,1,0,0),(365669,5,754484973740892701,1,0,0),(365683,5,383408672927285131,1,0,0),(365689,5,715917966640945849,1,0,0),(365699,5,639740745350502395,1,0,0),(365747,5,471868432084323659,1,0,0),(365749,5,280028318160359245,1,0,0),(365759,5,543206147803110863,1,0,0),(365773,5,143470738213911349,1,0,0),(365797,5,711417522094266781,1,0,0),(365809,5,613944978458976385,1,0,0),(365837,5,306079102575885557,1,0,0),(365839,5,709442998909614463,1,0,0),(365903,5,325675513897678655,1,0,0),(365929,5,368413312197906121,1,0,0),(365969,5,319955398555101665,1,0,0),(365983,5,15360675469918447,1,1,2)]
def pmScanW311027_57 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(366013,5,212981084483933125,1,0,0),(366019,5,697251291524445883,1,0,0),(366029,5,128967651763647029,1,1,1),(366053,5,250605989712922781,1,0,0),(366077,5,544297221936574853,1,0,0),(366097,5,74819277089079649,1,1,1),(366103,5,696142785606394807,1,0,0),(366127,5,360606281133612127,1,0,0),(366133,5,399823873259814349,1,0,0),(366139,5,523749497771756611,1,0,0),(366167,5,191546862082302839,1,0,0),(366169,5,354402294350632153,1,0,0),(366173,5,601828711411899941,1,0,0),(366193,5,753474921961326337,1,0,0),(366217,5,471428891014845865,1,0,0),(366239,5,88533510068074991,1,1,1),(366259,5,58788457086938443,1,1,2),(366277,5,297565981998056125,1,0,0),(366287,5,330723041696633279,1,0,0),(366293,5,319602492801614381,1,0,0),(366307,5,226833528387427483,1,0,0),(366313,5,579315772132189513,1,0,0),(366329,5,328058599549214777,1,0,0),(366343,5,81727321600821703,1,1,2),(366347,5,4559826639271667,1,1,1),(366383,5,597790773266077535,1,0,0),(366397,5,680723295114724933,1,0,0),(366419,5,587993902060073387,1,0,0),(366433,5,671088873541001233,1,0,0),(366439,5,333955943450455399,1,0,0),(366463,5,196316177028323599,1,0,0),(366467,5,106234524197986043,1,1,1),(366497,5,358359105461625809,1,0,0),(366517,5,296476358303989837,1,0,0),(366547,5,541100627545026859,1,0,0),(366593,5,130782224955045233,1,1,2),(366599,5,568579883865908423,1,0,0),(366607,5,440583225846022783,1,0,0),(366677,5,198401106059188397,1,0,0),(366683,5,569010114351240995,1,0,0),(366697,5,704327779660233673,1,0,0),(366713,5,768138727683786425,1,0,0),(366727,5,345067623875967559,1,0,0),(366733,5,248555380779119989,1,0,0),(366853,5,285705870721846909,1,0,0),(366859,5,299615160951848179,1,0,0),(366869,5,399112497871977965,1,0,0),(366889,5,636955758094232329,1,0,0),(366907,5,356479892253758275,1,0,0),(366917,5,550974377632930877,1,0,0),(366923,5,474206604078529715,1,0,0),(366953,5,168431661248441033,1,0,0),(366973,5,636487720278405637,1,0,0)]
def pmScanW311027_58 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(367007,5,568782439731437807,1,0,0),(367019,5,233038504011376979,1,0,0),(367027,5,535338476372841547,1,0,0),(367033,5,270467949449231737,1,0,0),(367049,5,361663490929527401,1,0,0),(367069,5,461955587144705701,1,0,0),(367097,5,710014601983268153,1,0,0),(367127,5,326491267065900983,1,0,0),(367139,5,184664572391522651,1,0,0),(367163,5,134537190988656707,1,1,2),(367219,5,717392339241458059,1,0,0),(367229,5,546205721498037509,1,0,0),(367243,5,518985323159518579,1,0,0),(367259,5,69011831743013603,1,1,1),(367273,5,3887822679495049,1,1,2),(367307,5,623283996834875699,1,0,0),(367309,5,212057824737311029,1,0,0),(367313,5,389787583720452257,1,0,0),(367357,5,279040534308781189,1,0,0),(367369,5,633659839719504169,1,0,0),(367397,5,594349133471571293,1,0,0),(367427,5,536261082672335675,1,0,0),(367453,5,450851115665242405,1,0,0),(367457,5,397238316135545873,1,0,0),(367469,5,466791461188698005,1,0,0),(367519,5,339972289901852911,1,0,0),(367547,5,632818611507826883,1,0,0),(367573,5,172860221109550381,1,0,0),(367597,5,565601986911337237,1,0,0),(367603,5,189619883616774667,1,0,0),(367637,5,467435250368981741,1,0,0),(367649,5,553835933953517393,1,0,0),(367663,5,535250968902732895,1,0,0),(367673,5,493418541290238713,1,0,0),(367687,5,598868688943632007,1,0,0),(367699,5,416836175080772779,1,0,0),(367733,5,312680588582152589,1,0,0),(367777,5,754196555899064017,1,0,0),(367789,5,524440840871147605,1,0,0),(367819,5,298126180647280435,1,0,0),(367849,5,337048755193163593,1,0,0),(367853,5,531470828685635093,1,0,0),(367867,5,337091558490118531,1,0,0),(367883,5,406485166095867635,1,0,0),(367889,5,327420620659743329,1,0,0),(367909,5,568212454716154717,1,0,0),(367957,5,481139976443814829,1,0,0)]
def pmScanW311027_59 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(368029,5,53291419373856997,1,0,0),(368059,5,257877778680889027,1,0,0),(368083,5,428700226224205099,1,0,0),(368099,5,10995821876850587,1,1,2),(368107,5,206331921870774547,1,0,0),(368129,5,561452978874929009,1,0,0),(368149,5,477297409344480493,1,0,0),(368153,5,518119836899011865,1,0,0),(368189,5,612339070832092997,1,0,0),(368197,5,654933861269797693,1,0,0),(368227,5,649627567984108315,1,0,0),(368233,5,266838369171514825,1,0,0),(368273,5,497375423050993889,1,0,0),(368279,5,438163837760543543,1,0,0),(368287,5,66463097120739823,1,1,1),(368293,5,258393761052651997,1,0,0),(368323,5,5974404118644667,1,1,1),(368359,5,121174605610088935,1,0,0),(368363,5,27885338542921235,1,1,1),(368399,5,708633326915219327,1,0,0),(368443,5,680943048951554371,1,0,0),(368507,5,326568361317969155,1,0,0),(368513,5,406454043733583345,1,0,0),(368539,5,430072694912440291,1,0,0),(368597,5,573167202759028013,1,0,0),(368609,5,111378633071378321,1,0,0),(368633,5,307780946110961465,1,0,0),(368647,5,219995003712064711,1,0,0),(368653,5,761293077559561717,1,0,0),(368689,5,589592214599201089,1,0,0),(368717,5,0,0,0,0),(368729,5,0,0,0,0),(368737,5,0,0,0,0),(368773,5,499595538459431677,1,0,0),(368783,5,713826378632779775,1,0,0),(368833,5,498501571216697521,1,0,0),(368857,5,525342830461502041,1,0,0),(368899,5,287487629478880123,1,0,0),(368939,5,478159627654819283,1,0,0),(368947,5,761117542667663563,1,0,0)]
def pmScanW311027_60 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(369007,5,122479122554143519,1,0,0),(369023,5,762066936818389775,1,0,0),(369029,5,736608881754732029,1,0,0),(369067,5,561676870245086035,1,0,0),(369077,5,519370342348208717,1,0,0),(369079,5,605626333733413399,1,0,0),(369119,5,248691492439261871,1,0,0),(369133,5,134496563960509717,1,0,0),(369137,5,0,0,0,0),(369143,5,751272171999780311,1,0,0),(369169,5,279647645809968481,1,0,0),(369197,5,434725469545793237,1,0,0),(369247,5,744619244976656431,1,0,0),(369253,5,0,0,0,0),(369263,5,477004797055830047,1,0,0),(369269,5,0,0,0,0),(369283,5,312411248099466235,1,0,0),(369319,5,407203785785436199,1,0,0),(369353,5,0,0,0,0),(369407,5,450377086702163855,1,0,0),(369469,5,240498128233878085,1,0,0),(369487,5,122990394015122239,1,0,0),(369539,5,0,0,0,0),(369553,5,0,0,0,0),(369637,5,698464228862283421,1,0,0),(369647,5,523234166331998879,1,0,0),(369659,5,0,0,0,0),(369673,5,259888821050820649,1,0,0),(369703,5,0,0,0,0),(369709,5,0,0,0,0),(369739,5,119396382224045491,1,0,0),(369793,5,208744767330300145,1,0,0),(369827,5,353982539168462555,1,0,0),(369829,5,0,0,0,0),(369833,5,0,0,0,0),(369877,5,0,0,0,0),(369893,5,0,0,0,0),(369913,5,0,0,0,0),(369917,5,107511672961345157,1,0,0),(369947,5,0,0,0,0),(369959,5,0,0,0,0),(369983,5,487991543162281295,1,0,0),(369997,5,191607112035586741,1,0,0)]
def pmScanW311027_61 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(370003,5,123481742323450795,1,0,0),(370009,5,0,0,0,0),(370033,5,0,0,0,0),(370057,5,0,0,0,0),(370067,5,0,0,0,0),(370103,5,0,0,0,0),(370159,5,0,0,0,0),(370169,5,241156297526026553,1,0,0),(370193,5,706806357208658273,1,0,0),(370199,5,0,0,0,0),(370207,5,143379786417063535,1,0,0),(370213,5,32687824581346909,1,0,0),(370247,5,0,0,0,0),(370373,5,0,0,0,0),(370387,5,0,0,0,0),(370423,5,0,0,0,0),(370439,5,0,0,0,0),(370463,5,0,0,0,0),(370477,5,148733927739685333,1,0,0),(370493,5,126058750369730117,1,0,0),(370529,5,0,0,0,0),(370537,5,746187829023978697,1,0,0),(370547,5,0,0,0,0),(370597,5,0,0,0,0),(370603,5,641387284605585235,1,0,0),(370613,5,0,0,0,0),(370619,5,0,0,0,0),(370663,5,581010469429516519,1,0,0),(370673,5,62315380553006465,1,0,0),(370687,5,0,0,0,0),(370723,5,0,0,0,0),(370759,5,522841761338933383,1,0,0),(370793,5,0,0,0,0),(370813,5,0,0,0,0),(370837,5,411911025575302765,1,0,0),(370873,5,0,0,0,0),(370879,5,297201385292867023,1,0,0),(370883,5,0,0,0,0),(370897,5,610891007116481185,1,0,0),(370919,5,290028347392051175,1,0,0),(370949,5,0,0,0,0)]
def pmScanW311027_62 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(371027,5,463246255874119595,1,0,0),(371069,5,0,0,0,0),(371083,5,0,0,0,0),(371087,5,202729431913175807,1,0,0),(371143,4,528482170100045575,1,0,0),(371153,4,245277483687354785,1,0,0),(371177,4,153594501412198985,1,0,0),(371179,4,683050519042848019,1,0,0),(371213,4,329040056912333813,1,0,0),(371227,4,215518883150120803,1,0,0),(371233,4,17546421206612305,1,1,4),(371237,4,743827772731033181,1,0,0),(371249,4,170832698107070273,1,0,0),(371257,4,151836210162875641,1,1,2),(371299,4,157794319027960603,1,1,2),(371303,4,421799861134248551,1,0,0),(371339,4,722088216596000627,1,0,0),(371353,4,221024703904239769,1,0,0),(371359,4,639229844701822447,1,0,0),(371383,4,263859720190602007,1,0,0),(371387,4,345968610016806851,1,0,0),(371389,4,285148423405422277,1,0,0),(371417,4,662662187082836057,1,0,0),(371447,4,283600587898575575,1,0,0),(371453,4,304613280688387205,1,0,0),(371479,4,698569298108829367,1,0,0),(371509,4,484981773470131405,1,0,0),(371513,4,762357040532585465,1,0,0),(371549,4,735564367580488997,1,0,0),(371573,4,62758969687133837,1,1,2),(371587,4,222725201572045051,1,0,0),(371627,4,579472856673250643,1,0,0),(371633,4,137202576242949569,1,0,0),(371639,4,396538699153093655,1,0,0),(371663,4,324085769860218047,1,0,0),(371669,4,470832681663923501,1,0,0),(371699,4,513385115830738955,1,0,0),(371719,4,212088202107245767,1,0,0),(371737,4,677278476000581401,1,0,0),(371779,4,176030270538744379,1,0,0),(371797,4,328842297699719341,1,0,0),(371837,4,125734186006730501,1,0,0),(371843,4,617137874307756539,1,0,0),(371857,4,388088918912062177,1,0,0),(371873,4,256676821674548945,1,0,0),(371927,4,167524844896608503,1,0,0),(371929,4,765019399627312729,1,0,0),(371957,4,352824779239505165,1,0,0)]
def pmScanW311027_63 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(372013,4,644565171634245589,1,0,0),(372049,4,503685785805084193,1,0,0),(372059,4,386961746282205731,1,0,0),(372067,4,168426497961181723,1,0,0),(372137,4,61161298151966345,1,0,0),(372167,4,746933342582086919,1,0,0),(372173,4,241014770978640437,1,0,0),(372179,4,69391315948837163,1,1,1),(372223,4,136559259272447119,1,1,2),(372263,4,94813016497230503,1,0,0),(372269,4,199238094124472021,1,0,0),(372277,4,442523858065501645,1,0,0),(372293,4,662975834064216893,1,0,0),(372299,4,132622192814368691,1,1,1),(372313,4,518987044902767833,1,0,0),(372353,4,210759770562152177,1,0,0),(372367,4,755775068673119743,1,0,0),(372377,4,278418983262080153,1,0,0),(372397,4,473948951256003157,1,0,0),(372409,4,664675561531754617,1,0,0),(372413,4,361868021440507589,1,0,0),(372473,4,685721980402073657,1,0,0),(372497,4,314454304518707297,1,0,0),(372523,4,733403266444063699,1,0,0),(372539,4,40145401611576131,1,1,2),(372607,4,197108572040228623,1,0,0),(372613,4,192906124648717309,1,0,0),(372629,4,4369272344926061,1,1,2),(372637,4,590830209971962597,1,0,0),(372677,4,703961060869722557,1,0,0),(372689,4,530245937725311905,1,0,0),(372707,4,132891300434662811,1,0,0),(372719,4,371766703900470431,1,0,0),(372733,4,312742794279826309,1,0,0),(372763,4,742235835356823907,1,0,0),(372769,4,0,0,0,0),(372773,4,532814872825358429,1,0,0),(372797,4,752065010115988805,1,0,0),(372803,4,174441050509235771,1,0,0),(372809,4,0,0,0,0),(372817,4,0,0,0,0),(372829,4,561741229905939493,1,0,0),(372833,4,572247237611591441,1,0,0),(372839,4,536257785712597607,1,0,0),(372847,4,439068553770671647,1,0,0),(372859,4,393439599118802947,1,0,0),(372917,4,775918802460937037,1,0,0),(372943,4,347661985793078719,1,0,0),(372973,4,487602435695240725,1,0,0),(372979,4,84995247615232267,1,0,0)]
def pmScanW311027_64 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(373007,4,114621606616808831,1,0,0),(373019,4,588248847920723555,1,0,0),(373049,4,301347202951343609,1,0,0),(373063,4,34257155148420487,1,1,2),(373127,4,39227769262527815,1,0,0),(373187,4,0,0,0,0),(373193,4,0,0,0,0),(373207,4,781181477846632951,1,0,0),(373229,4,489226207843735829,1,0,0),(373273,4,732934842837561625,1,0,0),(373327,4,0,0,0,0),(373343,4,169712694283092527,1,0,0),(373349,4,704791369242937373,1,0,0),(373357,4,99040505359465621,1,0,0),(373363,4,641726187717807499,1,0,0),(373379,4,0,0,0,0),(373393,4,9891443813211361,1,1,1),(373447,4,607420169161609735,1,0,0),(373453,4,12020571488410933,1,1,2),(373459,4,279439514605191211,1,0,0),(373463,4,0,0,0,0),(373487,4,0,0,0,0),(373489,4,0,0,0,0),(373517,4,211098285613570805,1,0,0),(373567,4,0,0,0,0),(373613,4,83379805860229013,1,1,1),(373649,4,752104815629356001,1,0,0),(373657,4,547891437958031257,1,0,0),(373669,4,4811106919740637,1,1,2),(373693,4,646798121748880837,1,0,0),(373753,4,329888012426476345,1,0,0),(373757,4,0,0,0,0),(373777,4,396826372042605409,1,0,0),(373783,4,225047483734266295,1,0,0),(373823,4,75575657503885391,1,0,0),(373837,4,0,0,0,0),(373859,4,100347206919209243,1,0,0),(373903,4,507991618233167359,1,0,0),(373909,4,80517222455917165,1,1,2),(373937,4,498349296679515329,1,0,0),(373943,4,445397460199743767,1,0,0),(373963,4,634540320657489715,1,0,0),(373987,4,0,0,0,0),(373999,4,738829114469514655,1,0,0)]
def pmScanW311027_65 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(374009,4,446951940644690489,1,0,0),(374029,4,361645202600044789,1,0,0),(374047,4,0,0,0,0),(374063,4,0,0,0,0),(374069,4,0,0,0,0),(374083,4,132302667447091003,1,0,0),(374089,4,70001245973911273,1,0,0),(374093,4,0,0,0,0),(374117,4,392418086368004381,1,0,0),(374149,4,0,0,0,0),(374159,4,667455508160846591,1,0,0),(374173,4,0,0,0,0),(374177,4,470820507655243217,1,0,0),(374189,4,0,0,0,0),(374203,4,140531469032367811,1,0,0),(374239,4,44598110419954351,1,0,0),(374287,4,626302894325609599,1,0,0),(374299,4,257055167165308771,1,0,0),(374317,4,0,0,0,0),(374359,4,0,0,0,0),(374399,4,570516629140854287,1,0,0),(374443,4,394131888359105107,1,0,0),(374447,4,561752105718992351,1,0,0),(374483,4,528972012095759915,1,0,0),(374537,4,0,0,0,0),(374587,4,375848001887724355,1,0,0),(374603,4,422590876428371123,1,0,0),(374639,4,0,0,0,0),(374653,4,0,0,0,0),(374677,4,673235273632039789,1,0,0),(374687,4,72670551314682095,1,0,0),(374713,4,0,0,0,0),(374719,4,0,0,0,0),(374729,4,86696329452440681,1,0,0),(374783,4,545757139295934095,1,0,0),(374789,4,0,0,0,0),(374797,4,75025501314451957,1,0,0),(374807,4,0,0,0,0),(374819,4,136449509148958043,1,0,0),(374839,4,0,0,0,0),(374849,4,0,0,0,0),(374887,4,56464161882943591,1,0,0),(374903,4,0,0,0,0),(374909,4,758953227879202565,1,0,0),(374929,4,25450858004883169,1,0,0),(374939,4,171951807070390499,1,0,0),(374953,4,333530734691920777,1,0,0),(374987,4,0,0,0,0),(374989,4,0,0,0,0),(374993,4,0,0,0,0)]
def pmScanW311027_66 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(375017,4,0,0,0,0),(375029,4,543156271751200013,1,0,0),(375043,4,0,0,0,0),(375049,4,79616001048578857,1,0,0),(375059,4,0,0,0,0),(375083,4,0,0,0,0),(375097,4,0,0,0,0),(375113,4,0,0,0,0),(375119,4,700773942468287807,1,0,0),(375127,4,0,0,0,0),(375149,4,669801497753173397,1,0,0),(375157,4,0,0,0,0),(375163,4,101447433334749955,1,0,0),(375169,4,0,0,0,0),(375203,4,657514257324721115,1,0,0),(375209,4,0,0,0,0),(375223,4,0,0,0,0),(375227,4,0,0,0,0),(375233,4,0,0,0,0),(375247,4,0,0,0,0),(375253,4,0,0,0,0),(375259,4,0,0,0,0),(375283,4,0,0,0,0),(375359,4,0,0,0,0),(375367,4,0,0,0,0),(375373,4,0,0,0,0),(375407,4,510189836577751583,1,0,0),(375413,4,0,0,0,0),(375443,4,623789073401029739,1,0,0),(375449,4,0,0,0,0),(375457,4,0,0,0,0),(375527,4,467935778151316967,1,0,0),(375533,4,0,0,0,0),(375553,4,118987075368518257,1,0,0),(375559,4,0,0,0,0),(375563,4,253292334827021555,1,0,0),(375569,4,685359298377542753,1,0,0),(375623,4,0,0,0,0),(375643,4,0,0,0,0),(375647,4,0,0,0,0),(375667,4,332568631496802955,1,0,0),(375673,4,199259563791178681,1,0,0),(375703,4,0,0,0,0),(375707,4,0,0,0,0),(375709,4,0,0,0,0),(375743,4,628447214758406351,1,0,0),(375757,4,266254024686172213,1,0,0),(375779,4,767411559532847003,1,0,0),(375787,4,705103271041994515,1,0,0),(375799,4,610050473494556119,1,0,0),(375833,4,0,0,0,0),(375857,4,443806711865763137,1,0,0),(375899,4,708293711542234403,1,0,0),(375923,4,0,0,0,0),(375967,4,0,0,0,0),(375979,4,0,0,0,0),(375983,4,0,0,0,0),(375997,4,0,0,0,0)]
def pmScanW311027_67 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(376003,4,0,0,0,0),(376009,4,0,0,0,0),(376039,4,0,0,0,0),(376049,4,0,0,0,0),(376063,4,0,0,0,0),(376099,4,0,0,0,0),(376127,4,0,0,0,0),(376133,4,0,0,0,0),(376147,4,0,0,0,0),(376183,4,349106803970612311,1,0,0),(376199,4,0,0,0,0),(376283,4,0,0,0,0),(376297,4,0,0,0,0),(376373,4,0,0,0,0),(376393,4,0,0,0,0),(376399,4,348386157775701055,1,0,0),(376463,4,0,0,0,0),(376469,4,0,0,0,0),(376477,4,0,0,0,0),(376483,4,471821212379273947,1,0,0),(376529,4,0,0,0,0),(376547,4,0,0,0,0),(376577,4,0,0,0,0),(376583,4,0,0,0,0),(376589,4,0,0,0,0),(376603,4,0,0,0,0),(376609,4,0,0,0,0),(376627,4,0,0,0,0),(376633,4,0,0,0,0),(376639,4,0,0,0,0),(376679,4,0,0,0,0),(376687,4,570875685249806623,1,0,0),(376709,4,0,0,0,0),(376729,4,0,0,0,0),(376757,4,0,0,0,0),(376759,4,0,0,0,0),(376787,4,0,0,0,0),(376793,4,0,0,0,0),(376807,4,0,0,0,0),(376819,4,0,0,0,0),(376823,4,0,0,0,0),(376837,4,0,0,0,0),(376847,4,0,0,0,0),(376889,4,0,0,0,0),(376897,4,0,0,0,0),(376927,4,0,0,0,0),(376933,4,0,0,0,0),(376949,4,0,0,0,0),(376963,4,0,0,0,0),(376969,4,0,0,0,0)]
def pmScanW311027_68 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(377059,4,0,0,0,0),(377099,4,0,0,0,0),(377123,4,0,0,0,0),(377129,4,0,0,0,0),(377137,4,0,0,0,0),(377173,4,0,0,0,0),(377183,4,0,0,0,0),(377197,4,0,0,0,0),(377219,4,0,0,0,0),(377257,4,0,0,0,0),(377263,4,0,0,0,0),(377297,4,0,0,0,0),(377339,4,0,0,0,0),(377347,4,0,0,0,0),(377353,4,0,0,0,0),(377369,4,0,0,0,0),(377387,4,0,0,0,0),(377393,4,0,0,0,0),(377459,4,0,0,0,0),(377477,4,0,0,0,0),(377513,4,0,0,0,0),(377527,4,0,0,0,0),(377537,4,0,0,0,0),(377543,4,0,0,0,0),(377557,4,0,0,0,0),(377563,4,0,0,0,0),(377593,4,0,0,0,0),(377599,4,0,0,0,0),(377617,4,0,0,0,0),(377633,4,0,0,0,0),(377653,4,0,0,0,0),(377687,4,0,0,0,0),(377717,4,0,0,0,0),(377737,4,0,0,0,0),(377779,4,0,0,0,0),(377789,4,0,0,0,0),(377809,4,0,0,0,0),(377827,4,0,0,0,0),(377843,4,0,0,0,0),(377873,4,0,0,0,0),(377887,4,0,0,0,0),(377963,4,0,0,0,0),(377999,4,0,0,0,0)]
def pmScanW311027_69 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(378019,4,0,0,0,0),(378023,4,0,0,0,0),(378083,4,0,0,0,0),(378089,4,0,0,0,0),(378137,4,0,0,0,0),(378149,4,0,0,0,0),(378163,4,0,0,0,0),(378167,4,0,0,0,0),(378179,4,0,0,0,0),(378193,4,0,0,0,0),(378223,4,0,0,0,0),(378229,4,0,0,0,0),(378269,4,0,0,0,0),(378277,4,0,0,0,0),(378283,4,0,0,0,0),(378317,4,0,0,0,0),(378353,4,0,0,0,0),(378439,4,0,0,0,0),(378467,4,0,0,0,0),(378493,4,0,0,0,0),(378503,4,0,0,0,0),(378509,4,0,0,0,0),(378523,4,0,0,0,0),(378559,4,0,0,0,0),(378569,4,0,0,0,0),(378583,4,0,0,0,0),(378593,4,0,0,0,0),(378619,4,0,0,0,0),(378629,4,0,0,0,0),(378667,4,0,0,0,0),(378683,4,0,0,0,0),(378713,4,0,0,0,0),(378739,4,0,0,0,0),(378779,4,0,0,0,0),(378793,4,0,0,0,0),(378809,4,0,0,0,0),(378817,4,0,0,0,0),(378823,4,0,0,0,0),(378893,4,0,0,0,0),(378919,4,0,0,0,0),(378929,4,0,0,0,0),(378949,4,0,0,0,0),(378977,4,0,0,0,0),(378997,4,0,0,0,0)]
def pmScanW311027_70 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(379007,4,0,0,0,0),(379013,4,0,0,0,0),(379033,4,0,0,0,0),(379039,4,0,0,0,0),(379073,4,0,0,0,0),(379087,4,0,0,0,0),(379097,4,0,0,0,0),(379123,4,0,0,0,0),(379133,4,0,0,0,0),(379147,4,0,0,0,0),(379157,4,0,0,0,0),(379187,4,0,0,0,0),(379189,4,0,0,0,0),(379199,4,0,0,0,0),(379207,4,0,0,0,0),(379273,4,0,0,0,0),(379277,4,0,0,0,0),(379283,4,0,0,0,0),(379307,4,0,0,0,0),(379319,4,0,0,0,0),(379333,4,0,0,0,0),(379343,4,0,0,0,0),(379369,4,0,0,0,0),(379397,4,0,0,0,0),(379417,4,0,0,0,0),(379433,4,0,0,0,0),(379439,4,0,0,0,0),(379459,4,0,0,0,0),(379549,4,0,0,0,0),(379573,4,0,0,0,0),(379579,4,0,0,0,0),(379607,4,0,0,0,0),(379633,4,0,0,0,0),(379649,4,0,0,0,0),(379663,4,0,0,0,0),(379679,4,0,0,0,0),(379693,4,0,0,0,0),(379699,4,0,0,0,0),(379703,4,0,0,0,0),(379727,4,0,0,0,0),(379777,4,0,0,0,0),(379787,4,0,0,0,0),(379817,4,0,0,0,0),(379837,4,0,0,0,0),(379853,4,0,0,0,0),(379859,4,0,0,0,0),(379889,4,0,0,0,0),(379903,4,0,0,0,0),(379909,4,0,0,0,0),(379913,4,0,0,0,0),(379927,4,0,0,0,0),(379963,4,0,0,0,0),(379979,4,0,0,0,0),(379993,4,0,0,0,0),(379997,4,0,0,0,0),(379999,4,0,0,0,0)]
def pmScanW311027_71 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(380047,4,0,0,0,0),(380117,4,0,0,0,0),(380147,4,0,0,0,0),(380179,4,0,0,0,0),(380189,4,0,0,0,0),(380197,4,0,0,0,0),(380203,4,0,0,0,0),(380207,4,0,0,0,0),(380267,4,0,0,0,0),(380299,4,0,0,0,0),(380309,4,0,0,0,0),(380327,4,0,0,0,0),(380329,4,0,0,0,0),(380333,4,0,0,0,0),(380363,4,0,0,0,0),(380377,4,0,0,0,0),(380383,4,0,0,0,0),(380417,4,0,0,0,0),(380447,4,0,0,0,0),(380453,4,0,0,0,0),(380459,4,0,0,0,0),(380483,4,0,0,0,0),(380503,4,0,0,0,0),(380533,4,0,0,0,0),(380557,4,0,0,0,0),(380623,4,0,0,0,0),(380629,4,0,0,0,0),(380707,4,0,0,0,0),(380713,4,0,0,0,0),(380729,4,0,0,0,0),(380753,4,0,0,0,0),(380777,4,0,0,0,0),(380797,4,0,0,0,0),(380803,4,0,0,0,0),(380819,4,0,0,0,0),(380837,4,0,0,0,0),(380839,4,0,0,0,0),(380867,4,0,0,0,0),(380869,4,0,0,0,0),(380909,4,0,0,0,0),(380917,4,0,0,0,0),(380929,4,0,0,0,0),(380957,4,0,0,0,0),(380977,4,0,0,0,0)]
def pmScanW311027_72 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(381019,4,0,0,0,0),(381037,4,0,0,0,0),(381047,4,0,0,0,0),(381077,4,0,0,0,0),(381097,4,0,0,0,0),(381103,4,0,0,0,0),(381167,4,0,0,0,0),(381169,4,0,0,0,0),(381209,4,0,0,0,0),(381223,4,0,0,0,0),(381233,4,0,0,0,0),(381239,4,0,0,0,0),(381253,4,0,0,0,0),(381287,4,0,0,0,0),(381289,4,0,0,0,0),(381343,4,0,0,0,0),(381373,4,0,0,0,0),(381377,4,0,0,0,0),(381383,4,0,0,0,0),(381413,4,0,0,0,0),(381419,4,0,0,0,0),(381439,4,0,0,0,0),(381443,4,0,0,0,0),(381467,4,0,0,0,0),(381509,4,0,0,0,0),(381523,4,0,0,0,0),(381527,4,0,0,0,0),(381533,4,0,0,0,0),(381559,4,0,0,0,0),(381569,4,0,0,0,0),(381607,4,0,0,0,0),(381629,4,0,0,0,0),(381637,4,0,0,0,0),(381659,4,0,0,0,0),(381673,4,0,0,0,0),(381707,4,0,0,0,0),(381713,4,0,0,0,0),(381737,4,0,0,0,0),(381749,4,0,0,0,0),(381757,4,0,0,0,0),(381793,4,0,0,0,0),(381817,4,0,0,0,0),(381853,4,0,0,0,0),(381859,4,0,0,0,0),(381917,4,0,0,0,0),(381937,4,0,0,0,0),(381943,4,0,0,0,0)]
def pmScanW311027_73 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(382003,4,0,0,0,0),(382037,4,0,0,0,0),(382069,4,0,0,0,0),(382073,4,0,0,0,0),(382087,4,0,0,0,0),(382163,4,0,0,0,0),(382189,4,0,0,0,0),(382253,4,0,0,0,0),(382267,4,0,0,0,0),(382303,4,0,0,0,0),(382357,4,0,0,0,0),(382363,4,0,0,0,0),(382373,4,0,0,0,0),(382427,4,0,0,0,0),(382429,4,0,0,0,0),(382457,4,0,0,0,0),(382463,4,0,0,0,0),(382493,4,0,0,0,0),(382519,4,0,0,0,0),(382549,4,0,0,0,0),(382553,4,0,0,0,0),(382567,4,0,0,0,0),(382583,4,0,0,0,0),(382589,4,0,0,0,0),(382643,4,0,0,0,0),(382693,4,0,0,0,0),(382703,4,0,0,0,0),(382709,4,0,0,0,0),(382727,4,0,0,0,0),(382763,4,0,0,0,0),(382769,4,0,0,0,0),(382777,4,0,0,0,0),(382807,4,0,0,0,0),(382813,4,0,0,0,0),(382843,4,0,0,0,0),(382847,4,0,0,0,0),(382867,4,0,0,0,0),(382883,4,0,0,0,0),(382919,4,0,0,0,0),(382933,4,0,0,0,0),(382939,4,0,0,0,0),(382979,4,0,0,0,0)]
def pmScanW311027_74 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(383023,4,0,0,0,0),(383029,4,0,0,0,0),(383077,4,0,0,0,0),(383107,4,0,0,0,0),(383113,4,0,0,0,0),(383143,4,0,0,0,0),(383147,4,0,0,0,0),(383179,4,0,0,0,0),(383219,4,0,0,0,0),(383267,4,0,0,0,0),(383297,4,0,0,0,0),(383303,4,0,0,0,0),(383347,4,0,0,0,0),(383393,4,0,0,0,0),(383399,4,0,0,0,0),(383417,4,0,0,0,0),(383429,4,0,0,0,0),(383459,4,0,0,0,0),(383483,4,0,0,0,0),(383519,4,0,0,0,0),(383527,4,0,0,0,0),(383533,3,0,0,0,0),(383549,3,0,0,0,0),(383557,3,0,0,0,0),(383609,3,0,0,0,0),(383623,3,0,0,0,0),(383627,3,0,0,0,0),(383633,3,0,0,0,0),(383659,3,0,0,0,0),(383683,3,0,0,0,0),(383693,3,0,0,0,0),(383723,3,0,0,0,0),(383729,3,0,0,0,0),(383753,3,0,0,0,0),(383759,3,0,0,0,0),(383767,3,0,0,0,0),(383777,3,0,0,0,0),(383807,3,0,0,0,0),(383813,3,0,0,0,0),(383833,3,0,0,0,0),(383837,3,0,0,0,0),(383869,3,0,0,0,0),(383917,3,0,0,0,0),(383963,3,0,0,0,0),(383969,3,0,0,0,0),(383983,3,0,0,0,0)]
def pmScanW311027_75 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(384017,3,0,0,0,0),(384029,3,0,0,0,0),(384067,3,0,0,0,0),(384079,3,0,0,0,0),(384089,3,0,0,0,0),(384107,3,0,0,0,0),(384113,3,0,0,0,0),(384143,3,0,0,0,0),(384157,3,0,0,0,0),(384173,3,0,0,0,0),(384187,3,0,0,0,0),(384193,3,0,0,0,0),(384227,3,0,0,0,0),(384247,3,0,0,0,0),(384253,3,0,0,0,0),(384257,3,0,0,0,0),(384277,3,0,0,0,0),(384289,3,0,0,0,0),(384299,3,0,0,0,0),(384317,3,0,0,0,0),(384359,3,0,0,0,0),(384367,3,0,0,0,0),(384383,3,0,0,0,0),(384403,3,0,0,0,0),(384407,3,0,0,0,0),(384437,3,0,0,0,0),(384473,3,0,0,0,0),(384479,3,0,0,0,0),(384487,3,0,0,0,0),(384509,3,0,0,0,0),(384533,3,0,0,0,0),(384547,3,0,0,0,0),(384577,3,0,0,0,0),(384589,3,0,0,0,0),(384599,3,0,0,0,0),(384619,3,0,0,0,0),(384673,3,0,0,0,0),(384697,3,0,0,0,0),(384719,3,0,0,0,0),(384733,3,0,0,0,0),(384737,3,0,0,0,0),(384757,3,0,0,0,0),(384773,3,0,0,0,0),(384779,3,0,0,0,0),(384817,3,0,0,0,0),(384827,3,0,0,0,0),(384907,3,0,0,0,0),(384913,3,0,0,0,0),(384919,3,0,0,0,0)]
def pmScanW311027_76 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(385013,3,0,0,0,0),(385027,3,0,0,0,0),(385039,3,0,0,0,0),(385069,3,0,0,0,0),(385079,3,0,0,0,0),(385087,3,0,0,0,0),(385109,3,0,0,0,0),(385129,3,0,0,0,0),(385139,3,0,0,0,0),(385153,3,0,0,0,0),(385159,3,0,0,0,0),(385193,3,0,0,0,0),(385199,3,0,0,0,0),(385223,3,0,0,0,0),(385249,3,0,0,0,0),(385279,3,0,0,0,0),(385289,3,0,0,0,0),(385327,3,0,0,0,0),(385397,3,0,0,0,0),(385403,3,0,0,0,0),(385417,3,0,0,0,0),(385433,3,0,0,0,0),(385493,3,0,0,0,0),(385537,3,0,0,0,0),(385559,3,0,0,0,0),(385573,3,0,0,0,0),(385579,3,0,0,0,0),(385597,3,0,0,0,0),(385607,3,0,0,0,0),(385639,3,0,0,0,0),(385657,3,0,0,0,0),(385663,3,0,0,0,0),(385709,3,0,0,0,0),(385739,3,0,0,0,0),(385783,3,0,0,0,0),(385793,3,0,0,0,0),(385817,3,0,0,0,0),(385843,3,0,0,0,0),(385859,3,0,0,0,0),(385877,3,0,0,0,0),(385907,3,0,0,0,0),(385927,3,0,0,0,0),(385943,3,0,0,0,0),(385997,3,0,0,0,0)]
def pmScanW311027_77 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(386017,3,0,0,0,0),(386039,3,0,0,0,0),(386047,3,0,0,0,0),(386083,3,0,0,0,0),(386117,3,0,0,0,0),(386119,3,0,0,0,0),(386129,3,0,0,0,0),(386143,3,0,0,0,0),(386153,3,0,0,0,0),(386159,3,0,0,0,0),(386173,3,0,0,0,0),(386227,3,0,0,0,0),(386237,3,0,0,0,0),(386249,3,0,0,0,0),(386263,3,0,0,0,0),(386279,3,0,0,0,0),(386297,3,0,0,0,0),(386299,3,0,0,0,0),(386329,3,0,0,0,0),(386333,3,0,0,0,0),(386339,3,0,0,0,0),(386363,3,0,0,0,0),(386369,3,0,0,0,0),(386383,3,0,0,0,0),(386413,3,0,0,0,0),(386437,3,0,0,0,0),(386489,3,0,0,0,0),(386537,3,0,0,0,0),(386543,3,0,0,0,0),(386549,3,0,0,0,0),(386587,3,0,0,0,0),(386609,3,0,0,0,0),(386629,3,0,0,0,0),(386647,3,0,0,0,0),(386677,3,0,0,0,0),(386689,3,0,0,0,0),(386693,3,0,0,0,0),(386713,3,0,0,0,0),(386719,3,0,0,0,0),(386747,3,0,0,0,0),(386777,3,0,0,0,0),(386809,3,0,0,0,0),(386839,3,0,0,0,0),(386887,3,0,0,0,0),(386927,3,0,0,0,0),(386963,3,0,0,0,0),(386977,3,0,0,0,0),(386987,3,0,0,0,0),(386993,3,0,0,0,0)]
def pmScanW311027_78 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(387007,3,0,0,0,0),(387047,3,0,0,0,0),(387077,3,0,0,0,0),(387083,3,0,0,0,0),(387089,3,0,0,0,0),(387109,3,0,0,0,0),(387137,3,0,0,0,0),(387173,3,0,0,0,0),(387187,3,0,0,0,0),(387197,3,0,0,0,0),(387203,3,0,0,0,0),(387253,3,0,0,0,0),(387263,3,0,0,0,0),(387307,3,0,0,0,0),(387313,3,0,0,0,0),(387329,3,0,0,0,0),(387397,3,0,0,0,0),(387403,3,0,0,0,0),(387433,3,0,0,0,0),(387449,3,0,0,0,0),(387463,3,0,0,0,0),(387503,3,0,0,0,0),(387509,3,0,0,0,0),(387529,3,0,0,0,0),(387587,3,0,0,0,0),(387623,3,0,0,0,0),(387659,3,0,0,0,0),(387677,3,0,0,0,0),(387679,3,0,0,0,0),(387683,3,0,0,0,0),(387707,3,0,0,0,0),(387727,3,0,0,0,0),(387743,3,0,0,0,0),(387749,3,0,0,0,0),(387763,3,0,0,0,0),(387799,3,0,0,0,0),(387839,3,0,0,0,0),(387853,3,0,0,0,0),(387917,3,0,0,0,0),(387953,3,0,0,0,0),(387967,3,0,0,0,0),(387973,3,0,0,0,0),(387977,3,0,0,0,0)]
def pmScanW311027_79 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(388009,3,0,0,0,0),(388099,3,0,0,0,0),(388117,3,0,0,0,0),(388133,3,0,0,0,0),(388159,3,0,0,0,0),(388163,3,0,0,0,0),(388169,3,0,0,0,0),(388177,3,0,0,0,0),(388183,3,0,0,0,0),(388187,3,0,0,0,0),(388237,3,0,0,0,0),(388253,3,0,0,0,0),(388259,3,0,0,0,0),(388273,3,0,0,0,0),(388313,3,0,0,0,0),(388363,3,0,0,0,0),(388369,3,0,0,0,0),(388373,3,0,0,0,0),(388477,3,0,0,0,0),(388483,3,0,0,0,0),(388489,3,0,0,0,0),(388499,3,0,0,0,0),(388519,3,0,0,0,0),(388567,3,0,0,0,0),(388573,3,0,0,0,0),(388657,3,0,0,0,0),(388673,3,0,0,0,0),(388693,3,0,0,0,0),(388699,3,0,0,0,0),(388727,3,0,0,0,0),(388757,3,0,0,0,0),(388777,3,0,0,0,0),(388789,3,0,0,0,0),(388793,3,0,0,0,0),(388813,3,0,0,0,0),(388859,3,0,0,0,0),(388897,3,0,0,0,0),(388903,3,0,0,0,0),(388933,3,0,0,0,0),(388937,3,0,0,0,0)]
def pmScanW311027_80 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(389003,3,0,0,0,0),(389023,3,0,0,0,0),(389027,3,0,0,0,0),(389029,3,0,0,0,0),(389057,3,0,0,0,0),(389083,3,0,0,0,0),(389099,3,0,0,0,0),(389149,3,0,0,0,0),(389189,3,0,0,0,0),(389219,3,0,0,0,0),(389227,3,0,0,0,0),(389269,3,0,0,0,0),(389273,3,0,0,0,0),(389287,3,0,0,0,0),(389297,3,0,0,0,0),(389303,3,0,0,0,0),(389357,3,0,0,0,0),(389399,3,0,0,0,0),(389437,3,0,0,0,0),(389447,3,0,0,0,0),(389479,3,0,0,0,0),(389483,3,0,0,0,0),(389507,3,0,0,0,0),(389513,3,0,0,0,0),(389527,3,0,0,0,0),(389533,3,0,0,0,0),(389539,3,0,0,0,0),(389563,3,0,0,0,0),(389567,3,0,0,0,0),(389569,3,0,0,0,0),(389629,3,0,0,0,0),(389659,3,0,0,0,0),(389687,3,0,0,0,0),(389699,3,0,0,0,0),(389713,3,0,0,0,0),(389723,3,0,0,0,0),(389743,3,0,0,0,0),(389749,3,0,0,0,0),(389773,3,0,0,0,0),(389783,3,0,0,0,0),(389797,3,0,0,0,0),(389819,3,0,0,0,0),(389839,3,0,0,0,0),(389849,3,0,0,0,0),(389867,3,0,0,0,0),(389897,3,0,0,0,0),(389903,3,0,0,0,0),(389923,3,0,0,0,0),(389927,3,0,0,0,0),(389947,3,0,0,0,0),(389953,3,0,0,0,0),(389989,3,0,0,0,0)]
def pmScanW311027_81 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(390043,3,0,0,0,0),(390067,3,0,0,0,0),(390077,3,0,0,0,0),(390107,3,0,0,0,0),(390109,3,0,0,0,0),(390113,3,0,0,0,0),(390119,3,0,0,0,0),(390157,3,0,0,0,0),(390193,3,0,0,0,0),(390199,3,0,0,0,0),(390263,3,0,0,0,0),(390289,3,0,0,0,0),(390323,3,0,0,0,0),(390343,3,0,0,0,0),(390347,3,0,0,0,0),(390353,3,0,0,0,0),(390359,3,0,0,0,0),(390367,3,0,0,0,0),(390373,3,0,0,0,0),(390389,3,0,0,0,0),(390407,3,0,0,0,0),(390413,3,0,0,0,0),(390437,3,0,0,0,0),(390449,3,0,0,0,0),(390463,3,0,0,0,0),(390479,3,0,0,0,0),(390487,3,0,0,0,0),(390493,3,0,0,0,0),(390527,3,0,0,0,0),(390539,3,0,0,0,0),(390553,3,0,0,0,0),(390653,3,0,0,0,0),(390673,3,0,0,0,0),(390703,3,0,0,0,0),(390707,3,0,0,0,0),(390737,3,0,0,0,0),(390739,3,0,0,0,0),(390743,3,0,0,0,0),(390763,3,0,0,0,0),(390809,3,0,0,0,0),(390829,3,0,0,0,0),(390877,3,0,0,0,0),(390883,3,0,0,0,0),(390889,3,0,0,0,0),(390893,3,0,0,0,0),(390953,3,0,0,0,0),(390959,3,0,0,0,0),(390967,3,0,0,0,0),(390989,3,0,0,0,0)]
def pmScanW311027_82 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(391009,3,0,0,0,0),(391019,3,0,0,0,0),(391057,3,0,0,0,0),(391067,3,0,0,0,0),(391073,3,0,0,0,0),(391103,3,0,0,0,0),(391117,3,0,0,0,0),(391159,3,0,0,0,0),(391163,3,0,0,0,0),(391177,3,0,0,0,0),(391199,3,0,0,0,0),(391219,3,0,0,0,0),(391247,3,0,0,0,0),(391249,3,0,0,0,0),(391283,3,0,0,0,0),(391337,3,0,0,0,0),(391367,3,0,0,0,0),(391373,3,0,0,0,0),(391379,3,0,0,0,0),(391393,3,0,0,0,0),(391397,3,0,0,0,0),(391403,3,0,0,0,0),(391453,3,0,0,0,0),(391487,3,0,0,0,0),(391519,3,0,0,0,0),(391537,3,0,0,0,0),(391579,3,0,0,0,0),(391613,3,0,0,0,0),(391619,3,0,0,0,0),(391627,3,0,0,0,0),(391639,3,0,0,0,0),(391717,3,0,0,0,0),(391733,3,0,0,0,0),(391739,3,0,0,0,0),(391753,3,0,0,0,0),(391789,3,0,0,0,0),(391817,3,0,0,0,0),(391823,3,0,0,0,0),(391873,3,0,0,0,0),(391879,3,0,0,0,0),(391907,3,0,0,0,0),(391939,3,0,0,0,0),(391967,3,0,0,0,0),(391999,3,0,0,0,0)]
def pmScanW311027_83 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(392033,3,0,0,0,0),(392059,3,0,0,0,0),(392069,3,0,0,0,0),(392087,3,0,0,0,0),(392143,3,0,0,0,0),(392149,3,0,0,0,0),(392153,3,0,0,0,0),(392159,3,0,0,0,0),(392177,3,0,0,0,0),(392209,3,0,0,0,0),(392213,3,0,0,0,0),(392233,3,0,0,0,0),(392263,3,0,0,0,0),(392269,3,0,0,0,0),(392279,3,0,0,0,0),(392297,3,0,0,0,0),(392299,3,0,0,0,0),(392333,3,0,0,0,0),(392339,3,0,0,0,0),(392347,3,0,0,0,0),(392363,3,0,0,0,0),(392383,3,0,0,0,0),(392389,3,0,0,0,0),(392437,3,0,0,0,0),(392443,3,0,0,0,0),(392467,3,0,0,0,0),(392473,3,0,0,0,0),(392489,3,0,0,0,0),(392503,3,0,0,0,0),(392543,3,0,0,0,0),(392549,3,0,0,0,0),(392569,3,0,0,0,0),(392593,3,0,0,0,0),(392599,3,0,0,0,0),(392629,3,0,0,0,0),(392647,3,0,0,0,0),(392663,3,0,0,0,0),(392669,3,0,0,0,0),(392699,3,0,0,0,0),(392723,3,0,0,0,0),(392737,3,0,0,0,0),(392759,3,0,0,0,0),(392767,3,0,0,0,0),(392803,3,0,0,0,0),(392807,3,0,0,0,0),(392809,3,0,0,0,0),(392837,3,0,0,0,0),(392849,3,0,0,0,0),(392857,3,0,0,0,0),(392879,3,0,0,0,0),(392893,3,0,0,0,0),(392923,3,0,0,0,0),(392927,3,0,0,0,0),(392929,3,0,0,0,0),(392957,3,0,0,0,0),(392963,3,0,0,0,0),(392969,3,0,0,0,0),(392983,3,0,0,0,0)]
def pmScanW311027_84 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(393007,3,0,0,0,0),(393013,3,0,0,0,0),(393017,3,0,0,0,0),(393059,3,0,0,0,0),(393073,3,0,0,0,0),(393077,3,0,0,0,0),(393083,3,0,0,0,0),(393097,3,0,0,0,0),(393103,3,0,0,0,0),(393109,3,0,0,0,0),(393137,3,0,0,0,0),(393143,3,0,0,0,0),(393157,3,0,0,0,0),(393187,3,0,0,0,0),(393203,3,0,0,0,0),(393209,3,0,0,0,0),(393257,3,0,0,0,0),(393287,3,0,0,0,0),(393299,3,0,0,0,0),(393377,3,0,0,0,0),(393383,3,0,0,0,0),(393403,3,0,0,0,0),(393413,3,0,0,0,0),(393473,3,0,0,0,0),(393479,3,0,0,0,0),(393487,3,0,0,0,0),(393517,3,0,0,0,0),(393539,3,0,0,0,0),(393557,3,0,0,0,0),(393577,3,0,0,0,0),(393587,3,0,0,0,0),(393593,3,0,0,0,0),(393629,3,0,0,0,0),(393637,3,0,0,0,0),(393649,3,0,0,0,0),(393677,3,0,0,0,0),(393683,3,0,0,0,0),(393697,3,0,0,0,0),(393713,3,0,0,0,0),(393727,3,0,0,0,0),(393739,3,0,0,0,0),(393749,3,0,0,0,0),(393797,3,0,0,0,0),(393847,3,0,0,0,0),(393853,3,0,0,0,0),(393857,3,0,0,0,0),(393859,3,0,0,0,0),(393929,3,0,0,0,0),(393997,3,0,0,0,0)]
def pmScanW311027_85 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(394007,3,0,0,0,0),(394019,3,0,0,0,0),(394039,3,0,0,0,0),(394049,3,0,0,0,0),(394063,3,0,0,0,0),(394099,3,0,0,0,0),(394123,3,0,0,0,0),(394153,3,0,0,0,0),(394169,3,0,0,0,0),(394187,3,0,0,0,0),(394223,3,0,0,0,0),(394249,3,0,0,0,0),(394259,3,0,0,0,0),(394319,3,0,0,0,0),(394327,3,0,0,0,0),(394357,3,0,0,0,0),(394363,3,0,0,0,0),(394369,3,0,0,0,0),(394393,3,0,0,0,0),(394453,3,0,0,0,0),(394489,3,0,0,0,0),(394523,3,0,0,0,0),(394529,3,0,0,0,0),(394579,3,0,0,0,0),(394637,3,0,0,0,0),(394673,3,0,0,0,0),(394699,3,0,0,0,0),(394727,3,0,0,0,0),(394729,3,0,0,0,0),(394733,3,0,0,0,0),(394739,3,0,0,0,0),(394747,3,0,0,0,0),(394813,3,0,0,0,0),(394817,3,0,0,0,0),(394819,3,0,0,0,0),(394837,3,0,0,0,0),(394879,3,0,0,0,0),(394897,3,0,0,0,0),(394943,3,0,0,0,0),(394963,3,0,0,0,0),(394967,3,0,0,0,0),(394987,3,0,0,0,0),(394993,3,0,0,0,0)]
def pmScanW311027_86 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(395023,3,0,0,0,0),(395027,3,0,0,0,0),(395047,3,0,0,0,0),(395069,3,0,0,0,0),(395089,3,0,0,0,0),(395093,3,0,0,0,0),(395107,3,0,0,0,0),(395113,3,0,0,0,0),(395119,3,0,0,0,0),(395147,3,0,0,0,0),(395159,3,0,0,0,0),(395173,3,0,0,0,0),(395189,3,0,0,0,0),(395243,3,0,0,0,0),(395273,3,0,0,0,0),(395287,3,0,0,0,0),(395293,3,0,0,0,0),(395303,3,0,0,0,0),(395323,3,0,0,0,0),(395377,3,0,0,0,0),(395407,3,0,0,0,0),(395429,3,0,0,0,0),(395443,3,0,0,0,0),(395449,3,0,0,0,0),(395453,3,0,0,0,0),(395509,3,0,0,0,0),(395513,3,0,0,0,0),(395533,3,0,0,0,0),(395537,3,0,0,0,0),(395597,3,0,0,0,0),(395657,3,0,0,0,0),(395677,3,0,0,0,0),(395687,3,0,0,0,0),(395719,3,0,0,0,0),(395737,3,0,0,0,0),(395749,3,0,0,0,0),(395803,3,0,0,0,0),(395849,3,0,0,0,0),(395873,3,0,0,0,0),(395887,3,0,0,0,0),(395897,3,0,0,0,0),(395909,3,0,0,0,0),(395953,3,0,0,0,0),(395959,3,0,0,0,0)]
def pmScanW311027_87 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(396029,3,0,0,0,0),(396043,3,0,0,0,0),(396079,3,0,0,0,0),(396107,3,0,0,0,0),(396119,3,0,0,0,0),(396157,3,0,0,0,0),(396199,3,0,0,0,0),(396203,3,0,0,0,0),(396217,3,0,0,0,0),(396239,3,0,0,0,0),(396247,3,0,0,0,0),(396259,3,0,0,0,0),(396269,3,0,0,0,0),(396293,3,0,0,0,0),(396323,3,0,0,0,0),(396349,3,0,0,0,0),(396353,3,0,0,0,0),(396373,3,0,0,0,0),(396377,3,0,0,0,0),(396379,3,0,0,0,0),(396413,3,0,0,0,0),(396427,3,0,0,0,0),(396437,3,0,0,0,0),(396443,3,0,0,0,0),(396449,3,0,0,0,0),(396479,3,0,0,0,0),(396527,3,0,0,0,0),(396533,3,0,0,0,0),(396547,3,0,0,0,0),(396563,3,0,0,0,0),(396577,3,0,0,0,0),(396619,3,0,0,0,0),(396623,3,0,0,0,0),(396629,3,0,0,0,0),(396637,3,0,0,0,0),(396647,3,0,0,0,0),(396667,3,0,0,0,0),(396679,3,0,0,0,0),(396703,3,0,0,0,0),(396709,3,0,0,0,0),(396713,3,0,0,0,0),(396833,3,0,0,0,0),(396883,3,0,0,0,0),(396919,3,0,0,0,0),(396947,3,0,0,0,0),(396953,3,0,0,0,0),(396983,3,0,0,0,0),(396997,3,0,0,0,0)]
def pmScanW311027_88 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(397037,3,0,0,0,0),(397057,3,0,0,0,0),(397063,3,0,0,0,0),(397073,3,0,0,0,0),(397093,3,0,0,0,0),(397099,3,0,0,0,0),(397127,3,0,0,0,0),(397183,3,0,0,0,0),(397217,3,0,0,0,0),(397253,3,0,0,0,0),(397259,3,0,0,0,0),(397283,3,0,0,0,0),(397289,3,0,0,0,0),(397297,3,0,0,0,0),(397303,3,0,0,0,0),(397337,3,0,0,0,0),(397357,3,0,0,0,0),(397373,3,0,0,0,0),(397379,3,0,0,0,0),(397427,3,0,0,0,0),(397429,3,0,0,0,0),(397459,3,0,0,0,0),(397469,3,0,0,0,0),(397493,3,0,0,0,0),(397519,3,0,0,0,0),(397543,3,0,0,0,0),(397547,3,0,0,0,0),(397549,3,0,0,0,0),(397567,3,0,0,0,0),(397589,3,0,0,0,0),(397597,3,0,0,0,0),(397633,3,0,0,0,0),(397673,3,0,0,0,0),(397687,3,0,0,0,0),(397697,3,0,0,0,0),(397723,3,0,0,0,0),(397729,3,0,0,0,0),(397753,3,0,0,0,0),(397757,3,0,0,0,0),(397759,3,0,0,0,0),(397763,3,0,0,0,0),(397799,3,0,0,0,0),(397807,3,0,0,0,0),(397829,3,0,0,0,0),(397849,3,0,0,0,0),(397897,3,0,0,0,0),(397907,3,0,0,0,0),(397939,3,0,0,0,0),(397963,3,0,0,0,0)]
def pmScanW311027_89 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(398023,3,0,0,0,0),(398029,3,0,0,0,0),(398033,3,0,0,0,0),(398039,3,0,0,0,0),(398053,3,0,0,0,0),(398059,3,0,0,0,0),(398087,3,0,0,0,0),(398113,3,0,0,0,0),(398117,3,0,0,0,0),(398129,3,0,0,0,0),(398143,3,0,0,0,0),(398149,3,0,0,0,0),(398207,3,0,0,0,0),(398213,3,0,0,0,0),(398219,3,0,0,0,0),(398227,3,0,0,0,0),(398249,3,0,0,0,0),(398267,3,0,0,0,0),(398303,3,0,0,0,0),(398323,3,0,0,0,0),(398339,3,0,0,0,0),(398347,3,0,0,0,0),(398353,3,0,0,0,0),(398369,3,0,0,0,0),(398393,3,0,0,0,0),(398407,3,0,0,0,0),(398423,3,0,0,0,0),(398459,3,0,0,0,0),(398467,3,0,0,0,0),(398473,3,0,0,0,0),(398477,3,0,0,0,0),(398509,3,0,0,0,0),(398543,3,0,0,0,0),(398549,3,0,0,0,0),(398557,3,0,0,0,0),(398569,3,0,0,0,0),(398627,3,0,0,0,0),(398669,3,0,0,0,0),(398683,3,0,0,0,0),(398729,3,0,0,0,0),(398759,3,0,0,0,0),(398813,3,0,0,0,0),(398857,3,0,0,0,0),(398863,3,0,0,0,0),(398887,3,0,0,0,0),(398933,3,0,0,0,0),(398969,3,0,0,0,0),(398977,3,0,0,0,0),(398989,3,0,0,0,0)]
def pmScanW311027_90 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(399023,3,0,0,0,0),(399059,3,0,0,0,0),(399067,3,0,0,0,0),(399079,3,0,0,0,0),(399097,3,0,0,0,0),(399107,3,0,0,0,0),(399137,3,0,0,0,0),(399149,3,0,0,0,0),(399163,3,0,0,0,0),(399173,3,0,0,0,0),(399227,3,0,0,0,0),(399263,3,0,0,0,0),(399277,3,0,0,0,0),(399283,3,0,0,0,0),(399353,3,0,0,0,0),(399389,3,0,0,0,0),(399403,3,0,0,0,0),(399409,3,0,0,0,0),(399433,3,0,0,0,0),(399439,3,0,0,0,0),(399473,3,0,0,0,0),(399493,3,0,0,0,0),(399499,3,0,0,0,0),(399523,3,0,0,0,0),(399557,3,0,0,0,0),(399577,3,0,0,0,0),(399583,3,0,0,0,0),(399587,3,0,0,0,0),(399613,3,0,0,0,0),(399643,3,0,0,0,0),(399647,3,0,0,0,0),(399667,3,0,0,0,0),(399677,3,0,0,0,0),(399689,3,0,0,0,0),(399719,3,0,0,0,0),(399727,3,0,0,0,0),(399739,3,0,0,0,0),(399769,3,0,0,0,0),(399787,3,0,0,0,0),(399793,3,0,0,0,0),(399853,3,0,0,0,0),(399887,3,0,0,0,0),(399899,3,0,0,0,0),(399913,3,0,0,0,0),(399937,3,0,0,0,0),(399979,3,0,0,0,0),(399983,3,0,0,0,0),(399989,3,0,0,0,0)]
def pmScanW311027_91 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(400033,3,0,0,0,0),(400067,3,0,0,0,0),(400069,3,0,0,0,0),(400087,3,0,0,0,0),(400109,3,0,0,0,0),(400123,3,0,0,0,0),(400157,3,0,0,0,0),(400187,3,0,0,0,0),(400199,3,0,0,0,0),(400207,3,0,0,0,0),(400217,3,0,0,0,0),(400237,3,0,0,0,0),(400243,3,0,0,0,0),(400249,3,0,0,0,0),(400277,3,0,0,0,0),(400297,3,0,0,0,0),(400307,3,0,0,0,0),(400313,3,0,0,0,0),(400339,3,0,0,0,0),(400409,3,0,0,0,0),(400417,3,0,0,0,0),(400523,3,0,0,0,0),(400559,3,0,0,0,0),(400579,3,0,0,0,0),(400607,3,0,0,0,0),(400619,3,0,0,0,0),(400643,3,0,0,0,0),(400657,3,0,0,0,0),(400679,3,0,0,0,0),(400703,3,0,0,0,0),(400739,3,0,0,0,0),(400753,3,0,0,0,0),(400759,3,0,0,0,0),(400823,3,0,0,0,0),(400837,3,0,0,0,0),(400853,3,0,0,0,0),(400903,3,0,0,0,0),(400927,3,0,0,0,0),(400943,3,0,0,0,0),(400949,3,0,0,0,0),(400963,3,0,0,0,0),(400997,3,0,0,0,0)]
def pmScanW311027_92 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(401029,3,0,0,0,0),(401039,3,0,0,0,0),(401053,3,0,0,0,0),(401057,3,0,0,0,0),(401069,3,0,0,0,0),(401077,3,0,0,0,0),(401113,3,0,0,0,0),(401119,3,0,0,0,0),(401173,3,0,0,0,0),(401179,3,0,0,0,0),(401209,3,0,0,0,0),(401237,3,0,0,0,0),(401243,3,0,0,0,0),(401279,3,0,0,0,0),(401287,3,0,0,0,0),(401309,3,0,0,0,0),(401329,3,0,0,0,0),(401347,3,0,0,0,0),(401393,3,0,0,0,0),(401407,3,0,0,0,0),(401417,3,0,0,0,0),(401473,3,0,0,0,0),(401477,3,0,0,0,0),(401519,3,0,0,0,0),(401537,3,0,0,0,0),(401539,3,0,0,0,0),(401567,3,0,0,0,0),(401587,3,0,0,0,0),(401593,3,0,0,0,0),(401627,3,0,0,0,0),(401629,3,0,0,0,0),(401669,3,0,0,0,0),(401707,3,0,0,0,0),(401743,3,0,0,0,0),(401809,3,0,0,0,0),(401813,3,0,0,0,0),(401827,3,0,0,0,0),(401839,3,0,0,0,0),(401867,3,0,0,0,0),(401887,3,0,0,0,0),(401903,3,0,0,0,0),(401909,3,0,0,0,0),(401917,3,0,0,0,0),(401939,3,0,0,0,0),(401953,3,0,0,0,0),(401957,3,0,0,0,0),(401959,3,0,0,0,0),(401987,3,0,0,0,0),(401993,3,0,0,0,0)]
def pmScanW311027_93 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(402023,3,0,0,0,0),(402029,3,0,0,0,0),(402037,3,0,0,0,0),(402049,3,0,0,0,0),(402089,3,0,0,0,0),(402107,3,0,0,0,0),(402133,3,0,0,0,0),(402139,3,0,0,0,0),(402197,3,0,0,0,0),(402223,3,0,0,0,0),(402239,3,0,0,0,0),(402253,3,0,0,0,0),(402299,3,0,0,0,0),(402307,3,0,0,0,0),(402313,3,0,0,0,0),(402329,3,0,0,0,0),(402343,3,0,0,0,0),(402359,3,0,0,0,0),(402379,3,0,0,0,0),(402383,3,0,0,0,0),(402419,3,0,0,0,0),(402443,3,0,0,0,0),(402503,3,0,0,0,0),(402517,3,0,0,0,0),(402527,3,0,0,0,0),(402559,3,0,0,0,0),(402583,3,0,0,0,0),(402587,3,0,0,0,0),(402593,3,0,0,0,0),(402757,3,0,0,0,0),(402763,3,0,0,0,0),(402769,3,0,0,0,0),(402797,3,0,0,0,0),(402803,3,0,0,0,0),(402817,3,0,0,0,0),(402847,3,0,0,0,0),(402859,3,0,0,0,0),(402863,3,0,0,0,0),(402869,3,0,0,0,0),(402923,3,0,0,0,0),(402943,3,0,0,0,0),(402947,3,0,0,0,0)]
def pmScanW311027_94 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(403003,3,0,0,0,0),(403037,3,0,0,0,0),(403043,3,0,0,0,0),(403049,3,0,0,0,0),(403057,3,0,0,0,0),(403063,3,0,0,0,0),(403097,3,0,0,0,0),(403133,3,0,0,0,0),(403163,3,0,0,0,0),(403219,3,0,0,0,0),(403253,3,0,0,0,0),(403267,3,0,0,0,0),(403289,3,0,0,0,0),(403309,3,0,0,0,0),(403339,3,0,0,0,0),(403363,3,0,0,0,0),(403387,3,0,0,0,0),(403433,3,0,0,0,0),(403483,3,0,0,0,0),(403499,3,0,0,0,0)]
def pmScanW311027_95 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW311027_96 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW311027_97 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanData311027 : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := [pmScanW311027_0,pmScanW311027_1,pmScanW311027_2,pmScanW311027_3,pmScanW311027_4,pmScanW311027_5,pmScanW311027_6,pmScanW311027_7,pmScanW311027_8,pmScanW311027_9,pmScanW311027_10,pmScanW311027_11,pmScanW311027_12,pmScanW311027_13,pmScanW311027_14,pmScanW311027_15,pmScanW311027_16,pmScanW311027_17,pmScanW311027_18,pmScanW311027_19,pmScanW311027_20,pmScanW311027_21,pmScanW311027_22,pmScanW311027_23,pmScanW311027_24,pmScanW311027_25,pmScanW311027_26,pmScanW311027_27,pmScanW311027_28,pmScanW311027_29,pmScanW311027_30,pmScanW311027_31,pmScanW311027_32,pmScanW311027_33,pmScanW311027_34,pmScanW311027_35,pmScanW311027_36,pmScanW311027_37,pmScanW311027_38,pmScanW311027_39,pmScanW311027_40,pmScanW311027_41,pmScanW311027_42,pmScanW311027_43,pmScanW311027_44,pmScanW311027_45,pmScanW311027_46,pmScanW311027_47,pmScanW311027_48,pmScanW311027_49,pmScanW311027_50,pmScanW311027_51,pmScanW311027_52,pmScanW311027_53,pmScanW311027_54,pmScanW311027_55,pmScanW311027_56,pmScanW311027_57,pmScanW311027_58,pmScanW311027_59,pmScanW311027_60,pmScanW311027_61,pmScanW311027_62,pmScanW311027_63,pmScanW311027_64,pmScanW311027_65,pmScanW311027_66,pmScanW311027_67,pmScanW311027_68,pmScanW311027_69,pmScanW311027_70,pmScanW311027_71,pmScanW311027_72,pmScanW311027_73,pmScanW311027_74,pmScanW311027_75,pmScanW311027_76,pmScanW311027_77,pmScanW311027_78,pmScanW311027_79,pmScanW311027_80,pmScanW311027_81,pmScanW311027_82,pmScanW311027_83,pmScanW311027_84,pmScanW311027_85,pmScanW311027_86,pmScanW311027_87,pmScanW311027_88,pmScanW311027_89,pmScanW311027_90,pmScanW311027_91,pmScanW311027_92,pmScanW311027_93,pmScanW311027_94,pmScanW311027_95,pmScanW311027_96,pmScanW311027_97]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_0 : pmScanWBlockCert 311027 403532 0 pmScanData311027[0]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_1 : pmScanWBlockCert 311027 403532 1 pmScanData311027[1]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_2 : pmScanWBlockCert 311027 403532 2 pmScanData311027[2]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_3 : pmScanWBlockCert 311027 403532 3 pmScanData311027[3]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_4 : pmScanWBlockCert 311027 403532 4 pmScanData311027[4]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_5 : pmScanWBlockCert 311027 403532 5 pmScanData311027[5]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_6 : pmScanWBlockCert 311027 403532 6 pmScanData311027[6]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_7 : pmScanWBlockCert 311027 403532 7 pmScanData311027[7]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_8 : pmScanWBlockCert 311027 403532 8 pmScanData311027[8]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_9 : pmScanWBlockCert 311027 403532 9 pmScanData311027[9]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_10 : pmScanWBlockCert 311027 403532 10 pmScanData311027[10]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_11 : pmScanWBlockCert 311027 403532 11 pmScanData311027[11]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_12 : pmScanWBlockCert 311027 403532 12 pmScanData311027[12]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_13 : pmScanWBlockCert 311027 403532 13 pmScanData311027[13]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_14 : pmScanWBlockCert 311027 403532 14 pmScanData311027[14]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_15 : pmScanWBlockCert 311027 403532 15 pmScanData311027[15]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_16 : pmScanWBlockCert 311027 403532 16 pmScanData311027[16]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_17 : pmScanWBlockCert 311027 403532 17 pmScanData311027[17]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_18 : pmScanWBlockCert 311027 403532 18 pmScanData311027[18]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_19 : pmScanWBlockCert 311027 403532 19 pmScanData311027[19]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_20 : pmScanWBlockCert 311027 403532 20 pmScanData311027[20]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_21 : pmScanWBlockCert 311027 403532 21 pmScanData311027[21]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_22 : pmScanWBlockCert 311027 403532 22 pmScanData311027[22]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_23 : pmScanWBlockCert 311027 403532 23 pmScanData311027[23]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_24 : pmScanWBlockCert 311027 403532 24 pmScanData311027[24]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_25 : pmScanWBlockCert 311027 403532 25 pmScanData311027[25]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_26 : pmScanWBlockCert 311027 403532 26 pmScanData311027[26]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_27 : pmScanWBlockCert 311027 403532 27 pmScanData311027[27]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_28 : pmScanWBlockCert 311027 403532 28 pmScanData311027[28]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_29 : pmScanWBlockCert 311027 403532 29 pmScanData311027[29]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_30 : pmScanWBlockCert 311027 403532 30 pmScanData311027[30]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_31 : pmScanWBlockCert 311027 403532 31 pmScanData311027[31]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_32 : pmScanWBlockCert 311027 403532 32 pmScanData311027[32]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_33 : pmScanWBlockCert 311027 403532 33 pmScanData311027[33]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_34 : pmScanWBlockCert 311027 403532 34 pmScanData311027[34]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_35 : pmScanWBlockCert 311027 403532 35 pmScanData311027[35]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_36 : pmScanWBlockCert 311027 403532 36 pmScanData311027[36]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_37 : pmScanWBlockCert 311027 403532 37 pmScanData311027[37]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_38 : pmScanWBlockCert 311027 403532 38 pmScanData311027[38]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_39 : pmScanWBlockCert 311027 403532 39 pmScanData311027[39]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_40 : pmScanWBlockCert 311027 403532 40 pmScanData311027[40]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_41 : pmScanWBlockCert 311027 403532 41 pmScanData311027[41]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_42 : pmScanWBlockCert 311027 403532 42 pmScanData311027[42]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_43 : pmScanWBlockCert 311027 403532 43 pmScanData311027[43]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_44 : pmScanWBlockCert 311027 403532 44 pmScanData311027[44]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_45 : pmScanWBlockCert 311027 403532 45 pmScanData311027[45]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_46 : pmScanWBlockCert 311027 403532 46 pmScanData311027[46]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_47 : pmScanWBlockCert 311027 403532 47 pmScanData311027[47]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_48 : pmScanWBlockCert 311027 403532 48 pmScanData311027[48]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_49 : pmScanWBlockCert 311027 403532 49 pmScanData311027[49]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_50 : pmScanWBlockCert 311027 403532 50 pmScanData311027[50]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_51 : pmScanWBlockCert 311027 403532 51 pmScanData311027[51]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_52 : pmScanWBlockCert 311027 403532 52 pmScanData311027[52]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_53 : pmScanWBlockCert 311027 403532 53 pmScanData311027[53]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_54 : pmScanWBlockCert 311027 403532 54 pmScanData311027[54]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_55 : pmScanWBlockCert 311027 403532 55 pmScanData311027[55]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_56 : pmScanWBlockCert 311027 403532 56 pmScanData311027[56]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_57 : pmScanWBlockCert 311027 403532 57 pmScanData311027[57]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_58 : pmScanWBlockCert 311027 403532 58 pmScanData311027[58]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_59 : pmScanWBlockCert 311027 403532 59 pmScanData311027[59]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_60 : pmScanWBlockCert 311027 403532 60 pmScanData311027[60]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_61 : pmScanWBlockCert 311027 403532 61 pmScanData311027[61]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_62 : pmScanWBlockCert 311027 403532 62 pmScanData311027[62]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_63 : pmScanWBlockCert 311027 403532 63 pmScanData311027[63]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_64 : pmScanWBlockCert 311027 403532 64 pmScanData311027[64]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_65 : pmScanWBlockCert 311027 403532 65 pmScanData311027[65]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_66 : pmScanWBlockCert 311027 403532 66 pmScanData311027[66]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_67 : pmScanWBlockCert 311027 403532 67 pmScanData311027[67]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_68 : pmScanWBlockCert 311027 403532 68 pmScanData311027[68]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_69 : pmScanWBlockCert 311027 403532 69 pmScanData311027[69]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_70 : pmScanWBlockCert 311027 403532 70 pmScanData311027[70]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_71 : pmScanWBlockCert 311027 403532 71 pmScanData311027[71]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_72 : pmScanWBlockCert 311027 403532 72 pmScanData311027[72]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_73 : pmScanWBlockCert 311027 403532 73 pmScanData311027[73]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_74 : pmScanWBlockCert 311027 403532 74 pmScanData311027[74]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_75 : pmScanWBlockCert 311027 403532 75 pmScanData311027[75]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_76 : pmScanWBlockCert 311027 403532 76 pmScanData311027[76]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_77 : pmScanWBlockCert 311027 403532 77 pmScanData311027[77]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_78 : pmScanWBlockCert 311027 403532 78 pmScanData311027[78]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_79 : pmScanWBlockCert 311027 403532 79 pmScanData311027[79]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_80 : pmScanWBlockCert 311027 403532 80 pmScanData311027[80]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_81 : pmScanWBlockCert 311027 403532 81 pmScanData311027[81]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_82 : pmScanWBlockCert 311027 403532 82 pmScanData311027[82]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_83 : pmScanWBlockCert 311027 403532 83 pmScanData311027[83]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_84 : pmScanWBlockCert 311027 403532 84 pmScanData311027[84]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_85 : pmScanWBlockCert 311027 403532 85 pmScanData311027[85]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_86 : pmScanWBlockCert 311027 403532 86 pmScanData311027[86]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_87 : pmScanWBlockCert 311027 403532 87 pmScanData311027[87]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_88 : pmScanWBlockCert 311027 403532 88 pmScanData311027[88]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_89 : pmScanWBlockCert 311027 403532 89 pmScanData311027[89]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_90 : pmScanWBlockCert 311027 403532 90 pmScanData311027[90]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_91 : pmScanWBlockCert 311027 403532 91 pmScanData311027[91]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_92 : pmScanWBlockCert 311027 403532 92 pmScanData311027[92]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_93 : pmScanWBlockCert 311027 403532 93 pmScanData311027[93]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_94 : pmScanWBlockCert 311027 403532 94 pmScanData311027[94]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_95 : pmScanWBlockCert 311027 403532 95 pmScanData311027[95]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_96 : pmScanWBlockCert 311027 403532 96 pmScanData311027[96]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027_97 : pmScanWBlockCert 311027 403532 97 pmScanData311027[97]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311027All (i : ℕ) (hi : i<98) :
    pmScanWBlockCert 311027 403532 i pmScanData311027[i]! := by
  by_cases h49 : i < 49
  ·
    by_cases h24 : i < 24
    ·
      by_cases h12 : i < 12
      ·
        by_cases h6 : i < 6
        ·
          by_cases h3 : i < 3
          ·
            by_cases h1 : i < 1
            ·
              have hi' : i = 0 := by omega
              subst i
              exact pmScanStoredProof311027_0
            ·
              by_cases h2 : i < 2
              ·
                have hi' : i = 1 := by omega
                subst i
                exact pmScanStoredProof311027_1
              ·
                have hi' : i = 2 := by omega
                subst i
                exact pmScanStoredProof311027_2
          ·
            by_cases h4 : i < 4
            ·
              have hi' : i = 3 := by omega
              subst i
              exact pmScanStoredProof311027_3
            ·
              by_cases h5 : i < 5
              ·
                have hi' : i = 4 := by omega
                subst i
                exact pmScanStoredProof311027_4
              ·
                have hi' : i = 5 := by omega
                subst i
                exact pmScanStoredProof311027_5
        ·
          by_cases h9 : i < 9
          ·
            by_cases h7 : i < 7
            ·
              have hi' : i = 6 := by omega
              subst i
              exact pmScanStoredProof311027_6
            ·
              by_cases h8 : i < 8
              ·
                have hi' : i = 7 := by omega
                subst i
                exact pmScanStoredProof311027_7
              ·
                have hi' : i = 8 := by omega
                subst i
                exact pmScanStoredProof311027_8
          ·
            by_cases h10 : i < 10
            ·
              have hi' : i = 9 := by omega
              subst i
              exact pmScanStoredProof311027_9
            ·
              by_cases h11 : i < 11
              ·
                have hi' : i = 10 := by omega
                subst i
                exact pmScanStoredProof311027_10
              ·
                have hi' : i = 11 := by omega
                subst i
                exact pmScanStoredProof311027_11
      ·
        by_cases h18 : i < 18
        ·
          by_cases h15 : i < 15
          ·
            by_cases h13 : i < 13
            ·
              have hi' : i = 12 := by omega
              subst i
              exact pmScanStoredProof311027_12
            ·
              by_cases h14 : i < 14
              ·
                have hi' : i = 13 := by omega
                subst i
                exact pmScanStoredProof311027_13
              ·
                have hi' : i = 14 := by omega
                subst i
                exact pmScanStoredProof311027_14
          ·
            by_cases h16 : i < 16
            ·
              have hi' : i = 15 := by omega
              subst i
              exact pmScanStoredProof311027_15
            ·
              by_cases h17 : i < 17
              ·
                have hi' : i = 16 := by omega
                subst i
                exact pmScanStoredProof311027_16
              ·
                have hi' : i = 17 := by omega
                subst i
                exact pmScanStoredProof311027_17
        ·
          by_cases h21 : i < 21
          ·
            by_cases h19 : i < 19
            ·
              have hi' : i = 18 := by omega
              subst i
              exact pmScanStoredProof311027_18
            ·
              by_cases h20 : i < 20
              ·
                have hi' : i = 19 := by omega
                subst i
                exact pmScanStoredProof311027_19
              ·
                have hi' : i = 20 := by omega
                subst i
                exact pmScanStoredProof311027_20
          ·
            by_cases h22 : i < 22
            ·
              have hi' : i = 21 := by omega
              subst i
              exact pmScanStoredProof311027_21
            ·
              by_cases h23 : i < 23
              ·
                have hi' : i = 22 := by omega
                subst i
                exact pmScanStoredProof311027_22
              ·
                have hi' : i = 23 := by omega
                subst i
                exact pmScanStoredProof311027_23
    ·
      by_cases h36 : i < 36
      ·
        by_cases h30 : i < 30
        ·
          by_cases h27 : i < 27
          ·
            by_cases h25 : i < 25
            ·
              have hi' : i = 24 := by omega
              subst i
              exact pmScanStoredProof311027_24
            ·
              by_cases h26 : i < 26
              ·
                have hi' : i = 25 := by omega
                subst i
                exact pmScanStoredProof311027_25
              ·
                have hi' : i = 26 := by omega
                subst i
                exact pmScanStoredProof311027_26
          ·
            by_cases h28 : i < 28
            ·
              have hi' : i = 27 := by omega
              subst i
              exact pmScanStoredProof311027_27
            ·
              by_cases h29 : i < 29
              ·
                have hi' : i = 28 := by omega
                subst i
                exact pmScanStoredProof311027_28
              ·
                have hi' : i = 29 := by omega
                subst i
                exact pmScanStoredProof311027_29
        ·
          by_cases h33 : i < 33
          ·
            by_cases h31 : i < 31
            ·
              have hi' : i = 30 := by omega
              subst i
              exact pmScanStoredProof311027_30
            ·
              by_cases h32 : i < 32
              ·
                have hi' : i = 31 := by omega
                subst i
                exact pmScanStoredProof311027_31
              ·
                have hi' : i = 32 := by omega
                subst i
                exact pmScanStoredProof311027_32
          ·
            by_cases h34 : i < 34
            ·
              have hi' : i = 33 := by omega
              subst i
              exact pmScanStoredProof311027_33
            ·
              by_cases h35 : i < 35
              ·
                have hi' : i = 34 := by omega
                subst i
                exact pmScanStoredProof311027_34
              ·
                have hi' : i = 35 := by omega
                subst i
                exact pmScanStoredProof311027_35
      ·
        by_cases h42 : i < 42
        ·
          by_cases h39 : i < 39
          ·
            by_cases h37 : i < 37
            ·
              have hi' : i = 36 := by omega
              subst i
              exact pmScanStoredProof311027_36
            ·
              by_cases h38 : i < 38
              ·
                have hi' : i = 37 := by omega
                subst i
                exact pmScanStoredProof311027_37
              ·
                have hi' : i = 38 := by omega
                subst i
                exact pmScanStoredProof311027_38
          ·
            by_cases h40 : i < 40
            ·
              have hi' : i = 39 := by omega
              subst i
              exact pmScanStoredProof311027_39
            ·
              by_cases h41 : i < 41
              ·
                have hi' : i = 40 := by omega
                subst i
                exact pmScanStoredProof311027_40
              ·
                have hi' : i = 41 := by omega
                subst i
                exact pmScanStoredProof311027_41
        ·
          by_cases h45 : i < 45
          ·
            by_cases h43 : i < 43
            ·
              have hi' : i = 42 := by omega
              subst i
              exact pmScanStoredProof311027_42
            ·
              by_cases h44 : i < 44
              ·
                have hi' : i = 43 := by omega
                subst i
                exact pmScanStoredProof311027_43
              ·
                have hi' : i = 44 := by omega
                subst i
                exact pmScanStoredProof311027_44
          ·
            by_cases h47 : i < 47
            ·
              by_cases h46 : i < 46
              ·
                have hi' : i = 45 := by omega
                subst i
                exact pmScanStoredProof311027_45
              ·
                have hi' : i = 46 := by omega
                subst i
                exact pmScanStoredProof311027_46
            ·
              by_cases h48 : i < 48
              ·
                have hi' : i = 47 := by omega
                subst i
                exact pmScanStoredProof311027_47
              ·
                have hi' : i = 48 := by omega
                subst i
                exact pmScanStoredProof311027_48
  ·
    by_cases h73 : i < 73
    ·
      by_cases h61 : i < 61
      ·
        by_cases h55 : i < 55
        ·
          by_cases h52 : i < 52
          ·
            by_cases h50 : i < 50
            ·
              have hi' : i = 49 := by omega
              subst i
              exact pmScanStoredProof311027_49
            ·
              by_cases h51 : i < 51
              ·
                have hi' : i = 50 := by omega
                subst i
                exact pmScanStoredProof311027_50
              ·
                have hi' : i = 51 := by omega
                subst i
                exact pmScanStoredProof311027_51
          ·
            by_cases h53 : i < 53
            ·
              have hi' : i = 52 := by omega
              subst i
              exact pmScanStoredProof311027_52
            ·
              by_cases h54 : i < 54
              ·
                have hi' : i = 53 := by omega
                subst i
                exact pmScanStoredProof311027_53
              ·
                have hi' : i = 54 := by omega
                subst i
                exact pmScanStoredProof311027_54
        ·
          by_cases h58 : i < 58
          ·
            by_cases h56 : i < 56
            ·
              have hi' : i = 55 := by omega
              subst i
              exact pmScanStoredProof311027_55
            ·
              by_cases h57 : i < 57
              ·
                have hi' : i = 56 := by omega
                subst i
                exact pmScanStoredProof311027_56
              ·
                have hi' : i = 57 := by omega
                subst i
                exact pmScanStoredProof311027_57
          ·
            by_cases h59 : i < 59
            ·
              have hi' : i = 58 := by omega
              subst i
              exact pmScanStoredProof311027_58
            ·
              by_cases h60 : i < 60
              ·
                have hi' : i = 59 := by omega
                subst i
                exact pmScanStoredProof311027_59
              ·
                have hi' : i = 60 := by omega
                subst i
                exact pmScanStoredProof311027_60
      ·
        by_cases h67 : i < 67
        ·
          by_cases h64 : i < 64
          ·
            by_cases h62 : i < 62
            ·
              have hi' : i = 61 := by omega
              subst i
              exact pmScanStoredProof311027_61
            ·
              by_cases h63 : i < 63
              ·
                have hi' : i = 62 := by omega
                subst i
                exact pmScanStoredProof311027_62
              ·
                have hi' : i = 63 := by omega
                subst i
                exact pmScanStoredProof311027_63
          ·
            by_cases h65 : i < 65
            ·
              have hi' : i = 64 := by omega
              subst i
              exact pmScanStoredProof311027_64
            ·
              by_cases h66 : i < 66
              ·
                have hi' : i = 65 := by omega
                subst i
                exact pmScanStoredProof311027_65
              ·
                have hi' : i = 66 := by omega
                subst i
                exact pmScanStoredProof311027_66
        ·
          by_cases h70 : i < 70
          ·
            by_cases h68 : i < 68
            ·
              have hi' : i = 67 := by omega
              subst i
              exact pmScanStoredProof311027_67
            ·
              by_cases h69 : i < 69
              ·
                have hi' : i = 68 := by omega
                subst i
                exact pmScanStoredProof311027_68
              ·
                have hi' : i = 69 := by omega
                subst i
                exact pmScanStoredProof311027_69
          ·
            by_cases h71 : i < 71
            ·
              have hi' : i = 70 := by omega
              subst i
              exact pmScanStoredProof311027_70
            ·
              by_cases h72 : i < 72
              ·
                have hi' : i = 71 := by omega
                subst i
                exact pmScanStoredProof311027_71
              ·
                have hi' : i = 72 := by omega
                subst i
                exact pmScanStoredProof311027_72
    ·
      by_cases h85 : i < 85
      ·
        by_cases h79 : i < 79
        ·
          by_cases h76 : i < 76
          ·
            by_cases h74 : i < 74
            ·
              have hi' : i = 73 := by omega
              subst i
              exact pmScanStoredProof311027_73
            ·
              by_cases h75 : i < 75
              ·
                have hi' : i = 74 := by omega
                subst i
                exact pmScanStoredProof311027_74
              ·
                have hi' : i = 75 := by omega
                subst i
                exact pmScanStoredProof311027_75
          ·
            by_cases h77 : i < 77
            ·
              have hi' : i = 76 := by omega
              subst i
              exact pmScanStoredProof311027_76
            ·
              by_cases h78 : i < 78
              ·
                have hi' : i = 77 := by omega
                subst i
                exact pmScanStoredProof311027_77
              ·
                have hi' : i = 78 := by omega
                subst i
                exact pmScanStoredProof311027_78
        ·
          by_cases h82 : i < 82
          ·
            by_cases h80 : i < 80
            ·
              have hi' : i = 79 := by omega
              subst i
              exact pmScanStoredProof311027_79
            ·
              by_cases h81 : i < 81
              ·
                have hi' : i = 80 := by omega
                subst i
                exact pmScanStoredProof311027_80
              ·
                have hi' : i = 81 := by omega
                subst i
                exact pmScanStoredProof311027_81
          ·
            by_cases h83 : i < 83
            ·
              have hi' : i = 82 := by omega
              subst i
              exact pmScanStoredProof311027_82
            ·
              by_cases h84 : i < 84
              ·
                have hi' : i = 83 := by omega
                subst i
                exact pmScanStoredProof311027_83
              ·
                have hi' : i = 84 := by omega
                subst i
                exact pmScanStoredProof311027_84
      ·
        by_cases h91 : i < 91
        ·
          by_cases h88 : i < 88
          ·
            by_cases h86 : i < 86
            ·
              have hi' : i = 85 := by omega
              subst i
              exact pmScanStoredProof311027_85
            ·
              by_cases h87 : i < 87
              ·
                have hi' : i = 86 := by omega
                subst i
                exact pmScanStoredProof311027_86
              ·
                have hi' : i = 87 := by omega
                subst i
                exact pmScanStoredProof311027_87
          ·
            by_cases h89 : i < 89
            ·
              have hi' : i = 88 := by omega
              subst i
              exact pmScanStoredProof311027_88
            ·
              by_cases h90 : i < 90
              ·
                have hi' : i = 89 := by omega
                subst i
                exact pmScanStoredProof311027_89
              ·
                have hi' : i = 90 := by omega
                subst i
                exact pmScanStoredProof311027_90
        ·
          by_cases h94 : i < 94
          ·
            by_cases h92 : i < 92
            ·
              have hi' : i = 91 := by omega
              subst i
              exact pmScanStoredProof311027_91
            ·
              by_cases h93 : i < 93
              ·
                have hi' : i = 92 := by omega
                subst i
                exact pmScanStoredProof311027_92
              ·
                have hi' : i = 93 := by omega
                subst i
                exact pmScanStoredProof311027_93
          ·
            by_cases h96 : i < 96
            ·
              by_cases h95 : i < 95
              ·
                have hi' : i = 94 := by omega
                subst i
                exact pmScanStoredProof311027_94
              ·
                have hi' : i = 95 := by omega
                subst i
                exact pmScanStoredProof311027_95
            ·
              by_cases h97 : i < 97
              ·
                have hi' : i = 96 := by omega
                subst i
                exact pmScanStoredProof311027_96
              ·
                have hi' : i = 97 := by omega
                subst i
                exact pmScanStoredProof311027_97

set_option maxRecDepth 4096 in
theorem pmScan1Row311027Checked : pmScan1Row 311027 = true := by
  have htop : pmScan1Top 311027 = 403532 := by decide +kernel
  apply pmScan1StoredRowSound (t := 311027) (ht := by omega)
    (htop := by rw [htop]; omega) (D := fun i => pmScanData311027[i]!)
  rw [htop]
  exact pmScanStoredProof311027All
#print axioms pmScan1Row311027Checked
def pmScanW311033_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW311033_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW311033_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(311099,134,337216561408850081,1,32,47189818320229094238461832129369675520032147489),(311153,133,325019618582357579,1,32,47234419810543078735008348685041720239041054753),(311173,132,7504804343664415,1,32,92868712193595238840452921177117992426477226049),(311177,132,585976482232635779,1,31,1474681779970565255619990614212717769601877057),(311183,132,29397352938499253,1,32,49999840162618567196705686295933642216873985064),(311189,132,173889119929540847,1,32,92818534113153295757179007623019707918956135489),(311197,132,430919838493395223,1,31,1653089102728519532463145781413576176779167809),(311203,131,360925896687143209,1,32,139917751531248959815882348217349388838696453218),(311237,130,487425435270314591,1,31,1517890792467371985974548632423124263012173857),(311279,129,414032280466328213,1,31,1517890792467377056576949545340730249858549793),(311293,129,533520361598110711,1,31,1563886121935695114189007867685451690738228289),(311299,129,369673649354478601,1,31,2945191570551880662570323265945928469637597218),(311303,128,334688168490253901,1,31,1474681779970565334848153128477055363148973121),(311323,128,617408556594392065,1,30,48871483845745772614164794782786405745689667),(311329,128,57503878592726203,1,31,4330614561963625415788984961089519305430828099),(311359,127,310604225318282533,1,31,4330614604498921282144232896402111461974967363),(311407,126,410372884721022229,1,30,47521200882401845079719679244766795549180994),(311419,125,352396484370589921,1,30,90688018446231546429245408755411006277126178),(311447,125,224542980313675037,1,30,90647183108276781309545602476702034721540129),(311453,124,531832535044634135,1,30,90643099761415907868063347661833616806152225),(311533,122,1352366062250023,1,30,92036981367973615263989834758737785211882561),(311537,122,510199465366891979,1,29,1525871369944233259169279910675582649697314),(311539,122,170389979954776633,1,30,50265365491245668033028903367492504391877700),(311567,121,94409328658467893,1,30,47434087263307379575233452120427568322085953),(311569,121,118844200251918955,1,30,47739024129930962384414537034072699439219780),(311603,120,606472795983151481,1,29,1525874028400224829001025718500809442919458),(311609,120,314159166841433075,1,29,2832639402839993395941141142003638991881281),(311653,119,246509255314358143,1,29,2834000573851122697846961668144339154406465),(311659,119,302596493793397777,1,29,2833958039849568457456849871151593222605889),(311677,119,414500012353984375,1,28,89879823078783151633059052346599315408932),(311687,118,256076968026037709,1,29,1440118925751237559212421310126877641314337),(311713,118,15230715190099003,1,29,2919753020636463914107297114481287455900741),(311737,117,319547618699675251,1,28,88561188664170612611959555567047021855810),(311743,117,10323010582537381,1,29,2833958039849568457455669279530875811302465),(311747,117,266452430188754633,1,28,46322350843073535496367054370805277296673),(311749,117,636132250504647775,1,28,176992109011811087489980698114352554774563),(311803,116,295545608590881889,1,28,91242281854324678107368922214944298043426),(311807,116,593206663006191077,1,27,1406366178993762060663857307652031841314),(311827,115,302726498478970585,1,28,89879823078783151557501188620684991989795),(311867,114,303526437382610849,1,28,175630938001949436146610621307830993486882),(311869,114,530924869717603639,1,27,4169873938895729757877157889772886198369),(311897,113,550140681862462355,1,27,1490108759711165292157499912769123681345),(311957,112,164048171181783023,1,27,2766207877193412174235696240256357533729)]
def pmScanW311033_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(312007,111,639324620766498829,1,26,87774562798350865075906361757725164610),(312023,111,643227119699145821,1,26,46565898740973915381074864147386139682),(312029,110,154985962993606487,1,27,1447574761959876699188616262395460879425),(312043,110,632818833151160209,1,26,50595162935705437138714755084080711714),(312073,110,393815394808232707,1,26,86527074179721183647862360219253246049),(312083,109,656595262380692441,1,26,46565898740973915381074793778641962018),(312107,109,639417639012137681,1,26,43990480200772742788544384437534623777),(312197,107,308443345279591199,1,26,45236670745188999508170951533989528610),(312199,107,174759324852447181,1,26,45361327703540269747849740252559312930),(312203,107,61041763085466545,1,26,45236670747664917364520653536342672421),(312209,107,627050074530871019,1,25,1413645960787159776405204387671083041),(312217,107,84003327562788307,1,26,86485535804852904953119196448307579009),(312233,106,356672667180088355,1,25,1373404432059514542130619302463702081),(312253,106,81877793963536567,1,26,45319789328671991126821500679972030498),(312269,105,564362636214048647,1,25,1376000620102863176181313434528285761),(312283,105,497056502051742913,1,25,2742915790395952117206358674591780899),(312289,105,350107706518249339,1,25,4072223648052591251605597300372604962),(312343,104,537915696796128925,1,25,2784455434036714125913459610994509859),(312349,104,595803557383478167,1,25,5362427099300162211849641681255203906),(312353,104,625296989403683003,1,24,42918888501897609526295946226369571),(312407,103,262056670314609629,1,25,2701374880071691575249125605018502178),(312413,103,439105320624523991,1,24,45474550103313596370373784526423105),(312427,102,49497421424120593,1,25,1414944193459326293927591395273508929),(312469,102,292496129976844783,1,24,44217003569799425979328495534310467),(312517,101,402027723481574239,1,24,89610301514751035393102653130054721),(312527,100,592751668906065653,1,24,42918888501859828288660348595143714),(312553,100,172839182174619235,1,24,44217004807966101963524265891497027),(312563,100,192439549545999929,1,24,44176515503970072415024517670274145),(312583,99,204316517307500365,1,24,251870845955879037684406735683487809),(312589,99,277101328121445319,1,24,44298171585488544675634511966438498),(312617,99,620839352256674723,1,23,1341215265684300225639154281646113),(312619,99,403919796074507473,1,23,1384317862046517021113578633136163),(312623,99,66230655462911189,1,24,42959453321067131629543428543546402),(312643,98,281969800440290377,1,24,44298133209347400615787104852608162),(312673,98,412572408927360763,1,23,3941206300727064211679750668719169),(312679,98,495752840779740973,1,23,2678629939536365207828466610865219),(312703,97,498506850022342501,1,23,1381781477611929000316194239089698),(312709,97,502046858242301215,1,23,1383049050877505420431488453774371),(312727,97,526159498194343453,1,23,2678746305748905410417715623035970),(312737,97,27029618375086139,1,23,6532284050221132024226265283200065),(312743,97,160823042806027373,1,23,3936135620953718211086951385171009),(312757,96,444370054706859151,1,23,1381782560808281630448727408871458),(312773,96,82815485827848287,1,23,1421079690728549886574179692676130),(312779,96,531857082600239345,1,23,1342482993654600318756200788299809),(312839,95,131636813398121549,1,23,1461643271995813942112168040268834),(312857,95,555284053483393619,1,22,43141167106291409890213559832609),(312863,95,407631942747404933,1,22,82439418985280437997846903456803),(312899,94,656299387548463433,1,22,48211653450325644492899246704673),(312937,93,372706479215150563,1,22,43220280426792663555704250992705),(312967,93,195981328833799885,1,22,84974758872542599198083302623269),(312979,93,567844431786680665,1,22,82479034275502593616097830831171),(312989,92,460050085325030423,1,22,82440656963097502319574357509155)]
def pmScanW311033_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(313003,92,515586231316953169,1,22,43259895715795059747209805334625),(313009,92,89401827026508427,1,22,43220319107696524741002556122177),(313037,92,265682607169355399,1,22,82439418947501506134889741747234),(313087,91,394740349224077029,1,22,83707185605789046191401192198178),(313109,91,532855922727260783,1,21,1348157845331043455128882414657),(313127,90,378778560394791917,1,21,1348161472071606559069173744769),(313129,90,41333450238977443,1,22,87511298050817275246507793156132),(313133,90,31749801621089639,1,22,123004238154803694272386943747106),(313147,90,596366834439053473,1,21,2655461214766956224940103206977),(313163,90,370305292431197297,1,21,1313494353011527658421900903458),(313207,89,419845200573202813,1,21,1389009904370650189453652460610),(313219,89,526828003803882889,1,21,1428625194553601902511928706178),(313249,88,472679789609097787,1,21,2577508506736728518564751937570),(313267,88,532477523828278777,1,21,1349397032039337529734011618434),(313273,88,297580933145134195,1,21,5151148332896372829861068179521),(313289,88,554183840653532867,1,21,1309780532894824474285108692002),(313297,88,480988586671279147,1,21,2577469819928792266638491715618),(313333,87,546828985722624463,1,20,42207342879762808947059264547),(313343,87,19552210586725349,1,21,1309780532893671552781575586850),(313373,87,441296898226110359,1,20,42129932665442151284872381474),(313387,86,568305041477366737,1,20,81746431811108128237308413026),(313399,86,6464542166583613,1,21,3883497732594356454268516468801),(313409,86,135967114747407707,1,21,1309780532894824474285108692002),(313477,85,144319960697017375,1,20,81745260664221502464128517188),(313507,85,96115589194257961,1,20,43406559511582820619449993250),(313543,84,149445285243612685,1,20,80545931946561735726970472513),(313549,84,636111085674244231,1,20,80547140909309741400475076705),(313553,84,100040505254007083,1,20,42129970445526900561195107363),(313567,84,133592408064901189,1,20,81745222886441435146026550338),(313583,84,366568277553098645,1,20,40930641652927239323026229281),(313589,84,195935780282287823,1,20,80507245139707541779598312513),(313597,83,283939382192775415,1,20,81745260664223754263942202435),(313603,83,464092141120715017,1,20,82984371924180484808119649378),(313619,83,560214289272545753,1,19,1316560395795068327163889697),(313637,83,567064734174694463,1,19,1316561576386686845518383137),(313639,83,340681853998599661,1,20,84222311926572376934525797474),(313669,82,23959486024844767,1,20,200587466658990898225322460226),(313679,82,637448552800347509,1,19,1280291477473590720578225249),(313717,82,578964314641231183,1,19,2517060371024246382261240898),(313739,82,521718808553832881,1,19,1316560395831096024637671457),(313763,81,8257613008257833,1,20,41008012905382571192093807649),(313777,81,640127962501130635,1,19,2554613773028991964577597477),(313829,80,42192087580061183,1,19,1316560395795067227719370785),(313849,80,377461782250281907,1,19,2593225024290433094808308770),(313879,80,15021695007784093,1,19,3792553812314374438500010021),(313883,80,75899043728971265,1,19,1316560395795067227685816353),(313889,80,631734595088086715,1,18,40009112129814223838577699),(313897,80,257263477891728547,1,19,2554538215201294850460813346),(313933,79,412303723355231239,1,19,1320188390776173611749247073),(313949,79,636000532730616023,1,18,40009108671049710018069539),(313969,79,63411772254969163,1,19,6230918304709045642514826307),(313987,78,616932346716904585,1,18,41218071387530220693161027),(313997,78,39066395211246407,1,19,2515851408309947303728317474)]
def pmScanW311033_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(314003,78,82936481795714393,1,19,2515889189547653269029979171),(314059,78,602394052962677233,1,18,79829356118530810452150337),(314107,77,181242322019533153,1,18,78659317186161402205767714),(314113,77,648365158972224283,1,18,118514945452708666319866945),(314117,77,83605025203524767,1,19,2515851408309947304802059298),(314129,77,340727939892034667,1,18,117307163328974704209858593),(314137,77,404047570361785171,1,18,78658136594506599934036002),(314159,76,180689996549911253,1,18,78620356509690251288021025),(314173,76,509395679499729463,1,18,156067169134626229405683747),(314213,76,549683086510154111,1,18,41142512368595850864133185),(314219,76,368240794155154961,1,18,39971329739186753930101794),(314227,76,48591621250646713,1,18,78659317186161402205767714),(314233,75,570804070739471155,1,18,79829356121907410661050433),(314239,75,320758739672870245,1,18,41255851472314716821455939),(314243,75,294795134999749001,1,18,39971330892143441835263010),(314257,75,48355775685041899,1,18,157200571679250865610329153),(314263,75,599379846555665437,1,17,3703665832338256287597666),(314267,75,501343933633644929,1,17,1285704664440123872576546),(314299,75,575214141903199009,1,17,3668173287900034534246497),(314339,74,204687280605953129,1,18,78622717728956085049526305),(314359,74,647992464049537021,1,17,3703628938850107794818210),(314407,74,16195256609465581,1,18,79829393010891958419228737),(314423,73,233319625187024189,1,17,3665811960542312090600545),(314453,73,147515152939234991,1,17,1285708123239822065206306),(314467,73,304013745423907561,1,17,2458103662067543818930241),(314513,72,348244645464237035,1,17,1249104054352884595197985),(314527,72,256896431910497029,1,17,2494668531590408060339266),(314543,72,564001550945872469,1,17,1285703511553805785302050),(314549,72,333785025208858511,1,17,3665959534494901763867745),(314569,72,404005766091524035,1,17,2458066769704231255445569),(314597,71,380368685385835775,1,17,1249104054349586060314657),(314599,71,250943497543101613,1,17,1324663071033289948137507),(314603,71,274850007750795665,1,17,1249104054350685605496865),(314627,71,231430731713846537,1,17,1249104126407180064688161),(314719,70,180035607393869509,1,17,3703592045397146896237666),(314747,70,61230561590671841,1,17,2456923034415830331851841),(314779,70,462472978093196161,1,16,77958355588899717351458),(314807,69,415289713607232701,1,16,40178234736056363681825),(314813,69,349906017013408439,1,16,39034501698424568579169),(314827,69,192571640529070321,1,16,76851480006219196924994),(314879,69,374008280787935717,1,16,39034501698493283861569),(314927,68,113423244409833941,1,16,40178234736056363681825),(314933,68,662646611523836687,1,16,39071395186571982439521),(314953,68,339913151527683907,1,16,76851480006220270732418),(314957,68,192230832860268551,1,16,40178234739354898565153),(314983,68,215985758651468845,1,16,114667306483223684547651),(314989,68,180210340292677543,1,16,153516183282717446866979)]
def pmScanW311033_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(315013,67,437295412588884511,1,16,79140064132010456714274),(315037,67,397627042335398935,1,16,40215137230337920239681),(315047,67,204683854574715245,1,16,39034502824324470178881),(315059,67,450571851418388729,1,15,1255569835467402675297),(315067,67,243878402285822497,1,16,40215165377835557750881),(315083,67,562923822573211121,1,15,3579894492717101648929),(315097,67,642904418579894803,1,15,3616789106798789429313),(315103,67,380013520886421061,1,15,3616789106833150217281),(315109,66,77361126442475263,1,16,40252023967484011907137),(315179,66,591649753586388689,1,15,3579930521514120611873),(315193,66,400466375100297715,1,15,2473092102327759833153),(315199,66,22351699192565797,1,16,41395720969790311927873),(315223,65,542827000683700957,1,15,1293616280305947247714),(315247,65,148332023067602965,1,15,2400455828689776609315),(315257,65,5837484307980083,1,16,41358826355674263357473),(315269,65,403582655253204767,1,15,7121669354869335559201),(315313,65,589162129697769355,1,14,113025785487369012292),(315349,64,514493765414024239,1,15,1256722827342903313506),(315373,64,389036256264669991,1,15,1257875784065166148674),(315377,64,333922697928112331,1,15,2399302874198713600033),(315409,64,373617193581909355,1,15,1260183808505448301635),(315437,64,657309476133982823,1,14,38119630564867737633),(315467,63,354534521315742065,1,15,1255572087267215311937),(315493,63,658828450759574143,1,14,40425508759560851493),(315517,63,616774954690468471,1,14,39272588354432108578),(315527,63,12332828248723661,1,15,2399302874198713600033),(315529,63,392514053010110083,1,14,111908861992549517377),(315559,62,114897451257994093,1,15,2473092102327759833153),(315569,62,421437694058761355,1,15,1220981099580374451235),(315593,62,459236519560240067,1,14,148765191044828529761),(315599,62,401989576046486261,1,14,38155660461398329377),(315613,62,31923293808289111,1,15,3616789106833149169729),(315643,62,620186057531471713,1,14,75015370615214345281),(315677,62,651538681607369879,1,14,74978214818709800001),(315697,61,477463322353717003,1,14,75014244646555519041),(315703,61,401032227764620861,1,14,40425579128271474722),(315739,61,508355330266158145,1,14,75016496480761449537),(315779,61,9301989555478409,1,14,39236592544875873314),(315803,61,31206848808333185,1,14,39236557358356333606),(315829,60,489423166736574607,1,14,41578500632878321698),(315857,60,121336949607431723,1,14,74978214749992420417),(315893,60,191547090199354319,1,14,39236592543802131490),(315899,60,224240080411651169,1,14,38227716955924629537),(315937,59,292925825675435707,1,14,39308616053013153826),(315949,59,389105826118880359,1,14,75122331037613459585),(315977,59,572196854075325251,1,13,1191238455152116801)]
def pmScanW311033_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(316003,59,485973938699608297,1,13,2344195146278700130),(316033,59,106142450047281307,1,14,39380674746562742306),(316067,58,376235360297238569,1,13,1191238489511855169),(316073,58,185182639504807715,1,14,38119631664480028705),(316087,58,551496953266197949,1,13,3532020612108193826),(316097,58,393776099139113435,1,13,1226142417549297697),(316109,58,42895585891805831,1,14,39236557359430108194),(316133,58,84242435206497023,1,14,42695321872176841763),(316139,58,33411063336095633,1,14,38119632763924547617),(316153,58,576473231938623667,1,13,2451157802124707874),(316189,58,173852521042042519,1,13,2344230331725448290),(316193,58,46217095094715323,1,14,40389478862963147811),(316213,57,575357542220471311,1,13,3497187087276377154),(316223,57,15557469938320421,1,14,38119630564867739681),(316243,57,78199462121405209,1,14,76131382548424098914),(316259,57,124994034704172521,1,13,1262173413490853921),(316297,57,347035905611994499,1,13,1227268386076009537),(316339,56,157914213411281401,1,13,2344195147352343650),(316343,56,198037449349042877,1,13,1262172313979226145),(316363,56,445676178753038065,1,13,2379101306558187556),(316403,56,133307252315189561,1,13,6954790413736674338),(316423,56,270175203763249741,1,13,1227268386077052993),(316439,56,459353786347622045,1,13,3495990715544044580),(316453,56,368739161211788095,1,13,2347572844925420611),(316469,56,577894897605880079,1,12,181307303898679329),(316493,55,531995054969394695,1,12,37226201723536421),(316507,55,444496044093213505,1,13,1229520151630612545),(316567,55,32747477917837597,1,13,2344195147352310882),(316577,55,291119213144144699,1,13,5801833724757738530),(316633,54,500117975578988563,1,12,39478070257714243),(316637,54,624329977446664535,1,12,73220912875341857),(316649,54,96594479571760739,1,13,1298200011486562337),(316663,54,272410851412841725,1,12,73260496401303587),(316697,54,265364002203979091,1,13,2343069210937230370),(316699,54,189151706307716353,1,13,2346446945018577987),(316703,54,215345292143465861,1,13,1191238489515000897),(316717,54,166580937996940135,1,13,2379099107568453669),(316753,54,262019393363849131,1,12,38422539096097858),(316759,54,429982811961159901,1,12,38352137064973410),(316769,54,208342793389991675,1,12,39442919171589185),(316777,54,278232319623913699,1,12,74346915828894785),(316783,54,418453436299339285,1,12,41729835711726659),(316817,53,297685706765013227,1,12,109249709860751393),(316819,53,55992219487585369,1,13,2415163092113623074),(316847,53,307570044255303509,1,12,73220912841788449),(316853,53,628777131875540111,1,12,73220912841788449),(316859,53,541471491008140577,1,12,73220912841788449),(316879,53,544431074542334965,1,12,41729904431137860),(316903,53,499612223212509613,1,12,39478070257714243),(316907,53,564017582268905105,1,12,37226201723503651),(316937,53,415496988345920003,1,12,37296570467681314),(316957,52,329874057277433239,1,12,74346881469159489)]
def pmScanW311033_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(317029,52,18796918495531135,1,12,75472781443107905),(317047,52,528582391037570173,1,11,1304057365989410),(317063,52,193572559258730189,1,12,109249709860751393),(317077,52,128219914553822191,1,12,73257197799311394),(317089,52,210166949909349691,1,12,109285995892049954),(317123,51,370626784509130697,1,12,38316950545269921),(317159,51,520622110810511021,1,11,2288153526305889),(317179,51,254548708332164449,1,12,110375644129429633),(317189,51,129358244055572639,1,12,38316950546318433),(317197,51,536435210816906695,1,11,4541052918728769),(317209,51,423445661757855571,1,11,2323340045943906),(317257,51,429093908509738051,1,11,2323338972234818),(317263,51,308251057811415925,1,12,73257197832931363),(317267,51,471542527281157913,1,11,1163318803859489),(317279,50,269716684582785221,1,12,37226202797343778),(317323,50,224163633757558705,1,12,73257197832964131),(317327,50,192272513127273653,1,12,37261386095592482),(317333,50,231889370678778095,1,12,40568750358955073),(317363,50,601971095620775417,1,11,1197405778347042),(317399,50,616744569756820829,1,11,1232591224112162),(317419,50,309370113173016721,1,11,2323340045943906),(317453,49,151414712067781319,1,12,38316950546318465),(317459,49,360421920329897177,1,11,1163318803861537),(317483,49,316404477948292049,1,11,1232591224112162),(317489,49,229950767009985035,1,11,1197404704539683),(317503,49,354398801854868773,1,11,1198504283278372),(317539,49,571168192851109609,1,11,2499261907403906),(317557,49,472497916663148623,1,11,2289253072537665),(317587,49,430044157647055705,1,11,1198504283277350),(317593,49,87501468774287059,1,11,2358524420097218),(317599,49,517987650438235909,1,11,2358524420097122),(317617,49,119228984939295883,1,11,2289253073586241),(317663,48,561034896692338757,1,11,1197407925797922),(317693,48,17313667068080375,1,11,1165517860669473),(317729,48,609409300068999611,1,10,71505871471650),(317743,48,436010064770449621,1,11,1233688621812770),(317777,48,467365620982514603,1,10,37418897016865),(317783,48,557068398032446685,1,10,38518475753505),(317789,48,272249046126472151,1,11,1197405778445346),(317797,48,253565674438752127,1,11,2323342193394786),(317827,47,326411557155514249,1,11,2289356150705217),(317839,47,396745927113027253,1,11,3449238879044675),(317887,47,198142584557821093,1,11,2358523345306690),(317903,47,470315497634344949,1,10,141874615616546),(317923,47,320119822595693161,1,11,1233688621812770),(317957,47,589839596924749727,1,10,36353712620673),(317959,47,326232559814291533,1,11,1199603828525091),(317963,47,138065956826349617,1,11,1166617338742817),(317987,47,97123425322697129,1,11,2288187886044225)]
def pmScanW311033_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(318007,47,133425177496001341,1,11,2323338972202050),(318023,46,68342072661886349,1,11,1232590150370338),(318077,46,163676227555556471,1,11,1164418315487265),(318103,46,50099010452760349,1,11,2393708792185954),(318107,46,377358796301536385,1,10,37418930571297),(318173,46,268977177563805527,1,10,40717431900193),(318203,46,548791039884829025,1,10,36353712620609),(318209,46,326770501676811035,1,10,37418930572321),(318229,45,97868529841071727,1,11,2393742081328194),(318233,45,622387171951381331,1,10,106689169785890),(318247,45,361572226857555949,1,10,37487617543233),(318259,45,220286898752772985,1,11,3415187405180993),(318287,45,65122078166501237,1,11,2288153526305889),(318289,45,127989680834497963,1,10,73703988758563),(318299,45,19937480828560961,1,11,1164418315487265),(318313,45,117882365637148387,1,10,39652281059457),(318323,45,16434124950360761,1,11,1163318803863585),(318337,45,403109674367153563,1,10,141907905807426),(318377,45,137798126348940323,1,10,36353713669185),(318407,45,366129992781800717,1,10,37418897016865),(318419,44,630042228821617049,1,10,106691317269538),(318443,44,438486324109579409,1,10,36353713669249),(318457,44,522826727464809907,1,10,72605416622114),(318467,44,301797277143363593,1,10,106689169785890),(318503,44,506390083119297773,1,10,71504797697062),(318523,44,611292460599396769,1,9,2237746186274),(318559,44,351291012158181829,1,10,178158532888610),(318569,44,486740062956516323,1,10,36353712620609),(318589,44,267725125119993463,1,10,74803399755811),(318629,44,323126578089372095,1,10,37418930574369),(318653,43,78777266902943159,1,10,37418897016865),(318677,43,303114249747971375,1,10,37418930571297),(318679,43,409098376902248029,1,10,37453258852481),(318713,43,50393139844803251,1,10,141873541874722),(318737,43,137697860234221163,1,10,106689169785890),(318743,43,465501213020453789,1,9,1169342628961),(318749,43,657137768118083735,1,9,1203700270145),(318817,43,602952903870484219,1,9,1204774044738),(318833,43,566780293250137163,1,9,1136053519395),(318863,42,22287262871823029,1,10,36353713669249),(318883,42,638901031172837161,1,9,2337606241345),(318889,42,301806924516228643,1,10,71539158615107),(318917,42,564173950121472095,1,9,1136053519395),(318919,42,152085791984004877,1,10,107788714970146),(318979,42,257552752444578313,1,9,1170414470211)]
def pmScanW311033_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(319027,42,526447688791988857,1,9,2268885715073),(319037,42,167692062586908983,1,10,36353714717761),(319049,42,554726414369552195,1,9,1136053519395),(319057,42,71887467700182187,1,10,37453257803873),(319069,42,317299932858309847,1,9,2235598710818),(319093,41,481785475694440015,1,9,4467942524993),(319097,41,434161690552326707,1,9,1169340531873),(319127,41,656482770415061789,1,9,1136053519394),(319129,41,106041866231104723,1,10,71539158516803),(319133,41,175081155032460311,1,9,1203703415873),(319147,41,225576838892044369,1,10,37487617543233),(319169,41,178379813836721627,1,9,2234524930081),(319183,41,572997474069936373,1,9,2235665812515),(319223,41,170302498116255485,1,9,1169340531777),(319259,41,424345827960012545,1,9,1136053519396),(319279,41,27661768952432341,1,10,73706002024482),(319289,41,286140757145190899,1,9,1137127261218),(319339,40,22645003599028753,1,10,71539158516803),(319343,40,246132625800359957,1,9,1169340531809),(319357,40,585347657677327735,1,9,1170414306371),(319387,40,68124119749150081,1,9,1170414339138),(319399,40,168926552243762797,1,9,2303246502977),(319427,40,663992523817911497,1,9,1137127261218),(319433,40,468841165667915459,1,9,2234524928033),(319469,40,104317956358167335,1,9,1136053519396),(319477,40,167903171103855055,1,9,2268919269441),(319483,40,587141682587066977,1,9,3336184170530),(319489,40,10562721871707163,1,9,1170414339140),(319499,40,375901997897047601,1,9,1137127293986),(319519,40,147184256684528773,1,9,4467976079425),(319547,40,396558152270394785,1,9,1169340531777),(319567,40,188976883694891125,1,9,1170414306371),(319577,40,609265656972611987,1,8,35501672481),(319589,40,168559140337246847,1,9,2234524929057),(319639,39,627002693231082781,1,8,69862459489),(319673,39,179805553792733555,1,9,3334070110241),(319679,39,164444020918634405,1,9,1238060008513),(319687,39,174390426499628557,1,9,2268885715041),(319699,39,482482033073599129,1,8,69863508065),(319727,39,133033086439401365,1,9,1169340531777),(319729,39,518531942634032587,1,8,36575448098),(319757,39,163327905754671047,1,9,1137127261218),(319763,39,426070976469621209,1,8,37615633442),(319819,39,259105342018821745,1,9,1239133783108),(319849,39,424278839532797155,1,8,36642556963),(319883,38,619644792852576689,1,8,35501672481),(319897,38,338157227997979603,1,8,69863508033),(319919,38,331911707368598357,1,9,2234524930081),(319927,38,435052063116544189,1,8,105262416962),(319937,38,305511443373735131,1,9,1136053617698),(319967,38,556707819479293253,1,8,36541891618),(319973,38,208640557560325631,1,9,1238061057089),(319993,38,82159638306837427,1,9,1171488081026)]
def pmScanW311033_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(320009,38,491550452163020291,1,8,37615666210),(320039,38,429924824774296301,1,8,35501672481),(320053,38,561555791509643023,1,8,138615491649),(320057,38,626599563144052979,1,8,36541891618),(320063,38,92898740876539685,1,9,1136053584931),(320107,38,273670284181086481,1,8,36575479842),(320113,38,65333135358563659,1,9,2236672444450),(320119,38,444669355446431869,1,8,37649188898),(320143,37,298774050130705333,1,8,36743220260),(320149,37,206950292845393903,1,9,1170414371907),(320179,37,572738973078013177,1,8,36575448098),(320213,37,124344144406383407,1,8,35501672481),(320219,37,256885593449295809,1,8,35501672481),(320239,37,150798826933744021,1,9,3338331588642),(320267,37,444419127664229681,1,8,36541924386),(320269,37,529353554328277447,1,8,36575451170),(320303,37,91146047657743061,1,9,1136053519394),(320317,37,605602205674246711,1,8,70902711362),(320329,37,522730427611938883,1,8,36642621475),(320339,37,284917552818768665,1,8,104188642369),(320387,37,483192557030003081,1,8,36541924386),(320389,37,429977538317476639,1,8,69863508065),(320417,37,423193480075028027,1,8,69828904033),(320449,36,303858826283353819,1,8,71978517666),(320477,36,143698656337058903,1,8,35501672481),(320483,36,435174391626503273,1,8,36541891619),(320513,36,371905405453193243,1,8,172908119105),(320533,36,51691358216686447,1,8,37649221666),(320539,36,539400045197826049,1,8,38722930722),(320563,36,11207727671126137,1,8,69862459489),(320609,36,667617745122628091,1,7,3256058914),(320627,36,192603400203102137,1,8,69828904033),(320647,36,565110012431514829,1,7,2183201858),(320659,36,310327077727020889,1,8,39796672546),(320669,36,659177468602685975,1,7,1109427265),(320687,36,266259931272895061,1,8,36541924386),(320693,36,328480949617868687,1,8,69828904033),(320759,35,442492647327991037,1,8,35501673505),(320767,35,549723243403889893,1,7,2215708706),(320833,35,58742229922930267,1,8,37649221666),(320843,35,43245552544744049,1,8,35501672481),(320899,35,537306330747190153,1,7,1243646017),(320927,35,2129237864386565,1,8,69828904001),(320953,35,165822959004375667,1,8,69862459489)]
def pmScanW311033_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(321017,35,515300893611157427,1,7,1109427297),(321037,35,292344915820050631,1,8,36575512610),(321047,34,40679894487040157,1,8,35501672481),(321053,34,290820150370256279,1,8,38689375266),(321073,34,668567865238304779,1,7,3289450530),(321109,34,655598824452888751,1,7,1142982817),(321143,34,308813081092279421,1,8,35501674529),(321163,34,252428327342496433,1,8,104255753281),(321169,34,385101595908629995,1,7,1176539201),(321187,34,359207152695305257,1,7,1142982753),(321193,34,229120424000486179,1,8,69863508097),(321199,34,498954147843019861,1,7,1142982785),(321227,34,593528762460239345,1,7,1175488545),(321239,34,626978754262169693,1,7,1209042977),(321247,34,52782041823989317,1,8,71976420482),(321289,34,598992210479451907,1,7,2184250434),(321313,34,237809021587498939,1,7,3289450530),(321319,34,576054973585322989,1,7,10805643298),(321323,34,491805680961953489,1,7,1110475937),(321359,34,640613582161118069,1,7,3255895074),(321367,34,58715072862438109,1,7,1142983745),(321397,33,47040025211229007,1,8,37649188898),(321403,33,73759191686743009,1,8,37649188898),(321443,33,78002650807040297,1,8,37615698978),(321449,33,413723366870102051,1,7,3255927842),(321467,33,571778292041895713,1,7,2182153250),(321509,33,342463816084423679,1,7,1110475873),(321547,33,104609755990273585,1,8,70902678596),(321569,33,376278599590694075,1,7,2182153251),(321577,33,6221354599512739,1,8,105262416962),(321593,33,69068056584257267,1,7,5403411490),(321617,33,280385145049550507,1,7,1141934113),(321619,33,185373814745951257,1,7,2185299010),(321647,33,186557778091009301,1,7,1109427265),(321709,33,259920276907264231,1,7,3289516066),(321733,32,480894071493009247,1,7,3256976546),(321743,32,219145011080354549,1,7,1141934113),(321757,32,32112103162715479,1,8,36575448098),(321779,32,528116172830233145,1,7,2182153252),(321799,32,478019802863723341,1,7,1142982753),(321817,32,333449107937014099,1,7,2183201858),(321823,32,421455523087303045,1,7,2249361443),(321829,32,543878505183333439,1,7,3289450530),(321947,32,294419911958869889,1,7,1141937185),(321949,32,307025708275313431,1,7,3257107554),(321983,32,567743391400518821,1,7,1141935137)]
def pmScanW311033_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(322009,32,31440688094529811,1,7,5436966946),(322013,32,548767655180249687,1,6,68192289),(322037,32,142321663631016911,1,7,1141934113),(322039,32,250724013902493181,1,7,4330751074),(322067,32,244442231743672025,1,7,1109427265),(322073,32,514519600858449491,1,7,1111524417),(322079,32,171348394778769029,1,7,1111524449),(322093,32,103806668904342631,1,7,2185299010),(322097,32,425989443644083211,1,7,2182218786),(322109,31,183850963272453431,1,7,1109427393),(322139,31,598207041605347649,1,7,1141934113),(322193,31,33815946170726891,1,7,1141935137),(322213,31,650561195397156799,1,6,36766850),(322229,31,527021526379818383,1,6,135301153),(322237,31,461910643543411639,1,6,35718210),(322243,31,316991014314337225,1,7,2183234630),(322247,31,240592579127541773,1,7,1113621569),(322249,31,541419939184623043,1,6,101812259),(322319,31,290369416694847029,1,7,8624604194),(322327,31,463704764742011293,1,7,2185299010),(322339,31,149358255190881961,1,7,3256976514),(322349,31,68823084718657895,1,7,1109427265),(322397,31,35941175564199383,1,7,2182153250),(322403,31,586878674292172265,1,6,35685441),(322409,31,154163792621981411,1,7,1109427361),(322417,31,410345007570600523,1,6,70289473),(322429,31,70344506495519095,1,7,2183201862),(322433,31,638145346620867995,1,6,34735139),(322459,31,562277153474089345,1,6,35718212),(322513,30,132879933801283627,1,7,1142982785),(322523,30,331140942934365377,1,7,1109427297),(322537,30,138082057703258467,1,7,4363192354),(322549,30,149202406786035151,1,7,5436966946),(322559,30,151431175676794853,1,7,1109427265),(322573,30,292443219546392263,1,7,2183201862),(322583,30,576371118750639773,1,6,34669603),(322607,30,90668086851674069,1,7,1109427265),(322613,30,34075645775663375,1,7,2182186020),(322627,30,134845778784642889,1,7,2183201858),(322633,30,629388953581313347,1,6,69240961),(322649,30,478962120266927507,1,6,36734017),(322669,30,33852614635857319,1,7,1144031329),(322709,30,512757971289909743,1,6,35685441),(322727,30,159165023784058733,1,6,36734017),(322747,30,279770704216102945,1,6,102795329),(322769,30,654712565329610027,1,6,36734017),(322783,30,10733892415034437,1,7,4330718306),(322807,30,244526525581440253,1,6,68225058),(322849,30,388481879265576379,1,6,71338081),(322859,30,476492710950067409,1,6,34669602),(322877,30,291759405722727479,1,6,35685441),(322919,29,407880797596403501,1,6,35685473),(322963,29,352883478558227545,1,6,102795329),(322969,29,391187996812042195,1,6,102798401),(322997,29,572436306518037647,1,6,34669602),(322999,29,35760203654063293,1,7,1176537153)]
def pmScanW311033_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(323003,29,132548096264215841,1,7,1113621569),(323027,29,39410472522900377,1,7,1141934113),(323053,29,651958139663819047,1,6,69240993),(323077,29,245743900777782175,1,6,101779494),(323083,29,605279446787122225,1,6,101845027),(323087,29,294591498996860213,1,6,68192289),(323123,29,255620556414415481,1,6,34669602),(323137,29,558684538019015515,1,6,102795329),(323207,29,492019003689535181,1,6,35685441),(323243,29,298413900019656785,1,6,34702371),(323249,29,66464304445743755,1,6,34669603),(323273,29,561062117207560643,1,6,101748769),(323333,29,605771393947732127,1,5,1083425),(323339,29,17323194436749617,1,6,68194337),(323369,28,87127154527276451,1,7,1109427297),(323377,28,539800753861387531,1,6,69240897),(323383,28,490969632616424509,1,6,73435233),(323413,28,272788854389267887,1,6,69241057),(323419,28,284608773880431169,1,6,68225058),(323467,28,159079945850021809,1,6,68228130),(323473,28,274499878645682923,1,6,35718211),(323507,28,374635590257554937,1,6,35685473),(323509,28,522192927848820367,1,6,72387649),(323537,28,562793608320455723,1,6,68192289),(323549,28,253867749164976215,1,6,34669603),(323567,28,182033703475597973,1,6,36734017),(323579,28,649291747187450465,1,5,1115171),(323599,28,529127761215338293,1,6,169904193),(323623,28,673139975967496429,1,5,3212386),(323647,28,356342517591342373,1,6,70289473),(323699,28,609102637238631353,1,5,1083425),(323707,28,590252624641362145,1,5,1116195),(323717,28,551430007055064095,1,5,1083425),(323759,28,555231890915419733,1,5,1180707),(323767,28,292772468569373629,1,6,68226082),(323789,28,59791893255422087,1,6,34669602),(323797,28,680893989108306223,1,5,1116194),(323803,28,246062238952961473,1,6,135335971),(323819,27,81113659503498641,1,6,68192289),(323837,27,216497657790195959,1,6,34669602),(323879,27,391889000778542573,1,6,35685441),(323903,27,330618761382625829,1,6,34669602),(323923,27,223773876965937433,1,6,168889380),(323927,27,673621376072045789,1,5,1115170),(323957,27,631846978562872655,1,5,1083425),(323987,27,135506827512139865,1,6,35685441)]
def pmScanW311033_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(324053,27,526783485949742639,1,5,3179649),(324067,27,37911112152805993,1,6,68225058),(324089,27,299038982344557491,1,6,35685473),(324097,27,325045250954384923,1,6,36766786),(324113,27,207577581877854059,1,6,68192289),(324119,27,61548056612986013,1,6,34702373),(324179,27,618473536694298137,1,5,1084449),(324209,27,319947256188347723,1,5,1083425),(324217,27,459646015453691443,1,5,1116194),(324223,27,90763826109913189,1,6,68225058),(324239,27,221166090171689909,1,6,68192289),(324293,27,53277849453351263,1,6,35685441),(324299,26,150003178768325105,1,6,34669605),(324319,26,268893705446605381,1,6,68257826),(324329,26,385305346982349923,1,5,2131009),(324397,26,412060226833221991,1,5,1148962),(324403,26,379192120096107385,1,6,35750982),(324419,26,309303844937185865,1,6,34669603),(324427,26,173858566410506353,1,6,71338049),(324439,26,154590591574865629,1,6,70289505),(324449,26,247661420607225083,1,6,101746721),(324469,26,448852978765668175,1,5,2163779),(324473,26,271289059491910451,1,6,36734017),(324497,26,266246833368164075,1,6,34669604),(324503,26,422957485579502621,1,5,1084449),(324517,26,568662792670659775,1,5,1116195),(324523,26,616568535502381393,1,5,2133057),(324529,26,573308750821178251,1,5,2132129),(324557,26,290794201132738439,1,5,1085473),(324587,26,651208059339578513,1,5,1083425),(324589,26,671577809323716391,1,5,2196578),(324593,26,664542464193309899,1,5,1083425),(324617,26,167411378847014915,1,5,1115171),(324637,26,236738833648737175,1,5,2163781),(324673,26,502052514229963099,1,5,5277793),(324697,26,530673584851129747,1,5,1116194),(324707,26,416707807662629609,1,5,1115170),(324733,26,361460934588841591,1,5,1117218),(324743,26,107663378109383885,1,6,34702371),(324757,26,254252870283268591,1,5,2132033),(324763,26,27644491515383425,1,6,169904193),(324799,26,457565626888094629,1,5,3180641),(324809,26,555671959119065027,1,5,1115170),(324839,25,407135031736169645,1,5,1084449),(324847,25,664767109603986325,1,5,2163779),(324869,25,373270636327413407,1,5,1084449),(324889,25,427040446819708243,1,5,1181731),(324893,25,672822316507506839,1,5,3179681),(324949,25,19035550519831471,1,6,69240929),(324953,25,65448128783223443,1,6,34669603),(324977,25,431880488695313483,1,5,1115170),(324979,25,136090235686360249,1,6,70289505)]
def pmScanW311033_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(325019,25,487060179115557761,1,5,2131105),(325027,25,344064245485166377,1,5,2163874),(325043,25,325880127211023353,1,5,2131009),(325063,25,112298198366813965,1,6,101812260),(325079,25,194515653314767709,1,5,1083425),(325093,25,549810203209009663,1,5,2163779),(325133,25,108801659601049799,1,6,37782657),(325153,25,650678479013565115,1,5,2132033),(325163,25,290157344851737041,1,5,3179585),(325187,25,180159763221104969,1,5,2131009),(325189,25,261118271009816287,1,5,3212354),(325217,25,137772953776565243,1,5,1083425),(325219,25,29077412465288425,1,6,35718211),(325229,25,174224468993161127,1,5,1084449),(325307,25,273878708377958945,1,5,2131009),(325309,25,291606110107068343,1,5,2262083),(325343,25,223552623442732613,1,5,1084449),(325349,25,407382986054625023,1,5,1213475),(325439,24,14748114071240741,1,6,68192289),(325447,24,439511065750050445,1,5,2132033),(325463,24,459581206928896733,1,5,1084449),(325477,24,597732853023313279,1,5,2163778),(325513,24,398275859214076291,1,5,1118242),(325517,24,299736394947769415,1,5,1083425),(325537,24,244854888644217403,1,5,1116194),(325597,24,524956381894500439,1,5,1117218),(325607,24,214051500826934189,1,5,1115170),(325643,24,560967197706233393,1,5,2131009),(325667,24,294725827941638057,1,5,2131169),(325673,24,364667274331204259,1,5,1115170),(325693,24,79347118600889143,1,5,1118243),(325709,24,341598533513456135,1,5,2131009),(325723,24,591311560245264193,1,5,2133057),(325729,24,174776180316796411,1,5,1148962),(325747,24,298578471133092793,1,5,1116194),(325769,24,184069660695142019,1,5,1083425),(325777,24,512830141899735019,1,5,2133057),(325783,24,136520345224133917,1,5,2132065),(325807,24,560656248691435093,1,4,34881),(325813,24,102953229556700047,1,5,1148962),(325849,24,679231433604744211,1,4,99426),(325877,24,501303520519923407,1,4,33953),(325883,24,456045667983140705,1,4,33857),(325889,24,338192719872170267,1,5,1084449),(325939,24,99765348468132217,1,5,4230209),(325943,24,568549047182444093,1,4,33857),(325957,24,142934428462343647,1,5,2163810),(325987,23,46215709142350825,1,5,2163779),(325993,23,329021597737432291,1,5,3182657),(325999,23,431690938542492181,1,5,1148962)]
def pmScanW311033_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(326023,23,417913583763977677,1,5,2132065),(326057,23,559441226001836579,1,4,35873),(326063,23,644498272839486293,1,4,33857),(326083,23,277730768613887689,1,5,1116194),(326087,23,175033837353773837,1,5,1115170),(326099,23,118076002572527513,1,5,1083425),(326113,23,177088629652909435,1,5,2196547),(326143,23,654283591814270437,1,4,100386),(326147,23,194912785558294025,1,5,1083425),(326149,23,434672976950798239,1,5,4260962),(326153,23,20431162184285699,1,5,3179713),(326189,23,22507694350210151,1,5,1147938),(326203,23,636659780045475745,1,4,132164),(326219,23,636222952207399793,1,4,132131),(326309,23,327911001263484863,1,5,1147939),(326323,23,55585036246758649,1,5,3212386),(326353,23,89968992466078507,1,5,2196578),(326437,23,291264569842267711,1,5,2294850),(326449,23,58543794692153611,1,5,2132065),(326479,23,460501717736830837,1,4,68642),(326497,23,371916490554696955,1,4,67620),(326503,23,597581521813189933,1,4,66627),(326539,23,492623574049080241,1,4,34913),(326549,23,593775786471251183,1,4,99364),(326567,23,389650701651495533,1,4,33857),(326597,23,507212381278987871,1,4,34849),(326609,23,194972539700678699,1,5,1083425),(326617,23,373143089665352467,1,4,66690),(326633,23,323080774925879651,1,4,33857),(326657,22,606366606040451099,1,4,66594),(326659,22,525752988396150793,1,4,133156),(326687,22,547127317922836613,1,4,34849),(326693,22,622141762827924287,1,4,34849),(326707,22,388252760376846457,1,4,66658),(326737,22,355609947113124523,1,4,34881),(326773,22,176582347974595663,1,5,2133057),(326779,22,649698332983192801,1,4,100386),(326863,22,564170297585833717,1,4,34913),(326867,22,71617896441683609,1,5,2131009),(326869,22,566243588217699631,1,4,133154),(326903,22,32261255625247997,1,5,2131041),(326923,22,241070997644664625,1,5,2196548),(326939,22,493660691261918465,1,4,66596),(326947,22,379198043608455337,1,4,34945),(326983,22,445198768503166093,1,4,36929),(326993,22,577467358262802347,1,4,33889)]
def pmScanW311033_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(327017,22,114144651742931171,1,5,1083425),(327023,22,397894957161717269,1,4,34849),(327059,22,414147148825930841,1,4,34849),(327079,22,570717926281245805,1,4,68643),(327127,22,52231961977520989,1,5,2163778),(327133,22,605376071317093975,1,4,34881),(327163,22,480534798310858849,1,4,66658),(327179,22,581277110406698033,1,4,99364),(327193,22,2767009365781075,1,5,1148965),(327203,22,486278856539200937,1,4,99362),(327247,22,386650222916253301,1,4,164930),(327263,22,496243677181993925,1,4,33857),(327277,22,634942671561682855,1,4,67619),(327289,22,118296737169127987,1,4,66626),(327317,22,497316204381402095,1,4,34849),(327319,22,106467027035575069,1,5,1116194),(327337,21,259182581118636835,1,5,2163779),(327343,21,86678211317124181,1,5,1117218),(327347,21,262742992693514489,1,5,2131009),(327407,21,161700933396190613,1,5,1115170),(327409,21,133676302562141131,1,5,2196578),(327443,21,501890927270119385,1,4,33857),(327463,21,446961168890743789,1,4,66690),(327469,21,356893989175768423,1,4,34881),(327473,21,441705205153264907,1,4,34849),(327479,21,582471693831261245,1,4,35873),(327493,21,408963214948099039,1,4,67618),(327499,21,477177804105774193,1,4,34881),(327529,21,550946725300507363,1,4,34881),(327553,21,322053012642703771,1,4,66626),(327557,21,394169918108290847,1,4,33889),(327583,21,153248038166618629,1,4,66690),(327619,21,117966656985134281,1,4,99426),(327647,21,150918461802912581,1,4,34849),(327667,21,565585374663122233,1,4,66626),(327689,21,591055373431208963,1,4,34849),(327707,21,453947321013953537,1,4,33889),(327737,21,148362350744983283,1,4,33857),(327739,21,165211725876549025,1,4,68644),(327757,21,666199152901906951,1,4,100386),(327779,21,56909713742667497,1,4,35873),(327799,21,685553215674111613,1,4,34881),(327809,21,229157553701359259,1,4,66594),(327823,21,228330871506434485,1,4,100387),(327827,21,207730602149296985,1,4,66595),(327829,21,637826279989366255,1,4,66627),(327869,21,160117265859561911,1,4,99362),(327889,21,368987591721003307,1,4,36929),(327917,21,110252962254276647,1,4,33889),(327953,21,522485442309966443,1,4,66597),(327967,21,421908996582435205,1,4,66628),(327983,21,218924252583981269,1,4,33889)]
def pmScanW311033_19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(328037,21,191038770707591039,1,4,35873),(328067,21,498288702715635593,1,4,33857),(328093,20,65674990593377047,1,5,1214498),(328103,20,86640236615139437,1,4,99362),(328109,20,470924756858924519,1,4,34849),(328127,20,448967252541688997,1,4,34849),(328129,20,155794954088504539,1,4,67618),(328177,20,632196430017688267,1,4,66658),(328213,20,217703522355093871,1,4,35905),(328243,20,668602139744669305,1,4,165923),(328249,20,93474851136078067,1,4,66626),(328277,20,568844991493878959,1,4,66594),(328283,20,435512747727896897,1,4,34849),(328303,20,446623686676496149,1,4,34977),(328327,20,625980629614232269,1,3,1090),(328333,20,375266821895930695,1,4,100387),(328373,20,300865316539397519,1,4,34849),(328379,20,300786046395854369,1,4,34849),(328397,20,16595757322451591,1,4,33857),(328429,20,450713149379355175,1,4,66627),(328439,20,129203298283397885,1,4,35873),(328513,20,450537555519059035,1,4,34881),(328519,20,642308518924378765,1,3,3137),(328543,20,106886932150633669,1,4,35009),(328579,20,451042398032982409,1,4,66722),(328589,20,659430690874392647,1,3,4129),(328619,20,66554134042519889,1,4,33985),(328633,20,461418769344073843,1,4,66627),(328639,20,559285727427772069,1,4,67618),(328667,20,577999376116747457,1,3,2081),(328687,20,65632250615940757,1,4,35009),(328753,20,378055843882847755,1,4,99396),(328787,20,106106808989691929,1,4,66594),(328789,20,4305466890628783,1,4,99395),(328813,20,394281385906797991,1,4,41025),(328829,20,411947919708003959,1,4,34849),(328837,20,267097942269480991,1,4,133154),(328849,20,99226753492679659,1,4,35041),(328883,20,140636471859717881,1,4,37921),(328897,20,449187797659913179,1,4,69666),(328919,19,262103988614071901,1,4,34849)]
def pmScanW311033_20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(329009,19,450090930500260619,1,4,66594),(329027,19,420794742065253449,1,4,66594),(329053,19,623435261380098007,1,3,2082),(329059,19,400548313415976937,1,4,68642),(329083,19,49045506085018081,1,4,66626),(329089,19,474649498742359963,1,4,99396),(329123,19,327591857020180265,1,4,33857),(329143,19,479174903001564349,1,3,1122),(329167,19,73555851622431733,1,4,67618),(329177,19,199438602190648595,1,4,66595),(329207,19,421563481496267261,1,4,99362),(329209,19,333076503788832691,1,4,34977),(329233,19,88866877555270507,1,4,99586),(329243,19,208870202293146113,1,4,66595),(329257,19,285038841866662051,1,4,99394),(329269,19,35666777736196879,1,4,34913),(329293,19,453598198547668999,1,3,2082),(329297,19,580460279240238251,1,3,1089),(329299,19,316081993583516185,1,4,66627),(329317,19,354482763246157951,1,4,99394),(329333,19,405506297645499983,1,4,66599),(329347,19,84892283830925449,1,4,41025),(329387,19,215083993192392785,1,4,34849),(329419,19,513286394498438641,1,3,1154),(329473,19,628283397118435099,1,3,2209),(329489,19,197741716784965739,1,4,34849),(329503,19,211109119142698885,1,4,99395),(329557,19,98166596696241583,1,4,67618),(329587,19,429546182376128185,1,3,2113),(329627,19,498951571633509761,1,3,1089),(329629,19,321571618997481751,1,4,100386),(329639,19,499125686139088493,1,3,1089),(329657,19,615436730915366003,1,3,2081),(329663,19,495516360890610341,1,3,1058),(329677,19,99511843592625031,1,4,100386),(329683,19,574686292840474009,1,3,1154),(329717,19,126204532413381071,1,4,132130),(329723,19,492902709247128161,1,3,3105),(329773,19,107368101366557287,1,4,99426),(329779,19,188606813506950265,1,4,36929),(329789,19,183634392630747959,1,4,66594),(329803,18,607433895290497393,1,3,1091),(329863,18,169699116960356557,1,4,100386),(329867,18,532569961101876401,1,3,1058),(329873,18,112997887370989547,1,4,99362),(329899,18,634322285790145105,1,3,4161),(329947,18,431132723705456065,1,3,1091),(329957,18,598325270890508543,1,3,1089),(329969,18,180735450684315083,1,4,99364),(329977,18,627802633346762419,1,3,1090),(329993,18,479011146867448067,1,3,1058),(329999,18,407040952984212533,1,3,1060)]
def pmScanW311033_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(330017,18,252465478490689979,1,4,66594),(330019,18,156467450562770089,1,4,66658),(330047,18,9752867936270885,1,4,33857),(330053,18,70542072704087519,1,4,66594),(330067,18,541418486280175897,1,3,1122),(330097,18,584683444241422411,1,3,2082),(330103,18,576420811541732221,1,3,1090),(330133,18,246997333057942255,1,4,34881),(330139,18,515557610316136321,1,3,1122),(330167,18,193619567306184893,1,4,33857),(330199,18,145322729441877853,1,4,34881),(330203,18,261771104781087425,1,3,2081),(330217,18,657726815037083491,1,3,2082),(330227,18,215162713104992057,1,4,34849),(330229,18,165598616385864655,1,4,70691),(330287,18,590324299755566549,1,3,1089),(330313,18,337423972333130563,1,3,3107),(330329,18,640525281057137555,1,3,1089),(330347,18,572401025501112593,1,3,1089),(330383,18,114427606187058101,1,4,38945),(330389,18,453295956536307695,1,3,5153),(330409,18,384330265867333411,1,3,1122),(330413,18,316058639163753191,1,3,1058),(330427,18,675537418808210977,1,3,1122),(330433,18,182132752456870363,1,3,1092),(330439,18,498160896412114957,1,3,1090),(330469,18,668759268537830143,1,3,2113),(330509,18,147456923829049799,1,4,66594),(330557,18,590190981621611063,1,3,1089),(330563,18,276144477963758153,1,3,1059),(330587,18,559096176459253313,1,3,2081),(330607,18,275983887370408981,1,3,2082),(330623,18,390065656098772325,1,3,2081),(330643,18,306913591548205657,1,3,2209),(330679,18,511453334983787197,1,3,3137),(330683,18,338156090496998177,1,3,1121),(330689,18,646201747803688667,1,3,4129),(330697,18,72697294500516547,1,4,66658),(330703,18,345435696746291701,1,3,1090),(330719,18,445959044667346757,1,3,1089),(330749,18,341370489254463479,1,3,1058),(330767,18,657954427768363829,1,3,1058),(330787,17,442226013485126569,1,3,3137),(330823,17,439119413530455949,1,3,2082),(330839,17,454200628734659549,1,3,2081),(330853,17,441139977378504319,1,3,1154),(330857,17,198643108031398883,1,4,33857),(330859,17,665974773726495505,1,3,1091),(330887,17,665551471113487565,1,3,1089),(330899,17,328787463419416409,1,3,2081),(330907,17,430050208582213249,1,3,1090),(330917,17,184247216030063039,1,4,40993),(330943,17,155482146912699301,1,4,35905),(330983,17,249821347816498349,1,3,1121),(330997,17,656662084293798607,1,3,2082)]
def pmScanW311033_22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(331013,17,311968685681864351,1,3,1089),(331027,17,455123749934290393,1,3,2082),(331043,17,374540149662410921,1,3,1089),(331063,17,69985798732024381,1,4,66626),(331099,17,436915358514133057,1,3,1090),(331127,17,410229624180944765,1,3,1089),(331147,17,585446099565364657,1,3,2082),(331153,17,522612833475520747,1,3,1122),(331159,17,573639398010062365,1,3,1091),(331183,17,597461984059014997,1,3,1154),(331207,17,430424148972390157,1,3,1122),(331217,17,560376121650686507,1,3,2081),(331249,17,651041696350596811,1,3,2145),(331259,17,92498510190358625,1,3,1089),(331277,17,7875792674001095,1,4,34849),(331307,17,17732655803273681,1,4,33857),(331319,17,188503769377605437,1,3,1089),(331333,17,610466368754874079,1,3,2177),(331337,17,97250215068329795,1,3,1059),(331349,17,496797764639039663,1,3,1061),(331369,17,508343430386118115,1,3,1091),(331399,17,550382868698236621,1,3,1122),(331489,17,222728333858666107,1,3,1090),(331519,17,395149274950971109,1,3,1122),(331523,17,109458400951265033,1,3,4129),(331537,17,1062400315854955,1,4,66628),(331543,17,240968259117790621,1,3,3137),(331547,17,99194756947121921,1,3,2081),(331553,17,673645174473813947,1,3,2081),(331579,17,50068302723713185,1,3,1091),(331589,17,429402054639690719,1,3,1313),(331603,17,23226377285588761,1,3,1090),(331609,17,573747586128907411,1,3,1122),(331613,17,114434566827186647,1,3,1058),(331663,17,92336630202338485,1,3,2083),(331693,17,400714396759208935,1,3,2113),(331697,17,397789834253059979,1,3,5153),(331739,17,226859816225683649,1,3,1121),(331753,17,623307969611099491,1,3,1090),(331769,17,152699372034234803,1,3,1089),(331777,17,556128814388816923,1,3,1090),(331819,17,90283774191117265,1,3,3107),(331883,16,566219437895441,1,4,33857),(331889,16,323666948864817995,1,3,1089),(331897,16,172182066631300147,1,3,2145),(331907,16,227072121037939337,1,3,1121),(331909,16,524328510111783967,1,3,1090),(331937,16,29671276050196283,1,4,66594),(331943,16,488105915695907693,1,3,3105),(331957,16,641408881857678223,1,3,2082),(331967,16,277930928324229029,1,3,5153),(331973,16,404420654376847199,1,3,1153),(331999,16,441610927678050373,1,3,1091)]
def pmScanW311033_23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(332009,16,16197544620982883,1,4,132131),(332069,16,210273043657892927,1,3,1058),(332099,16,559839519257430089,1,3,1153),(332117,16,376136050540500911,1,3,1058),(332147,16,242289441226408121,1,3,2081),(332159,16,531097698607405925,1,3,1089),(332183,16,235971924887505437,1,3,2081),(332203,16,635111851490441041,1,3,3137),(332219,16,111330056227803425,1,3,1059),(332273,16,28614334225433291,1,3,1058),(332287,16,549159467834197477,1,3,2145),(332303,16,215935290116968757,1,3,2081),(332309,16,355339342158229871,1,3,2081),(332317,16,276940327617683863,1,3,2082),(332393,16,588064208526467555,1,2,65),(332399,16,12136315121233685,1,3,6177),(332447,16,623153131516977413,1,3,2081),(332467,16,523114976321785081,1,3,2113),(332477,16,426299295254836151,1,3,1089),(332489,16,13305988405151171,1,3,1058),(332509,16,493560262212718423,1,3,2084),(332513,16,282757227008723579,1,3,1058),(332567,16,482190910410068381,1,3,2081),(332569,16,632903421365535571,1,2,162),(332573,16,256325905332731543,1,3,1059),(332617,16,658079725677760579,1,2,65),(332623,16,640752229494953845,1,2,35),(332687,16,480459553778249909,1,3,3105),(332699,16,692209683586263425,1,2,35),(332729,16,600130171680931955,1,2,65),(332743,16,684784978038422797,1,2,97),(332749,16,212298020270520199,1,3,1122),(332803,16,575667557986213897,1,2,97),(332873,16,496973731370640707,1,2,34),(332887,16,151245414423413725,1,3,1093),(332903,16,436271752947382829,1,2,33),(332933,16,393608429591486495,1,3,1059),(332947,16,639218512517412697,1,2,34),(332987,16,437111920981495841,1,3,2081),(332989,16,344864580988100023,1,3,2113),(332993,16,219675324384599003,1,3,1089)]
def pmScanW311033_24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(333023,16,521827385010394181,1,3,1058),(333029,16,258583416608943359,1,3,1153),(333049,16,524196086476038835,1,2,67),(333097,15,61725673957190563,1,3,2082),(333107,15,205697615468215673,1,3,1058),(333139,15,516319469288385817,1,3,5154),(333197,15,418384781353523783,1,3,2081),(333209,15,505983884516403155,1,3,3105),(333227,15,429471936563653457,1,3,2081),(333233,15,103647232674850187,1,3,2081),(333253,15,218351036475177055,1,3,1092),(333269,15,21215460255330863,1,3,1059),(333283,15,438829518699091561,1,3,3106),(333287,15,557083679124955565,1,2,35),(333323,15,32473908066116657,1,3,2081),(333337,15,178244485961245267,1,3,2082),(333349,15,416597181980550463,1,3,1093),(333367,15,588277145748373309,1,2,65),(333419,15,637357897204180241,1,2,34),(333427,15,51363106045671865,1,3,2113),(333433,15,412496842551063091,1,3,5185),(333449,15,56735365281469571,1,3,2081),(333457,15,40029740912399851,1,3,2113),(333479,15,684118163171426669,1,2,33),(333493,15,591382965326866831,1,2,34),(333497,15,381007119888711539,1,3,1089),(333503,15,99491568725134757,1,3,1121),(333517,15,377676528046988935,1,3,1093),(333533,15,441291190610568023,1,3,1060),(333539,15,118153064095791977,1,3,1058),(333563,15,663630199012033889,1,2,33),(333589,15,574248567253680751,1,2,98),(333623,15,329843865484315709,1,3,2081),(333647,15,476982694679036789,1,3,3105),(333673,15,593485040142674659,1,2,97),(333679,15,485467874455969813,1,2,65),(333713,15,651163569260927723,1,2,65),(333737,15,210532421445869603,1,3,2081),(333757,15,350095845929645239,1,3,4161),(333769,15,92462582688091843,1,3,1091),(333779,15,685971006846580121,1,2,34),(333787,15,483492515431569601,1,2,66),(333793,15,275977887415780219,1,3,2145),(333857,15,645516365079264443,1,2,34),(333923,15,466083366372294377,1,2,161),(333959,15,535783802266028237,1,2,65),(333973,15,139351378756388335,1,3,2113),(333989,15,259263399594694079,1,3,1058),(333997,15,29015548097050855,1,3,1091)]
def pmScanW311033_25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(334043,15,535158245193213377,1,2,34),(334049,15,228785183198111867,1,3,1058),(334057,15,101401433695496803,1,3,2082),(334093,15,437099564901400519,1,2,130),(334099,15,424590218059981273,1,2,36),(334127,15,26300308111708373,1,3,1058),(334133,15,688636526233123343,1,2,33),(334157,15,615532442026759943,1,2,34),(334177,15,346152770375596795,1,3,1094),(334183,15,520076773250726701,1,2,34),(334189,15,616947575158484647,1,2,66),(334199,15,531747069365963645,1,2,33),(334247,15,64347050594633837,1,3,1058),(334289,15,248900851368879659,1,2,33),(334297,15,74944411201501459,1,3,3106),(334319,15,555299621309205653,1,2,36),(334379,15,685545098786352593,1,2,65),(334387,15,309060442354239097,1,2,97),(334393,14,129981007922378995,1,3,1092),(334403,14,608047036240985417,1,2,34),(334423,14,567926912858989021,1,2,34),(334427,14,314955046270656833,1,3,1089),(334429,14,211973743836453079,1,3,2145),(334487,14,179053937823047453,1,3,2081),(334493,14,454207384800319511,1,2,34),(334507,14,402693909924084817,1,3,1122),(334513,14,292281259681316491,1,3,3106),(334547,14,127876018619804825,1,3,2081),(334549,14,234004290921427759,1,3,2082),(334603,14,362840372737953073,1,3,5155),(334619,14,153464840705149697,1,3,1058),(334637,14,335468875547136359,1,3,1058),(334667,14,159882907436433521,1,3,1058),(334693,14,648531518037156223,1,2,67),(334717,14,76830706928478583,1,3,2113),(334753,14,156093095178452539,1,3,2145),(334759,14,1884755892785773,1,3,1093),(334787,14,226788390903701705,1,3,1089),(334793,14,171083364880245443,1,3,3105),(334843,14,496383876404792929,1,2,34),(334877,14,49958096863388567,1,3,1121),(334889,14,604898783329222307,1,2,33),(334897,14,515346246103385611,1,2,66),(334963,14,617413121801263033,1,2,35),(334973,14,24308038070085239,1,3,1121),(334987,14,187559041975896241,1,3,2113)]
def pmScanW311033_26 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(335009,14,32206197316608827,1,3,1089),(335029,14,129683828779149199,1,3,2177),(335033,14,458643320816532851,1,2,33),(335047,14,364308038848903693,1,2,65),(335057,14,55195584102774059,1,3,1058),(335089,14,423505120977222091,1,2,129),(335107,14,191766274956530953,1,3,2113),(335113,14,310087340159352067,1,2,98),(335117,14,513284152403661767,1,2,34),(335123,14,461688290473197017,1,2,129),(335149,14,684812512013151079,1,2,97),(335173,14,681353125158029791,1,2,34),(335207,14,69828526732468013,1,3,1089),(335213,14,471806226594009767,1,2,33),(335249,14,158595270496123115,1,3,1089),(335299,14,682630759972942537,1,2,66),(335323,14,431962748516126401,1,2,34),(335347,14,529248256037516089,1,2,65),(335383,14,642837818544986269,1,2,34),(335417,14,524981376807038195,1,2,36),(335429,14,43544184463054559,1,3,1058),(335449,14,475390682152699795,1,2,65),(335453,14,559169406497541335,1,2,36),(335459,14,1997475250074857,1,3,5153),(335473,14,83855435238654283,1,3,3109),(335477,14,195379112991301199,1,3,1089),(335507,14,361448996912740697,1,2,34),(335519,14,140871376341853445,1,2,33),(335527,14,330938120202156397,1,2,162),(335557,14,469749819444886879,1,2,66),(335579,14,104954780018545601,1,3,2081),(335633,14,464110862763761771,1,2,33),(335653,14,546848339685018175,1,2,36),(335663,14,116639388217237205,1,3,1089),(335669,14,109354961271412751,1,3,1058),(335689,14,553325554355997763,1,2,35),(335719,14,11138123184052525,1,3,5185),(335729,14,199337523819759179,1,2,97),(335743,14,52403293048170853,1,3,1091),(335747,14,37793293740047753,1,3,1089),(335807,14,43457094949995173,1,3,2081),(335809,14,366475611388523227,1,2,65),(335843,14,495403941437321321,1,2,34),(335857,14,110091566929430731,1,3,1090),(335879,14,12346151577607757,1,3,1089),(335893,13,158570638784853871,1,3,1090),(335897,13,14727057857123411,1,3,1058),(335953,13,263613534594459307,1,3,2082),(335957,13,474289005343730351,1,2,34),(335999,13,611297574645861989,1,2,97)]
def pmScanW311033_27 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(336059,13,214514276860783649,1,3,1121),(336079,13,677476524285745909,1,2,98),(336103,13,428540966250573997,1,2,34),(336143,13,474538677128709173,1,2,35),(336157,13,260756278583006359,1,2,66),(336163,13,477115241319730345,1,2,65),(336199,13,609597378568978573,1,2,68),(336223,13,470823315288883909,1,2,98),(336227,13,107665638007536617,1,3,1121),(336247,13,622666235701054333,1,2,66),(336263,13,409930382362451405,1,2,35),(336307,13,337247341810651129,1,2,65),(336317,13,20062198591657655,1,3,1089),(336353,13,52181690607809915,1,3,1059),(336373,13,577475114449796047,1,2,129),(336397,13,263853455011747015,1,2,65),(336403,13,247470673119420121,1,2,66),(336419,13,582908010117470633,1,2,33),(336437,13,29440035565092623,1,3,1058),(336499,13,406403314458619321,1,2,34),(336503,13,346322193136717949,1,2,33),(336527,13,45146908182078389,1,3,1089),(336529,13,236828668048413163,1,2,65),(336563,13,497241209006302457,1,2,34),(336577,13,542389163827421659,1,2,65),(336587,13,240224125769712113,1,2,33),(336593,13,17305723863274283,1,3,1089),(336599,13,195479809355598941,1,2,33),(336613,13,395700270628635391,1,2,66),(336643,13,278382089675586313,1,2,67),(336649,13,167162271541836547,1,2,34),(336653,13,403376889721012679,1,2,33),(336667,13,180084675178765057,1,2,98),(336683,13,282197595473521361,1,2,34),(336689,13,380309688130611467,1,2,65),(336703,13,566281208243315749,1,2,193),(336727,13,335111920754525917,1,2,97),(336767,13,33230055880863077,1,3,1121),(336769,13,588062484092149147,1,2,66),(336773,13,53619902288442143,1,2,65),(336793,13,563040898544676307,1,2,194),(336803,13,596811459381159209,1,2,33),(336823,13,384526650948829885,1,2,65),(336829,13,669982227500228791,1,2,98),(336857,13,169547996168538899,1,2,65),(336863,13,300754130794708805,1,2,33),(336887,13,403655673171660797,1,2,34),(336899,13,692499598763024393,1,2,35),(336929,13,497911611016444091,1,2,33),(336977,13,654790762213276331,1,2,34),(336983,13,329868898074913757,1,2,34),(336989,13,57956426456947415,1,3,4129)]
def pmScanW311033_28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(337013,13,298308233292270671,1,2,33),(337039,13,142932802628111797,1,2,66),(337049,13,583426006614131411,1,2,33),(337069,13,422288473921647847,1,2,65),(337097,13,182363368807292867,1,2,33),(337153,13,690406818566501659,1,2,130),(337189,13,570678491830908991,1,2,97),(337213,13,84071294197804087,1,2,34),(337217,13,614070206802370139,1,2,33),(337223,13,243580573657496717,1,2,97),(337277,13,236362947235093367,1,2,161),(337279,13,226292504996253541,1,2,130),(337283,13,536763562341974921,1,2,65),(337313,13,480254016627683387,1,2,33),(337327,13,400832950925983573,1,2,65),(337339,13,86109304310652193,1,2,68),(337343,13,327564468954638501,1,2,33),(337349,13,651005972194621535,1,1,4),(337369,13,538134822573913363,1,2,67),(337397,13,84313201530212303,1,2,34),(337427,13,595191560278532825,1,2,33),(337453,13,101460978547482727,1,2,98),(337487,13,116631222566545013,1,2,34),(337489,13,550635332429218987,1,2,34),(337517,13,619406291762108327,1,2,129),(337529,13,50659152268395059,1,2,34),(337537,13,242760465764289691,1,2,66),(337543,13,6873209157859021,1,2,34),(337607,12,593701368415138829,1,2,65),(337609,12,177805848288012739,1,2,34),(337627,12,62807410296779713,1,3,1090),(337633,12,571803207885188731,1,2,66),(337669,12,168337985338495135,1,2,35),(337697,12,164134111655978939,1,2,34),(337759,12,538407249198620869,1,2,34),(337817,12,253447702108840403,1,2,34),(337837,12,429347413694139367,1,2,130),(337853,12,703117296936817847,1,2,33),(337859,12,41551421599665353,1,3,2081),(337867,12,308213655784758001,1,2,65),(337873,12,213966409476959275,1,2,67),(337903,12,150036552870199957,1,2,34),(337907,12,560678884896757049,1,2,34),(337949,12,527876621709184919,1,2,34),(337957,12,149189820089446207,1,2,34),(337969,12,324855388807397899,1,2,97),(337973,12,323325312368770319,1,2,33),(337999,12,296279663405854837,1,2,66)]
def pmScanW311033_29 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(338027,12,107249862378815249,1,2,33),(338119,12,192636514170834445,1,2,65),(338137,12,541212735442424851,1,2,34),(338153,12,287517752039307875,1,2,33),(338159,12,297370653591648149,1,2,193),(338167,12,565709440101071101,1,2,66),(338183,12,143448910688041805,1,2,65),(338197,12,64224482712067183,1,2,65),(338203,12,435032297459960065,1,2,67),(338207,12,411244328297036165,1,2,65),(338237,12,116719186357633079,1,2,65),(338263,12,104608800400041181,1,2,34),(338267,12,466715089551842369,1,2,65),(338279,12,250759836492733229,1,2,34),(338287,12,288023852488208917,1,2,98),(338293,12,386122081468403023,1,2,36),(338309,12,238217633211924767,1,2,65),(338323,12,142706166682910809,1,2,225),(338347,12,229998092808267601,1,2,34),(338369,12,359427279595381979,1,2,33),(338383,12,587475798537793525,1,2,67),(338389,12,189222519105377839,1,2,98),(338407,12,154974902609450413,1,2,66),(338413,12,356113367177358631,1,2,66),(338449,12,405845878492845931,1,2,97),(338473,12,586335243578975395,1,2,67),(338497,12,213141956906260315,1,2,67),(338543,12,75938692821178133,1,2,33),(338567,12,57981769953635021,1,2,34),(338573,12,35430913794399047,1,2,34),(338579,12,261178465425302873,1,2,33),(338609,12,218763561295220363,1,2,65),(338659,12,24711118260494185,1,2,72),(338669,12,321003883022543399,1,2,34),(338683,12,23951318538469729,1,2,98),(338687,12,37323265617392357,1,2,33),(338707,12,107792709605180377,1,2,194),(338747,12,9299875225427105,1,2,65),(338753,12,356195681348844635,1,2,36),(338777,12,683783231682295955,1,1,1),(338803,12,381362268740223673,1,2,68),(338839,12,346162795083090973,1,2,67),(338867,12,505963047549086201,1,2,34),(338893,12,325398049062932359,1,2,34),(338909,12,224957592495162455,1,2,33),(338959,12,11786133443386165,1,2,65),(338993,12,213809960848578059,1,2,34),(338999,12,220626387719980349,1,2,34)]
def pmScanW311033_30 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(339023,12,183443421222923381,1,2,65),(339049,12,289642574271071203,1,2,65),(339103,12,288410050040828677,1,2,34),(339107,12,114081122334288425,1,2,65),(339127,12,272537013865975741,1,2,66),(339139,12,157105276588312009,1,2,98),(339173,12,509889365915522303,1,2,33),(339187,12,56684291576776249,1,2,65),(339223,12,623657733059992477,1,1,1),(339239,12,246928654335490541,1,2,34),(339247,12,407389123371455701,1,2,34),(339257,12,391651680496429043,1,2,33),(339289,12,135705167607505555,1,2,67),(339307,12,483275653731393553,1,2,65),(339323,12,589149386977190369,1,1,2),(339373,12,394058615368833511,1,2,34),(339413,12,121687225609456175,1,2,33),(339433,12,531245574061785955,1,1,3),(339467,12,398041700588194865,1,2,35),(339517,12,201298675889967415,1,2,70),(339527,12,314295911744524685,1,2,65),(339539,11,405460723831765529,1,2,34),(339583,11,117445957234789477,1,2,34),(339589,11,469448222255362591,1,2,98),(339617,11,88443688585592123,1,2,33),(339637,11,404488704208494991,1,2,65),(339649,11,109335885720591835,1,2,36),(339653,11,217542242264137055,1,2,33),(339659,11,155610256398953969,1,2,97),(339673,11,430270765811102227,1,2,97),(339679,11,103502648854646341,1,2,34),(339707,11,412055224833002849,1,2,33),(339727,11,511775820495182389,1,2,34),(339749,11,569088651251104319,1,1,1),(339769,11,216845452166541811,1,2,97),(339799,11,669630596765498077,1,1,2),(339817,11,17606007158072035,1,2,35),(339827,11,139833291728273081,1,2,33),(339839,11,700174864518103397,1,1,1),(339863,11,3812903773151261,1,2,34),(339887,11,585427861349093717,1,1,1),(339943,11,180880235769836461,1,2,65),(339959,11,382094964202972157,1,2,33)]
def pmScanW311033_31 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(340007,11,196046595485106413,1,2,65),(340027,11,218607957870411169,1,2,65),(340037,11,99959182708818143,1,2,34),(340049,11,242666357738518187,1,2,33),(340057,11,424507828043981203,1,2,34),(340063,11,175319337287597509,1,2,97),(340073,11,193972564049704931,1,2,65),(340079,11,309118104399809813,1,2,65),(340127,11,229330915596918533,1,2,65),(340129,11,368634450897585979,1,2,34),(340169,11,190534217441295299,1,2,97),(340183,11,101280813371378269,1,2,130),(340237,11,641742872188303303,1,1,1),(340267,11,8916775931076817,1,2,129),(340283,11,159535317357900449,1,2,33),(340297,11,160295276883863107,1,2,98),(340337,11,527583123745415243,1,1,1),(340339,11,419929507850946745,1,2,65),(340387,11,439944328909826857,1,2,97),(340393,11,180418487023288867,1,2,130),(340409,11,63846132091582067,1,2,34),(340429,11,272874149715889543,1,2,67),(340447,11,643732077435608389,1,1,2),(340477,11,540540451177186807,1,1,2),(340519,11,407850372639304429,1,2,34),(340559,11,551760012486285941,1,1,1),(340573,11,142615854541340887,1,2,130),(340577,11,290093783605467131,1,2,34),(340583,11,414040054949482541,1,2,65),(340619,11,299844096797906609,1,2,97),(340633,11,585274711113394387,1,1,2),(340643,11,71522342720366633,1,2,36),(340657,11,587712644450907787,1,1,2),(340687,11,171985732462644469,1,2,66),(340693,11,66289709678435119,1,2,130),(340709,11,3027033094288127,1,2,65),(340723,11,240223605805272121,1,2,34),(340757,11,169330660633857647,1,2,34),(340777,11,182607289372246435,1,2,71),(340787,11,551887614563314553,1,1,1),(340793,11,565967408856294899,1,1,1),(340819,11,564963557649482521,1,1,2),(340849,11,135161253970995787,1,2,65),(340877,11,226414995354427463,1,2,34),(340889,11,682160248838151635,1,1,4),(340897,11,613998587105621563,1,1,1),(340903,11,123346846835999341,1,2,34),(340909,11,63808652065642471,1,2,97),(340913,11,280235546262305675,1,2,36),(340927,11,714851189741211301,1,1,2),(340933,11,407392795291033183,1,2,73),(340937,11,606198043561409219,1,1,1),(340939,11,448581361773528817,1,1,2),(340979,11,22558898056266041,1,2,34)]
def pmScanW311033_32 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(341017,11,205902099663091795,1,2,35),(341057,11,64249014309685595,1,2,35),(341059,11,652273845213478729,1,1,2),(341063,11,632488800321810317,1,1,1),(341087,11,412851601409558981,1,2,33),(341123,11,546265818920492681,1,1,1),(341179,11,474019503834210337,1,1,2),(341203,11,636007748283051673,1,1,1),(341219,11,168294208409995625,1,2,35),(341227,11,381466475416193425,1,1,1),(341233,11,413566104014959051,1,1,2),(341269,11,489036755218942063,1,1,4),(341273,11,72218290692279635,1,2,33),(341287,11,338050984334389741,1,2,65),(341303,11,152304406841950781,1,2,65),(341323,11,556010125052836465,1,1,1),(341333,11,688368704974293935,1,1,3),(341339,11,476151431833473089,1,1,1),(341347,11,361044757875511273,1,2,65),(341357,11,151929080475130535,1,2,33),(341423,11,203760274306395989,1,2,34),(341443,11,327357224668056265,1,1,3),(341459,11,495313441331794841,1,1,1),(341477,11,536557456496073215,1,1,4),(341507,11,346204532740221449,1,1,1),(341543,11,674778401500849901,1,1,1),(341557,11,242683409175114511,1,2,65),(341569,11,429713030093722459,1,1,2),(341597,11,465555809674331351,1,1,1),(341603,11,488121078174643433,1,1,3),(341617,11,303910825310435659,1,1,2),(341623,11,241728521291979901,1,2,65),(341647,11,407474579629262773,1,1,1),(341687,11,189170817514203581,1,2,34),(341729,11,299923359377243771,1,1,2),(341743,11,73463826577644949,1,2,34),(341749,11,43546871713426639,1,2,34),(341773,11,360448253566703047,1,1,2),(341777,11,430026953114032235,1,1,3),(341813,10,700933945211715599,1,1,1),(341827,10,148434224545156681,1,2,66),(341863,10,604491291286665517,1,1,2),(341879,10,266306619874636157,1,2,33),(341927,10,474297336183711341,1,2,34),(341947,10,230999838201245473,1,2,66),(341953,10,571535111860693723,1,1,1),(341959,10,2043567252341005,1,2,35),(341963,10,543290186753909489,1,1,1),(341983,10,495842202125615941,1,2,34)]
def pmScanW311033_33 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(342037,10,566775825655500655,1,1,3),(342047,10,579146579005680773,1,1,1),(342059,10,156648452484649937,1,2,34),(342073,10,542147197774958323,1,1,4),(342107,10,318065779642703681,1,2,34),(342143,10,442198123541724773,1,2,33),(342179,10,708333448500487721,1,1,2),(342187,10,441438916204218961,1,1,2),(342197,10,576537740424807311,1,1,1),(342233,10,249700549758837779,1,2,33),(342239,10,139180670681919557,1,2,65),(342257,10,302816033431209419,1,2,65),(342283,10,490554430780656433,1,1,4),(342299,10,386921956604805377,1,2,65),(342319,10,250073725172015317,1,2,65),(342337,10,670163533987643995,1,1,3),(342347,10,447467570835476081,1,1,1),(342359,10,543875326562761949,1,1,2),(342373,10,612705380803127167,1,1,1),(342379,10,660891664633969681,1,1,2),(342389,10,219786598917418319,1,2,97),(342449,10,200921894986783115,1,2,33),(342467,10,184985877066514121,1,2,33),(342527,10,461448192838604261,1,1,1),(342569,10,139135727639680163,1,2,65),(342593,10,225478206124353371,1,2,34),(342599,10,541449897432669581,1,1,1),(342607,10,39991486648009333,1,2,34),(342647,10,660125841301069949,1,1,1),(342653,10,248143176954965111,1,2,65),(342659,10,172689084717057161,1,2,33),(342673,10,387704805088152043,1,1,4),(342697,10,707779426298683171,1,1,2),(342733,10,616336566825169543,1,1,1),(342757,10,359517290241727231,1,2,66),(342799,10,182870487116977717,1,2,65),(342803,10,617916649311718361,1,1,1),(342863,10,99107723486551925,1,2,33),(342869,10,562006201585367471,1,1,1),(342899,10,136947491686685369,1,2,97),(342929,10,709249556252331755,1,1,3),(342949,10,298855953053428927,1,1,2),(342989,10,445983109461417863,1,1,5)]
def pmScanW311033_34 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(343019,10,581534431539942545,1,1,5),(343037,10,436962838913239031,1,1,2),(343073,10,492313236680765627,1,1,2),(343087,10,619524040457793493,1,1,2),(343153,10,40590357271598923,1,2,65),(343163,10,395449580717370593,1,1,1),(343177,10,69712650550579843,1,2,65),(343193,10,483064251172788947,1,1,1),(343199,10,25829585621379845,1,2,36),(343219,10,401031503596363513,1,1,1),(343237,10,583290228273484639,1,1,1),(343243,10,139974844988296177,1,2,130),(343289,10,300315701324671667,1,1,1),(343303,10,581806893900570445,1,1,4),(343307,10,709539547509112625,1,1,1),(343313,10,27497702576322155,1,2,65),(343327,10,617265740723981701,1,1,2),(343333,10,613344281041457215,1,1,8),(343373,10,600051250297846535,1,1,1),(343423,10,247414022120540005,1,2,35),(343433,10,131535318673696643,1,2,33),(343489,10,612366699892050139,1,1,2),(343517,10,332670579846921815,1,1,4),(343529,10,200279986870760291,1,2,33),(343543,10,105959011088550397,1,2,97),(343559,10,351328769315632205,1,1,4),(343579,10,571675161793681921,1,1,1),(343627,10,219640654289258353,1,1,1),(343639,10,242488604535737821,1,1,2),(343649,10,301146771370316795,1,1,1),(343667,10,619832175319753145,1,1,3),(343709,10,205324789491760151,1,2,33),(343727,10,192641527745465429,1,2,33),(343769,10,616726578661450259,1,1,1),(343787,10,161152755074708369,1,1,1),(343817,10,252474356506552067,1,1,2),(343823,10,570732963217119797,1,1,2),(343829,10,392147027048270447,1,1,1),(343913,10,23809051096748771,1,2,65),(343933,10,543509854592060791,1,1,2),(343943,10,246590627273483213,1,1,9),(343963,10,698312887117084033,1,1,3),(343997,10,73730113890495671,1,2,34)]
def pmScanW311033_35 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(344017,10,189802654223017003,1,1,2),(344039,10,313085748004817837,1,1,1),(344053,10,581436831452307919,1,1,2),(344083,10,678856413343429849,1,1,2),(344117,10,454000670871147791,1,1,1),(344153,10,77777406160114067,1,2,34),(344167,10,84394721798663725,1,2,69),(344173,10,196606859296516519,1,1,1),(344189,10,600866528963910263,1,1,1),(344207,10,276186140480096693,1,1,1),(344209,10,421117208902739947,1,1,2),(344213,10,529918173107195375,1,1,3),(344237,10,119234323145277671,1,2,34),(344243,10,603075473310997241,1,1,1),(344257,10,127508930786441179,1,1,2),(344263,10,461794641963591181,1,1,2),(344269,10,540527428096737415,1,1,1),(344273,10,523646313950964011,1,1,1),(344293,10,351345338279618815,1,1,3),(344327,10,716161107414037325,1,1,4),(344347,10,513493680023324929,1,1,2),(344353,10,277013944462813627,1,1,2),(344363,10,81021066494804177,1,2,34),(344417,10,399862182310347515,1,1,1),(344423,10,45552139407104813,1,2,33),(344453,9,30056476459923743,1,2,65),(344479,9,464258126045772805,1,1,3),(344483,9,567529328906933033,1,1,1),(344497,9,7141964474827147,1,2,34),(344543,9,434804881043965253,1,1,1),(344567,9,282722207960626685,1,2,36),(344587,9,701526185706663985,1,1,1),(344599,9,357566369004579997,1,1,1),(344629,9,495097381308673807,1,1,2),(344683,9,402230806636693777,1,1,2),(344719,9,165392157226267573,1,2,65),(344749,9,371597000848751335,1,1,3),(344753,9,569894349155370635,1,1,1),(344759,9,566926132233936317,1,1,2),(344797,9,239354963345936215,1,2,65),(344819,9,637292071357647929,1,1,1),(344843,9,545266352305394993,1,1,7),(344857,9,631860333283636051,1,1,2),(344873,9,498019931800818083,1,1,1),(344887,9,457454660306239549,1,1,2),(344893,9,324164599289725495,1,1,1),(344909,9,452265793020672263,1,1,1),(344917,9,225968447707099567,1,2,34),(344957,9,665908142132400503,1,1,1),(344959,9,577085230972079461,1,1,1),(344963,9,158994309643194761,1,2,65),(344969,9,525033909446952323,1,1,1),(344987,9,109916802797984129,1,2,65)]
def pmScanW311033_36 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(345019,9,521235512049935137,1,1,2),(345047,9,374108647304587613,1,1,1),(345067,9,360793839935278225,1,1,1),(345089,9,470554434822975515,1,1,1),(345109,9,720629632114985839,1,1,2),(345133,9,713919096538130023,1,1,1),(345139,9,715617907297050745,1,1,3),(345193,9,65103221241338851,1,2,66),(345229,9,499207467369315655,1,1,1),(345259,9,330196961798227537,1,1,1),(345263,9,700068801399745109,1,1,1),(345307,9,114198168069626305,1,2,65),(345329,9,139761653154038219,1,1,2),(345379,9,217492911285854377,1,2,34),(345413,9,234079698361602527,1,1,1),(345463,9,157019818548295549,1,1,2),(345473,9,183628813973997467,1,1,1),(345487,9,643931215849966261,1,1,2),(345517,9,93347627692253671,1,2,66),(345533,9,612910107886541495,1,1,5),(345547,9,602725979255482609,1,1,1),(345599,9,253340443860068837,1,1,1),(345607,9,199548503696675917,1,1,2),(345637,9,1920405205189951,1,2,65),(345643,9,708940343034536401,1,1,2),(345659,9,577300030405018529,1,1,1),(345673,9,630369953008967491,1,1,1),(345679,9,373323668129371765,1,1,6),(345707,9,505453214439572753,1,1,1),(345727,9,553712527399285861,1,1,1),(345733,9,331632609740413471,1,1,2),(345739,9,64731691389225649,1,2,34),(345749,9,382769498550664175,1,1,1),(345757,9,417059422518662167,1,1,2),(345769,9,690361442892340003,1,1,1),(345817,9,365491480162970131,1,1,2),(345823,9,106579096496246341,1,1,1),(345853,9,680611122340493047,1,1,1),(345869,9,271108086532076999,1,1,1),(345887,9,121118883366569861,1,1,1),(345889,9,443555301301749691,1,1,1),(345907,9,60675030442166137,1,2,97),(345923,9,340595876646880841,1,1,1),(345937,9,326040884680550827,1,1,2),(345953,9,406619312922353915,1,1,1),(345979,9,560546363117683681,1,1,2)]
def pmScanW311033_37 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(346013,9,248600519070040343,1,1,1),(346043,9,79319560557963041,1,2,33),(346079,9,161693698060501829,1,1,1),(346097,9,505751511906767051,1,1,1),(346117,9,524424762416668063,1,1,2),(346133,9,37606712737922927,1,2,97),(346139,9,222834004768691201,1,1,1),(346147,9,299068913806452649,1,1,2),(346169,9,645947971350470387,1,1,1),(346187,9,67734392503814513,1,2,65),(346217,9,44069447260008419,1,2,33),(346223,9,250199558200751381,1,1,1),(346259,9,224793551754978137,1,1,1),(346303,9,56640852821915557,1,1,2),(346309,9,200324023628635999,1,1,1),(346337,9,674727091482712187,1,1,1),(346349,9,176918556712497191,1,1,1),(346369,9,585359411059501339,1,1,1),(346373,9,271815915545217695,1,1,3),(346393,9,413450675180867923,1,1,3),(346397,9,707431057328794775,1,1,4),(346399,9,294686557175601541,1,1,1),(346429,9,435033099632910391,1,1,1),(346433,9,141197370928812635,1,1,1),(346439,9,683989890802559117,1,1,2),(346447,9,510121348292435317,1,1,2),(346453,9,557216664742825903,1,1,1),(346547,9,594548499937486841,1,1,1),(346553,9,671106626467663475,1,1,1),(346559,9,85012547658374309,1,1,1),(346589,9,265453308673161815,1,1,1),(346607,9,616041625714142357,1,1,2),(346639,9,682387525098441013,1,1,3),(346649,9,500008466186430035,1,1,1),(346657,9,177408578694575803,1,1,1),(346667,9,181065371093126609,1,1,1),(346699,9,11722614762199921,1,2,34),(346763,9,31788596817252017,1,1,1),(346793,9,152410452977446691,1,1,1),(346849,9,333141003214758523,1,1,3),(346867,9,392044273766886457,1,1,2),(346873,9,540948983104016563,1,1,3),(346877,9,31118158056348407,1,2,33),(346903,9,369443830761869725,1,1,1),(346933,9,441991409137878031,1,1,2),(346939,9,332425703976283297,1,1,2),(346943,9,268394662305848357,1,1,1)]
def pmScanW311033_38 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(347003,9,723485883249199073,1,1,1),(347057,9,671852164046025611,1,1,2),(347059,9,280543681934850553,1,1,4),(347063,9,246148690375754429,1,1,1),(347069,9,169585290628855991,1,1,1),(347099,9,656781862710523073,1,1,1),(347129,9,437095213271844275,1,1,1),(347143,9,686185210154097229,1,0,0),(347167,9,307090622674741381,1,1,2),(347177,9,70155580532453027,1,1,1),(347183,9,374693838788782037,1,1,1),(347197,9,150024676261414711,1,1,2),(347227,9,446323132880329537,1,1,2),(347233,9,547219999147497979,1,1,1),(347239,9,150097028525785645,1,1,3),(347287,9,454771333663756573,1,1,1),(347297,9,577497080170992443,1,1,1),(347317,9,252230267127551887,1,1,1),(347329,9,107680220571825115,1,1,1),(347359,9,614599204346653765,1,1,1),(347437,9,384957430336899943,1,1,2),(347443,9,699647561543097721,1,0,0),(347489,9,40376767082479355,1,1,1),(347513,9,101016176401601843,1,1,1),(347519,9,203687532988032869,1,1,1),(347533,9,5170658549183047,1,1,2),(347539,9,720948401007973465,1,1,3),(347563,9,410037070140922705,1,1,1),(347587,9,368678810809070281,1,1,2),(347609,8,309213292927466771,1,1,1),(347629,8,661738349891162407,1,1,1),(347707,8,577927176124173217,1,1,1),(347717,8,598834881806874335,1,1,3),(347729,8,317879204490890411,1,1,1),(347759,8,508577358590063381,1,1,1),(347773,8,60595280853155959,1,2,34),(347779,8,9142390498058377,1,2,34),(347813,8,359670558222201791,1,1,1),(347849,8,708732376374071747,1,1,1),(347899,8,503597020356089185,1,1,3),(347933,8,127620166492744343,1,1,1),(347959,8,128387523091221565,1,1,1),(347969,8,493483357745243,1,2,35),(347983,8,520094862219103093,1,1,1),(347987,8,535847807935348505,1,1,1),(347989,8,615742904770829743,1,1,3),(347993,8,306218788855221395,1,1,3)]
def pmScanW311033_39 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(348017,8,227416264111322699,1,1,1),(348043,8,129744839127277489,1,1,2),(348053,8,724851985460760815,1,1,1),(348077,8,648828268587598823,1,1,1),(348149,8,353550403501109711,1,1,1),(348163,8,471559344518536201,1,1,1),(348217,8,117637707256252147,1,1,1),(348239,8,208734138332500085,1,1,4),(348247,8,626302341476837341,1,1,2),(348253,8,172517579796219607,1,1,1),(348259,8,430852633325197033,1,1,3),(348269,8,235283896626391463,1,1,1),(348287,8,493046397378707045,1,1,1),(348323,8,255894236916844073,1,1,1),(348353,8,221341133256886235,1,1,3),(348367,8,429572011730848501,1,1,2),(348389,8,466133849139783935,1,1,1),(348407,8,307625862938595581,1,1,1),(348437,8,72451188780237935,1,1,3),(348443,8,732235242875375873,1,1,3),(348457,8,709286110071101347,1,1,2),(348463,8,292043589208477909,1,1,2),(348487,8,248766220956006541,1,1,1),(348527,8,431078732143374869,1,1,2),(348547,8,124252534431799177,1,1,1),(348553,8,717898950680865667,1,1,1),(348563,8,646067488483326041,1,1,1),(348583,8,252552646832885869,1,1,2),(348617,8,710170249495163075,1,1,1),(348637,8,25848015522099799,1,1,2),(348709,8,611405910966178111,1,1,1),(348739,8,75208949076983113,1,1,3),(348757,8,360465327411938479,1,1,2),(348779,8,721517989319094545,1,0,0),(348827,8,324691984775724161,1,1,1),(348833,8,363984325557530939,1,1,1),(348883,8,406747920878027929,1,1,1),(348889,8,473629423085004307,1,1,1),(348917,8,598718947743500495,1,1,1),(348919,8,494806637256473341,1,1,1),(348949,8,613000458441227887,1,1,1),(348989,8,690353536329384503,1,1,1)]
def pmScanW311033_40 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(349039,8,575132588471907349,1,1,1),(349043,8,132682771517225657,1,1,1),(349079,8,99964495892388893,1,1,1),(349093,8,683182994635351231,1,1,1),(349099,8,110547350880590161,1,1,2),(349109,8,208680798742086287,1,1,2),(349177,8,192951063153520051,1,1,2),(349183,8,80059092457504741,1,1,2),(349187,8,534644501215631369,1,1,1),(349199,8,255590893613003573,1,1,1),(349303,8,1509606855666301,1,1,2),(349313,8,348875820215874203,1,1,3),(349337,8,668814610498507475,1,1,4),(349369,8,673474121274365299,1,0,0),(349373,8,51799813593103799,1,1,2),(349379,8,319614603418523081,1,1,1),(349387,8,122529927394659313,1,1,2),(349397,8,71800518991963439,1,1,1),(349403,8,177919226689450433,1,1,1),(349409,8,669421908029969531,1,0,0),(349423,8,641591062923488149,1,0,0),(349477,8,133064902667634751,1,1,2),(349493,8,270340532624913935,1,1,1),(349499,8,367308880488543905,1,1,3),(349507,8,706553876730836041,1,0,0),(349519,8,10238052054841717,1,1,2),(349529,8,678932390174362259,1,0,0),(349579,8,333315647639817649,1,1,1),(349589,8,478543824362344175,1,1,1),(349603,8,357110233705119529,1,1,1),(349663,8,533928284733960517,1,1,2),(349667,8,474985326513215081,1,1,2),(349697,8,334663471289715227,1,1,1),(349709,8,531290191211714759,1,1,1),(349717,8,300292629116679535,1,1,3),(349729,8,546968945754813115,1,1,8),(349753,8,302305865439290611,1,1,2),(349759,8,279869092834437925,1,1,3),(349787,8,136957573392794945,1,1,1),(349793,8,149867797731380219,1,1,1),(349813,8,328266628447716943,1,1,3),(349829,8,43428938613180959,1,1,1),(349837,8,155623598386280263,1,1,2),(349849,8,276991254458047699,1,1,1),(349907,8,359362860270669977,1,1,2),(349913,8,109951818279705107,1,1,1),(349919,8,70017103194916421,1,1,1),(349927,8,9908583551493805,1,1,3),(349933,8,354670658944652839,1,1,2),(349939,8,4841937562906681,1,1,1),(349949,8,413369121418106615,1,1,3),(349963,8,523558847257223473,1,1,1),(349967,8,661749941769970229,1,0,0)]
def pmScanW311033_41 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(350003,8,335532599608113017,1,1,2),(350033,8,99831574287825323,1,1,1),(350039,8,153797454551272157,1,1,1),(350087,8,687169737604527053,1,0,0),(350089,8,695439667399666051,1,0,0),(350093,8,390713889283863623,1,1,1),(350107,8,99690830773478785,1,1,3),(350137,8,528879774226904179,1,1,1),(350159,8,198173352113055221,1,1,1),(350179,8,104677887806021737,1,1,1),(350213,8,381420773563583903,1,1,1),(350219,8,672763050715422257,1,0,0),(350237,8,247075476230967191,1,1,1),(350249,8,64973964466080419,1,1,2),(350257,8,530175810680058379,1,1,2),(350293,8,409167382650831535,1,1,1),(350347,8,362286576672548017,1,1,2),(350377,8,17518365819483427,1,1,1),(350423,8,32368938138114653,1,1,3),(350429,8,37816034010594647,1,1,1),(350437,8,572402423679828223,1,0,0),(350443,8,237551002577307025,1,1,3),(350447,8,222302707505545109,1,1,1),(350453,8,339401322014930639,1,1,1),(350459,8,290075355413559137,1,1,1),(350503,8,212540010271583725,1,1,1),(350549,8,60350477422260143,1,1,1),(350563,8,621213821686434793,1,0,0),(350587,8,2057736277650913,1,1,2),(350593,8,522761023965637531,1,1,1),(350629,8,612417102562013887,1,0,0),(350657,8,70425648374617307,1,1,1),(350663,8,346474348628753165,1,1,1),(350677,8,219931293960435247,1,1,2),(350699,8,734578313333467793,1,0,0),(350719,8,303564871666021861,1,1,2),(350737,8,312086728889714539,1,1,2),(350747,8,373727036511129089,1,1,1),(350767,8,515171500276264405,1,1,3),(350783,8,55598211133693733,1,1,1),(350789,8,233797779658760927,1,1,1),(350803,8,251267880264316441,1,1,1),(350809,8,496696196253283219,1,1,1),(350843,8,381838840533768929,1,1,2),(350887,8,104162999350953325,1,1,3),(350899,8,70847311270006009,1,1,2),(350947,8,532278494296254313,1,0,0),(350963,8,3733247331077177,1,1,1),(350989,8,59360475804809671,1,1,1)]
def pmScanW311033_42 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(351047,8,362156826445935245,1,1,1),(351053,8,543791717775470855,1,0,0),(351059,8,228127595042892569,1,1,1),(351077,8,96407064083054975,1,1,1),(351097,8,243288408973368115,1,1,5),(351133,8,205773057302127895,1,1,4),(351157,8,453849721567365775,1,1,3),(351179,8,511527237254860529,1,0,0),(351217,8,135462353303844043,1,1,2),(351223,8,358598414736357373,1,1,1),(351229,8,90503552814352375,1,1,5),(351257,8,154693952697188435,1,1,1),(351259,8,125191328804296705,1,1,5),(351269,8,470967271025759039,1,1,2),(351287,8,35353516162047293,1,1,1),(351293,8,491808869785143095,1,0,0),(351343,8,710876641287223573,1,0,0),(351347,8,585372902612500409,1,0,0),(351383,8,276051841509054749,1,1,1),(351397,8,183841105875540415,1,1,3),(351413,8,620928956833478543,1,0,0),(351437,8,410468914931772551,1,1,1),(351469,8,59287108380759079,1,1,1),(351479,7,65242306374065405,1,1,5),(351497,7,577310207987031299,1,1,1),(351503,7,252818250651494453,1,1,4),(351517,7,519954512880980119,1,1,2),(351529,7,268630313549181859,1,1,2),(351563,7,515177930188270193,1,1,1),(351587,7,600704112071409641,1,1,2),(351599,7,326078750558567957,1,1,1),(351643,7,691740265123945345,1,0,0),(351707,7,538376284688486081,1,1,1),(351727,7,321177510498984085,1,1,5),(351733,7,197378598218098639,1,1,2),(351749,7,482710310068485023,1,1,1),(351763,7,276374936338850521,1,1,2),(351773,7,330243025641643415,1,1,1),(351803,7,478064837044341665,1,1,3),(351829,7,720821503093665967,1,0,0),(351847,7,279187162692969517,1,1,1),(351859,7,668372950665804217,1,0,0),(351887,7,315501024104179637,1,1,1),(351913,7,303926880013710115,1,1,1),(351929,7,417419739473192819,1,1,2),(351959,7,324793660757123165,1,1,1)]
def pmScanW311033_43 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(352007,7,662081728832196941,1,0,0),(352043,7,39562201072885457,1,1,2),(352049,7,212059502391956747,1,1,1),(352057,7,273550980627063283,1,1,2),(352069,7,534329664115618783,1,1,3),(352097,7,682173267959175419,1,0,0),(352109,7,24787824598097063,1,1,3),(352123,7,456000592526486497,1,1,2),(352133,7,352768191175405343,1,1,6),(352193,7,143034436649644763,1,1,1),(352217,7,24017751286667027,1,1,1),(352229,7,457167671899671551,1,1,2),(352237,7,520814761253620519,1,1,2),(352249,7,559959861432002995,1,1,1),(352267,7,22508827885948465,1,1,3),(352273,7,181363883551335787,1,1,1),(352309,7,571157295038174479,1,1,2),(352327,7,704197986821847949,1,0,0),(352333,7,63104913970684423,1,1,3),(352349,7,173581993437832919,1,1,1),(352357,7,678616414242845311,1,0,0),(352369,7,7789537207208779,1,1,2),(352399,7,18919743593523637,1,1,2),(352403,7,189765239330839385,1,1,1),(352459,7,512666377789001713,1,1,1),(352483,7,93780655762554217,1,1,2),(352489,7,267518603832554083,1,1,5),(352523,7,652391685294562097,1,0,0),(352543,7,212120640517357957,1,1,1),(352579,7,721929370277130313,1,0,0),(352589,7,324725062188486407,1,1,1),(352607,7,199316134567998149,1,1,1),(352637,7,184824354086791031,1,1,2),(352739,7,425717409852181097,1,1,1),(352753,7,653679587468415691,1,0,0),(352757,7,629091469253360591,1,0,0),(352813,7,11428801506524263,1,1,3),(352817,7,195945046143132683,1,1,1),(352819,7,699041279020408441,1,0,0),(352837,7,580520457255394015,1,0,0),(352853,7,314274798787425455,1,1,1),(352867,7,109725295332614377,1,1,2),(352883,7,664252654383513017,1,0,0),(352909,7,532701506859782983,1,0,0),(352939,7,503320932659098705,1,0,0),(352949,7,309743204807853455,1,1,4),(352973,7,381013507998296711,1,1,2)]
def pmScanW311033_44 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(353047,7,668483940887675293,1,0,0),(353057,7,631355542236074939,1,0,0),(353069,7,670457519069399399,1,0,0),(353099,7,351678172718069873,1,1,1),(353117,7,96216337368661463,1,1,2),(353147,7,162917078177046497,1,1,1),(353149,7,95037862333186423,1,1,3),(353173,7,382586257632527599,1,1,2),(353237,7,153189724384155695,1,1,1),(353293,7,445183597824966343,1,1,7),(353317,7,518308332314614591,1,0,0),(353329,7,434764474028191243,1,1,1),(353359,7,223308930825161845,1,1,1),(353429,7,360023707644391919,1,1,1),(353443,7,360117791529708073,1,1,1),(353453,7,312896624437892327,1,1,1),(353489,7,730089941162548523,1,0,0),(353527,7,156034127531842813,1,1,2),(353567,7,509580348972242309,1,0,0),(353603,7,108877192753656905,1,1,1),(353629,7,459602632042678231,1,1,1),(353653,7,516264420968106319,1,0,0),(353657,7,161411163960675635,1,1,1),(353677,7,154786827071294023,1,1,1),(353687,7,70238317807787549,1,1,1),(353699,7,287694667546052393,1,1,1),(353737,7,33045215658259651,1,1,2),(353747,7,534331356126163865,1,0,0),(353777,7,254227161680930507,1,1,2),(353783,7,203915053717101053,1,1,1),(353797,7,97594229446083487,1,1,1),(353807,7,529907953107940661,1,0,0),(353813,7,716626597408064879,1,0,0),(353819,7,301664579238214145,1,1,1),(353833,7,306217406537920675,1,1,3),(353867,7,94569529523666801,1,1,1),(353897,7,711594423477183971,1,0,0),(353917,7,632392515678083191,1,0,0),(353929,7,545580289365779587,1,0,0),(353939,7,57658025456372057,1,1,2)]
def pmScanW311033_45 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(354007,7,100883813604413533,1,1,2),(354023,7,700430105296959149,1,0,0),(354037,7,230805441087462607,1,1,1),(354043,7,310858497423279457,1,1,1),(354073,7,742830420807960403,1,0,0),(354097,7,566584560338959627,1,0,0),(354139,7,280323104715897409,1,1,1),(354143,7,691214560732164293,1,0,0),(354149,7,655924026354109823,1,0,0),(354163,7,95148503790438073,1,1,1),(354169,7,567562268721919795,1,0,0),(354209,7,676896389074893371,1,0,0),(354247,7,221391748064037133,1,1,2),(354253,7,410141429488434055,1,0,0),(354259,7,91659577060144537,1,1,2),(354307,7,551460812523160585,1,0,0),(354317,7,597864848940733127,1,0,0),(354323,7,744475404066528473,1,0,0),(354329,7,78020235303976019,1,1,2),(354337,7,670505981767634107,1,0,0),(354353,7,129774045773185547,1,1,2),(354373,7,303987668726692063,1,1,6),(354377,7,294664851068627267,1,1,1),(354443,7,524063921653929137,1,0,0),(354463,7,243055170005944069,1,1,2),(354469,7,135305660661904831,1,1,2),(354479,7,244691678717779541,1,1,2),(354533,7,85907785396957439,1,1,1),(354539,7,545237506458707345,1,0,0),(354553,7,395141712589194931,1,1,2),(354587,7,200134272533631233,1,1,2),(354619,7,30440687711460001,1,1,2),(354643,7,415769911005483289,1,1,2),(354647,7,672722489067009245,1,0,0),(354667,7,4342040197293073,1,1,2),(354689,7,318774711020845979,1,1,1),(354703,7,543363975774801589,1,0,0),(354727,7,439806003106486381,1,1,2),(354737,7,580497813113112971,1,0,0),(354743,7,269130108137738429,1,1,2),(354763,7,394487825551635697,1,1,1),(354779,7,1820849432183489,1,1,1),(354799,7,438885004480025749,1,0,0),(354829,7,424596803444604103,1,1,3),(354833,7,573220512871438187,1,0,0),(354839,7,725942426501444765,1,0,0),(354847,7,554248862771283589,1,0,0),(354869,7,111394888405198607,1,1,2),(354877,7,554680847145454903,1,0,0),(354883,7,598916782957147465,1,0,0),(354953,7,406188556738369667,1,0,0),(354973,7,126665705278269463,1,1,3),(354983,7,342617383881594221,1,1,1),(354997,7,493851459599814031,1,0,0)]
def pmScanW311033_46 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(355007,7,535591878999040421,1,0,0),(355009,7,233484037491444187,1,1,1),(355037,7,491973441507047255,1,0,0),(355039,7,745697737176443461,1,0,0),(355049,7,112272872733148259,1,1,1),(355057,7,719107471304294347,1,0,0),(355063,7,18264843205391101,1,1,1),(355073,7,498233078190609179,1,0,0),(355087,7,699380326533787189,1,0,0),(355093,7,139991896338818671,1,1,1),(355099,7,587033333796852481,1,0,0),(355109,7,525568751308133951,1,0,0),(355193,7,572673081247755059,1,0,0),(355297,7,146293665556293499,1,1,2),(355339,7,414914808255803953,1,1,1),(355343,7,431293447313025845,1,0,0),(355379,7,531722897261664377,1,0,0),(355417,7,526436532419276179,1,0,0),(355427,7,89776964432091881,1,1,1),(355457,7,57988548538280603,1,1,1),(355463,7,329999023522481357,1,1,1),(355483,7,275967272232873601,1,1,2),(355499,7,341236779271560785,1,1,1),(355507,7,380999590423246585,1,0,0),(355513,7,174130317478710643,1,1,3),(355519,7,669157903441064869,1,0,0),(355529,7,51757209439070147,1,1,1),(355549,7,352215699132408151,1,1,1),(355609,7,159650006871246163,1,1,3),(355633,7,46539903450749707,1,1,2),(355669,7,121591220209324975,1,1,3),(355679,7,95747565127429829,1,1,1),(355697,7,355077376637963339,1,1,1),(355717,7,417283776876741919,1,0,0),(355723,7,569569975367703985,1,0,0),(355753,7,243660184122166819,1,1,1),(355763,7,257416406294055929,1,1,2),(355777,7,191789270509484251,1,1,2),(355799,7,508657567413629789,1,0,0),(355819,7,463244485617256081,1,0,0),(355847,7,474599853341752397,1,0,0),(355913,7,597039484538758979,1,0,0),(355933,7,588402819082161367,1,0,0),(355939,7,607940770035473641,1,0,0),(355967,7,147290211845710949,1,1,1),(355969,7,525831401965614235,1,0,0)]
def pmScanW311033_47 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(356023,7,262898518461174205,1,1,1),(356039,7,707173071034264589,1,0,0),(356093,7,82200581317164791,1,1,1),(356113,7,705024031634468971,1,0,0),(356123,7,620637365247997697,1,0,0),(356129,7,4487732353617851,1,1,1),(356137,7,115377678178258339,1,1,2),(356143,7,569176367211073237,1,0,0),(356173,7,371818172751672583,1,1,4),(356197,7,739106538396001663,1,0,0),(356219,7,186205892789529569,1,1,1),(356243,7,242829818362664537,1,1,1),(356263,7,175036111514316397,1,1,2),(356299,7,180539012641295089,1,1,2),(356327,6,724738843945089965,1,0,0),(356333,6,500365434943011623,1,1,3),(356387,6,626098322156791721,1,0,0),(356443,6,139667348671665985,1,1,3),(356449,6,27028053008469499,1,1,2),(356453,6,321012799772082815,1,1,3),(356467,6,145850028517678009,1,1,2),(356479,6,149366507002906213,1,1,1),(356509,6,320291511406482967,1,1,2),(356549,6,430531059745159007,1,1,1),(356563,6,428977996360258201,1,0,0),(356579,6,377770429030823273,1,1,1),(356647,6,667641175419577837,1,0,0),(356663,6,292144994212146749,1,1,1),(356737,6,164617035847148443,1,1,1),(356803,6,496891048506611401,1,1,2),(356869,6,300333719980986271,1,1,1),(356887,6,540805929480643741,1,0,0),(356893,6,561266190726336919,1,0,0),(356927,6,637511319077064485,1,0,0),(356929,6,311124611059842907,1,1,1),(356933,6,718844128570321631,1,0,0),(356947,6,359445574255148569,1,1,1),(356969,6,56732836128776675,1,1,1),(356989,6,706689779649655927,1,0,0),(356999,6,338388322825521869,1,1,2)]
def pmScanW311033_48 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(357047,6,137039307952620989,1,1,1),(357073,6,416061515659273003,1,1,3),(357079,6,270872311521184861,1,1,2),(357083,6,520239997325711297,1,0,0),(357103,6,637254748186685845,1,0,0),(357107,6,638479455613875257,1,0,0),(357109,6,299734608939858127,1,1,1),(357139,6,453047837386396633,1,0,0),(357179,6,70715029960946849,1,1,2),(357229,6,151247224848318631,1,1,1),(357263,6,182599720235112629,1,1,1),(357283,6,94044491781066025,1,1,3),(357293,6,110160001129482215,1,1,1),(357319,6,59476713361040653,1,1,1),(357349,6,584488404786900991,1,0,0),(357353,6,456206959348375907,1,0,0),(357359,6,690492200802209429,1,0,0),(357377,6,501397964299083803,1,0,0),(357389,6,164538843615866567,1,1,2),(357437,6,746830399970643767,1,0,0),(357473,6,216367137689133563,1,1,3),(357503,6,127961581205733989,1,1,2),(357509,6,490691119913844767,1,0,0),(357517,6,564444301802478919,1,0,0),(357559,6,298034858564022205,1,1,3),(357563,6,108646153098457121,1,1,1),(357583,6,353014680797212405,1,1,3),(357587,6,515513217804986009,1,0,0),(357593,6,672674636308320275,1,0,0),(357613,6,661837227527191591,1,0,0),(357619,6,632440596479127097,1,0,0),(357649,6,677080363937369707,1,0,0),(357653,6,141320851385059439,1,1,1),(357667,6,642226395732418729,1,0,0),(357677,6,435375053501477735,1,0,0),(357683,6,679899178800153977,1,0,0),(357689,6,220889842783113203,1,1,1),(357703,6,568201097468830861,1,0,0),(357727,6,393478524021305029,1,0,0),(357733,6,592607776011535231,1,0,0),(357737,6,621003472021364963,1,0,0),(357739,6,534542581263061009,1,0,0),(357767,6,474083453298825677,1,0,0),(357779,6,304164974172607577,1,1,1),(357787,6,449503782987373441,1,0,0),(357793,6,116549104946266171,1,1,2),(357809,6,264185449855042955,1,1,1),(357817,6,173363857907108467,1,1,2),(357823,6,47306396172900517,1,1,1),(357829,6,187227651099306079,1,1,1),(357839,6,656092090556031989,1,0,0),(357859,6,493274807006938729,1,0,0),(357913,6,452757611619926611,1,0,0),(357977,6,680993080294072211,1,0,0),(357983,6,340734831068861381,1,1,1),(357989,6,182675352957509759,1,1,1),(357997,6,628684160983762855,1,0,0)]
def pmScanW311033_49 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(358069,6,331073925723670927,1,1,2),(358073,6,92428361721552755,1,1,1),(358103,6,103984016828260445,1,1,5),(358109,6,322755775842087767,1,0,0),(358153,6,636872072292982531,1,0,0),(358157,6,528064243740374471,1,0,0),(358159,6,589402088504107573,1,0,0),(358213,6,143806767955839967,1,1,2),(358223,6,86710091738342261,1,1,1),(358229,6,619861931869160879,1,0,0),(358243,6,230927179583463913,1,1,3),(358273,6,573911263353438619,1,0,0),(358277,6,134329802527938335,1,1,1),(358279,6,529541386691881933,1,0,0),(358297,6,483611519102063059,1,0,0),(358313,6,566015080868708387,1,0,0),(358327,6,359260756480868029,1,0,0),(358349,6,542704675043736455,1,0,0),(358417,6,485379524929101163,1,0,0),(358427,6,672132200772576257,1,0,0),(358447,6,400835611469056981,1,0,0),(358459,6,73844323059807649,1,1,2),(358483,6,32921753394029593,1,1,1),(358487,6,92926224641769437,1,1,1),(358573,6,406897274468681959,1,0,0),(358607,6,162158644090489589,1,1,1),(358613,6,109791352356215087,1,1,1),(358637,6,546419396963459111,1,0,0),(358669,6,666654204860047303,1,0,0),(358697,6,342328872535113635,1,0,0),(358703,6,256617956710639829,1,1,1),(358727,6,62744953772091533,1,1,1),(358733,6,539961844743071495,1,0,0),(358747,6,142139621974916161,1,1,2),(358769,6,364793847495673931,1,0,0),(358783,6,282529472099515237,1,0,0),(358829,6,123081453798815207,1,1,1),(358847,6,744736942529524901,1,0,0),(358859,6,101835827301219569,1,1,1),(358867,6,525541777024378777,1,0,0),(358879,6,422861726934009157,1,0,0),(358903,6,678564301022705149,1,0,0),(358907,6,513285784104537185,1,0,0),(358909,6,189960978800147959,1,1,2),(358973,6,598420893690314039,1,0,0),(358979,6,212716557470094665,1,1,1),(358987,6,399319296019037041,1,0,0),(358993,6,380641973120198827,1,0,0),(358999,6,642921070956360157,1,0,0)]
def pmScanW311033_50 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(359027,6,154449114875633081,1,1,1),(359063,6,435709065987659549,1,0,0),(359069,6,358192408819820567,1,0,0),(359137,6,33749416733708923,1,1,2),(359147,6,558537786502510481,1,0,0),(359153,6,357331920197570507,1,0,0),(359167,6,347269440370844389,1,1,2),(359207,6,218529165407010797,1,1,1),(359209,6,652652707631311267,1,0,0),(359243,6,170556717506058353,1,1,1),(359263,6,650108653518335173,1,0,0),(359267,6,497615929123737065,1,0,0),(359279,6,31936564221756437,1,1,2),(359299,6,746742469256685961,1,0,0),(359323,6,241204846973970817,1,1,2),(359327,6,630964233093582341,1,0,0),(359357,6,392145701610248375,1,0,0),(359377,6,359319306472919083,1,0,0),(359389,6,531598409385407575,1,0,0),(359407,6,78487454843987605,1,1,3),(359417,6,732319785932445107,1,0,0),(359449,6,500641203460235347,1,0,0),(359477,6,76609865698066703,1,1,2),(359483,6,729331984327356833,1,0,0),(359509,6,117814284527187631,1,1,2),(359539,6,746101709771378617,1,0,0),(359587,6,641630124056525353,1,0,0),(359599,6,253950716165939797,1,0,0),(359657,6,520831123263888995,1,0,0),(359663,6,532972489730372501,1,0,0),(359713,6,112382982638523835,1,1,3),(359719,6,1906536231764461,1,1,1),(359747,6,174309135470138441,1,1,1),(359753,6,68719377040155203,1,1,1),(359767,6,341149537030947037,1,0,0),(359783,6,189471093792939821,1,1,1),(359837,6,329792473002778391,1,0,0),(359869,6,525110248374063799,1,0,0),(359897,6,89202281783528723,1,1,1),(359929,6,582424121516703667,1,0,0),(359987,6,49002248036293241,1,1,2)]
def pmScanW311033_51 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(360007,6,172687725747542413,1,1,2),(360023,6,249868273844858333,1,0,0),(360037,6,329697781628024959,1,0,0),(360049,6,72890567039164747,1,1,1),(360089,6,246117685595628755,1,1,1),(360163,6,739377546884584297,1,0,0),(360167,6,500347579411674797,1,0,0),(360169,6,237967926045313123,1,0,0),(360187,6,262012252981898593,1,0,0),(360197,6,500148825013151903,1,0,0),(360223,6,632999732631082885,1,0,0),(360229,6,41318955556358719,1,1,2),(360257,6,628282218852622427,1,0,0),(360287,6,45834211788589253,1,1,2),(360289,6,159266905001621755,1,1,4),(360293,6,152208642116736383,1,1,3),(360317,6,467058071751892343,1,0,0),(360323,6,652579410507533705,1,0,0),(360337,6,461347643205788395,1,0,0),(360407,6,178376950193333597,1,1,1),(360439,6,560749669994988541,1,0,0),(360457,6,194657098746305539,1,1,1),(360497,6,703140363716540939,1,0,0),(360509,6,10713612672981815,1,1,1),(360589,6,332959813685770567,1,0,0),(360593,6,278844159392688107,1,0,0),(360637,6,245985905914595767,1,1,1),(360649,6,142302064130714563,1,1,1),(360653,6,357270949004988551,1,0,0),(360749,6,392446195687743335,1,0,0),(360769,6,279342223518558811,1,0,0),(360779,6,460114647375122033,1,0,0),(360803,6,465944850959180777,1,0,0),(360817,6,476503517690294347,1,0,0),(360827,6,698071907292145121,1,0,0),(360853,6,293709114137795311,1,0,0),(360863,6,387667062706504709,1,0,0),(360869,6,132008089422531263,1,1,1),(360947,6,347952570158665529,1,0,0),(360953,6,47713305546732467,1,1,1),(360959,6,141309311896016357,1,1,1),(360979,6,299865889270236889,1,0,0),(360989,6,706014687803277719,1,0,0)]
def pmScanW311033_52 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(361003,6,219118446141679057,1,0,0),(361013,6,359246149244018447,1,0,0),(361069,6,725188647689708455,1,0,0),(361093,6,319361500724110879,1,0,0),(361183,6,254692101276017221,1,0,0),(361213,6,98546638304039671,1,1,2),(361217,6,115196972180966171,1,1,1),(361219,6,143643787362224905,1,1,4),(361223,6,49169839950433613,1,1,1),(361237,6,536281359832645231,1,0,0),(361279,6,744972597585245221,1,0,0),(361337,6,224070094664721203,1,0,0),(361349,6,299707148866515743,1,0,0),(361357,6,359642155570651207,1,0,0),(361363,6,103640799800150617,1,1,2),(361373,6,515644735197277463,1,0,0),(361409,6,610698759806494427,1,0,0),(361433,6,200015132710218515,1,1,1),(361447,6,573745478060771245,1,0,0),(361463,6,259332072219607037,1,0,0),(361469,6,675374421440614391,1,0,0),(361499,6,455254632230010881,1,0,0),(361507,6,615517673710246825,1,0,0),(361549,6,606364492147471879,1,0,0),(361577,6,605819181309967331,1,0,0),(361637,6,313543151008047551,1,0,0),(361643,6,348490769997438545,1,0,0),(361679,6,106570553147918069,1,1,1),(361687,6,217782767228755549,1,1,2),(361723,6,30095724206347105,1,1,3),(361727,6,355294143324482789,1,0,0),(361763,6,81414342336686249,1,1,1),(361769,6,255428484976728995,1,0,0),(361793,6,276076985938869851,1,0,0),(361799,6,344311408449471629,1,0,0),(361807,6,239741084299499893,1,0,0),(361843,6,282411448456266937,1,0,0),(361877,6,290122938193891055,1,0,0),(361903,6,216199489016602453,1,0,0),(361909,6,235607150143130767,1,0,0),(361919,6,292737572667521189,1,0,0),(361927,6,98465794578239245,1,1,3),(361967,6,322238187123536021,1,0,0),(361973,6,5946420921102287,1,1,1),(361979,6,87069079734347873,1,1,1),(361993,6,290236160342596099,1,0,0)]
def pmScanW311033_53 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(362003,6,633779118565100249,1,0,0),(362053,6,747532454406999775,1,0,0),(362059,6,642765393023385457,1,0,0),(362093,6,45555951041886119,1,1,1),(362099,6,192305846904345017,1,0,0),(362107,6,365928672652467937,1,0,0),(362137,6,29318061676317907,1,1,2),(362143,6,546046877681198341,1,0,0),(362147,6,177379636207684649,1,0,0),(362177,6,462466924834837979,1,0,0),(362203,6,88113815426538433,1,1,4),(362213,6,26464754397828863,1,1,3),(362233,6,118632267893169331,1,1,2),(362303,6,402409530284124197,1,0,0),(362309,6,115002588947962847,1,1,2),(362333,6,510038662351770071,1,0,0),(362339,6,630269504314321385,1,0,0),(362347,6,466175279251827217,1,0,0),(362353,6,746411821077270091,1,0,0),(362357,6,676367787054261071,1,0,0),(362393,6,758821788086624723,1,0,0),(362407,6,570268000910083693,1,0,0),(362429,6,571620086552831159,1,0,0),(362443,6,93363831357301489,1,1,2),(362449,6,493503337323629611,1,0,0),(362459,6,117816957122990273,1,1,1),(362473,6,214114414001759587,1,0,0),(362569,6,357780769597294915,1,0,0),(362599,5,361376201939613229,1,0,0),(362633,5,605277631471505027,1,0,0),(362693,5,16950168686436191,1,1,2),(362707,5,207514649063862937,1,1,2),(362717,5,101308835153640791,1,1,1),(362723,5,322889018363917673,1,1,3),(362743,5,535228939607206141,1,0,0),(362753,5,681865992329980187,1,0,0),(362759,5,214088882864327501,1,1,1),(362863,5,45772263029000725,1,1,3),(362903,5,205417279963716125,1,1,4),(362927,5,486106783049360213,1,0,0),(362953,5,292433431703578819,1,0,0),(362969,5,215791450151921939,1,1,2),(362977,5,90559602716065147,1,1,1),(362983,5,182118093847180717,1,1,2),(362987,5,148005386531472017,1,1,2)]
def pmScanW311033_54 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(363017,5,464663794418101763,1,0,0),(363019,5,144346623089762353,1,1,3),(363037,5,656778021708671383,1,0,0),(363043,5,248913657561860521,1,0,0),(363047,5,43163319287599853,1,1,2),(363059,5,379437607043616377,1,0,0),(363067,5,525554109125302177,1,0,0),(363149,5,281921860216093511,1,1,2),(363157,5,600700142169796591,1,0,0),(363173,5,606842553562021823,1,0,0),(363179,5,460680481987730513,1,0,0),(363199,5,761612107830024613,1,0,0),(363257,5,333793453961146547,1,0,0),(363269,5,413074813393814687,1,0,0),(363277,5,11356946239969735,1,1,1),(363313,5,243031201999188235,1,0,0),(363317,5,126782614411596815,1,1,1),(363359,5,563927351077960901,1,0,0),(363367,5,154336672483452205,1,1,4),(363373,5,224463812080769191,1,0,0),(363379,5,226096955136479929,1,1,1),(363397,5,130544060567378719,1,1,1),(363403,5,430223253935313841,1,0,0),(363437,5,547000420597346279,1,0,0),(363439,5,304879402295180629,1,0,0),(363463,5,468597003286762765,1,0,0),(363523,5,276692301058809865,1,0,0),(363529,5,526853199159851011,1,0,0),(363533,5,125812731397748423,1,1,1),(363557,5,89623514984788799,1,1,1),(363569,5,565129863044396555,1,0,0),(363577,5,314626895156499187,1,0,0),(363589,5,210653438488255711,1,0,0),(363619,5,243353313587000041,1,0,0),(363659,5,636444008537901233,1,0,0),(363677,5,511859098852397591,1,0,0),(363683,5,378324041199481385,1,0,0),(363719,5,364535472383707661,1,0,0),(363757,5,340909248099165223,1,0,0),(363767,5,616693866029040893,1,0,0),(363773,5,489955931184723191,1,0,0),(363799,5,379548840081126301,1,0,0),(363809,5,733001484083832251,1,0,0),(363829,5,471370281020435983,1,0,0),(363887,5,438603053089895957,1,0,0),(363947,5,155888996013443921,1,1,2),(363949,5,504726823343905255,1,0,0),(363967,5,120671923900917925,1,1,1),(363977,5,205203031088479427,1,1,2),(363989,5,314785031143451183,1,0,0)]
def pmScanW311033_55 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(364027,5,17181323122845793,1,1,1),(364069,5,355709273980357951,1,0,0),(364073,5,89100607952828579,1,1,1),(364079,5,159350401996196309,1,1,1),(364103,5,307562327843811725,1,0,0),(364129,5,501039190892848123,1,0,0),(364187,5,581848447935690881,1,0,0),(364193,5,699040410710334779,1,0,0),(364213,5,375818231023550863,1,0,0),(364223,5,20838055011964325,1,1,1),(364289,5,306725088718669595,1,0,0),(364313,5,69781393202065235,1,1,1),(364333,5,405117034419320167,1,0,0),(364349,5,434883540165328439,1,0,0),(364373,5,405226233170623919,1,0,0),(364417,5,685504140820511131,1,0,0),(364423,5,255441405220535245,1,1,3),(364433,5,257234946778297067,1,0,0),(364447,5,632395035854451205,1,0,0),(364459,5,355512154360182097,1,0,0),(364499,5,157875467572520345,1,1,1),(364513,5,139662081833507707,1,1,2),(364523,5,128699305983275153,1,1,1),(364537,5,543755400038570419,1,0,0),(364543,5,492511098531644389,1,0,0),(364583,5,144242897534265581,1,1,1),(364607,5,516855801772852517,1,0,0),(364627,5,612072918053342233,1,0,0),(364643,5,173720031713767145,1,1,1),(364657,5,209155231989054283,1,1,1),(364669,5,243741801406888567,1,0,0),(364699,5,471053261668721281,1,0,0),(364717,5,526149824177373415,1,0,0),(364739,5,297681735892701641,1,0,0),(364753,5,581579449613809963,1,0,0),(364759,5,660918962288587357,1,0,0),(364829,5,92939513584657559,1,1,2),(364853,5,568139986766660111,1,0,0),(364873,5,95455939580905027,1,1,2),(364879,5,489643112902260085,1,0,0),(364909,5,501967768024250023,1,0,0),(364919,5,658689302629651325,1,0,0),(364937,5,402519840105597827,1,0,0),(364943,5,583015465380544181,1,0,0),(364979,5,519508329343789049,1,0,0),(364993,5,436511421291572443,1,0,0),(364997,5,406833669568607327,1,0,0)]
def pmScanW311033_56 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(365003,5,619119564729631985,1,0,0),(365017,5,477197761242190099,1,0,0),(365039,5,264690693756017813,1,0,0),(365063,5,675069383869728845,1,0,0),(365069,5,187216277447357639,1,1,2),(365089,5,11213360057015995,1,1,3),(365119,5,554195213395492645,1,0,0),(365129,5,155532105503537987,1,1,1),(365137,5,164159696745865387,1,1,2),(365147,5,277508718153015617,1,0,0),(365159,5,338919968390967341,1,0,0),(365173,5,553510997174346319,1,0,0),(365179,5,625043509786131169,1,0,0),(365213,5,542927402406617111,1,0,0),(365249,5,283471619249115611,1,0,0),(365257,5,27221849761220035,1,1,4),(365293,5,301903502666547751,1,0,0),(365297,5,509195517864576971,1,0,0),(365327,5,246324267679157813,1,0,0),(365333,5,739456945496768111,1,0,0),(365357,5,76426656661924199,1,1,1),(365369,5,91749808073885171,1,1,2),(365377,5,403942988545360987,1,0,0),(365419,5,549591338713900561,1,0,0),(365423,5,149422590382343189,1,1,2),(365467,5,187138100516960641,1,0,0),(365473,5,20650976407557691,1,1,2),(365479,5,350296575550032493,1,0,0),(365489,5,64261741234248587,1,1,1),(365507,5,655079240989786313,1,0,0),(365509,5,349625707717463647,1,0,0),(365537,5,548321397749919611,1,0,0),(365557,5,396744044257502671,1,0,0),(365567,5,617408558197311461,1,0,0),(365587,5,213954028412332249,1,1,2),(365627,5,704257367762721185,1,0,0),(365669,5,628301628483286655,1,0,0),(365683,5,363651993767792569,1,0,0),(365689,5,108428295279609907,1,0,0),(365699,5,582951166581032585,1,0,0),(365747,5,470828061117859577,1,0,0),(365749,5,77572229367017359,1,1,2),(365759,5,646651843630703525,1,0,0),(365773,5,127861234162742407,1,0,0),(365797,5,491508706073783551,1,0,0),(365809,5,77059627111322059,1,1,2),(365837,5,671723283831520199,1,0,0),(365839,5,457379021057079349,1,0,0),(365903,5,161455286405312885,1,0,0),(365929,5,180295250806366435,1,1,4),(365969,5,616974036679168235,1,0,0),(365983,5,259226581340198917,1,0,0)]
def pmScanW311033_57 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(366013,5,499578345504205495,1,0,0),(366019,5,386792093133615817,1,0,0),(366029,5,389771438894227847,1,0,0),(366053,5,429093467951700479,1,0,0),(366077,5,285856745739504119,1,0,0),(366097,5,450631204968969067,1,0,0),(366103,5,387019721717944477,1,0,0),(366127,5,256466625279013333,1,0,0),(366133,5,358421230789722895,1,0,0),(366139,5,615725564857992097,1,0,0),(366167,5,530802824246199773,1,0,0),(366169,5,585691580146417555,1,0,0),(366173,5,398075153346241751,1,0,0),(366193,5,721184435412719947,1,0,0),(366217,5,294734273751643267,1,0,0),(366239,5,44543238004561157,1,1,2),(366259,5,535282301865545977,1,0,0),(366277,5,271490754494829919,1,0,0),(366287,5,182058192543203573,1,0,0),(366293,5,713787356217143087,1,0,0),(366307,5,757805865411470185,1,0,0),(366313,5,599451822514462819,1,0,0),(366329,5,598209111713369267,1,0,0),(366343,5,19009841447102797,1,1,2),(366347,5,767346889770787121,1,0,0),(366383,5,124113241561138901,1,1,1),(366397,5,209760489857889847,1,0,0),(366419,5,160406298166009625,1,0,0),(366433,5,677845286765981947,1,0,0),(366439,5,751119389488300333,1,0,0),(366463,5,50111521280764261,1,1,1),(366467,5,223785267398485385,1,0,0),(366497,5,547833086253279803,1,0,0),(366517,5,191835514723378831,1,0,0),(366547,5,59779256263658905,1,1,3),(366593,5,100604923098616859,1,0,0),(366599,5,566811208998612557,1,0,0),(366607,5,557144696747697973,1,0,0),(366677,5,132444135717282479,1,0,0),(366683,5,756540490492837697,1,0,0),(366697,5,625774571476402147,1,0,0),(366713,5,329009691359648819,1,0,0),(366727,5,369513554210820301,1,0,0),(366733,5,715572727391469895,1,0,0),(366853,5,602043614706748063,1,0,0),(366859,5,470121378319780657,1,0,0),(366869,5,698131304022908015,1,0,0),(366889,5,72406536770461603,1,1,3),(366907,5,249487318328820385,1,0,0),(366917,5,593333328911287775,1,0,0),(366923,5,133657698400956017,1,1,1),(366953,5,345949627798852835,1,0,0),(366973,5,699000246767234935,1,0,0)]
def pmScanW311033_58 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(367007,5,97750179571497989,1,1,1),(367019,5,295168890834198353,1,0,0),(367027,5,677138779323994105,1,0,0),(367033,5,376260691659726451,1,0,0),(367049,5,252238319993944259,1,0,0),(367069,5,563540806778624599,1,0,0),(367097,5,719664695665159091,1,0,0),(367127,5,474901462414505117,1,0,0),(367139,5,42276833678543273,1,1,1),(367163,5,120548628384077729,1,0,0),(367219,5,645377764418299321,1,0,0),(367229,5,189018267915955319,1,0,0),(367243,5,197202606071180977,1,0,0),(367259,5,523380781100960897,1,0,0),(367273,5,186561482944438051,1,0,0),(367307,5,698603000522158577,1,0,0),(367309,5,759940277117309575,1,0,0),(367313,5,485938497895426859,1,0,0),(367357,5,216401659874192119,1,0,0),(367369,5,637088610650460931,1,0,0),(367397,5,528085223344617023,1,0,0),(367427,5,563891193225433673,1,0,0),(367453,5,463778220980725207,1,0,0),(367457,5,653687836028372219,1,0,0),(367469,5,207482412065888423,1,0,0),(367519,5,536112344894395909,1,0,0),(367547,5,372748366659191585,1,0,0),(367573,5,471938503513567279,1,0,0),(367597,5,771754906865235751,1,0,0),(367603,5,745256909587796281,1,0,0),(367637,5,89977620463936367,1,0,0),(367649,5,647974849040011451,1,0,0),(367663,5,269528480093130709,1,0,0),(367673,5,505465976463360755,1,0,0),(367687,5,555634370337363853,1,0,0),(367699,5,115179218384160793,1,1,3),(367733,5,640122931131876431,1,0,0),(367777,5,498462205662126907,1,0,0),(367789,5,573464473511050471,1,0,0),(367819,5,91829488274879473,1,0,0),(367849,5,366468297944874595,1,0,0),(367853,5,496016438973289511,1,0,0),(367867,5,367678654386469729,1,0,0),(367883,5,356713868955330353,1,0,0),(367889,5,349161261252564587,1,0,0),(367909,5,547101396115996735,1,0,0),(367957,5,177736932370871215,1,0,0)]
def pmScanW311033_59 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(368029,5,679490961023164183,1,0,0),(368059,5,350998859230270753,1,0,0),(368083,5,56008710683724697,1,1,2),(368099,5,599735968223143529,1,0,0),(368107,5,19277392823539345,1,0,0),(368129,5,171018740320580123,1,0,0),(368149,5,343893838124203375,1,0,0),(368153,5,567336384942303827,1,0,0),(368189,5,324110573224415543,1,0,0),(368197,5,576989806164543199,1,0,0),(368227,5,466507489756304617,1,0,0),(368233,5,241539091260169699,1,0,0),(368273,5,261748784983490027,1,0,0),(368279,5,83393984522103581,1,0,0),(368287,5,425055070362742021,1,0,0),(368293,5,33140204979237823,1,0,0),(368323,5,542754140045846473,1,0,0),(368359,5,341500366527741613,1,0,0),(368363,5,680671765768899473,1,0,0),(368399,5,563998787707507253,1,0,0),(368443,5,162202728988528801,1,0,0),(368507,5,586077835836767201,1,0,0),(368513,5,572967894997059995,1,0,0),(368539,5,10536467470611841,1,1,1),(368597,5,59561567831454767,1,0,0),(368609,5,15878826941868923,1,0,0),(368633,5,595484893086034355,1,0,0),(368647,5,718085589166353997,1,0,0),(368653,5,651339939717364423,1,0,0),(368689,5,171747620913912331,1,0,0),(368717,5,58159336839004679,1,0,0),(368729,5,119560475581763987,1,0,0),(368737,5,586402337142947323,1,0,0),(368773,5,192052512440724511,1,0,0),(368783,5,460075479385381301,1,0,0),(368833,5,756788120964110299,1,0,0),(368857,5,124398713224080403,1,0,0),(368899,5,0,0,0,0),(368939,5,749811860132131025,1,0,0),(368947,5,0,0,0,0)]
def pmScanW311033_60 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(369007,5,0,0,0,0),(369023,5,373181570696319845,1,0,0),(369029,5,335705146682444063,1,0,0),(369067,5,770213739431481169,1,0,0),(369077,5,56357699653183631,1,1,2),(369079,5,435974900494717117,1,0,0),(369119,5,0,0,0,0),(369133,5,0,0,0,0),(369137,5,197001633289327307,1,0,0),(369143,5,0,0,0,0),(369169,5,0,0,0,0),(369197,5,0,0,0,0),(369247,5,740388582647654341,1,0,0),(369253,5,213835488185453695,1,0,0),(369263,5,32933216666492693,1,1,1),(369269,5,128271396606366287,1,0,0),(369283,5,232727358854337673,1,0,0),(369319,5,358339765975479661,1,0,0),(369353,5,176861890964903363,1,0,0),(369407,5,152170792295070437,1,0,0),(369469,5,0,0,0,0),(369487,5,511187931744167797,1,0,0),(369539,5,0,0,0,0),(369553,5,0,0,0,0),(369637,5,0,0,0,0),(369647,5,336178611834736277,1,0,0),(369659,5,0,0,0,0),(369673,5,0,0,0,0),(369703,5,0,0,0,0),(369709,5,0,0,0,0),(369739,5,0,0,0,0),(369793,5,625570398049026715,1,0,0),(369827,5,0,0,0,0),(369829,5,545086051834360255,1,0,0),(369833,5,328012689655968035,1,0,0),(369877,5,0,0,0,0),(369893,5,563414475564686591,1,0,0),(369913,5,0,0,0,0),(369917,5,0,0,0,0),(369947,5,0,0,0,0),(369959,5,0,0,0,0),(369983,5,770506944333987365,1,0,0),(369997,5,0,0,0,0)]
def pmScanW311033_61 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(370003,5,0,0,0,0),(370009,5,676252700905257619,1,0,0),(370033,5,83732580012663883,1,0,0),(370057,5,616600210502627203,1,0,0),(370067,5,765216334395368537,1,0,0),(370103,5,0,0,0,0),(370159,5,0,0,0,0),(370169,5,271481904888285107,1,0,0),(370193,5,630635834703545195,1,0,0),(370199,5,228713636035784861,1,0,0),(370207,5,506935238469769861,1,0,0),(370213,5,543468036776064319,1,0,0),(370247,5,576809684442646925,1,0,0),(370373,5,201281770904032607,1,0,0),(370387,5,0,0,0,0),(370423,5,0,0,0,0),(370439,5,594157388834773325,1,0,0),(370463,5,154474250423453573,1,0,0),(370477,5,0,0,0,0),(370493,5,0,0,0,0),(370529,5,164253399579476219,1,0,0),(370537,5,359435868478839523,1,0,0),(370547,5,0,0,0,0),(370597,5,0,0,0,0),(370603,5,0,0,0,0),(370613,5,268851887545001615,1,0,0),(370619,5,0,0,0,0),(370663,5,0,0,0,0),(370673,5,0,0,0,0),(370687,5,444002837925028837,1,0,0),(370723,5,37219514327971753,1,0,0),(370759,5,0,0,0,0),(370793,5,0,0,0,0),(370813,5,0,0,0,0),(370837,5,0,0,0,0),(370873,5,0,0,0,0),(370879,5,0,0,0,0),(370883,5,670370844379378121,1,0,0),(370897,5,0,0,0,0),(370919,5,0,0,0,0),(370949,5,688440303236967071,1,0,0)]
def pmScanW311033_62 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(371027,5,720016294753886489,1,0,0),(371069,5,416024134972985207,1,0,0),(371083,5,72525250348548529,1,0,0),(371087,5,0,0,0,0),(371143,4,282832259766313741,1,0,0),(371153,4,662333054372738603,1,0,0),(371177,4,431790468952878947,1,0,0),(371179,4,290731594221187729,1,0,0),(371213,4,125537455281949895,1,0,0),(371227,4,120198004599203329,1,1,2),(371233,4,465925689017390779,1,0,0),(371237,4,426769341774285119,1,0,0),(371249,4,206382274628668427,1,0,0),(371257,4,300941385820236019,1,0,0),(371299,4,527061201746727145,1,0,0),(371303,4,689258155428982829,1,0,0),(371339,4,200596238427319985,1,0,0),(371353,4,267424003695919315,1,0,0),(371359,4,69447597180633349,1,1,1),(371383,4,696346874243939773,1,0,0),(371387,4,381275202550214177,1,0,0),(371389,4,544877737682607031,1,0,0),(371417,4,532955629527637523,1,0,0),(371447,4,642638158554718973,1,0,0),(371453,4,338990965332212471,1,0,0),(371479,4,389960920480465309,1,0,0),(371509,4,777765514947994639,1,0,0),(371513,4,101250900010089971,1,1,1),(371549,4,738806772605638103,1,0,0),(371573,4,386037116696655695,1,0,0),(371587,4,636657104635888009,1,0,0),(371627,4,85331117941780817,1,1,1),(371633,4,370571345142600587,1,0,0),(371639,4,440389374497170109,1,0,0),(371663,4,262138552735097333,1,0,0),(371669,4,211901906470858799,1,0,0),(371699,4,475269395585898809,1,0,0),(371719,4,102364022018095693,1,1,4),(371737,4,84671664325062739,1,0,0),(371779,4,715006134999353161,1,0,0),(371797,4,712537787507283631,1,0,0),(371837,4,744658637297063543,1,0,0),(371843,4,519289202605598345,1,0,0),(371857,4,678866183099155435,1,0,0),(371873,4,526558076988568379,1,0,0),(371927,4,328284566164553309,1,0,0),(371929,4,675403251837929491,1,0,0),(371957,4,204983406868310735,1,0,0)]
def pmScanW311033_63 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(372013,4,45857259496409959,1,1,2),(372049,4,225961164519729067,1,0,0),(372059,4,534560718036658241,1,0,0),(372067,4,143415899434364905,1,0,0),(372137,4,49603524484222499,1,1,2),(372167,4,633537509441890061,1,0,0),(372173,4,493397744238217607,1,0,0),(372179,4,680015955092966297,1,0,0),(372223,4,571556016830063077,1,0,0),(372263,4,163220836451940077,1,0,0),(372269,4,515526612493047911,1,0,0),(372277,4,568262239549426447,1,0,0),(372293,4,664677175124047583,1,0,0),(372299,4,458327065833269105,1,0,0),(372313,4,444006464629225363,1,0,0),(372353,4,129080830415287451,1,0,0),(372367,4,305085426923892661,1,0,0),(372377,4,771922097566938323,1,0,0),(372397,4,562178455429281511,1,0,0),(372409,4,691419922073663347,1,0,0),(372413,4,34134897986924471,1,1,1),(372473,4,287890258090165427,1,0,0),(372497,4,257395785691951211,1,0,0),(372523,4,676810316132982481,1,0,0),(372539,4,443828593774393505,1,0,0),(372607,4,0,0,0,0),(372613,4,0,0,0,0),(372629,4,336275556968681711,1,0,0),(372637,4,653091179733109015,1,0,0),(372677,4,745177647677409887,1,0,0),(372689,4,666657233913238571,1,0,0),(372707,4,55484530393579625,1,1,6),(372719,4,355178800184074901,1,0,0),(372733,4,326184521436126199,1,0,0),(372763,4,26954946302180353,1,1,5),(372769,4,225558387296154811,1,0,0),(372773,4,614846445759104831,1,0,0),(372797,4,456995901422824247,1,0,0),(372803,4,0,0,0,0),(372809,4,127642004304703811,1,0,0),(372817,4,345302634027005611,1,0,0),(372829,4,456991797610338007,1,0,0),(372833,4,618621845947551227,1,0,0),(372839,4,504263490059720237,1,0,0),(372847,4,710035883537777941,1,0,0),(372859,4,50287781446101217,1,0,0),(372917,4,557098658701450127,1,0,0),(372943,4,483441382603070197,1,0,0),(372973,4,430892288540268583,1,0,0),(372979,4,37359064752245305,1,1,3)]
def pmScanW311033_64 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(373007,4,539645155249867829,1,0,0),(373019,4,0,0,0,0),(373049,4,434588277783690227,1,0,0),(373063,4,0,0,0,0),(373127,4,0,0,0,0),(373187,4,418407006431450825,1,0,0),(373193,4,117177710929424579,1,0,0),(373207,4,0,0,0,0),(373229,4,776552174301918503,1,0,0),(373273,4,0,0,0,0),(373327,4,669618133497492085,1,0,0),(373343,4,560987328553965509,1,0,0),(373349,4,0,0,0,0),(373357,4,139652083003757479,1,0,0),(373363,4,0,0,0,0),(373379,4,0,0,0,0),(373393,4,589973020010947051,1,0,0),(373447,4,572600008448882701,1,0,0),(373453,4,509683345644837511,1,0,0),(373459,4,261523080419206297,1,0,0),(373463,4,5059958332820573,1,1,1),(373487,4,70070919497720213,1,0,0),(373489,4,770472432731547595,1,0,0),(373517,4,654842099018527175,1,0,0),(373567,4,138134724075660325,1,0,0),(373613,4,568916612575469735,1,0,0),(373649,4,165432026640819947,1,0,0),(373657,4,189933701395906003,1,0,0),(373669,4,585251056218162367,1,0,0),(373693,4,277430442993860791,1,0,0),(373753,4,536130759835209139,1,0,0),(373757,4,291136640892588023,1,0,0),(373777,4,45637232895527275,1,1,1),(373783,4,754853330963566237,1,0,0),(373823,4,0,0,0,0),(373837,4,619060460069746183,1,0,0),(373859,4,86472603543139049,1,0,0),(373903,4,24922401007465909,1,0,0),(373909,4,738748896380576239,1,0,0),(373937,4,81167776856916107,1,1,2),(373943,4,86291374148530109,1,0,0),(373963,4,610201338047534065,1,0,0),(373987,4,457301157338775913,1,0,0),(373999,4,0,0,0,0)]
def pmScanW311033_65 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(374009,4,514307108490478259,1,0,0),(374029,4,0,0,0,0),(374047,4,604486451797130629,1,0,0),(374063,4,653273993511793877,1,0,0),(374069,4,137548314050405903,1,0,0),(374083,4,622579342674631753,1,0,0),(374089,4,212295865962945091,1,0,0),(374093,4,637634153415688967,1,0,0),(374117,4,0,0,0,0),(374149,4,0,0,0,0),(374159,4,91189441381825205,1,0,0),(374173,4,0,0,0,0),(374177,4,38428606945984571,1,1,1),(374189,4,284327000256704999,1,0,0),(374203,4,0,0,0,0),(374239,4,0,0,0,0),(374287,4,0,0,0,0),(374299,4,0,0,0,0),(374317,4,281476133761744999,1,0,0),(374359,4,86480484195233245,1,0,0),(374399,4,438992528213541989,1,0,0),(374443,4,270465604915972177,1,0,0),(374447,4,0,0,0,0),(374483,4,784666867394392217,1,0,0),(374537,4,549714342056582915,1,0,0),(374587,4,594980866333374625,1,0,0),(374603,4,0,0,0,0),(374639,4,0,0,0,0),(374653,4,0,0,0,0),(374677,4,655420321281431791,1,0,0),(374687,4,441481480002249221,1,0,0),(374713,4,0,0,0,0),(374719,4,0,0,0,0),(374729,4,0,0,0,0),(374783,4,0,0,0,0),(374789,4,0,0,0,0),(374797,4,0,0,0,0),(374807,4,0,0,0,0),(374819,4,0,0,0,0),(374839,4,0,0,0,0),(374849,4,356123440372522331,1,0,0),(374887,4,226806483136155181,1,0,0),(374903,4,0,0,0,0),(374909,4,51046049901052535,1,0,0),(374929,4,98358823368196075,1,0,0),(374939,4,484213346234985089,1,0,0),(374953,4,239049908679660835,1,0,0),(374987,4,727558400937979889,1,0,0),(374989,4,0,0,0,0),(374993,4,278935073360511275,1,0,0)]
def pmScanW311033_66 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(375017,4,337267913490549347,1,0,0),(375029,4,2396899961251535,1,1,1),(375043,4,499151402412816649,1,0,0),(375049,4,0,0,0,0),(375059,4,477590626393246169,1,0,0),(375083,4,0,0,0,0),(375097,4,426990670250329075,1,0,0),(375113,4,0,0,0,0),(375119,4,0,0,0,0),(375127,4,579563077301703901,1,0,0),(375149,4,0,0,0,0),(375157,4,157941429135936847,1,0,0),(375163,4,0,0,0,0),(375169,4,375930580625525659,1,0,0),(375203,4,214458352562148137,1,0,0),(375209,4,0,0,0,0),(375223,4,0,0,0,0),(375227,4,0,0,0,0),(375233,4,0,0,0,0),(375247,4,0,0,0,0),(375253,4,0,0,0,0),(375259,4,0,0,0,0),(375283,4,0,0,0,0),(375359,4,431486139237760805,1,0,0),(375367,4,0,0,0,0),(375373,4,0,0,0,0),(375407,4,0,0,0,0),(375413,4,20332362223831631,1,0,0),(375443,4,0,0,0,0),(375449,4,120740674107510995,1,0,0),(375457,4,0,0,0,0),(375527,4,378708137344983725,1,0,0),(375533,4,0,0,0,0),(375553,4,160696859108713243,1,0,0),(375559,4,251857535750843725,1,0,0),(375563,4,0,0,0,0),(375569,4,0,0,0,0),(375623,4,145584924206402189,1,0,0),(375643,4,0,0,0,0),(375647,4,617294900915303621,1,0,0),(375667,4,0,0,0,0),(375673,4,0,0,0,0),(375703,4,0,0,0,0),(375707,4,0,0,0,0),(375709,4,0,0,0,0),(375743,4,0,0,0,0),(375757,4,149387963233206151,1,0,0),(375779,4,0,0,0,0),(375787,4,36654349841489041,1,0,0),(375799,4,317355084677533693,1,0,0),(375833,4,0,0,0,0),(375857,4,0,0,0,0),(375899,4,0,0,0,0),(375923,4,508796463240982457,1,0,0),(375967,4,0,0,0,0),(375979,4,0,0,0,0),(375983,4,0,0,0,0),(375997,4,0,0,0,0)]
def pmScanW311033_67 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(376003,4,0,0,0,0),(376009,4,0,0,0,0),(376039,4,0,0,0,0),(376049,4,0,0,0,0),(376063,4,0,0,0,0),(376099,4,589407638019410089,1,0,0),(376127,4,0,0,0,0),(376133,4,0,0,0,0),(376147,4,0,0,0,0),(376183,4,0,0,0,0),(376199,4,0,0,0,0),(376283,4,0,0,0,0),(376297,4,0,0,0,0),(376373,4,0,0,0,0),(376393,4,376425826344048451,1,0,0),(376399,4,0,0,0,0),(376463,4,0,0,0,0),(376469,4,0,0,0,0),(376477,4,403738431520934935,1,0,0),(376483,4,0,0,0,0),(376529,4,0,0,0,0),(376547,4,0,0,0,0),(376577,4,0,0,0,0),(376583,4,0,0,0,0),(376589,4,0,0,0,0),(376603,4,0,0,0,0),(376609,4,0,0,0,0),(376627,4,0,0,0,0),(376633,4,0,0,0,0),(376639,4,0,0,0,0),(376679,4,0,0,0,0),(376687,4,0,0,0,0),(376709,4,0,0,0,0),(376729,4,95924509332543955,1,0,0),(376757,4,0,0,0,0),(376759,4,0,0,0,0),(376787,4,0,0,0,0),(376793,4,0,0,0,0),(376807,4,0,0,0,0),(376819,4,0,0,0,0),(376823,4,0,0,0,0),(376837,4,0,0,0,0),(376847,4,761945202188818229,1,0,0),(376889,4,0,0,0,0),(376897,4,0,0,0,0),(376927,4,0,0,0,0),(376933,4,0,0,0,0),(376949,4,0,0,0,0),(376963,4,0,0,0,0),(376969,4,0,0,0,0)]
def pmScanW311033_68 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(377059,4,0,0,0,0),(377099,4,0,0,0,0),(377123,4,0,0,0,0),(377129,4,0,0,0,0),(377137,4,0,0,0,0),(377173,4,0,0,0,0),(377183,4,0,0,0,0),(377197,4,0,0,0,0),(377219,4,0,0,0,0),(377257,4,0,0,0,0),(377263,4,0,0,0,0),(377297,4,0,0,0,0),(377339,4,0,0,0,0),(377347,4,0,0,0,0),(377353,4,0,0,0,0),(377369,4,0,0,0,0),(377387,4,0,0,0,0),(377393,4,0,0,0,0),(377459,4,0,0,0,0),(377477,4,0,0,0,0),(377513,4,0,0,0,0),(377527,4,0,0,0,0),(377537,4,0,0,0,0),(377543,4,0,0,0,0),(377557,4,0,0,0,0),(377563,4,0,0,0,0),(377593,4,0,0,0,0),(377599,4,0,0,0,0),(377617,4,0,0,0,0),(377633,4,0,0,0,0),(377653,4,0,0,0,0),(377687,4,0,0,0,0),(377717,4,0,0,0,0),(377737,4,0,0,0,0),(377779,4,0,0,0,0),(377789,4,0,0,0,0),(377809,4,0,0,0,0),(377827,4,0,0,0,0),(377843,4,0,0,0,0),(377873,4,0,0,0,0),(377887,4,0,0,0,0),(377963,4,0,0,0,0),(377999,4,0,0,0,0)]
def pmScanW311033_69 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(378019,4,0,0,0,0),(378023,4,0,0,0,0),(378083,4,0,0,0,0),(378089,4,0,0,0,0),(378137,4,0,0,0,0),(378149,4,0,0,0,0),(378163,4,0,0,0,0),(378167,4,0,0,0,0),(378179,4,0,0,0,0),(378193,4,0,0,0,0),(378223,4,0,0,0,0),(378229,4,0,0,0,0),(378269,4,0,0,0,0),(378277,4,0,0,0,0),(378283,4,0,0,0,0),(378317,4,0,0,0,0),(378353,4,0,0,0,0),(378439,4,0,0,0,0),(378467,4,0,0,0,0),(378493,4,0,0,0,0),(378503,4,0,0,0,0),(378509,4,0,0,0,0),(378523,4,0,0,0,0),(378559,4,0,0,0,0),(378569,4,0,0,0,0),(378583,4,0,0,0,0),(378593,4,0,0,0,0),(378619,4,0,0,0,0),(378629,4,0,0,0,0),(378667,4,0,0,0,0),(378683,4,0,0,0,0),(378713,4,0,0,0,0),(378739,4,0,0,0,0),(378779,4,0,0,0,0),(378793,4,0,0,0,0),(378809,4,0,0,0,0),(378817,4,0,0,0,0),(378823,4,0,0,0,0),(378893,4,0,0,0,0),(378919,4,0,0,0,0),(378929,4,0,0,0,0),(378949,4,0,0,0,0),(378977,4,0,0,0,0),(378997,4,0,0,0,0)]
def pmScanW311033_70 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(379007,4,0,0,0,0),(379013,4,0,0,0,0),(379033,4,0,0,0,0),(379039,4,0,0,0,0),(379073,4,0,0,0,0),(379087,4,0,0,0,0),(379097,4,0,0,0,0),(379123,4,0,0,0,0),(379133,4,0,0,0,0),(379147,4,0,0,0,0),(379157,4,0,0,0,0),(379187,4,0,0,0,0),(379189,4,0,0,0,0),(379199,4,0,0,0,0),(379207,4,0,0,0,0),(379273,4,0,0,0,0),(379277,4,0,0,0,0),(379283,4,0,0,0,0),(379307,4,0,0,0,0),(379319,4,0,0,0,0),(379333,4,0,0,0,0),(379343,4,0,0,0,0),(379369,4,0,0,0,0),(379397,4,0,0,0,0),(379417,4,0,0,0,0),(379433,4,0,0,0,0),(379439,4,0,0,0,0),(379459,4,0,0,0,0),(379549,4,0,0,0,0),(379573,4,0,0,0,0),(379579,4,0,0,0,0),(379607,4,0,0,0,0),(379633,4,0,0,0,0),(379649,4,0,0,0,0),(379663,4,0,0,0,0),(379679,4,0,0,0,0),(379693,4,0,0,0,0),(379699,4,0,0,0,0),(379703,4,0,0,0,0),(379727,4,0,0,0,0),(379777,4,0,0,0,0),(379787,4,0,0,0,0),(379817,4,0,0,0,0),(379837,4,0,0,0,0),(379853,4,0,0,0,0),(379859,4,0,0,0,0),(379889,4,0,0,0,0),(379903,4,0,0,0,0),(379909,4,0,0,0,0),(379913,4,0,0,0,0),(379927,4,0,0,0,0),(379963,4,0,0,0,0),(379979,4,0,0,0,0),(379993,4,0,0,0,0),(379997,4,0,0,0,0),(379999,4,0,0,0,0)]
def pmScanW311033_71 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(380047,4,0,0,0,0),(380117,4,0,0,0,0),(380147,4,0,0,0,0),(380179,4,0,0,0,0),(380189,4,0,0,0,0),(380197,4,0,0,0,0),(380203,4,0,0,0,0),(380207,4,0,0,0,0),(380267,4,0,0,0,0),(380299,4,0,0,0,0),(380309,4,0,0,0,0),(380327,4,0,0,0,0),(380329,4,0,0,0,0),(380333,4,0,0,0,0),(380363,4,0,0,0,0),(380377,4,0,0,0,0),(380383,4,0,0,0,0),(380417,4,0,0,0,0),(380447,4,0,0,0,0),(380453,4,0,0,0,0),(380459,4,0,0,0,0),(380483,4,0,0,0,0),(380503,4,0,0,0,0),(380533,4,0,0,0,0),(380557,4,0,0,0,0),(380623,4,0,0,0,0),(380629,4,0,0,0,0),(380707,4,0,0,0,0),(380713,4,0,0,0,0),(380729,4,0,0,0,0),(380753,4,0,0,0,0),(380777,4,0,0,0,0),(380797,4,0,0,0,0),(380803,4,0,0,0,0),(380819,4,0,0,0,0),(380837,4,0,0,0,0),(380839,4,0,0,0,0),(380867,4,0,0,0,0),(380869,4,0,0,0,0),(380909,4,0,0,0,0),(380917,4,0,0,0,0),(380929,4,0,0,0,0),(380957,4,0,0,0,0),(380977,4,0,0,0,0)]
def pmScanW311033_72 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(381019,4,0,0,0,0),(381037,4,0,0,0,0),(381047,4,0,0,0,0),(381077,4,0,0,0,0),(381097,4,0,0,0,0),(381103,4,0,0,0,0),(381167,4,0,0,0,0),(381169,4,0,0,0,0),(381209,4,0,0,0,0),(381223,4,0,0,0,0),(381233,4,0,0,0,0),(381239,4,0,0,0,0),(381253,4,0,0,0,0),(381287,4,0,0,0,0),(381289,4,0,0,0,0),(381343,4,0,0,0,0),(381373,4,0,0,0,0),(381377,4,0,0,0,0),(381383,4,0,0,0,0),(381413,4,0,0,0,0),(381419,4,0,0,0,0),(381439,4,0,0,0,0),(381443,4,0,0,0,0),(381467,4,0,0,0,0),(381509,4,0,0,0,0),(381523,4,0,0,0,0),(381527,4,0,0,0,0),(381533,4,0,0,0,0),(381559,4,0,0,0,0),(381569,4,0,0,0,0),(381607,4,0,0,0,0),(381629,4,0,0,0,0),(381637,4,0,0,0,0),(381659,4,0,0,0,0),(381673,4,0,0,0,0),(381707,4,0,0,0,0),(381713,4,0,0,0,0),(381737,4,0,0,0,0),(381749,4,0,0,0,0),(381757,4,0,0,0,0),(381793,4,0,0,0,0),(381817,4,0,0,0,0),(381853,4,0,0,0,0),(381859,4,0,0,0,0),(381917,4,0,0,0,0),(381937,4,0,0,0,0),(381943,4,0,0,0,0)]
def pmScanW311033_73 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(382003,4,0,0,0,0),(382037,4,0,0,0,0),(382069,4,0,0,0,0),(382073,4,0,0,0,0),(382087,4,0,0,0,0),(382163,4,0,0,0,0),(382189,4,0,0,0,0),(382253,4,0,0,0,0),(382267,4,0,0,0,0),(382303,4,0,0,0,0),(382357,4,0,0,0,0),(382363,4,0,0,0,0),(382373,4,0,0,0,0),(382427,4,0,0,0,0),(382429,4,0,0,0,0),(382457,4,0,0,0,0),(382463,4,0,0,0,0),(382493,4,0,0,0,0),(382519,4,0,0,0,0),(382549,4,0,0,0,0),(382553,4,0,0,0,0),(382567,4,0,0,0,0),(382583,4,0,0,0,0),(382589,4,0,0,0,0),(382643,4,0,0,0,0),(382693,4,0,0,0,0),(382703,4,0,0,0,0),(382709,4,0,0,0,0),(382727,4,0,0,0,0),(382763,4,0,0,0,0),(382769,4,0,0,0,0),(382777,4,0,0,0,0),(382807,4,0,0,0,0),(382813,4,0,0,0,0),(382843,4,0,0,0,0),(382847,4,0,0,0,0),(382867,4,0,0,0,0),(382883,4,0,0,0,0),(382919,4,0,0,0,0),(382933,4,0,0,0,0),(382939,4,0,0,0,0),(382979,4,0,0,0,0)]
def pmScanW311033_74 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(383023,4,0,0,0,0),(383029,4,0,0,0,0),(383077,4,0,0,0,0),(383107,4,0,0,0,0),(383113,4,0,0,0,0),(383143,4,0,0,0,0),(383147,4,0,0,0,0),(383179,4,0,0,0,0),(383219,4,0,0,0,0),(383267,4,0,0,0,0),(383297,4,0,0,0,0),(383303,4,0,0,0,0),(383347,4,0,0,0,0),(383393,4,0,0,0,0),(383399,4,0,0,0,0),(383417,4,0,0,0,0),(383429,4,0,0,0,0),(383459,4,0,0,0,0),(383483,4,0,0,0,0),(383519,4,0,0,0,0),(383527,3,0,0,0,0),(383533,3,0,0,0,0),(383549,3,0,0,0,0),(383557,3,0,0,0,0),(383609,3,0,0,0,0),(383623,3,0,0,0,0),(383627,3,0,0,0,0),(383633,3,0,0,0,0),(383659,3,0,0,0,0),(383683,3,0,0,0,0),(383693,3,0,0,0,0),(383723,3,0,0,0,0),(383729,3,0,0,0,0),(383753,3,0,0,0,0),(383759,3,0,0,0,0),(383767,3,0,0,0,0),(383777,3,0,0,0,0),(383807,3,0,0,0,0),(383813,3,0,0,0,0),(383833,3,0,0,0,0),(383837,3,0,0,0,0),(383869,3,0,0,0,0),(383917,3,0,0,0,0),(383963,3,0,0,0,0),(383969,3,0,0,0,0),(383983,3,0,0,0,0)]
def pmScanW311033_75 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(384017,3,0,0,0,0),(384029,3,0,0,0,0),(384067,3,0,0,0,0),(384079,3,0,0,0,0),(384089,3,0,0,0,0),(384107,3,0,0,0,0),(384113,3,0,0,0,0),(384143,3,0,0,0,0),(384157,3,0,0,0,0),(384173,3,0,0,0,0),(384187,3,0,0,0,0),(384193,3,0,0,0,0),(384227,3,0,0,0,0),(384247,3,0,0,0,0),(384253,3,0,0,0,0),(384257,3,0,0,0,0),(384277,3,0,0,0,0),(384289,3,0,0,0,0),(384299,3,0,0,0,0),(384317,3,0,0,0,0),(384359,3,0,0,0,0),(384367,3,0,0,0,0),(384383,3,0,0,0,0),(384403,3,0,0,0,0),(384407,3,0,0,0,0),(384437,3,0,0,0,0),(384473,3,0,0,0,0),(384479,3,0,0,0,0),(384487,3,0,0,0,0),(384509,3,0,0,0,0),(384533,3,0,0,0,0),(384547,3,0,0,0,0),(384577,3,0,0,0,0),(384589,3,0,0,0,0),(384599,3,0,0,0,0),(384619,3,0,0,0,0),(384673,3,0,0,0,0),(384697,3,0,0,0,0),(384719,3,0,0,0,0),(384733,3,0,0,0,0),(384737,3,0,0,0,0),(384757,3,0,0,0,0),(384773,3,0,0,0,0),(384779,3,0,0,0,0),(384817,3,0,0,0,0),(384827,3,0,0,0,0),(384907,3,0,0,0,0),(384913,3,0,0,0,0),(384919,3,0,0,0,0)]
def pmScanW311033_76 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(385013,3,0,0,0,0),(385027,3,0,0,0,0),(385039,3,0,0,0,0),(385069,3,0,0,0,0),(385079,3,0,0,0,0),(385087,3,0,0,0,0),(385109,3,0,0,0,0),(385129,3,0,0,0,0),(385139,3,0,0,0,0),(385153,3,0,0,0,0),(385159,3,0,0,0,0),(385193,3,0,0,0,0),(385199,3,0,0,0,0),(385223,3,0,0,0,0),(385249,3,0,0,0,0),(385279,3,0,0,0,0),(385289,3,0,0,0,0),(385327,3,0,0,0,0),(385397,3,0,0,0,0),(385403,3,0,0,0,0),(385417,3,0,0,0,0),(385433,3,0,0,0,0),(385493,3,0,0,0,0),(385537,3,0,0,0,0),(385559,3,0,0,0,0),(385573,3,0,0,0,0),(385579,3,0,0,0,0),(385597,3,0,0,0,0),(385607,3,0,0,0,0),(385639,3,0,0,0,0),(385657,3,0,0,0,0),(385663,3,0,0,0,0),(385709,3,0,0,0,0),(385739,3,0,0,0,0),(385783,3,0,0,0,0),(385793,3,0,0,0,0),(385817,3,0,0,0,0),(385843,3,0,0,0,0),(385859,3,0,0,0,0),(385877,3,0,0,0,0),(385907,3,0,0,0,0),(385927,3,0,0,0,0),(385943,3,0,0,0,0),(385997,3,0,0,0,0)]
def pmScanW311033_77 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(386017,3,0,0,0,0),(386039,3,0,0,0,0),(386047,3,0,0,0,0),(386083,3,0,0,0,0),(386117,3,0,0,0,0),(386119,3,0,0,0,0),(386129,3,0,0,0,0),(386143,3,0,0,0,0),(386153,3,0,0,0,0),(386159,3,0,0,0,0),(386173,3,0,0,0,0),(386227,3,0,0,0,0),(386237,3,0,0,0,0),(386249,3,0,0,0,0),(386263,3,0,0,0,0),(386279,3,0,0,0,0),(386297,3,0,0,0,0),(386299,3,0,0,0,0),(386329,3,0,0,0,0),(386333,3,0,0,0,0),(386339,3,0,0,0,0),(386363,3,0,0,0,0),(386369,3,0,0,0,0),(386383,3,0,0,0,0),(386413,3,0,0,0,0),(386437,3,0,0,0,0),(386489,3,0,0,0,0),(386537,3,0,0,0,0),(386543,3,0,0,0,0),(386549,3,0,0,0,0),(386587,3,0,0,0,0),(386609,3,0,0,0,0),(386629,3,0,0,0,0),(386647,3,0,0,0,0),(386677,3,0,0,0,0),(386689,3,0,0,0,0),(386693,3,0,0,0,0),(386713,3,0,0,0,0),(386719,3,0,0,0,0),(386747,3,0,0,0,0),(386777,3,0,0,0,0),(386809,3,0,0,0,0),(386839,3,0,0,0,0),(386887,3,0,0,0,0),(386927,3,0,0,0,0),(386963,3,0,0,0,0),(386977,3,0,0,0,0),(386987,3,0,0,0,0),(386993,3,0,0,0,0)]
def pmScanW311033_78 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(387007,3,0,0,0,0),(387047,3,0,0,0,0),(387077,3,0,0,0,0),(387083,3,0,0,0,0),(387089,3,0,0,0,0),(387109,3,0,0,0,0),(387137,3,0,0,0,0),(387173,3,0,0,0,0),(387187,3,0,0,0,0),(387197,3,0,0,0,0),(387203,3,0,0,0,0),(387253,3,0,0,0,0),(387263,3,0,0,0,0),(387307,3,0,0,0,0),(387313,3,0,0,0,0),(387329,3,0,0,0,0),(387397,3,0,0,0,0),(387403,3,0,0,0,0),(387433,3,0,0,0,0),(387449,3,0,0,0,0),(387463,3,0,0,0,0),(387503,3,0,0,0,0),(387509,3,0,0,0,0),(387529,3,0,0,0,0),(387587,3,0,0,0,0),(387623,3,0,0,0,0),(387659,3,0,0,0,0),(387677,3,0,0,0,0),(387679,3,0,0,0,0),(387683,3,0,0,0,0),(387707,3,0,0,0,0),(387727,3,0,0,0,0),(387743,3,0,0,0,0),(387749,3,0,0,0,0),(387763,3,0,0,0,0),(387799,3,0,0,0,0),(387839,3,0,0,0,0),(387853,3,0,0,0,0),(387917,3,0,0,0,0),(387953,3,0,0,0,0),(387967,3,0,0,0,0),(387973,3,0,0,0,0),(387977,3,0,0,0,0)]
def pmScanW311033_79 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(388009,3,0,0,0,0),(388099,3,0,0,0,0),(388117,3,0,0,0,0),(388133,3,0,0,0,0),(388159,3,0,0,0,0),(388163,3,0,0,0,0),(388169,3,0,0,0,0),(388177,3,0,0,0,0),(388183,3,0,0,0,0),(388187,3,0,0,0,0),(388237,3,0,0,0,0),(388253,3,0,0,0,0),(388259,3,0,0,0,0),(388273,3,0,0,0,0),(388313,3,0,0,0,0),(388363,3,0,0,0,0),(388369,3,0,0,0,0),(388373,3,0,0,0,0),(388477,3,0,0,0,0),(388483,3,0,0,0,0),(388489,3,0,0,0,0),(388499,3,0,0,0,0),(388519,3,0,0,0,0),(388567,3,0,0,0,0),(388573,3,0,0,0,0),(388657,3,0,0,0,0),(388673,3,0,0,0,0),(388693,3,0,0,0,0),(388699,3,0,0,0,0),(388727,3,0,0,0,0),(388757,3,0,0,0,0),(388777,3,0,0,0,0),(388789,3,0,0,0,0),(388793,3,0,0,0,0),(388813,3,0,0,0,0),(388859,3,0,0,0,0),(388897,3,0,0,0,0),(388903,3,0,0,0,0),(388933,3,0,0,0,0),(388937,3,0,0,0,0)]
def pmScanW311033_80 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(389003,3,0,0,0,0),(389023,3,0,0,0,0),(389027,3,0,0,0,0),(389029,3,0,0,0,0),(389057,3,0,0,0,0),(389083,3,0,0,0,0),(389099,3,0,0,0,0),(389149,3,0,0,0,0),(389189,3,0,0,0,0),(389219,3,0,0,0,0),(389227,3,0,0,0,0),(389269,3,0,0,0,0),(389273,3,0,0,0,0),(389287,3,0,0,0,0),(389297,3,0,0,0,0),(389303,3,0,0,0,0),(389357,3,0,0,0,0),(389399,3,0,0,0,0),(389437,3,0,0,0,0),(389447,3,0,0,0,0),(389479,3,0,0,0,0),(389483,3,0,0,0,0),(389507,3,0,0,0,0),(389513,3,0,0,0,0),(389527,3,0,0,0,0),(389533,3,0,0,0,0),(389539,3,0,0,0,0),(389563,3,0,0,0,0),(389567,3,0,0,0,0),(389569,3,0,0,0,0),(389629,3,0,0,0,0),(389659,3,0,0,0,0),(389687,3,0,0,0,0),(389699,3,0,0,0,0),(389713,3,0,0,0,0),(389723,3,0,0,0,0),(389743,3,0,0,0,0),(389749,3,0,0,0,0),(389773,3,0,0,0,0),(389783,3,0,0,0,0),(389797,3,0,0,0,0),(389819,3,0,0,0,0),(389839,3,0,0,0,0),(389849,3,0,0,0,0),(389867,3,0,0,0,0),(389897,3,0,0,0,0),(389903,3,0,0,0,0),(389923,3,0,0,0,0),(389927,3,0,0,0,0),(389947,3,0,0,0,0),(389953,3,0,0,0,0),(389989,3,0,0,0,0)]
def pmScanW311033_81 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(390043,3,0,0,0,0),(390067,3,0,0,0,0),(390077,3,0,0,0,0),(390107,3,0,0,0,0),(390109,3,0,0,0,0),(390113,3,0,0,0,0),(390119,3,0,0,0,0),(390157,3,0,0,0,0),(390193,3,0,0,0,0),(390199,3,0,0,0,0),(390263,3,0,0,0,0),(390289,3,0,0,0,0),(390323,3,0,0,0,0),(390343,3,0,0,0,0),(390347,3,0,0,0,0),(390353,3,0,0,0,0),(390359,3,0,0,0,0),(390367,3,0,0,0,0),(390373,3,0,0,0,0),(390389,3,0,0,0,0),(390407,3,0,0,0,0),(390413,3,0,0,0,0),(390437,3,0,0,0,0),(390449,3,0,0,0,0),(390463,3,0,0,0,0),(390479,3,0,0,0,0),(390487,3,0,0,0,0),(390493,3,0,0,0,0),(390527,3,0,0,0,0),(390539,3,0,0,0,0),(390553,3,0,0,0,0),(390653,3,0,0,0,0),(390673,3,0,0,0,0),(390703,3,0,0,0,0),(390707,3,0,0,0,0),(390737,3,0,0,0,0),(390739,3,0,0,0,0),(390743,3,0,0,0,0),(390763,3,0,0,0,0),(390809,3,0,0,0,0),(390829,3,0,0,0,0),(390877,3,0,0,0,0),(390883,3,0,0,0,0),(390889,3,0,0,0,0),(390893,3,0,0,0,0),(390953,3,0,0,0,0),(390959,3,0,0,0,0),(390967,3,0,0,0,0),(390989,3,0,0,0,0)]
def pmScanW311033_82 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(391009,3,0,0,0,0),(391019,3,0,0,0,0),(391057,3,0,0,0,0),(391067,3,0,0,0,0),(391073,3,0,0,0,0),(391103,3,0,0,0,0),(391117,3,0,0,0,0),(391159,3,0,0,0,0),(391163,3,0,0,0,0),(391177,3,0,0,0,0),(391199,3,0,0,0,0),(391219,3,0,0,0,0),(391247,3,0,0,0,0),(391249,3,0,0,0,0),(391283,3,0,0,0,0),(391337,3,0,0,0,0),(391367,3,0,0,0,0),(391373,3,0,0,0,0),(391379,3,0,0,0,0),(391393,3,0,0,0,0),(391397,3,0,0,0,0),(391403,3,0,0,0,0),(391453,3,0,0,0,0),(391487,3,0,0,0,0),(391519,3,0,0,0,0),(391537,3,0,0,0,0),(391579,3,0,0,0,0),(391613,3,0,0,0,0),(391619,3,0,0,0,0),(391627,3,0,0,0,0),(391639,3,0,0,0,0),(391717,3,0,0,0,0),(391733,3,0,0,0,0),(391739,3,0,0,0,0),(391753,3,0,0,0,0),(391789,3,0,0,0,0),(391817,3,0,0,0,0),(391823,3,0,0,0,0),(391873,3,0,0,0,0),(391879,3,0,0,0,0),(391907,3,0,0,0,0),(391939,3,0,0,0,0),(391967,3,0,0,0,0),(391999,3,0,0,0,0)]
def pmScanW311033_83 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(392033,3,0,0,0,0),(392059,3,0,0,0,0),(392069,3,0,0,0,0),(392087,3,0,0,0,0),(392143,3,0,0,0,0),(392149,3,0,0,0,0),(392153,3,0,0,0,0),(392159,3,0,0,0,0),(392177,3,0,0,0,0),(392209,3,0,0,0,0),(392213,3,0,0,0,0),(392233,3,0,0,0,0),(392263,3,0,0,0,0),(392269,3,0,0,0,0),(392279,3,0,0,0,0),(392297,3,0,0,0,0),(392299,3,0,0,0,0),(392333,3,0,0,0,0),(392339,3,0,0,0,0),(392347,3,0,0,0,0),(392363,3,0,0,0,0),(392383,3,0,0,0,0),(392389,3,0,0,0,0),(392437,3,0,0,0,0),(392443,3,0,0,0,0),(392467,3,0,0,0,0),(392473,3,0,0,0,0),(392489,3,0,0,0,0),(392503,3,0,0,0,0),(392543,3,0,0,0,0),(392549,3,0,0,0,0),(392569,3,0,0,0,0),(392593,3,0,0,0,0),(392599,3,0,0,0,0),(392629,3,0,0,0,0),(392647,3,0,0,0,0),(392663,3,0,0,0,0),(392669,3,0,0,0,0),(392699,3,0,0,0,0),(392723,3,0,0,0,0),(392737,3,0,0,0,0),(392759,3,0,0,0,0),(392767,3,0,0,0,0),(392803,3,0,0,0,0),(392807,3,0,0,0,0),(392809,3,0,0,0,0),(392837,3,0,0,0,0),(392849,3,0,0,0,0),(392857,3,0,0,0,0),(392879,3,0,0,0,0),(392893,3,0,0,0,0),(392923,3,0,0,0,0),(392927,3,0,0,0,0),(392929,3,0,0,0,0),(392957,3,0,0,0,0),(392963,3,0,0,0,0),(392969,3,0,0,0,0),(392983,3,0,0,0,0)]
def pmScanW311033_84 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(393007,3,0,0,0,0),(393013,3,0,0,0,0),(393017,3,0,0,0,0),(393059,3,0,0,0,0),(393073,3,0,0,0,0),(393077,3,0,0,0,0),(393083,3,0,0,0,0),(393097,3,0,0,0,0),(393103,3,0,0,0,0),(393109,3,0,0,0,0),(393137,3,0,0,0,0),(393143,3,0,0,0,0),(393157,3,0,0,0,0),(393187,3,0,0,0,0),(393203,3,0,0,0,0),(393209,3,0,0,0,0),(393257,3,0,0,0,0),(393287,3,0,0,0,0),(393299,3,0,0,0,0),(393377,3,0,0,0,0),(393383,3,0,0,0,0),(393403,3,0,0,0,0),(393413,3,0,0,0,0),(393473,3,0,0,0,0),(393479,3,0,0,0,0),(393487,3,0,0,0,0),(393517,3,0,0,0,0),(393539,3,0,0,0,0),(393557,3,0,0,0,0),(393577,3,0,0,0,0),(393587,3,0,0,0,0),(393593,3,0,0,0,0),(393629,3,0,0,0,0),(393637,3,0,0,0,0),(393649,3,0,0,0,0),(393677,3,0,0,0,0),(393683,3,0,0,0,0),(393697,3,0,0,0,0),(393713,3,0,0,0,0),(393727,3,0,0,0,0),(393739,3,0,0,0,0),(393749,3,0,0,0,0),(393797,3,0,0,0,0),(393847,3,0,0,0,0),(393853,3,0,0,0,0),(393857,3,0,0,0,0),(393859,3,0,0,0,0),(393929,3,0,0,0,0),(393997,3,0,0,0,0)]
def pmScanW311033_85 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(394007,3,0,0,0,0),(394019,3,0,0,0,0),(394039,3,0,0,0,0),(394049,3,0,0,0,0),(394063,3,0,0,0,0),(394099,3,0,0,0,0),(394123,3,0,0,0,0),(394153,3,0,0,0,0),(394169,3,0,0,0,0),(394187,3,0,0,0,0),(394223,3,0,0,0,0),(394249,3,0,0,0,0),(394259,3,0,0,0,0),(394319,3,0,0,0,0),(394327,3,0,0,0,0),(394357,3,0,0,0,0),(394363,3,0,0,0,0),(394369,3,0,0,0,0),(394393,3,0,0,0,0),(394453,3,0,0,0,0),(394489,3,0,0,0,0),(394523,3,0,0,0,0),(394529,3,0,0,0,0),(394579,3,0,0,0,0),(394637,3,0,0,0,0),(394673,3,0,0,0,0),(394699,3,0,0,0,0),(394727,3,0,0,0,0),(394729,3,0,0,0,0),(394733,3,0,0,0,0),(394739,3,0,0,0,0),(394747,3,0,0,0,0),(394813,3,0,0,0,0),(394817,3,0,0,0,0),(394819,3,0,0,0,0),(394837,3,0,0,0,0),(394879,3,0,0,0,0),(394897,3,0,0,0,0),(394943,3,0,0,0,0),(394963,3,0,0,0,0),(394967,3,0,0,0,0),(394987,3,0,0,0,0),(394993,3,0,0,0,0)]
def pmScanW311033_86 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(395023,3,0,0,0,0),(395027,3,0,0,0,0),(395047,3,0,0,0,0),(395069,3,0,0,0,0),(395089,3,0,0,0,0),(395093,3,0,0,0,0),(395107,3,0,0,0,0),(395113,3,0,0,0,0),(395119,3,0,0,0,0),(395147,3,0,0,0,0),(395159,3,0,0,0,0),(395173,3,0,0,0,0),(395189,3,0,0,0,0),(395243,3,0,0,0,0),(395273,3,0,0,0,0),(395287,3,0,0,0,0),(395293,3,0,0,0,0),(395303,3,0,0,0,0),(395323,3,0,0,0,0),(395377,3,0,0,0,0),(395407,3,0,0,0,0),(395429,3,0,0,0,0),(395443,3,0,0,0,0),(395449,3,0,0,0,0),(395453,3,0,0,0,0),(395509,3,0,0,0,0),(395513,3,0,0,0,0),(395533,3,0,0,0,0),(395537,3,0,0,0,0),(395597,3,0,0,0,0),(395657,3,0,0,0,0),(395677,3,0,0,0,0),(395687,3,0,0,0,0),(395719,3,0,0,0,0),(395737,3,0,0,0,0),(395749,3,0,0,0,0),(395803,3,0,0,0,0),(395849,3,0,0,0,0),(395873,3,0,0,0,0),(395887,3,0,0,0,0),(395897,3,0,0,0,0),(395909,3,0,0,0,0),(395953,3,0,0,0,0),(395959,3,0,0,0,0)]
def pmScanW311033_87 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(396029,3,0,0,0,0),(396043,3,0,0,0,0),(396079,3,0,0,0,0),(396107,3,0,0,0,0),(396119,3,0,0,0,0),(396157,3,0,0,0,0),(396199,3,0,0,0,0),(396203,3,0,0,0,0),(396217,3,0,0,0,0),(396239,3,0,0,0,0),(396247,3,0,0,0,0),(396259,3,0,0,0,0),(396269,3,0,0,0,0),(396293,3,0,0,0,0),(396323,3,0,0,0,0),(396349,3,0,0,0,0),(396353,3,0,0,0,0),(396373,3,0,0,0,0),(396377,3,0,0,0,0),(396379,3,0,0,0,0),(396413,3,0,0,0,0),(396427,3,0,0,0,0),(396437,3,0,0,0,0),(396443,3,0,0,0,0),(396449,3,0,0,0,0),(396479,3,0,0,0,0),(396527,3,0,0,0,0),(396533,3,0,0,0,0),(396547,3,0,0,0,0),(396563,3,0,0,0,0),(396577,3,0,0,0,0),(396619,3,0,0,0,0),(396623,3,0,0,0,0),(396629,3,0,0,0,0),(396637,3,0,0,0,0),(396647,3,0,0,0,0),(396667,3,0,0,0,0),(396679,3,0,0,0,0),(396703,3,0,0,0,0),(396709,3,0,0,0,0),(396713,3,0,0,0,0),(396833,3,0,0,0,0),(396883,3,0,0,0,0),(396919,3,0,0,0,0),(396947,3,0,0,0,0),(396953,3,0,0,0,0),(396983,3,0,0,0,0),(396997,3,0,0,0,0)]
def pmScanW311033_88 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(397037,3,0,0,0,0),(397057,3,0,0,0,0),(397063,3,0,0,0,0),(397073,3,0,0,0,0),(397093,3,0,0,0,0),(397099,3,0,0,0,0),(397127,3,0,0,0,0),(397183,3,0,0,0,0),(397217,3,0,0,0,0),(397253,3,0,0,0,0),(397259,3,0,0,0,0),(397283,3,0,0,0,0),(397289,3,0,0,0,0),(397297,3,0,0,0,0),(397303,3,0,0,0,0),(397337,3,0,0,0,0),(397357,3,0,0,0,0),(397373,3,0,0,0,0),(397379,3,0,0,0,0),(397427,3,0,0,0,0),(397429,3,0,0,0,0),(397459,3,0,0,0,0),(397469,3,0,0,0,0),(397493,3,0,0,0,0),(397519,3,0,0,0,0),(397543,3,0,0,0,0),(397547,3,0,0,0,0),(397549,3,0,0,0,0),(397567,3,0,0,0,0),(397589,3,0,0,0,0),(397597,3,0,0,0,0),(397633,3,0,0,0,0),(397673,3,0,0,0,0),(397687,3,0,0,0,0),(397697,3,0,0,0,0),(397723,3,0,0,0,0),(397729,3,0,0,0,0),(397753,3,0,0,0,0),(397757,3,0,0,0,0),(397759,3,0,0,0,0),(397763,3,0,0,0,0),(397799,3,0,0,0,0),(397807,3,0,0,0,0),(397829,3,0,0,0,0),(397849,3,0,0,0,0),(397897,3,0,0,0,0),(397907,3,0,0,0,0),(397939,3,0,0,0,0),(397963,3,0,0,0,0)]
def pmScanW311033_89 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(398023,3,0,0,0,0),(398029,3,0,0,0,0),(398033,3,0,0,0,0),(398039,3,0,0,0,0),(398053,3,0,0,0,0),(398059,3,0,0,0,0),(398087,3,0,0,0,0),(398113,3,0,0,0,0),(398117,3,0,0,0,0),(398129,3,0,0,0,0),(398143,3,0,0,0,0),(398149,3,0,0,0,0),(398207,3,0,0,0,0),(398213,3,0,0,0,0),(398219,3,0,0,0,0),(398227,3,0,0,0,0),(398249,3,0,0,0,0),(398267,3,0,0,0,0),(398303,3,0,0,0,0),(398323,3,0,0,0,0),(398339,3,0,0,0,0),(398347,3,0,0,0,0),(398353,3,0,0,0,0),(398369,3,0,0,0,0),(398393,3,0,0,0,0),(398407,3,0,0,0,0),(398423,3,0,0,0,0),(398459,3,0,0,0,0),(398467,3,0,0,0,0),(398473,3,0,0,0,0),(398477,3,0,0,0,0),(398509,3,0,0,0,0),(398543,3,0,0,0,0),(398549,3,0,0,0,0),(398557,3,0,0,0,0),(398569,3,0,0,0,0),(398627,3,0,0,0,0),(398669,3,0,0,0,0),(398683,3,0,0,0,0),(398729,3,0,0,0,0),(398759,3,0,0,0,0),(398813,3,0,0,0,0),(398857,3,0,0,0,0),(398863,3,0,0,0,0),(398887,3,0,0,0,0),(398933,3,0,0,0,0),(398969,3,0,0,0,0),(398977,3,0,0,0,0),(398989,3,0,0,0,0)]
def pmScanW311033_90 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(399023,3,0,0,0,0),(399059,3,0,0,0,0),(399067,3,0,0,0,0),(399079,3,0,0,0,0),(399097,3,0,0,0,0),(399107,3,0,0,0,0),(399137,3,0,0,0,0),(399149,3,0,0,0,0),(399163,3,0,0,0,0),(399173,3,0,0,0,0),(399227,3,0,0,0,0),(399263,3,0,0,0,0),(399277,3,0,0,0,0),(399283,3,0,0,0,0),(399353,3,0,0,0,0),(399389,3,0,0,0,0),(399403,3,0,0,0,0),(399409,3,0,0,0,0),(399433,3,0,0,0,0),(399439,3,0,0,0,0),(399473,3,0,0,0,0),(399493,3,0,0,0,0),(399499,3,0,0,0,0),(399523,3,0,0,0,0),(399557,3,0,0,0,0),(399577,3,0,0,0,0),(399583,3,0,0,0,0),(399587,3,0,0,0,0),(399613,3,0,0,0,0),(399643,3,0,0,0,0),(399647,3,0,0,0,0),(399667,3,0,0,0,0),(399677,3,0,0,0,0),(399689,3,0,0,0,0),(399719,3,0,0,0,0),(399727,3,0,0,0,0),(399739,3,0,0,0,0),(399769,3,0,0,0,0),(399787,3,0,0,0,0),(399793,3,0,0,0,0),(399853,3,0,0,0,0),(399887,3,0,0,0,0),(399899,3,0,0,0,0),(399913,3,0,0,0,0),(399937,3,0,0,0,0),(399979,3,0,0,0,0),(399983,3,0,0,0,0),(399989,3,0,0,0,0)]
def pmScanW311033_91 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(400033,3,0,0,0,0),(400067,3,0,0,0,0),(400069,3,0,0,0,0),(400087,3,0,0,0,0),(400109,3,0,0,0,0),(400123,3,0,0,0,0),(400157,3,0,0,0,0),(400187,3,0,0,0,0),(400199,3,0,0,0,0),(400207,3,0,0,0,0),(400217,3,0,0,0,0),(400237,3,0,0,0,0),(400243,3,0,0,0,0),(400249,3,0,0,0,0),(400277,3,0,0,0,0),(400297,3,0,0,0,0),(400307,3,0,0,0,0),(400313,3,0,0,0,0),(400339,3,0,0,0,0),(400409,3,0,0,0,0),(400417,3,0,0,0,0),(400523,3,0,0,0,0),(400559,3,0,0,0,0),(400579,3,0,0,0,0),(400607,3,0,0,0,0),(400619,3,0,0,0,0),(400643,3,0,0,0,0),(400657,3,0,0,0,0),(400679,3,0,0,0,0),(400703,3,0,0,0,0),(400739,3,0,0,0,0),(400753,3,0,0,0,0),(400759,3,0,0,0,0),(400823,3,0,0,0,0),(400837,3,0,0,0,0),(400853,3,0,0,0,0),(400903,3,0,0,0,0),(400927,3,0,0,0,0),(400943,3,0,0,0,0),(400949,3,0,0,0,0),(400963,3,0,0,0,0),(400997,3,0,0,0,0)]
def pmScanW311033_92 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(401029,3,0,0,0,0),(401039,3,0,0,0,0),(401053,3,0,0,0,0),(401057,3,0,0,0,0),(401069,3,0,0,0,0),(401077,3,0,0,0,0),(401113,3,0,0,0,0),(401119,3,0,0,0,0),(401173,3,0,0,0,0),(401179,3,0,0,0,0),(401209,3,0,0,0,0),(401237,3,0,0,0,0),(401243,3,0,0,0,0),(401279,3,0,0,0,0),(401287,3,0,0,0,0),(401309,3,0,0,0,0),(401329,3,0,0,0,0),(401347,3,0,0,0,0),(401393,3,0,0,0,0),(401407,3,0,0,0,0),(401417,3,0,0,0,0),(401473,3,0,0,0,0),(401477,3,0,0,0,0),(401519,3,0,0,0,0),(401537,3,0,0,0,0),(401539,3,0,0,0,0),(401567,3,0,0,0,0),(401587,3,0,0,0,0),(401593,3,0,0,0,0),(401627,3,0,0,0,0),(401629,3,0,0,0,0),(401669,3,0,0,0,0),(401707,3,0,0,0,0),(401743,3,0,0,0,0),(401809,3,0,0,0,0),(401813,3,0,0,0,0),(401827,3,0,0,0,0),(401839,3,0,0,0,0),(401867,3,0,0,0,0),(401887,3,0,0,0,0),(401903,3,0,0,0,0),(401909,3,0,0,0,0),(401917,3,0,0,0,0),(401939,3,0,0,0,0),(401953,3,0,0,0,0),(401957,3,0,0,0,0),(401959,3,0,0,0,0),(401987,3,0,0,0,0),(401993,3,0,0,0,0)]
def pmScanW311033_93 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(402023,3,0,0,0,0),(402029,3,0,0,0,0),(402037,3,0,0,0,0),(402049,3,0,0,0,0),(402089,3,0,0,0,0),(402107,3,0,0,0,0),(402133,3,0,0,0,0),(402139,3,0,0,0,0),(402197,3,0,0,0,0),(402223,3,0,0,0,0),(402239,3,0,0,0,0),(402253,3,0,0,0,0),(402299,3,0,0,0,0),(402307,3,0,0,0,0),(402313,3,0,0,0,0),(402329,3,0,0,0,0),(402343,3,0,0,0,0),(402359,3,0,0,0,0),(402379,3,0,0,0,0),(402383,3,0,0,0,0),(402419,3,0,0,0,0),(402443,3,0,0,0,0),(402503,3,0,0,0,0),(402517,3,0,0,0,0),(402527,3,0,0,0,0),(402559,3,0,0,0,0),(402583,3,0,0,0,0),(402587,3,0,0,0,0),(402593,3,0,0,0,0),(402757,3,0,0,0,0),(402763,3,0,0,0,0),(402769,3,0,0,0,0),(402797,3,0,0,0,0),(402803,3,0,0,0,0),(402817,3,0,0,0,0),(402847,3,0,0,0,0),(402859,3,0,0,0,0),(402863,3,0,0,0,0),(402869,3,0,0,0,0),(402923,3,0,0,0,0),(402943,3,0,0,0,0),(402947,3,0,0,0,0)]
def pmScanW311033_94 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(403003,3,0,0,0,0),(403037,3,0,0,0,0),(403043,3,0,0,0,0),(403049,3,0,0,0,0),(403057,3,0,0,0,0),(403063,3,0,0,0,0),(403097,3,0,0,0,0),(403133,3,0,0,0,0),(403163,3,0,0,0,0),(403219,3,0,0,0,0),(403253,3,0,0,0,0),(403267,3,0,0,0,0),(403289,3,0,0,0,0),(403309,3,0,0,0,0),(403339,3,0,0,0,0),(403363,3,0,0,0,0),(403387,3,0,0,0,0),(403433,3,0,0,0,0),(403483,3,0,0,0,0),(403499,3,0,0,0,0)]
def pmScanW311033_95 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW311033_96 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanW311033_97 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmScanData311033 : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := [pmScanW311033_0,pmScanW311033_1,pmScanW311033_2,pmScanW311033_3,pmScanW311033_4,pmScanW311033_5,pmScanW311033_6,pmScanW311033_7,pmScanW311033_8,pmScanW311033_9,pmScanW311033_10,pmScanW311033_11,pmScanW311033_12,pmScanW311033_13,pmScanW311033_14,pmScanW311033_15,pmScanW311033_16,pmScanW311033_17,pmScanW311033_18,pmScanW311033_19,pmScanW311033_20,pmScanW311033_21,pmScanW311033_22,pmScanW311033_23,pmScanW311033_24,pmScanW311033_25,pmScanW311033_26,pmScanW311033_27,pmScanW311033_28,pmScanW311033_29,pmScanW311033_30,pmScanW311033_31,pmScanW311033_32,pmScanW311033_33,pmScanW311033_34,pmScanW311033_35,pmScanW311033_36,pmScanW311033_37,pmScanW311033_38,pmScanW311033_39,pmScanW311033_40,pmScanW311033_41,pmScanW311033_42,pmScanW311033_43,pmScanW311033_44,pmScanW311033_45,pmScanW311033_46,pmScanW311033_47,pmScanW311033_48,pmScanW311033_49,pmScanW311033_50,pmScanW311033_51,pmScanW311033_52,pmScanW311033_53,pmScanW311033_54,pmScanW311033_55,pmScanW311033_56,pmScanW311033_57,pmScanW311033_58,pmScanW311033_59,pmScanW311033_60,pmScanW311033_61,pmScanW311033_62,pmScanW311033_63,pmScanW311033_64,pmScanW311033_65,pmScanW311033_66,pmScanW311033_67,pmScanW311033_68,pmScanW311033_69,pmScanW311033_70,pmScanW311033_71,pmScanW311033_72,pmScanW311033_73,pmScanW311033_74,pmScanW311033_75,pmScanW311033_76,pmScanW311033_77,pmScanW311033_78,pmScanW311033_79,pmScanW311033_80,pmScanW311033_81,pmScanW311033_82,pmScanW311033_83,pmScanW311033_84,pmScanW311033_85,pmScanW311033_86,pmScanW311033_87,pmScanW311033_88,pmScanW311033_89,pmScanW311033_90,pmScanW311033_91,pmScanW311033_92,pmScanW311033_93,pmScanW311033_94,pmScanW311033_95,pmScanW311033_96,pmScanW311033_97]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_0 : pmScanWBlockCert 311033 403522 0 pmScanData311033[0]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_1 : pmScanWBlockCert 311033 403522 1 pmScanData311033[1]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_2 : pmScanWBlockCert 311033 403522 2 pmScanData311033[2]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_3 : pmScanWBlockCert 311033 403522 3 pmScanData311033[3]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_4 : pmScanWBlockCert 311033 403522 4 pmScanData311033[4]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_5 : pmScanWBlockCert 311033 403522 5 pmScanData311033[5]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_6 : pmScanWBlockCert 311033 403522 6 pmScanData311033[6]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_7 : pmScanWBlockCert 311033 403522 7 pmScanData311033[7]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_8 : pmScanWBlockCert 311033 403522 8 pmScanData311033[8]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_9 : pmScanWBlockCert 311033 403522 9 pmScanData311033[9]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_10 : pmScanWBlockCert 311033 403522 10 pmScanData311033[10]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_11 : pmScanWBlockCert 311033 403522 11 pmScanData311033[11]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_12 : pmScanWBlockCert 311033 403522 12 pmScanData311033[12]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_13 : pmScanWBlockCert 311033 403522 13 pmScanData311033[13]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_14 : pmScanWBlockCert 311033 403522 14 pmScanData311033[14]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_15 : pmScanWBlockCert 311033 403522 15 pmScanData311033[15]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_16 : pmScanWBlockCert 311033 403522 16 pmScanData311033[16]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_17 : pmScanWBlockCert 311033 403522 17 pmScanData311033[17]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_18 : pmScanWBlockCert 311033 403522 18 pmScanData311033[18]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_19 : pmScanWBlockCert 311033 403522 19 pmScanData311033[19]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_20 : pmScanWBlockCert 311033 403522 20 pmScanData311033[20]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_21 : pmScanWBlockCert 311033 403522 21 pmScanData311033[21]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_22 : pmScanWBlockCert 311033 403522 22 pmScanData311033[22]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_23 : pmScanWBlockCert 311033 403522 23 pmScanData311033[23]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_24 : pmScanWBlockCert 311033 403522 24 pmScanData311033[24]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_25 : pmScanWBlockCert 311033 403522 25 pmScanData311033[25]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_26 : pmScanWBlockCert 311033 403522 26 pmScanData311033[26]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_27 : pmScanWBlockCert 311033 403522 27 pmScanData311033[27]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_28 : pmScanWBlockCert 311033 403522 28 pmScanData311033[28]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_29 : pmScanWBlockCert 311033 403522 29 pmScanData311033[29]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_30 : pmScanWBlockCert 311033 403522 30 pmScanData311033[30]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_31 : pmScanWBlockCert 311033 403522 31 pmScanData311033[31]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_32 : pmScanWBlockCert 311033 403522 32 pmScanData311033[32]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_33 : pmScanWBlockCert 311033 403522 33 pmScanData311033[33]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_34 : pmScanWBlockCert 311033 403522 34 pmScanData311033[34]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_35 : pmScanWBlockCert 311033 403522 35 pmScanData311033[35]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_36 : pmScanWBlockCert 311033 403522 36 pmScanData311033[36]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_37 : pmScanWBlockCert 311033 403522 37 pmScanData311033[37]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_38 : pmScanWBlockCert 311033 403522 38 pmScanData311033[38]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_39 : pmScanWBlockCert 311033 403522 39 pmScanData311033[39]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_40 : pmScanWBlockCert 311033 403522 40 pmScanData311033[40]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_41 : pmScanWBlockCert 311033 403522 41 pmScanData311033[41]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_42 : pmScanWBlockCert 311033 403522 42 pmScanData311033[42]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_43 : pmScanWBlockCert 311033 403522 43 pmScanData311033[43]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_44 : pmScanWBlockCert 311033 403522 44 pmScanData311033[44]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_45 : pmScanWBlockCert 311033 403522 45 pmScanData311033[45]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_46 : pmScanWBlockCert 311033 403522 46 pmScanData311033[46]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_47 : pmScanWBlockCert 311033 403522 47 pmScanData311033[47]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_48 : pmScanWBlockCert 311033 403522 48 pmScanData311033[48]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_49 : pmScanWBlockCert 311033 403522 49 pmScanData311033[49]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_50 : pmScanWBlockCert 311033 403522 50 pmScanData311033[50]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_51 : pmScanWBlockCert 311033 403522 51 pmScanData311033[51]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_52 : pmScanWBlockCert 311033 403522 52 pmScanData311033[52]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_53 : pmScanWBlockCert 311033 403522 53 pmScanData311033[53]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_54 : pmScanWBlockCert 311033 403522 54 pmScanData311033[54]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_55 : pmScanWBlockCert 311033 403522 55 pmScanData311033[55]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_56 : pmScanWBlockCert 311033 403522 56 pmScanData311033[56]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_57 : pmScanWBlockCert 311033 403522 57 pmScanData311033[57]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_58 : pmScanWBlockCert 311033 403522 58 pmScanData311033[58]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_59 : pmScanWBlockCert 311033 403522 59 pmScanData311033[59]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_60 : pmScanWBlockCert 311033 403522 60 pmScanData311033[60]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_61 : pmScanWBlockCert 311033 403522 61 pmScanData311033[61]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_62 : pmScanWBlockCert 311033 403522 62 pmScanData311033[62]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_63 : pmScanWBlockCert 311033 403522 63 pmScanData311033[63]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_64 : pmScanWBlockCert 311033 403522 64 pmScanData311033[64]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_65 : pmScanWBlockCert 311033 403522 65 pmScanData311033[65]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_66 : pmScanWBlockCert 311033 403522 66 pmScanData311033[66]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_67 : pmScanWBlockCert 311033 403522 67 pmScanData311033[67]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_68 : pmScanWBlockCert 311033 403522 68 pmScanData311033[68]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_69 : pmScanWBlockCert 311033 403522 69 pmScanData311033[69]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_70 : pmScanWBlockCert 311033 403522 70 pmScanData311033[70]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_71 : pmScanWBlockCert 311033 403522 71 pmScanData311033[71]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_72 : pmScanWBlockCert 311033 403522 72 pmScanData311033[72]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_73 : pmScanWBlockCert 311033 403522 73 pmScanData311033[73]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_74 : pmScanWBlockCert 311033 403522 74 pmScanData311033[74]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_75 : pmScanWBlockCert 311033 403522 75 pmScanData311033[75]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_76 : pmScanWBlockCert 311033 403522 76 pmScanData311033[76]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_77 : pmScanWBlockCert 311033 403522 77 pmScanData311033[77]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_78 : pmScanWBlockCert 311033 403522 78 pmScanData311033[78]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_79 : pmScanWBlockCert 311033 403522 79 pmScanData311033[79]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_80 : pmScanWBlockCert 311033 403522 80 pmScanData311033[80]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_81 : pmScanWBlockCert 311033 403522 81 pmScanData311033[81]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_82 : pmScanWBlockCert 311033 403522 82 pmScanData311033[82]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_83 : pmScanWBlockCert 311033 403522 83 pmScanData311033[83]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_84 : pmScanWBlockCert 311033 403522 84 pmScanData311033[84]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_85 : pmScanWBlockCert 311033 403522 85 pmScanData311033[85]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_86 : pmScanWBlockCert 311033 403522 86 pmScanData311033[86]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_87 : pmScanWBlockCert 311033 403522 87 pmScanData311033[87]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_88 : pmScanWBlockCert 311033 403522 88 pmScanData311033[88]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_89 : pmScanWBlockCert 311033 403522 89 pmScanData311033[89]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_90 : pmScanWBlockCert 311033 403522 90 pmScanData311033[90]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_91 : pmScanWBlockCert 311033 403522 91 pmScanData311033[91]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_92 : pmScanWBlockCert 311033 403522 92 pmScanData311033[92]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_93 : pmScanWBlockCert 311033 403522 93 pmScanData311033[93]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_94 : pmScanWBlockCert 311033 403522 94 pmScanData311033[94]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_95 : pmScanWBlockCert 311033 403522 95 pmScanData311033[95]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_96 : pmScanWBlockCert 311033 403522 96 pmScanData311033[96]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033_97 : pmScanWBlockCert 311033 403522 97 pmScanData311033[97]! := by
  unfold pmScanWBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScanStoredProof311033All (i : ℕ) (hi : i<98) :
    pmScanWBlockCert 311033 403522 i pmScanData311033[i]! := by
  by_cases h49 : i < 49
  ·
    by_cases h24 : i < 24
    ·
      by_cases h12 : i < 12
      ·
        by_cases h6 : i < 6
        ·
          by_cases h3 : i < 3
          ·
            by_cases h1 : i < 1
            ·
              have hi' : i = 0 := by omega
              subst i
              exact pmScanStoredProof311033_0
            ·
              by_cases h2 : i < 2
              ·
                have hi' : i = 1 := by omega
                subst i
                exact pmScanStoredProof311033_1
              ·
                have hi' : i = 2 := by omega
                subst i
                exact pmScanStoredProof311033_2
          ·
            by_cases h4 : i < 4
            ·
              have hi' : i = 3 := by omega
              subst i
              exact pmScanStoredProof311033_3
            ·
              by_cases h5 : i < 5
              ·
                have hi' : i = 4 := by omega
                subst i
                exact pmScanStoredProof311033_4
              ·
                have hi' : i = 5 := by omega
                subst i
                exact pmScanStoredProof311033_5
        ·
          by_cases h9 : i < 9
          ·
            by_cases h7 : i < 7
            ·
              have hi' : i = 6 := by omega
              subst i
              exact pmScanStoredProof311033_6
            ·
              by_cases h8 : i < 8
              ·
                have hi' : i = 7 := by omega
                subst i
                exact pmScanStoredProof311033_7
              ·
                have hi' : i = 8 := by omega
                subst i
                exact pmScanStoredProof311033_8
          ·
            by_cases h10 : i < 10
            ·
              have hi' : i = 9 := by omega
              subst i
              exact pmScanStoredProof311033_9
            ·
              by_cases h11 : i < 11
              ·
                have hi' : i = 10 := by omega
                subst i
                exact pmScanStoredProof311033_10
              ·
                have hi' : i = 11 := by omega
                subst i
                exact pmScanStoredProof311033_11
      ·
        by_cases h18 : i < 18
        ·
          by_cases h15 : i < 15
          ·
            by_cases h13 : i < 13
            ·
              have hi' : i = 12 := by omega
              subst i
              exact pmScanStoredProof311033_12
            ·
              by_cases h14 : i < 14
              ·
                have hi' : i = 13 := by omega
                subst i
                exact pmScanStoredProof311033_13
              ·
                have hi' : i = 14 := by omega
                subst i
                exact pmScanStoredProof311033_14
          ·
            by_cases h16 : i < 16
            ·
              have hi' : i = 15 := by omega
              subst i
              exact pmScanStoredProof311033_15
            ·
              by_cases h17 : i < 17
              ·
                have hi' : i = 16 := by omega
                subst i
                exact pmScanStoredProof311033_16
              ·
                have hi' : i = 17 := by omega
                subst i
                exact pmScanStoredProof311033_17
        ·
          by_cases h21 : i < 21
          ·
            by_cases h19 : i < 19
            ·
              have hi' : i = 18 := by omega
              subst i
              exact pmScanStoredProof311033_18
            ·
              by_cases h20 : i < 20
              ·
                have hi' : i = 19 := by omega
                subst i
                exact pmScanStoredProof311033_19
              ·
                have hi' : i = 20 := by omega
                subst i
                exact pmScanStoredProof311033_20
          ·
            by_cases h22 : i < 22
            ·
              have hi' : i = 21 := by omega
              subst i
              exact pmScanStoredProof311033_21
            ·
              by_cases h23 : i < 23
              ·
                have hi' : i = 22 := by omega
                subst i
                exact pmScanStoredProof311033_22
              ·
                have hi' : i = 23 := by omega
                subst i
                exact pmScanStoredProof311033_23
    ·
      by_cases h36 : i < 36
      ·
        by_cases h30 : i < 30
        ·
          by_cases h27 : i < 27
          ·
            by_cases h25 : i < 25
            ·
              have hi' : i = 24 := by omega
              subst i
              exact pmScanStoredProof311033_24
            ·
              by_cases h26 : i < 26
              ·
                have hi' : i = 25 := by omega
                subst i
                exact pmScanStoredProof311033_25
              ·
                have hi' : i = 26 := by omega
                subst i
                exact pmScanStoredProof311033_26
          ·
            by_cases h28 : i < 28
            ·
              have hi' : i = 27 := by omega
              subst i
              exact pmScanStoredProof311033_27
            ·
              by_cases h29 : i < 29
              ·
                have hi' : i = 28 := by omega
                subst i
                exact pmScanStoredProof311033_28
              ·
                have hi' : i = 29 := by omega
                subst i
                exact pmScanStoredProof311033_29
        ·
          by_cases h33 : i < 33
          ·
            by_cases h31 : i < 31
            ·
              have hi' : i = 30 := by omega
              subst i
              exact pmScanStoredProof311033_30
            ·
              by_cases h32 : i < 32
              ·
                have hi' : i = 31 := by omega
                subst i
                exact pmScanStoredProof311033_31
              ·
                have hi' : i = 32 := by omega
                subst i
                exact pmScanStoredProof311033_32
          ·
            by_cases h34 : i < 34
            ·
              have hi' : i = 33 := by omega
              subst i
              exact pmScanStoredProof311033_33
            ·
              by_cases h35 : i < 35
              ·
                have hi' : i = 34 := by omega
                subst i
                exact pmScanStoredProof311033_34
              ·
                have hi' : i = 35 := by omega
                subst i
                exact pmScanStoredProof311033_35
      ·
        by_cases h42 : i < 42
        ·
          by_cases h39 : i < 39
          ·
            by_cases h37 : i < 37
            ·
              have hi' : i = 36 := by omega
              subst i
              exact pmScanStoredProof311033_36
            ·
              by_cases h38 : i < 38
              ·
                have hi' : i = 37 := by omega
                subst i
                exact pmScanStoredProof311033_37
              ·
                have hi' : i = 38 := by omega
                subst i
                exact pmScanStoredProof311033_38
          ·
            by_cases h40 : i < 40
            ·
              have hi' : i = 39 := by omega
              subst i
              exact pmScanStoredProof311033_39
            ·
              by_cases h41 : i < 41
              ·
                have hi' : i = 40 := by omega
                subst i
                exact pmScanStoredProof311033_40
              ·
                have hi' : i = 41 := by omega
                subst i
                exact pmScanStoredProof311033_41
        ·
          by_cases h45 : i < 45
          ·
            by_cases h43 : i < 43
            ·
              have hi' : i = 42 := by omega
              subst i
              exact pmScanStoredProof311033_42
            ·
              by_cases h44 : i < 44
              ·
                have hi' : i = 43 := by omega
                subst i
                exact pmScanStoredProof311033_43
              ·
                have hi' : i = 44 := by omega
                subst i
                exact pmScanStoredProof311033_44
          ·
            by_cases h47 : i < 47
            ·
              by_cases h46 : i < 46
              ·
                have hi' : i = 45 := by omega
                subst i
                exact pmScanStoredProof311033_45
              ·
                have hi' : i = 46 := by omega
                subst i
                exact pmScanStoredProof311033_46
            ·
              by_cases h48 : i < 48
              ·
                have hi' : i = 47 := by omega
                subst i
                exact pmScanStoredProof311033_47
              ·
                have hi' : i = 48 := by omega
                subst i
                exact pmScanStoredProof311033_48
  ·
    by_cases h73 : i < 73
    ·
      by_cases h61 : i < 61
      ·
        by_cases h55 : i < 55
        ·
          by_cases h52 : i < 52
          ·
            by_cases h50 : i < 50
            ·
              have hi' : i = 49 := by omega
              subst i
              exact pmScanStoredProof311033_49
            ·
              by_cases h51 : i < 51
              ·
                have hi' : i = 50 := by omega
                subst i
                exact pmScanStoredProof311033_50
              ·
                have hi' : i = 51 := by omega
                subst i
                exact pmScanStoredProof311033_51
          ·
            by_cases h53 : i < 53
            ·
              have hi' : i = 52 := by omega
              subst i
              exact pmScanStoredProof311033_52
            ·
              by_cases h54 : i < 54
              ·
                have hi' : i = 53 := by omega
                subst i
                exact pmScanStoredProof311033_53
              ·
                have hi' : i = 54 := by omega
                subst i
                exact pmScanStoredProof311033_54
        ·
          by_cases h58 : i < 58
          ·
            by_cases h56 : i < 56
            ·
              have hi' : i = 55 := by omega
              subst i
              exact pmScanStoredProof311033_55
            ·
              by_cases h57 : i < 57
              ·
                have hi' : i = 56 := by omega
                subst i
                exact pmScanStoredProof311033_56
              ·
                have hi' : i = 57 := by omega
                subst i
                exact pmScanStoredProof311033_57
          ·
            by_cases h59 : i < 59
            ·
              have hi' : i = 58 := by omega
              subst i
              exact pmScanStoredProof311033_58
            ·
              by_cases h60 : i < 60
              ·
                have hi' : i = 59 := by omega
                subst i
                exact pmScanStoredProof311033_59
              ·
                have hi' : i = 60 := by omega
                subst i
                exact pmScanStoredProof311033_60
      ·
        by_cases h67 : i < 67
        ·
          by_cases h64 : i < 64
          ·
            by_cases h62 : i < 62
            ·
              have hi' : i = 61 := by omega
              subst i
              exact pmScanStoredProof311033_61
            ·
              by_cases h63 : i < 63
              ·
                have hi' : i = 62 := by omega
                subst i
                exact pmScanStoredProof311033_62
              ·
                have hi' : i = 63 := by omega
                subst i
                exact pmScanStoredProof311033_63
          ·
            by_cases h65 : i < 65
            ·
              have hi' : i = 64 := by omega
              subst i
              exact pmScanStoredProof311033_64
            ·
              by_cases h66 : i < 66
              ·
                have hi' : i = 65 := by omega
                subst i
                exact pmScanStoredProof311033_65
              ·
                have hi' : i = 66 := by omega
                subst i
                exact pmScanStoredProof311033_66
        ·
          by_cases h70 : i < 70
          ·
            by_cases h68 : i < 68
            ·
              have hi' : i = 67 := by omega
              subst i
              exact pmScanStoredProof311033_67
            ·
              by_cases h69 : i < 69
              ·
                have hi' : i = 68 := by omega
                subst i
                exact pmScanStoredProof311033_68
              ·
                have hi' : i = 69 := by omega
                subst i
                exact pmScanStoredProof311033_69
          ·
            by_cases h71 : i < 71
            ·
              have hi' : i = 70 := by omega
              subst i
              exact pmScanStoredProof311033_70
            ·
              by_cases h72 : i < 72
              ·
                have hi' : i = 71 := by omega
                subst i
                exact pmScanStoredProof311033_71
              ·
                have hi' : i = 72 := by omega
                subst i
                exact pmScanStoredProof311033_72
    ·
      by_cases h85 : i < 85
      ·
        by_cases h79 : i < 79
        ·
          by_cases h76 : i < 76
          ·
            by_cases h74 : i < 74
            ·
              have hi' : i = 73 := by omega
              subst i
              exact pmScanStoredProof311033_73
            ·
              by_cases h75 : i < 75
              ·
                have hi' : i = 74 := by omega
                subst i
                exact pmScanStoredProof311033_74
              ·
                have hi' : i = 75 := by omega
                subst i
                exact pmScanStoredProof311033_75
          ·
            by_cases h77 : i < 77
            ·
              have hi' : i = 76 := by omega
              subst i
              exact pmScanStoredProof311033_76
            ·
              by_cases h78 : i < 78
              ·
                have hi' : i = 77 := by omega
                subst i
                exact pmScanStoredProof311033_77
              ·
                have hi' : i = 78 := by omega
                subst i
                exact pmScanStoredProof311033_78
        ·
          by_cases h82 : i < 82
          ·
            by_cases h80 : i < 80
            ·
              have hi' : i = 79 := by omega
              subst i
              exact pmScanStoredProof311033_79
            ·
              by_cases h81 : i < 81
              ·
                have hi' : i = 80 := by omega
                subst i
                exact pmScanStoredProof311033_80
              ·
                have hi' : i = 81 := by omega
                subst i
                exact pmScanStoredProof311033_81
          ·
            by_cases h83 : i < 83
            ·
              have hi' : i = 82 := by omega
              subst i
              exact pmScanStoredProof311033_82
            ·
              by_cases h84 : i < 84
              ·
                have hi' : i = 83 := by omega
                subst i
                exact pmScanStoredProof311033_83
              ·
                have hi' : i = 84 := by omega
                subst i
                exact pmScanStoredProof311033_84
      ·
        by_cases h91 : i < 91
        ·
          by_cases h88 : i < 88
          ·
            by_cases h86 : i < 86
            ·
              have hi' : i = 85 := by omega
              subst i
              exact pmScanStoredProof311033_85
            ·
              by_cases h87 : i < 87
              ·
                have hi' : i = 86 := by omega
                subst i
                exact pmScanStoredProof311033_86
              ·
                have hi' : i = 87 := by omega
                subst i
                exact pmScanStoredProof311033_87
          ·
            by_cases h89 : i < 89
            ·
              have hi' : i = 88 := by omega
              subst i
              exact pmScanStoredProof311033_88
            ·
              by_cases h90 : i < 90
              ·
                have hi' : i = 89 := by omega
                subst i
                exact pmScanStoredProof311033_89
              ·
                have hi' : i = 90 := by omega
                subst i
                exact pmScanStoredProof311033_90
        ·
          by_cases h94 : i < 94
          ·
            by_cases h92 : i < 92
            ·
              have hi' : i = 91 := by omega
              subst i
              exact pmScanStoredProof311033_91
            ·
              by_cases h93 : i < 93
              ·
                have hi' : i = 92 := by omega
                subst i
                exact pmScanStoredProof311033_92
              ·
                have hi' : i = 93 := by omega
                subst i
                exact pmScanStoredProof311033_93
          ·
            by_cases h96 : i < 96
            ·
              by_cases h95 : i < 95
              ·
                have hi' : i = 94 := by omega
                subst i
                exact pmScanStoredProof311033_94
              ·
                have hi' : i = 95 := by omega
                subst i
                exact pmScanStoredProof311033_95
            ·
              by_cases h97 : i < 97
              ·
                have hi' : i = 96 := by omega
                subst i
                exact pmScanStoredProof311033_96
              ·
                have hi' : i = 97 := by omega
                subst i
                exact pmScanStoredProof311033_97

set_option maxRecDepth 4096 in
theorem pmScan1Row311033Checked : pmScan1Row 311033 = true := by
  have htop : pmScan1Top 311033 = 403522 := by decide +kernel
  apply pmScan1StoredRowSound (t := 311033) (ht := by omega)
    (htop := by rw [htop]; omega) (D := fun i => pmScanData311033[i]!)
  rw [htop]
  exact pmScanStoredProof311033All
#print axioms pmScan1Row311033Checked

theorem pmScan1Band310900Checked : (List.range' 310900 175).all pmScan1Row = true := by
  apply pmScan1AdmissibleBandSound (hlo := by omega) (hhi := by omega)
  intro t ht
  rw [pmScanBandScan1TKeys] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h|h|h|h <;> subst t
  · exact pmScan1Row310987Checked
  · exact pmScan1Row311009Checked
  · exact pmScan1Row311027Checked
  · exact pmScan1Row311033Checked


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

theorem pmScan1AbstractTop (cut : (ℕ→Bool)→ℕ) (t : ℕ) :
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
       min 653999 (min (17*A/(8*(A-B))) (cut (pmScan1Test t)))) := by
  rfl

set_option maxHeartbeats 400000 in
theorem pmScan1FreezeAbstract (lo len : ℕ) (hl : lo=310900) (hn : len=175) (cut : (ℕ→Bool)→ℕ)
    (hk : ∀ t, (let a : ℕ := 1296*(1307-1)
     let b : ℕ := 1295*1307
     let test (s v : ℕ) : Bool :=
       let f := a*(s-1)*(v-1)
       let e := f-b*s*v
       let h := 2*f/e
       decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
     let A := a*(t-1)
     let B := b*t
     min 653999 (min (17*A/(8*(A-B))) (cut (test t)))) = pmScan1Top t)
    (hyp : ∀ t ∈ List.range' 310900 175, pmScanPrimeGate t →
      ∀ u ∈ List.range' (t+1) (pmScan1Top t-t), pmScanPrimeGate u →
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
  have ht' : t∈List.range' 310900 175 := by simpa only [hl,hn] using ht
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
      have hu' : u ∈ List.range' (t+1) (pmScan1Top t-t) := by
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
theorem pmScan1FreezeBridge
    (hyp : ∀ t ∈ List.range' 310900 175, pmScanPrimeGate t →
      ∀ u ∈ List.range' (t+1) (pmScan1Top t-t), pmScanPrimeGate u →
        pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true) :
∀ bits : ℕ, bits = 26 →
∀ lo len : ℕ, lo = 310900 → len = 175 →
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
  have hcut : cut=pmScan1Cut := by
    unfold cut pmScan1Cut
    rw [hb]
  have htop := fun t => (pmScan1AbstractTop cut t).trans (by
    rw [hcut])
  exact pmScan1FreezeAbstract lo len hl hn cut htop hyp

#print axioms pmScanCellRawEq
#print axioms pmScan1AbstractTop
#print axioms pmScan1FreezeAbstract
#print axioms pmScan1FreezeBridge

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan1Band310900ExactFromRow
    (hBand : (List.range' 310900 175).all pmScan1Row = true) :
∀ bits : ℕ, bits = 26 →
∀ lo len : ℕ, lo = 310900 → len = 175 →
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
:= by
  apply pmScan1FreezeBridge
  intro t ht hp u hu hpu
  have hr := List.all_eq_true.mp hBand t ht
  unfold pmScan1Row at hr
  simp only [decide_eq_true hp,Bool.not_true,Bool.false_or] at hr
  have hh := List.all_eq_true.mp hr u hu
  simpa only [decide_eq_true hpu,Bool.not_true,Bool.false_or] using hh

#print axioms pmScan1Band310900ExactFromRow
