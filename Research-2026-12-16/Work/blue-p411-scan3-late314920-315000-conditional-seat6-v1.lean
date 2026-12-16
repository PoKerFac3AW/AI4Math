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



def pmScanStoredPacked (t : ℕ) (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  pmScanPackedCell (1692576*(t-1)*(p.1-1)) (1692565*t*p.1) p.1
    p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

theorem pmScanStoredPackedSound (t : ℕ) (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : pmScanStoredPacked t p = true) :
    pmScanInner (1692576*(t-1)*(p.1-1)) (1692565*t*p.1) p.1 = true :=
  pmScanPackedCellSound _ _ _ _ _ _ _ _ h


def pmScan1Row (t : ℕ) : Bool :=
  !(decide (pmScanPrimeGate t)) ||
  ((List.range' (t+1) (pmScan1Top t-t)).all fun u =>
    !(decide (pmScanPrimeGate u)) ||
      pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u)


theorem pmScan1AdmissibleBandSound (lo len : ℕ) (hlo : 310200≤lo)
    (hhi : lo+len≤315000)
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

set_option maxHeartbeats 400000 in
theorem scan3_premature_upper_block (t u : ℕ) (htl : 313200≤t) (hth : t≤315000)
    (hul : 374000≤u) (huh : u≤376000) : GateNonStrict t u := by
  exact rejectBox (tl:=313200) (th:=315000) (ul:=374000) (uh:=376000) (kmin:=5) (kmax:=5)
    (by decide) (by decide) htl hth hul huh (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 400000 in
theorem scan3_uniform_tail (t u : ℕ) (htl : 313200≤t) (hth : t≤315000)
    (hul : 380500≤u) (huh : u≤400000) : GateNonStrict t u := by
  by_cases h0 : u≤384000
  · exact rejectBox (tl:=313200) (th:=315000) (ul:=380500) (uh:=384000) (kmin:=4) (kmax:=4)
        (by decide) (by decide) htl hth hul h0 (by decide +kernel) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h1 : u≤390000
  · exact rejectBox (tl:=313200) (th:=315000) (ul:=384000) (uh:=390000) (kmin:=4) (kmax:=4)
        (by decide) (by decide) htl hth (by omega) h1 (by decide +kernel) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact rejectBox (tl:=313200) (th:=315000) (ul:=390000) (uh:=400000) (kmin:=3) (kmax:=4)
        (by decide) (by decide) htl hth (by omega) huh (by decide +kernel) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end BlueP411Boxes





theorem pmScanInner_of_NonStrictGate (t u : ℕ) (hh : BlueP411Boxes.GateNonStrict t u) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  unfold pmScanInner
  apply ite_eq_right
  intro hg
  exact (not_lt_of_ge hh) hg.2.2.1


set_option maxHeartbeats 400000 in
theorem pmScan3AllCertifiedBox0 (t u : ℕ) (htl : 313200≤t) (hth : t≤315000)
    (hul : 374000≤u) (huh : u≤377700) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  apply pmScanInner_of_NonStrictGate
  exact BlueP411Boxes.rejectBox (tl:=313200) (th:=315000) (ul:=374000) (uh:=377700) (kmin:=5) (kmax:=5)
    (by decide) (by decide) htl hth hul huh (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


set_option maxHeartbeats 400000 in
theorem pmScan3AllCertifiedBox1 (t u : ℕ) (htl : 313200≤t) (hth : t≤315000)
    (hul : 380400≤u) (huh : u≤397100) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  apply pmScanInner_of_NonStrictGate
  exact BlueP411Boxes.rejectBox (tl:=313200) (th:=315000) (ul:=380400) (uh:=397100) (kmin:=4) (kmax:=4)
    (by decide) (by decide) htl hth hul huh (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


set_option maxHeartbeats 400000 in
theorem pmScan3AllCertifiedBox2 (t u : ℕ) (htl : 313200≤t) (hth : t≤315000)
    (hul : 397100≤u) (huh : u≤400000) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  apply pmScanInner_of_NonStrictGate
  exact BlueP411Boxes.rejectBox (tl:=313200) (th:=315000) (ul:=397100) (uh:=400000) (kmin:=3) (kmax:=4)
    (by decide) (by decide) htl hth hul huh (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


def pmScan3AllSkipU (u : ℕ) : Prop :=
    (374000≤u ∧ u≤377700) ∨ (380400≤u ∧ u≤400000)

theorem pmScan3AllSkipSound (t u : ℕ) (htl : 313200≤t) (hth : t≤315000)
    (hs : pmScan3AllSkipU u) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  rcases hs with h|h
  · exact pmScan3AllCertifiedBox0 t u htl hth h.1 h.2
  by_cases hw : u≤397100
  · exact pmScan3AllCertifiedBox1 t u htl hth h.1 hw
  · exact pmScan3AllCertifiedBox2 t u htl hth (by omega) h.2

namespace BlueP411SparseU
def slabIndex (u : Nat) : Nat := (u-309000)/1000
def scan3Allowed (k : Nat) : Prop := 4≤k ∧ k≤64 ∨ 68≤k ∧ k≤71
theorem scan3_relevant (u : Nat) (hlo : 313200<u) (hhi : u≤400000)
    (h : ¬((374000≤u ∧ u≤377700) ∨ (380400≤u ∧ u≤400000))) :
    scan3Allowed (slabIndex u) := by
  unfold scan3Allowed slabIndex
  omega

end BlueP411SparseU


def pmScan3ResidualKey (t top u : ℕ) : Bool :=
  decide (t<u ∧ u≤top ∧ ¬((374000≤u ∧ u≤377700) ∨ (380400≤u ∧ u≤400000)))

def pmScan3ResidualBlockCert (keys : ℕ→List ℕ) (t top i : ℕ)
    (data : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Prop :=
  data.map Prod.fst = (keys i).filter (pmScan3ResidualKey t top) ∧
    data.all (pmScanStoredPacked t) = true

theorem pmScan3ResidualBlockCell (keys : ℕ→List ℕ) (t top i : ℕ)
    (data : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (h : pmScan3ResidualBlockCert keys t top i data)
    (u : ℕ) (hu : u ∈ keys i) (hlt : t<u) (hle : u≤top)
    (hskip : ¬pmScan3AllSkipU u) :
    pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true := by
  unfold pmScan3ResidualBlockCert at h
  have hgood : pmScan3ResidualKey t top u = true := by
    apply decide_eq_true
    exact ⟨hlt,hle,hskip⟩
  have hm : u ∈ (keys i).filter (pmScan3ResidualKey t top) :=
    List.mem_filter.mpr ⟨hu,hgood⟩
  rw [←h.1] at hm
  obtain ⟨c,hc,hkeys⟩ := List.mem_map.mp hm
  rw [←hkeys]
  exact pmScanStoredPackedSound t c (List.all_eq_true.mp h.2 c hc)

set_option maxHeartbeats 400000 in
theorem pmScan3ResidualRowSoundHint (keys : ℕ→List ℕ)
    (hU : ∀ u, 309000≤u → u<406904 → pmScanPrimeGate u →
      u ∈ keys ((u-309000)/1000))
    (t : ℕ) (hlo : 313200≤t) (hhi : t≤315000) (htop : pmScan1Top t≤400000)
    (data : ℕ→List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hCert : ∀ i, BlueP411SparseU.scan3Allowed i → i<98 →
      pmScan3ResidualBlockCert keys t (pmScan1Top t) i (data i)) :
    pmScan1Row t = true := by
  unfold pmScan1Row
  rw [Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro u hu
  obtain ⟨i,hilen,heq⟩ := List.mem_range'.mp hu
  simp only [Nat.one_mul] at heq
  have hul : t < u := by omega
  have huh : u ≤ pmScan1Top t := by omega
  by_cases hskip : pmScan3AllSkipU u
  · rw [Bool.or_eq_true]
    exact Or.inr (pmScan3AllSkipSound t u hlo hhi hskip)
  by_cases hp : pmScanPrimeGate u
  · set j := (u-309000)/1000 with hje
    have hj : j < 98 := by omega
    have ha : BlueP411SparseU.scan3Allowed j :=
      BlueP411SparseU.scan3_relevant u (by omega) (by omega) hskip
    have hm : u ∈ keys j := hU u (by omega) (by omega) hp
    rw [Bool.or_eq_true]
    exact Or.inr (pmScan3ResidualBlockCell keys t _ j _ (hCert j ha hj) u hm hul huh hskip)
  · simp [hp]

#print axioms pmScan3ResidualRowSoundHint


abbrev pmScan3ExactSharedU : Prop :=
let data : List (ℕ × ℕ) := [
(43,2647888526407375467577448817107185171393800866204724505313576262927357751429219962443699254564198995301672023624492541118224806919),
(43,2674838337278742810661518379322986173150698414829349658783361866764652797301677959270632248721577889570994512649865453647086775315),
(46,2784887823152100741048399429987526441756310472332423099344732149759471792885756683141518314207767135831609487350612614621063553438209567753),
(52,3318288254191647606192171571436555731872432224834795977736408798103019497508509441142327061941411859364185905986190170281395102057072731170998053103389924359),
(53,3425413185133876977971391584428142477515598122070149326220533612904631317008530868828314110143148212236406543260514447865056769031892922549988101062639194481667),
(47,2947243618789331036410868000630291523008034264671253928675169209466375109767727925240877680711255571430288816058393708811705261753999176035331),
(46,2843182748839981613552626608715871220814725694616047552650290399298492135159980322622831149703364108936968451969526327385139064405071270925),
(52,3210888116440143825740226772596240913718495944935852172253245025594414735587620592573801443336288146430134012329780883229212450143621396530863560537146426371),
(49,3084104462029500027507824108731685456181583519096103466481894094155698263194688756290451327502426334792844584145842843806468052710818519466728537117),
(45,2782140846426607339464314602436836506994709087076699475314920593493735682028860876662573146138362731058218239764985846290996306883140615),
(53,3411636655900701034074344201976593408886120692262686553787499734363804538272971721197289126952041814198301520065497282873536030794521239708271643337586713334811),
(44,2644866622058388292162654331757527575097204807978872225726542448935716327637934934101859869483829461768049019403345477919319878835209),
(46,2860626905760049953725451496708905596993411983728691612887872504425197080839631979512332361832783797831402892996404547573628190374379951121),
(56,3685416413078641259772609926662337128395770470707186716135419773820674463539640445267149845082489821992123458774407424295754007117126019894157601468878743465315410129929),
(46,2872278983860254130706199444776507942112256285929580017825771271005171643651140199475499499410333194169159737367967933736377161460694936579),
(52,3284762142869630872378139674003712199935387171390531657803432746648230421209636077384846087783703479720061243752039785386425668139584907028937002451809143861),
(50,3196576753121370592492386841364042527036265172749504993210472545355152901667021189374163189786999562899898601070149946334767319472325637210623330774035),
(46,2889796988298054761573453508548928218567658856654400184268310710994677923910054072788269489552153396805332381138319092640363173073021625367),
(52,3298137216793586300459647825034620589159912307334896666627024063259816916623967925978518117029657917663242992937208494191899258122903045372990102388624874513),
(41,2375351804875542761393088051171342253219024227256865766706452811028578163297712789992518777731363598532853898631096367647781),
(52,3351853633551792821763386280319241442314566428840023002844555579235778540547341577737422893754048459156234690587162878219407564309976331372230326811758717961),
(55,3591791907559615091658385550330203366781569546242805767225995626383425538560384947045512152589152715967381122889494179675984040838711222411747232084204734914067713041),
(53,3432231048945076276416848207142318566070644739604017959103519764542527170644390005831372091810591583240568718868819420393124517165073963480547571325481652349965),
(41,2566670551215405219524631306191372192063931306062426438818053718694258920496494229182396226298792829654434564071292692141065),
(49,3115401252365099704816070424636428819402493291341635282611577875743195998019775954148600100951672251881052963230528439325740656328765295773992645655),
(46,2872324511026194753750221700999567278928348233111887133703887554696832640263780983122332388205411829357831912636485454455135518740368639019),
(50,3196464266342978458991970151151660528810701781613896664912425599206491087544054806741712419385422708915507346439920685969009775082842812507005576573961),
(52,3318301379695810429061533462847072998256744857322106016032536240851959753288002825376725477413117020578103555142770953776665250089722242797958273509289442363),
(48,3048433554912467374742308709362234281136341783714056838912570596014619137167747417911878727255537802319180377854203859971476191662476373909347341),
(48,3048493068330775060249388591072540160461252342697960545533587305643983552126559381005230979090395829394592308651307591793141825006480419128990747),
(43,2599165948738337493114987869609964798179395937381979127259010962057774923325565331063460345751324375248161409527687828591806039063),
(54,3444192263882626372395072062605844399011970255981404115170634396996795891442670487698042206654490050763308574316087542351542420381654388539856520189285654359731207),
(49,3071617467816674846646445361037272315521979407809930437270488962076262692172183988461436157837502674837914845110753159023746590765823769460520051729),
(43,2680412480071885274152640102234401025199762129926325061145132058170987133179235558093214470828654476450293442491410689556390919205),
(43,2702111017428801726661906137119824338263260893361080705583287610978738493932847507095551751785903641011969554441226068326668604435),
(53,3391028842089237228484349219486827524791014527759354779362189357236945343285486149837216605879209704272902194015764410666602119217756938645793996529882851482641),
(46,2849008815554435135403313941774737149412691120972287788051638060441605174665157148282258998059354392339343625662371490813626823276997164051),
(47,2810167581817058281096285132447888578241207042491245490117848825110314961344463248254156342377228163671541711963632444748326483205011700493325),
(47,2959169673837264009909779324285771280114901026084697423582660610637790118154929763864447479409432120329558817935167764895787936073885519242243),
(42,2617590287397291899509979276178032681631940869346876921174814627263900290072758733225096207956729345235236316171384552661494801),
(53,3322360707884559405132870770203992672232904139920481193021655597915484566638859169044258811375175993636855673291426205887498616021794715043280220318887180282919),
(49,3090347923235826073089256163758371217222644409313701255689555455723799389646101274083491565752690470123461910116806122546344772100595613829805671427),
(46,2790793509838707511832961930556300301392283525893633198723015148777409274875157286657222533454317830812500961694260008339644932731301844015),
(47,2899510614859409129135583444628748264575960938324307400891304248179355251203503033263900654316760843540231695810231004009052741520722381286407),
(40,2370192950772207370030634417221692463076037994017940747971594443024921503190938858339317434815216696979539413813655823407),
(54,3507609385402511360575630556140893921539626957036770819162791118497423815716860401578404063717548476885143857859622551877455042330928155033551826809133700435958791),
(46,2819975021147777773223552196033218339845593247729867468726171197295833873224927513213347502800671770532458425002430564185121854066908996615),
(40,2521644537262372812343140075709259294259582605203098188054985724871504697355983994894730946731374655675204377277738556439),
(57,3766289048498462362728822994422796890704912274649047168188814044309863811500758292910871898336985267606532395499177057638846221782637110344334141561744226244448591474140207),
(49,3121656985534135370250563723100428649909980586788079074820501158743076252611571766247932883209988807640487446794322991576690211074375881856994321477),
(41,2551025526418996229719451297373098162454395416065511923251763311971092756138531147643852327434472019168562823520248392645659),
(43,2680491884392001879357200954412948799695620218259282941364112949252801472545859227626355156574694109749483461643670137193628720135),
(46,2889785703608225495118047573283719748514527777331546797099563190277002220285288308756078407619883976346471127726672392094017266071737742339),
(45,2805032170094102505903947110428922674106077035362331296610676283873807010812180863577012974840511356399337534512832565837451282397320195),
(50,3164560038993872833104307564777599355649525631102210867108923675348522598405397490817491822812851957182304013639851481893767956867205724418257504455697),
(47,2971089806091008289153319656338797135566474663073601975374668410622234924505981203766037186988040923368043813588115221693363184287720378799131),
(52,3298143686810852716018267799682925871013495438089425573426130229102355339269472210946126182532756367518538973869673983216351787374730320385869610454929654787),
(53,3342921496166562539686400697487045079102061548480479515722066530522672655307305828508665466742391730153297512737583930738881972658572194798114456223614736813069),
(47,2851760075995263827827713716397158647938323793569282593956911896013104799843404565577334834849386617324317455144912313658040893049189210016775),
(40,2390391360816277409897624772036901551227711117065159870965077136318394897104067149012791326687166399613554317165681765405),
(43,2702163943257617246170652770578052419802953278135535603811282439851604441318751253297448928406610692882967695716346535887472974855),
(41,2452874813801495562672741588843144955852554878611629420908182877356098161681557892126027911290999892953154517797499013440515),
(48,2920261970898510657270921654419917586669180082052921925769673047303648167518230106310979667853400161960639926711013488091700367228094642079732763),
(50,3132580773582929994612381809404887486997313069654016919781103064174168960512284652964377623185294843944727321653617418949231631698014067562018163966989),
(44,2772572058591651275104017089768985665736365049469926797846832372088945547196038278183120941139853316634103666151841760103554545110023),
(50,3177384243022107688838774734822805008570516901067108914643146761911462939959142292238172452446284089857036268804585367765559711484706701405556717941769),
(58,3856657327109879782991031042472673081050023560468947133502234696577190013209068626597189823531052428320926236204118003058783429367859708061780638206617366499658566961231590417),
(50,3100582869281518431116292469258869290922959885591826118407961329886346164802045019699609545763868469396521543793689089558836820771930415870249419154435),
(43,2707526243167662177903616138941186727352700398022607481515392902846884526367506524747666565406214575674249790324125373210335218747),
(44,2766999605295596815549473175098239260777301047241863407897828430741611661425729163953194895439434275430414171247651716416773817392147),
(56,3685416497488340938468154551186034720082139487367436868421944527915179032773733786028404531730248762009878184062940621603071097776929287794241956129944681687653702185991),
(44,2711492004792727443154640611048359275718758014311563724032003506736994128302747556385523521562003321545061337978915376114755133625391),
(47,2810161721557781048510602660680352450026116250522633748975038830306000884724641163820223365938381278967515586974399426718038523814224361198611),
(42,2591122261456009422219843792969012048526086979746310663905344755286279026151577211139825718758340675812688295123162734208783363),
(46,2860683734636498641814398525433253210162936752580900957384190412473776742230916245331071638613811590894510793467518025160647417890536977431),
(49,2871672976290488155132870254664519336670608790317593037766256613423948989627975172012639814168923686206895747736505711444825164781164912431198139409),
(44,2766907485767318463234979078502158371161845895290708213784576409826315992934103292155652869983573504968885837012464932019637094214669),
(49,3102908172918864918575939755146953387770800499637809430348590502152181826938575995518697502723281979506526786431628260006526490767657335359647292433),
(43,2647983816728697721653781354253115720311312516181911620081261190637956526381156844320206984655838322993800982645529293097257712647),
(40,2365159310811893115824850005504569587164347389792821542053667464727697842209837346543739211700398232125840035934668688393),
(52,3318203082071287795712148915294183760384115687993553943560317208924864051377696649832535609501915771722319929696741544679104066931736158123513883161846111235),
(49,3090360153448692048985402062892060261570047909991088267207359970389705796300169482389461300551389575458532534063300867626390114271977219400873872427),
(44,2772517841332207629369790424646933800770816256278302140157195094693448693940378270082586233716682634835325952213349936980785298951177),
(58,3802500907309557651380440187693201120813901552495853752050011089988835236594574291454886501571036684873768077203959191465128530076226368500148659146744117071309591072272870433),
(49,3115217997721249377466150033038269332818839826935908694560277014926710181502202138365437730380867425485359868286557593061365776179416866724561040391),
(43,2691343799858869125891960582152958817200026660589054869304394726165651480713974420217305025118842337432691966821983864904773291015),
(44,2661573066621382147249961778848534455989961276100671249087621885621390715315635107737359894015759559670224859624315526755353113947159),
(48,3042366114543124862626211477795334720986294824324810950774474515909476862993861862340336609317265994788901468848718342284410001526822906966879261),
(49,3009109175854783016672874465442971107632902115299082905344571025193195223734853670674612083388118551760790540649855475103151104475040390637717349413),
(49,3090390668987528670358864381291457583603838677247879109908370878438591826657231550827774489279131801306702138707520857666011911990973365532595614743),
(48,3017977529556599769841811284427631698644211937904785069735735619716810681073031397588818787604601012933372361844346128238494014637053647699110935),
(42,2638780305612844662048961882084984359758694942269204811737241486001884768922892639532830982519793016982558066646297182626450465),
(49,3102908119313129288274564927671684452373837641853044768415572226734752137858682803849728966757994522829200497189086751773104999658036854335130868765),
(42,2506517401109906597191663688268194262660286715677184725882566042215227905323448113709292155075911146415620092125291655843574807),
(43,2691322651156582712316314006833790129989385396710040057212418013908742209218476138461453776379746254400001288243127652828776010755),
(44,2728182282539673762992533554159609681234867306956660772577578369255570089822689783488427241589266687446985452539985092250415179777033),
(49,3115401234473305908707908149811606099376009247747909132408725811422959165148867779693317352565636773584416089948635228216620111377945508121685300253),
(40,2203586300240898367896175945764814360501065640718634379730823403665732899597333784649064904564225124453695363065412873229)
]
∀ u : ℕ, 309000≤u → u<406904 →
    (¬5 ∣ u-1 ∧ ¬7 ∣ u-1 ∧ ¬37 ∣ u-1 ∧ ¬1307 ∣ u-1 ∧ u.Prime) →
    let i := (u-309000)/1000
    let c := data[i]!
    u ∈ (List.range c.1).map (fun j => 309000+1000*i + Nat.shiftRight c.2 (10*j) % 1024)

def pmScan3SharedUData : List (ℕ × ℕ) := [
(43,2647888526407375467577448817107185171393800866204724505313576262927357751429219962443699254564198995301672023624492541118224806919),
(43,2674838337278742810661518379322986173150698414829349658783361866764652797301677959270632248721577889570994512649865453647086775315),
(46,2784887823152100741048399429987526441756310472332423099344732149759471792885756683141518314207767135831609487350612614621063553438209567753),
(52,3318288254191647606192171571436555731872432224834795977736408798103019497508509441142327061941411859364185905986190170281395102057072731170998053103389924359),
(53,3425413185133876977971391584428142477515598122070149326220533612904631317008530868828314110143148212236406543260514447865056769031892922549988101062639194481667),
(47,2947243618789331036410868000630291523008034264671253928675169209466375109767727925240877680711255571430288816058393708811705261753999176035331),
(46,2843182748839981613552626608715871220814725694616047552650290399298492135159980322622831149703364108936968451969526327385139064405071270925),
(52,3210888116440143825740226772596240913718495944935852172253245025594414735587620592573801443336288146430134012329780883229212450143621396530863560537146426371),
(49,3084104462029500027507824108731685456181583519096103466481894094155698263194688756290451327502426334792844584145842843806468052710818519466728537117),
(45,2782140846426607339464314602436836506994709087076699475314920593493735682028860876662573146138362731058218239764985846290996306883140615),
(53,3411636655900701034074344201976593408886120692262686553787499734363804538272971721197289126952041814198301520065497282873536030794521239708271643337586713334811),
(44,2644866622058388292162654331757527575097204807978872225726542448935716327637934934101859869483829461768049019403345477919319878835209),
(46,2860626905760049953725451496708905596993411983728691612887872504425197080839631979512332361832783797831402892996404547573628190374379951121),
(56,3685416413078641259772609926662337128395770470707186716135419773820674463539640445267149845082489821992123458774407424295754007117126019894157601468878743465315410129929),
(46,2872278983860254130706199444776507942112256285929580017825771271005171643651140199475499499410333194169159737367967933736377161460694936579),
(52,3284762142869630872378139674003712199935387171390531657803432746648230421209636077384846087783703479720061243752039785386425668139584907028937002451809143861),
(50,3196576753121370592492386841364042527036265172749504993210472545355152901667021189374163189786999562899898601070149946334767319472325637210623330774035),
(46,2889796988298054761573453508548928218567658856654400184268310710994677923910054072788269489552153396805332381138319092640363173073021625367),
(52,3298137216793586300459647825034620589159912307334896666627024063259816916623967925978518117029657917663242992937208494191899258122903045372990102388624874513),
(41,2375351804875542761393088051171342253219024227256865766706452811028578163297712789992518777731363598532853898631096367647781),
(52,3351853633551792821763386280319241442314566428840023002844555579235778540547341577737422893754048459156234690587162878219407564309976331372230326811758717961),
(55,3591791907559615091658385550330203366781569546242805767225995626383425538560384947045512152589152715967381122889494179675984040838711222411747232084204734914067713041),
(53,3432231048945076276416848207142318566070644739604017959103519764542527170644390005831372091810591583240568718868819420393124517165073963480547571325481652349965),
(41,2566670551215405219524631306191372192063931306062426438818053718694258920496494229182396226298792829654434564071292692141065),
(49,3115401252365099704816070424636428819402493291341635282611577875743195998019775954148600100951672251881052963230528439325740656328765295773992645655),
(46,2872324511026194753750221700999567278928348233111887133703887554696832640263780983122332388205411829357831912636485454455135518740368639019),
(50,3196464266342978458991970151151660528810701781613896664912425599206491087544054806741712419385422708915507346439920685969009775082842812507005576573961),
(52,3318301379695810429061533462847072998256744857322106016032536240851959753288002825376725477413117020578103555142770953776665250089722242797958273509289442363),
(48,3048433554912467374742308709362234281136341783714056838912570596014619137167747417911878727255537802319180377854203859971476191662476373909347341),
(48,3048493068330775060249388591072540160461252342697960545533587305643983552126559381005230979090395829394592308651307591793141825006480419128990747),
(43,2599165948738337493114987869609964798179395937381979127259010962057774923325565331063460345751324375248161409527687828591806039063),
(54,3444192263882626372395072062605844399011970255981404115170634396996795891442670487698042206654490050763308574316087542351542420381654388539856520189285654359731207),
(49,3071617467816674846646445361037272315521979407809930437270488962076262692172183988461436157837502674837914845110753159023746590765823769460520051729),
(43,2680412480071885274152640102234401025199762129926325061145132058170987133179235558093214470828654476450293442491410689556390919205),
(43,2702111017428801726661906137119824338263260893361080705583287610978738493932847507095551751785903641011969554441226068326668604435),
(53,3391028842089237228484349219486827524791014527759354779362189357236945343285486149837216605879209704272902194015764410666602119217756938645793996529882851482641),
(46,2849008815554435135403313941774737149412691120972287788051638060441605174665157148282258998059354392339343625662371490813626823276997164051),
(47,2810167581817058281096285132447888578241207042491245490117848825110314961344463248254156342377228163671541711963632444748326483205011700493325),
(47,2959169673837264009909779324285771280114901026084697423582660610637790118154929763864447479409432120329558817935167764895787936073885519242243),
(42,2617590287397291899509979276178032681631940869346876921174814627263900290072758733225096207956729345235236316171384552661494801),
(53,3322360707884559405132870770203992672232904139920481193021655597915484566638859169044258811375175993636855673291426205887498616021794715043280220318887180282919),
(49,3090347923235826073089256163758371217222644409313701255689555455723799389646101274083491565752690470123461910116806122546344772100595613829805671427),
(46,2790793509838707511832961930556300301392283525893633198723015148777409274875157286657222533454317830812500961694260008339644932731301844015),
(47,2899510614859409129135583444628748264575960938324307400891304248179355251203503033263900654316760843540231695810231004009052741520722381286407),
(40,2370192950772207370030634417221692463076037994017940747971594443024921503190938858339317434815216696979539413813655823407),
(54,3507609385402511360575630556140893921539626957036770819162791118497423815716860401578404063717548476885143857859622551877455042330928155033551826809133700435958791),
(46,2819975021147777773223552196033218339845593247729867468726171197295833873224927513213347502800671770532458425002430564185121854066908996615),
(40,2521644537262372812343140075709259294259582605203098188054985724871504697355983994894730946731374655675204377277738556439),
(57,3766289048498462362728822994422796890704912274649047168188814044309863811500758292910871898336985267606532395499177057638846221782637110344334141561744226244448591474140207),
(49,3121656985534135370250563723100428649909980586788079074820501158743076252611571766247932883209988807640487446794322991576690211074375881856994321477),
(41,2551025526418996229719451297373098162454395416065511923251763311971092756138531147643852327434472019168562823520248392645659),
(43,2680491884392001879357200954412948799695620218259282941364112949252801472545859227626355156574694109749483461643670137193628720135),
(46,2889785703608225495118047573283719748514527777331546797099563190277002220285288308756078407619883976346471127726672392094017266071737742339),
(45,2805032170094102505903947110428922674106077035362331296610676283873807010812180863577012974840511356399337534512832565837451282397320195),
(50,3164560038993872833104307564777599355649525631102210867108923675348522598405397490817491822812851957182304013639851481893767956867205724418257504455697),
(47,2971089806091008289153319656338797135566474663073601975374668410622234924505981203766037186988040923368043813588115221693363184287720378799131),
(52,3298143686810852716018267799682925871013495438089425573426130229102355339269472210946126182532756367518538973869673983216351787374730320385869610454929654787),
(53,3342921496166562539686400697487045079102061548480479515722066530522672655307305828508665466742391730153297512737583930738881972658572194798114456223614736813069),
(47,2851760075995263827827713716397158647938323793569282593956911896013104799843404565577334834849386617324317455144912313658040893049189210016775),
(40,2390391360816277409897624772036901551227711117065159870965077136318394897104067149012791326687166399613554317165681765405),
(43,2702163943257617246170652770578052419802953278135535603811282439851604441318751253297448928406610692882967695716346535887472974855),
(41,2452874813801495562672741588843144955852554878611629420908182877356098161681557892126027911290999892953154517797499013440515),
(48,2920261970898510657270921654419917586669180082052921925769673047303648167518230106310979667853400161960639926711013488091700367228094642079732763),
(50,3132580773582929994612381809404887486997313069654016919781103064174168960512284652964377623185294843944727321653617418949231631698014067562018163966989),
(44,2772572058591651275104017089768985665736365049469926797846832372088945547196038278183120941139853316634103666151841760103554545110023),
(50,3177384243022107688838774734822805008570516901067108914643146761911462939959142292238172452446284089857036268804585367765559711484706701405556717941769),
(58,3856657327109879782991031042472673081050023560468947133502234696577190013209068626597189823531052428320926236204118003058783429367859708061780638206617366499658566961231590417),
(50,3100582869281518431116292469258869290922959885591826118407961329886346164802045019699609545763868469396521543793689089558836820771930415870249419154435),
(43,2707526243167662177903616138941186727352700398022607481515392902846884526367506524747666565406214575674249790324125373210335218747),
(44,2766999605295596815549473175098239260777301047241863407897828430741611661425729163953194895439434275430414171247651716416773817392147),
(56,3685416497488340938468154551186034720082139487367436868421944527915179032773733786028404531730248762009878184062940621603071097776929287794241956129944681687653702185991),
(44,2711492004792727443154640611048359275718758014311563724032003506736994128302747556385523521562003321545061337978915376114755133625391),
(47,2810161721557781048510602660680352450026116250522633748975038830306000884724641163820223365938381278967515586974399426718038523814224361198611),
(42,2591122261456009422219843792969012048526086979746310663905344755286279026151577211139825718758340675812688295123162734208783363),
(46,2860683734636498641814398525433253210162936752580900957384190412473776742230916245331071638613811590894510793467518025160647417890536977431),
(49,2871672976290488155132870254664519336670608790317593037766256613423948989627975172012639814168923686206895747736505711444825164781164912431198139409),
(44,2766907485767318463234979078502158371161845895290708213784576409826315992934103292155652869983573504968885837012464932019637094214669),
(49,3102908172918864918575939755146953387770800499637809430348590502152181826938575995518697502723281979506526786431628260006526490767657335359647292433),
(43,2647983816728697721653781354253115720311312516181911620081261190637956526381156844320206984655838322993800982645529293097257712647),
(40,2365159310811893115824850005504569587164347389792821542053667464727697842209837346543739211700398232125840035934668688393),
(52,3318203082071287795712148915294183760384115687993553943560317208924864051377696649832535609501915771722319929696741544679104066931736158123513883161846111235),
(49,3090360153448692048985402062892060261570047909991088267207359970389705796300169482389461300551389575458532534063300867626390114271977219400873872427),
(44,2772517841332207629369790424646933800770816256278302140157195094693448693940378270082586233716682634835325952213349936980785298951177),
(58,3802500907309557651380440187693201120813901552495853752050011089988835236594574291454886501571036684873768077203959191465128530076226368500148659146744117071309591072272870433),
(49,3115217997721249377466150033038269332818839826935908694560277014926710181502202138365437730380867425485359868286557593061365776179416866724561040391),
(43,2691343799858869125891960582152958817200026660589054869304394726165651480713974420217305025118842337432691966821983864904773291015),
(44,2661573066621382147249961778848534455989961276100671249087621885621390715315635107737359894015759559670224859624315526755353113947159),
(48,3042366114543124862626211477795334720986294824324810950774474515909476862993861862340336609317265994788901468848718342284410001526822906966879261),
(49,3009109175854783016672874465442971107632902115299082905344571025193195223734853670674612083388118551760790540649855475103151104475040390637717349413),
(49,3090390668987528670358864381291457583603838677247879109908370878438591826657231550827774489279131801306702138707520857666011911990973365532595614743),
(48,3017977529556599769841811284427631698644211937904785069735735619716810681073031397588818787604601012933372361844346128238494014637053647699110935),
(42,2638780305612844662048961882084984359758694942269204811737241486001884768922892639532830982519793016982558066646297182626450465),
(49,3102908119313129288274564927671684452373837641853044768415572226734752137858682803849728966757994522829200497189086751773104999658036854335130868765),
(42,2506517401109906597191663688268194262660286715677184725882566042215227905323448113709292155075911146415620092125291655843574807),
(43,2691322651156582712316314006833790129989385396710040057212418013908742209218476138461453776379746254400001288243127652828776010755),
(44,2728182282539673762992533554159609681234867306956660772577578369255570089822689783488427241589266687446985452539985092250415179777033),
(49,3115401234473305908707908149811606099376009247747909132408725811422959165148867779693317352565636773584416089948635228216620111377945508121685300253),
(40,2203586300240898367896175945764814360501065640718634379730823403665732899597333784649064904564225124453695363065412873229)
]

def pmScan3SharedUAt (i : ℕ) : List ℕ :=
  let c := pmScan3SharedUData[i]!
  (List.range c.1).map (fun j => 309000+1000*i + Nat.shiftRight c.2 (10*j) % 1024)

theorem pmScan3SharedUMem (h : pmScan3ExactSharedU)
    (u : ℕ) (hl : 309000≤u) (hh : u<406904) (hp : pmScanPrimeGate u) :
    u ∈ pmScan3SharedUAt ((u-309000)/1000) :=
  h u hl hh hp

#print axioms pmScan3SharedUMem


theorem pmScan3LateTKeys :
    (List.range' 314920 80).filter pmScanGcdGate =
      [314927,314933,314953,314957,314983,314989] := by decide +kernel

def pmScan3LateKnown (t : ℕ) : Prop :=
  t∈([314927,314933,314953,314957,314983,314989] : List ℕ)

theorem pmScan3LateTopBound (t : ℕ) (h : pmScan3LateKnown t) : pmScan1Top t≤400000 := by
  unfold pmScan3LateKnown at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ha|hb|hc|hd|he|hf <;> subst t <;> decide +kernel

theorem pmScan3LateTBounds (t : ℕ) (h : pmScan3LateKnown t) : 313200≤t ∧ t≤315000 := by
  unfold pmScan3LateKnown at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ha|hb|hc|hd|he|hf <;> omega

def pmScan3LateSharedCertStmt
    (data : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ t, pmScan3LateKnown t →
  ∀ i, BlueP411SparseU.scan3Allowed i → i<98 →
    pmScan3ResidualBlockCert pmScan3SharedUAt t (pmScan1Top t) i (data t i)

set_option maxHeartbeats 400000 in
theorem pmScan3LateRowsFromShared (hU : pmScan3ExactSharedU)
    (data : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hCert : pmScan3LateSharedCertStmt data) :
    (List.range' 314920 80).all pmScan1Row = true := by
  apply pmScan1AdmissibleBandSound (hlo := by omega) (hhi := by omega)
  intro t ht
  rw [pmScan3LateTKeys] at ht
  have hBounds := pmScan3LateTBounds t ht
  exact pmScan3ResidualRowSoundHint pmScan3SharedUAt (pmScan3SharedUMem hU)
    t hBounds.1 hBounds.2 (pmScan3LateTopBound t ht) (data t) (hCert t ht)

#print axioms pmScan3LateRowsFromShared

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
theorem pmScan1FreezeAbstract (lo len : ℕ) (hl : lo=314920) (hn : len=80) (cut : (ℕ→Bool)→ℕ)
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
    (hyp : ∀ t ∈ List.range' 314920 80, pmScanPrimeGate t →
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
  have ht' : t∈List.range' 314920 80 := by simpa only [hl,hn] using ht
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
    (hyp : ∀ t ∈ List.range' 314920 80, pmScanPrimeGate t →
      ∀ u ∈ List.range' (t+1) (pmScan1Top t-t), pmScanPrimeGate u →
        pmScanInner (1692576*(t-1)*(u-1)) (1692565*t*u) u = true) :
∀ bits : ℕ, bits = 26 →
∀ lo len : ℕ, lo = 314920 → len = 80 →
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
theorem pmScan3LateExactFromRow
    (hBand : (List.range' 314920 80).all pmScan1Row = true) :
∀ bits : ℕ, bits = 26 →
∀ lo len : ℕ, lo = 314920 → len = 80 →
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

#print axioms pmScan3LateExactFromRow



set_option maxHeartbeats 400000 in
theorem pmScan3LateRowsExactFromShared (hU : pmScan3ExactSharedU)
    (data : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hCert : pmScan3LateSharedCertStmt data) :
∀ bits : ℕ, bits = 26 →
∀ lo len : ℕ, lo = 314920 → len = 80 →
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
 :=
  pmScan3LateExactFromRow (pmScan3LateRowsFromShared hU data hCert)

#print axioms pmScan3LateRowsExactFromShared

def pmLateBlock314927_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmLateBlock314927_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(314933,42,530746291510541081,1,9,4433548183585),(314953,42,129980517997359301,1,10,75902877796386),(314957,42,180288372518355809,1,10,106690243527714),(314983,42,219836529227607115,1,10,71539158484035),(314989,42,190895948317761217,1,10,37453257803873)]
def pmLateBlock314927_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(315013,42,649218535644928393,1,9,2235598702626),(315037,42,1841041040734417,1,10,37487618597953),(315047,42,340838838773197067,1,9,2234524929057),(315059,42,533344492368116639,1,9,2234558482465),(315067,42,664461845175098935,1,9,2235632259109),(315083,42,654563611671515111,1,9,1169340531777),(315097,41,361655774998754677,1,9,2337606242369),(315103,41,527447830488978547,1,9,1171488048226),(315109,41,488346218355271081,1,9,2268886763585),(315179,41,611211098337008135,1,9,1203700270145),(315193,41,504464828042121877,1,9,2236672444450),(315199,41,567824831519429011,1,9,1170415354946),(315223,41,21882022557199387,1,9,2237746186274),(315247,41,607476010940318755,1,9,2303279013953),(315257,41,122794881471152981,1,9,1137127293986),(315269,41,464683994737950857,1,9,1169340531841),(315313,41,663145685711311165,1,9,2235632257061),(315349,40,510752987268954361,1,9,1170416403522),(315373,40,274969527927674689,1,9,2303245457473),(315377,40,190951525479804413,1,9,1136053552167),(315409,40,54062154204559453,1,9,3368397342785),(315437,40,370025234979154433,1,9,1169340531777),(315467,40,651645563059657319,1,8,37615633442),(315493,40,558856041721789993,1,8,69863508033),(315517,40,527646295666178929,1,9,2237746186274),(315527,40,457888559304693419,1,8,37615633442),(315529,40,115343688709912453,1,9,4434621990946),(315559,40,513781176142758667,1,8,69862459489),(315569,40,66660677055579197,1,9,1169340531873),(315593,39,199082460666392645,1,9,1169340531777),(315599,39,258749288095000643,1,9,1169340531777),(315613,39,51830981432640913,1,9,1170415354946),(315643,39,315716005050418423,1,9,1170419549250),(315677,39,586860238319827025,1,8,35568782369),(315697,39,657464467487862205,1,8,104255755329),(315703,39,343560209401593787,1,9,1171488048226),(315739,39,326409087906480919,1,9,1170414306372),(315779,39,187518306796595855,1,9,2234524929057),(315803,39,508936836227665367,1,8,35501672481),(315829,39,253385478887915929,1,8,69896013889),(315857,38,352220846548574621,1,9,1169340531841),(315893,38,141942738664270937,1,9,2234524928033),(315899,38,361993480843214327,1,9,2234524928033),(315937,38,192197191115793037,1,9,1204776141890),(315949,38,270982146884014081,1,8,69866653761),(315977,38,656554363245960389,1,8,69829952673)]
def pmLateBlock314927_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(316003,38,565803434259786799,1,8,104222198849),(316033,38,333410137406700973,1,8,70903727170),(316067,38,142145870324902127,1,9,2234524931105),(316073,38,632727475849123301,1,8,35501672481),(316087,38,293092957533057595,1,8,36609003555),(316097,38,185009292766626413,1,8,69828904001),(316109,38,279821157065099489,1,8,36541891627),(316133,37,374969237716992425,1,8,69828904001),(316139,37,659576951581102919,1,8,69828904001),(316153,37,191894568348933589,1,9,2235598703650),(316189,37,132481570163395153,1,9,3368397342785),(316193,37,187363881685538189,1,8,104188642369),(316213,37,456773395755013657,1,8,69862459489),(316223,37,655419170404073363,1,8,69831001153),(316243,37,134236636972101247,1,8,69862459521),(316259,37,243668618930770223,1,8,35501672481),(316297,37,171025001263362181,1,8,37649254434),(316339,37,576394781932781215,1,8,36575448098),(316343,37,330497393490362171,1,8,35501672481),(316363,37,81962856615516391,1,8,69862459457),(316403,36,625194225828530015,1,8,35535226913),(316423,36,157211613609084715,1,8,69896013889),(316439,36,447030047393688155,1,8,35501674529),(316453,36,132797600154671977,1,8,69862459649),(316469,36,250849924444800281,1,8,69833098305),(316493,36,543689112695412065,1,8,69828904001),(316507,36,362413368036340759,1,8,71977469026),(316567,36,138846534686163931,1,8,38722963490),(316577,36,510150125179548173,1,8,36541957156),(316633,36,398331054877024117,1,8,69862459489),(316637,36,372026728884372881,1,8,35501672481),(316649,36,480123108569793701,1,7,2182153250),(316663,36,106772449477456123,1,8,36575447074),(316697,35,121314463567718453,1,8,36541924387),(316699,35,10046932188170839,1,8,36609001507),(316703,35,292154707770250547,1,8,35501672481),(316717,35,390179369066341633,1,8,36609034277),(316753,35,604568607397606429,1,7,1142985793),(316759,35,462596339147553307,1,8,41944156194),(316769,35,107937956878086221,1,8,36541891618),(316777,35,273082476358190629,1,8,73051210850),(316783,35,217981046159697955,1,8,36642555939),(316817,35,362168342106919133,1,8,36542055459),(316819,35,184004089799279935,1,8,105262416962),(316847,35,195804590584407779,1,8,38689375266),(316853,35,387417911461581209,1,8,36541891618),(316859,35,445619979108899639,1,7,1109427265),(316879,35,500535021268542787,1,7,1142982849),(316903,35,605030189997351115,1,7,2183201860),(316907,35,549849483191233607,1,7,1141939233),(316937,35,127321263182690309,1,8,41910600738),(316957,35,571998325824656209,1,7,1144031361)]
def pmLateBlock314927_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(317029,34,106359216420992041,1,8,69864556609),(317047,34,645424243119139195,1,7,2183201859),(317063,34,438668642346148523,1,7,1113621569),(317077,34,414749330592524089,1,7,3289450530),(317089,34,543913566380955661,1,7,1145079873),(317123,34,487371468659780687,1,7,3255895074),(317159,34,211736733255975371,1,8,69829952577),(317179,34,40867515975882487,1,8,71976420514),(317189,34,89529768777827081,1,8,69832049729),(317197,34,521339922181020577,1,7,2215712802),(317209,34,46469006826341941,1,8,36575447074),(317257,34,316271780031507397,1,7,1144032321),(317263,34,394501685296246723,1,7,1145079873),(317267,34,603711000495768191,1,7,3255960610),(317279,34,646167525141152243,1,7,1109427265),(317323,34,472416371947744807,1,7,1142982785),(317327,33,346381589851189379,1,7,3255895074),(317333,33,587226558591729209,1,7,1109427265),(317363,33,61371256061411999,1,8,36541891618),(317399,33,667492680328219547,1,7,1109427297),(317419,33,240149517635723335,1,7,2215710754),(317453,33,586210953192694433,1,7,2182153250),(317459,33,645124837736996543,1,7,1109427265),(317483,33,190787840389125383,1,7,1110475841),(317489,33,32610772999324349,1,8,35535226913),(317503,33,549949599244914835,1,7,2183201859),(317539,33,565154760444944431,1,7,1144031297),(317557,33,346874540501690329,1,7,3289450530),(317587,33,319560433147482175,1,7,2282819619),(317593,33,330483971677536949,1,7,2215709730),(317599,33,481212722945547187,1,7,1142982753),(317617,33,123655684521876541,1,7,6478201954),(317663,33,101832454337316467,1,7,1109427329),(317693,32,578729361809846513,1,7,1141934113),(317729,32,658978669108758413,1,6,68192289),(317743,32,485610373641796963,1,7,2184250434),(317777,32,456379700721008669,1,7,1110475905),(317783,32,478361138320391195,1,7,1109427265),(317789,32,428011792743586577,1,7,3255895074),(317797,32,522100595907985705,1,7,2249264163),(317827,32,399198509674096783,1,7,2249295908),(317839,32,671332721447132803,1,6,69240897),(317887,32,466992141625750291,1,7,4330718306),(317903,32,21894933850251587,1,7,1109427329),(317923,32,73171464840791215,1,7,2249263139),(317957,32,660621576297605129,1,6,36734049),(317959,32,508865646293685547,1,6,68225058),(317963,32,42667529329708967,1,7,1109427297),(317987,32,195858842715460463,1,7,1175488545)]
def pmLateBlock314927_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(318007,32,322768617239450299,1,7,1144031329),(318023,32,100104933107727851,1,7,1109427265),(318077,31,119590619694190961,1,7,1109427297),(318103,31,168623576408849371,1,7,1142982721),(318107,31,328145410278193367,1,7,1141935137),(318173,31,289332100713810833,1,7,1110475841),(318203,31,508327560285354743,1,6,68192289),(318209,31,231756356690263853,1,7,1141934113),(318229,31,94133618444979385,1,7,1142983745),(318233,31,584882715112536629,1,6,34669602),(318247,31,409142552266712203,1,7,1176537153),(318259,31,436188284791296799,1,6,101779492),(318287,31,523521009978610115,1,6,101748769),(318289,31,368151759610869277,1,7,1142982753),(318299,31,305382019645500695,1,7,1109427265),(318313,31,621682934878912549,1,6,35718210),(318323,31,501324253507589087,1,6,35685473),(318337,31,279510454346639533,1,7,2183234627),(318377,31,490165521854617829,1,6,36734241),(318407,31,555627050383730795,1,6,35685441),(318419,30,387163312055863295,1,7,1109427265),(318443,30,361178274111625799,1,7,1109427265),(318457,30,211825576527530197,1,7,1146129473),(318467,30,81397034056749071,1,7,1109427361),(318503,30,216783687707250059,1,7,1109427265),(318523,30,325374132474866359,1,6,35718210),(318559,30,212877834268695283,1,7,1142982721),(318569,30,58377359534283557,1,7,3255895074),(318589,30,140225045008238449,1,7,1176537153),(318629,30,553532305221000425,1,6,34669602),(318653,30,9820222906419761,1,7,1109427265),(318677,30,6462223586608121,1,7,1109427329),(318679,30,11589855641171611,1,7,2215708706),(318713,30,166136536951249877,1,6,34669602),(318737,30,54672187427512157,1,7,1113621569),(318743,30,481514651238837083,1,6,34669602),(318749,30,386745636327087185,1,6,34669602),(318817,29,603630580587481165,1,6,35718213),(318833,29,290837309985517181,1,6,68192289),(318863,29,90730490660035715,1,7,1209042977),(318883,29,121119654545068015,1,7,2183201859),(318889,29,522268904471164645,1,6,35718210),(318917,29,121674816707362121,1,7,1109427329),(318919,29,179974843617999979,1,7,2183201859),(318979,29,85373106092131855,1,7,1142985793)]
def pmLateBlock314927_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(319027,29,442167636974484511,1,6,69240961),(319037,29,519088852630549169,1,6,34669602),(319049,29,195062908767756485,1,6,35685441),(319057,29,171200956890930973,1,6,35816516),(319069,29,449801438066958865,1,6,69241921),(319093,29,76887968025405913,1,7,2184250434),(319097,29,198618194819037269,1,6,68192289),(319127,29,120993667083302363,1,6,34702372),(319129,29,126636877020853429,1,6,169904193),(319133,29,581529860828485841,1,6,68192289),(319147,29,14489667632545927,1,6,68226082),(319169,29,670757888425272941,1,5,1115170),(319183,29,646721765294845507,1,5,1116194),(319223,29,528037007458183931,1,6,35685441),(319259,28,632954565543598679,1,6,35685441),(319279,28,3518467242888547,1,7,1142982753),(319289,28,218897518235497109,1,6,34669603),(319339,28,396370500943153351,1,6,68225058),(319343,28,594393471709291043,1,6,68192289),(319357,28,418600925441405041,1,6,69240929),(319387,28,391237111769763799,1,6,72386657),(319399,28,444733420311380491,1,6,36766786),(319427,28,129011072149655375,1,6,34669604),(319433,28,510471422287480133,1,6,68192289),(319469,28,628710918846892865,1,5,1115170),(319477,28,32953414143793753,1,6,203458625),(319483,28,107102129212558327,1,6,35718242),(319489,28,317236983051410989,1,6,136349761),(319499,28,456582855036577703,1,6,35685441),(319519,28,660559062961687603,1,5,2132033),(319547,28,326571575477175479,1,6,36734081),(319567,28,330476744692024003,1,6,168921123),(319577,28,248906993841164789,1,6,68192289),(319589,28,39452820124368425,1,6,34669602),(319639,28,28453839818534875,1,6,35718210),(319673,28,567165072962500373,1,5,4228161),(319679,28,317128975994859539,1,6,101746721),(319687,28,224316289077399403,1,6,101812259),(319699,27,76805279699760895,1,6,35718210),(319727,27,479543657278753955,1,6,101747745),(319729,27,308319881367195901,1,6,68225058),(319757,27,360424368800504225,1,6,35685441),(319763,27,633125015158434239,1,5,1115170),(319819,27,407041313293149031,1,6,70289473),(319849,27,658998055909612069,1,5,2132033),(319883,27,109360515753079847,1,6,68192289),(319897,27,20018452540857781,1,6,35751042),(319919,27,233767446913872611,1,6,34669602),(319927,27,4049872074666811,1,6,35849314),(319937,27,306636016709771117,1,6,68193313),(319967,27,151953544191258995,1,6,101748769),(319973,27,92653565708528297,1,6,68192289),(319993,27,260360784720810709,1,6,68226082)]
def pmLateBlock314927_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(320009,27,451773776600712197,1,5,2131137),(320039,27,264866047952036747,1,6,34669602),(320053,27,314845198771996441,1,6,69240897),(320057,27,174542064501572501,1,6,34735138),(320063,27,293559803880143507,1,6,34669602),(320107,27,245687816061345223,1,6,35783749),(320113,27,264622923060125053,1,6,68225058),(320119,27,544534246056994171,1,5,4260930),(320143,27,135166671862681987,1,6,69240993),(320149,27,518029289737097017,1,5,2163810),(320179,26,619249908380447647,1,5,2163842),(320213,26,644402982139070969,1,5,1115170),(320219,26,379560782289635735,1,6,34669602),(320239,26,328049849217635491,1,5,1116194),(320267,26,599367529247391911,1,5,2131041),(320269,26,350268347259147169,1,6,101779493),(320303,26,135397104949561187,1,6,34669602),(320317,26,650459309048669617,1,5,3212354),(320329,26,255188930615525317,1,6,69240929),(320339,26,111752535375396479,1,6,35685441),(320387,26,617626898208626831,1,5,2131073),(320389,26,441257485240795273,1,5,2132033),(320417,26,515924991260487437,1,5,1084449),(320449,26,262866062979433837,1,6,68225058),(320477,26,471238235883874961,1,5,1083425),(320483,26,106542383465563823,1,6,36734017),(320513,26,226811386591488557,1,5,1083425),(320533,26,7814287300650937,1,6,68225058),(320539,26,172621173049676119,1,5,2163779),(320563,26,354530017433691679,1,5,2133057),(320609,26,153890728476069197,1,5,1083425),(320627,26,327594531802464479,1,5,1115170),(320647,26,331724905649228971,1,5,2196578),(320659,26,84570269198419519,1,6,169904193),(320669,26,149083430686828241,1,5,3179585),(320687,25,509683483372129763,1,5,1083425),(320693,25,107089160871011993,1,6,37782593),(320759,25,330415156070758139,1,5,1083425),(320767,25,462753644589419731,1,5,2196642),(320833,25,645474889688580589,1,5,2133057),(320843,25,82196603437025639,1,6,34669602),(320899,25,154849984344496783,1,6,68257826),(320927,25,267712556319894707,1,5,1115170),(320953,25,370031233136934421,1,5,2196546)]
def pmLateBlock314927_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(321017,25,447885886683657941,1,5,1213474),(321037,25,29574231368514721,1,5,2132065),(321047,25,350020500037367387,1,5,1084449),(321053,25,241493564970061649,1,5,2131009),(321073,25,59161452457864381,1,5,2229314),(321109,25,336169079460885625,1,5,2134081),(321143,25,356682920655127931,1,5,1147938),(321163,25,585695980288673575,1,5,2163779),(321169,25,154652863152116701,1,5,3212354),(321187,25,648433763107331311,1,5,2229378),(321193,25,69217544972503525,1,5,2132033),(321199,25,395709247557006307,1,5,1116194),(321227,25,487782457478423015,1,5,1091617),(321239,24,479022875323813019,1,5,2131009),(321247,24,365105212331163763,1,5,2132033),(321289,24,218909036495919877,1,5,2132161),(321313,24,384930179641110925,1,5,2163779),(321319,24,167086930091360395,1,5,1117218),(321323,24,322754330710471175,1,5,1083425),(321359,24,244498687898141123,1,5,2131009),(321367,24,525969861197224987,1,5,1117218),(321397,24,209341236325364953,1,5,2294851),(321403,24,389502654903766135,1,5,2163779),(321443,24,85363379241161711,1,5,2131009),(321449,24,51475632828427493,1,5,2131009),(321467,24,123096700101172535,1,5,1115171),(321509,24,337543942033896617,1,5,1115170),(321547,24,509278036654946215,1,5,2133057),(321569,24,594263406993818765,1,5,1115170),(321577,24,654606376030787173,1,4,99400),(321593,24,600713700109061525,1,4,34849),(321617,24,152560963325152541,1,5,2131041),(321619,24,220027621409789311,1,5,3180609),(321647,24,40835482441327907,1,5,1115170),(321709,24,646606043596706689,1,4,34881),(321733,24,603922897993345609,1,4,69666),(321743,24,493293404081374787,1,4,34849),(321757,24,459494393731015057,1,4,35905),(321779,24,236963951960497247,1,5,1083425),(321799,24,341389612841521195,1,5,2136129),(321817,24,208372671654782005,1,5,2139201),(321823,23,251804450342291251,1,5,1148962),(321829,23,406990699924791913,1,5,1148962),(321947,23,64869720209883095,1,5,2131009),(321949,23,307712621226176977,1,5,2163842),(321983,23,332589402555107603,1,5,1083425)]
def pmLateBlock314927_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(322009,23,431527633577483893,1,5,2196546),(322013,23,303441611457442961,1,5,1147938),(322037,23,665237916861840473,1,4,34849),(322039,23,106094676058790395,1,5,2133057),(322067,23,164489060977625279,1,5,1115170),(322073,23,663075655568533301,1,4,34849),(322079,23,568714466612615219,1,4,34849),(322093,23,240786151565942785,1,5,1116196),(322097,23,217354975269079229,1,5,1115170),(322109,23,91443265257084593,1,5,2131009),(322139,23,539636552906887703,1,4,132130),(322193,23,447632149054947293,1,4,34849),(322213,23,99239814716833513,1,5,4260930),(322229,23,613973545302490265,1,4,35873),(322237,23,86034117588728881,1,5,1312802),(322243,23,672569723080912975,1,4,67619),(322247,23,90425136670798187,1,5,1084449),(322249,23,516296496526988869,1,4,34881),(322319,23,53886753460028675,1,5,1084449),(322327,23,541421350704701275,1,4,35905),(322339,23,282622570300607599,1,4,67619),(322349,23,321622085680974593,1,4,34849),(322397,23,387977457924162833,1,4,99364),(322403,23,525487103837101871,1,4,33857),(322409,23,32021885496789029,1,5,1115171),(322417,23,386938662040389757,1,4,35905),(322429,23,686070225376600177,1,4,67618),(322433,23,198098311691901101,1,5,1180706),(322459,22,176608340680023511,1,5,3212354),(322513,22,214059310659284893,1,5,3180609),(322523,22,535791432582762647,1,4,34849),(322537,22,397440050049178021,1,4,133154),(322549,22,187793740165939801,1,5,1116194),(322559,22,15392362386661331,1,5,4228161),(322573,22,119504949275698849,1,5,1117218),(322583,22,105659382430896731,1,5,2131009),(322607,22,454120730606512739,1,4,66594),(322613,22,462368450521362713,1,4,34849),(322627,22,537634629387108559,1,4,66658),(322633,22,306311712422683333,1,5,4260930),(322649,22,672959430954903029,1,4,33857),(322669,22,674959992392190145,1,4,68642),(322709,22,601454954520405305,1,4,35873),(322727,22,429890772028533515,1,4,66597),(322747,22,533718913757697079,1,4,34945),(322769,22,683416960024593053,1,4,99362),(322783,22,286766631362769523,1,4,67618),(322807,22,188357278983767803,1,5,2132033),(322849,22,538506022273614733,1,4,100386),(322859,22,362463139369739783,1,4,34849),(322877,22,174003817404459953,1,5,1083425),(322919,22,644248246098043211,1,4,34849),(322963,22,654992685225265471,1,4,34881),(322969,22,32629857588672949,1,5,1116195),(322997,22,446179608174107033,1,4,99363),(322999,22,194803230714500923,1,5,2132033)]
def pmLateBlock314927_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(323003,22,141457054525371191,1,4,33857),(323027,22,445004001252307967,1,4,66594),(323053,22,555357051440432449,1,4,66626),(323077,22,677578940105955337,1,4,35905),(323083,22,680608495591624615,1,4,34881),(323087,22,341722096572148739,1,4,34849),(323123,22,390873186855652895,1,4,34849),(323137,21,148054551595937005,1,5,2163779),(323207,21,638637138243138731,1,4,34849),(323243,21,537218333967405191,1,4,99362),(323249,21,66094067653484093,1,5,1180706),(323273,21,16863689302057541,1,5,1147938),(323333,21,307864697682244361,1,4,99362),(323339,21,212780584769719463,1,4,99362),(323369,21,361051682574625637,1,4,34849),(323377,21,6311909989664701,1,5,2132065),(323383,21,537741449174247355,1,4,34881),(323413,21,514058437684731769,1,4,68642),(323419,21,56743188552082711,1,4,67618),(323467,21,320040105489541159,1,4,66722),(323473,21,406660988367081181,1,4,197698),(323507,21,554439336913343135,1,4,66596),(323509,21,366837755415240601,1,4,34881),(323537,21,505841011833383837,1,4,35873),(323549,21,554123527562818193,1,4,34849),(323567,21,564541176623708579,1,4,66594),(323579,21,186195720161303543,1,4,33857),(323599,21,218111441367012355,1,4,35905),(323623,21,31141501529248651,1,4,34881),(323647,21,104902514070241939,1,4,66658),(323699,21,12863394867787487,1,4,66594),(323707,21,80185140464157559,1,4,35009),(323717,21,32363672237461385,1,4,35873),(323759,21,380803988084629475,1,4,66594),(323767,21,420498451841569339,1,4,66658),(323789,21,71067009395986145,1,4,36897),(323797,21,415137992095877113,1,4,34881),(323803,21,37974176933823895,1,4,34881),(323819,21,585104334475561799,1,4,33857),(323837,21,648155658061985009,1,4,34849),(323879,20,182526261677962379,1,4,33857),(323903,20,479434453137997715,1,4,34849),(323923,20,26455919074232959,1,5,2163778),(323927,20,647818647165492251,1,4,33889),(323957,20,197558587731520217,1,4,66594),(323987,20,637520979876542783,1,4,34849)]
def pmLateBlock314927_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(324053,20,113037322284380921,1,4,33857),(324067,20,110569447729462447,1,4,66626),(324089,20,163109066764309205,1,4,33857),(324097,20,351647559134098477,1,4,66626),(324113,20,677073225449094749,1,3,3105),(324119,20,399844993254695003,1,4,34849),(324179,20,364353871070094719,1,4,33857),(324209,20,290578396919782781,1,4,34849),(324217,20,482822054235030613,1,4,100387),(324223,20,604064165822917459,1,3,1090),(324239,20,406120591646236547,1,4,66594),(324293,20,391795159989870665,1,4,34849),(324299,20,387841865909317607,1,4,66594),(324319,20,440604924051385459,1,4,34881),(324329,20,552868136080991909,1,4,33857),(324397,20,141410371733647105,1,4,69667),(324403,20,251556420060044575,1,4,34881),(324419,20,664340255085503951,1,3,1058),(324427,20,26519464350682471,1,4,133154),(324439,20,514193482135513627,1,3,2082),(324449,20,371152133302381133,1,4,295970),(324469,20,329597034969852121,1,4,34881),(324473,20,508885528845436757,1,3,2081),(324497,20,401202270696528605,1,4,38945),(324503,20,45116650493069531,1,4,33857),(324517,20,482553587495956969,1,4,66658),(324523,20,376263854560070023,1,4,67618),(324529,20,37947183613316413,1,4,99394),(324557,20,607856904182338529,1,3,2081),(324587,20,66152780354943047,1,4,33857),(324589,20,230014483892391745,1,4,35905),(324593,20,74432116046002685,1,4,66595),(324617,20,130481009766345221,1,4,34849),(324637,20,566366927857812817,1,3,1090),(324673,19,330731198951448301,1,4,34881),(324697,19,650232060896478709,1,3,2082),(324707,19,120090429618491951,1,4,99362),(324733,19,104423587809370993,1,4,67618),(324743,19,60460663172931755,1,4,66595),(324757,19,355573006475661625,1,4,71716),(324763,19,637723412156008663,1,4,66626),(324799,19,508081848698333203,1,4,34881),(324809,19,160748895196814405,1,4,33857),(324839,19,343310888113214411,1,4,34849),(324847,19,598265911401272995,1,3,3109),(324869,19,239533823477687561,1,4,66594),(324889,19,662781259372009525,1,3,3106),(324893,19,8402124226525265,1,4,34849),(324949,19,269598069030204793,1,4,34881),(324953,19,485007165860468981,1,4,99362),(324977,19,151149456605099645,1,4,37921),(324979,19,681095558521896415,1,3,3106)]
def pmLateBlock314927_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(325019,19,102441290942846423,1,4,34849),(325027,19,5291456028966895,1,4,69667),(325043,19,95433838970651807,1,4,34849),(325063,19,521801140290616939,1,3,3137),(325079,19,355849850747396507,1,4,34849),(325093,19,519527184948153001,1,3,1090),(325133,19,154698166136546465,1,4,66596),(325153,19,299575209983815309,1,4,69666),(325163,19,408419130523207943,1,3,2081),(325187,19,194005782306807503,1,4,99363),(325189,19,542741261451282121,1,3,2082),(325217,19,76780437215527757,1,4,33857),(325219,19,665067423965313583,1,3,2082),(325229,19,64787367554282177,1,4,34849),(325307,19,657558387113761847,1,3,1058),(325309,19,163386995975457841,1,4,34881),(325343,19,186868971524738675,1,4,66598),(325349,19,314684972906226089,1,4,33857),(325439,19,631726814785528211,1,3,1058),(325447,19,398934027408929515,1,3,3107),(325463,19,233161429976479259,1,4,33857),(325477,19,363014370165715753,1,3,2084),(325513,19,602655064965399685,1,3,1091),(325517,19,193312166988728609,1,4,33985),(325537,18,464520633066621709,1,3,2145),(325597,18,574066487987495569,1,3,2082),(325607,18,575702206850145995,1,3,5153),(325643,18,472424023765869479,1,3,1089),(325667,18,236107789461456239,1,4,66594),(325673,18,588468936735745637,1,3,1121),(325693,18,352333960057167025,1,4,67620),(325709,18,243304947199930721,1,4,33857),(325723,18,3258510128070679,1,4,68642),(325729,18,333685043377973581,1,4,67618),(325747,18,577164857864170207,1,3,3106),(325769,18,667570324459089797,1,3,2081),(325777,18,389853250826439133,1,4,133157),(325783,18,538662474450535387,1,3,2145),(325807,18,22371236044204003,1,4,34881),(325813,18,513589089130444441,1,3,2082),(325849,18,500404813570282357,1,3,2082),(325877,18,390397146893745497,1,3,3105),(325883,18,108531568567338743,1,4,34849),(325889,18,203603256068405549,1,4,34849),(325939,18,545617917559382815,1,3,5185),(325943,18,624762926812600763,1,3,1058),(325957,18,119555594395913161,1,4,99458),(325987,18,21514297241244463,1,4,34881),(325993,18,414167352735877669,1,3,5185),(325999,18,315004737922691107,1,3,1122)]
def pmLateBlock314927_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(326023,18,113890985825401771,1,4,34881),(326057,18,16090981223973605,1,4,33857),(326063,18,652786049954138339,1,3,1058),(326083,18,134997118069963087,1,4,34913),(326087,18,103003258304454251,1,4,99362),(326099,18,284300679349263359,1,3,1060),(326113,18,470998455250077133,1,3,2082),(326143,18,117737226938951635,1,4,67619),(326147,18,112798413903342095,1,4,33857),(326149,18,390116596132215817,1,3,2082),(326153,18,120739901567179781,1,4,33857),(326189,18,690855405651094529,1,3,1059),(326203,18,209106081290753719,1,4,35905),(326219,18,19525752970788455,1,4,66594),(326309,18,511685101976652521,1,3,1089),(326323,18,187824367153952671,1,3,1090),(326353,18,381200974644747421,1,3,1090),(326437,18,515917260729662569,1,3,1122),(326449,18,69548620226038717,1,4,66658),(326479,18,360923944662863299,1,3,1092),(326497,17,640000782906262093,1,3,1092),(326503,17,275269694258010955,1,4,67619),(326539,17,230098287664041511,1,3,2113),(326549,17,530024657594720825,1,3,1089),(326567,17,188977144188165131,1,4,99362),(326597,17,296478352752729929,1,3,1121),(326609,17,290066972437225373,1,3,2081),(326617,17,360491961556206709,1,3,1122),(326633,17,368999984107676069,1,3,1058),(326657,17,259651303943467565,1,3,1059),(326659,17,183593545830436879,1,4,34881),(326687,17,498915091055240243,1,3,1060),(326693,17,301324283567741801,1,3,2081),(326707,17,352663685858772511,1,3,1122),(326737,17,320889140842338589,1,3,1154),(326773,17,590138152767701977,1,3,1154),(326779,17,305889066166634359,1,3,1091),(326863,17,672786773912139331,1,3,2113),(326867,17,207791804140994303,1,3,1059),(326869,17,395269085533236217,1,3,2241),(326903,17,419347143713240315,1,3,1059),(326923,17,407744036249590951,1,3,2113),(326939,17,569930391942159959,1,3,1089),(326947,17,290118753691496047,1,3,4130),(326983,17,48635832299226859,1,3,1090),(326993,17,619852617845836829,1,3,1058)]
def pmLateBlock314927_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(327017,17,656714716718321189,1,3,1121),(327023,17,333846352545741347,1,3,1058),(327059,17,75586987988195135,1,3,3105),(327079,17,58628567677541899,1,4,34881),(327127,17,535351057427149723,1,3,2083),(327133,17,320861320277007505,1,3,1096),(327163,17,340842374393287159,1,3,3137),(327179,17,658174820377493927,1,3,1058),(327193,17,658892898760110901,1,3,1090),(327203,17,419923401758241647,1,3,1121),(327247,17,626267078799054019,1,3,2082),(327263,17,404061100443842291,1,3,1089),(327277,17,126076099849772737,1,3,1090),(327289,17,423467292707248213,1,3,2113),(327317,17,303435392193745721,1,3,1058),(327319,17,645866329814084059,1,3,2084),(327337,17,128294613096040933,1,3,2083),(327343,17,597788121347821027,1,3,2145),(327347,17,89819465300603807,1,3,3105),(327407,17,654429890262768803,1,2,37),(327409,17,340758650963766013,1,3,2082),(327443,17,537318195624248255,1,3,1089),(327463,17,522876666776319115,1,3,1094),(327469,17,610450059690793729,1,3,2113),(327473,17,681764069008005053,1,3,1058),(327479,17,422229185617215419,1,3,1089),(327493,17,269110024212673993,1,3,2082),(327499,17,131502135818544487,1,3,2082),(327529,17,37260489131277349,1,3,2113),(327553,16,315605618901718189,1,3,3137),(327557,16,302954371509989513,1,3,1059),(327583,16,245158747405044403,1,3,2082),(327619,16,613179355047887695,1,3,3137),(327647,16,293396641440579443,1,3,2081),(327667,16,697195551440784223,1,3,2113),(327689,16,698139350789856773,1,3,2081),(327707,16,429215861440855895,1,3,4129),(327737,16,664051746458307989,1,3,1058),(327739,16,628707833592548023,1,3,1090),(327757,16,144191410706834785,1,3,1092),(327779,16,393321702251776559,1,3,1059),(327799,16,597494767390828411,1,3,1090),(327809,16,392780744706647981,1,3,1089),(327823,16,496260307386585475,1,3,2083),(327827,16,336899077315369535,1,3,1060),(327829,16,4070496469749049,1,4,34881),(327869,16,127148073157840433,1,3,2081),(327889,16,462378165899116189,1,3,2084),(327917,16,67706299720226369,1,3,1058),(327953,16,219235421408185181,1,3,1058),(327967,16,250232628094167859,1,3,2082),(327983,16,584677517081732963,1,3,1058)]
def pmLateBlock314927_19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(328037,16,566270443480048937,1,3,3105),(328067,16,689814776664232079,1,2,34),(328093,16,658969386891591121,1,2,65),(328103,16,243435137168865803,1,3,2081),(328109,16,90673630379999873,1,3,1089),(328127,16,589603023533936915,1,3,1059),(328129,16,340235224462212973,1,3,2082),(328177,16,373097188774159357,1,3,4161),(328213,16,82459987191962041,1,3,2113),(328243,16,452573191594742815,1,3,1092),(328249,16,545996616363715477,1,3,2082),(328277,16,645274161672488057,1,2,65),(328283,16,509902702567898135,1,3,2081),(328303,16,410445237075420451,1,3,2082),(328327,16,229399787494892203,1,3,2113),(328333,16,647661335671731745,1,2,35),(328373,16,196512333943516313,1,3,2081),(328379,16,118803145169807927,1,3,2081),(328397,16,582645872730927329,1,2,33),(328429,16,222094218370239553,1,3,2113),(328439,16,257995705621467899,1,3,1089),(328513,16,77331300661296109,1,3,3137),(328519,16,133931162644953835,1,3,1090),(328543,16,316783874026214899,1,3,4130),(328579,16,277519960247483023,1,3,1090),(328589,16,195848978005452065,1,3,1058),(328619,16,318312255807554951,1,3,1089),(328633,16,584855020782782485,1,2,67),(328639,16,671534074191400723,1,2,66),(328667,16,139077104043285143,1,3,1060),(328687,16,324674341489828771,1,3,2082),(328753,15,365730436055377597,1,3,2082),(328787,15,408896602031269247,1,3,1089),(328789,15,501076224654340729,1,3,1096),(328813,15,205981404222840001,1,3,1090),(328829,15,659691673436704625,1,2,33),(328837,15,547502833227067273,1,2,35),(328849,15,31732918557273565,1,3,3106),(328883,15,344380698881290655,1,3,1089),(328897,15,114572454390773869,1,3,2145),(328919,15,123537408450183323,1,3,2081)]
def pmLateBlock314927_20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(329009,15,671788761161009597,1,2,97),(329027,15,98758382072729039,1,3,1058),(329053,15,509577953059442449,1,3,1090),(329059,15,99853591707870511,1,3,2113),(329083,15,582799268997155959,1,2,34),(329089,15,609058118485804717,1,2,97),(329123,15,144767581393070063,1,3,1058),(329143,15,633351458412711739,1,2,65),(329167,15,130887050599533379,1,3,1122),(329177,15,87486550403967605,1,3,1089),(329207,15,75767845118209019,1,3,1058),(329209,15,454752478544910037,1,3,2177),(329233,15,397426596688075357,1,3,2082),(329243,15,561246407222438231,1,2,33),(329257,15,396907021278562405,1,3,3137),(329269,15,298663309524990745,1,3,3137),(329293,15,11969407022417761,1,3,2113),(329297,15,453776740926478109,1,3,1058),(329299,15,229808949378065791,1,3,2082),(329317,15,131264363337540649,1,3,2082),(329333,15,228273013483991513,1,3,2081),(329347,15,184351873506319759,1,3,1250),(329387,15,434168957192666759,1,2,33),(329419,15,433926921945469927,1,3,2177),(329473,15,593908110134641453,1,2,65),(329489,15,181264251569560925,1,3,4129),(329503,15,690457868674928947,1,2,34),(329557,15,131669716775596921,1,3,2082),(329587,15,555137814158408671,1,2,98),(329627,15,154050171234127319,1,3,1121),(329629,15,113269378590962641,1,3,2082),(329639,15,578781842436446219,1,2,33),(329657,15,293505203223993365,1,3,1059),(329663,15,681815391725681939,1,2,33),(329677,15,270815379300503521,1,3,1122),(329683,15,379725772738548223,1,3,2113),(329717,15,227029870240568921,1,3,1121),(329723,15,507104018980491767,1,2,97),(329773,15,301653450050333185,1,3,2113),(329779,15,344167405619553823,1,2,66),(329789,15,81798150783718577,1,3,2081),(329803,15,596187865575192679,1,2,34),(329863,15,434444974353220267,1,2,34),(329867,15,418008111027758375,1,2,35),(329873,15,64780769005844957,1,3,2081),(329899,15,490745334301484167,1,2,129),(329947,15,86293572095787415,1,3,3137),(329957,15,311519766920047529,1,3,2081),(329969,15,672341578675702013,1,2,65),(329977,15,608078816101572565,1,2,67),(329993,15,156510492429240581,1,3,2081),(329999,15,156257007695902979,1,3,1059)]
def pmLateBlock314927_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(330017,14,326051787357247373,1,3,1060),(330019,14,672223188901319791,1,2,34),(330047,14,609378612412286867,1,2,65),(330053,14,195990646351444937,1,3,1058),(330067,14,376429413033864319,1,3,1154),(330097,14,627633251524338301,1,2,97),(330103,14,701860415989410427,1,2,98),(330133,14,206883029263455289,1,3,4130),(330139,14,627415080970134487,1,2,97),(330167,14,212294324675182907,1,3,1058),(330199,14,148136046034069915,1,3,3106),(330203,14,623037403328171159,1,2,33),(330217,14,292493881729368997,1,3,3137),(330227,14,242082177248224607,1,3,1058),(330229,14,304008506676359257,1,3,2082),(330287,14,342550613305705571,1,3,1121),(330313,14,77263722414451909,1,3,3137),(330329,14,219801440546940917,1,3,2081),(330347,14,460642131129795527,1,2,34),(330383,14,240574191404497283,1,3,1089),(330389,14,262664027503088441,1,3,1089),(330409,14,455931970466708965,1,2,65),(330413,14,506180609660339585,1,2,65),(330427,14,630379594677619255,1,2,38),(330433,14,655190072537639533,1,2,34),(330439,14,42631781120959339,1,3,2083),(330469,14,243330866140052905,1,3,3106),(330509,14,328188850224538529,1,2,65),(330557,14,33847262410145201,1,3,1058),(330563,14,111777697677161423,1,3,1089),(330587,14,531687358704782615,1,2,36),(330607,14,529320520021162531,1,2,98),(330623,14,100044541066169939,1,3,1058),(330643,14,386005411472569663,1,2,66),(330679,14,448045800900303163,1,2,34),(330683,14,309110103287169335,1,2,35),(330689,14,681193261961346413,1,2,33),(330697,14,335508767612111173,1,3,2113),(330703,14,555544116673072963,1,2,65),(330719,14,358653547531590515,1,2,65),(330749,14,937769491311089,1,3,1089),(330767,14,378143678615029763,1,2,65),(330787,14,503248580512572271,1,2,34),(330823,14,618885571435454443,1,2,34),(330839,14,264181871945041691,1,3,2081),(330853,14,598583498059328041,1,2,66),(330857,14,623304432528063269,1,2,34),(330859,14,336421310554958791,1,2,66),(330887,14,614983324509208235,1,2,65),(330899,14,99413357608987199,1,3,1089),(330907,14,141116624083739863,1,3,2113),(330917,14,254494555273755881,1,3,1153),(330943,14,102929626013220883,1,3,2113),(330983,14,320778300106670027,1,2,161),(330997,14,592481505174065497,1,2,66)]
def pmLateBlock314927_22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(331013,14,172122812700587273,1,3,1058),(331027,14,469604293578381247,1,2,34),(331043,14,407354210157645935,1,2,37),(331063,14,327556111300012987,1,2,34),(331099,14,60884993551999255,1,3,3106),(331127,14,704068381909426811,1,2,34),(331147,14,438435163006921255,1,2,67),(331153,14,646952890909878493,1,2,65),(331159,14,4304337438114523,1,3,2113),(331183,14,597735433675274467,1,2,97),(331207,14,432248167108791403,1,2,67),(331217,14,267526764409759133,1,2,36),(331249,14,262329927649503229,1,2,36),(331259,14,172378321714778615,1,3,1058),(331277,14,55517839216008353,1,3,2081),(331307,14,602153056374910727,1,2,33),(331319,14,593927312102717627,1,2,129),(331333,14,530830525138203337,1,2,97),(331337,14,175060258097995973,1,3,1089),(331349,14,565712575601732729,1,2,65),(331369,14,462994158949806373,1,2,34),(331399,14,104563942212006571,1,3,2113),(331489,13,239639820724737229,1,2,65),(331519,13,328086168477591763,1,2,34),(331523,13,661221798169243919,1,2,33),(331537,13,481108572109600093,1,2,36),(331543,13,616396967080520539,1,2,65),(331547,13,657099375319562327,1,2,34),(331553,13,450023834060720525,1,2,33),(331579,13,667352265209609143,1,2,34),(331589,13,9517950370112969,1,3,1089),(331603,13,702810260609602687,1,2,34),(331609,13,371607742330666741,1,2,65),(331613,13,90312332987602193,1,3,1089),(331663,13,695357296710978691,1,2,34),(331693,13,603273263087303809,1,2,66),(331697,13,667513461969727805,1,2,33),(331739,13,137256143633940119,1,3,2081),(331753,13,188375291247996325,1,3,1091),(331769,13,410614880574424277,1,2,129),(331777,13,192563058146340397,1,3,3137),(331819,13,675708706618364167,1,2,98),(331883,13,205030278581405639,1,3,1058),(331889,13,63977897267451773,1,3,1058),(331897,13,10171888302239317,1,3,4130),(331907,13,136242465916085135,1,3,1060),(331909,13,624232291701298057,1,2,34),(331937,13,163403160967710221,1,3,1121),(331943,13,268870131416018699,1,2,33),(331957,13,5045595137374873,1,3,2113),(331967,13,173314214599826963,1,3,1089),(331973,13,19661635568962121,1,3,1058),(331999,13,251540350948551283,1,2,65)]
def pmLateBlock314927_23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(332009,13,192405316011272357,1,2,34),(332069,13,470818309138554473,1,2,65),(332099,13,355945150804912079,1,2,33),(332117,13,313189588457779577,1,2,65),(332147,13,282439920209431007,1,2,65),(332159,13,701705692353988691,1,2,65),(332183,13,80559918039970523,1,3,1058),(332203,13,194994717006511495,1,2,35),(332219,13,450613479809596727,1,2,33),(332273,13,41870544385713149,1,3,1058),(332287,13,294227816177558995,1,2,36),(332303,13,373857479464524803,1,2,33),(332309,13,704100381987842489,1,2,36),(332317,13,236310456777251665,1,2,65),(332393,13,164818873218395429,1,2,65),(332399,13,61791339241097507,1,3,1058),(332447,13,272654003608936883,1,2,35),(332467,13,399073417812331423,1,2,65),(332477,13,368468346202845233,1,2,65),(332489,13,50402319777089093,1,3,1089),(332509,13,343516779198386065,1,2,65),(332513,13,17624825633112269,1,3,1089),(332567,13,366972248551284059,1,2,97),(332569,13,51018770586034741,1,2,66),(332573,13,621734459418612305,1,2,65),(332617,13,284400524286873541,1,2,34),(332623,13,17650998927921091,1,2,66),(332687,13,256058899983923843,1,2,65),(332699,13,339067206412261847,1,2,129),(332729,13,157018944180463637,1,2,33),(332743,13,585930920230254187,1,2,98),(332749,13,611753225477728225,1,2,65),(332803,13,333251211983911951,1,2,66),(332873,13,173705527233692357,1,2,34),(332887,13,292160836410068251,1,2,130),(332903,13,346751237665673291,1,2,33),(332933,13,21224310360500105,1,2,65),(332947,13,438531134143088191,1,2,130),(332987,13,387972692490609719,1,2,34),(332989,13,236270239167115825,1,2,66),(332993,13,12212042943342701,1,2,34)]
def pmLateBlock314927_24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(333023,13,244688479579053683,1,2,65),(333029,13,583745846259866537,1,2,34),(333049,13,507966807120726997,1,2,34),(333097,13,112631114087953765,1,2,65),(333107,13,595650614375302943,1,2,65),(333139,12,367398635961475711,1,2,34),(333197,12,389909866661815073,1,2,37),(333209,12,231935687762344373,1,2,33),(333227,12,670644807891306887,1,2,65),(333233,12,97167470060684093,1,3,1058),(333253,12,217361998718950729,1,2,66),(333269,12,529946717181364985,1,2,33),(333283,12,673402815628735663,1,2,66),(333287,12,696134368861673675,1,2,33),(333323,12,271398804488822183,1,2,33),(333337,12,669320887786459957,1,2,34),(333349,12,87985888904168809,1,2,65),(333367,12,518324816393012923,1,2,68),(333419,12,304954463470297031,1,2,33),(333427,12,16606256945797855,1,3,1095),(333433,12,460863734272634965,1,2,65),(333449,12,557352856646529413,1,2,33),(333457,12,677473137184441309,1,2,34),(333479,12,500347482927475979,1,2,35),(333493,12,107841710517019801,1,2,34),(333497,12,110888113438548245,1,2,33),(333503,12,62073644176482323,1,2,33),(333517,12,107808282137580769,1,2,130),(333533,12,500445516135787409,1,2,34),(333539,12,250924759738391471,1,2,34),(333563,12,271609466870207735,1,2,33),(333589,12,304804220914089145,1,2,65),(333623,12,201689013361135547,1,2,33),(333647,12,664541582148664259,1,2,34),(333673,12,449976242135528485,1,2,65),(333679,12,103662685484968483,1,2,34),(333713,12,345420106817312477,1,2,34),(333737,12,457299987396908261,1,2,97),(333757,12,127726081734682417,1,2,66),(333769,12,556412476731172165,1,2,66),(333779,12,111428058175220735,1,2,33),(333787,12,645621598940215447,1,2,65),(333793,12,627568768575225805,1,1,4),(333857,12,319114024701965453,1,2,33),(333923,12,416663225387437103,1,2,34),(333959,12,141494403762441899,1,2,33),(333973,12,537718102853305657,1,2,130),(333989,12,479802482294185193,1,2,34),(333997,12,455576183455790977,1,2,34)]
def pmLateBlock314927_25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(334043,12,212339073190785431,1,2,33),(334049,12,41764310399996621,1,2,33),(334057,12,184496565041981605,1,2,65),(334093,12,233759666787371425,1,2,35),(334099,12,674412590599088575,1,1,1),(334127,12,521648755149147491,1,2,97),(334133,12,239047024122419225,1,2,35),(334157,12,615371171651034209,1,2,34),(334177,12,373993736720964685,1,2,35),(334183,12,704518660614563659,1,1,2),(334189,12,577504856409825217,1,1,1),(334199,12,138854933087203451,1,2,34),(334247,12,379167796014590987,1,2,65),(334289,12,628488269726841245,1,2,34),(334297,12,428744502049031797,1,2,66),(334319,12,15057944379264419,1,2,65),(334379,12,620156246812803335,1,1,1),(334387,12,134748713831099935,1,2,68),(334393,12,113474554033836949,1,2,65),(334403,12,355523794984044239,1,2,65),(334423,12,675505497334137115,1,1,1),(334427,12,685416990381726743,1,1,1),(334429,12,539865350959722001,1,1,2),(334487,12,114966196852122587,1,2,34),(334493,12,410585385200618705,1,2,35),(334507,12,434458270529477767,1,2,66),(334513,12,355797124205204029,1,2,65),(334547,12,98599124068530431,1,2,33),(334549,12,76768120847346169,1,2,65),(334603,12,221487211567877287,1,2,97),(334619,12,483616773805036631,1,2,65),(334637,12,702937612648217345,1,1,1),(334667,12,67038481952357735,1,2,65),(334693,12,360712628244230953,1,2,65),(334717,12,166471827556137073,1,2,65),(334753,12,525505161842611981,1,1,1),(334759,12,660578921778692107,1,1,2),(334787,12,281827036449545039,1,2,33),(334793,12,218247032975638853,1,2,65),(334843,12,477317616200958967,1,2,97),(334877,12,306291780330437969,1,2,33),(334889,12,329267286407484005,1,2,34),(334897,12,140425808288243389,1,2,194),(334963,12,657919398115189471,1,1,1),(334973,12,444456756098440049,1,2,65),(334987,12,585829943237201191,1,1,2)]
def pmLateBlock314927_26 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(335009,12,582931291614636557,1,1,1),(335029,11,129069925093766809,1,2,36),(335033,11,375188697770486549,1,2,65),(335047,11,148999786621200235,1,2,36),(335057,11,77615271026180765,1,2,33),(335089,11,131888170240361725,1,2,34),(335107,11,73502472811833103,1,2,65),(335113,11,675007235870147845,1,1,3),(335117,11,670770184607618465,1,1,1),(335123,11,288682467724953023,1,2,34),(335149,11,535512575023736065,1,2,66),(335173,11,205501349109223369,1,2,65),(335207,11,407265255588117323,1,2,35),(335213,11,519752348152116161,1,2,65),(335249,11,120489514612033757,1,2,97),(335299,11,513908086480520527,1,2,161),(335323,11,617825689577401495,1,1,3),(335347,11,474990230972013919,1,2,34),(335383,11,104213266964044891,1,2,66),(335417,11,451617480364926869,1,2,97),(335429,11,510845779879450313,1,1,2),(335449,11,92658680195619829,1,2,67),(335453,11,565356469562390033,1,2,33),(335459,11,557838177207565871,1,2,33),(335473,11,240206704371024253,1,2,65),(335477,11,45343772019438041,1,2,34),(335507,11,43227280409698367,1,2,33),(335519,11,522124361810790323,1,1,2),(335527,11,439880407646054155,1,2,35),(335557,11,109907095913352265,1,2,65),(335579,11,298145814435875735,1,2,33),(335633,11,128743439344842077,1,2,33),(335653,11,628916844999992425,1,1,3),(335663,11,490723110035223395,1,1,1),(335669,11,102230899489971737,1,2,33),(335689,11,535783487287249861,1,2,66),(335719,11,326407571842389835,1,2,66),(335729,11,305043743796925565,1,2,33),(335743,11,58683457794020947,1,2,130),(335747,11,563827630536892559,1,2,129),(335807,11,89551720985785619,1,2,97),(335809,11,327532189227776365,1,2,65),(335843,11,313702776948662447,1,2,129),(335857,11,190051702789545469,1,2,98),(335879,11,161227255207853867,1,2,97),(335893,11,522764826363657145,1,2,38),(335897,11,687406557552435509,1,1,1),(335953,11,438242585799169309,1,1,2),(335957,11,371254599844764281,1,2,33),(335999,11,74972397505736531,1,2,33)]
def pmLateBlock314927_27 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(336059,11,262072688802073655,1,2,33),(336079,11,491692808524796995,1,1,2),(336103,11,712181005804985803,1,1,1),(336143,11,349291152755581187,1,2,97),(336157,11,706674127090997329,1,1,2),(336163,11,573968773397418607,1,1,2),(336199,11,536712686752361707,1,1,2),(336223,11,111318942769362931,1,2,66),(336227,11,609693158255523119,1,1,1),(336247,11,358026486144223867,1,2,66),(336263,11,120232534479757739,1,2,33),(336307,11,180497920233321631,1,2,34),(336317,11,413888334058128689,1,2,97),(336353,11,297349365734882765,1,2,33),(336373,11,460005782180102233,1,1,2),(336397,11,447726606662835361,1,1,2),(336403,11,283184601233531071,1,2,34),(336419,11,356604464082517871,1,2,33),(336437,11,328325427559386905,1,2,35),(336499,11,527895739136356063,1,1,1),(336503,11,385765820329710971,1,2,33),(336527,11,619327384408187267,1,1,1),(336529,11,493113366142261213,1,1,1),(336563,11,220477969266419615,1,2,33),(336577,11,564622640468587117,1,1,2),(336587,11,158992883531261927,1,2,34),(336593,11,511986211406992541,1,1,2),(336599,11,419739110154997403,1,2,34),(336613,11,420821012258266537,1,1,1),(336643,11,154297408229307151,1,2,34),(336649,11,138710931753867013,1,2,66),(336653,11,164626795606260641,1,2,34),(336667,11,445040840838627415,1,1,3),(336683,11,29828235478752263,1,2,34),(336689,11,519606919660925885,1,1,1),(336703,11,44388283654456723,1,2,65),(336727,11,283165004634898459,1,2,98),(336767,11,43261766058301523,1,2,33),(336769,11,679532232317223085,1,1,2),(336773,11,592286183372252297,1,1,1),(336793,11,59449663612134325,1,2,71),(336803,11,361761596291092463,1,2,65),(336823,11,677280553011806011,1,1,1),(336829,11,663947751601828657,1,1,2),(336857,11,653375319090357365,1,1,1),(336863,11,141892323356754803,1,2,34),(336887,11,542866698523721723,1,1,1),(336899,11,211186551043710479,1,2,35),(336929,11,268123767455996045,1,2,33),(336977,11,391966766330016029,1,2,34),(336983,11,176691243636654875,1,2,33),(336989,11,72256246771012625,1,2,33)]
def pmLateBlock314927_28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(337013,11,293706353708085209,1,1,1),(337039,11,381698850560953219,1,1,4),(337049,11,1782721574713013,1,2,34),(337069,11,510585226291069825,1,1,2),(337097,11,477579383204006981,1,1,2),(337153,11,224619653803490605,1,2,38),(337189,11,594660585327651433,1,1,2),(337213,11,61510491628977073,1,2,34),(337217,11,315277055442584045,1,2,35),(337223,11,577724914834638059,1,1,2),(337277,10,610719783756679793,1,1,1),(337279,10,248236821596911699,1,2,37),(337283,10,458873679348206735,1,1,1),(337313,10,535289029329884429,1,1,2),(337327,10,106091709901519075,1,2,69),(337339,10,207250781353294135,1,2,34),(337343,10,326740076681060627,1,2,34),(337349,10,615438973611341129,1,1,1),(337369,10,565266618431548021,1,1,2),(337397,10,298072743236564057,1,2,33),(337427,10,412641578041964735,1,2,38),(337453,10,692497664708167681,1,1,1),(337487,10,708299163085155011,1,1,1),(337489,10,524058857167546141,1,1,2),(337517,10,426537593630364353,1,2,35),(337529,10,382034576912072789,1,1,1),(337537,10,511721345860680109,1,1,2),(337543,10,719580757652168875,1,1,1),(337607,10,524119326036871019,1,1,1),(337609,10,288835225855300165,1,2,65),(337627,10,336566293821259159,1,2,98),(337633,10,334348739068050637,1,2,34),(337669,10,650936186133045001,1,1,2),(337697,10,222727173604888973,1,2,65),(337759,10,86409826356597235,1,2,65),(337817,10,355345431980416949,1,1,1),(337837,10,541632638058662017,1,1,1),(337853,10,383477638205941553,1,2,34),(337859,10,352185427041075023,1,2,65),(337867,10,38129970396192487,1,2,65),(337873,10,296110656260715421,1,2,34),(337903,10,512206595275838371,1,1,2),(337907,10,443101115128480607,1,1,1),(337949,10,309453209623724369,1,2,33),(337957,10,564587987876704105,1,1,5),(337969,10,420088423304929981,1,1,2),(337973,10,204555157617832217,1,2,193),(337999,10,535975824781599427,1,1,2)]
def pmLateBlock314927_29 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(338027,10,319198028417615303,1,1,3),(338119,10,608310730302412651,1,1,2),(338137,10,119217419326880629,1,2,34),(338153,10,198367218841524389,1,2,34),(338159,10,75964505978547875,1,2,33),(338167,10,436036994790877435,1,1,4),(338183,10,38016922330240043,1,2,34),(338197,10,329650495619058361,1,2,34),(338203,10,8281773686441047,1,2,97),(338207,10,434525812191379763,1,1,1),(338237,10,695141854166839217,1,1,1),(338263,10,638228902476170779,1,1,1),(338267,10,19163217858457367,1,2,33),(338279,10,52353219774560075,1,2,65),(338287,10,706676970051822115,1,1,3),(338293,10,440978027243524825,1,1,1),(338309,10,574299842182261385,1,1,1),(338323,10,331563405228850495,1,1,3),(338347,10,481225098499679623,1,1,4),(338369,10,76263772698785645,1,2,34),(338383,10,410902293767194435,1,1,1),(338389,10,565704105657780985,1,1,2),(338407,10,377026482870696139,1,1,2),(338413,10,135894770200358209,1,2,65),(338449,10,263367523003766365,1,2,34),(338473,10,438592077135322213,1,1,2),(338497,10,483362133238276333,1,1,5),(338543,10,344850241543994147,1,1,1),(338567,10,493108239533009579,1,1,1),(338573,10,78646922944309793,1,2,34),(338579,10,109154614068866111,1,2,33),(338609,10,459390486102979133,1,1,1),(338659,10,694036194968905135,1,1,2),(338669,10,12021797127834689,1,2,65),(338683,10,104253024703506679,1,2,65),(338687,10,54615678082840787,1,2,65),(338707,10,216240957859614655,1,2,38),(338747,10,635164142942564279,1,1,2),(338753,10,547195164764353517,1,1,1),(338777,10,627259693656304373,1,1,1),(338803,10,483208467794553823,1,1,2),(338839,10,694585505779926235,1,1,2),(338867,10,313247573181292703,1,1,1),(338893,10,220948566932458465,1,2,65),(338909,10,26653666630861457,1,2,33),(338959,10,594676119490057219,1,1,1),(338993,10,2013733633883837,1,2,34),(338999,10,54377183392657595,1,2,65)]
def pmLateBlock314927_30 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(339023,10,222045504478610627,1,1,1),(339049,10,583784593372349221,1,1,1),(339103,10,543810867740605363,1,1,2),(339107,10,144058491339626735,1,2,36),(339127,10,537653272329952315,1,1,3),(339139,10,407399671830442063,1,1,2),(339173,10,240050221356873641,1,1,1),(339187,10,660728179884738655,1,1,3),(339223,10,687774444766352731,1,1,2),(339239,10,444022859968815755,1,1,1),(339247,10,240338510794511203,1,2,40),(339257,10,60534999077913749,1,2,34),(339289,10,275739800257956085,1,1,2),(339307,10,243327154309292743,1,1,3),(339323,10,499203063363476087,1,1,2),(339373,10,203072905603887745,1,1,3),(339413,10,369777336750253817,1,1,1),(339433,10,220597985361489829,1,1,2),(339467,10,490693562566093223,1,1,3),(339517,10,29587720870523569,1,2,97),(339527,10,11961333809673707,1,2,33),(339539,10,650152327692574079,1,1,1),(339583,10,345741081758358355,1,1,1),(339589,10,46430531956391305,1,2,34),(339617,10,413333649317552141,1,1,2),(339637,10,612014980311903385,1,1,4),(339649,10,286654572353508973,1,1,1),(339653,10,533289404605081673,1,1,1),(339659,10,204177961069141991,1,2,34),(339673,10,180135442596111733,1,1,1),(339679,10,63747993193368691,1,2,34),(339707,10,315979904463516407,1,1,2),(339727,10,269383644761152771,1,1,2),(339749,10,119935292306766953,1,1,1),(339769,10,404424018673367701,1,1,2),(339799,10,111725633272384027,1,2,34),(339817,9,22236249579199525,1,2,36),(339827,9,570848702951081951,1,1,1),(339839,9,220057844163428435,1,2,33),(339863,9,674221666910494427,1,1,1),(339887,9,187255097910591203,1,2,33),(339943,9,641743625004238027,1,1,1),(339959,9,109520524949129723,1,2,65)]
def pmLateBlock314927_31 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(340007,9,174473842185317771,1,2,33),(340027,9,327688723578371767,1,1,2),(340037,9,429076790904424649,1,1,1),(340049,9,6312629582026013,1,2,65),(340057,9,610495911460465141,1,1,2),(340063,9,52108708744250611,1,2,66),(340073,9,607229126153289509,1,1,2),(340079,9,71647927782287651,1,2,33),(340127,9,76349758366918067,1,2,65),(340129,9,56548332323808781,1,2,65),(340169,9,210992036599562309,1,2,36),(340183,9,45526581313140379,1,2,34),(340237,9,146687265861216673,1,2,69),(340267,9,486171256764186631,1,1,2),(340283,9,512423645636407223,1,1,2),(340297,9,53771989870152133,1,2,67),(340337,9,317579353415514749,1,1,2),(340339,9,334808251356281311,1,1,1),(340387,9,573450545893567471,1,1,2),(340393,9,409510068201282277,1,1,2),(340409,9,140124618402343445,1,2,33),(340429,9,458717200717028833,1,1,2),(340447,9,93164684861883763,1,2,65),(340477,9,413857820674564081,1,1,1),(340519,9,671298041822334859,1,1,3),(340559,9,242652487598227139,1,1,1),(340573,9,7786493938846225,1,2,65),(340577,9,542699039591937869,1,1,1),(340583,9,150709381040113739,1,2,33),(340619,9,92567040315328295,1,2,34),(340633,9,174099805069172917,1,1,2),(340643,9,320883413017399535,1,1,1),(340657,9,243717097114004029,1,1,2),(340687,9,100552737295379011,1,2,97),(340693,9,285698207603273209,1,1,2),(340709,9,594877682397539753,1,1,1),(340723,9,305679154051303519,1,1,1),(340757,9,445520216067158201,1,1,1),(340777,9,237718943074221925,1,1,4),(340787,9,436445565535050527,1,1,1),(340793,9,195022503827394197,1,1,2),(340819,9,428872533879621247,1,1,1),(340849,9,204502849231474813,1,1,1),(340877,9,641680508013838625,1,1,3),(340889,9,329959558052793269,1,1,3),(340897,9,693934357809995533,1,1,4),(340903,9,149691821818976779,1,1,2),(340909,9,437139985770941569,1,1,1),(340913,9,534228378667269437,1,1,1),(340927,9,583375119774316819,1,1,1),(340933,9,583268493655026505,1,1,3),(340937,9,334133184298658117,1,1,1),(340939,9,665670689376607975,1,1,2),(340979,9,364052909467386719,1,1,3)]
def pmLateBlock314927_32 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(341017,9,351993438037894453,1,1,1),(341057,9,318491912112234221,1,1,1),(341059,9,444084431518360783,1,1,1),(341063,9,192377007411849707,1,1,2),(341087,9,292009668888269555,1,1,1),(341123,9,53693591721507215,1,2,65),(341179,9,53509598485343287,1,2,226),(341203,9,498577226796164863,1,1,1),(341219,9,76385620764554159,1,2,65),(341227,9,70911079755531079,1,2,98),(341233,9,456650914207276285,1,1,1),(341269,9,363031686369998521,1,1,2),(341273,9,29406474020223029,1,2,65),(341287,9,392156608197872779,1,1,2),(341303,9,35495075130354107,1,2,34),(341323,9,431139529984726375,1,1,4),(341333,9,513821296548179321,1,1,2),(341339,9,588386354384854295,1,1,1),(341347,9,423660108080925487,1,1,2),(341357,9,629186168150319041,1,1,2),(341423,9,631231912355722979,1,1,1),(341443,9,127861129875860815,1,2,36),(341459,9,156280424231749631,1,1,1),(341477,9,111054299306127017,1,1,1),(341507,9,402099709472771087,1,1,2),(341543,9,127170965726916491,1,2,34),(341557,9,580774375357615897,1,1,2),(341569,9,593476454551094509,1,1,3),(341597,9,573180222304501265,1,1,1),(341603,9,277236304637339183,1,1,1),(341617,9,356088103921162621,1,1,1),(341623,9,570418022744385403,1,1,2),(341647,9,84776964378749827,1,1,1),(341687,9,347613357021932603,1,1,1),(341729,9,104013391189249229,1,1,1),(341743,9,102521922540761251,1,1,1),(341749,9,309051634018360153,1,1,2),(341773,9,391209829488528289,1,1,1),(341777,9,610701660961733981,1,1,2),(341813,9,312185773811914265,1,1,1),(341827,9,336688035139112911,1,1,2),(341863,9,553747985562664267,1,1,2),(341879,9,367357629168012923,1,1,2),(341927,9,517886172459849227,1,1,2),(341947,9,87704137899676471,1,1,1),(341953,9,702746745708855661,1,1,1),(341959,9,370740641815106155,1,1,2),(341963,9,58834463142109415,1,1,1),(341983,9,279993386131125619,1,1,1)]
def pmLateBlock314927_33 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(342037,9,556145771957603257,1,1,2),(342047,9,198648044430365747,1,1,1),(342059,9,60352024516155143,1,2,34),(342073,9,653635147738031509,1,1,1),(342107,9,696387626047093271,1,1,2),(342143,9,321615959388172115,1,1,1),(342179,9,242745270761931503,1,1,2),(342187,9,376077937030973575,1,1,3),(342197,9,113500914645719705,1,1,1),(342233,9,648168027541392245,1,1,1),(342239,9,725512515798122099,1,1,1),(342257,9,47958867948931325,1,1,1),(342283,9,581714623346326183,1,1,1),(342299,9,535120690294151255,1,1,1),(342319,9,490553477661396835,1,1,1),(342337,9,256353604568104429,1,1,2),(342347,9,288061730047867751,1,1,1),(342359,9,133344386543376923,1,1,1),(342373,9,120105455200694569,1,1,2),(342379,9,568093261442760391,1,1,2),(342389,9,25442404832148185,1,1,1),(342449,9,703519067762941757,1,0,0),(342467,9,512014457699061071,1,1,2),(342527,9,322786960213054931,1,1,1),(342569,9,40497171894568037,1,1,1),(342593,9,284863777989349613,1,1,2),(342599,9,395159748946628075,1,1,1),(342607,9,453830472981580483,1,1,1),(342647,9,450283934869754747,1,1,1),(342653,9,249102109158788465,1,1,1),(342659,9,356591709173611919,1,1,3),(342673,9,328239737583525853,1,1,2),(342697,9,446286221909120485,1,1,3),(342733,9,708375983664157921,1,0,0),(342757,9,703728608577112489,1,0,0),(342799,9,29919394954769155,1,1,2),(342803,9,155379843994726847,1,1,2),(342863,9,591949273560416195,1,1,1),(342869,9,372250817423304569,1,1,1),(342899,8,383935183665310175,1,1,2),(342929,8,646160580177142493,1,1,1),(342949,8,360155627376059881,1,1,1),(342989,8,587583637967416289,1,1,3)]
def pmLateBlock314927_34 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(343019,8,168994499012193863,1,1,1),(343037,8,401721564867573233,1,1,3),(343073,8,310897538224332941,1,1,2),(343087,8,325738517911327843,1,1,1),(343153,8,625249267434335101,1,1,2),(343163,8,249753540629023607,1,1,1),(343177,8,321524418332701573,1,1,1),(343193,8,185693983937894069,1,1,1),(343199,8,340702974283508147,1,1,1),(343219,8,501521446944078751,1,1,1),(343237,8,729404155043974729,1,1,2),(343243,8,476619963196911079,1,1,2),(343289,8,380089342901302229,1,1,1),(343303,8,271444754057084971,1,1,2),(343307,8,69590173785335975,1,1,1),(343313,8,632795156381773661,1,1,1),(343327,8,485376932946664243,1,1,1),(343333,8,29646204910346857,1,2,34),(343373,8,373574985786634337,1,1,1),(343423,8,626983692729102931,1,1,2),(343433,8,590966166134396549,1,1,1),(343489,8,654232503294063469,1,1,1),(343517,8,450411166222996625,1,1,3),(343529,8,512479169007488933,1,1,2),(343543,8,709393315130654203,1,0,0),(343559,8,140601476820497195,1,1,2),(343579,8,626372587241722711,1,1,2),(343627,8,175815451019209831,1,1,1),(343639,8,456119078844884251,1,1,2),(343649,8,120560091892562765,1,1,1),(343667,8,244509416109133535,1,1,1),(343709,8,172222661757137,1,2,33),(343727,8,76383811831851491,1,1,2),(343769,8,211426315880258933,1,1,1),(343787,8,628287495073447751,1,1,1),(343817,8,157958010038833925,1,1,3),(343823,8,32349649611280643,1,1,1),(343829,8,321899231612092601,1,1,1),(343913,8,157208106365357093,1,1,1),(343933,8,672558741973775473,1,1,2),(343943,8,147186692037384107,1,1,1),(343963,8,550568383780455895,1,1,3),(343997,8,500172203472106289,1,1,2)]
def pmLateBlock314927_35 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(344017,8,677328279810866077,1,0,0),(344039,8,131335551256618187,1,1,1),(344053,8,21283161442566745,1,1,1),(344083,8,573459012664515775,1,1,3),(344117,8,482636491434510617,1,1,1),(344153,8,714721585028440565,1,0,0),(344167,8,613950223837504075,1,1,1),(344173,8,285534276764550337,1,1,1),(344189,8,163136620503746417,1,1,2),(344207,8,193912201365557123,1,1,1),(344209,8,47697794042319325,1,1,2),(344213,8,606404217105249593,1,1,1),(344237,8,191517883648118657,1,1,1),(344243,8,722117745607334303,1,0,0),(344257,8,174272444621122669,1,1,2),(344263,8,231851179510268779,1,1,2),(344269,8,688686433582310113,1,1,1),(344273,8,334856189853253277,1,1,2),(344293,8,440392669076521897,1,1,2),(344327,8,731979557691300395,1,0,0),(344347,8,77089760119074391,1,1,2),(344353,8,560492703747030925,1,1,3),(344363,8,120404646823075847,1,1,1),(344417,8,29340766952002637,1,1,1),(344423,8,26872907313722699,1,1,2),(344453,8,438414256512268937,1,1,1),(344479,8,330197190574011571,1,1,1),(344483,8,485883552632682479,1,1,1),(344497,8,288734599694436157,1,1,1),(344543,8,444555204614974835,1,1,1),(344567,8,548175656638781435,1,1,1),(344587,8,179788281900793255,1,1,1),(344599,8,599565805564886107,1,1,2),(344629,8,352128538986885913,1,1,1),(344683,8,239898874298716615,1,1,3),(344719,8,285748007681929603,1,1,1),(344749,8,726216300600527233,1,0,0),(344753,8,621423797346953789,1,1,1),(344759,8,84981477170145851,1,1,1),(344797,8,724887849031349137,1,0,0),(344819,8,221732675430485087,1,1,1),(344843,8,570077247665143463,1,1,1),(344857,8,22255730992478773,1,1,3),(344873,8,384822725578940261,1,1,1),(344887,8,180096628885482427,1,1,2),(344893,8,528988761274107313,1,1,2),(344909,8,131136730941876833,1,1,1),(344917,8,232913632073773945,1,1,1),(344957,8,219728518038589553,1,1,1),(344959,8,197973447997729363,1,1,2),(344963,8,473147202686066831,1,1,1),(344969,8,673211070179528837,1,0,0),(344987,8,411587918547092951,1,1,1)]
def pmLateBlock314927_36 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(345019,8,158836828189466935,1,1,2),(345047,8,722461307256266651,1,0,0),(345067,8,490637607637709383,1,1,5),(345089,8,649182449223322157,1,0,0),(345109,8,16349745310423993,1,1,2),(345133,8,244208146864028161,1,1,1),(345139,8,139729426159729183,1,1,2),(345193,8,712032911155403557,1,0,0),(345229,8,504021701305778209,1,1,1),(345259,8,146435784535860871,1,1,2),(345263,8,608536747775213027,1,1,2),(345307,8,481617882671248279,1,1,1),(345329,8,666952439937424637,1,0,0),(345379,8,258938258174347375,1,1,2),(345413,8,604974170589404105,1,1,3),(345463,8,514562532021572731,1,1,2),(345473,8,210306590701340333,1,1,2),(345487,8,11395851532270723,1,1,1),(345517,8,44333173259138689,1,1,1),(345533,8,355132187729003825,1,1,1),(345547,8,300411543510011623,1,1,4),(345599,8,8907040569431507,1,1,1),(345607,8,683960942578735915,1,0,0),(345637,8,662553920710843753,1,0,0),(345643,8,75045872113212679,1,1,2),(345659,8,343614736304439479,1,1,3),(345673,8,669706656069263557,1,0,0),(345679,8,563940051362329795,1,1,1),(345707,8,616675889752556999,1,0,0),(345727,8,259479390688963411,1,1,2),(345733,8,138878407273987465,1,1,1),(345739,8,175995168180994855,1,1,2),(345749,8,392421281456185145,1,1,1),(345757,8,281892819651172561,1,1,2),(345769,8,685281469849745893,1,0,0),(345817,8,259377539804439925,1,1,6),(345823,8,730165696552724083,1,0,0),(345853,8,501791625222462193,1,1,1),(345869,8,27369047530961825,1,1,2),(345887,8,644649363896198963,1,0,0),(345889,8,133919918805283213,1,1,2),(345907,8,292246272709007647,1,1,2),(345923,8,627557890028986319,1,0,0),(345937,8,364892245793004061,1,1,1),(345953,8,314669118737278541,1,1,1),(345979,8,683537520228248695,1,0,0)]
def pmLateBlock314927_37 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(346013,8,626312623315121105,1,0,0),(346043,8,158158191627599159,1,1,1),(346079,8,272157106952678771,1,1,2),(346097,8,244517890927838717,1,1,1),(346117,8,185316199832751625,1,1,1),(346133,8,251298906231227321,1,1,1),(346139,8,617102735642171735,1,0,0),(346147,8,575539238676801391,1,0,0),(346169,8,111666337423883669,1,1,1),(346187,8,40791904042167911,1,1,2),(346217,8,98344422626981669,1,1,2),(346223,8,14099394085089059,1,1,1),(346259,8,227264624428261439,1,1,1),(346303,8,291546451409765395,1,1,4),(346309,8,719258312460728905,1,0,0),(346337,8,116900583030923981,1,1,1),(346349,8,400041004125399617,1,1,1),(346369,8,376240616052025645,1,1,1),(346373,8,187497079415059721,1,1,1),(346393,8,563609202075677749,1,0,0),(346397,8,181821799680211025,1,1,1),(346399,8,170841311600893747,1,1,2),(346429,8,414164133433137073,1,1,2),(346433,8,305043145216667117,1,1,1),(346439,8,424851168453935339,1,1,3),(346447,8,452086114045707715,1,1,1),(346453,8,381817884776247673,1,1,2),(346547,8,18211067798176415,1,1,3),(346553,8,281600537723609621,1,1,1),(346559,8,441832485899772179,1,1,1),(346589,8,141699070313107601,1,1,1),(346607,8,569558964579904931,1,0,0),(346639,8,264770500445790211,1,1,2),(346649,8,427298973190371125,1,1,1),(346657,7,613778856747543181,1,1,2),(346667,7,108677707940065031,1,1,1),(346699,7,65854816066962535,1,1,2),(346763,7,177740829472590119,1,1,2),(346793,7,735275897128130021,1,0,0),(346849,7,704887839735662797,1,0,0),(346867,7,720306220059209311,1,0,0),(346873,7,112735093837077973,1,1,2),(346877,7,601309171741064945,1,1,1),(346903,7,297715577652526939,1,1,2),(346933,7,71103519022880281,1,1,1),(346939,7,353378025253744567,1,1,2),(346943,7,462743661708152723,1,1,2)]
def pmLateBlock314927_38 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(347003,7,461386068080664695,1,1,1),(347057,7,41469687769359677,1,1,1),(347059,7,216147827954784415,1,1,2),(347063,7,501109054578829115,1,1,1),(347069,7,407428125072213809,1,1,1),(347099,7,609225242961387671,1,0,0),(347129,7,296636259970506965,1,1,2),(347143,7,339109729248389419,1,1,1),(347167,7,478258628833595443,1,1,3),(347177,7,322491944687436389,1,1,2),(347183,7,237873731873944163,1,1,1),(347197,7,102040196122955953,1,1,1),(347227,7,509315058404507671,1,1,1),(347233,7,404358979585549645,1,1,7),(347239,7,568215004771307083,1,1,2),(347287,7,734864242874553307,1,0,0),(347297,7,663897660030335501,1,0,0),(347317,7,186217062299538073,1,1,4),(347329,7,495996082229416045,1,1,2),(347359,7,136229437772806771,1,1,2),(347437,7,595259854439893249,1,0,0),(347443,7,50920932028281631,1,1,1),(347489,7,338450793632741453,1,1,2),(347513,7,334984139009639765,1,1,1),(347519,7,724952746245740627,1,0,0),(347533,7,193080116420694817,1,1,1),(347539,7,567550225971792703,1,1,2),(347563,7,213297283976924551,1,1,2),(347587,7,690039450061477711,1,0,0),(347609,7,476993556395121269,1,1,1),(347629,7,309664215695598913,1,1,2),(347707,7,647950756877659831,1,0,0),(347717,7,339835316162605769,1,1,1),(347729,7,153669322219589405,1,1,2),(347759,7,715094304459189539,1,0,0),(347773,7,557916528915915121,1,0,0),(347779,7,254835944944150927,1,1,2),(347813,7,728474810245928681,1,0,0),(347849,7,456142542661878341,1,1,2),(347899,7,3809895458233591,1,1,1),(347933,7,524260252237044305,1,0,0),(347959,7,557186695286450107,1,1,1),(347969,7,234705090848858093,1,1,1),(347983,7,561521703197967811,1,0,0),(347987,7,645698444322096767,1,0,0),(347989,7,410632540955103097,1,1,2),(347993,7,546137549936426741,1,1,1)]
def pmLateBlock314927_39 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(348017,7,390520332208714877,1,1,2),(348043,7,273537633484593703,1,1,2),(348053,7,679303954351288889,1,0,0),(348077,7,485892473602264193,1,1,1),(348149,7,189445830654282329,1,1,3),(348163,7,724860373433637391,1,0,0),(348217,7,699784364966364565,1,0,0),(348239,7,153862895771645123,1,1,1),(348247,7,510072280616088859,1,0,0),(348253,7,160478960881799185,1,1,3),(348259,7,238021136699950639,1,1,3),(348269,7,186580454640673985,1,1,2),(348287,7,490093777445994323,1,0,0),(348323,7,625979224034743535,1,0,0),(348353,7,458545482949762157,1,1,2),(348367,7,530163794281030723,1,1,4),(348389,7,3627869889041321,1,1,1),(348407,7,639335551660007675,1,0,0),(348437,7,244904755768751801,1,1,1),(348443,7,672752967288478295,1,0,0),(348457,7,526865234307617125,1,0,0),(348463,7,427860480158600035,1,1,1),(348487,7,310858011662622955,1,1,1),(348527,7,266768884945454627,1,1,1),(348547,7,14726713140471439,1,1,2),(348553,7,225612883524844165,1,1,1),(348563,7,545236563603512639,1,0,0),(348583,7,264991311091308043,1,1,2),(348617,7,58085414565221189,1,1,1),(348637,7,703233186859846801,1,0,0),(348709,7,49248935744053609,1,1,1),(348739,7,266114586755207887,1,1,2),(348757,7,150981830750567545,1,1,6),(348779,7,219909775672477127,1,1,1),(348827,7,29850137164270295,1,1,3),(348833,7,260083856908266509,1,1,2),(348883,7,525171948573287167,1,0,0),(348889,7,254854268479426933,1,1,1),(348917,7,380429623937606489,1,1,2),(348919,7,117252935241533179,1,1,7),(348949,7,198726490256924857,1,1,2),(348989,7,292361295895346609,1,1,1)]
def pmLateBlock314927_40 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(349039,7,522080962212886051,1,0,0),(349043,7,317365638742238687,1,1,1),(349079,7,12928379155460315,1,1,1),(349093,7,430499423887870441,1,1,2),(349099,7,153521104777494919,1,1,3),(349109,7,129390718062523289,1,1,1),(349177,7,530413488251521237,1,0,0),(349183,7,142816230565417939,1,1,2),(349187,7,321528293592421391,1,1,2),(349199,7,173959826292291587,1,1,2),(349303,7,263966270022351739,1,1,1),(349313,7,400282413553165229,1,1,1),(349337,7,109687949083625141,1,1,1),(349369,7,511633817737634581,1,0,0),(349373,7,742877251848259121,1,0,0),(349379,7,33930521981361743,1,1,1),(349387,7,564072549801207271,1,0,0),(349397,7,208287227220022265,1,1,1),(349403,7,478270022347664279,1,0,0),(349409,7,52478637101819597,1,1,2),(349423,7,723344883333923491,1,0,0),(349477,7,349636448306921065,1,1,3),(349493,7,734082538317663257,1,0,0),(349499,7,428992881831063479,1,0,0),(349507,7,482703519977524687,1,0,0),(349519,7,469594883362065859,1,1,3),(349529,7,703700659894548725,1,0,0),(349579,7,547142258196342823,1,0,0),(349589,7,60910765471904825,1,1,1),(349603,7,12355134175366639,1,1,2),(349663,7,510207951527623027,1,0,0),(349667,7,237624172970392751,1,1,2),(349697,7,565162465450041389,1,0,0),(349709,7,702871694116688033,1,0,0),(349717,7,643886510144675257,1,0,0),(349729,7,205805514988818061,1,1,2),(349753,7,248313518103803797,1,1,2),(349759,7,190759920695234707,1,1,2),(349787,7,405500365319382551,1,0,0),(349793,7,313098525445301069,1,1,2),(349813,7,169972307790489049,1,1,2),(349829,7,462778167019065737,1,0,0),(349837,7,214934694847727137,1,1,1),(349849,7,665524164990563509,1,0,0),(349907,7,202969467426753791,1,1,1),(349913,7,426828463121204597,1,1,2),(349919,7,275745675000868979,1,1,3),(349927,7,630514048071994315,1,0,0),(349933,7,319669586385569857,1,1,1),(349939,7,258851314824035935,1,1,1),(349949,7,119407741901967089,1,1,3),(349963,7,19285783733494951,1,1,1),(349967,7,653909048715938051,1,0,0)]
def pmLateBlock314927_41 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(350003,7,134348022598439711,1,1,1),(350033,7,301608535602485789,1,1,2),(350039,7,148249840679238683,1,1,1),(350087,7,402107748833026475,1,1,1),(350089,7,682592067801713797,1,0,0),(350093,7,7058964273421601,1,1,1),(350107,7,174118402036669399,1,1,1),(350137,7,173349230180690965,1,1,3),(350159,7,405019628986724675,1,0,0),(350179,7,151224600362253487,1,1,1),(350213,7,385387210033127945,1,0,0),(350219,7,331049245027875239,1,1,6),(350237,7,504835060011468113,1,0,0),(350249,7,102097793125860965,1,1,1),(350257,7,458690597144146621,1,0,0),(350293,7,727606305330685561,1,0,0),(350347,7,192437008120662823,1,1,4),(350377,7,518467692714846181,1,0,0),(350423,7,674213689697650331,1,0,0),(350429,7,565139477030237585,1,0,0),(350437,7,417738074100702121,1,0,0),(350443,7,471682465358021959,1,0,0),(350447,7,287362728738497699,1,1,1),(350453,7,736271719089689945,1,0,0),(350459,7,288704687379789047,1,1,1),(350503,7,76701710793875083,1,1,2),(350549,7,446501198374499705,1,0,0),(350563,7,695196000824991535,1,0,0),(350587,7,170883270123645559,1,1,1),(350593,7,23740599585325741,1,1,2),(350629,7,392635060089388009,1,0,0),(350657,7,661899143778191213,1,0,0),(350663,7,309891009988998251,1,1,2),(350677,7,53728849455829753,1,1,1),(350699,7,381500335789466183,1,1,1),(350719,7,157860724684673491,1,1,2),(350737,7,495709022966679133,1,0,0),(350747,7,635070817617387863,1,0,0),(350767,7,309510439347007075,1,1,3),(350783,7,708232662698023571,1,0,0),(350789,7,121336419356050121,1,1,1),(350803,7,82080243401021311,1,1,1),(350809,7,464039435444189173,1,0,0),(350843,7,185358229538023799,1,1,1),(350887,7,625949984089947403,1,0,0),(350899,7,146447780722082719,1,1,3),(350947,7,280079678323047343,1,1,1),(350963,7,41436533243349599,1,1,2),(350989,7,563528251591200673,1,0,0)]
def pmLateBlock314927_42 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(351047,7,579601186268276459,1,0,0),(351053,7,563761379358642785,1,0,0),(351059,7,422707071232591487,1,0,0),(351077,7,527190501059371817,1,0,0),(351097,7,537833415425044309,1,0,0),(351133,7,664003923848801233,1,0,0),(351157,7,341679343914576793,1,1,3),(351179,7,461433028878255335,1,0,0),(351217,7,376450871553843709,1,1,2),(351223,7,423597620710129147,1,0,0),(351229,7,86512890056653297,1,1,2),(351257,7,25458242412047669,1,1,1),(351259,7,101059527162338647,1,1,2),(351269,7,110607696246890345,1,1,1),(351287,7,463947524011391675,1,0,0),(351293,7,600819963040207025,1,0,0),(351343,7,486966106226054947,1,0,0),(351347,7,459183002351279327,1,0,0),(351383,6,411728273638778843,1,1,2),(351397,6,165862418984324329,1,1,2),(351413,6,308428139212533401,1,1,2),(351437,6,500281303689050849,1,1,1),(351469,6,270210757229709889,1,1,3),(351479,6,510753725639307515,1,1,2),(351497,6,290186321473805573,1,1,1),(351503,6,390318565960508675,1,1,3),(351517,6,62234683684516945,1,1,3),(351529,6,127133594914014565,1,1,2),(351563,6,45274014495166823,1,1,1),(351587,6,723397661234295599,1,0,0),(351599,6,265832652757570595,1,1,2),(351643,6,61848717715719127,1,1,2),(351707,6,19172950277211287,1,1,1),(351727,6,422994689807928739,1,1,1),(351733,6,463302523898190937,1,0,0),(351749,6,419149889080269833,1,1,2),(351763,6,259791194458222783,1,1,2),(351773,6,335050509645250385,1,1,1),(351803,6,337030362551011511,1,1,1),(351829,6,371493901683800185,1,1,1),(351847,6,450178620020162635,1,1,5),(351859,6,170793942066753247,1,1,1),(351887,6,261715619436024707,1,1,1),(351913,6,451399786119723493,1,0,0),(351929,6,427589502060734741,1,0,0),(351959,6,579757628701759643,1,0,0)]
def pmLateBlock314927_43 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(352007,6,627055837447939115,1,0,0),(352043,6,551031074187923975,1,0,0),(352049,6,717451601548007357,1,0,0),(352057,6,92399922313765525,1,1,4),(352069,6,635733039040036297,1,0,0),(352097,6,519849102326754893,1,0,0),(352109,6,334367361740089793,1,1,1),(352123,6,708419260819083895,1,0,0),(352133,6,703017430170083465,1,0,0),(352193,6,589872990256232813,1,0,0),(352217,6,691647288729466997,1,0,0),(352229,6,286260450778713257,1,1,1),(352237,6,54179637175234369,1,1,2),(352249,6,231166989361497301,1,1,2),(352267,6,188462452866611623,1,1,6),(352273,6,684420262388611165,1,0,0),(352309,6,367006016044768537,1,1,1),(352327,6,167306512370814955,1,1,1),(352333,6,235751086016427361,1,1,2),(352349,6,686536180241040401,1,0,0),(352357,6,507407311022279209,1,0,0),(352369,6,398680360000874365,1,1,1),(352399,6,297616435413520771,1,1,2),(352403,6,510351958580974655,1,0,0),(352459,6,234550442082579943,1,1,2),(352483,6,559110825250749871,1,0,0),(352489,6,289765560147656869,1,1,3),(352523,6,334648354807979687,1,1,2),(352543,6,366998204896054579,1,0,0),(352579,6,316518101525414863,1,1,2),(352589,6,149420131460162657,1,1,2),(352607,6,103990214832983027,1,1,1),(352637,6,103797946526252657,1,1,1),(352739,6,707333588305506479,1,0,0),(352753,6,514280362920776701,1,0,0),(352757,6,443158962686082137,1,0,0),(352813,6,738848671686236161,1,0,0),(352817,6,266666572027756733,1,1,1),(352819,6,453081442892295199,1,0,0),(352837,6,297520918000745161,1,1,2),(352853,6,559306572683779193,1,0,0),(352867,6,620694935986070575,1,0,0),(352883,6,747207566228563679,1,0,0),(352909,6,178978651309491745,1,1,2),(352939,6,694154070819057799,1,0,0),(352949,6,80742829696160921,1,1,2),(352973,6,225936962865293537,1,1,1)]
def pmLateBlock314927_44 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(353047,6,481665443693891419,1,0,0),(353057,6,24156863494890893,1,1,1),(353069,6,333746763699857153,1,1,1),(353099,6,577826785675034471,1,0,0),(353117,6,98520220090299665,1,1,3),(353147,6,329944346822883959,1,1,1),(353149,6,174064120157794417,1,1,1),(353173,6,205137552490072633,1,1,1),(353237,6,248757840120203513,1,1,1),(353293,6,724354946071806625,1,0,0),(353317,6,683633837597806441,1,0,0),(353329,6,726358340953724605,1,0,0),(353359,6,77932907985785539,1,1,3),(353429,6,173474133749942585,1,1,1),(353443,6,51722160569950447,1,1,2),(353453,6,650359064534888321,1,0,0),(353489,6,197246808876001949,1,1,5),(353527,6,672565981388102395,1,0,0),(353567,6,550194064109899571,1,0,0),(353603,6,625607833759415759,1,0,0),(353629,6,392618637961509649,1,0,0),(353653,6,85413521839455961,1,1,2),(353657,6,253535262647467349,1,1,2),(353677,6,460578504179437345,1,0,0),(353687,6,74434993366793435,1,1,3),(353699,6,445735028135266799,1,0,0),(353737,6,612960079589064517,1,0,0),(353747,6,357527206367173631,1,0,0),(353777,6,158899457215815677,1,1,2),(353783,6,383979387759285755,1,0,0),(353797,6,116833273586879497,1,1,1),(353807,6,50381052809282051,1,1,1),(353813,6,89586447106651577,1,1,1),(353819,6,245736647725068119,1,1,7),(353833,6,336244641664981093,1,0,0),(353867,6,686345628551360615,1,0,0),(353897,6,599091669251684645,1,0,0),(353917,6,681546713140876657,1,0,0),(353929,6,479740448762999173,1,0,0),(353939,6,656753695021606463,1,0,0)]
def pmLateBlock314927_45 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(354007,6,699783128978378395,1,0,0),(354023,6,196456489959414731,1,1,1),(354037,6,518613960759862105,1,0,0),(354043,6,393218284245862135,1,0,0),(354073,6,416475621668085301,1,0,0),(354097,6,523095717101576125,1,0,0),(354139,6,680755486680448279,1,0,0),(354143,6,142722878853838835,1,1,3),(354149,6,143044447709765417,1,1,1),(354163,6,144275010240744415,1,1,3),(354169,6,269921655528401749,1,1,3),(354209,6,44747142771866381,1,1,1),(354247,6,430754059603787371,1,0,0),(354253,6,243488085276876769,1,1,1),(354259,6,79800598605291007,1,1,2),(354307,6,430772548878418447,1,0,0),(354317,6,90954822329740961,1,1,1),(354323,6,362985008840248511,1,0,0),(354329,6,582785213580775733,1,0,0),(354337,6,109555524539942029,1,1,2),(354353,6,274565233478099645,1,1,5),(354373,6,251974292788618441,1,0,0),(354377,6,28313173520223941,1,1,2),(354443,6,88538617514783015,1,1,4),(354463,6,417687174656421811,1,0,0),(354469,6,156376543276633321,1,1,2),(354479,6,306615948164323811,1,0,0),(354533,6,635346905907052457,1,0,0),(354539,6,301003475295537479,1,1,1),(354553,6,123205910044559317,1,1,2),(354587,6,59647034602565207,1,1,2),(354619,6,71049022555223479,1,1,4),(354643,6,460116409802560639,1,0,0),(354647,6,304625058682423835,1,1,3),(354667,6,516602043848839879,1,0,0),(354689,6,486673492284830381,1,0,0),(354703,6,704758062081459331,1,0,0),(354727,6,692710199946057739,1,0,0),(354737,6,275313118357901117,1,1,2),(354743,6,564339983695264571,1,0,0),(354763,6,400304528253279463,1,0,0),(354779,6,496454916715053719,1,0,0),(354799,6,262539878593168291,1,0,0),(354829,6,688655462259141793,1,0,0),(354833,6,602765085418190429,1,0,0),(354839,6,89683357107581531,1,1,1),(354847,6,496864553020907059,1,0,0),(354869,6,147778281382679321,1,1,1),(354877,6,314724229737034417,1,0,0),(354883,6,403529352622414543,1,0,0),(354953,6,320401412640968069,1,0,0),(354973,6,366987743869967569,1,0,0),(354983,6,562017654097361675,1,0,0),(354997,6,406423590732028057,1,0,0)]
def pmLateBlock314927_46 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(355007,6,742696470762784787,1,0,0),(355009,6,723339724111170157,1,0,0),(355037,6,281574849201545105,1,0,0),(355039,6,119773954746160243,1,1,2),(355049,6,87646520595349157,1,1,2),(355057,6,339752507927760637,1,0,0),(355063,6,5829651162901243,1,1,1),(355073,6,358422805181558573,1,0,0),(355087,6,492982061698595587,1,0,0),(355093,6,56708889507965113,1,1,2),(355099,6,145394222541104215,1,1,2),(355109,6,2856373909032041,1,1,1),(355193,6,272028173202138965,1,0,0),(355297,6,647184019931265997,1,0,0),(355339,6,598103693521969063,1,0,0),(355343,6,471878908890395651,1,0,0),(355379,6,584684402745432095,1,0,0),(355417,6,330270150933333493,1,0,0),(355427,6,636573035464066607,1,0,0),(355457,6,131021842998553517,1,1,1),(355463,6,52273817006052011,1,1,2),(355483,6,371173207715847895,1,0,0),(355499,6,527378494959652487,1,0,0),(355507,6,543103719121034143,1,0,0),(355513,6,264237544119360277,1,1,2),(355519,6,180314882929956883,1,1,2),(355529,6,376963127205979205,1,0,0),(355549,6,114717012675381649,1,1,3),(355609,6,393176289824540725,1,0,0),(355633,6,364284512568975805,1,0,0),(355669,6,250224717615783289,1,1,3),(355679,6,359496247680728051,1,0,0),(355697,6,95255547099016829,1,1,2),(355717,6,54593284171008649,1,1,2),(355723,6,279054219709120039,1,0,0),(355753,6,712894375903053541,1,0,0),(355763,6,142523434927321247,1,1,1),(355777,6,429371002150552429,1,0,0),(355799,6,598173702351572891,1,0,0),(355819,6,365780728346991175,1,0,0),(355847,6,463101363643380011,1,0,0),(355913,6,336478118162454725,1,0,0),(355933,6,17562343951473169,1,1,2),(355939,6,421014480913877551,1,0,0),(355967,6,251551196968763219,1,0,0),(355969,6,249086310224073133,1,1,1)]
def pmLateBlock314927_47 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(356023,6,432473059060964923,1,0,0),(356039,6,687105606982163819,1,0,0),(356093,6,93820810724837105,1,1,1),(356113,6,618392286848578909,1,0,0),(356123,6,394617426844448855,1,0,0),(356129,6,71437050339838349,1,1,1),(356137,6,311905119679828837,1,0,0),(356143,6,668747429622039907,1,0,0),(356173,6,270314754757516897,1,0,0),(356197,6,38056258211945257,1,1,2),(356219,6,380175773304179831,1,0,0),(356243,6,543936272502484799,1,0,0),(356263,6,541310858615639563,1,0,0),(356299,6,201697563057016039,1,1,1),(356327,6,76914651880111307,1,1,2),(356333,6,521492275489991489,1,0,0),(356387,6,552958444609753967,1,0,0),(356443,6,612638793803030551,1,0,0),(356449,6,313651403876897101,1,0,0),(356453,6,65373130074751529,1,1,1),(356467,6,14538481566523615,1,1,3),(356479,6,71160871777293139,1,1,1),(356509,6,386685206114092753,1,0,0),(356549,6,593335373151500873,1,0,0),(356563,6,196229682478264063,1,0,0),(356579,6,603658770266826671,1,0,0),(356647,6,696389867754690187,1,0,0),(356663,6,524714573611377083,1,0,0),(356737,6,354683066251512493,1,0,0),(356803,6,27314814002054479,1,1,2),(356869,6,639509431252983817,1,0,0),(356887,6,127021512630609499,1,1,2),(356893,6,603515456467770193,1,0,0),(356927,6,466185122430278291,1,0,0),(356929,6,252002005446424813,1,0,0),(356933,6,157366066105857737,1,0,0),(356947,6,346851168856196479,1,0,0),(356969,6,169707164441275685,1,1,1),(356989,6,130136354606633329,1,1,3),(356999,6,284232815091980459,1,0,0)]
def pmLateBlock314927_48 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(357047,6,711645831717092411,1,0,0),(357073,6,69891102945666205,1,1,4),(357079,6,50045807101197979,1,1,3),(357083,6,236433068976189335,1,0,0),(357103,6,128974948298227363,1,1,1),(357107,6,171496547920644191,1,0,0),(357109,6,3441601457688409,1,1,1),(357139,6,230188294548902335,1,0,0),(357179,6,558553393680330167,1,0,0),(357229,6,140470356641174977,1,0,0),(357263,6,661905084818834051,1,0,0),(357283,6,699937035968082415,1,0,0),(357293,6,45342827967933569,1,1,1),(357319,6,86683233688936555,1,1,2),(357349,6,596064279592446121,1,0,0),(357353,6,465845919275309477,1,0,0),(357359,6,378340547267560355,1,0,0),(357377,6,127504971023211053,1,1,3),(357389,6,347247599748785825,1,0,0),(357437,6,321751282076580017,1,0,0),(357473,6,504685057153056077,1,0,0),(357503,5,529018937526048083,1,0,0),(357509,5,359429146037238665,1,0,0),(357517,5,614721634826960929,1,0,0),(357559,5,7376429693918779,1,1,1),(357563,5,706655683950667319,1,0,0),(357583,5,158318193124985923,1,1,1),(357587,5,540510796829338367,1,0,0),(357593,5,603890256590874485,1,0,0),(357613,5,758689612272264769,1,0,0),(357619,5,760926089647371871,1,0,0),(357649,5,654366118580578141,1,0,0),(357653,5,168489435359067833,1,1,1),(357667,5,350027761423949935,1,0,0),(357677,5,653421534126078209,1,0,0),(357683,5,745311812909290271,1,0,0),(357689,5,219683026156268693,1,1,1),(357703,5,557349035240583403,1,0,0),(357727,5,172609264705390579,1,1,2),(357733,5,414712180269967657,1,0,0),(357737,5,38997985112991269,1,1,2),(357739,5,363307127564972743,1,0,0),(357767,5,461776671386159531,1,0,0),(357779,5,200212387880602943,1,1,1),(357787,5,668088059572025815,1,0,0),(357793,5,51522999289201933,1,1,1),(357809,5,757230921990247229,1,0,0),(357817,5,416570374348320277,1,0,0),(357823,5,469451181517913875,1,0,0),(357829,5,735472324294566217,1,0,0),(357839,5,435835089134762819,1,0,0),(357859,5,756240303275702959,1,0,0),(357913,5,102729943013483317,1,1,2),(357977,5,741914374245551093,1,0,0),(357983,5,255646275757597427,1,0,0),(357989,5,594801441658177577,1,0,0),(357997,5,213224130801618625,1,1,3)]
def pmLateBlock314927_49 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(358069,5,214359195056472217,1,1,2),(358073,5,599329842939087125,1,0,0),(358103,5,177634429656367259,1,1,1),(358109,5,610929708882596753,1,0,0),(358153,5,721006308323570437,1,0,0),(358157,5,689744994516837281,1,0,0),(358159,5,110478649820298499,1,1,3),(358213,5,124862417808928201,1,1,2),(358223,5,147056824854297539,1,1,1),(358229,5,190173852922686329,1,1,1),(358243,5,738504141232840495,1,0,0),(358273,5,596449664303135917,1,0,0),(358277,5,94462691446634633,1,1,1),(358279,5,290055776834906539,1,0,0),(358297,5,601865115116031925,1,0,0),(358313,5,421180322205015269,1,0,0),(358327,5,237723903700520251,1,0,0),(358349,5,99119724650664929,1,1,3),(358417,5,282870922521677917,1,0,0),(358427,5,609386039329862999,1,0,0),(358447,5,143504301025335907,1,1,1),(358459,5,740811215797243063,1,0,0),(358483,5,550550353482669439,1,0,0),(358487,5,153508248255057179,1,1,1),(358573,5,509070605636578177,1,0,0),(358607,5,440474025218246723,1,0,0),(358613,5,83987962330045433,1,1,1),(358637,5,343207403689394753,1,0,0),(358669,5,219426612948260257,1,0,0),(358697,5,487473698395535717,1,0,0),(358703,5,47729698936021859,1,1,1),(358727,5,148390567294128875,1,1,1),(358733,5,708153068815283297,1,0,0),(358747,5,544508027595755287,1,0,0),(358769,5,529900135857431165,1,0,0),(358783,5,598891096096899667,1,0,0),(358829,5,128588420399840897,1,1,1),(358847,5,135121657470064403,1,1,1),(358859,5,55615199653368551,1,1,2),(358867,5,286056817178653183,1,0,0),(358879,5,126691100107311475,1,1,1),(358903,5,337923968283408379,1,0,0),(358907,5,154770467212210679,1,1,1),(358909,5,734811119363854321,1,0,0),(358973,5,443746836379589297,1,0,0),(358979,5,605041511572671695,1,0,0),(358987,5,265230294327960679,1,0,0),(358993,5,284654688292266781,1,1,2),(358999,5,627273486760715035,1,0,0)]
def pmLateBlock314927_50 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(359027,5,393979161817443551,1,0,0),(359063,5,178185871210232795,1,0,0),(359069,5,48025927715067089,1,1,5),(359137,5,678678927083796685,1,0,0),(359147,5,290983446738257735,1,0,0),(359153,5,477800433875177213,1,0,0),(359167,5,451864980443328211,1,0,0),(359207,5,492523593811379339,1,0,0),(359209,5,74114257837885285,1,1,2),(359243,5,176046127204766567,1,1,1),(359263,5,393592118585619955,1,0,0),(359267,5,101486476171965743,1,1,3),(359279,5,1779561688634915,1,1,1),(359299,5,620014858854434959,1,0,0),(359323,5,144700496043640279,1,1,2),(359327,5,442864176284794547,1,0,0),(359357,5,339849404119669553,1,0,0),(359377,5,675754718918225821,1,0,0),(359389,5,367451437913707153,1,0,0),(359407,5,62272804550792611,1,1,2),(359417,5,653081824637008085,1,0,0),(359449,5,547257193319843125,1,0,0),(359477,5,589166599411393817,1,0,0),(359483,5,159049212989831351,1,1,1),(359509,5,161849761142862457,1,1,2),(359539,5,239363540299708639,1,1,3),(359587,5,468965496642850543,1,0,0),(359599,5,530046097456253923,1,0,0),(359657,5,43311427926809765,1,1,1),(359663,5,162463730155367075,1,0,0),(359713,5,129924043287237517,1,1,1),(359719,5,588702484981811851,1,0,0),(359747,5,51730935920243663,1,1,1),(359753,5,453915645755805125,1,0,0),(359767,5,466689212531663899,1,0,0),(359783,5,763083035168377163,1,0,0),(359837,5,449690448479087057,1,0,0),(359869,5,685596779356842289,1,0,0),(359897,5,81936960922681973,1,1,3),(359929,5,77268632807362261,1,1,1),(359987,5,127274884508287007,1,1,2)]
def pmLateBlock314927_51 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(360007,5,631816214344588267,1,0,0),(360023,5,21490325297997083,1,1,1),(360037,5,252224457773050921,1,0,0),(360049,5,212887630463635837,1,0,0),(360089,5,59604817643300021,1,1,2),(360163,5,263739864727579567,1,0,0),(360167,5,373937690234890187,1,0,0),(360169,5,410095309353912997,1,0,0),(360187,5,641945291730078967,1,0,0),(360197,5,580948984399159049,1,0,0),(360223,5,240460481372200243,1,0,0),(360229,5,710124960223317097,1,0,0),(360257,5,471821175906693101,1,0,0),(360287,5,323118870002113523,1,0,0),(360289,5,583038198326652493,1,0,0),(360293,5,617851291770317609,1,0,0),(360317,5,182998527665777777,1,0,0),(360323,5,379707650084198543,1,0,0),(360337,5,398180521254498013,1,0,0),(360407,5,438564312230499227,1,0,0),(360439,5,393605588643391483,1,0,0),(360457,5,577486119633688069,1,0,0),(360497,5,81201958265285309,1,1,2),(360509,5,750124940795430065,1,0,0),(360589,5,318828118427788321,1,0,0),(360593,5,379850646626632157,1,0,0),(360637,5,645991172684511793,1,0,0),(360649,5,496881276715921477,1,0,0),(360653,5,157466713736808161,1,0,0),(360749,5,580933719118067969,1,0,0),(360769,5,361316204967761389,1,0,0),(360779,5,74991305343140711,1,1,2),(360803,5,277695126579536687,1,0,0),(360817,5,456401037168802429,1,0,0),(360827,5,220943960379439223,1,0,0),(360853,5,225111281161151545,1,0,0),(360863,5,172564602538145459,1,1,2),(360869,5,235734776879706089,1,0,0),(360947,5,77950638153289055,1,1,4),(360953,5,552641463697859285,1,0,0),(360959,5,733998338902191059,1,0,0),(360979,5,167375925174797503,1,0,0),(360989,5,502180805636573009,1,0,0)]
def pmLateBlock314927_52 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(361003,5,349728920664344839,1,0,0),(361013,5,218269628915016473,1,0,0),(361069,5,127417849550556865,1,1,2),(361093,5,571972562917049737,1,0,0),(361183,5,608862680010647155,1,0,0),(361213,5,315402988860790513,1,0,0),(361217,5,2582281428449069,1,1,1),(361219,5,704158605166676239,1,0,0),(361223,5,624630659690424875,1,0,0),(361237,5,208667854210362553,1,0,0),(361279,5,44290405933703059,1,1,3),(361337,5,243682623273807701,1,0,0),(361349,5,428628534669594761,1,0,0),(361357,5,282206184105127201,1,0,0),(361363,5,75420007133061439,1,1,1),(361373,5,94351890992296913,1,1,1),(361409,5,482291363231966573,1,0,0),(361433,5,589823138437428341,1,0,0),(361447,5,444614093412516043,1,0,0),(361463,5,447087981574626299,1,0,0),(361469,5,713969511703281137,1,0,0),(361499,5,219867227536745303,1,0,0),(361507,5,15814907782717807,1,1,2),(361549,5,34431362882269537,1,1,1),(361577,5,757622603204436773,1,0,0),(361637,5,518387232670236905,1,0,0),(361643,5,188290236248036999,1,0,0),(361679,5,324079040838152771,1,0,0),(361687,5,697920147520031899,1,0,0),(361723,5,462117700454420215,1,0,0),(361727,5,337513807532505299,1,0,0),(361763,5,449108056452131951,1,0,0),(361769,5,184628247923072357,1,0,0),(361793,5,274027272214946285,1,0,0),(361799,5,117703994025294059,1,1,1),(361807,5,250763369734312387,1,0,0),(361843,5,577328508723647455,1,0,0),(361877,5,188879110803995705,1,0,0),(361903,5,536569069349842147,1,0,0),(361909,5,696042364630155673,1,0,0),(361919,5,533851988718681875,1,0,0),(361927,5,357945408387198571,1,0,0),(361967,5,259030070498616227,1,0,0),(361973,5,145023405984924761,1,0,0),(361979,5,495888575821804535,1,0,0),(361993,5,361712673007149061,1,0,0)]
def pmLateBlock314927_53 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(362003,5,741712950820294847,1,0,0),(362053,5,78735470171009737,1,1,1),(362059,5,127098399970624615,1,0,0),(362093,5,69550692169764545,1,1,1),(362099,5,346778056633755359,1,0,0),(362107,5,138590465655957367,1,0,0),(362137,5,494618028176858293,1,0,0),(362143,5,43946192767214515,1,0,0),(362147,5,240834063773559023,1,0,0),(362177,5,306533809690631789,1,0,0),(362203,5,469394290633059223,1,0,0),(362213,5,515436544459887017,1,0,0),(362233,5,755127038013819349,1,0,0),(362303,5,471225198851648915,1,0,0),(362309,5,557413770171419081,1,0,0),(362333,5,312574426671749393,1,0,0),(362339,5,661669094513614127,1,0,0),(362347,5,408166820498337991,1,0,0),(362353,5,12048277814008957,1,1,2),(362357,5,744280076237071577,1,0,0),(362393,5,637831815135469493,1,0,0),(362407,5,757156743450294283,1,0,0),(362429,5,500772725507941169,1,0,0),(362443,5,490776478316433127,1,0,0),(362449,5,372880701322249117,1,0,0),(362459,5,91748916686479511,1,1,1),(362473,5,252313608939679141,1,0,0),(362569,5,233455529917720261,1,0,0),(362599,5,487302836923181131,1,0,0),(362633,5,393324973675022213,1,0,0),(362693,5,663209304008555081,1,0,0),(362707,5,401938168663003903,1,0,0),(362717,5,6047244172837265,1,1,4),(362723,5,248687944590210479,1,0,0),(362743,5,589974759215609083,1,0,0),(362753,5,231782704906479917,1,0,0),(362759,5,81284873686746155,1,1,1),(362863,5,701189114444953123,1,0,0),(362903,5,511897257135371483,1,0,0),(362927,5,171064424649964259,1,0,0),(362953,5,341282478845748037,1,0,0),(362969,5,351003197075187317,1,0,0),(362977,5,503994224845239757,1,0,0),(362983,5,282802320524268235,1,0,0),(362987,5,503564135381680199,1,0,0)]
def pmLateBlock314927_54 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(363017,5,521581385966447621,1,0,0),(363019,5,44859340416102823,1,1,2),(363037,5,675280346858838865,1,0,0),(363043,5,24545585137307503,1,0,0),(363047,5,313395690388834187,1,0,0),(363059,5,560506846519277087,1,0,0),(363067,5,88352342865094327,1,0,0),(363149,5,734319776976759329,1,0,0),(363157,5,10573321780321081,1,1,2),(363173,5,272986903771384553,1,0,0),(363179,5,303322728775881863,1,0,0),(363199,5,378448605572184595,1,0,0),(363257,5,402785201886168533,1,0,0),(363269,5,751781685947218697,1,0,0),(363277,5,202829812052926369,1,0,0),(363313,5,411309884544404413,1,0,0),(363317,5,766369122000739865,1,0,0),(363359,5,136159560578029043,1,0,0),(363367,5,629342443537267531,1,0,0),(363373,5,680342502237978049,1,0,0),(363379,5,310880522024189407,1,0,0),(363397,5,187545315654222985,1,0,0),(363403,5,223854603599756839,1,0,0),(363437,5,115861391215155329,1,0,0),(363439,5,760554935427584227,1,0,0),(363463,5,422561862832389739,1,0,0),(363523,5,124732360470728719,1,0,0),(363529,5,0,0,0,0),(363533,5,507411185251429025,1,0,0),(363557,5,660919857486621545,1,0,0),(363569,5,726804203162619581,1,0,0),(363577,5,475661287275452821,1,0,0),(363589,5,287274640604449993,1,0,0),(363619,5,250133931799468591,1,0,0),(363659,5,571721191023273767,1,0,0),(363677,5,0,0,0,0),(363683,5,566729122253927663,1,0,0),(363719,5,150343766410596203,1,0,0),(363757,5,659872634573740609,1,0,0),(363767,5,158262562188979451,1,0,0),(363773,5,0,0,0,0),(363799,5,632443788537795931,1,0,0),(363809,5,713106786473542541,1,0,0),(363829,5,529014233572479001,1,0,0),(363887,5,72394613760422435,1,0,0),(363947,5,440623954284160391,1,0,0),(363949,5,0,0,0,0),(363967,5,32001572967214867,1,1,2),(363977,5,0,0,0,0),(363989,5,197924465324664569,1,0,0)]
def pmLateBlock314927_55 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(364027,5,503710454546394103,1,0,0),(364069,5,62042543963222377,1,0,0),(364073,5,0,0,0,0),(364079,5,0,0,0,0),(364103,5,341431229888944619,1,0,0),(364129,5,445892284664245069,1,0,0),(364187,5,38254297954239191,1,1,1),(364193,5,266533750668132365,1,0,0),(364213,5,425774646652942489,1,0,0),(364223,5,0,0,0,0),(364289,5,0,0,0,0),(364313,5,676536081846339125,1,0,0),(364333,5,0,0,0,0),(364349,5,390559349234815409,1,0,0),(364373,5,587557580035527545,1,0,0),(364417,5,582620089691817133,1,0,0),(364423,5,606363627228237739,1,0,0),(364433,5,170205187969482461,1,0,0),(364447,5,0,0,0,0),(364459,5,0,0,0,0),(364499,5,0,0,0,0),(364513,5,0,0,0,0),(364523,5,697846054169350727,1,0,0),(364537,5,0,0,0,0),(364543,5,272017815608785363,1,0,0),(364583,5,0,0,0,0),(364607,5,0,0,0,0),(364627,5,394337628958824319,1,0,0),(364643,5,0,0,0,0),(364657,5,379771319002343293,1,0,0),(364669,5,450683432922550129,1,0,0),(364699,5,482111488622515927,1,0,0),(364717,5,284678512323648385,1,0,0),(364739,5,0,0,0,0),(364753,5,609060970806161053,1,0,0),(364759,5,642465538269702811,1,0,0),(364829,5,132007220634401873,1,0,0),(364853,5,589765761601964057,1,0,0),(364873,5,0,0,0,0),(364879,5,208617531449890243,1,0,0),(364909,5,0,0,0,0),(364919,5,0,0,0,0),(364937,5,0,0,0,0),(364943,5,0,0,0,0),(364979,5,0,0,0,0),(364993,5,0,0,0,0),(364997,5,0,0,0,0)]
def pmLateBlock314927_56 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(365003,5,0,0,0,0),(365017,5,200834704248292981,1,0,0),(365039,5,385023739715431331,1,0,0),(365063,5,0,0,0,0),(365069,5,485974184727410849,1,0,0),(365089,5,0,0,0,0),(365119,5,0,0,0,0),(365129,5,138267857686281413,1,0,0),(365137,5,0,0,0,0),(365147,5,0,0,0,0),(365159,5,0,0,0,0),(365173,5,439951070596699609,1,0,0),(365179,5,0,0,0,0),(365213,5,0,0,0,0),(365249,5,0,0,0,0),(365257,5,161775139832254021,1,0,0),(365293,5,0,0,0,0),(365297,5,256918991221155581,1,0,0),(365327,5,194075059471318787,1,0,0),(365333,5,0,0,0,0),(365357,5,0,0,0,0),(365369,5,0,0,0,0),(365377,5,0,0,0,0),(365419,5,767559231283519687,1,0,0),(365423,5,492476401946516003,1,0,0),(365467,5,0,0,0,0),(365473,5,0,0,0,0),(365479,5,0,0,0,0),(365489,5,0,0,0,0),(365507,5,0,0,0,0),(365509,5,443882877450984265,1,0,0),(365537,5,0,0,0,0),(365557,5,0,0,0,0),(365567,5,0,0,0,0),(365587,5,0,0,0,0),(365627,5,0,0,0,0),(365669,5,0,0,0,0),(365683,5,0,0,0,0),(365689,5,0,0,0,0),(365699,5,0,0,0,0),(365747,5,0,0,0,0),(365749,5,0,0,0,0),(365759,5,0,0,0,0),(365773,5,0,0,0,0),(365797,4,135759384415636393,1,1,4),(365809,4,452538645901692157,1,0,0),(365837,4,235821701478115745,1,0,0),(365839,4,56091823270931203,1,1,1),(365903,4,448344920198028227,1,0,0),(365929,4,610671235119797797,1,0,0),(365969,4,256736864692801757,1,0,0),(365983,4,604442473668242611,1,0,0)]
def pmLateBlock314927_57 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(366013,4,610110541439716657,1,0,0),(366019,4,318811130578821967,1,0,0),(366029,4,85832841993260513,1,1,1),(366053,4,507489521990362793,1,0,0),(366077,4,479527661563384817,1,0,0),(366097,4,582115072626354781,1,0,0),(366103,4,381798622606674523,1,0,0),(366127,4,20263528635827299,1,1,2),(366133,4,496750754587743001,1,0,0),(366139,4,226007513124599479,1,0,0),(366167,4,628876832772406043,1,0,0),(366169,4,26381426641757173,1,1,2),(366173,4,109648969573203473,1,1,1),(366193,4,376376827390437757,1,0,0),(366217,4,82675392437959045,1,0,0),(366239,4,25384108032116147,1,1,2),(366259,4,5188641908756383,1,1,1),(366277,4,401560057337932873,1,0,0),(366287,4,766786638947450435,1,0,0),(366293,4,101361080905081337,1,1,1),(366307,4,591074576176537519,1,0,0),(366313,4,407402143336043173,1,0,0),(366329,4,368881250291882453,1,0,0),(366343,4,742149755123452459,1,0,0),(366347,4,523457146953895079,1,0,0),(366383,4,369474904680806243,1,0,0),(366397,4,581356067002820017,1,0,0),(366419,4,779514369031309439,1,0,0),(366433,4,373318781020272205,1,0,0),(366439,4,110035431935021899,1,0,0),(366463,4,87694294234810963,1,1,2),(366467,4,565510021239550607,1,0,0),(366497,4,391469845229947661,1,0,0),(366517,4,764817267887535001,1,0,0),(366547,4,752716852786901503,1,0,0),(366593,4,278854350770341421,1,0,0),(366599,4,63158438755367723,1,1,1),(366607,4,244499851257849859,1,0,0),(366677,4,27959401119070841,1,1,1),(366683,4,19145708081794583,1,1,1),(366697,4,169093332532547365,1,0,0),(366713,4,440818214321331797,1,0,0),(366727,4,539791787181528235,1,0,0),(366733,4,731237529622902817,1,0,0),(366853,4,112418530230009097,1,0,0),(366859,4,315010454084818087,1,0,0),(366869,4,624965181931000505,1,0,0),(366889,4,713104472727095653,1,0,0),(366907,4,53736729957378487,1,0,0),(366917,4,762680835848512457,1,0,0),(366923,4,431400662080910183,1,0,0),(366953,4,0,0,0,0),(366973,4,214488315439408753,1,0,0)]
def pmLateBlock314927_58 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(367007,4,156338377397489843,1,0,0),(367019,4,0,0,0,0),(367027,4,178973017827977887,1,0,0),(367033,4,90117754478508565,1,0,0),(367049,4,209603702274241349,1,0,0),(367069,4,24389364526949521,1,1,2),(367097,4,0,0,0,0),(367127,4,0,0,0,0),(367139,4,490695145894829423,1,0,0),(367163,4,713258557122008759,1,0,0),(367219,4,660418195729371871,1,0,0),(367229,4,29529144255872369,1,1,3),(367243,4,43757647646169895,1,1,3),(367259,4,0,0,0,0),(367273,4,589935818212828645,1,0,0),(367307,4,16272962465567207,1,1,1),(367309,4,203002888900716769,1,0,0),(367313,4,690609132932758685,1,0,0),(367357,4,510437588570706673,1,0,0),(367369,4,231007107622539013,1,0,0),(367397,4,3018285908725865,1,1,1),(367427,4,455811479194679759,1,0,0),(367453,4,770628284536425745,1,0,0),(367457,4,748388700792242765,1,0,0),(367469,4,724690748646113729,1,0,0),(367519,4,0,0,0,0),(367547,4,425541992484251447,1,0,0),(367573,4,687234336346661113,1,0,0),(367597,4,0,0,0,0),(367603,4,0,0,0,0),(367637,4,0,0,0,0),(367649,4,47608381077512333,1,0,0),(367663,4,96645910316972131,1,0,0),(367673,4,489100508726258069,1,0,0),(367687,4,417158294137211371,1,0,0),(367699,4,0,0,0,0),(367733,4,68278630924866521,1,0,0),(367777,4,252601614418954765,1,0,0),(367789,4,0,0,0,0),(367819,4,80630263957084135,1,1,2),(367849,4,0,0,0,0),(367853,4,219759856377248321,1,0,0),(367867,4,156160985961697015,1,0,0),(367883,4,611595326317165223,1,0,0),(367889,4,684790090735619933,1,0,0),(367909,4,5894856097633897,1,0,0),(367957,4,0,0,0,0)]
def pmLateBlock314927_59 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(368029,4,0,0,0,0),(368059,4,0,0,0,0),(368083,4,0,0,0,0),(368099,4,693840056847735983,1,0,0),(368107,4,0,0,0,0),(368129,4,350604060667148333,1,0,0),(368149,4,145077636659424697,1,0,0),(368153,4,169854612629478197,1,0,0),(368189,4,0,0,0,0),(368197,4,0,0,0,0),(368227,4,0,0,0,0),(368233,4,738590239220529445,1,0,0),(368273,4,749025750428203997,1,0,0),(368279,4,477426879649015259,1,0,0),(368287,4,272696026740685747,1,0,0),(368293,4,465173090110996201,1,0,0),(368323,4,0,0,0,0),(368359,4,0,0,0,0),(368363,4,144710382664084295,1,0,0),(368399,4,274572168266901251,1,0,0),(368443,4,240691392746350519,1,0,0),(368507,4,33704684897896055,1,1,3),(368513,4,0,0,0,0),(368539,4,508353566030819287,1,0,0),(368597,4,0,0,0,0),(368609,4,0,0,0,0),(368633,4,387410085339671765,1,0,0),(368647,4,114791454673208107,1,0,0),(368653,4,531543931465747105,1,0,0),(368689,4,490590296029448893,1,0,0),(368717,4,377775798524141921,1,0,0),(368729,4,345121450484462069,1,0,0),(368737,4,0,0,0,0),(368773,4,0,0,0,0),(368783,4,74729542131350915,1,0,0),(368833,4,685618532128558189,1,0,0),(368857,4,777387643548056437,1,0,0),(368899,4,132872117333185807,1,0,0),(368939,4,0,0,0,0),(368947,4,0,0,0,0)]
def pmLateBlock314927_60 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(369007,4,0,0,0,0),(369023,4,0,0,0,0),(369029,4,0,0,0,0),(369067,4,592113226013302663,1,0,0),(369077,4,0,0,0,0),(369079,4,0,0,0,0),(369119,4,0,0,0,0),(369133,4,0,0,0,0),(369137,4,517848701548504061,1,0,0),(369143,4,0,0,0,0),(369169,4,0,0,0,0),(369197,4,0,0,0,0),(369247,4,0,0,0,0),(369253,4,615900189751193641,1,0,0),(369263,4,0,0,0,0),(369269,4,0,0,0,0),(369283,4,0,0,0,0),(369319,4,0,0,0,0),(369353,4,182840431782350405,1,0,0),(369407,4,130971324974410451,1,0,0),(369469,4,0,0,0,0),(369487,4,46850003238973891,1,0,0),(369539,4,55377890526373007,1,0,0),(369553,4,539827581971393245,1,0,0),(369637,4,595642660111356073,1,0,0),(369647,4,0,0,0,0),(369659,4,0,0,0,0),(369673,4,751080954834573829,1,0,0),(369703,4,0,0,0,0),(369709,4,0,0,0,0),(369739,4,527744127257634919,1,0,0),(369793,4,674576342351877037,1,0,0),(369827,4,0,0,0,0),(369829,4,474899629581262057,1,0,0),(369833,4,311771775884973029,1,0,0),(369877,4,32598746234703865,1,0,0),(369893,4,0,0,0,0),(369913,4,0,0,0,0),(369917,4,0,0,0,0),(369947,4,0,0,0,0),(369959,4,0,0,0,0),(369983,4,0,0,0,0),(369997,4,0,0,0,0)]
def pmLateBlock314927_61 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(370003,4,0,0,0,0),(370009,4,375980565953792245,1,0,0),(370033,4,0,0,0,0),(370057,4,0,0,0,0),(370067,4,0,0,0,0),(370103,4,418582040124271931,1,0,0),(370159,4,655795477335853987,1,0,0),(370169,4,0,0,0,0),(370193,4,0,0,0,0),(370199,4,0,0,0,0),(370207,4,0,0,0,0),(370213,4,0,0,0,0),(370247,4,0,0,0,0),(370373,4,0,0,0,0),(370387,4,0,0,0,0),(370423,4,0,0,0,0),(370439,4,628872344782309931,1,0,0),(370463,4,0,0,0,0),(370477,4,0,0,0,0),(370493,4,0,0,0,0),(370529,4,0,0,0,0),(370537,4,0,0,0,0),(370547,4,0,0,0,0),(370597,4,713333509950229993,1,0,0),(370603,4,0,0,0,0),(370613,4,0,0,0,0),(370619,4,0,0,0,0),(370663,4,192279004513891531,1,0,0),(370673,4,0,0,0,0),(370687,4,0,0,0,0),(370723,4,0,0,0,0),(370759,4,0,0,0,0),(370793,4,0,0,0,0),(370813,4,594100071650847601,1,0,0),(370837,4,264441626542187833,1,0,0),(370873,4,0,0,0,0),(370879,4,0,0,0,0),(370883,4,0,0,0,0),(370897,4,0,0,0,0),(370919,4,0,0,0,0),(370949,4,0,0,0,0)]
def pmLateBlock314927_62 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(371027,4,0,0,0,0),(371069,4,0,0,0,0),(371083,4,0,0,0,0),(371087,4,0,0,0,0),(371143,4,0,0,0,0),(371153,4,0,0,0,0),(371177,4,0,0,0,0),(371179,4,0,0,0,0),(371213,4,0,0,0,0),(371227,4,0,0,0,0),(371233,4,0,0,0,0),(371237,4,0,0,0,0),(371249,4,0,0,0,0),(371257,4,0,0,0,0),(371299,4,0,0,0,0),(371303,4,0,0,0,0),(371339,4,0,0,0,0),(371353,4,0,0,0,0),(371359,4,0,0,0,0),(371383,4,0,0,0,0),(371387,4,0,0,0,0),(371389,4,0,0,0,0),(371417,4,0,0,0,0),(371447,4,0,0,0,0),(371453,4,0,0,0,0),(371479,4,0,0,0,0),(371509,4,0,0,0,0),(371513,4,0,0,0,0),(371549,4,0,0,0,0),(371573,4,0,0,0,0),(371587,4,0,0,0,0),(371627,4,0,0,0,0),(371633,4,0,0,0,0),(371639,4,0,0,0,0),(371663,4,0,0,0,0),(371669,4,0,0,0,0),(371699,4,0,0,0,0),(371719,4,0,0,0,0),(371737,4,0,0,0,0),(371779,4,0,0,0,0),(371797,4,0,0,0,0),(371837,4,0,0,0,0),(371843,4,0,0,0,0),(371857,4,0,0,0,0),(371873,4,0,0,0,0),(371927,4,0,0,0,0),(371929,4,0,0,0,0),(371957,4,0,0,0,0)]
def pmLateBlock314927_63 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(372013,4,0,0,0,0),(372049,4,0,0,0,0),(372059,4,0,0,0,0),(372067,4,0,0,0,0),(372137,4,0,0,0,0),(372167,4,0,0,0,0),(372173,4,0,0,0,0),(372179,4,0,0,0,0),(372223,4,0,0,0,0),(372263,4,0,0,0,0),(372269,4,0,0,0,0),(372277,4,0,0,0,0),(372293,4,0,0,0,0),(372299,4,0,0,0,0),(372313,4,0,0,0,0),(372353,4,0,0,0,0),(372367,4,0,0,0,0),(372377,4,0,0,0,0),(372397,4,0,0,0,0),(372409,4,0,0,0,0),(372413,4,0,0,0,0),(372473,4,0,0,0,0),(372497,4,0,0,0,0),(372523,4,0,0,0,0),(372539,4,0,0,0,0),(372607,4,0,0,0,0),(372613,4,0,0,0,0),(372629,4,0,0,0,0),(372637,4,0,0,0,0),(372677,4,0,0,0,0),(372689,4,0,0,0,0),(372707,4,0,0,0,0),(372719,4,0,0,0,0),(372733,4,0,0,0,0),(372763,4,0,0,0,0),(372769,4,0,0,0,0),(372773,4,0,0,0,0),(372797,4,0,0,0,0),(372803,4,0,0,0,0),(372809,4,0,0,0,0),(372817,4,0,0,0,0),(372829,4,0,0,0,0),(372833,4,0,0,0,0),(372839,4,0,0,0,0),(372847,4,0,0,0,0),(372859,4,0,0,0,0),(372917,4,0,0,0,0),(372943,4,0,0,0,0),(372973,4,0,0,0,0),(372979,4,0,0,0,0)]
def pmLateBlock314927_64 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(373007,4,0,0,0,0),(373019,4,0,0,0,0),(373049,4,0,0,0,0),(373063,4,0,0,0,0),(373127,4,0,0,0,0),(373187,4,0,0,0,0),(373193,4,0,0,0,0),(373207,4,0,0,0,0),(373229,4,0,0,0,0),(373273,4,0,0,0,0),(373327,4,0,0,0,0),(373343,4,0,0,0,0),(373349,4,0,0,0,0),(373357,4,0,0,0,0),(373363,4,0,0,0,0),(373379,4,0,0,0,0),(373393,4,0,0,0,0),(373447,4,0,0,0,0),(373453,4,0,0,0,0),(373459,4,0,0,0,0),(373463,4,0,0,0,0),(373487,4,0,0,0,0),(373489,4,0,0,0,0),(373517,4,0,0,0,0),(373567,4,0,0,0,0),(373613,4,0,0,0,0),(373649,4,0,0,0,0),(373657,4,0,0,0,0),(373669,4,0,0,0,0),(373693,4,0,0,0,0),(373753,4,0,0,0,0),(373757,4,0,0,0,0),(373777,4,0,0,0,0),(373783,4,0,0,0,0),(373823,4,0,0,0,0),(373837,4,0,0,0,0),(373859,4,0,0,0,0),(373903,4,0,0,0,0),(373909,4,0,0,0,0),(373937,4,0,0,0,0),(373943,4,0,0,0,0),(373963,4,0,0,0,0),(373987,4,0,0,0,0),(373999,4,0,0,0,0)]
def pmLateBlock314927_68 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(377717,4,0,0,0,0),(377737,4,0,0,0,0),(377779,4,0,0,0,0),(377789,4,0,0,0,0),(377809,4,0,0,0,0),(377827,4,0,0,0,0),(377843,3,0,0,0,0),(377873,3,0,0,0,0),(377887,3,0,0,0,0),(377963,3,0,0,0,0),(377999,3,0,0,0,0)]
def pmLateBlock314927_69 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(378019,3,0,0,0,0),(378023,3,0,0,0,0),(378083,3,0,0,0,0),(378089,3,0,0,0,0),(378137,3,0,0,0,0),(378149,3,0,0,0,0),(378163,3,0,0,0,0),(378167,3,0,0,0,0),(378179,3,0,0,0,0),(378193,3,0,0,0,0),(378223,3,0,0,0,0),(378229,3,0,0,0,0),(378269,3,0,0,0,0),(378277,3,0,0,0,0),(378283,3,0,0,0,0),(378317,3,0,0,0,0),(378353,3,0,0,0,0),(378439,3,0,0,0,0),(378467,3,0,0,0,0),(378493,3,0,0,0,0),(378503,3,0,0,0,0),(378509,3,0,0,0,0),(378523,3,0,0,0,0),(378559,3,0,0,0,0),(378569,3,0,0,0,0),(378583,3,0,0,0,0),(378593,3,0,0,0,0),(378619,3,0,0,0,0),(378629,3,0,0,0,0),(378667,3,0,0,0,0),(378683,3,0,0,0,0),(378713,3,0,0,0,0),(378739,3,0,0,0,0),(378779,3,0,0,0,0),(378793,3,0,0,0,0),(378809,3,0,0,0,0),(378817,3,0,0,0,0),(378823,3,0,0,0,0),(378893,3,0,0,0,0),(378919,3,0,0,0,0),(378929,3,0,0,0,0),(378949,3,0,0,0,0),(378977,3,0,0,0,0),(378997,3,0,0,0,0)]
def pmLateBlock314927_70 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(379007,3,0,0,0,0),(379013,3,0,0,0,0),(379033,3,0,0,0,0),(379039,3,0,0,0,0),(379073,3,0,0,0,0),(379087,3,0,0,0,0),(379097,3,0,0,0,0),(379123,3,0,0,0,0),(379133,3,0,0,0,0),(379147,3,0,0,0,0),(379157,3,0,0,0,0),(379187,3,0,0,0,0),(379189,3,0,0,0,0),(379199,3,0,0,0,0),(379207,3,0,0,0,0),(379273,3,0,0,0,0),(379277,3,0,0,0,0),(379283,3,0,0,0,0),(379307,3,0,0,0,0),(379319,3,0,0,0,0),(379333,3,0,0,0,0),(379343,3,0,0,0,0),(379369,3,0,0,0,0),(379397,3,0,0,0,0),(379417,3,0,0,0,0),(379433,3,0,0,0,0),(379439,3,0,0,0,0),(379459,3,0,0,0,0),(379549,3,0,0,0,0),(379573,3,0,0,0,0),(379579,3,0,0,0,0),(379607,3,0,0,0,0),(379633,3,0,0,0,0),(379649,3,0,0,0,0),(379663,3,0,0,0,0),(379679,3,0,0,0,0),(379693,3,0,0,0,0),(379699,3,0,0,0,0),(379703,3,0,0,0,0),(379727,3,0,0,0,0),(379777,3,0,0,0,0),(379787,3,0,0,0,0),(379817,3,0,0,0,0),(379837,3,0,0,0,0),(379853,3,0,0,0,0),(379859,3,0,0,0,0),(379889,3,0,0,0,0),(379903,3,0,0,0,0),(379909,3,0,0,0,0),(379913,3,0,0,0,0),(379927,3,0,0,0,0),(379963,3,0,0,0,0),(379979,3,0,0,0,0),(379993,3,0,0,0,0),(379997,3,0,0,0,0),(379999,3,0,0,0,0)]
def pmLateBlock314927_71 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(380047,3,0,0,0,0),(380117,3,0,0,0,0),(380147,3,0,0,0,0),(380179,3,0,0,0,0),(380189,3,0,0,0,0),(380197,3,0,0,0,0),(380203,3,0,0,0,0),(380207,3,0,0,0,0),(380267,3,0,0,0,0),(380299,3,0,0,0,0),(380309,3,0,0,0,0),(380327,3,0,0,0,0),(380329,3,0,0,0,0),(380333,3,0,0,0,0),(380363,3,0,0,0,0),(380377,3,0,0,0,0),(380383,3,0,0,0,0)]
def pmScan3LateData314927 : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := [[],[],[],[],pmLateBlock314927_4,pmLateBlock314927_5,pmLateBlock314927_6,pmLateBlock314927_7,pmLateBlock314927_8,pmLateBlock314927_9,pmLateBlock314927_10,pmLateBlock314927_11,pmLateBlock314927_12,pmLateBlock314927_13,pmLateBlock314927_14,pmLateBlock314927_15,pmLateBlock314927_16,pmLateBlock314927_17,pmLateBlock314927_18,pmLateBlock314927_19,pmLateBlock314927_20,pmLateBlock314927_21,pmLateBlock314927_22,pmLateBlock314927_23,pmLateBlock314927_24,pmLateBlock314927_25,pmLateBlock314927_26,pmLateBlock314927_27,pmLateBlock314927_28,pmLateBlock314927_29,pmLateBlock314927_30,pmLateBlock314927_31,pmLateBlock314927_32,pmLateBlock314927_33,pmLateBlock314927_34,pmLateBlock314927_35,pmLateBlock314927_36,pmLateBlock314927_37,pmLateBlock314927_38,pmLateBlock314927_39,pmLateBlock314927_40,pmLateBlock314927_41,pmLateBlock314927_42,pmLateBlock314927_43,pmLateBlock314927_44,pmLateBlock314927_45,pmLateBlock314927_46,pmLateBlock314927_47,pmLateBlock314927_48,pmLateBlock314927_49,pmLateBlock314927_50,pmLateBlock314927_51,pmLateBlock314927_52,pmLateBlock314927_53,pmLateBlock314927_54,pmLateBlock314927_55,pmLateBlock314927_56,pmLateBlock314927_57,pmLateBlock314927_58,pmLateBlock314927_59,pmLateBlock314927_60,pmLateBlock314927_61,pmLateBlock314927_62,pmLateBlock314927_63,pmLateBlock314927_64,[],[],[],pmLateBlock314927_68,pmLateBlock314927_69,pmLateBlock314927_70,pmLateBlock314927_71,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_4 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 4 pmScan3LateData314927[4]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_5 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 5 pmScan3LateData314927[5]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_6 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 6 pmScan3LateData314927[6]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_7 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 7 pmScan3LateData314927[7]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_8 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 8 pmScan3LateData314927[8]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_9 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 9 pmScan3LateData314927[9]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_10 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 10 pmScan3LateData314927[10]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_11 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 11 pmScan3LateData314927[11]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_12 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 12 pmScan3LateData314927[12]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_13 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 13 pmScan3LateData314927[13]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_14 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 14 pmScan3LateData314927[14]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_15 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 15 pmScan3LateData314927[15]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_16 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 16 pmScan3LateData314927[16]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_17 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 17 pmScan3LateData314927[17]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_18 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 18 pmScan3LateData314927[18]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_19 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 19 pmScan3LateData314927[19]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_20 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 20 pmScan3LateData314927[20]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_21 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 21 pmScan3LateData314927[21]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_22 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 22 pmScan3LateData314927[22]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_23 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 23 pmScan3LateData314927[23]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_24 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 24 pmScan3LateData314927[24]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_25 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 25 pmScan3LateData314927[25]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_26 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 26 pmScan3LateData314927[26]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_27 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 27 pmScan3LateData314927[27]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_28 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 28 pmScan3LateData314927[28]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_29 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 29 pmScan3LateData314927[29]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_30 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 30 pmScan3LateData314927[30]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_31 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 31 pmScan3LateData314927[31]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_32 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 32 pmScan3LateData314927[32]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_33 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 33 pmScan3LateData314927[33]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_34 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 34 pmScan3LateData314927[34]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_35 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 35 pmScan3LateData314927[35]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_36 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 36 pmScan3LateData314927[36]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_37 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 37 pmScan3LateData314927[37]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_38 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 38 pmScan3LateData314927[38]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_39 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 39 pmScan3LateData314927[39]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_40 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 40 pmScan3LateData314927[40]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_41 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 41 pmScan3LateData314927[41]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_42 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 42 pmScan3LateData314927[42]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_43 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 43 pmScan3LateData314927[43]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_44 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 44 pmScan3LateData314927[44]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_45 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 45 pmScan3LateData314927[45]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_46 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 46 pmScan3LateData314927[46]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_47 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 47 pmScan3LateData314927[47]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_48 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 48 pmScan3LateData314927[48]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_49 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 49 pmScan3LateData314927[49]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_50 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 50 pmScan3LateData314927[50]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_51 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 51 pmScan3LateData314927[51]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_52 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 52 pmScan3LateData314927[52]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_53 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 53 pmScan3LateData314927[53]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_54 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 54 pmScan3LateData314927[54]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_55 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 55 pmScan3LateData314927[55]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_56 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 56 pmScan3LateData314927[56]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_57 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 57 pmScan3LateData314927[57]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_58 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 58 pmScan3LateData314927[58]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_59 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 59 pmScan3LateData314927[59]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_60 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 60 pmScan3LateData314927[60]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_61 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 61 pmScan3LateData314927[61]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_62 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 62 pmScan3LateData314927[62]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_63 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 63 pmScan3LateData314927[63]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_64 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 64 pmScan3LateData314927[64]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_68 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 68 pmScan3LateData314927[68]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_69 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 69 pmScan3LateData314927[69]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_70 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 70 pmScan3LateData314927[70]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927_71 : pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 71 pmScan3LateData314927[71]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314927All (i : ℕ) (ha : BlueP411SparseU.scan3Allowed i) :
    pmScan3ResidualBlockCert pmScan3SharedUAt 314927 397284 i pmScan3LateData314927[i]! := by
  unfold BlueP411SparseU.scan3Allowed at ha
  by_cases hh36 : i<36
  ·
    by_cases hh20 : i<20
    ·
      by_cases hh12 : i<12
      ·
        by_cases hh8 : i<8
        ·
          by_cases hh6 : i<6
          ·
            by_cases hh5 : i<5
            ·
              have he : i=4 := by omega
              subst i
              exact pmScan3LateCert314927_4
            ·
              have he : i=5 := by omega
              subst i
              exact pmScan3LateCert314927_5
          ·
            by_cases hh7 : i<7
            ·
              have he : i=6 := by omega
              subst i
              exact pmScan3LateCert314927_6
            ·
              have he : i=7 := by omega
              subst i
              exact pmScan3LateCert314927_7
        ·
          by_cases hh10 : i<10
          ·
            by_cases hh9 : i<9
            ·
              have he : i=8 := by omega
              subst i
              exact pmScan3LateCert314927_8
            ·
              have he : i=9 := by omega
              subst i
              exact pmScan3LateCert314927_9
          ·
            by_cases hh11 : i<11
            ·
              have he : i=10 := by omega
              subst i
              exact pmScan3LateCert314927_10
            ·
              have he : i=11 := by omega
              subst i
              exact pmScan3LateCert314927_11
      ·
        by_cases hh16 : i<16
        ·
          by_cases hh14 : i<14
          ·
            by_cases hh13 : i<13
            ·
              have he : i=12 := by omega
              subst i
              exact pmScan3LateCert314927_12
            ·
              have he : i=13 := by omega
              subst i
              exact pmScan3LateCert314927_13
          ·
            by_cases hh15 : i<15
            ·
              have he : i=14 := by omega
              subst i
              exact pmScan3LateCert314927_14
            ·
              have he : i=15 := by omega
              subst i
              exact pmScan3LateCert314927_15
        ·
          by_cases hh18 : i<18
          ·
            by_cases hh17 : i<17
            ·
              have he : i=16 := by omega
              subst i
              exact pmScan3LateCert314927_16
            ·
              have he : i=17 := by omega
              subst i
              exact pmScan3LateCert314927_17
          ·
            by_cases hh19 : i<19
            ·
              have he : i=18 := by omega
              subst i
              exact pmScan3LateCert314927_18
            ·
              have he : i=19 := by omega
              subst i
              exact pmScan3LateCert314927_19
    ·
      by_cases hh28 : i<28
      ·
        by_cases hh24 : i<24
        ·
          by_cases hh22 : i<22
          ·
            by_cases hh21 : i<21
            ·
              have he : i=20 := by omega
              subst i
              exact pmScan3LateCert314927_20
            ·
              have he : i=21 := by omega
              subst i
              exact pmScan3LateCert314927_21
          ·
            by_cases hh23 : i<23
            ·
              have he : i=22 := by omega
              subst i
              exact pmScan3LateCert314927_22
            ·
              have he : i=23 := by omega
              subst i
              exact pmScan3LateCert314927_23
        ·
          by_cases hh26 : i<26
          ·
            by_cases hh25 : i<25
            ·
              have he : i=24 := by omega
              subst i
              exact pmScan3LateCert314927_24
            ·
              have he : i=25 := by omega
              subst i
              exact pmScan3LateCert314927_25
          ·
            by_cases hh27 : i<27
            ·
              have he : i=26 := by omega
              subst i
              exact pmScan3LateCert314927_26
            ·
              have he : i=27 := by omega
              subst i
              exact pmScan3LateCert314927_27
      ·
        by_cases hh32 : i<32
        ·
          by_cases hh30 : i<30
          ·
            by_cases hh29 : i<29
            ·
              have he : i=28 := by omega
              subst i
              exact pmScan3LateCert314927_28
            ·
              have he : i=29 := by omega
              subst i
              exact pmScan3LateCert314927_29
          ·
            by_cases hh31 : i<31
            ·
              have he : i=30 := by omega
              subst i
              exact pmScan3LateCert314927_30
            ·
              have he : i=31 := by omega
              subst i
              exact pmScan3LateCert314927_31
        ·
          by_cases hh34 : i<34
          ·
            by_cases hh33 : i<33
            ·
              have he : i=32 := by omega
              subst i
              exact pmScan3LateCert314927_32
            ·
              have he : i=33 := by omega
              subst i
              exact pmScan3LateCert314927_33
          ·
            by_cases hh35 : i<35
            ·
              have he : i=34 := by omega
              subst i
              exact pmScan3LateCert314927_34
            ·
              have he : i=35 := by omega
              subst i
              exact pmScan3LateCert314927_35
  ·
    by_cases hh52 : i<52
    ·
      by_cases hh44 : i<44
      ·
        by_cases hh40 : i<40
        ·
          by_cases hh38 : i<38
          ·
            by_cases hh37 : i<37
            ·
              have he : i=36 := by omega
              subst i
              exact pmScan3LateCert314927_36
            ·
              have he : i=37 := by omega
              subst i
              exact pmScan3LateCert314927_37
          ·
            by_cases hh39 : i<39
            ·
              have he : i=38 := by omega
              subst i
              exact pmScan3LateCert314927_38
            ·
              have he : i=39 := by omega
              subst i
              exact pmScan3LateCert314927_39
        ·
          by_cases hh42 : i<42
          ·
            by_cases hh41 : i<41
            ·
              have he : i=40 := by omega
              subst i
              exact pmScan3LateCert314927_40
            ·
              have he : i=41 := by omega
              subst i
              exact pmScan3LateCert314927_41
          ·
            by_cases hh43 : i<43
            ·
              have he : i=42 := by omega
              subst i
              exact pmScan3LateCert314927_42
            ·
              have he : i=43 := by omega
              subst i
              exact pmScan3LateCert314927_43
      ·
        by_cases hh48 : i<48
        ·
          by_cases hh46 : i<46
          ·
            by_cases hh45 : i<45
            ·
              have he : i=44 := by omega
              subst i
              exact pmScan3LateCert314927_44
            ·
              have he : i=45 := by omega
              subst i
              exact pmScan3LateCert314927_45
          ·
            by_cases hh47 : i<47
            ·
              have he : i=46 := by omega
              subst i
              exact pmScan3LateCert314927_46
            ·
              have he : i=47 := by omega
              subst i
              exact pmScan3LateCert314927_47
        ·
          by_cases hh50 : i<50
          ·
            by_cases hh49 : i<49
            ·
              have he : i=48 := by omega
              subst i
              exact pmScan3LateCert314927_48
            ·
              have he : i=49 := by omega
              subst i
              exact pmScan3LateCert314927_49
          ·
            by_cases hh51 : i<51
            ·
              have he : i=50 := by omega
              subst i
              exact pmScan3LateCert314927_50
            ·
              have he : i=51 := by omega
              subst i
              exact pmScan3LateCert314927_51
    ·
      by_cases hh60 : i<60
      ·
        by_cases hh56 : i<56
        ·
          by_cases hh54 : i<54
          ·
            by_cases hh53 : i<53
            ·
              have he : i=52 := by omega
              subst i
              exact pmScan3LateCert314927_52
            ·
              have he : i=53 := by omega
              subst i
              exact pmScan3LateCert314927_53
          ·
            by_cases hh55 : i<55
            ·
              have he : i=54 := by omega
              subst i
              exact pmScan3LateCert314927_54
            ·
              have he : i=55 := by omega
              subst i
              exact pmScan3LateCert314927_55
        ·
          by_cases hh58 : i<58
          ·
            by_cases hh57 : i<57
            ·
              have he : i=56 := by omega
              subst i
              exact pmScan3LateCert314927_56
            ·
              have he : i=57 := by omega
              subst i
              exact pmScan3LateCert314927_57
          ·
            by_cases hh59 : i<59
            ·
              have he : i=58 := by omega
              subst i
              exact pmScan3LateCert314927_58
            ·
              have he : i=59 := by omega
              subst i
              exact pmScan3LateCert314927_59
      ·
        by_cases hh64 : i<64
        ·
          by_cases hh62 : i<62
          ·
            by_cases hh61 : i<61
            ·
              have he : i=60 := by omega
              subst i
              exact pmScan3LateCert314927_60
            ·
              have he : i=61 := by omega
              subst i
              exact pmScan3LateCert314927_61
          ·
            by_cases hh63 : i<63
            ·
              have he : i=62 := by omega
              subst i
              exact pmScan3LateCert314927_62
            ·
              have he : i=63 := by omega
              subst i
              exact pmScan3LateCert314927_63
        ·
          by_cases hh69 : i<69
          ·
            by_cases hh68 : i<68
            ·
              have he : i=64 := by omega
              subst i
              exact pmScan3LateCert314927_64
            ·
              have he : i=68 := by omega
              subst i
              exact pmScan3LateCert314927_68
          ·
            by_cases hh70 : i<70
            ·
              have he : i=69 := by omega
              subst i
              exact pmScan3LateCert314927_69
            ·
              by_cases hh71 : i<71
              ·
                have he : i=70 := by omega
                subst i
                exact pmScan3LateCert314927_70
              ·
                have he : i=71 := by omega
                subst i
                exact pmScan3LateCert314927_71

def pmLateBlock314933_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmLateBlock314933_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(314953,42,332796044656255711,1,9,2235598704674),(314957,42,216210919545095027,1,10,71505871438882),(314983,42,479219136655345489,1,9,1171489096802),(314989,42,577774733035237267,1,9,2303247554625)]
def pmLateBlock314933_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(315013,42,295562128240042603,1,9,2337638747201),(315037,42,565069587816575683,1,9,1170416403522),(315047,42,171743043021954449,1,9,2234524931105),(315059,42,307487000452824461,1,9,3334036555809),(315067,42,212542006885078741,1,9,4434621990946),(315083,42,257740558056819941,1,9,2234524929057),(315097,41,196700007428898799,1,10,37487617544257),(315103,41,520882127113569865,1,9,4467942524993),(315109,41,423349208428190923,1,9,3335177472035),(315179,41,144610511081109317,1,10,106689169785890),(315193,41,659983443214825807,1,9,1171488113762),(315199,41,326797330144108969,1,9,1171491193954),(315223,41,275956393240666561,1,9,1204775093314),(315247,41,326253518283037273,1,9,2235598702626),(315257,41,333123323165808527,1,9,2234524928033),(315269,41,598449098922732395,1,9,2234592037921),(315313,41,466616257413079495,1,9,1170414371907),(315349,40,634991030902706107,1,9,2235598706722),(315373,40,77667357443447059,1,10,37453258852449),(315377,40,159858885278946311,1,9,1169340531777),(315409,40,435878563007766823,1,9,1170414339140),(315437,40,375028559998140755,1,9,2234558482465),(315467,40,503663079766359653,1,9,1136053519394),(315493,40,568456836622884427,1,8,69862459521),(315517,40,417416870091826339,1,9,1204774044738),(315527,40,211321208991667313,1,9,2234524928033),(315529,40,534949427652717343,1,9,1170414371908),(315559,40,210701142661743505,1,9,1273493521476),(315569,40,426819022114261703,1,8,35535226913),(315593,39,665123020681048415,1,8,35535226913),(315599,39,375495866346241721,1,9,1137127293986),(315613,39,166484738116457731,1,9,1204775093314),(315643,39,637698283126244629,1,8,69865605217),(315677,39,505937238420489539,1,8,35501673505),(315697,39,279903667170348871,1,9,3335110395938),(315703,39,488725902795708577,1,8,69862459521),(315739,39,105928040680742773,1,9,1170414339139),(315779,39,311452486750686557,1,9,2234524930081),(315803,39,345164590475942837,1,8,35501672481),(315829,39,105125071090999195,1,9,2235632261155),(315857,38,512985117766308071,1,8,69828904001),(315893,38,473986984158385115,1,8,35535226913),(315899,38,449869009500718613,1,8,35535226913),(315937,38,515238112705965751,1,8,36575479842),(315949,38,282409977906864979,1,8,71977469058),(315977,38,347833521284560607,1,8,37615633442)]
def pmLateBlock314933_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(316003,38,641548081075834429,1,8,71977469090),(316033,38,493513333026748951,1,8,138582985793),(316067,38,654199129561235069,1,8,138548380737),(316073,38,120015429965413439,1,9,2234524928033),(316087,38,334495828043796001,1,8,69862459457),(316097,38,442050794123838551,1,8,35501672481),(316109,37,182426597218326515,1,9,2234558484513),(316133,37,574156326855585995,1,8,35568781345),(316139,37,261780213508369157,1,8,172909167681),(316153,37,304331697047674639,1,8,37649188898),(316189,37,73322737722892099,1,9,2268886763617),(316193,37,267613428071552951,1,8,36541891618),(316213,37,671478596214939931,1,8,105264514114),(316223,37,193210481014343081,1,8,241628644417),(316243,37,460933363945967149,1,8,73051210850),(316259,37,117030376805697341,1,8,35501672481),(316297,37,31191055858927135,1,8,69896013889),(316339,37,500195558351689357,1,8,36575450146),(316343,37,484594439091372833,1,8,36541891619),(316363,37,642510354064966117,1,8,71976485986),(316403,36,467066196291096269,1,8,35501672481),(316423,36,435059800365432817,1,8,39796738082),(316439,36,318464877001164929,1,8,37615633442),(316453,36,270858835484022283,1,8,139622155333),(316469,36,238411529943503387,1,8,36541891618),(316493,36,103813846124624243,1,8,36541891620),(316507,36,381481848177634933,1,8,70903727170),(316567,36,385715663679967489,1,8,36575448098),(316577,36,21274952769819959,1,8,35501673505),(316633,36,208286448443598319,1,8,73054356578),(316637,36,435378973408362755,1,7,1109427265),(316649,36,267699469974910079,1,8,35501672481),(316663,36,415325736161438305,1,8,36609067044),(316697,35,173136252538008623,1,8,69831001153),(316699,35,596192684497873717,1,7,2215709730),(316703,35,200074214475453065,1,8,35535226913),(316717,35,377970198610843219,1,8,105262416962),(316753,35,116399029433536615,1,8,69963122753),(316759,35,526986099939060673,1,8,69896013889),(316769,35,136756413203096567,1,8,36541891618),(316777,35,604064712938008831,1,7,2183332930),(316783,35,651542833186457689,1,7,3289450530),(316817,35,215278251914703527,1,8,35501672481),(316819,35,503978158670902381,1,7,1142982753),(316847,35,603347747198899865,1,7,2182153251),(316853,35,222415057770830747,1,8,69828904033),(316859,35,450737865005271509,1,8,37615633442),(316879,35,641976941382122425,1,7,1243647041),(316903,35,570152160216057553,1,7,1176538177),(316907,35,571507928961277445,1,7,1109427265),(316937,35,304398218567582879,1,7,2182153250),(316957,35,367110822919604803,1,7,1144031297)]
def pmLateBlock314933_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(317029,34,263459477047438411,1,8,37649254434),(317047,34,265240844004740065,1,8,70902678597),(317063,34,465596124376103537,1,7,1109427393),(317077,34,387405104684909179,1,8,104222198849),(317089,34,7678395477944119,1,8,71979566178),(317123,34,563416473644847773,1,7,2182153252),(317159,34,189719915060832209,1,8,69831001185),(317179,34,582508965611610901,1,7,1142982817),(317189,34,228958197623988971,1,8,69828904097),(317197,34,514732019643434035,1,7,1176537153),(317209,34,376846628160058927,1,7,2215709730),(317257,34,168254327529616351,1,7,2183234626),(317263,34,587558864483011897,1,7,3289483298),(317267,34,501631889382209069,1,7,2182153250),(317279,34,572618828318528201,1,7,1109427297),(317323,33,455150951726242213,1,7,2183201859),(317327,33,7986462039676793,1,8,35501672481),(317333,33,46790499693093755,1,8,36541924388),(317363,33,66571833531965069,1,8,69829952609),(317399,33,536456776629155393,1,7,1276151841),(317419,33,532117306265495557,1,7,2184250434),(317453,33,147809352898211123,1,7,2182153252),(317459,33,280326216246971117,1,7,1110475841),(317483,33,324121844609970245,1,7,1109427265),(317489,33,344053936901992007,1,7,1141937185),(317503,33,285914487072825001,1,7,2184250434),(317539,33,600255764184106045,1,7,1210092609),(317557,33,142053616469500507,1,7,3256943746),(317587,33,327840298938606445,1,7,2183201859),(317593,33,287988171142196143,1,7,2183201859),(317599,33,524489033078417929,1,7,4338025570),(317617,33,308430437627638471,1,7,1142982721),(317663,32,154427794995742793,1,7,2182153253),(317693,32,176689153319601443,1,7,2182153251),(317729,32,493118189799968183,1,7,1276151841),(317743,32,347188629000261145,1,7,2249295907),(317777,32,492287090065110119,1,7,1109427265),(317783,32,566567533564980161,1,7,1141937185),(317789,32,323392392881755523,1,7,2182349859),(317797,32,442529846272200523,1,7,2215708706),(317827,32,286849498522875229,1,7,1142984769),(317839,32,165526096271262073,1,7,2183234627),(317887,32,48926440985348137,1,7,11846878338),(317903,32,95228777767877561,1,7,1141937185),(317923,32,70082974561941949,1,7,1144031329),(317957,32,371408157949038059,1,7,1109427265),(317959,32,480134373608502769,1,7,6510676002),(317963,32,333266510273262629,1,7,1110475905),(317987,32,331061045158318589,1,7,1141935137)]
def pmLateBlock314933_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(318007,32,669980144111101345,1,6,35718211),(318023,31,8758177192671281,1,7,2182153250),(318077,31,220533843192925859,1,7,1141935137),(318103,31,405847484182380289,1,7,3257992322),(318107,31,50867960839951541,1,7,2182186018),(318173,31,657961516663320323,1,6,101748769),(318203,31,116196104333739797,1,7,1141934113),(318209,31,551266261716448919,1,6,38831201),(318229,31,67277912317892347,1,7,1144032321),(318233,31,621576246339807791,1,6,34669602),(318247,31,207155537289812497,1,7,7551911010),(318259,31,306137636994273805,1,7,2183201860),(318287,31,582716081457139001,1,6,68192289),(318289,31,465364878449862247,1,6,36766786),(318299,31,328790779478204789,1,6,34669602),(318313,31,166443340698248959,1,7,3289450530),(318323,31,86781493380662861,1,7,1141935137),(318337,31,459067702114790167,1,6,69240961),(318377,31,316436077195660607,1,7,1141934113),(318407,30,176056448187833777,1,7,1141934113),(318419,30,549212309862747821,1,6,35685473),(318443,30,75768925362551813,1,7,2182153251),(318457,30,56144214701768719,1,7,2215709730),(318467,30,529501499233484765,1,6,135301153),(318503,30,519876284311815953,1,6,135302177),(318523,30,292940618968197205,1,6,35750979),(318559,30,383857247320358857,1,6,68226082),(318569,30,388852720272482303,1,6,101746721),(318589,30,700061891985571,1,7,3257042018),(318629,30,216057576411334283,1,6,35685441),(318653,30,86375671766145251,1,7,2182153250),(318677,30,257929783306396859,1,6,35685441),(318679,30,594834197417659201,1,6,68257826),(318713,30,644026520660838671,1,6,68194337),(318737,30,469675334120568359,1,6,68195361),(318743,30,317279021633422721,1,6,68194337),(318749,30,424325691539872067,1,6,68193313),(318817,29,301109414242364407,1,6,35718242),(318833,29,32535062328257927,1,7,1109427297),(318863,29,71452631755134329,1,7,1141934113),(318883,29,90671816289151357,1,7,1142982753),(318889,29,348787556875820863,1,6,136349761),(318917,29,117857798770779563,1,7,1141934113),(318919,29,340993080959756209,1,6,70289505),(318979,29,498603296391833053,1,6,35750985)]
def pmLateBlock314933_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(319027,29,664375553991047437,1,6,68225058),(319037,29,208698576169138787,1,6,35685473),(319049,29,637239958422930143,1,6,101746721),(319057,29,468469468337414503,1,6,38863938),(319069,29,671683577670777475,1,6,101781540),(319093,29,272725393036449883,1,6,101781539),(319097,29,182943727486656143,1,6,68192289),(319127,29,38259247698369281,1,6,34702370),(319129,29,523865072512459183,1,6,102795329),(319133,29,443160351611265731,1,6,34669602),(319147,29,184759094090278597,1,6,68225058),(319169,29,603026208028307543,1,6,34702371),(319183,29,557074602874142905,1,6,101845027),(319223,29,16422109448151137,1,6,35685537),(319259,28,272483939722732853,1,6,35685441),(319279,28,660769914157931545,1,6,35718211),(319289,28,310149321563511119,1,6,36734049),(319339,28,128742773504376709,1,6,37815586),(319343,28,542241787569692249,1,6,38831201),(319357,28,577507181731806115,1,6,35718211),(319387,28,496036059433822645,1,6,102795329),(319399,28,501384557748527761,1,6,69241057),(319427,28,536661681740601245,1,6,35685441),(319433,28,51707200216307807,1,6,35685569),(319469,28,283907169288259859,1,6,68192289),(319477,28,601647172174449115,1,6,35718215),(319483,28,211639067980085269,1,6,68225058),(319489,28,183600391114408855,1,6,102799425),(319499,28,84363260029043237,1,6,34669602),(319519,28,294227652560659849,1,6,68225058),(319547,28,675779606804445269,1,5,2131009),(319567,28,246651907396877881,1,6,35750978),(319577,28,506492499301123439,1,6,35685441),(319589,28,676625565299021387,1,5,1084449),(319639,28,468895931203137793,1,5,2229315),(319673,28,330980011973385935,1,6,34735139),(319679,28,440609389428382505,1,5,1115172),(319687,27,114582846291154609,1,6,35718210),(319699,27,658122788579690413,1,5,1148964),(319727,27,456965108574986201,1,6,34735138),(319729,27,608905673882774791,1,5,1148962),(319757,27,658004092017184307,1,5,2131105),(319763,27,676864707749136365,1,5,1246243),(319819,27,95356473755028325,1,6,35718212),(319849,27,114703147842669823,1,6,35783747),(319883,27,241692825524450213,1,6,34669603),(319897,27,273057150673259695,1,6,102795329),(319919,27,435035222509809305,1,6,35685441),(319927,27,555707556919403809,1,5,1119266),(319937,27,266241017930148695,1,6,34669604),(319967,27,242654927054334281,1,6,68192289),(319973,27,648248180537313227,1,5,1279010),(319993,27,339033199574648335,1,6,35783747)]
def pmLateBlock314933_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(320009,27,464974319936970911,1,5,1147938),(320039,27,261157156480698641,1,6,34702370),(320053,27,295539309551214619,1,5,1116194),(320057,27,13771604098155599,1,6,68193313),(320063,27,19193134728091817,1,6,68192289),(320107,27,1365986068130437,1,6,69240929),(320113,27,611005128935905927,1,5,2132097),(320119,27,233358694473890785,1,6,101780515),(320143,27,623382674305764985,1,5,2262083),(320149,27,205216566100285051,1,6,68257826),(320179,26,58725113418120589,1,6,37815522),(320213,26,181065144920865467,1,6,34735138),(320219,26,168521002667916533,1,6,35685441),(320239,26,88107954566006233,1,6,101877795),(320267,26,203621365226935589,1,6,68193313),(320269,26,313828306857127987,1,6,37815362),(320303,26,371359534751143961,1,5,4228161),(320317,26,286926690114805603,1,6,68225058),(320329,26,204040397493329887,1,6,36766786),(320339,26,470182866946179629,1,5,1115170),(320387,26,399512951599816541,1,5,1083425),(320389,26,595411260138215275,1,5,2163779),(320417,26,112114263353556023,1,6,68192289),(320449,26,554809220769463639,1,5,1116194),(320477,26,364363929073313795,1,5,2131009),(320483,26,420976665061447613,1,5,1115172),(320513,26,152038662108931991,1,6,34669602),(320533,26,615859335350783995,1,5,2196548),(320539,26,121679105637077557,1,6,37815362),(320563,26,19792482020217613,1,6,102798401),(320609,26,124864607211604727,1,6,38831169),(320627,26,633457671715544909,1,5,2131009),(320647,26,393238141030111345,1,5,2163779),(320659,26,355147746546955117,1,5,3212354),(320669,26,247790868490883267,1,5,1115170),(320687,25,621273153876681113,1,5,4228161),(320693,25,258174791745901211,1,6,34669602),(320759,25,48200701464483425,1,6,135302177),(320767,25,590988566498461033,1,5,3180609),(320833,25,120663217584888535,1,6,35750981),(320843,25,634738018506071909,1,5,1083425),(320899,25,638843452697079133,1,5,1148964),(320927,25,620273444639538953,1,5,1083425),(320953,25,56466446002457551,1,5,7406658)]
def pmLateBlock314933_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(321017,25,71260045492292111,1,5,2131009),(321037,25,481497141542878003,1,5,4260930),(321047,25,670610401557753473,1,5,1115170),(321053,25,610043504693793347,1,5,1147938),(321073,25,503071224427719751,1,5,3212354),(321109,25,400610500222105147,1,5,1117218),(321143,25,404245549900437473,1,5,1086497),(321163,25,20528711938819237,1,5,2262146),(321169,25,85567161537457063,1,5,1247267),(321187,25,337062690911158909,1,5,2134081),(321193,25,364287098708328511,1,5,1117218),(321199,25,518218901470591897,1,5,5309506),(321227,24,438587004133746917,1,5,2131041),(321239,24,673375912648479041,1,5,1083425),(321247,24,186740671797600841,1,5,2132033),(321289,24,464948396908797343,1,5,2132033),(321313,24,437241817124080567,1,5,2196578),(321319,24,30005421684428305,1,6,35718211),(321323,24,514961679863337797,1,5,1083425),(321359,24,267450171434061113,1,5,1083425),(321367,24,199337374613086657,1,5,2163842),(321397,24,523516574394700123,1,5,5309506),(321403,24,514459796729422741,1,5,10552386),(321443,24,466629446659855229,1,5,1115170),(321449,24,340219994685135167,1,5,1115170),(321467,24,156510796626229205,1,5,1115171),(321509,24,289530224252865995,1,5,1087521),(321547,24,656193312595954213,1,4,67618),(321569,24,546270358900389047,1,5,1084449),(321577,24,537483053587785151,1,5,2262082),(321593,24,402208047727315535,1,5,2131009),(321617,24,147140243164396391,1,5,1147938),(321619,24,681004875846794029,1,4,34913),(321647,24,481793516458408793,1,5,1083425),(321709,24,194471253022699987,1,5,4233281),(321733,24,366737379658799275,1,5,1148963),(321743,24,296042067093072569,1,5,1115170),(321757,24,147796341295856899,1,5,2133057),(321779,24,63664625315440589,1,5,3179713),(321799,24,222499232909015281,1,5,2294914),(321817,23,604815195583182895,1,4,67619),(321823,23,584572109511352969,1,5,1116194),(321829,23,519912205471546123,1,5,2196547),(321947,23,270496676691927989,1,5,2131009),(321949,23,348066717551447491,1,5,2196674),(321983,23,186210154583058473,1,5,1115172)]
def pmLateBlock314933_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(322009,23,636150039441998575,1,4,66628),(322013,23,66131465296973315,1,5,1246243),(322037,23,159291777109810139,1,5,2131009),(322039,23,239907319017551713,1,5,2132033),(322067,23,150150821383756013,1,5,4228161),(322073,23,265919212176970031,1,5,1084449),(322079,23,195708179684024201,1,5,1147938),(322093,23,253257513381000019,1,5,1116194),(322097,23,318379753236836423,1,5,1115170),(322109,23,347583974861971043,1,5,2131009),(322139,23,363077258275355765,1,5,1084449),(322193,23,564341888062271399,1,4,66594),(322213,23,469679611345056907,1,4,34913),(322229,23,600141873287129243,1,4,33857),(322237,23,193999547074932451,1,5,1148962),(322243,23,306222797997835933,1,5,2163782),(322247,23,436170034568674481,1,4,34849),(322249,23,431764191679699807,1,4,66626),(322319,23,241166816679998201,1,5,1180706),(322327,23,198384610993163137,1,5,2132065),(322339,23,388158666038656765,1,4,69668),(322349,23,474097776785925203,1,4,33857),(322397,23,246779974092580739,1,5,1084449),(322403,23,99381874471801661,1,5,3179585),(322409,23,125871568389793535,1,5,1115174),(322417,23,122276728688995207,1,5,1116194),(322429,23,199118288139876259,1,5,3212482),(322433,23,529877849957186327,1,4,99362),(322459,22,370603025404790197,1,5,3212354),(322513,22,228758208836066023,1,5,2163779),(322523,22,588024457727302133,1,4,35873),(322537,22,555846373173965695,1,4,34881),(322549,22,303624480395277787,1,5,4230209),(322559,22,320167956337873001,1,5,1213474),(322573,22,270672292606802227,1,5,2132065),(322583,22,57891856426698881,1,5,1085473),(322607,22,501980829367480601,1,4,33857),(322613,22,580362524392532507,1,4,33921),(322627,22,579730024684857373,1,4,67618),(322633,22,208606051369648351,1,5,1118242),(322649,22,388385182305317231,1,4,34849),(322669,22,679767880353199507,1,4,35905),(322709,22,297230912244912251,1,5,1083425),(322727,22,545158128794381201,1,4,33857),(322747,22,298985770753008853,1,4,66626),(322769,22,359549859141755879,1,4,34849),(322783,22,523273273325359177,1,4,34913),(322807,22,555013370029386337,1,4,67618),(322849,22,578917810552848823,1,4,100389),(322859,22,142798428210482501,1,5,1083425),(322877,22,350229338682517859,1,4,66594),(322919,22,456816247005865553,1,4,34849),(322963,22,238478732631478381,1,4,68642),(322969,22,118812662938454191,1,5,2132097),(322997,22,572531886961116059,1,4,66594),(322999,22,5831410279747873,1,5,2132033)]
def pmLateBlock314933_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(323003,22,378942474611135957,1,4,99362),(323027,22,634988909535710381,1,4,34849),(323053,22,274559149350799123,1,4,76835),(323077,22,687663394568597995,1,4,34881),(323083,22,281615997250344997,1,4,100386),(323087,22,16074087142897145,1,5,2131009),(323123,22,330976788117676301,1,4,37921),(323137,21,193610266911181783,1,5,1116194),(323207,21,674761191092276849,1,4,35873),(323243,21,593622993907837637,1,4,34849),(323249,21,242075515144001735,1,4,36897),(323273,21,370493924627107679,1,4,66594),(323333,21,17034200162700011,1,5,1084449),(323339,21,529022304153480485,1,4,36897),(323369,21,203850555589543103,1,4,34849),(323377,21,14463369955818823,1,5,3180609),(323383,21,458313108017836705,1,4,34881),(323413,21,290961734162902843,1,4,66628),(323419,21,685107663547137397,1,4,66626),(323467,21,590690328560065957,1,4,66658),(323473,21,464957739550088359,1,4,34977),(323507,21,476021523422850701,1,4,33857),(323509,21,88460008982447515,1,5,2133057),(323537,21,546297981528358631,1,4,33857),(323549,21,146247678822972419,1,4,33921),(323567,21,559054151352019673,1,4,66594),(323579,21,103108762691664917,1,4,66594),(323599,21,115374612061174777,1,4,68642),(323623,21,224463771339021073,1,4,35905),(323647,21,204192118136136361,1,4,99394),(323699,21,649609404054206285,1,3,1061),(323707,21,74687797822527637,1,4,67618),(323717,21,235222163103913067,1,4,66594),(323759,21,51648146646658457,1,4,35873),(323767,21,393806928782359585,1,4,34881),(323789,21,49029066470118899,1,4,66594),(323797,21,344595874139154619,1,4,68642),(323803,21,576104158330362613,1,4,66628),(323819,21,580286620103985413,1,4,34849),(323837,21,91393931718008099,1,4,33857),(323879,20,497924855555211281,1,4,99362),(323903,20,543713548718120873,1,4,66595),(323923,20,457492963959734317,1,4,100386),(323927,20,341591179609447361,1,4,34849),(323957,20,218413580802145115,1,4,33857),(323987,20,339592236468567149,1,4,38945)]
def pmLateBlock314933_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(324053,20,433878342433972667,1,4,33921),(324067,20,490529120370687421,1,4,197698),(324089,20,14224458214475279,1,5,1115170),(324097,20,18450278635971991,1,5,2132033),(324113,20,194585294568723239,1,4,66594),(324119,20,123452702765239937,1,4,33857),(324179,20,617731998236345645,1,3,1059),(324209,20,129538049746643591,1,4,33889),(324217,20,506090114308559503,1,4,34881),(324223,20,309863114840058601,1,4,66626),(324239,20,163521698401047161,1,4,34849),(324293,20,82382596641307307,1,4,99362),(324299,20,475408849031409893,1,4,33857),(324319,20,423766930248135241,1,4,100386),(324329,20,459358673179787903,1,4,99364),(324397,20,528109423382150227,1,3,2145),(324403,20,589350627667118605,1,3,1091),(324419,20,2839085165885213,1,4,132132),(324427,20,690440692752068965,1,3,1094),(324439,20,437663806627611073,1,4,164931),(324449,20,684939862500323831,1,3,1058),(324469,20,18849383178958171,1,4,34977),(324473,20,579981832453528463,1,4,33857),(324497,20,322112189915578535,1,4,33857),(324503,20,213149043429148673,1,4,66596),(324517,20,304943487565258123,1,4,67618),(324523,20,678161791379281861,1,3,1090),(324529,20,511444500639442375,1,4,36929),(324557,20,381734224177836275,1,4,34849),(324587,20,405555394686547973,1,4,66594),(324589,20,428594732129690899,1,4,66690),(324593,20,458694657439455239,1,3,1121),(324617,20,77025451602997919,1,4,33857),(324637,20,375340474818017347,1,4,67618),(324673,19,17957019464925655,1,4,100390),(324697,19,460185035065031023,1,4,34881),(324707,19,327478219117072445,1,4,33857),(324733,19,519794219743475875,1,4,99397),(324743,19,182856165785475185,1,4,33857),(324757,19,459139803211872379,1,4,35905),(324763,19,408387972176104117,1,4,133154),(324799,19,513276192317669161,1,4,100386),(324809,19,163454216782865759,1,4,66594),(324839,19,176552697038493137,1,4,36897),(324847,19,240185515618094041,1,4,34881),(324869,19,274527919519879403,1,4,33857),(324889,19,357884811652772911,1,4,165922),(324893,19,186861041706762563,1,4,33857),(324949,19,296153481462701371,1,4,99426),(324953,19,372852518212792943,1,4,33857),(324977,19,528816417625720199,1,3,1089),(324979,19,333530562392594509,1,4,34913)]
def pmLateBlock314933_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(325019,19,421902029444323253,1,4,34849),(325027,19,298936222637037949,1,4,66626),(325043,19,473968992830366861,1,4,66594),(325063,19,536694326908596145,1,3,2083),(325079,19,90293332362436673,1,4,34849),(325093,19,156884778741857227,1,4,133154),(325133,19,601506497862435635,1,3,1089),(325153,19,685408266317312695,1,3,2113),(325163,19,408793000809112133,1,4,66595),(325187,19,486190907760053789,1,3,1089),(325189,19,673338408681082411,1,3,2145),(325217,19,114569165198126327,1,4,34849),(325219,19,439127604713986621,1,3,1154),(325229,19,242462891747960723,1,4,99367),(325307,19,670533379768922837,1,3,2081),(325309,19,275980356946158307,1,4,68642),(325343,19,482624805011496521,1,3,1058),(325349,19,137101802102768843,1,4,34849),(325439,19,174650191249533353,1,4,99364),(325447,19,98217908616437041,1,4,34881),(325463,19,397160532493289921,1,3,3105),(325477,19,597589461082058059,1,3,3137),(325513,19,123226021649324575,1,4,34881),(325517,19,173479868792896691,1,4,164898),(325537,18,644514140625530935,1,3,2084),(325597,18,425981613150026755,1,3,2083),(325607,18,282708462513429713,1,4,66594),(325643,18,680863222442575397,1,3,1153),(325667,18,424719616098387965,1,3,1089),(325673,18,555123967751079359,1,3,1121),(325693,18,131674322591515747,1,4,34913),(325709,18,104799611001744755,1,4,35873),(325723,18,424135357894809205,1,3,1091),(325729,18,369989042917719799,1,3,2177),(325747,18,264285002338347853,1,4,34881),(325769,18,55222008810668831,1,4,33889),(325777,18,663987470252821927,1,3,1186),(325783,18,457200357907656961,1,3,1090),(325807,18,8419586451951001,1,4,197698),(325813,18,645216127293042331,1,3,1090),(325849,18,500931649334118895,1,3,4131),(325877,18,559971478145876699,1,3,1058),(325883,18,106649539429018901,1,4,33857),(325889,18,143372089833850007,1,4,36897),(325939,18,375682207224152077,1,3,3137),(325943,18,6956057335477409,1,4,66594),(325957,18,473187197836378411,1,3,2082),(325987,18,251834265619604797,1,4,35009),(325993,18,509735780443043071,1,3,1090),(325999,18,498559235229867097,1,3,4130)]
def pmLateBlock314933_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(326023,18,367114342923646321,1,3,1090),(326057,18,163057799458655039,1,4,33857),(326063,18,200064455168972441,1,4,33857),(326083,18,360906479925706141,1,3,3106),(326087,18,292504513610480561,1,3,2081),(326099,18,148568911634629805,1,4,66595),(326113,18,317793899313855607,1,3,1122),(326143,18,84783767320491625,1,4,34881),(326147,18,336137418980489693,1,3,1089),(326149,18,311082530191982059,1,3,2082),(326153,18,17869486556027039,1,4,33921),(326189,18,295643725147939667,1,3,3105),(326203,18,168233503032387157,1,4,34945),(326219,18,323400534349372517,1,3,1058),(326309,18,546435736638678155,1,3,1059),(326323,18,620348734180399501,1,3,4130),(326353,18,589305930362290663,1,3,4161),(326437,18,347733830420602123,1,3,2082),(326449,18,197991613685524807,1,3,3137),(326479,18,88025639552861497,1,4,69666),(326497,17,637943934252382711,1,3,2113),(326503,17,240794864446652497,1,3,2082),(326539,17,145492977269185957,1,4,66626),(326549,17,40631934599565179,1,4,33985),(326567,17,689804693937306257,1,3,2081),(326597,17,131310638573687723,1,4,34849),(326609,17,545643927657892583,1,3,2081),(326617,17,154626421769151727,1,4,34945),(326633,17,617551660059136895,1,3,1059),(326657,17,557458889320349591,1,3,1058),(326659,17,621502020116662237,1,3,3137),(326687,17,465497049180084617,1,3,1153),(326693,17,652901087199788555,1,3,2081),(326707,17,237846904694772493,1,3,2082),(326737,17,150964567188557671,1,3,2082),(326773,17,95949749255321179,1,4,34913),(326779,17,88737028944810133,1,4,99395),(326863,17,177702874957446841,1,3,1090),(326867,17,485489496353879981,1,3,1089),(326869,17,653084662511164603,1,3,2113),(326903,17,470776227240732257,1,3,1058),(326923,17,155041746235002661,1,3,4161),(326939,17,678800849305716533,1,3,1059),(326947,17,563942137637769469,1,3,4161),(326983,17,160408300611125041,1,3,3137),(326993,17,314535370281515111,1,3,3105)]
def pmLateBlock314933_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(327017,17,6321226342062335,1,4,33857),(327023,17,162859063610004569,1,3,1153),(327059,17,328159798277116013,1,3,2081),(327079,17,105554996861506705,1,3,3107),(327127,17,313436245356446785,1,3,2113),(327133,17,245621367514401283,1,3,1092),(327163,17,353529498226667029,1,3,2145),(327179,17,99071030954407973,1,3,1059),(327193,17,209788088095790383,1,3,4131),(327203,17,13050514043462141,1,3,3105),(327247,17,244023616361589817,1,3,1122),(327263,17,236507655149769161,1,3,5153),(327277,17,262872502102931347,1,3,2082),(327289,17,551385125927009935,1,3,1094),(327317,17,7589687263697531,1,3,1089),(327319,17,305810234543297281,1,3,2082),(327337,17,33623880633186367,1,4,34945),(327343,17,141646091386216345,1,3,1091),(327347,17,399678287321273741,1,3,2081),(327407,17,33516343006955993,1,3,2081),(327409,17,442773960391981831,1,3,2145),(327443,17,226387772933804525,1,3,1060),(327463,17,472643389968581137,1,3,2082),(327469,17,501604812966520915,1,3,1091),(327473,17,111450926199631175,1,3,1089),(327479,17,270192554724776609,1,3,2081),(327493,17,122790266985195307,1,3,2145),(327499,17,182084757677062501,1,3,2082),(327529,17,626522546466474751,1,3,1122),(327553,16,326859443698593559,1,3,2145),(327557,16,125237670783320939,1,3,1058),(327583,16,193849238883738889,1,3,1186),(327619,16,692603468912945053,1,3,2113),(327647,16,484100440955094857,1,3,1153),(327667,16,143179047135152845,1,3,2113),(327689,16,171452173161410207,1,3,1058),(327707,16,3103504287275573,1,3,1089),(327737,16,603240986467119695,1,3,1059),(327739,16,198934602304991317,1,3,3137),(327757,16,631747007769040243,1,3,1090),(327779,16,308438988550423613,1,3,1089),(327799,16,301018961117516257,1,3,5154),(327809,16,220379447477164055,1,3,1089),(327823,16,391725805738226809,1,3,2082),(327827,16,220801840598103917,1,3,2081),(327829,16,488660432015033467,1,3,4161),(327869,16,511231568110458083,1,3,1089),(327889,16,267139825181628391,1,3,1122),(327917,16,298906886909032979,1,3,4129),(327953,16,540930398768634407,1,3,2081),(327967,16,537772737294815881,1,3,2082),(327983,16,585332678394107417,1,3,1121)]
def pmLateBlock314933_19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(328037,16,67161105785100107,1,3,1058),(328067,16,375651368648722781,1,3,2081),(328093,16,627371981598250435,1,3,2084),(328103,16,288621368599432337,1,3,1121),(328109,16,291282735392682707,1,3,3105),(328127,16,634035780637707305,1,2,65),(328129,16,332319779692350295,1,3,1091),(328177,16,413663352175105543,1,3,1090),(328213,16,170343489843525115,1,3,2113),(328243,16,502317128644665613,1,3,3137),(328249,16,28717971202753615,1,3,3107),(328277,16,681842536654901819,1,2,33),(328283,16,267090437928661109,1,3,1058),(328303,16,140826589854153049,1,3,2082),(328327,16,122739838884514417,1,3,1154),(328333,16,653670437596317619,1,2,129),(328373,16,521065784685650075,1,2,65),(328379,16,62460458301788885,1,3,3105),(328397,16,201072760541970419,1,3,1089),(328429,16,326780784506631187,1,3,1090),(328439,16,33758376256264289,1,3,1058),(328513,16,473515024036014295,1,3,2083),(328519,16,163692917395908913,1,3,1091),(328543,16,250001360518081225,1,3,1092),(328579,16,352689074865858397,1,3,3137),(328589,16,210484790345650355,1,3,1089),(328619,16,673207822799322053,1,2,35),(328633,16,556696507620096463,1,2,65),(328639,16,283823274500097577,1,3,1090),(328667,16,109308092485536245,1,3,1089),(328687,16,443547327959911129,1,3,10274),(328753,15,316215468327180871,1,3,3106),(328787,15,611864056378158893,1,3,1058),(328789,15,7030084610149435,1,3,3108),(328813,15,616164885403653523,1,3,3108),(328829,15,549118074241073315,1,2,35),(328837,15,226331889228763243,1,3,2113),(328849,15,452773094782794151,1,3,1122),(328883,15,243721309986551693,1,3,1089),(328897,15,328505157229135447,1,3,2082),(328919,15,628482351103799105,1,3,1059)]
def pmLateBlock314933_20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(329009,15,441685150918042439,1,3,2081),(329027,15,236660145018810653,1,3,1058),(329053,15,359621405976906115,1,3,2084),(329059,15,471297838370988349,1,3,2305),(329083,15,204302866126748053,1,3,4131),(329089,15,225474097108378903,1,3,2113),(329123,15,514162410703137149,1,2,34),(329143,15,641574792920168737,1,2,161),(329167,15,626951783917928377,1,2,193),(329177,15,67454020550168303,1,3,2081),(329207,15,121618593363580769,1,3,1058),(329209,15,661661818635106831,1,2,161),(329233,15,235841786200327975,1,3,2083),(329243,15,564519004361370677,1,2,33),(329257,15,542128634132026303,1,2,34),(329269,15,284229539248509979,1,3,1122),(329293,15,482181198680273779,1,2,98),(329297,15,481012022529141095,1,3,1089),(329299,15,354945156215362861,1,3,2082),(329317,15,109085936838814795,1,3,2113),(329333,15,424516243853080667,1,3,2081),(329347,15,619389024496318045,1,2,65),(329387,15,58534009813148357,1,3,1058),(329419,15,110889463042194661,1,3,2209),(329473,15,675718524217606807,1,2,98),(329489,15,595021306664063015,1,2,33),(329503,15,356115055022809225,1,2,65),(329557,15,222760803324770107,1,3,2082),(329587,15,310128127161247309,1,3,3137),(329627,15,612962377821039029,1,2,34),(329629,15,443490200035109827,1,2,65),(329639,15,91651915714009745,1,3,6177),(329657,15,70432962557001167,1,3,2081),(329663,15,671914147964650025,1,2,65),(329677,15,657293268677168371,1,2,65),(329683,15,108526828191996589,1,3,2082),(329717,15,225281079130974683,1,3,1058),(329723,15,375671473307985941,1,2,34),(329773,15,167577892868583763,1,3,1091),(329779,15,296867469962570509,1,3,2305),(329789,15,461706949440250979,1,2,33),(329803,15,290172334757579365,1,2,38),(329863,15,577340768199747697,1,2,98),(329867,15,447676542935983781,1,2,34),(329873,15,510864756321041831,1,2,33),(329899,15,556368175516783813,1,2,37),(329947,15,702392394492549877,1,2,34),(329957,15,508895686662993611,1,2,34),(329969,15,682846578306536711,1,2,34),(329977,15,29725527340385551,1,3,2113),(329993,15,455156482270949279,1,2,97),(329999,15,425820685756605689,1,2,33)]
def pmLateBlock314933_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(330017,14,583454472618229175,1,2,33),(330019,14,287684338021294333,1,3,2084),(330047,14,511280662106937257,1,2,34),(330053,14,474427301083140395,1,3,1089),(330067,14,65460497231733805,1,3,1091),(330097,14,384284399038077319,1,3,5154),(330103,14,505501060356310753,1,2,68),(330133,14,11306404993662331,1,3,1090),(330139,14,329889244981236661,1,3,1154),(330167,14,451925959225815329,1,2,34),(330199,14,545125534227117121,1,2,34),(330203,14,584369366591951861,1,2,65),(330217,14,486918367109108095,1,2,67),(330227,14,177253901408410829,1,3,1089),(330229,14,522657991672490971,1,2,194),(330287,14,107817834516392729,1,3,3105),(330313,14,541724243142311647,1,2,97),(330329,14,150145722733793135,1,3,1059),(330347,14,363441531233319557,1,3,1121),(330383,14,367317465139095161,1,3,1089),(330389,14,12499968673201787,1,3,1089),(330409,14,491292231336727615,1,2,65),(330413,14,584961651221482451,1,2,33),(330427,14,439126336932805333,1,2,65),(330433,14,538895646109514839,1,2,321),(330439,14,82205499876189361,1,3,2082),(330469,14,233239977441474763,1,3,1091),(330509,14,141443913442144307,1,3,1058),(330557,14,573408422305363811,1,2,33),(330563,14,279210671195858717,1,2,161),(330587,14,127617381526743413,1,3,1058),(330607,14,102516295063130713,1,3,1090),(330623,14,220251219192942569,1,3,1121),(330643,14,201167795244796525,1,3,1091),(330679,14,422773325229261601,1,2,34),(330683,14,569765691771715541,1,2,65),(330689,14,527083155567256919,1,2,34),(330697,14,188143739488818271,1,3,2082),(330703,14,164699455584078265,1,3,2084),(330719,14,560527572763525961,1,2,97),(330749,14,640600182458155043,1,2,33),(330767,14,223719450458818553,1,2,65),(330787,14,302860492432420861,1,2,65),(330823,14,444239390828944945,1,2,65),(330839,14,335099157080060609,1,2,34),(330853,14,669595942832949835,1,2,35),(330857,14,83558250494816255,1,3,2081),(330859,14,207223587203828869,1,3,2209),(330887,14,381895990050465905,1,2,65),(330899,14,634093516926933869,1,2,97),(330907,14,311750176710538933,1,2,34),(330917,14,543773517815279243,1,2,65),(330943,14,128728927299563305,1,3,1094),(330983,14,60807292812739025,1,3,2081),(330997,14,376196484123862747,1,2,129)]
def pmLateBlock314933_22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(331013,14,361367390935349483,1,2,33),(331027,14,536196770396165101,1,2,65),(331043,14,286089006458386685,1,2,35),(331063,14,4839240671504545,1,3,2113),(331099,14,366063961444536181,1,2,97),(331127,14,602740052716318433,1,2,33),(331147,14,451677440226206629,1,2,66),(331153,14,251042536366811815,1,2,67),(331159,14,379212080735279617,1,2,65),(331183,14,104634926244716185,1,3,2083),(331207,14,667216663196063665,1,2,65),(331217,14,194215259572751591,1,2,34),(331249,14,68498871870988807,1,3,4130),(331259,14,94628229121972757,1,3,1089),(331277,14,292491149819138867,1,2,33),(331307,14,216241331929449029,1,2,33),(331319,14,330975626473367969,1,2,33),(331333,14,55100596774331947,1,3,1122),(331337,14,588873371520574175,1,2,35),(331349,14,366050241888732731,1,2,34),(331369,14,222791840364319231,1,2,98),(331399,14,377009656211559025,1,2,68),(331489,13,161232889599072631,1,3,2082),(331519,13,438784321374417769,1,2,34),(331523,13,550571786661195485,1,2,65),(331537,13,242023832652199975,1,2,65),(331543,13,312037328908356481,1,2,66),(331547,13,324146417571501365,1,2,35),(331553,13,337890794749375415,1,2,36),(331579,13,523668613146508117,1,2,65),(331589,13,215587517050228523,1,3,2081),(331603,13,441508826386458157,1,2,34),(331609,13,693683460438891631,1,2,34),(331613,13,671168855942591363,1,2,65),(331663,13,468642197744917369,1,2,34),(331693,13,213221461971308755,1,2,35),(331697,13,678966265029501383,1,2,65),(331739,13,629286349964515829,1,2,33),(331753,13,608899482985756543,1,2,65),(331769,13,468410399015994383,1,2,35),(331777,13,668508581958710167,1,2,97),(331819,13,498255766752827461,1,2,130),(331883,13,586842915839196293,1,2,65),(331889,13,89231666865232007,1,3,1089),(331897,13,375071065965265039,1,2,65),(331907,13,162267250990183517,1,3,2081),(331909,13,13765583671374955,1,3,3108),(331937,13,444510430568067383,1,2,34),(331943,13,495451462808643473,1,2,35),(331957,13,154967929306592923,1,3,2113),(331967,13,705057914579344169,1,2,33),(331973,13,583732810159272107,1,2,34),(331999,13,495172582261589065,1,2,65)]
def pmLateBlock314933_23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(332009,13,435301614333952127,1,2,65),(332069,13,225579013188109067,1,2,33),(332099,13,453306286266641693,1,2,65),(332117,13,447741530565208379,1,2,65),(332147,13,107981313240010829,1,3,3105),(332159,13,448715280674890217,1,2,33),(332183,13,510927836066862593,1,2,65),(332203,13,530572221849902533,1,2,37),(332219,13,387651877500209621,1,2,33),(332273,13,214334927010833927,1,2,34),(332287,13,451510041433942633,1,2,66),(332303,13,81330207869827577,1,2,34),(332309,13,529006702722176507,1,2,34),(332317,13,426397038215327299,1,2,65),(332393,13,209561241215387135,1,2,37),(332399,13,360912058705971545,1,2,65),(332447,13,168946053503826953,1,2,33),(332467,13,76701160564110733,1,2,34),(332477,13,621768427775467235,1,2,33),(332489,13,146051927625266015,1,2,33),(332509,13,85951665328283395,1,2,36),(332513,13,216154274957770103,1,2,65),(332567,13,257543598518737793,1,2,33),(332569,13,104305880668152367,1,2,65),(332573,13,8224376575747907,1,2,161),(332617,13,236159371888439263,1,2,34),(332623,13,479425034890620217,1,2,98),(332687,13,346403807145273209,1,2,33),(332699,13,276446535717277109,1,2,34),(332729,13,324172187617847759,1,2,33),(332743,13,332562345426364849,1,2,129),(332749,13,563479654128007411,1,2,34),(332803,13,626445718350852061,1,2,34),(332873,13,456613084720875743,1,2,33),(332887,13,518796828644602561,1,2,66),(332903,13,603645524253660497,1,2,97),(332933,13,79240009096372331,1,2,34),(332947,13,72824954474361709,1,2,34),(332987,13,507061962064458965,1,2,35),(332989,13,310233764645820643,1,2,68),(332993,13,326048150369130071,1,2,33)]
def pmLateBlock314933_24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(333023,13,221689114053474377,1,2,34),(333029,13,401685031589202635,1,2,65),(333049,13,420510032246944015,1,2,65),(333097,13,36455276184177343,1,2,66),(333107,13,237704757068563469,1,2,34),(333139,12,49051535907549229,1,3,2082),(333197,12,327444185561762483,1,2,65),(333209,12,598194280732487855,1,2,65),(333227,12,54531756725989829,1,3,1058),(333233,12,108550126995175367,1,3,1153),(333253,12,502135760601167275,1,2,35),(333269,12,610303668258057659,1,2,34),(333283,12,710114600328757693,1,2,35),(333287,12,238008038771756753,1,2,65),(333323,12,480757502105423909,1,2,225),(333337,12,10228515819535663,1,3,2082),(333349,12,632338672678621195,1,2,36),(333367,12,298022773059657121,1,2,65),(333419,12,543541573271635589,1,2,34),(333427,12,219558738103254349,1,2,66),(333433,12,632223243083044495,1,2,65),(333449,12,82911214576632095,1,3,3105),(333457,12,594376305362697127,1,2,97),(333479,12,21006774885869969,1,3,1058),(333493,12,384621225517909147,1,2,34),(333497,12,428742655223567567,1,2,33),(333503,12,424557436625018153,1,2,65),(333517,12,698465507455050739,1,2,65),(333533,12,156908595860523779,1,2,34),(333539,12,188909197023532733,1,2,65),(333563,12,683692111830696725,1,2,65),(333589,12,257859654196378363,1,2,35),(333623,12,459695375154461345,1,2,35),(333647,12,523806523209828665,1,2,33),(333673,12,448858363745239807,1,2,34),(333679,12,98019284339506777,1,2,65),(333713,12,116603339437827239,1,2,34),(333737,12,164928733194201407,1,2,97),(333757,12,479773117061667811,1,2,65),(333769,12,588360176034553951,1,2,34),(333779,12,58915417725365933,1,2,65),(333787,12,240350328750887413,1,2,34),(333793,12,229241831278529143,1,2,65),(333857,12,305371981990470839,1,2,65),(333923,12,465814735109828669,1,2,33),(333959,12,183332153886093425,1,2,35),(333973,12,248727990061456507,1,2,34),(333989,12,662257617175427723,1,1,4),(333997,12,656028018377591251,1,2,34)]
def pmLateBlock314933_25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(334043,12,482180051599775477,1,2,34),(334049,12,94250892147340151,1,2,33),(334057,12,360613928719804543,1,2,66),(334093,12,588004378795560499,1,2,193),(334099,12,4375427415080941,1,2,97),(334127,12,536117980490971673,1,2,33),(334133,12,669046513082547995,1,2,35),(334157,12,553268105833174643,1,2,65),(334177,12,161994721863387127,1,2,98),(334183,12,560481848073940561,1,2,66),(334189,12,327598500055814803,1,2,65),(334199,12,64813801373408993,1,2,33),(334247,12,450351564641680529,1,2,65),(334289,12,315394346691049703,1,2,36),(334297,12,307008369031262959,1,2,66),(334319,12,309218854354472153,1,2,35),(334379,12,419056223083030085,1,2,65),(334387,12,280284839992626445,1,2,35),(334393,12,9399678523247695,1,2,35),(334403,12,162880459982486045,1,2,37),(334423,12,645799571606759617,1,1,1),(334427,12,675186232790116469,1,1,1),(334429,12,168456168030994051,1,2,97),(334487,12,66618380239704833,1,2,33),(334493,12,444243395510382275,1,2,35),(334507,12,301752411178651333,1,2,65),(334513,12,70411829259838663,1,2,67),(334547,12,430297793866155437,1,2,34),(334549,12,145655449586950843,1,2,67),(334603,12,658027933834311973,1,1,1),(334619,12,190416517692920117,1,2,65),(334637,12,631761483250166867,1,1,1),(334667,12,484532371010438501,1,2,65),(334693,12,22219156415576395,1,2,67),(334717,12,146835013354307491,1,2,66),(334753,12,30349424928027703,1,2,35),(334759,12,367634600470842001,1,2,97),(334787,12,480997778932867997,1,2,97),(334793,12,430057545691419743,1,2,35),(334843,12,695129529160843285,1,1,3),(334877,12,163392018186969155,1,2,65),(334889,12,666239084068395455,1,1,1),(334897,12,217755885882421831,1,2,34),(334963,12,19919908755034957,1,2,98),(334973,12,369720828962867363,1,2,33),(334987,12,250643702631987877,1,2,162)]
def pmLateBlock314933_26 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(335009,12,605666973286112567,1,1,2),(335029,11,699832040037864091,1,1,2),(335033,11,76985024534969039,1,2,34),(335047,11,36757021131583153,1,2,66),(335057,11,316877459864859623,1,2,34),(335089,11,586988397463759111,1,1,1),(335107,11,181284255063993565,1,2,68),(335113,11,370628018042553247,1,2,34),(335117,11,454524002329098803,1,2,33),(335123,11,454019941783498733,1,2,65),(335149,11,240560458071445075,1,2,65),(335173,11,637779787782923563,1,1,3),(335207,11,198167972813611601,1,2,33),(335213,11,457874549548293779,1,2,97),(335249,11,109484108955499175,1,2,65),(335299,11,356236863745504669,1,2,98),(335323,11,479118839176353781,1,2,34),(335347,11,566290350095401165,1,2,65),(335383,11,333370793670137473,1,2,40),(335417,11,614271602333618255,1,2,35),(335429,11,687512425114201643,1,1,1),(335449,11,655009235012191087,1,1,2),(335453,11,611857553312868995,1,1,1),(335459,11,656059532977388093,1,1,1),(335473,11,318693166931048071,1,2,66),(335477,11,196137006224355419,1,2,34),(335507,11,425538357974053229,1,2,65),(335519,11,194932108206844937,1,2,65),(335527,11,697431981774952849,1,1,2),(335557,11,366833701918088875,1,2,35),(335579,11,609378960143001845,1,1,3),(335633,11,323595725949052967,1,2,97),(335653,11,526884349079615755,1,1,1),(335663,11,650939471129423897,1,1,1),(335669,11,238576801464098075,1,2,65),(335689,11,458513940126850015,1,2,65),(335719,11,307986496459789393,1,2,65),(335729,11,475922559421808519,1,2,97),(335743,11,475917907132376041,1,1,2),(335747,11,208732480425019229,1,2,33),(335807,11,286238289257402921,1,2,65),(335809,11,164239687891999063,1,2,65),(335843,11,286616357382494141,1,2,34),(335857,11,652777597456745479,1,1,2),(335879,11,621674225550012401,1,1,1),(335893,11,165502401805489147,1,2,130),(335897,11,703813498172987183,1,1,2),(335953,11,34186099133412199,1,2,34),(335957,11,114724963478188091,1,2,65),(335999,11,548174030287515881,1,1,1)]
def pmLateBlock314933_27 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(336059,11,314176805430349013,1,2,35),(336079,11,435605510703898297,1,2,34),(336103,11,465299662477106641,1,1,2),(336143,11,601200306879184121,1,1,2),(336157,11,132877215398202691,1,2,34),(336163,11,80903148807865597,1,2,130),(336199,11,239317488658622257,1,2,66),(336223,11,581509462600646857,1,1,1),(336227,11,484011786303000893,1,1,1),(336247,11,70712894035273441,1,2,34),(336263,11,195682039063316849,1,2,33),(336307,11,262613179414190221,1,2,66),(336317,11,26531764169115107,1,2,33),(336353,11,689338128309838967,1,1,2),(336373,11,52010795248655323,1,2,65),(336397,11,297369014296432435,1,2,68),(336403,11,671582567904621805,1,1,3),(336419,11,78218652718350845,1,2,35),(336437,11,566473578207174683,1,1,1),(336499,11,500276627049542989,1,1,2),(336503,11,235400470315757537,1,2,33),(336527,11,227129856839205497,1,2,34),(336529,11,203501733144127399,1,2,129),(336563,11,219076100995573133,1,2,33),(336577,11,30552794979079255,1,2,65),(336587,11,509173352903293157,1,1,1),(336593,11,342762038678456807,1,2,33),(336599,11,558896542544230721,1,1,2),(336613,11,273865125091875019,1,2,162),(336643,11,647255409664776925,1,1,1),(336649,11,450806043255392671,1,1,2),(336653,11,511481210262560819,1,1,1),(336667,11,514032205657898293,1,1,2),(336683,11,626342288019280709,1,1,2),(336689,11,701088634764824903,1,1,1),(336703,11,139109319410432425,1,2,35),(336727,11,666389712943991233,1,1,2),(336767,11,171131684072519657,1,2,33),(336769,11,92685383075214103,1,2,35),(336773,11,311377752960993131,1,2,34),(336793,11,295475110966083247,1,2,34),(336803,11,489221601209783165,1,1,1),(336823,11,529961861091353377,1,1,2),(336829,11,472634366113290211,1,1,2),(336857,11,518593507164663023,1,1,1),(336863,11,515868110336217929,1,1,1),(336887,11,45034170714820961,1,2,33),(336899,11,152731081825576925,1,2,35),(336929,11,560762807025324215,1,1,1),(336977,11,368332906092738407,1,2,34),(336983,11,215391061925477057,1,2,97),(336989,11,316566965441452163,1,1,4)]
def pmLateBlock314933_28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(337013,11,28279717179592283,1,2,33),(337039,11,602025936997054585,1,1,1),(337049,11,163227624744531887,1,2,34),(337069,11,273034529656270291,1,2,34),(337097,11,698104863494583647,1,1,1),(337153,11,439817886395043991,1,1,2),(337189,11,84075077500673803,1,2,36),(337213,11,238609126118658403,1,2,35),(337217,10,25617328011582167,1,2,34),(337223,10,155187488116566833,1,2,33),(337277,10,93903960530774435,1,2,65),(337279,10,442982582813830633,1,2,68),(337283,10,434123841147139421,1,1,1),(337313,10,366868339975114295,1,1,3),(337327,10,688764392040658585,1,1,4),(337339,10,256751387000912341,1,2,98),(337343,10,203883993610635305,1,2,37),(337349,10,147634331857638827,1,2,34),(337369,10,515085645911854831,1,1,2),(337397,10,196611010690142171,1,2,34),(337427,10,141677729779002605,1,2,33),(337453,10,389693366351959891,1,2,65),(337487,10,344116260937152569,1,2,34),(337489,10,387600740384147815,1,1,4),(337517,10,309749392397997971,1,2,34),(337529,10,147507063384381071,1,2,129),(337537,10,58894162169294359,1,2,66),(337543,10,478891958692562545,1,1,3),(337607,10,73360109934359729,1,2,34),(337609,10,191066188252391263,1,2,67),(337627,10,175985197919406325,1,2,65),(337633,10,629086770684916087,1,1,1),(337669,10,39944055123337963,1,2,65),(337697,10,692553558975482807,1,1,2),(337759,10,481814714224364233,1,1,4),(337817,10,413123246812983983,1,1,1),(337837,10,401639932602697939,1,2,65),(337853,10,461087958638795747,1,1,1),(337859,10,331143605275535261,1,2,34),(337867,10,30642333676759525,1,2,36),(337873,10,10047874837837543,1,2,65),(337903,10,658215398858645209,1,1,2),(337907,10,421215566659675853,1,1,2),(337949,10,563941365736133699,1,1,2),(337957,10,640395022337569291,1,1,2),(337969,10,163119682436570695,1,2,35),(337973,10,5125318497906203,1,2,65),(337999,10,719257020928462393,1,1,1)]
def pmLateBlock314933_29 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(338027,10,285638236737148037,1,2,34),(338119,10,296945824978138801,1,1,2),(338137,10,378782738889558511,1,1,1),(338153,10,468365148772010111,1,1,2),(338159,10,146119887164450777,1,2,65),(338167,10,162479253369534049,1,2,65),(338183,10,246432848827516145,1,2,65),(338197,10,350352874547625211,1,1,2),(338203,10,312848460427250485,1,1,1),(338207,10,207271898861686409,1,2,34),(338237,10,257198186675043683,1,2,34),(338263,10,453427495807562689,1,1,1),(338267,10,363044417018305397,1,1,1),(338279,10,78368570876080721,1,2,97),(338287,10,38084249331538009,1,2,65),(338293,10,691331202616806235,1,1,1),(338309,10,253207587032407403,1,2,33),(338323,10,162707763847944301,1,2,66),(338347,10,5838570366494149,1,2,66),(338369,10,36456709182059351,1,2,34),(338383,10,169973030797360057,1,2,129),(338389,10,406123300405840315,1,1,1),(338407,10,469806993035278033,1,1,2),(338413,10,316503782795182867,1,2,98),(338449,10,261587161073503015,1,1,4),(338473,10,179384377776347071,1,2,65),(338497,10,259713723980851159,1,1,2),(338543,10,13829187554945369,1,2,33),(338567,10,451228009191913073,1,1,2),(338573,10,622482969071153075,1,1,1),(338579,10,522365118545354093,1,1,1),(338609,10,493662166910694599,1,1,2),(338659,10,316219548888587965,1,1,4),(338669,10,168805183263732755,1,2,65),(338683,10,556092529712091925,1,1,5),(338687,10,582637514408217449,1,1,1),(338707,10,556293483110775277,1,1,1),(338747,10,647846339774836565,1,1,1),(338753,10,94754100486672599,1,2,161),(338777,10,639044935905892463,1,1,1),(338803,10,276675250977497677,1,2,97),(338839,10,644856390517186561,1,1,2),(338867,10,34780954625680013,1,2,33),(338893,10,579727372953708787,1,1,2),(338909,10,570248996863846403,1,1,1),(338959,10,462353472072000505,1,1,1),(338993,10,207161983155479111,1,2,65),(338999,10,461485099723466657,1,1,1)]
def pmLateBlock314933_30 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(339023,10,322925599243942457,1,1,1),(339049,10,468038921348808703,1,1,3),(339103,10,121136603076439561,1,2,34),(339107,10,506565638496058493,1,1,1),(339127,10,23852232464100385,1,2,65),(339139,10,262900814674385053,1,1,1),(339173,10,673359671123968715,1,1,3),(339187,10,259449434004637645,1,1,1),(339223,10,719257416962209153,1,1,4),(339239,10,614573719408665617,1,1,2),(339247,10,209472154641799705,1,2,70),(339257,10,45590358992807759,1,2,65),(339289,10,703754544797272687,1,1,1),(339307,10,387851227485612421,1,1,2),(339323,10,222181292789249429,1,1,2),(339373,10,63492393872518867,1,2,97),(339413,10,675134054447478203,1,1,3),(339433,10,621622579109664127,1,1,2),(339467,10,201747134449690661,1,1,1),(339517,10,292915006180199011,1,1,2),(339527,10,426276013640697905,1,1,1),(339539,10,585793915700006189,1,1,1),(339583,10,79742283275170537,1,2,97),(339589,10,421410956512420459,1,1,1),(339617,10,49010765358399287,1,2,33),(339637,10,581690899663951003,1,1,2),(339649,10,47345854057087063,1,2,35),(339653,10,93774516921462443,1,1,3),(339659,10,323329260898591973,1,1,5),(339673,10,41676534251925487,1,2,34),(339679,10,577039677408198217,1,1,1),(339707,10,403933114711661333,1,1,1),(339727,10,668809718077132537,1,1,1),(339749,10,61988631719297291,1,2,97),(339769,10,594939459258054991,1,1,2),(339799,9,407551713690651073,1,1,3),(339817,9,31156838654536447,1,2,98),(339827,9,648232141482696269,1,1,1),(339839,9,56852267746901993,1,2,38),(339863,9,277610532307342337,1,1,1),(339887,9,577745478669277337,1,1,2),(339943,9,198469512882848977,1,2,129),(339959,9,42475685813474657,1,2,65)]
def pmLateBlock314933_31 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(340007,9,674261606729927441,1,1,2),(340027,9,248750187192198229,1,1,1),(340037,9,682138131247046699,1,1,2),(340049,9,204859778843779943,1,2,37),(340057,9,152867879504790895,1,2,35),(340063,9,241492294626427849,1,1,1),(340073,9,668564641802879999,1,1,1),(340079,9,316809241786285913,1,1,4),(340127,9,352492111821257225,1,1,1),(340129,9,255258066630005047,1,1,2),(340169,9,135494174738063711,1,2,33),(340183,9,10312098086009665,1,2,69),(340237,9,124005167130390067,1,2,98),(340267,9,460292034686641477,1,1,1),(340283,9,629434768800325973,1,1,1),(340297,9,134433749867949535,1,2,67),(340337,9,337023673489801607,1,1,2),(340339,9,503000203073706061,1,1,1),(340387,9,388293971872209277,1,1,2),(340393,9,62736693693879103,1,2,67),(340409,9,211235853039114191,1,1,2),(340429,9,724338115983918835,1,1,6),(340447,9,447238783343268169,1,1,2),(340477,9,352597261419820579,1,1,1),(340519,9,246516669546235153,1,1,3),(340559,9,87461453963457593,1,2,35),(340573,9,379575824283006595,1,1,4),(340577,9,624669613104990455,1,1,4),(340583,9,286933064845995857,1,1,1),(340619,9,407066012612431013,1,1,4),(340633,9,221962684683957679,1,1,2),(340643,9,74403490373887613,1,2,33),(340657,9,47789976219884743,1,2,65),(340687,9,474917455657914553,1,1,2),(340693,9,266602977401658043,1,1,1),(340709,9,281169527246979275,1,1,1),(340723,9,304002112579611085,1,1,1),(340757,9,418324544562341627,1,1,1),(340777,9,265932367199000767,1,1,2),(340787,9,230184426957225485,1,1,1),(340793,9,105234685994573135,1,1,1),(340819,9,460949084729416237,1,1,2),(340849,9,494086951500182407,1,1,1),(340877,9,701141222958729395,1,1,3),(340889,9,588857134391107247,1,1,1),(340897,9,379577119969840183,1,1,2),(340903,9,611539792174158481,1,1,1),(340909,9,395599931637949651,1,1,2),(340913,9,686785421770048967,1,1,1),(340927,9,656504328021056041,1,1,1),(340933,9,74163007058484139,1,2,161),(340937,9,115620962748386399,1,1,1),(340939,9,240064375695491557,1,1,2),(340979,9,96940136125636301,1,2,97)]
def pmLateBlock314933_32 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(341017,9,494903535040084783,1,1,1),(341057,9,602731427217490391,1,1,1),(341059,9,647332553295629341,1,1,1),(341063,9,197222458805999153,1,2,65),(341087,9,266305968092706761,1,1,2),(341123,9,276802733055767645,1,1,3),(341179,9,418300617058201813,1,1,4),(341203,9,167182637930302381,1,1,2),(341219,9,513928443565469885,1,1,1),(341227,9,97157268987848965,1,2,37),(341233,9,272869465641918727,1,1,1),(341269,9,592390078881124603,1,1,4),(341273,9,488560765915149359,1,1,2),(341287,9,115358943337760785,1,1,1),(341303,9,442611940539592865,1,1,1),(341323,9,722619386506420069,1,1,2),(341333,9,208370009219241275,1,1,1),(341339,9,420867576267445109,1,1,2),(341347,9,304732879526082877,1,1,2),(341357,9,655514061025951379,1,1,1),(341423,9,268286054788667033,1,1,3),(341443,9,24754579542945181,1,2,34),(341459,9,693640579684135085,1,1,1),(341477,9,23659868434914251,1,2,33),(341507,9,330867848561479133,1,1,2),(341543,9,334743856501560593,1,1,3),(341557,9,204678348493757467,1,1,2),(341569,9,498978224589345751,1,1,2),(341597,9,27841616758080131,1,2,65),(341603,9,191322998670025277,1,1,1),(341617,9,439884146096885383,1,1,2),(341623,9,217298906151056353,1,1,3),(341647,9,684713230442380921,1,1,2),(341687,9,519008589669621281,1,1,1),(341729,9,543884454995788151,1,1,1),(341743,9,262410961075641817,1,1,2),(341749,9,487407503172788443,1,1,4),(341773,9,564854977404814387,1,1,2),(341777,9,565225235355238439,1,1,1),(341813,9,547285308620004635,1,1,1),(341827,9,71484597112722205,1,1,3),(341863,9,674005916541088849,1,1,2),(341879,9,150130369358317793,1,1,3),(341927,9,621683357538720401,1,1,1),(341947,9,452421359241141205,1,1,3),(341953,9,132192522124603735,1,1,3),(341959,9,217421246599582129,1,1,2),(341963,9,90762285897419237,1,1,2),(341983,9,697089807109737289,1,1,1)]
def pmLateBlock314933_33 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(342037,9,637645205009163259,1,1,2),(342047,9,251264956059026825,1,1,1),(342059,9,53734723932840005,1,1,3),(342073,9,697943196232923727,1,1,2),(342107,9,333202602169332341,1,1,2),(342143,9,163543496600199401,1,1,1),(342179,9,692496257661499517,1,0,0),(342187,9,54314480524688581,1,1,1),(342197,9,389255634273965723,1,1,2),(342233,9,405325317163157999,1,1,2),(342239,9,256999339214461001,1,1,1),(342257,9,76112892907840775,1,1,1),(342283,9,688650788784765733,1,0,0),(342299,9,652274763840473909,1,1,2),(342319,9,622038526658698777,1,1,1),(342337,9,133599255466135255,1,1,4),(342347,9,322052264002471781,1,1,1),(342359,9,52161861775284161,1,1,1),(342373,9,497196981227700043,1,1,1),(342379,9,517735301340907909,1,1,2),(342389,9,199109944462865243,1,1,1),(342449,9,83513431866063815,1,1,5),(342467,9,551740449846067613,1,1,1),(342527,9,37899577877637737,1,1,1),(342569,9,220326831027312575,1,1,1),(342593,9,168588032817805271,1,1,1),(342599,9,305657927904305,1,2,36),(342607,9,327948363342607417,1,1,2),(342647,9,119392590287557601,1,1,1),(342653,9,512458814813920931,1,1,1),(342659,9,169325263119784541,1,1,2),(342673,9,453541468434530215,1,1,3),(342697,9,65334624731431999,1,1,1),(342733,9,528508590208163827,1,1,2),(342757,9,98198806805731531,1,1,2),(342799,9,400384502842168057,1,1,1),(342803,9,307148798417644013,1,1,5),(342863,9,329631287739590969,1,1,1),(342869,9,683631209716654907,1,1,1),(342899,8,145459833540340301,1,1,1),(342929,8,432027614818511015,1,1,1),(342949,8,675459056601470347,1,1,1),(342989,8,675406634738794739,1,1,2)]
def pmLateBlock314933_34 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(343019,8,268256474136456197,1,1,2),(343037,8,664387024215386147,1,1,1),(343073,8,299999464272718007,1,1,2),(343087,8,408621863823039769,1,1,2),(343153,8,316188492221670535,1,1,1),(343163,8,62778147715989653,1,1,3),(343177,8,197252200540677919,1,1,2),(343193,8,574446811405168559,1,1,1),(343199,8,199433158731000329,1,1,1),(343219,8,64473673380187021,1,1,1),(343237,8,630145114965929131,1,1,1),(343243,8,240111622602936037,1,1,2),(343289,8,597557864532785423,1,1,3),(343303,8,362353462266513649,1,1,2),(343307,8,677038911011440421,1,1,1),(343313,8,315852563798652455,1,1,3),(343327,8,540435836248176265,1,1,3),(343333,8,315270068114214667,1,1,2),(343373,8,485832434885593715,1,1,1),(343423,8,477478353175991785,1,1,5),(343433,8,645540269482307615,1,1,3),(343489,8,291643501377136471,1,1,2),(343517,8,72492522436528643,1,1,1),(343529,8,661924486591878527,1,1,1),(343543,8,321798647938302817,1,1,1),(343559,8,178155604706986481,1,1,2),(343579,8,259018816333976629,1,1,2),(343627,8,184104480958330981,1,1,2),(343639,8,77794370190293185,1,1,3),(343649,8,637893505907209463,1,1,5),(343667,8,122190210976492877,1,1,1),(343709,8,82046610229279427,1,1,1),(343727,8,622900106065652633,1,1,1),(343769,8,429586475803992047,1,1,2),(343787,8,344733385159834373,1,1,1),(343817,8,671389186375509407,1,1,1),(343823,8,34026511196839673,1,1,1),(343829,8,173752818180979451,1,1,2),(343913,8,537664093262715647,1,1,1),(343933,8,231096988197532579,1,1,2),(343943,8,257255864390726513,1,1,1),(343963,8,214161840004527541,1,1,2),(343997,8,338917825133231075,1,1,1)]
def pmLateBlock314933_35 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(344017,8,326875627662274279,1,1,1),(344039,8,82617401099409617,1,1,2),(344053,8,663710636064829915,1,1,1),(344083,8,494637965494772461,1,1,1),(344117,8,367470517158141467,1,1,2),(344153,8,210445746788636015,1,1,1),(344167,8,432951832598400337,1,1,1),(344173,8,257639452872081811,1,1,1),(344189,8,225403333130785955,1,1,1),(344207,8,473192942893262969,1,1,1),(344209,8,355537141505226151,1,1,2),(344213,8,461658200662406267,1,1,2),(344237,8,426198726714151379,1,1,1),(344243,8,34644441923364749,1,1,2),(344257,8,121322319123341911,1,1,2),(344263,8,107097276433747633,1,1,3),(344269,8,429648368939695603,1,1,3),(344273,8,231889034597087207,1,1,1),(344293,8,93338364631551691,1,1,2),(344327,8,695975205342567665,1,0,0),(344347,8,505376102310543157,1,1,1),(344353,8,413893734689240503,1,1,3),(344363,8,103114041653159237,1,1,2),(344417,8,531494363642949623,1,1,1),(344423,8,45125849669517905,1,1,3),(344453,8,286257889330095467,1,1,1),(344479,8,367578407085390601,1,1,2),(344483,8,419132502346606973,1,1,3),(344497,8,489582940468593607,1,1,2),(344543,8,420161969020416329,1,1,1),(344567,8,344560834318969697,1,1,1),(344587,8,63686682491034661,1,1,1),(344599,8,24745593928513153,1,1,3),(344629,8,149508377933013019,1,1,2),(344683,8,298492232892501637,1,1,2),(344719,8,586994104215200377,1,1,2),(344749,8,514455568917074899,1,1,2),(344753,8,721730190083108039,1,0,0),(344759,8,43053280344942113,1,1,3),(344797,8,342134960671883011,1,1,1),(344819,8,523915543128521165,1,1,1),(344843,8,2425421951302949,1,1,1),(344857,8,465815385620828719,1,1,2),(344873,8,546149432170371263,1,1,1),(344887,8,570813102318714529,1,1,1),(344893,8,146701688305792867,1,1,1),(344909,8,707979992728459379,1,0,0),(344917,8,320893426027662139,1,1,1),(344957,8,343312491740573603,1,1,1),(344959,8,232339546709508073,1,1,1),(344963,8,622745792820215645,1,1,1),(344969,8,438955711205946911,1,1,1),(344987,8,430808542083656117,1,1,1)]
def pmLateBlock314933_36 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(345019,8,3008692568007637,1,1,1),(345047,8,317416996466440769,1,1,1),(345067,8,645564047179056133,1,1,1),(345089,8,486172718767032215,1,1,5),(345109,8,677630321286868987,1,0,0),(345133,8,703753273527762259,1,0,0),(345139,8,362842244943462157,1,1,2),(345193,8,706106608042883071,1,0,0),(345229,8,543443470251692467,1,1,1),(345259,8,578267698137089221,1,1,2),(345263,8,566576383991990681,1,1,1),(345307,8,631578795769569013,1,0,0),(345329,8,406392122098176263,1,1,1),(345379,8,617964000550739197,1,0,0),(345413,8,538830365915421995,1,1,5),(345463,8,106266245827334881,1,1,2),(345473,8,603880301955360023,1,1,1),(345487,8,526638435866842489,1,1,2),(345517,8,84706848867387091,1,1,1),(345533,8,103506360947769827,1,1,1),(345547,8,141092244649556965,1,1,4),(345599,8,148416311273733737,1,1,1),(345607,8,311664492168080881,1,1,1),(345637,8,579842969353220107,1,0,0),(345643,8,346767304894236229,1,1,2),(345659,8,314506311605928533,1,1,1),(345673,8,423485329787189983,1,1,1),(345679,8,500419335070406713,1,1,3),(345707,8,336436800546410117,1,1,1),(345727,8,108897267930249961,1,1,2),(345733,8,529530437811260011,1,1,2),(345739,8,143560177977128101,1,1,2),(345749,8,311552712081365627,1,1,1),(345757,8,475820243518104259,1,1,1),(345769,8,8774972139126847,1,1,2),(345817,8,312402614407870447,1,1,2),(345823,8,121622055723148873,1,1,4),(345853,8,455956259050926883,1,1,3),(345869,8,153198195721905203,1,1,1),(345887,8,259590625874774153,1,1,1),(345889,8,226242463302806455,1,1,3),(345907,8,635940547264817677,1,0,0),(345923,8,642940730019011357,1,0,0),(345937,8,626882083340800615,1,0,0),(345953,8,477708185551562231,1,1,1),(345979,8,57265254752513941,1,1,2)]
def pmLateBlock314933_37 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(346013,8,498670945366576067,1,1,1),(346043,8,560427553132548053,1,0,0),(346079,8,276424928432921417,1,1,1),(346097,8,516407177508195335,1,1,1),(346117,8,206893936279512043,1,1,2),(346133,8,119748082475256827,1,1,2),(346139,8,266425876202135093,1,1,3),(346147,8,370933288647774205,1,1,3),(346169,8,476520178152311375,1,1,3),(346187,8,336512867314349669,1,1,1),(346217,8,698494734173236223,1,0,0),(346223,8,563997754842517337,1,0,0),(346259,8,658369743839820653,1,0,0),(346303,8,664156191501167401,1,0,0),(346309,8,361571204090067115,1,1,1),(346337,8,638391312792626039,1,0,0),(346349,8,350485003720436243,1,1,1),(346369,8,513398258731275415,1,1,3),(346373,8,675216906114061547,1,0,0),(346393,8,702693275006855215,1,0,0),(346397,8,71418785580125507,1,1,1),(346399,8,655823063306883721,1,0,0),(346429,8,35573878329658723,1,1,1),(346433,8,378385139703111383,1,1,3),(346439,8,681872371814275889,1,0,0),(346447,8,241724417519783737,1,1,2),(346453,8,620157356091056443,1,0,0),(346547,8,550112644869281933,1,0,0),(346553,8,451507698400382927,1,1,2),(346559,8,13448842085732393,1,1,1),(346589,8,734838437340018179,1,0,0),(346607,8,585143223838655705,1,0,0),(346639,8,642628539480892921,1,0,0),(346649,7,706009332346474799,1,0,0),(346657,7,523541075471836855,1,1,3),(346667,7,4521745403695685,1,1,1),(346699,7,578484832296144997,1,1,1),(346763,7,136065421433861285,1,1,1),(346793,7,11176456305493055,1,1,1),(346849,7,37775788087063927,1,1,1),(346867,7,364641638005176781,1,1,2),(346873,7,733951029155993359,1,0,0),(346877,7,205576778559594275,1,1,1),(346903,7,128708767863025537,1,1,2),(346933,7,608970006733037851,1,0,0),(346939,7,448518896170543957,1,1,2),(346943,7,473339826223915433,1,1,1)]
def pmLateBlock314933_38 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(347003,7,109492852487861141,1,1,2),(347057,7,132902733968956871,1,1,1),(347059,7,1993641350835853,1,1,1),(347063,7,400354911612693281,1,1,1),(347069,7,302994501140027363,1,1,3),(347099,7,564506430862355957,1,1,1),(347129,7,32574349064290319,1,1,2),(347143,7,119442962676831217,1,1,2),(347167,7,103362986822435209,1,1,1),(347177,7,216207818349627839,1,1,1),(347183,7,322169551700803865,1,1,1),(347197,7,241477999353604195,1,1,4),(347227,7,543711712773798517,1,0,0),(347233,7,93556517454967543,1,1,1),(347239,7,504608394153154897,1,1,2),(347287,7,444994421358614785,1,1,4),(347297,7,255447403859365175,1,1,3),(347317,7,194211304474829467,1,1,1),(347329,7,157297372172340823,1,1,1),(347359,7,645676743808370761,1,0,0),(347437,7,715626810377985619,1,0,0),(347443,7,739980366474710029,1,0,0),(347489,7,432454744163621879,1,1,1),(347513,7,162209475938420111,1,1,2),(347519,7,355366870930058729,1,1,2),(347533,7,228141749137441459,1,1,2),(347539,7,428812181647945837,1,1,1),(347563,7,470270012523588037,1,1,2),(347587,7,362387162515887517,1,1,2),(347609,7,222776989837752047,1,1,1),(347629,7,55544690447478547,1,1,2),(347707,7,535204475947332181,1,1,2),(347717,7,168453444258188843,1,1,2),(347729,7,16289458402455911,1,1,2),(347759,7,60094995770707289,1,1,1),(347773,7,624506590139343523,1,0,0),(347779,7,544217757169071709,1,0,0),(347813,7,276020606747748491,1,1,1),(347849,7,137958654487035743,1,1,4),(347899,7,484260601864840981,1,1,2),(347933,7,633740573105226563,1,0,0),(347959,7,411959590337372833,1,1,4),(347969,7,228946351425967319,1,1,2),(347983,7,377099036935075129,1,1,2),(347987,7,30290356454028845,1,1,1),(347989,7,688813744568690491,1,0,0),(347993,7,255818181683268719,1,1,1)]
def pmLateBlock314933_39 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(348017,7,389641986363862919,1,1,1),(348043,7,594869046100052389,1,1,1),(348053,7,213869948415003515,1,1,1),(348077,7,606199282170646739,1,0,0),(348149,7,442012310159000027,1,1,1),(348163,7,149845535242429405,1,1,1),(348217,7,502913557391405647,1,1,1),(348239,7,305635318981156409,1,1,2),(348247,7,383617877174481601,1,1,1),(348253,7,538214394065749123,1,0,0),(348259,7,595431113841404989,1,0,0),(348269,7,733220361641058707,1,0,0),(348287,7,449768252458500329,1,1,2),(348323,7,318129517736924285,1,1,6),(348353,7,364926458803188311,1,1,1),(348367,7,561868878872009401,1,0,0),(348389,7,220418135600936651,1,1,1),(348407,7,556453805866610273,1,0,0),(348437,7,574269547162961147,1,0,0),(348443,7,231755678337381173,1,1,1),(348457,7,133877656962733759,1,1,2),(348463,7,315230472319010329,1,1,2),(348487,7,61567355947638577,1,1,2),(348527,7,535745577277003865,1,1,1),(348547,7,404087929871634781,1,1,2),(348553,7,158250267224908831,1,1,1),(348563,7,441190522127580269,1,1,1),(348583,7,86002434991509649,1,1,1),(348617,7,738494418809461343,1,0,0),(348637,7,433773288323806723,1,1,1),(348709,7,627711523711812619,1,0,0),(348739,7,194685743202438685,1,1,3),(348757,7,610232544930964027,1,0,0),(348779,7,554253154780636805,1,0,0),(348827,7,24059408338644149,1,1,1),(348833,7,460486971552858935,1,1,1),(348883,7,640540825259675053,1,0,0),(348889,7,409787848383083503,1,1,1),(348917,7,605906251915295963,1,0,0),(348919,7,418656195756036193,1,1,3),(348949,7,703960045825797883,1,0,0),(348989,7,441203403187949411,1,1,1)]
def pmLateBlock314933_40 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(349039,7,341646140499880537,1,1,1),(349043,7,239525444194082381,1,1,2),(349079,7,128473567553161217,1,1,1),(349093,7,156402784071603595,1,1,1),(349099,7,324398062663815109,1,1,2),(349109,7,371911843404241307,1,1,1),(349177,7,43076770953324559,1,1,1),(349183,7,679701015937933417,1,0,0),(349187,7,149189360955802589,1,1,1),(349199,7,427180634364042233,1,1,3),(349303,7,602437660286841313,1,0,0),(349313,7,357093337016159255,1,1,1),(349337,7,729418959999555503,1,0,0),(349369,7,531233818546123471,1,0,0),(349373,7,133103405113540835,1,1,1),(349379,7,612875882043913373,1,0,0),(349387,7,84032983956414181,1,1,2),(349397,7,301750834736714939,1,1,2),(349403,7,122092689481570037,1,1,2),(349409,7,504890638833651575,1,1,1),(349423,7,529878402050606041,1,0,0),(349477,7,734966329846972171,1,0,0),(349493,7,395201558609083163,1,1,1),(349499,7,457543971204477269,1,0,0),(349507,7,632886514889027869,1,0,0),(349519,7,671018211955524409,1,0,0),(349529,7,284889905381155439,1,1,2),(349579,7,107373167443997605,1,1,3),(349589,7,260823439468061051,1,1,1),(349603,7,614999071323182461,1,0,0),(349663,7,239741836854220105,1,1,3),(349667,7,317210464672439741,1,1,2),(349697,7,268466551846054295,1,1,1),(349709,7,117251136759278387,1,1,1),(349717,7,101688418679499259,1,1,2),(349729,7,461319082076574391,1,1,1),(349753,7,387721714439006287,1,1,2),(349759,7,636939757434704041,1,0,0),(349787,7,236871777627797621,1,1,2),(349793,7,291002443312516343,1,1,1),(349813,7,136171549361387611,1,1,1),(349829,7,108740011098253931,1,1,2),(349837,7,295171294925970355,1,1,1),(349849,7,671653051980511663,1,0,0),(349907,7,588306624858098093,1,0,0),(349913,7,349830306794444783,1,1,1),(349919,7,728587121926538825,1,0,0),(349927,7,334511422919448529,1,1,2),(349933,7,657211390965252115,1,0,0),(349939,7,385604156846846413,1,0,0),(349949,7,653930913803281187,1,0,0),(349963,7,51132655707416869,1,1,1),(349967,7,384175561257649913,1,1,1)]
def pmLateBlock314933_41 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(350003,7,3248125598453261,1,1,1),(350033,7,297733729958052455,1,1,1),(350039,7,211698037837105601,1,1,2),(350087,7,471564977568495473,1,0,0),(350089,7,252345504452332063,1,1,3),(350093,7,62119854101548211,1,1,2),(350107,7,275755802789399989,1,1,2),(350137,7,646950744064749007,1,0,0),(350159,7,363080128978777529,1,0,0),(350179,7,207137497198966717,1,1,2),(350213,7,590522296004971499,1,0,0),(350219,7,87701064580641317,1,1,1),(350237,7,139581081773360195,1,1,3),(350249,7,68143032874702271,1,1,2),(350257,7,446662999641443911,1,0,0),(350293,7,364217311797985339,1,1,2),(350347,7,7541750457320101,1,1,2),(350377,7,43461906680681023,1,1,2),(350423,7,397324749789613889,1,1,1),(350429,7,535380295027035395,1,0,0),(350437,7,527899411459182283,1,0,0),(350443,7,706817224641443077,1,0,0),(350447,7,712000554273443801,1,0,0),(350453,7,527986859008697051,1,0,0),(350459,7,364883963513467157,1,1,1),(350503,7,483792700618969105,1,0,0),(350549,7,299485816904149307,1,1,2),(350563,7,229893822767897917,1,1,2),(350587,7,193523858592413077,1,1,2),(350593,7,339215111518738711,1,1,2),(350629,7,685545636289856395,1,0,0),(350657,7,737137109977211735,1,0,0),(350663,7,125649542519626673,1,1,4),(350677,7,451041098968457659,1,0,0),(350699,7,90545701706073605,1,1,1),(350719,7,339921061901684329,1,1,2),(350737,7,303229767320369959,1,1,1),(350747,7,307060389816468533,1,1,1),(350767,7,227149522459813657,1,1,1),(350783,7,45642746661815465,1,1,1),(350789,7,500060554010194475,1,0,0),(350803,7,470556249227999533,1,0,0),(350809,7,155385067294957423,1,1,5),(350843,7,402317039805153941,1,0,0),(350887,7,209283159886441873,1,1,1),(350899,7,133390634987219341,1,1,2),(350947,7,270535264340327101,1,1,2),(350963,7,188759456241294797,1,1,1),(350989,7,659263580581654579,1,0,0)]
def pmLateBlock314933_42 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(351047,7,240297163871484209,1,1,1),(351053,7,339172831416862835,1,0,0),(351059,7,80307894716341805,1,1,1),(351077,7,218163640729483595,1,1,3),(351097,7,435963362243982223,1,0,0),(351133,7,226425017077925827,1,1,2),(351157,7,403183432314653083,1,0,0),(351179,7,44537457651361253,1,1,3),(351217,7,484830896629628935,1,0,0),(351223,7,49520120781947233,1,1,3),(351229,7,534676075817523235,1,0,0),(351257,7,200012691072529199,1,1,2),(351259,7,86838271267486261,1,1,2),(351269,7,391149410408203787,1,0,0),(351287,7,661948302752094113,1,0,0),(351293,7,17361749423009891,1,1,2),(351343,7,741253906776947545,1,0,0),(351347,7,524857789921355597,1,0,0),(351383,6,364544233016718593,1,1,3),(351397,6,207637173547077259,1,1,1),(351413,6,120196457293632155,1,1,1),(351437,6,337091420711791091,1,1,1),(351469,6,456146287606900243,1,0,0),(351479,6,557503972955998817,1,0,0),(351497,6,334770289287177119,1,1,2),(351503,6,295572873041518841,1,1,1),(351517,6,357928978053976387,1,1,1),(351529,6,346841031563858623,1,1,5),(351563,6,646163940082643813,1,0,0),(351587,6,727448900128601405,1,0,0),(351599,6,508649605177682009,1,0,0),(351643,6,392503999819663285,1,1,3),(351707,6,721034634623871989,1,0,0),(351727,6,115707728556484825,1,1,3),(351733,6,201838432875388891,1,1,2),(351749,6,50090582752745963,1,1,1),(351763,6,72032254285975789,1,1,2),(351773,6,322104855910222403,1,1,1),(351803,6,601062236969250389,1,0,0),(351829,6,523872166969955899,1,1,2),(351847,6,170049887268638545,1,1,1),(351859,6,283333923036492109,1,1,2),(351887,6,435907508216459897,1,1,1),(351913,6,308282332946458687,1,1,2),(351929,6,442394449523391695,1,0,0),(351959,6,115349265240839489,1,1,1)]
def pmLateBlock314933_43 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(352007,6,225203703298697969,1,1,1),(352043,6,404453708652585797,1,1,1),(352049,6,721712534949408071,1,0,0),(352057,6,695735183189387599,1,0,0),(352069,6,485161494622252843,1,0,0),(352097,6,566645327583280631,1,0,0),(352109,6,699528610553858195,1,0,0),(352123,6,639498283567140757,1,0,0),(352133,6,535523576891413355,1,0,0),(352193,6,141965191890049367,1,1,2),(352217,6,260394305064376559,1,1,2),(352229,6,607189663102574027,1,0,0),(352237,6,249644252720009491,1,1,2),(352249,6,563671306851288079,1,0,0),(352267,6,573418236630461989,1,0,0),(352273,6,243205480779411751,1,1,2),(352309,6,173447662576385563,1,1,1),(352327,6,453866578841409073,1,0,0),(352333,6,614541631695543667,1,0,0),(352349,6,399712113518417027,1,1,2),(352357,6,465468925510803019,1,0,0),(352369,6,31829781123647623,1,1,1),(352399,6,581834940371964025,1,0,0),(352403,6,338995887588733805,1,1,1),(352459,6,585822870303696613,1,0,0),(352483,6,656948547953637565,1,0,0),(352489,6,13056019176210559,1,1,2),(352523,6,161855876198094629,1,1,1),(352543,6,154611720117446281,1,1,1),(352579,6,738099796198224157,1,0,0),(352589,6,245686388933830259,1,1,1),(352607,6,266056376009624777,1,1,1),(352637,6,581713177135512995,1,0,0),(352739,6,358319780794897853,1,1,1),(352753,6,592545962262566407,1,0,0),(352757,6,104837096330953691,1,1,1),(352813,6,264136046851666771,1,1,1),(352817,6,183399271965960263,1,1,2),(352819,6,167448303639833869,1,1,2),(352837,6,642967824035191339,1,0,0),(352853,6,455234837246224955,1,0,0),(352867,6,249765258369544765,1,1,4),(352883,6,363395303183040845,1,0,0),(352909,6,681381467815925683,1,0,0),(352939,6,322719574105387717,1,1,2),(352949,6,448589624485884059,1,0,0),(352973,6,563341421655521267,1,0,0)]
def pmLateBlock314933_44 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(353047,6,650141527737780097,1,0,0),(353057,6,344757049859942327,1,1,1),(353069,6,367368677658977363,1,1,3),(353099,6,370739724430303589,1,1,2),(353117,6,446800636071233411,1,0,0),(353147,6,540630653148559253,1,0,0),(353149,6,114930064115703715,1,1,1),(353173,6,436563095064885115,1,0,0),(353237,6,23187065550635963,1,1,1),(353293,6,469787925714751795,1,0,0),(353317,6,287234605182871051,1,1,2),(353329,6,103598981648480839,1,1,1),(353359,6,670254916293905977,1,0,0),(353429,6,633985132630532219,1,0,0),(353443,6,580515928293506173,1,0,0),(353453,6,480838328902383059,1,0,0),(353489,6,410579507578272743,1,0,0),(353527,6,639963850540457569,1,0,0),(353567,6,627556001105220233,1,0,0),(353603,6,567629730601146653,1,0,0),(353629,6,394551581357228419,1,0,0),(353653,6,417858416019165019,1,0,0),(353657,6,128215888350621071,1,1,1),(353677,6,453575025508756147,1,0,0),(353687,6,582354563875190273,1,0,0),(353699,6,398558342185217405,1,1,1),(353737,6,642857262775803487,1,0,0),(353747,6,295164372010911917,1,1,1),(353777,6,310641500449200647,1,1,1),(353783,6,611724097750292321,1,0,0),(353797,6,669897351609326059,1,0,0),(353807,6,754092638922112505,1,0,0),(353813,6,482789638385248763,1,0,0),(353819,6,3167989992241205,1,1,1),(353833,6,189926003653923775,1,1,1),(353867,6,140117523736559717,1,1,2),(353897,6,630421812241979903,1,0,0),(353917,6,217974794132316835,1,1,1),(353929,6,25013933472002335,1,1,5),(353939,6,39030731443203437,1,1,1)]
def pmLateBlock314933_45 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(354007,6,728232849594573121,1,0,0),(354023,6,195792729430325201,1,1,1),(354037,6,555440323428806875,1,0,0),(354043,6,388791291890505493,1,0,0),(354073,6,95842423121962543,1,1,4),(354097,6,501598608456537415,1,0,0),(354139,6,101735290510442869,1,1,1),(354143,6,346884510771886793,1,0,0),(354149,6,724879050354353483,1,0,0),(354163,6,129955213357455949,1,1,1),(354169,6,357919246833303439,1,0,0),(354209,6,66894689062641719,1,1,1),(354247,6,599593014974613937,1,0,0),(354253,6,162539555091039475,1,1,1),(354259,6,652687369628332717,1,0,0),(354307,6,2954033299018717,1,1,2),(354317,6,657972967636108595,1,0,0),(354323,6,98343380964136685,1,1,3),(354329,6,613248573277941551,1,0,0),(354337,6,273702741250290871,1,0,0),(354353,6,91096914141101639,1,1,1),(354373,6,331850244008804395,1,1,5),(354377,6,726177187313695967,1,0,0),(354443,6,583173834580150949,1,0,0),(354463,6,185956040281552393,1,1,3),(354469,6,533620073484139147,1,0,0),(354479,6,344404867017435545,1,0,0),(354533,6,449419468590288587,1,0,0),(354539,6,199362666120304901,1,1,2),(354553,6,707746571380909327,1,0,0),(354587,6,385168945345976117,1,0,0),(354619,6,370829730953981269,1,0,0),(354643,6,298422907926338605,1,1,1),(354647,6,722576902679250881,1,0,0),(354667,6,531867772592651653,1,0,0),(354689,6,237137194224281879,1,1,2),(354703,6,225145649308820857,1,1,2),(354727,6,472036463136903313,1,0,0),(354737,6,583151968465685447,1,0,0),(354743,6,557952284697294113,1,0,0),(354763,6,120488640580228069,1,1,2),(354779,6,227405146009544693,1,0,0),(354799,6,672082475841414361,1,0,0),(354829,6,528033953366914867,1,0,0),(354833,6,451471178169215783,1,0,0),(354839,6,558932161763645057,1,0,0),(354847,6,525981342184150921,1,0,0),(354869,6,583571908287272987,1,0,0),(354877,6,414610878932889187,1,0,0),(354883,6,261292030989205021,1,1,1),(354953,6,128628735298483487,1,1,1),(354973,6,35556075153247939,1,1,2),(354983,6,102080895762389393,1,1,1),(354997,6,347678788357431451,1,0,0)]
def pmLateBlock314933_46 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(355007,6,740930577635490089,1,0,0),(355009,6,747604030951595095,1,0,0),(355037,6,747603246618660611,1,0,0),(355039,6,275362879450289737,1,1,2),(355049,6,135301423862086271,1,1,1),(355057,6,139059478468421383,1,1,2),(355063,6,287507228082425953,1,0,0),(355073,6,403926421781563031,1,0,0),(355087,6,566056972920188665,1,0,0),(355093,6,343000735476477691,1,0,0),(355099,6,533268068210471221,1,0,0),(355109,6,318772729489796363,1,1,1),(355193,6,60946761279972239,1,1,1),(355297,6,355065549294714487,1,0,0),(355339,6,733584367627780645,1,0,0),(355343,6,112027370779201529,1,1,1),(355379,6,564181792040760077,1,0,0),(355417,6,589410350204191087,1,0,0),(355427,6,422058742561690685,1,0,0),(355457,6,730691110966699031,1,0,0),(355463,6,142312388504337521,1,1,1),(355483,6,318773070031044277,1,0,0),(355499,6,632601915699087557,1,0,0),(355507,6,239806689194399629,1,1,2),(355513,6,37990041779714767,1,1,1),(355519,6,560145207740525353,1,0,0),(355529,6,376808797991755103,1,0,0),(355549,6,491830717522065667,1,0,0),(355609,6,637231473106832431,1,0,0),(355633,6,260372383847230279,1,1,1),(355669,6,82502134363209019,1,1,2),(355679,6,448951250940210377,1,0,0),(355697,6,666798947930905991,1,0,0),(355717,6,502645852029571435,1,0,0),(355723,6,104121567099760549,1,1,2),(355753,6,170915621607882559,1,1,2),(355763,6,50177918795715725,1,1,1),(355777,6,426706303795189591,1,0,0),(355799,6,354897364918471745,1,0,0),(355819,6,638255436679318021,1,0,0),(355847,6,107127508583356913,1,1,2),(355913,6,319092510595101407,1,0,0),(355933,6,714079183819924099,1,0,0),(355939,6,343145636539501117,1,0,0),(355967,6,299396608158408425,1,0,0),(355969,6,428913394365134359,1,0,0)]
def pmLateBlock314933_47 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(356023,6,64556001246083617,1,1,1),(356039,6,640399617323918513,1,0,0),(356093,6,745893612675023651,1,0,0),(356113,6,194552200970303527,1,1,2),(356123,6,175795049048886581,1,1,2),(356129,6,267540205949457335,1,0,0),(356137,6,540292910432089279,1,0,0),(356143,6,273310303760925721,1,0,0),(356173,6,372511761774148723,1,0,0),(356197,6,637285236772654411,1,0,0),(356219,6,15029426068412309,1,1,1),(356243,6,109284620019618413,1,1,1),(356263,6,557096651043562129,1,0,0),(356299,6,750037537290426853,1,0,0),(356327,6,545126166546422993,1,0,0),(356333,6,51147430979463443,1,1,1),(356387,6,7496314376041469,1,1,2),(356443,6,255763070180262517,1,0,0),(356449,6,125293694855591671,1,1,1),(356453,6,149264916316597835,1,1,1),(356467,6,697600035018202957,1,0,0),(356479,6,443790171558395113,1,0,0),(356509,6,14117101363195075,1,1,1),(356549,6,337478789399232683,1,0,0),(356563,6,141918501829269421,1,0,0),(356579,6,233521032699837629,1,0,0),(356647,6,129197210557193233,1,1,2),(356663,6,485979710343908513,1,0,0),(356737,6,22334928013865239,1,1,1),(356803,6,666366362165618077,1,0,0),(356869,6,461845677443929579,1,0,0),(356887,6,130121868204321409,1,1,2),(356893,6,274536378589349443,1,0,0),(356927,6,680549896883310761,1,0,0),(356929,6,364649361421086679,1,0,0),(356933,6,595302155609551403,1,0,0),(356947,6,580011017100272941,1,0,0),(356969,6,59176557711435263,1,1,1),(356989,6,132774861336405667,1,0,0),(356999,6,9943670778690161,1,1,1)]
def pmLateBlock314933_48 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(357047,6,432159435338235425,1,0,0),(357073,6,198902757309635047,1,0,0),(357079,6,759150307780885825,1,0,0),(357083,6,406167694180740341,1,0,0),(357103,6,623161213666875865,1,0,0),(357107,6,492264954372087245,1,0,0),(357109,6,88604204232770779,1,1,2),(357139,6,378610437125609965,1,0,0),(357179,6,429527652551680853,1,0,0),(357229,6,170507574057776275,1,0,0),(357263,6,641975986820750201,1,0,0),(357283,6,422521179232441213,1,0,0),(357293,6,419957831311013075,1,0,0),(357319,6,611094582884137393,1,0,0),(357349,6,198357562070131147,1,0,0),(357353,6,722082750035778431,1,0,0),(357359,6,448630167454617305,1,0,0),(357377,6,336120770361816983,1,0,0),(357389,6,309278638553159987,1,0,0),(357437,6,569865074847346787,1,0,0),(357473,6,187136251666062071,1,0,0),(357503,5,23597499926682857,1,1,1),(357509,5,663740883267938411,1,0,0),(357517,5,49643098906642867,1,1,1),(357559,5,59136413883744289,1,1,1),(357563,5,334418872604226773,1,1,1),(357583,5,751759357115201209,1,0,0),(357587,5,684173948758451117,1,0,0),(357593,5,289464490969933295,1,0,0),(357613,5,328551667084568083,1,1,3),(357619,5,190153021581165517,1,1,2),(357649,5,231147792096251431,1,1,2),(357653,5,532064184517681403,1,0,0),(357667,5,700409222831806717,1,0,0),(357677,5,527932499270936147,1,0,0),(357683,5,426488805627071501,1,0,0),(357689,5,575012887199067983,1,0,0),(357703,5,706281247685779249,1,0,0),(357727,5,433226013284817097,1,0,0),(357733,5,15761322727684939,1,1,2),(357737,5,355694630799048959,1,0,0),(357739,5,749308219705948549,1,0,0),(357767,5,19219660131931505,1,1,5),(357779,5,140551469023673453,1,1,1),(357787,5,167529351469591477,1,1,2),(357793,5,693594187175714359,1,0,0),(357809,5,433225932765108167,1,0,0),(357817,5,416547926755208143,1,0,0),(357823,5,614114748517885993,1,0,0),(357829,5,501927096554063275,1,0,0),(357839,5,220423345382542265,1,1,6),(357859,5,759122032001759677,1,0,0),(357913,5,460224663305387311,1,0,0),(357977,5,118663799626226543,1,1,2),(357983,5,388088206277653961,1,0,0),(357989,5,336582494067479627,1,0,0),(357997,5,123540920142405523,1,1,1)]
def pmLateBlock314933_49 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(358069,5,433113814780040347,1,0,0),(358073,5,78569776993522895,1,1,1),(358103,5,313421892263438657,1,0,0),(358109,5,24824327144868611,1,1,1),(358153,5,535533035518590367,1,0,0),(358157,5,618125556678032435,1,0,0),(358159,5,329756937806988025,1,0,0),(358213,5,521262447731986219,1,0,0),(358223,5,224334530908718393,1,1,4),(358229,5,747750728399337275,1,0,0),(358243,5,640012589407525693,1,0,0),(358273,5,669042329259091735,1,0,0),(358277,5,178591467598222187,1,1,2),(358279,5,426809621963154289,1,0,0),(358297,5,389342337804845743,1,0,0),(358313,5,432465659897215295,1,0,0),(358327,5,551785492451584801,1,0,0),(358349,5,465454866768112883,1,0,0),(358417,5,300080894147070247,1,0,0),(358427,5,529392818629252661,1,0,0),(358447,5,144468250484127001,1,1,2),(358459,5,303438815486309461,1,0,0),(358483,5,421996619553019693,1,0,0),(358487,5,762275307580833473,1,0,0),(358573,5,277924576912677331,1,0,0),(358607,5,476248588283469497,1,0,0),(358613,5,37154946953470139,1,1,2),(358637,5,747285907902427667,1,0,0),(358669,5,189208129269780019,1,0,0),(358697,5,592469287543635647,1,0,0),(358703,5,566477169376858649,1,0,0),(358727,5,116923180699771697,1,1,1),(358733,5,578317623473946227,1,0,0),(358747,5,557608568872813429,1,0,0),(358769,5,95217918764566919,1,1,2),(358783,5,43250042703978985,1,1,1),(358829,5,188230834794371795,1,1,4),(358847,5,170945610337818665,1,1,3),(358859,5,568233780697186277,1,0,0),(358867,5,477058386342321325,1,0,0),(358879,5,748908167613870409,1,0,0),(358903,5,497975152285781857,1,0,0),(358907,5,656844712836572693,1,0,0),(358909,5,449735933555562019,1,0,0),(358973,5,158689186720607843,1,1,3),(358979,5,197165193843091997,1,0,0),(358987,5,387232521314625637,1,0,0),(358993,5,400865038768594279,1,0,0),(358999,5,164487918606916801,1,1,2)]
def pmLateBlock314933_50 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(359027,5,317723929678076237,1,0,0),(359063,5,613230302221773569,1,0,0),(359069,5,446030827529082563,1,0,0),(359137,5,404142345059280247,1,0,0),(359147,5,55899265979333381,1,1,1),(359153,5,208666877873837831,1,1,1),(359167,5,718902426975604585,1,0,0),(359207,5,87864938735970833,1,1,1),(359209,5,350375467194810559,1,0,0),(359243,5,181446015694758245,1,0,0),(359263,5,667263412800549577,1,0,0),(359267,5,399998680850566973,1,0,0),(359279,5,389499732803713625,1,0,0),(359299,5,556329173679635293,1,0,0),(359323,5,57118778342328757,1,1,1),(359327,5,358858727665537289,1,0,0),(359357,5,190052641749434339,1,1,1),(359377,5,745001965861481191,1,0,0),(359389,5,425332688722597891,1,0,0),(359407,5,469687819646790361,1,0,0),(359417,5,313795157852450831,1,0,0),(359449,5,44287776827114287,1,1,2),(359477,5,25025250779081243,1,1,1),(359483,5,486311638138058837,1,0,0),(359509,5,488940683815451707,1,0,0),(359539,5,604599750390576973,1,0,0),(359587,5,521283763184227453,1,0,0),(359599,5,416102083247705497,1,0,0),(359657,5,578999867403811967,1,0,0),(359663,5,629380020305398745,1,0,0),(359713,5,502919990784086455,1,0,0),(359719,5,667319133646736401,1,0,0),(359747,5,207416521812132125,1,0,0),(359753,5,413999058885728735,1,0,0),(359767,5,640665615644065729,1,0,0),(359783,5,298638687440093777,1,0,0),(359837,5,638359018958787011,1,0,0),(359869,5,63275116595175907,1,1,2),(359897,5,371402973082978031,1,0,0),(359929,5,320880800918442511,1,0,0),(359987,5,252572115957132557,1,0,0)]
def pmLateBlock314933_51 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(360007,5,264684433681594417,1,0,0),(360023,5,509106365184744641,1,0,0),(360037,5,206853924011748427,1,1,1),(360049,5,21470103615288967,1,1,2),(360089,5,567913115368931759,1,0,0),(360163,5,112134241391818429,1,1,2),(360167,5,678241512226038737,1,0,0),(360169,5,561106372772421247,1,0,0),(360187,5,545619331268261653,1,0,0),(360197,5,175717235641242347,1,1,1),(360223,5,345889548439482505,1,0,0),(360229,5,755094443614990603,1,0,0),(360257,5,729425875217581271,1,0,0),(360287,5,478833682030541513,1,0,0),(360289,5,215189416104467959,1,0,0),(360293,5,19768998694614347,1,1,1),(360317,5,110200739503717283,1,1,1),(360323,5,278620558037120861,1,0,0),(360337,5,685609960165280935,1,0,0),(360407,5,640842035118297665,1,0,0),(360439,5,110805454132585825,1,1,1),(360457,5,327073471658077855,1,0,0),(360497,5,313172036334417479,1,0,0),(360509,5,447529295971417187,1,0,0),(360589,5,112265586102498739,1,1,2),(360593,5,343149334253499815,1,0,0),(360637,5,344696222466569443,1,0,0),(360649,5,484707200382300511,1,0,0),(360653,5,22632770818936307,1,1,2),(360749,5,253289239993109075,1,0,0),(360769,5,712692265696220887,1,0,0),(360779,5,507012552108636005,1,0,0),(360803,5,409563717666383165,1,0,0),(360817,5,115421101826126215,1,1,4),(360827,5,172794785009537429,1,0,0),(360853,5,754180205926204795,1,0,0),(360863,5,250935318672936713,1,0,0),(360869,5,631254407521129355,1,0,0),(360947,5,93572866542192845,1,0,0),(360953,5,647431945817429519,1,0,0),(360959,5,298979533993657961,1,0,0),(360979,5,591871207997523181,1,0,0),(360989,5,12418349262440003,1,1,1)]
def pmLateBlock314933_52 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(361003,5,637884285566514757,1,0,0),(361013,5,216600594440149019,1,0,0),(361069,5,438368565418179475,1,0,0),(361093,5,763793919880105579,1,0,0),(361183,5,86243848819984969,1,1,2),(361213,5,131073897917435683,1,0,0),(361217,5,253567927005683351,1,0,0),(361219,5,163175544028352221,1,1,2),(361223,5,406779046981493489,1,0,0),(361237,5,399400193341284091,1,0,0),(361279,5,219542809773363625,1,0,0),(361337,5,533245891905387407,1,0,0),(361349,5,718403062134710123,1,0,0),(361357,5,349775824333254835,1,0,0),(361363,5,483628868343329389,1,0,0),(361373,5,218675048638574531,1,0,0),(361409,5,604792152399306071,1,0,0),(361433,5,74564666925972719,1,1,2),(361447,5,533468121862725841,1,0,0),(361463,5,561828805674836321,1,0,0),(361469,5,413235788419000355,1,0,0),(361499,5,761651504412455477,1,0,0),(361507,5,111887955695789053,1,1,2),(361549,5,174417687037694323,1,0,0),(361577,5,538748498423998463,1,0,0),(361637,5,283628865606002315,1,0,0),(361643,5,123456127884294341,1,0,0),(361679,5,229045207101697721,1,0,0),(361687,5,503563923492562753,1,0,0),(361723,5,169048169543080213,1,0,0),(361727,5,415437827408208233,1,0,0),(361763,5,85307985708190973,1,1,1),(361769,5,300488371898411711,1,0,0),(361793,5,171454141382392535,1,0,0),(361799,5,745523732415306545,1,0,0),(361807,5,156649368898586425,1,0,0),(361843,5,747638957848113229,1,0,0),(361877,5,193342951517962619,1,0,0),(361903,5,211552175518273177,1,0,0),(361909,5,521429382002869147,1,0,0),(361919,5,746394308928073769,1,0,0),(361927,5,216770320513313713,1,0,0),(361967,5,132949175698432217,1,0,0),(361973,5,427190321145569243,1,0,0),(361979,5,609353196681625109,1,0,0),(361993,5,218874623846487199,1,0,0)]
def pmLateBlock314933_53 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(362003,5,640694367312294125,1,0,0),(362053,5,240296715593135659,1,0,0),(362059,5,267464294608019557,1,0,0),(362093,5,499212280552986515,1,0,0),(362099,5,533313045024438605,1,0,0),(362107,5,394167771292628629,1,0,0),(362137,5,610830425803508143,1,0,0),(362143,5,658563408542070793,1,0,0),(362147,5,260259515881185917,1,0,0),(362177,5,510386480313669719,1,0,0),(362203,5,622016643166469365,1,0,0),(362213,5,65362812071660747,1,1,1),(362233,5,456419127003443983,1,0,0),(362303,5,119121160286755241,1,0,0),(362309,5,501066466181310251,1,0,0),(362333,5,664549145042160515,1,0,0),(362339,5,180560701060523837,1,0,0),(362347,5,512881615172463493,1,0,0),(362353,5,429036051570526087,1,0,0),(362357,5,689840274206687579,1,0,0),(362393,5,576839312614068911,1,0,0),(362407,5,702840777911462545,1,0,0),(362429,5,117397018064419811,1,0,0),(362443,5,492815273801542117,1,0,0),(362449,5,596267471839696615,1,0,0),(362459,5,526510011300356597,1,0,0),(362473,5,175621055321079679,1,0,0),(362569,5,42646244983409887,1,1,1),(362599,5,298018269897376081,1,0,0),(362633,5,102837472086360863,1,0,0),(362693,5,336672000718352555,1,0,0),(362707,5,220295629852449709,1,0,0),(362717,5,184126082894525699,1,0,0),(362723,5,190741650072633533,1,0,0),(362743,5,5010559495374433,1,1,1),(362753,5,673119653556229271,1,0,0),(362759,5,293214546442283249,1,0,0),(362863,5,386106090808236121,1,0,0),(362903,5,143192691256798721,1,0,0),(362927,5,711404654855157401,1,0,0),(362953,5,698298096399839839,1,0,0),(362969,5,296484823736468207,1,0,0),(362977,5,387359233995312247,1,0,0),(362983,5,239936769382954705,1,0,0),(362987,5,764341773607893509,1,0,0)]
def pmLateBlock314933_54 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(363017,5,117994167961856159,1,0,0),(363019,5,708894942587925541,1,0,0),(363037,5,716536373375239747,1,0,0),(363043,5,114378799832158717,1,0,0),(363047,5,460745618548733201,1,0,0),(363059,5,625258239411751181,1,0,0),(363067,5,618662107764896341,1,0,0),(363149,5,309389476315555763,1,0,0),(363157,5,386395460605759099,1,0,0),(363173,5,341271778509620363,1,0,0),(363179,5,152254640976769733,1,0,0),(363199,5,150971969659070761,1,0,0),(363257,5,597258046568933135,1,0,0),(363269,5,305248314787368683,1,0,0),(363277,5,221349427707559987,1,0,0),(363313,5,174062169526958407,1,0,0),(363317,5,768537067207414043,1,0,0),(363359,5,534273450372517577,1,0,0),(363367,5,22420381537331281,1,1,2),(363373,5,425254095631203475,1,0,0),(363379,5,211749018531797581,1,0,0),(363397,5,656888797924534123,1,0,0),(363403,5,522647158107897253,1,0,0),(363437,5,505800527045831891,1,0,0),(363439,5,715588061665429657,1,0,0),(363463,5,276297888498125233,1,0,0),(363523,5,0,0,0,0),(363529,5,706675752891742879,1,0,0),(363533,5,3396461023277363,1,1,1),(363557,5,270662443909492235,1,0,0),(363569,5,0,0,0,0),(363577,5,641550678370463311,1,0,0),(363589,5,399881907010360363,1,0,0),(363619,5,291856903900502077,1,0,0),(363659,5,520165173922394789,1,0,0),(363677,5,308265277095090371,1,0,0),(363683,5,268591690035529853,1,0,0),(363719,5,304611986319133361,1,0,0),(363757,5,0,0,0,0),(363767,5,0,0,0,0),(363773,5,166350758265067811,1,0,0),(363799,5,448204747341979009,1,0,0),(363809,5,548037050323739063,1,0,0),(363829,5,710511828232659739,1,0,0),(363887,5,478289609712387161,1,0,0),(363947,5,0,0,0,0),(363949,5,714791684060702419,1,0,0),(363967,5,213931089366308905,1,0,0),(363977,5,0,0,0,0),(363989,5,12039054391963067,1,0,0)]
def pmLateBlock314933_55 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(364027,5,663655967058827797,1,0,0),(364069,5,83383113308880907,1,1,1),(364073,5,649322015833873343,1,0,0),(364079,5,743769513497722649,1,0,0),(364103,5,633568928562651185,1,0,0),(364129,5,318857835738940663,1,0,0),(364187,5,345754938023929013,1,0,0),(364193,5,0,0,0,0),(364213,5,193173666541061275,1,0,0),(364223,5,0,0,0,0),(364289,5,0,0,0,0),(364313,5,628883043885313583,1,0,0),(364333,5,404946929646934099,1,0,0),(364349,5,0,0,0,0),(364373,5,0,0,0,0),(364417,5,0,0,0,0),(364423,5,683494134673311601,1,0,0),(364433,5,72768118492363943,1,0,0),(364447,5,0,0,0,0),(364459,5,765887794742313925,1,0,0),(364499,5,514452197109355181,1,0,0),(364513,5,241676527642165879,1,0,0),(364523,5,0,0,0,0),(364537,5,585419911031170063,1,0,0),(364543,5,327691546474688617,1,0,0),(364583,5,246218919585513233,1,0,0),(364607,5,240569710775617193,1,0,0),(364627,5,471961248950828845,1,0,0),(364643,5,0,0,0,0),(364657,5,52460821799065735,1,0,0),(364669,5,41737542028833955,1,1,1),(364699,5,211620774570757813,1,0,0),(364717,5,0,0,0,0),(364739,5,644433275691741341,1,0,0),(364753,5,0,0,0,0),(364759,5,0,0,0,0),(364829,5,0,0,0,0),(364853,5,614951991477724955,1,0,0),(364873,5,0,0,0,0),(364879,5,310435507224058681,1,0,0),(364909,5,0,0,0,0),(364919,5,262934830807312097,1,0,0),(364937,5,313191047005545503,1,0,0),(364943,5,0,0,0,0),(364979,5,0,0,0,0),(364993,5,236758041276160855,1,0,0),(364997,5,456267329338212779,1,0,0)]
def pmLateBlock314933_56 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(365003,5,489478431712993253,1,0,0),(365017,5,256608347052067567,1,0,0),(365039,5,258248306133320921,1,0,0),(365063,5,0,0,0,0),(365069,5,710970637793894195,1,0,0),(365089,5,0,0,0,0),(365119,5,0,0,0,0),(365129,5,0,0,0,0),(365137,5,205490351966950759,1,0,0),(365147,5,0,0,0,0),(365159,5,606796777814676305,1,0,0),(365173,5,0,0,0,0),(365179,5,322797241619254933,1,0,0),(365213,5,131616586196057795,1,0,0),(365249,5,0,0,0,0),(365257,5,0,0,0,0),(365293,5,518817439162137619,1,0,0),(365297,5,132785492942974727,1,0,0),(365327,5,32417391162391289,1,0,0),(365333,5,0,0,0,0),(365357,5,0,0,0,0),(365369,5,0,0,0,0),(365377,5,0,0,0,0),(365419,5,0,0,0,0),(365423,5,0,0,0,0),(365467,5,0,0,0,0),(365473,5,0,0,0,0),(365479,5,6979307504328337,1,1,1),(365489,5,0,0,0,0),(365507,5,0,0,0,0),(365509,5,60179126619020203,1,0,0),(365537,5,0,0,0,0),(365557,5,0,0,0,0),(365567,5,0,0,0,0),(365587,5,444239654745572077,1,0,0),(365627,5,353827393492252757,1,0,0),(365669,5,576753726312757835,1,0,0),(365683,5,0,0,0,0),(365689,5,347907518164296847,1,0,0),(365699,5,0,0,0,0),(365747,5,0,0,0,0),(365749,5,0,0,0,0),(365759,5,0,0,0,0),(365773,5,0,0,0,0),(365797,4,208227406267226827,1,0,0),(365809,4,48236380423725319,1,1,2),(365837,4,383591244105241139,1,0,0),(365839,4,353181433483801849,1,0,0),(365903,4,689849120646494009,1,0,0),(365929,4,374680991737520383,1,0,0),(365969,4,768451885595841191,1,0,0),(365983,4,188316262935867145,1,0,0)]
def pmLateBlock314933_57 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(366013,4,764287825205844451,1,0,0),(366019,4,48255371645306269,1,0,0),(366029,4,259324188533361395,1,0,0),(366053,4,425465868028865483,1,0,0),(366077,4,208593695458798115,1,0,0),(366097,4,734975016909018919,1,0,0),(366103,4,591330578358063745,1,0,0),(366127,4,229512182066568985,1,0,0),(366133,4,241354185802593307,1,0,0),(366139,4,569834985491556949,1,0,0),(366167,4,363131137442197697,1,0,0),(366169,4,371930454013008751,1,0,0),(366173,4,502020052311304835,1,0,0),(366193,4,214743362792951431,1,0,0),(366217,4,676526101290844447,1,0,0),(366239,4,640097829016245257,1,0,0),(366259,4,504650740679845261,1,0,0),(366277,4,270241432386625195,1,0,0),(366287,4,326921192105072825,1,0,0),(366293,4,396670440375508667,1,0,0),(366307,4,767485267064306365,1,0,0),(366313,4,525672024725755519,1,0,0),(366329,4,138530228424471311,1,0,0),(366343,4,547550825044996849,1,0,0),(366347,4,74808112273763621,1,1,2),(366383,4,300587425591579673,1,0,0),(366397,4,423164947912450915,1,0,0),(366419,4,432855416056031789,1,0,0),(366433,4,658327320718325239,1,0,0),(366439,4,431262250832333905,1,0,0),(366463,4,614547010474773481,1,0,0),(366467,4,537256191297266525,1,0,0),(366497,4,38174076994342967,1,0,0),(366517,4,352672004103734683,1,0,0),(366547,4,748770179623997101,1,0,0),(366593,4,671918998661282711,1,0,0),(366599,4,479758112619115505,1,0,0),(366607,4,631426732788589561,1,0,0),(366677,4,351223745580245051,1,0,0),(366683,4,9606026876114549,1,1,2),(366697,4,161220731975551999,1,0,0),(366713,4,566294940287981711,1,0,0),(366727,4,583234040969670769,1,0,0),(366733,4,352969524668972467,1,0,0),(366853,4,646166814450257131,1,0,0),(366859,4,319639054017095461,1,0,0),(366869,4,581884540189302011,1,0,0),(366889,4,25781766408822463,1,0,0),(366907,4,707409711080843605,1,0,0),(366917,4,562505189387120939,1,0,0),(366923,4,381348399030719333,1,0,0),(366953,4,527131932241016063,1,0,0),(366973,4,206709015702607267,1,0,0)]
def pmLateBlock314933_58 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(367007,4,538382863440448265,1,0,0),(367019,4,323988346555096517,1,0,0),(367027,4,160260132156900493,1,0,0),(367033,4,566434544822939599,1,0,0),(367049,4,556531438011277919,1,0,0),(367069,4,679295417816174083,1,0,0),(367097,4,206071944112352783,1,0,0),(367127,4,665981651610553985,1,0,0),(367139,4,448520463905735165,1,0,0),(367163,4,774976350546526805,1,0,0),(367219,4,468553086615319885,1,0,0),(367229,4,407142682204513955,1,0,0),(367243,4,596119645926369445,1,0,0),(367259,4,405945379264181429,1,0,0),(367273,4,0,0,0,0),(367307,4,228869438481771749,1,0,0),(367309,4,164185426551179251,1,0,0),(367313,4,648048097932083687,1,0,0),(367357,4,545864722558795555,1,0,0),(367369,4,0,0,0,0),(367397,4,615399217299688715,1,0,0),(367427,4,263536575871427357,1,0,0),(367453,4,356012309139591043,1,0,0),(367457,4,0,0,0,0),(367469,4,0,0,0,0),(367519,4,508686050330093833,1,0,0),(367547,4,0,0,0,0),(367573,4,676596652057467835,1,0,0),(367597,4,532922243492738323,1,0,0),(367603,4,222666376126115533,1,0,0),(367637,4,0,0,0,0),(367649,4,349225649594304695,1,0,0),(367663,4,415789667940881689,1,0,0),(367673,4,583581621033135695,1,0,0),(367687,4,247871014579981873,1,0,0),(367699,4,451828066390169389,1,0,0),(367733,4,99217447505706587,1,0,0),(367777,4,371177856014720311,1,0,0),(367789,4,429928120447364563,1,0,0),(367819,4,768075725738866405,1,0,0),(367849,4,278342412962798719,1,0,0),(367853,4,0,0,0,0),(367867,4,370608415764474133,1,0,0),(367883,4,0,0,0,0),(367889,4,776282669135189543,1,0,0),(367909,4,684428277776178955,1,0,0),(367957,4,0,0,0,0)]
def pmLateBlock314933_59 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(368029,4,48251248553466307,1,1,2),(368059,4,340274859275102677,1,0,0),(368083,4,130244036588076205,1,0,0),(368099,4,0,0,0,0),(368107,4,0,0,0,0),(368129,4,151359633010274711,1,0,0),(368149,4,777126113787265531,1,0,0),(368153,4,320065302774490415,1,0,0),(368189,4,0,0,0,0),(368197,4,379736771201650219,1,0,0),(368227,4,688713402914416189,1,0,0),(368233,4,706877034171703807,1,0,0),(368273,4,429912359361135527,1,0,0),(368279,4,278950055578314497,1,0,0),(368287,4,455245327837585417,1,0,0),(368293,4,0,0,0,0),(368323,4,486566823003628189,1,0,0),(368359,4,0,0,0,0),(368363,4,88958523850608389,1,0,0),(368399,4,308801883412768505,1,0,0),(368443,4,595145431846346581,1,0,0),(368507,4,0,0,0,0),(368513,4,224023544754048791,1,0,0),(368539,4,0,0,0,0),(368597,4,416746047161538491,1,0,0),(368609,4,0,0,0,0),(368633,4,685197342243058703,1,0,0),(368647,4,168421508758927345,1,0,0),(368653,4,359793817849218355,1,0,0),(368689,4,492861282665666119,1,0,0),(368717,4,347372894710084979,1,0,0),(368729,4,160141606462784879,1,0,0),(368737,4,207710669605676791,1,0,0),(368773,4,211238360063532139,1,0,0),(368783,4,0,0,0,0),(368833,4,382350173964124759,1,0,0),(368857,4,131971574159110639,1,0,0),(368899,4,0,0,0,0),(368939,4,322440694604603717,1,0,0),(368947,4,0,0,0,0)]
def pmLateBlock314933_60 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(369007,4,0,0,0,0),(369023,4,0,0,0,0),(369029,4,100443597147444587,1,0,0),(369067,4,420191104110288325,1,0,0),(369077,4,308156555387195291,1,0,0),(369079,4,0,0,0,0),(369119,4,0,0,0,0),(369133,4,0,0,0,0),(369137,4,216136574845015559,1,0,0),(369143,4,0,0,0,0),(369169,4,0,0,0,0),(369197,4,0,0,0,0),(369247,4,0,0,0,0),(369253,4,0,0,0,0),(369263,4,691500464736472409,1,0,0),(369269,4,257851904480724059,1,0,0),(369283,4,569731760557998685,1,0,0),(369319,4,393899402031943057,1,0,0),(369353,4,0,0,0,0),(369407,4,759456706321403753,1,0,0),(369469,4,0,0,0,0),(369487,4,0,0,0,0),(369539,4,0,0,0,0),(369553,4,0,0,0,0),(369637,4,0,0,0,0),(369647,4,0,0,0,0),(369659,4,0,0,0,0),(369673,4,547807649326346911,1,0,0),(369703,4,0,0,0,0),(369709,4,708582780720489811,1,0,0),(369739,4,152185316048880229,1,0,0),(369793,4,0,0,0,0),(369827,4,0,0,0,0),(369829,4,0,0,0,0),(369833,4,0,0,0,0),(369877,4,0,0,0,0),(369893,4,0,0,0,0),(369913,4,0,0,0,0),(369917,4,0,0,0,0),(369947,4,0,0,0,0),(369959,4,0,0,0,0),(369983,4,0,0,0,0),(369997,4,0,0,0,0)]
def pmLateBlock314933_61 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(370003,4,0,0,0,0),(370009,4,441103502186566255,1,0,0),(370033,4,0,0,0,0),(370057,4,0,0,0,0),(370067,4,0,0,0,0),(370103,4,0,0,0,0),(370159,4,0,0,0,0),(370169,4,0,0,0,0),(370193,4,107490097561626407,1,0,0),(370199,4,530746812798164609,1,0,0),(370207,4,0,0,0,0),(370213,4,0,0,0,0),(370247,4,0,0,0,0),(370373,4,0,0,0,0),(370387,4,178617317252316589,1,0,0),(370423,4,237299468119551073,1,0,0),(370439,4,0,0,0,0),(370463,4,12228680385875081,1,0,0),(370477,4,0,0,0,0),(370493,4,0,0,0,0),(370529,4,0,0,0,0),(370537,4,0,0,0,0),(370547,4,0,0,0,0),(370597,4,0,0,0,0),(370603,4,0,0,0,0),(370613,4,0,0,0,0),(370619,4,0,0,0,0),(370663,4,0,0,0,0),(370673,4,0,0,0,0),(370687,4,0,0,0,0),(370723,4,0,0,0,0),(370759,4,368708007614578225,1,0,0),(370793,4,0,0,0,0),(370813,4,0,0,0,0),(370837,4,0,0,0,0),(370873,4,0,0,0,0),(370879,4,427484768917914409,1,0,0),(370883,4,0,0,0,0),(370897,4,0,0,0,0),(370919,4,0,0,0,0),(370949,4,0,0,0,0)]
def pmLateBlock314933_62 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(371027,4,0,0,0,0),(371069,4,0,0,0,0),(371083,4,0,0,0,0),(371087,4,0,0,0,0),(371143,4,0,0,0,0),(371153,4,0,0,0,0),(371177,4,0,0,0,0),(371179,4,0,0,0,0),(371213,4,0,0,0,0),(371227,4,0,0,0,0),(371233,4,0,0,0,0),(371237,4,0,0,0,0),(371249,4,0,0,0,0),(371257,4,0,0,0,0),(371299,4,0,0,0,0),(371303,4,0,0,0,0),(371339,4,0,0,0,0),(371353,4,0,0,0,0),(371359,4,0,0,0,0),(371383,4,0,0,0,0),(371387,4,0,0,0,0),(371389,4,0,0,0,0),(371417,4,0,0,0,0),(371447,4,0,0,0,0),(371453,4,0,0,0,0),(371479,4,0,0,0,0),(371509,4,0,0,0,0),(371513,4,0,0,0,0),(371549,4,0,0,0,0),(371573,4,0,0,0,0),(371587,4,0,0,0,0),(371627,4,0,0,0,0),(371633,4,0,0,0,0),(371639,4,0,0,0,0),(371663,4,0,0,0,0),(371669,4,0,0,0,0),(371699,4,0,0,0,0),(371719,4,0,0,0,0),(371737,4,0,0,0,0),(371779,4,0,0,0,0),(371797,4,0,0,0,0),(371837,4,0,0,0,0),(371843,4,0,0,0,0),(371857,4,0,0,0,0),(371873,4,0,0,0,0),(371927,4,0,0,0,0),(371929,4,0,0,0,0),(371957,4,0,0,0,0)]
def pmLateBlock314933_63 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(372013,4,0,0,0,0),(372049,4,0,0,0,0),(372059,4,0,0,0,0),(372067,4,0,0,0,0),(372137,4,0,0,0,0),(372167,4,0,0,0,0),(372173,4,0,0,0,0),(372179,4,0,0,0,0),(372223,4,0,0,0,0),(372263,4,0,0,0,0),(372269,4,0,0,0,0),(372277,4,0,0,0,0),(372293,4,0,0,0,0),(372299,4,0,0,0,0),(372313,4,0,0,0,0),(372353,4,0,0,0,0),(372367,4,0,0,0,0),(372377,4,0,0,0,0),(372397,4,0,0,0,0),(372409,4,0,0,0,0),(372413,4,0,0,0,0),(372473,4,0,0,0,0),(372497,4,0,0,0,0),(372523,4,0,0,0,0),(372539,4,0,0,0,0),(372607,4,0,0,0,0),(372613,4,0,0,0,0),(372629,4,0,0,0,0),(372637,4,0,0,0,0),(372677,4,0,0,0,0),(372689,4,0,0,0,0),(372707,4,0,0,0,0),(372719,4,0,0,0,0),(372733,4,0,0,0,0),(372763,4,0,0,0,0),(372769,4,0,0,0,0),(372773,4,0,0,0,0),(372797,4,0,0,0,0),(372803,4,0,0,0,0),(372809,4,0,0,0,0),(372817,4,0,0,0,0),(372829,4,0,0,0,0),(372833,4,0,0,0,0),(372839,4,0,0,0,0),(372847,4,0,0,0,0),(372859,4,0,0,0,0),(372917,4,0,0,0,0),(372943,4,0,0,0,0),(372973,4,0,0,0,0),(372979,4,0,0,0,0)]
def pmLateBlock314933_64 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(373007,4,0,0,0,0),(373019,4,0,0,0,0),(373049,4,0,0,0,0),(373063,4,0,0,0,0),(373127,4,0,0,0,0),(373187,4,0,0,0,0),(373193,4,0,0,0,0),(373207,4,0,0,0,0),(373229,4,0,0,0,0),(373273,4,0,0,0,0),(373327,4,0,0,0,0),(373343,4,0,0,0,0),(373349,4,0,0,0,0),(373357,4,0,0,0,0),(373363,4,0,0,0,0),(373379,4,0,0,0,0),(373393,4,0,0,0,0),(373447,4,0,0,0,0),(373453,4,0,0,0,0),(373459,4,0,0,0,0),(373463,4,0,0,0,0),(373487,4,0,0,0,0),(373489,4,0,0,0,0),(373517,4,0,0,0,0),(373567,4,0,0,0,0),(373613,4,0,0,0,0),(373649,4,0,0,0,0),(373657,4,0,0,0,0),(373669,4,0,0,0,0),(373693,4,0,0,0,0),(373753,4,0,0,0,0),(373757,4,0,0,0,0),(373777,4,0,0,0,0),(373783,4,0,0,0,0),(373823,4,0,0,0,0),(373837,4,0,0,0,0),(373859,4,0,0,0,0),(373903,4,0,0,0,0),(373909,4,0,0,0,0),(373937,4,0,0,0,0),(373943,4,0,0,0,0),(373963,4,0,0,0,0),(373987,4,0,0,0,0),(373999,4,0,0,0,0)]
def pmLateBlock314933_68 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(377717,4,0,0,0,0),(377737,4,0,0,0,0),(377779,4,0,0,0,0),(377789,4,0,0,0,0),(377809,4,0,0,0,0),(377827,4,0,0,0,0),(377843,3,0,0,0,0),(377873,3,0,0,0,0),(377887,3,0,0,0,0),(377963,3,0,0,0,0),(377999,3,0,0,0,0)]
def pmLateBlock314933_69 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(378019,3,0,0,0,0),(378023,3,0,0,0,0),(378083,3,0,0,0,0),(378089,3,0,0,0,0),(378137,3,0,0,0,0),(378149,3,0,0,0,0),(378163,3,0,0,0,0),(378167,3,0,0,0,0),(378179,3,0,0,0,0),(378193,3,0,0,0,0),(378223,3,0,0,0,0),(378229,3,0,0,0,0),(378269,3,0,0,0,0),(378277,3,0,0,0,0),(378283,3,0,0,0,0),(378317,3,0,0,0,0),(378353,3,0,0,0,0),(378439,3,0,0,0,0),(378467,3,0,0,0,0),(378493,3,0,0,0,0),(378503,3,0,0,0,0),(378509,3,0,0,0,0),(378523,3,0,0,0,0),(378559,3,0,0,0,0),(378569,3,0,0,0,0),(378583,3,0,0,0,0),(378593,3,0,0,0,0),(378619,3,0,0,0,0),(378629,3,0,0,0,0),(378667,3,0,0,0,0),(378683,3,0,0,0,0),(378713,3,0,0,0,0),(378739,3,0,0,0,0),(378779,3,0,0,0,0),(378793,3,0,0,0,0),(378809,3,0,0,0,0),(378817,3,0,0,0,0),(378823,3,0,0,0,0),(378893,3,0,0,0,0),(378919,3,0,0,0,0),(378929,3,0,0,0,0),(378949,3,0,0,0,0),(378977,3,0,0,0,0),(378997,3,0,0,0,0)]
def pmLateBlock314933_70 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(379007,3,0,0,0,0),(379013,3,0,0,0,0),(379033,3,0,0,0,0),(379039,3,0,0,0,0),(379073,3,0,0,0,0),(379087,3,0,0,0,0),(379097,3,0,0,0,0),(379123,3,0,0,0,0),(379133,3,0,0,0,0),(379147,3,0,0,0,0),(379157,3,0,0,0,0),(379187,3,0,0,0,0),(379189,3,0,0,0,0),(379199,3,0,0,0,0),(379207,3,0,0,0,0),(379273,3,0,0,0,0),(379277,3,0,0,0,0),(379283,3,0,0,0,0),(379307,3,0,0,0,0),(379319,3,0,0,0,0),(379333,3,0,0,0,0),(379343,3,0,0,0,0),(379369,3,0,0,0,0),(379397,3,0,0,0,0),(379417,3,0,0,0,0),(379433,3,0,0,0,0),(379439,3,0,0,0,0),(379459,3,0,0,0,0),(379549,3,0,0,0,0),(379573,3,0,0,0,0),(379579,3,0,0,0,0),(379607,3,0,0,0,0),(379633,3,0,0,0,0),(379649,3,0,0,0,0),(379663,3,0,0,0,0),(379679,3,0,0,0,0),(379693,3,0,0,0,0),(379699,3,0,0,0,0),(379703,3,0,0,0,0),(379727,3,0,0,0,0),(379777,3,0,0,0,0),(379787,3,0,0,0,0),(379817,3,0,0,0,0),(379837,3,0,0,0,0),(379853,3,0,0,0,0),(379859,3,0,0,0,0),(379889,3,0,0,0,0),(379903,3,0,0,0,0),(379909,3,0,0,0,0),(379913,3,0,0,0,0),(379927,3,0,0,0,0),(379963,3,0,0,0,0),(379979,3,0,0,0,0),(379993,3,0,0,0,0),(379997,3,0,0,0,0),(379999,3,0,0,0,0)]
def pmLateBlock314933_71 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(380047,3,0,0,0,0),(380117,3,0,0,0,0),(380147,3,0,0,0,0),(380179,3,0,0,0,0),(380189,3,0,0,0,0),(380197,3,0,0,0,0),(380203,3,0,0,0,0),(380207,3,0,0,0,0),(380267,3,0,0,0,0),(380299,3,0,0,0,0),(380309,3,0,0,0,0),(380327,3,0,0,0,0),(380329,3,0,0,0,0),(380333,3,0,0,0,0),(380363,3,0,0,0,0),(380377,3,0,0,0,0),(380383,3,0,0,0,0)]
def pmScan3LateData314933 : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := [[],[],[],[],pmLateBlock314933_4,pmLateBlock314933_5,pmLateBlock314933_6,pmLateBlock314933_7,pmLateBlock314933_8,pmLateBlock314933_9,pmLateBlock314933_10,pmLateBlock314933_11,pmLateBlock314933_12,pmLateBlock314933_13,pmLateBlock314933_14,pmLateBlock314933_15,pmLateBlock314933_16,pmLateBlock314933_17,pmLateBlock314933_18,pmLateBlock314933_19,pmLateBlock314933_20,pmLateBlock314933_21,pmLateBlock314933_22,pmLateBlock314933_23,pmLateBlock314933_24,pmLateBlock314933_25,pmLateBlock314933_26,pmLateBlock314933_27,pmLateBlock314933_28,pmLateBlock314933_29,pmLateBlock314933_30,pmLateBlock314933_31,pmLateBlock314933_32,pmLateBlock314933_33,pmLateBlock314933_34,pmLateBlock314933_35,pmLateBlock314933_36,pmLateBlock314933_37,pmLateBlock314933_38,pmLateBlock314933_39,pmLateBlock314933_40,pmLateBlock314933_41,pmLateBlock314933_42,pmLateBlock314933_43,pmLateBlock314933_44,pmLateBlock314933_45,pmLateBlock314933_46,pmLateBlock314933_47,pmLateBlock314933_48,pmLateBlock314933_49,pmLateBlock314933_50,pmLateBlock314933_51,pmLateBlock314933_52,pmLateBlock314933_53,pmLateBlock314933_54,pmLateBlock314933_55,pmLateBlock314933_56,pmLateBlock314933_57,pmLateBlock314933_58,pmLateBlock314933_59,pmLateBlock314933_60,pmLateBlock314933_61,pmLateBlock314933_62,pmLateBlock314933_63,pmLateBlock314933_64,[],[],[],pmLateBlock314933_68,pmLateBlock314933_69,pmLateBlock314933_70,pmLateBlock314933_71,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_4 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 4 pmScan3LateData314933[4]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_5 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 5 pmScan3LateData314933[5]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_6 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 6 pmScan3LateData314933[6]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_7 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 7 pmScan3LateData314933[7]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_8 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 8 pmScan3LateData314933[8]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_9 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 9 pmScan3LateData314933[9]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_10 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 10 pmScan3LateData314933[10]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_11 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 11 pmScan3LateData314933[11]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_12 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 12 pmScan3LateData314933[12]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_13 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 13 pmScan3LateData314933[13]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_14 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 14 pmScan3LateData314933[14]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_15 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 15 pmScan3LateData314933[15]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_16 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 16 pmScan3LateData314933[16]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_17 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 17 pmScan3LateData314933[17]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_18 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 18 pmScan3LateData314933[18]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_19 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 19 pmScan3LateData314933[19]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_20 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 20 pmScan3LateData314933[20]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_21 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 21 pmScan3LateData314933[21]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_22 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 22 pmScan3LateData314933[22]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_23 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 23 pmScan3LateData314933[23]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_24 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 24 pmScan3LateData314933[24]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_25 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 25 pmScan3LateData314933[25]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_26 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 26 pmScan3LateData314933[26]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_27 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 27 pmScan3LateData314933[27]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_28 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 28 pmScan3LateData314933[28]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_29 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 29 pmScan3LateData314933[29]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_30 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 30 pmScan3LateData314933[30]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_31 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 31 pmScan3LateData314933[31]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_32 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 32 pmScan3LateData314933[32]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_33 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 33 pmScan3LateData314933[33]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_34 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 34 pmScan3LateData314933[34]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_35 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 35 pmScan3LateData314933[35]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_36 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 36 pmScan3LateData314933[36]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_37 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 37 pmScan3LateData314933[37]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_38 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 38 pmScan3LateData314933[38]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_39 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 39 pmScan3LateData314933[39]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_40 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 40 pmScan3LateData314933[40]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_41 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 41 pmScan3LateData314933[41]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_42 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 42 pmScan3LateData314933[42]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_43 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 43 pmScan3LateData314933[43]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_44 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 44 pmScan3LateData314933[44]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_45 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 45 pmScan3LateData314933[45]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_46 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 46 pmScan3LateData314933[46]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_47 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 47 pmScan3LateData314933[47]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_48 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 48 pmScan3LateData314933[48]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_49 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 49 pmScan3LateData314933[49]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_50 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 50 pmScan3LateData314933[50]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_51 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 51 pmScan3LateData314933[51]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_52 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 52 pmScan3LateData314933[52]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_53 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 53 pmScan3LateData314933[53]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_54 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 54 pmScan3LateData314933[54]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_55 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 55 pmScan3LateData314933[55]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_56 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 56 pmScan3LateData314933[56]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_57 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 57 pmScan3LateData314933[57]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_58 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 58 pmScan3LateData314933[58]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_59 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 59 pmScan3LateData314933[59]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_60 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 60 pmScan3LateData314933[60]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_61 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 61 pmScan3LateData314933[61]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_62 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 62 pmScan3LateData314933[62]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_63 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 63 pmScan3LateData314933[63]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_64 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 64 pmScan3LateData314933[64]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_68 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 68 pmScan3LateData314933[68]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_69 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 69 pmScan3LateData314933[69]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_70 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 70 pmScan3LateData314933[70]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933_71 : pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 71 pmScan3LateData314933[71]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314933All (i : ℕ) (ha : BlueP411SparseU.scan3Allowed i) :
    pmScan3ResidualBlockCert pmScan3SharedUAt 314933 397274 i pmScan3LateData314933[i]! := by
  unfold BlueP411SparseU.scan3Allowed at ha
  by_cases hh36 : i<36
  ·
    by_cases hh20 : i<20
    ·
      by_cases hh12 : i<12
      ·
        by_cases hh8 : i<8
        ·
          by_cases hh6 : i<6
          ·
            by_cases hh5 : i<5
            ·
              have he : i=4 := by omega
              subst i
              exact pmScan3LateCert314933_4
            ·
              have he : i=5 := by omega
              subst i
              exact pmScan3LateCert314933_5
          ·
            by_cases hh7 : i<7
            ·
              have he : i=6 := by omega
              subst i
              exact pmScan3LateCert314933_6
            ·
              have he : i=7 := by omega
              subst i
              exact pmScan3LateCert314933_7
        ·
          by_cases hh10 : i<10
          ·
            by_cases hh9 : i<9
            ·
              have he : i=8 := by omega
              subst i
              exact pmScan3LateCert314933_8
            ·
              have he : i=9 := by omega
              subst i
              exact pmScan3LateCert314933_9
          ·
            by_cases hh11 : i<11
            ·
              have he : i=10 := by omega
              subst i
              exact pmScan3LateCert314933_10
            ·
              have he : i=11 := by omega
              subst i
              exact pmScan3LateCert314933_11
      ·
        by_cases hh16 : i<16
        ·
          by_cases hh14 : i<14
          ·
            by_cases hh13 : i<13
            ·
              have he : i=12 := by omega
              subst i
              exact pmScan3LateCert314933_12
            ·
              have he : i=13 := by omega
              subst i
              exact pmScan3LateCert314933_13
          ·
            by_cases hh15 : i<15
            ·
              have he : i=14 := by omega
              subst i
              exact pmScan3LateCert314933_14
            ·
              have he : i=15 := by omega
              subst i
              exact pmScan3LateCert314933_15
        ·
          by_cases hh18 : i<18
          ·
            by_cases hh17 : i<17
            ·
              have he : i=16 := by omega
              subst i
              exact pmScan3LateCert314933_16
            ·
              have he : i=17 := by omega
              subst i
              exact pmScan3LateCert314933_17
          ·
            by_cases hh19 : i<19
            ·
              have he : i=18 := by omega
              subst i
              exact pmScan3LateCert314933_18
            ·
              have he : i=19 := by omega
              subst i
              exact pmScan3LateCert314933_19
    ·
      by_cases hh28 : i<28
      ·
        by_cases hh24 : i<24
        ·
          by_cases hh22 : i<22
          ·
            by_cases hh21 : i<21
            ·
              have he : i=20 := by omega
              subst i
              exact pmScan3LateCert314933_20
            ·
              have he : i=21 := by omega
              subst i
              exact pmScan3LateCert314933_21
          ·
            by_cases hh23 : i<23
            ·
              have he : i=22 := by omega
              subst i
              exact pmScan3LateCert314933_22
            ·
              have he : i=23 := by omega
              subst i
              exact pmScan3LateCert314933_23
        ·
          by_cases hh26 : i<26
          ·
            by_cases hh25 : i<25
            ·
              have he : i=24 := by omega
              subst i
              exact pmScan3LateCert314933_24
            ·
              have he : i=25 := by omega
              subst i
              exact pmScan3LateCert314933_25
          ·
            by_cases hh27 : i<27
            ·
              have he : i=26 := by omega
              subst i
              exact pmScan3LateCert314933_26
            ·
              have he : i=27 := by omega
              subst i
              exact pmScan3LateCert314933_27
      ·
        by_cases hh32 : i<32
        ·
          by_cases hh30 : i<30
          ·
            by_cases hh29 : i<29
            ·
              have he : i=28 := by omega
              subst i
              exact pmScan3LateCert314933_28
            ·
              have he : i=29 := by omega
              subst i
              exact pmScan3LateCert314933_29
          ·
            by_cases hh31 : i<31
            ·
              have he : i=30 := by omega
              subst i
              exact pmScan3LateCert314933_30
            ·
              have he : i=31 := by omega
              subst i
              exact pmScan3LateCert314933_31
        ·
          by_cases hh34 : i<34
          ·
            by_cases hh33 : i<33
            ·
              have he : i=32 := by omega
              subst i
              exact pmScan3LateCert314933_32
            ·
              have he : i=33 := by omega
              subst i
              exact pmScan3LateCert314933_33
          ·
            by_cases hh35 : i<35
            ·
              have he : i=34 := by omega
              subst i
              exact pmScan3LateCert314933_34
            ·
              have he : i=35 := by omega
              subst i
              exact pmScan3LateCert314933_35
  ·
    by_cases hh52 : i<52
    ·
      by_cases hh44 : i<44
      ·
        by_cases hh40 : i<40
        ·
          by_cases hh38 : i<38
          ·
            by_cases hh37 : i<37
            ·
              have he : i=36 := by omega
              subst i
              exact pmScan3LateCert314933_36
            ·
              have he : i=37 := by omega
              subst i
              exact pmScan3LateCert314933_37
          ·
            by_cases hh39 : i<39
            ·
              have he : i=38 := by omega
              subst i
              exact pmScan3LateCert314933_38
            ·
              have he : i=39 := by omega
              subst i
              exact pmScan3LateCert314933_39
        ·
          by_cases hh42 : i<42
          ·
            by_cases hh41 : i<41
            ·
              have he : i=40 := by omega
              subst i
              exact pmScan3LateCert314933_40
            ·
              have he : i=41 := by omega
              subst i
              exact pmScan3LateCert314933_41
          ·
            by_cases hh43 : i<43
            ·
              have he : i=42 := by omega
              subst i
              exact pmScan3LateCert314933_42
            ·
              have he : i=43 := by omega
              subst i
              exact pmScan3LateCert314933_43
      ·
        by_cases hh48 : i<48
        ·
          by_cases hh46 : i<46
          ·
            by_cases hh45 : i<45
            ·
              have he : i=44 := by omega
              subst i
              exact pmScan3LateCert314933_44
            ·
              have he : i=45 := by omega
              subst i
              exact pmScan3LateCert314933_45
          ·
            by_cases hh47 : i<47
            ·
              have he : i=46 := by omega
              subst i
              exact pmScan3LateCert314933_46
            ·
              have he : i=47 := by omega
              subst i
              exact pmScan3LateCert314933_47
        ·
          by_cases hh50 : i<50
          ·
            by_cases hh49 : i<49
            ·
              have he : i=48 := by omega
              subst i
              exact pmScan3LateCert314933_48
            ·
              have he : i=49 := by omega
              subst i
              exact pmScan3LateCert314933_49
          ·
            by_cases hh51 : i<51
            ·
              have he : i=50 := by omega
              subst i
              exact pmScan3LateCert314933_50
            ·
              have he : i=51 := by omega
              subst i
              exact pmScan3LateCert314933_51
    ·
      by_cases hh60 : i<60
      ·
        by_cases hh56 : i<56
        ·
          by_cases hh54 : i<54
          ·
            by_cases hh53 : i<53
            ·
              have he : i=52 := by omega
              subst i
              exact pmScan3LateCert314933_52
            ·
              have he : i=53 := by omega
              subst i
              exact pmScan3LateCert314933_53
          ·
            by_cases hh55 : i<55
            ·
              have he : i=54 := by omega
              subst i
              exact pmScan3LateCert314933_54
            ·
              have he : i=55 := by omega
              subst i
              exact pmScan3LateCert314933_55
        ·
          by_cases hh58 : i<58
          ·
            by_cases hh57 : i<57
            ·
              have he : i=56 := by omega
              subst i
              exact pmScan3LateCert314933_56
            ·
              have he : i=57 := by omega
              subst i
              exact pmScan3LateCert314933_57
          ·
            by_cases hh59 : i<59
            ·
              have he : i=58 := by omega
              subst i
              exact pmScan3LateCert314933_58
            ·
              have he : i=59 := by omega
              subst i
              exact pmScan3LateCert314933_59
      ·
        by_cases hh64 : i<64
        ·
          by_cases hh62 : i<62
          ·
            by_cases hh61 : i<61
            ·
              have he : i=60 := by omega
              subst i
              exact pmScan3LateCert314933_60
            ·
              have he : i=61 := by omega
              subst i
              exact pmScan3LateCert314933_61
          ·
            by_cases hh63 : i<63
            ·
              have he : i=62 := by omega
              subst i
              exact pmScan3LateCert314933_62
            ·
              have he : i=63 := by omega
              subst i
              exact pmScan3LateCert314933_63
        ·
          by_cases hh69 : i<69
          ·
            by_cases hh68 : i<68
            ·
              have he : i=64 := by omega
              subst i
              exact pmScan3LateCert314933_64
            ·
              have he : i=68 := by omega
              subst i
              exact pmScan3LateCert314933_68
          ·
            by_cases hh70 : i<70
            ·
              have he : i=69 := by omega
              subst i
              exact pmScan3LateCert314933_69
            ·
              by_cases hh71 : i<71
              ·
                have he : i=70 := by omega
                subst i
                exact pmScan3LateCert314933_70
              ·
                have he : i=71 := by omega
                subst i
                exact pmScan3LateCert314933_71

def pmLateBlock314953_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmLateBlock314953_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(314957,42,15461014793410135,1,10,72604510652451),(314983,42,226622679040013213,1,9,1203700270145),(314989,42,558142221318880247,1,9,1136053519394)]
def pmLateBlock314953_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(315013,42,483055273856978159,1,9,2234524928033),(315037,42,661710297220156775,1,9,1136053519395),(315047,42,136814099422088413,1,9,1170417452098),(315059,42,478403658506457769,1,9,2268886763617),(315067,42,244808190483600209,1,9,1136053519394),(315083,41,332003538289366561,1,9,1273494570050),(315097,41,239439865989875363,1,9,1169342628929),(315103,41,163579597687085621,1,10,36388073407553),(315109,41,436245401806660559,1,9,2234524928033),(315179,41,191879898827276545,1,9,2303279009857),(315193,41,514878575374246019,1,9,2234524928033),(315199,41,134327682892901909,1,9,1137127261218),(315223,41,384998933015176013,1,9,1136053519397),(315247,41,283832446613398277,1,9,2234524928033),(315257,41,414383730497440195,1,9,1170414306373),(315269,41,310980889480505839,1,9,1171489096930),(315313,40,292582326766963355,1,9,1169340531777),(315349,40,382648207610368511,1,9,1169340531809),(315373,40,299748373805694839,1,9,1169341580385),(315377,40,308777573898155995,1,9,2268919269441),(315409,40,170475366667014779,1,9,1169341580385),(315437,40,129239309922333367,1,9,2238819928098),(315467,40,382755179974089121,1,9,3368397342785),(315493,40,200739117818826575,1,9,7732116621345),(315517,40,203755859366649287,1,9,2234524928033),(315527,40,286105526490969661,1,9,4434621990946),(315529,40,272008677303955475,1,9,1341139223617),(315559,39,8679554745312989,1,9,1137127261218),(315569,39,499488160469827483,1,8,69896013889),(315593,39,168095990293811539,1,9,2268886763681),(315599,39,370441728797145061,1,9,3336184104994),(315613,39,339945302501343911,1,9,1203701318721),(315643,39,397139095999483025,1,9,1136053552164),(315677,39,55755528017034727,1,9,1171488048290),(315697,39,660735298936928795,1,8,35535226913),(315703,39,628748076849334445,1,8,69828904001),(315739,39,217857305129577329,1,9,1169342629025),(315779,39,62437989508480057,1,9,1204777190466),(315803,39,409550772446192305,1,8,36609067043),(315829,38,566514477908809823,1,8,69828904001),(315857,38,666971856326467387,1,8,69862459585),(315893,38,39724385822369695,1,9,4467942524993),(315899,38,285829340923984273,1,9,1170414339139),(315937,38,78783336205896395,1,9,2234558482465),(315949,38,234697740805692599,1,9,2234524928033),(315977,38,455460463070263507,1,8,71976420482)]
def pmLateBlock314953_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(316003,38,213314099616313241,1,8,36541891618),(316033,38,172072173040635563,1,8,104188642369),(316067,38,508543631169342169,1,8,104222198849),(316073,38,373063656740441779,1,8,71977469090),(316087,37,225607047524495405,1,8,35568781345),(316097,37,93132896124924907,1,9,2236672444450),(316109,37,245207691130179799,1,8,71977469122),(316133,37,123285553119487951,1,9,1204775093314),(316139,37,6286415037375937,1,9,1307854308418),(316153,37,643768662890113859,1,8,69829952641),(316189,37,7372452481542119,1,9,2234524928033),(316193,37,559486562664898507,1,8,71976486050),(316213,37,587331425751950303,1,8,35635891233),(316223,37,530111882193723925,1,8,69929568321),(316243,37,110182638974810825,1,8,69828904001),(316259,37,605865121671537817,1,8,36575448098),(316297,37,92965511204445971,1,8,36541924386),(316339,37,321102794105811881,1,8,69828904065),(316343,37,240417254205478189,1,8,71977469026),(316363,37,98998947357579041,1,8,104191788097),(316403,36,218479093481623273,1,8,105262416963),(316423,36,587153809661245373,1,8,104188642369),(316439,36,583536385445769997,1,8,104223247425),(316453,36,27149605877537807,1,8,37615666210),(316469,36,663520666507493599,1,8,69863508065),(316493,36,444155003005293655,1,8,36609067043),(316507,36,510819095300903537,1,8,35501672481),(316567,36,265299845107078541,1,8,36542022690),(316577,36,422497316190125899,1,8,139622155330),(316633,36,44118783708316835,1,8,36541924389),(316637,36,44809321366816423,1,8,36575447074),(316649,36,414348271822768627,1,7,2215709730),(316663,35,342574607739229037,1,8,35501672481),(316697,35,415746454073777635,1,8,70902678597),(316699,35,435579960899541041,1,8,69828904033),(316703,35,492383140602271093,1,7,2249265188),(316717,35,613332002464220087,1,7,5403378722),(316753,35,272423172902017211,1,8,35501673505),(316759,35,494669744606935373,1,7,1109427265),(316769,35,581754034528050955,1,7,2183201859),(316777,35,185163215723146355,1,8,36541891627),(316783,35,553906193915353349,1,7,1110475937),(316817,35,646839294141642235,1,7,2183201859),(316819,35,373772409001693193,1,8,36541924388),(316847,35,475374763250540101,1,7,1142982721),(316853,35,39952799651302495,1,8,36609067043),(316859,35,439605657897940561,1,8,71976453250),(316879,35,35432568064381157,1,8,35501675553),(316903,35,203126159783112989,1,8,35501672481),(316907,35,464545485004735681,1,7,2183332930),(316937,35,243890030412286867,1,7,3256943810),(316957,35,87249350056431335,1,8,69828904001)]
def pmLateBlock314953_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(317029,34,550930210185317711,1,7,3255993378),(317047,34,299668134614495981,1,7,2182186018),(317063,34,625823731957232701,1,7,1149275201),(317077,34,563250261513829823,1,7,2182153250),(317089,34,190705683537799499,1,8,69829952609),(317123,34,627769995874148473,1,7,2249265187),(317159,34,173302069459688989,1,8,69863508065),(317179,34,71284657734982289,1,8,37615633442),(317189,34,342198095970538351,1,7,1142982753),(317197,34,542524974512510999,1,7,1141935137),(317209,34,456009889445767139,1,7,3255895074),(317257,34,494059866178720211,1,7,1109427265),(317263,34,513830980251715685,1,7,1209042977),(317267,34,598457561489577673,1,7,2184250434),(317279,34,538285235943214261,1,7,3289614370),(317323,33,134837244491467745,1,8,35535226913),(317327,33,624156788434634149,1,7,2215709730),(317333,33,127794369485556415,1,8,70902744131),(317363,33,497130085276862377,1,7,1142982753),(317399,33,482820037793758669,1,7,3289450530),(317419,33,88053507362610881,1,8,35501672481),(317453,33,243754167931221271,1,7,2185299010),(317459,33,227011001256525961,1,7,5436966946),(317483,33,51521766880316929,1,8,69863508161),(317489,33,413105210031910171,1,7,1142982817),(317503,33,502807704134771477,1,7,1109427297),(317539,33,430853817418188185,1,7,1109427265),(317557,33,40856322188428319,1,7,2182153250),(317587,33,537517681685102345,1,7,2182153251),(317593,33,91495271720214371,1,7,1114670145),(317599,33,599518351815452405,1,7,2182153252),(317617,33,580994322326972315,1,7,2182153252),(317663,32,204526884639509557,1,7,3289516066),(317693,32,222862367987674183,1,7,2249269283),(317729,32,437669553393556939,1,7,3257992290),(317743,32,252517491123128261,1,7,2182153250),(317777,32,643783034139307195,1,6,35718212),(317783,32,193238379956122957,1,7,5436999714),(317789,32,621946810183090471,1,7,1142982817),(317797,32,511033072528589903,1,7,1110475841),(317827,32,536256555504026681,1,7,2182186018),(317839,32,181188187215857573,1,7,1242597409),(317887,32,207020409173451413,1,7,1141934113),(317903,32,451847740932836581,1,7,1146129473),(317923,32,89306216541800729,1,7,1141934113),(317957,32,243019255500204655,1,7,2249263139),(317959,32,564505263478064573,1,6,101746721),(317963,32,238822487909631073,1,7,1176539201),(317987,32,9548304996230233,1,7,1144031297)]
def pmLateBlock314953_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(318007,31,347528885454280109,1,7,1109427265),(318023,31,325938583532023549,1,7,3289450530),(318077,31,342868182246498247,1,7,1142982785),(318103,31,377027213882753933,1,7,1109427265),(318107,31,381672516533313457,1,7,3289450530),(318173,31,579502710943917223,1,6,270568513),(318203,31,247255991132665489,1,7,3262186594),(318209,31,581202383749308715,1,6,101780515),(318229,31,640137047425519679,1,6,68192289),(318233,31,142507753799605219,1,7,3259040866),(318247,31,537591328612438877,1,6,34669602),(318259,31,372681526213895465,1,7,1209050145),(318287,31,120045960764970085,1,7,1176537153),(318289,31,54979996986562235,1,7,2182153251),(318299,31,424909930859761009,1,6,68225058),(318313,31,533346318413294195,1,6,34735139),(318323,31,559942105047568489,1,6,36766850),(318337,31,221207249121807275,1,7,2182153251),(318377,31,653290521968606131,1,6,69240897),(318407,30,197473236311565949,1,7,2183201858),(318419,30,428300386553465161,1,7,8658323490),(318443,30,83770618070131393,1,7,1176538177),(318457,30,380839581831362627,1,7,1109427297),(318467,30,239691774117383353,1,7,2215708706),(318503,30,639804176248367197,1,6,35751010),(318523,30,665347854952930001,1,6,37782593),(318559,30,331222376562767285,1,6,135302177),(318569,30,257984116265045875,1,6,168889379),(318589,30,67096072968739271,1,7,1109427297),(318629,30,364230530498704015,1,6,35718213),(318653,30,253267673837905159,1,6,36766850),(318677,30,140580836868160255,1,6,35718213),(318679,30,503052194881640141,1,6,34702370),(318713,30,212698798986435907,1,6,69240929),(318737,30,276024214039528315,1,6,101779491),(318743,30,405989493356568589,1,6,70289537),(318749,30,674994115066497511,1,6,35882082),(318817,29,35670462232004363,1,7,2182153250),(318833,29,465457540957889371,1,6,70290497),(318863,29,79130765520118693,1,7,2183201859),(318883,29,624531611972432345,1,6,35685441),(318889,29,331399879079331251,1,6,34702370),(318917,29,464633232910436143,1,6,70289473),(318919,29,608329982664923261,1,6,35685473),(318979,29,18056979791347385,1,7,1242598433)]
def pmLateBlock314953_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(319027,29,670984192178168873,1,6,34669602),(319037,29,510186033950255239,1,6,69241921),(319049,29,213821505745646803,1,6,101812260),(319057,29,2229708548797883,1,7,1111524417),(319069,29,127382581251957287,1,6,36734017),(319093,29,544512926512468511,1,6,34669602),(319097,29,643091992423748803,1,6,70289473),(319127,29,144489117830887309,1,6,68227106),(319129,29,313306802053234019,1,6,36734049),(319133,29,249673898309234023,1,6,35718211),(319147,29,267585529733229185,1,6,101746721),(319169,29,493126782458589163,1,6,35750979),(319183,29,665466108831636965,1,6,101746721),(319223,28,562886691014350189,1,6,36766818),(319259,28,517760726135861809,1,6,70289505),(319279,28,667964247190308293,1,6,168855585),(319289,28,263670183171657859,1,6,36766818),(319339,28,493794403967656001,1,6,34833442),(319343,28,190999657995358981,1,6,68229154),(319357,28,211186835650552007,1,6,34669602),(319387,28,594234326323515569,1,6,68195361),(319399,28,518417208699675101,1,6,68192289),(319427,28,5938921494177145,1,6,35718211),(319433,28,620976089645530195,1,6,102008867),(319469,28,256016531201113975,1,6,135335971),(319477,28,250318243633737119,1,6,35685441),(319483,28,82433885312196497,1,6,34735138),(319489,28,212304700826126891,1,6,35685473),(319499,28,273716671942992481,1,6,35751042),(319519,28,547205456346715253,1,5,1147939),(319547,28,679529892329561809,1,5,2134081),(319567,28,13874713298183525,1,6,101746721),(319577,28,117594402633305635,1,6,102795329),(319589,28,105769682949885775,1,6,35718212),(319639,28,605839782064875917,1,5,1086497),(319673,27,179584958243571715,1,6,101812261),(319679,27,474751158619172245,1,6,101783592),(319687,27,317522385254207357,1,6,34669602),(319699,27,52159936625150537,1,6,34669602),(319727,27,559803894254750341,1,6,68257826),(319729,27,456305187972168923,1,6,34702371),(319757,27,372874761851406871,1,6,68257826),(319763,27,260746417741002121,1,6,38863938),(319819,27,51761447163686561,1,6,68192289),(319849,27,465001269086660723,1,5,1180707),(319883,27,649732834887736801,1,5,3212354),(319897,27,334813932624530531,1,6,34702370),(319919,27,41735282562382405,1,6,35718211),(319927,27,609260003474033453,1,5,1115170),(319937,27,314223604909469419,1,6,69242945),(319967,27,187237382230239541,1,6,69240897),(319973,27,395444028863511247,1,5,2196578),(319993,27,115183324187792963,1,6,168856609)]
def pmLateBlock314953_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(320009,27,620467368300455827,1,5,3212354),(320039,27,383909178314274397,1,6,71339073),(320053,27,487171995591874271,1,5,3179585),(320057,27,56803088644472707,1,6,68225058),(320063,27,190620718649871637,1,6,69240929),(320107,27,628798407655800641,1,5,2131009),(320113,27,98963239072328795,1,6,35685441),(320119,27,282760421177712365,1,6,34669603),(320143,27,203081896727155877,1,6,34767906),(320149,26,670515893816871359,1,5,1083425),(320179,26,93944815680067241,1,6,68192289),(320213,26,560830372307962111,1,5,5309506),(320219,26,330927081854805745,1,6,101780515),(320239,26,243184244234865797,1,6,34669602),(320267,26,143675931225061729,1,6,69241921),(320269,26,327611585158419479,1,5,1115170),(320303,26,75309647375657413,1,6,102796353),(320317,26,276343427815315847,1,5,1083425),(320329,26,236212460378951123,1,6,34702372),(320339,26,540068652324934345,1,5,1117219),(320387,26,317497452656633401,1,5,2132033),(320389,26,97150939932437999,1,6,68192289),(320417,26,550282760443443787,1,5,2163810),(320449,26,2124927637362923,1,6,135301153),(320477,26,343579482188032423,1,5,5277761),(320483,26,613881358917894937,1,5,2196706),(320513,26,611003338877197867,1,5,2196610),(320533,26,553367309384271167,1,5,1180706),(320539,26,25058921116494641,1,6,68192289),(320563,26,473415101120463401,1,5,7373889),(320609,26,171192404798872075,1,5,2163779),(320627,26,256618563941717353,1,5,3212354),(320647,26,58704285546082877,1,6,35685505),(320659,25,220222164087929609,1,6,34669602),(320669,25,527716576776887143,1,5,2196548),(320687,25,397688344561766725,1,5,1116195),(320693,25,121921377101340511,1,6,70290497),(320759,25,304798368530805613,1,5,2196551),(320767,25,536273497095657173,1,5,3179585),(320833,25,632840115702061163,1,5,1084449),(320843,25,41163922700544673,1,6,102796353),(320899,25,619708672156325945,1,5,1084449),(320927,25,523502038593705973,1,5,1116194),(320953,25,661444803556974851,1,5,1084449)]
def pmLateBlock314953_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(321017,25,4488442468526659,1,6,35718210),(321037,25,188725448842242839,1,5,1115170),(321047,25,335725506129997069,1,5,2133057),(321053,25,396233235095211751,1,5,3212354),(321073,25,415517938895557403,1,5,1084449),(321109,25,586065955236458111,1,5,1147938),(321143,25,104827519713180397,1,5,1148962),(321163,25,191509572175636193,1,5,2131009),(321169,25,290514559772097275,1,5,1115171),(321187,25,171184157274869465,1,5,1083425),(321193,25,532706587288490675,1,5,2131009),(321199,25,47333118820051781,1,5,1083425),(321227,24,14336183476002337,1,6,35718242),(321239,24,457411525050095821,1,5,1148962),(321247,24,238108127486771765,1,5,1115172),(321289,24,378291682677162131,1,5,2131073),(321313,24,546704773218042827,1,5,1083425),(321319,24,323785659628388189,1,5,1115170),(321323,24,108742746848897281,1,5,4230209),(321359,24,540338677963765861,1,5,2132065),(321367,24,63139557656132429,1,5,2131009),(321397,24,230886928357590815,1,5,2131009),(321403,24,489550455102974225,1,5,2131009),(321443,24,649947546798515161,1,5,3212354),(321449,24,303006765041694643,1,5,2132033),(321467,24,472486153875607633,1,5,1116194),(321509,24,465902727625713871,1,5,2196610),(321547,24,459350129300111969,1,5,1085473),(321569,24,47396030322907339,1,5,3212482),(321577,24,496919812646074931,1,5,2131009),(321593,24,589497972578139523,1,4,71715),(321617,24,653216918209202107,1,4,66690),(321619,24,203929943069690825,1,5,1084449),(321647,24,612873181529096197,1,4,66754),(321709,24,485967545179472183,1,5,2131009),(321733,24,335467291528558127,1,5,2131041),(321743,24,568106086617782245,1,4,133155),(321757,24,525502048618633895,1,4,34849),(321779,24,314066289717583849,1,5,4229217),(321799,23,62470025363701949,1,5,1083425),(321817,23,86722882564014563,1,5,3179585),(321823,23,420785155060375925,1,5,2131009),(321829,23,105563526067465487,1,5,1085473),(321947,23,627623680862223025,1,4,34881),(321949,23,406038358947318887,1,5,1115170),(321983,23,6580322675208853,1,5,2134081)]
def pmLateBlock314953_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(322009,23,330217483346292131,1,5,1083425),(322013,23,407899171037177767,1,5,2196642),(322037,23,347650658428706719,1,5,2163778),(322039,23,99442780214828141,1,5,1147938),(322067,23,254392272020515465,1,5,2163779),(322073,23,397727022272603875,1,5,2132033),(322079,23,615575952963581557,1,4,69666),(322093,23,187899887557440695,1,5,1083425),(322097,23,425665527576897307,1,5,2163810),(322109,23,243043621677196423,1,5,1148963),(322139,23,294882848722448497,1,5,3185729),(322193,23,65952885562347259,1,5,3212386),(322213,23,42098303497832591,1,5,1084449),(322229,23,6410851663301983,1,5,1148964),(322237,23,497730532228840199,1,4,66594),(322243,23,344833668374858873,1,5,1115173),(322247,23,638693766119938429,1,4,36929),(322249,23,83762849551971155,1,5,2131009),(322319,23,67983693908721445,1,5,1117219),(322327,23,14873923009664525,1,5,1115173),(322339,23,91323461938940249,1,5,1115170),(322349,23,331437505377178039,1,4,67618),(322397,23,37275638630718247,1,5,1116194),(322403,23,366810100286153881,1,4,36929),(322409,23,633534822212934259,1,4,66690),(322417,23,37840747856677211,1,5,1246242),(322429,22,328241578836094151,1,5,1147938),(322433,22,532326130461498283,1,4,35905),(322459,22,201217171403261105,1,5,1115171),(322513,22,574578072827003195,1,4,99363),(322523,22,573204042915312625,1,4,34881),(322537,22,192133078259883251,1,5,2131009),(322549,22,207568835031206303,1,5,1083425),(322559,22,238190867971787221,1,5,2196578),(322573,22,544994282436823319,1,4,34849),(322583,22,180915755583769357,1,5,2132065),(322607,22,33862373724104389,1,5,2163778),(322613,22,451148335103342815,1,4,132163),(322627,22,194308326491049977,1,5,1115170),(322633,22,345781863346412243,1,5,1115171),(322649,22,99398037884480035,1,5,2133057),(322669,22,464551934958318071,1,4,34849),(322709,22,519601165812943807,1,4,71714),(322727,22,262540069274548957,1,5,2132129),(322747,22,518359207380404561,1,4,99362),(322769,22,238133235334936123,1,4,164931),(322783,22,255772262446811189,1,4,66594),(322807,22,40212462099940205,1,5,1115171),(322849,22,393071327356584395,1,4,35873),(322859,22,635759961654267649,1,4,67618),(322877,22,214032337754418055,1,5,2163779),(322919,22,583430307220840093,1,4,34881),(322963,22,498061284548489225,1,4,34849),(322969,22,287248622881556579,1,4,33889),(322997,22,647407493501281375,1,4,34881),(322999,22,655305287591903021,1,4,99362)]
def pmLateBlock314953_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(323003,22,278529573001014865,1,4,133155),(323027,22,665918138989609801,1,4,34881),(323053,22,516403356897244535,1,4,33857),(323077,22,54315063560986223,1,4,66594),(323083,22,645535858116020321,1,4,33857),(323087,22,158231292669359653,1,4,66626),(323123,21,341710312546700329,1,4,34913),(323137,21,99805744557053291,1,5,2131009),(323207,21,504368895230383165,1,4,67619),(323243,21,301319400275069569,1,4,34913),(323249,21,537861291483084187,1,4,36929),(323273,21,198815428169803603,1,5,2133057),(323333,21,402338633420893039,1,4,67618),(323339,21,495635726700987745,1,4,72739),(323369,21,398210628104273203,1,4,99396),(323377,21,174998743953698843,1,4,34849),(323383,21,653898375162803885,1,4,99368),(323413,21,431883204411745151,1,4,33857),(323419,21,141097028420268401,1,5,2131041),(323467,21,480032847182373857,1,4,66594),(323473,21,415349691684640763,1,4,66595),(323507,21,74029372322652073,1,5,1116194),(323509,21,348966168241614431,1,4,34849),(323537,21,117155571929716027,1,4,34913),(323549,21,231724978064106919,1,4,34977),(323567,21,628025810896569733,1,4,34881),(323579,21,15105496275576721,1,5,2132065),(323599,21,632054410571223077,1,4,66594),(323623,21,345812797276568669,1,4,66594),(323647,21,597875027369204501,1,4,99362),(323699,21,297798590418088297,1,4,66626),(323707,21,568431389522812433,1,4,66594),(323717,21,75334293474039535,1,4,67619),(323759,21,102221851648841029,1,4,34945),(323767,21,340259995182794285,1,4,33857),(323789,21,118555287346112215,1,4,36929),(323797,21,552897176564481791,1,4,33857),(323803,21,258446770897183985,1,4,33857),(323819,21,52094666297586625,1,4,68645),(323837,21,261242920112399431,1,4,99394),(323879,20,345596313029591389,1,4,34945),(323903,20,90048334573754389,1,4,67618),(323923,20,10211254933551305,1,5,2131009),(323927,20,35299922174375245,1,5,1116196),(323957,20,239465116949031199,1,4,66626),(323987,20,301571902358680585,1,4,66628)]
def pmLateBlock314953_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(324053,20,317951950228020223,1,4,70691),(324067,20,358373770935730457,1,4,34849),(324089,20,326701161551046211,1,4,34913),(324097,20,275417843632178219,1,4,33857),(324113,20,101331211143961723,1,4,35905),(324119,20,333971890026199309,1,4,34913),(324179,20,307308152540630473,1,4,164931),(324209,20,628064820827421787,1,4,66626),(324217,20,86931101573961923,1,4,66594),(324223,20,528861765960882773,1,4,35873),(324239,20,251010778510111909,1,4,34913),(324293,20,307495819852949551,1,4,68642),(324299,20,59075126209366561,1,4,99458),(324319,20,506439139531734581,1,4,99362),(324329,20,230688305990107123,1,4,132163),(324397,20,170831161090841015,1,4,33857),(324403,20,366033959912619305,1,4,99363),(324419,20,613638268184656633,1,3,2113),(324427,20,73117292340627617,1,4,33889),(324439,20,180282303192776525,1,4,33857),(324449,20,416781698426426635,1,4,35905),(324469,20,2252248893203231,1,4,33953),(324473,20,86826430190558659,1,4,66658),(324497,20,439939251575467003,1,4,67618),(324503,20,304580232409913485,1,4,100387),(324517,20,8646869120163215,1,4,33857),(324523,20,72698729231815553,1,4,33857),(324529,20,242516336921525915,1,4,33857),(324557,20,138260954849336791,1,4,34881),(324587,20,618917547295265473,1,3,2082),(324589,20,305153033865487223,1,4,34849),(324593,20,659707280827034587,1,3,2082),(324617,20,288625237652595091,1,4,100386),(324637,20,310235969456989415,1,4,33857),(324673,19,363863813461758827,1,4,33889),(324697,19,512698730877915683,1,4,33857),(324707,19,475551174480869785,1,4,66627),(324733,19,54682364350587335,1,4,99363),(324743,19,520686668277459517,1,4,34913),(324757,19,41082298556855231,1,4,33857),(324763,19,462887278047674801,1,4,66594),(324799,19,409588607459723669,1,4,34849),(324809,19,226128331335402835,1,4,71715),(324839,19,39297281955863581,1,4,99458),(324847,19,44131567518326405,1,4,66595),(324869,19,626599863549634927,1,3,3137),(324889,19,121221959362117091,1,4,33889),(324893,19,679108345895412199,1,3,1122),(324949,19,21151171935830399,1,4,66594),(324953,19,675861866649311011,1,3,3137),(324977,19,42094674550020955,1,4,67623),(324979,19,240155421133671017,1,4,33857)]
def pmLateBlock314953_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(325019,19,148525276798506673,1,4,34881),(325027,19,340916181995803097,1,4,33889),(325043,19,602295110360997289,1,3,2082),(325063,19,598141786466482301,1,3,3105),(325079,19,356857908943958989,1,4,67618),(325093,19,136211923477294799,1,4,34849),(325133,19,444328443310414615,1,3,2113),(325153,19,325883196898524875,1,4,230435),(325163,19,100525118011278337,1,4,100386),(325187,19,687399030856845817,1,3,1122),(325189,19,501470859229400495,1,3,1059),(325217,19,555497904495924235,1,3,2083),(325219,19,378958758018923417,1,4,66594),(325229,19,168929924127867895,1,4,35905),(325307,19,657792889777918801,1,3,2082),(325309,19,681937202795681543,1,3,2081),(325343,19,264500378969696821,1,4,69666),(325349,19,77088044364225487,1,4,36929),(325439,19,621752800790156821,1,3,2082),(325447,19,538150757911851005,1,3,1089),(325463,19,423131895964922701,1,3,1090),(325477,19,626984629369014863,1,3,2081),(325513,18,678426953037918995,1,3,1059),(325517,18,528428727607488151,1,3,2082),(325537,18,431787041969299019,1,3,5153),(325597,18,235634534514388391,1,4,132130),(325607,18,620311822889653021,1,3,2082),(325643,18,428782866880455265,1,3,2083),(325667,18,396249353930588761,1,4,34881),(325673,18,189642265281800755,1,4,198691),(325693,18,634407884687899271,1,3,1089),(325709,18,521628844662765655,1,3,1091),(325723,18,114254308892597873,1,4,35873),(325729,18,46618562433498635,1,4,36897),(325747,18,525775446387915113,1,3,1089),(325769,18,102023811323923,1,4,34881),(325777,18,237071120985093371,1,4,34849),(325783,18,322687605849168269,1,3,1217),(325807,18,80774664252052805,1,4,34849),(325813,18,140428903479964511,1,4,38945),(325849,18,423084806725974179,1,3,1153),(325877,18,416938815046025887,1,3,1250),(325883,18,615748819120653457,1,3,2209),(325889,18,378666671869253419,1,3,1122),(325939,18,63990299106411305,1,4,37921),(325943,18,567056106198137005,1,3,2113),(325957,18,331503848252019887,1,3,1058),(325987,18,397049115105387161,1,3,1058),(325993,18,94539830112305267,1,4,99362),(325999,18,442452044167795973,1,3,1059)]
def pmLateBlock314953_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(326023,18,580113996847121213,1,3,3105),(326057,18,339503133733802419,1,3,3137),(326063,18,201144589667631685,1,4,100387),(326083,18,590814239736252281,1,3,1089),(326087,18,563464267656676477,1,3,2145),(326099,18,37931143554383689,1,4,67618),(326113,18,565439808030317963,1,3,3105),(326143,18,209437596488134613,1,4,35873),(326147,18,460321243341576889,1,3,6209),(326149,18,469395854534363759,1,3,1121),(326153,18,165685376133152659,1,3,1218),(326189,18,495562866759550135,1,3,1094),(326203,18,501486315310915793,1,3,1059),(326219,18,51682076848972705,1,4,35905),(326309,18,77315165743843471,1,4,100386),(326323,18,252943297080194729,1,3,1058),(326353,18,432735883273165883,1,3,1089),(326437,18,57225869085087503,1,4,34849),(326449,18,233383712547335195,1,3,1059),(326479,17,143090993488548965,1,4,33857),(326497,17,248792758131719435,1,4,66596),(326503,17,773549032662173,1,4,37921),(326539,17,654071979001472993,1,3,1059),(326549,17,439688680507506367,1,3,4161),(326567,17,48079677161571805,1,4,66627),(326597,17,441559240013225263,1,3,2113),(326609,17,415986596853748027,1,3,3106),(326617,17,552102925790037923,1,3,2081),(326633,17,411611751369444595,1,3,2113),(326657,17,620047801083385387,1,3,1122),(326659,17,220034188716125369,1,3,1121),(326687,17,611954918921887861,1,3,2113),(326693,17,202300977904448527,1,4,133154),(326707,17,87696005313667625,1,4,66596),(326737,17,680627943058254779,1,3,1089),(326773,17,226068490974275615,1,3,2081),(326779,17,357314870602566161,1,3,1121),(326863,17,429948463304870885,1,3,2081),(326867,17,605261560676132425,1,3,1092),(326869,17,40578334503402239,1,4,66594),(326903,17,580292326203366253,1,3,3137),(326923,17,113462519959565153,1,4,66595),(326939,17,121885856924792881,1,3,2145),(326947,17,595209339182273369,1,3,1089),(326983,17,329210672097494525,1,3,1061),(326993,17,416441581355802811,1,3,1090)]
def pmLateBlock314953_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(327017,17,526039548535059571,1,3,2082),(327023,17,22811901048789253,1,3,1093),(327059,17,412016601515517961,1,3,2145),(327079,17,542826367083698141,1,3,1058),(327127,17,563650325621838797,1,3,1121),(327133,17,646128558162205607,1,3,1058),(327163,17,16582845018903953,1,4,35873),(327179,17,602719603500656737,1,3,3137),(327193,17,289510348502616803,1,3,1089),(327203,17,532143712591548505,1,3,1092),(327247,17,286758282989863781,1,3,1058),(327263,17,109817693844066229,1,3,2145),(327277,17,563808738761108471,1,3,1089),(327289,17,284488756578317507,1,3,1089),(327317,17,70559089686984127,1,3,2145),(327319,17,627012176269092749,1,3,2081),(327337,17,623220835485731507,1,3,1249),(327343,17,284641048152044357,1,3,1121),(327347,17,649758546550651561,1,3,1090),(327407,17,520791604230230149,1,3,4161),(327409,17,632839035173204699,1,3,1058),(327443,17,443280952992187273,1,3,3109),(327463,17,214186894978369373,1,3,1065),(327469,17,328742460051076535,1,3,1089),(327473,17,613895994540261403,1,3,1091),(327479,17,404450886705061549,1,3,2082),(327493,17,439298346421146287,1,3,1121),(327499,17,78619785403438241,1,3,1121),(327529,16,113182830740176499,1,4,33889),(327553,16,182473769621618603,1,3,3105),(327557,16,620837153781078511,1,3,2082),(327583,16,231773274600139253,1,3,1060),(327619,16,428547582515389817,1,3,3105),(327647,16,331185215144748853,1,3,1090),(327667,16,66274033759904489,1,3,1058),(327689,16,424235395629997459,1,3,1122),(327707,16,360810487525322545,1,3,2085),(327737,16,530822827076654467,1,3,2082),(327739,16,682644701434289873,1,3,1089),(327757,16,10646006695829591,1,4,132130),(327779,16,667860338904001945,1,3,3137),(327799,16,245164132904735981,1,3,1058),(327809,16,537273202604594347,1,3,4161),(327823,16,296209575438361253,1,3,3105),(327827,16,465139229110789897,1,3,1122),(327829,16,121103996685770687,1,3,3105),(327869,16,54671212682221831,1,3,2305),(327889,16,368902627759643195,1,3,1059),(327917,16,231651571014868087,1,3,2145),(327953,16,139025950486525819,1,3,2337),(327967,16,315897275151395189,1,3,1089),(327983,16,696534634366488517,1,3,2082)]
def pmLateBlock314953_19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(328037,16,340480784518020175,1,3,2113),(328067,16,518273398362864697,1,3,2082),(328093,16,215309682017342567,1,3,1121),(328103,16,363989128926594013,1,3,1091),(328109,16,21363127966262839,1,3,1186),(328127,16,676667952056365717,1,3,2082),(328129,16,231828032146476779,1,3,2081),(328177,16,355589347658469851,1,3,1058),(328213,16,597823277379431231,1,2,33),(328243,16,169527718233888809,1,3,1121),(328249,16,533202550690815875,1,3,1060),(328277,16,338506519738342015,1,3,1091),(328283,16,505919305106112625,1,2,67),(328303,16,539972440330265093,1,2,65),(328327,16,68398760798986301,1,3,1089),(328333,16,486383567186169239,1,3,1058),(328373,16,86905767139726687,1,3,1122),(328379,16,268739382118602577,1,3,4130),(328397,16,653167464536404183,1,2,65),(328429,16,373518374321862263,1,3,2081),(328439,16,85932050328652141,1,3,2145),(328513,16,156175301868375659,1,3,1153),(328519,16,71208009754649597,1,3,3105),(328543,16,59506038164691125,1,3,1060),(328579,16,241483688321068601,1,3,1058),(328589,16,269895499980987031,1,3,2082),(328619,16,357870415171533697,1,3,1090),(328633,16,586024809607747331,1,2,33),(328639,16,383964338993052821,1,3,1058),(328667,16,121520143168021489,1,3,4161),(328687,15,441758573776675205,1,3,2081),(328753,15,26718959764179227,1,3,1058),(328787,15,562264334742265801,1,2,66),(328789,15,32801386080941183,1,3,1089),(328813,15,555440469767830007,1,3,2081),(328829,15,693359767590908359,1,2,97),(328837,15,684315298819238639,1,2,65),(328849,15,570019323232383227,1,2,34),(328883,15,496819713219016873,1,3,1099),(328897,15,608234499442314731,1,2,34),(328919,15,413976528659185357,1,3,4161)]
def pmLateBlock314953_20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(329009,15,421429915082882587,1,3,4130),(329027,15,450798056784858361,1,3,1090),(329053,15,96182329700248871,1,3,1058),(329059,15,481335570636101273,1,2,33),(329083,15,537363589542227729,1,2,97),(329089,15,234565464704712107,1,3,1058),(329123,15,294247865057995225,1,3,1091),(329143,15,25311759471212333,1,3,1089),(329167,15,319494757705879781,1,3,2081),(329177,15,204038583096695203,1,3,1090),(329207,15,685441509454719085,1,2,70),(329209,15,481135765163584067,1,2,33),(329233,15,130503590832914555,1,3,1060),(329243,15,302225528665085233,1,3,6179),(329257,15,114022670458523699,1,3,9249),(329269,15,56387099840658143,1,3,1089),(329293,15,551974369567682135,1,2,35),(329297,15,367756369477483963,1,3,2082),(329299,15,78743231094311369,1,3,1121),(329317,15,183788678351035727,1,3,1121),(329333,15,312897565685795359,1,3,2082),(329347,15,480871729747674425,1,2,65),(329387,15,580222981043020417,1,2,98),(329419,15,208477321299944993,1,3,1060),(329473,15,293437510323895595,1,3,2081),(329489,15,49954098073777531,1,3,2082),(329503,15,478522313160136565,1,2,33),(329557,15,455881344843594623,1,2,34),(329587,15,147144266631677033,1,3,1058),(329627,15,653860886613127345,1,2,70),(329629,15,26951001690313319,1,3,2081),(329639,15,672016450943248861,1,2,129),(329657,15,586375090513046275,1,2,65),(329663,15,384182263555874965,1,3,2083),(329677,15,167711061106246103,1,3,2081),(329683,15,129070930241240393,1,3,1089),(329717,15,472811686778152351,1,2,65),(329723,15,551444766323654545,1,2,67),(329773,15,316265045014604471,1,3,3105),(329779,15,411479535646090793,1,2,65),(329789,15,67714439041833607,1,3,3106),(329803,15,552936056430387617,1,2,34),(329863,15,231344517924851261,1,3,5153),(329867,15,134441731382106337,1,3,2082),(329873,15,366742868219921659,1,2,98),(329899,15,33480776686656641,1,3,2081),(329947,15,618756519731959025,1,2,65),(329957,15,608053049141781967,1,2,34),(329969,15,136897807492695259,1,3,1154),(329977,15,58180508613065027,1,3,2081),(329993,14,443193296803801747,1,2,98),(329999,14,570676086927531301,1,2,98)]
def pmLateBlock314953_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(330017,14,608730239720345035,1,2,35),(330019,14,538945461600397145,1,2,33),(330047,14,112698007300526101,1,3,2113),(330053,14,679215850369275055,1,2,65),(330067,14,120796082346475721,1,3,1089),(330097,14,561285150619664219,1,2,33),(330103,14,626003401950718445,1,2,65),(330133,14,349144172016780479,1,3,2081),(330139,14,222136792483707569,1,3,2081),(330167,14,68898182745813805,1,3,2113),(330199,14,27317746282680269,1,3,1121),(330203,14,131350366232484337,1,3,2145),(330217,14,160195862371332851,1,3,1058),(330227,14,458403733280107753,1,2,34),(330229,14,346403526412640159,1,2,97),(330287,14,324752337334215877,1,3,1122),(330313,14,23458889610440915,1,3,2081),(330329,14,101637647115935779,1,3,2082),(330347,14,283837522628149057,1,3,1122),(330383,14,341362450870494373,1,2,36),(330389,14,573667298382721471,1,2,97),(330409,14,237346201693963955,1,3,1089),(330413,14,74019481732713271,1,3,3106),(330427,14,643689369138241361,1,2,33),(330433,14,384497274343033835,1,2,35),(330439,14,431237467615140221,1,2,97),(330469,14,247423669109759951,1,3,1121),(330509,14,298753222742297623,1,2,67),(330557,14,616227903139774855,1,2,68),(330563,14,604872360392180473,1,2,65),(330587,14,496995550648880497,1,2,98),(330607,14,556035751311763205,1,2,65),(330623,14,367350370919212885,1,2,65),(330643,14,359499913710947849,1,2,33),(330679,14,204459071276059949,1,3,2081),(330683,14,659244553740055633,1,2,36),(330689,14,239295022779064555,1,3,3110),(330697,14,392473722274854995,1,2,35),(330703,14,660986298887595749,1,2,33),(330719,14,116624159539890997,1,3,3137),(330749,14,69120667151569735,1,3,3109),(330767,14,400631210127817765,1,2,65),(330787,14,66350709057842777,1,3,1121),(330823,14,165828646523681021,1,3,5153),(330839,14,262995130931188813,1,2,67),(330853,14,48344306700458831,1,3,1089),(330857,14,329340773737946995,1,2,35),(330859,14,303548513560052033,1,2,65),(330887,14,700734214781686333,1,2,66),(330899,14,212178562367998729,1,3,2145),(330907,14,34825526087655857,1,3,1058),(330917,14,158077058684891791,1,3,2113),(330943,14,353472292412101013,1,2,35),(330983,14,671252255678944285,1,2,35),(330997,14,305722842858612383,1,2,33)]
def pmLateBlock314953_22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(331013,14,71294676789264751,1,3,5154),(331027,14,194416071514241417,1,2,33),(331043,14,449989605359926105,1,2,67),(331063,14,210517488653135021,1,2,34),(331099,14,163586249643747185,1,3,4129),(331127,14,388883424773680621,1,2,65),(331147,14,693348884447691233,1,2,34),(331153,14,154885032410713595,1,2,35),(331159,14,41253268978078349,1,3,1058),(331183,14,275340955724492357,1,2,33),(331207,14,202733912867936381,1,2,34),(331217,14,579700830637574971,1,2,34),(331249,14,213205817335746011,1,2,34),(331259,14,325911394622330257,1,2,65),(331277,14,379600828358365975,1,2,39),(331307,14,389975884615375873,1,2,65),(331319,14,340709230137708973,1,2,65),(331333,14,211895925163251119,1,2,34),(331337,14,356033341586531539,1,2,34),(331349,14,499161583291565695,1,2,35),(331369,14,672118634490464627,1,2,34),(331399,14,18667123086023741,1,3,1217),(331489,13,631121804344743563,1,2,33),(331519,13,179124478454749397,1,3,1089),(331523,13,360735068665476025,1,2,67),(331537,13,687971529073712507,1,2,34),(331543,13,494356049795115533,1,2,33),(331547,13,427514983048069681,1,2,65),(331553,13,627113956077849547,1,2,129),(331579,13,477732810468411857,1,2,33),(331589,13,124368849215992495,1,3,3137),(331603,13,169147039039559369,1,3,1058),(331609,13,27444087743191331,1,3,2081),(331613,13,539324477667602215,1,2,65),(331663,13,494891794047745445,1,2,35),(331693,13,288233325432540215,1,2,37),(331697,13,349682592033884827,1,2,34),(331739,13,367682924348243953,1,2,35),(331753,13,628339252409250035,1,2,35),(331769,13,682754135096343619,1,2,34),(331777,13,440394333309041195,1,2,37),(331819,13,23093935672731137,1,3,3105),(331883,13,658597611274440001,1,2,34),(331889,13,54894785537782363,1,3,2113),(331897,13,391572502842314435,1,2,35),(331907,13,631213592313233209,1,2,65),(331909,13,96637935599703791,1,3,2081),(331937,13,228508834135141195,1,2,35),(331943,13,269808901612416733,1,2,68),(331957,13,233596077671258975,1,2,33),(331967,13,191588312451073429,1,3,4130),(331973,13,225407958054227503,1,2,68),(331999,13,336963439132941365,1,2,35)]
def pmLateBlock314953_23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(332009,13,684753529618929139,1,2,98),(332069,13,3005431254709519,1,3,2145),(332099,13,632693193528033529,1,2,98),(332117,13,558859606318447999,1,2,66),(332147,13,83459556870721129,1,3,1090),(332159,13,166893389769399637,1,2,66),(332183,13,522802905275375245,1,2,65),(332203,13,80704846861250945,1,3,1059),(332219,13,472363748978512465,1,2,67),(332273,13,188343999155675611,1,2,34),(332287,13,494788721559115733,1,2,65),(332303,13,334832476556020261,1,2,65),(332309,13,172509446935583551,1,2,97),(332317,13,338370138861546215,1,2,65),(332393,13,59081861424807283,1,3,1091),(332399,13,518849541110538757,1,2,65),(332447,13,125127028906250485,1,2,35),(332467,13,265746152017465001,1,2,65),(332477,13,447692570572223239,1,2,34),(332489,13,328804170996955987,1,2,34),(332509,13,708988094262955175,1,2,38),(332513,13,454254587268672139,1,2,97),(332567,13,297684144222832141,1,2,66),(332569,13,653289566437626851,1,2,33),(332573,13,205892353663219687,1,2,34),(332617,13,344687071577128403,1,2,65),(332623,13,54355512872254565,1,2,33),(332687,13,330210211348808101,1,2,66),(332699,13,199943939133721777,1,2,66),(332729,13,554167939506292483,1,2,68),(332743,13,414308805768789629,1,2,97),(332749,13,452609113274953175,1,2,36),(332803,13,139980943619644601,1,2,34),(332873,13,150799194260636371,1,2,66),(332887,13,348766368258382925,1,2,65),(332903,13,649958370358569373,1,1,1),(332933,13,170373587898526447,1,2,34),(332947,13,15165935413011209,1,2,65),(332987,13,463367012292163921,1,2,66),(332989,13,2093590031834375,1,2,65),(332993,13,107776785538670059,1,2,161)]
def pmLateBlock314953_24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(333023,13,339385218817833013,1,2,37),(333029,13,521091551564575183,1,2,35),(333049,13,561405724016170307,1,2,34),(333097,13,282614036070054707,1,2,33),(333107,12,659883509703462697,1,2,98),(333139,12,108536318790689993,1,2,33),(333197,12,472065451534255255,1,2,36),(333209,12,516315263344390243,1,2,67),(333227,12,402359783707278721,1,2,65),(333233,12,705608135648577691,1,2,65),(333253,12,455219015466127151,1,2,34),(333269,12,347814538895200255,1,2,35),(333283,12,33716721685288217,1,3,1058),(333287,12,335572143424215325,1,2,35),(333323,12,632914213390829665,1,2,35),(333337,12,199014252806300387,1,2,97),(333349,12,548336188407789071,1,2,34),(333367,12,427534104684745133,1,2,65),(333419,12,46907366760674113,1,3,2113),(333427,12,504558506914258793,1,2,65),(333433,12,615558907555441859,1,2,34),(333449,12,3474130610130451,1,2,34),(333457,12,187551154531625723,1,2,34),(333479,12,33745854865741021,1,2,129),(333493,12,342105541086574943,1,2,65),(333497,12,516693171202823683,1,2,66),(333503,12,62436948892449685,1,2,35),(333517,12,598021048882185431,1,2,34),(333533,12,335585993547518119,1,2,97),(333539,12,552052792588165657,1,2,65),(333563,12,566336697293554321,1,2,65),(333589,12,197925010649001023,1,2,35),(333623,12,589401924470793901,1,2,34),(333647,12,609886585943472229,1,2,65),(333673,12,506435555320952435,1,2,33),(333679,12,539122985672405765,1,2,33),(333713,12,661435087804588027,1,1,1),(333737,12,622413859799082931,1,2,65),(333757,12,643124996970345479,1,1,1),(333769,12,101531816156255315,1,2,35),(333779,12,100653332558363977,1,2,34),(333787,12,342942489802053617,1,2,33),(333793,12,146134101849052043,1,2,33),(333857,12,364707009749092555,1,2,37),(333923,12,460820560560086425,1,2,67),(333959,12,347648374838478397,1,2,34),(333973,12,233611470279473087,1,2,33),(333989,12,683351000358276751,1,2,34),(333997,12,48218991493288247,1,2,97)]
def pmLateBlock314953_25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(334043,12,382696542297566449,1,2,97),(334049,12,307940632240859275,1,2,68),(334057,12,658780813618011635,1,1,3),(334093,12,2986178254520855,1,2,33),(334099,12,52088346827949449,1,2,161),(334127,12,19733507754676165,1,2,35),(334133,12,155060909054652895,1,2,68),(334157,12,107113575259333975,1,2,65),(334177,12,685998728627221259,1,1,1),(334183,12,87022123164140189,1,2,33),(334189,12,224218770208594679,1,2,34),(334199,12,440308446277325293,1,2,35),(334247,12,299414000475245533,1,2,65),(334289,12,51694120331347771,1,2,97),(334297,12,267892692814224803,1,2,34),(334319,12,88118327475748741,1,2,34),(334379,12,262349512270295041,1,2,34),(334387,12,461599340465707049,1,2,34),(334393,12,29761700796307331,1,2,65),(334403,12,547105113963673081,1,2,65),(334423,12,712969769761608269,1,1,1),(334427,12,607838083228086385,1,1,3),(334429,12,175830920829386279,1,2,34),(334487,12,322987584704813965,1,2,38),(334493,12,57710000738539879,1,2,34),(334507,12,138718657011072641,1,2,65),(334513,12,530535555397308827,1,1,2),(334547,12,547904011076109385,1,1,3),(334549,12,439735334564077823,1,2,35),(334603,12,30663754112508257,1,2,33),(334619,12,656960874307530289,1,1,2),(334637,12,113578898564800951,1,2,34),(334667,12,251520201194258593,1,2,66),(334693,12,86707585297956431,1,2,34),(334717,12,675631097696287943,1,1,1),(334753,12,222823700407210571,1,2,34),(334759,12,195944313296086493,1,2,33),(334787,12,625206557826517369,1,1,2),(334793,12,208744857516419155,1,2,67),(334843,12,575283212613585809,1,1,2),(334877,12,173751325692882151,1,2,34),(334889,12,646948417128873523,1,1,3),(334897,12,182301948531982619,1,2,65),(334963,12,488784509420428649,1,2,34),(334973,12,302255165803182535,1,2,35),(334987,12,126872098928774369,1,2,34)]
def pmLateBlock314953_26 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(335009,11,368977495730087755,1,2,36),(335029,11,366788519142578015,1,2,36),(335033,11,200896449803465731,1,2,66),(335047,11,566226569586506621,1,2,33),(335057,11,651121525604902459,1,2,66),(335089,11,203215577057700059,1,2,129),(335107,11,349139331674735033,1,2,65),(335113,11,265876047750221459,1,2,33),(335117,11,261718277776770583,1,2,34),(335123,11,28258554516189577,1,2,130),(335149,11,498408994405075895,1,2,35),(335173,11,537800396762589359,1,2,33),(335207,11,442021087584222877,1,2,34),(335213,11,56467771611741943,1,2,37),(335249,11,533577300130979323,1,2,68),(335299,11,135428066752123769,1,2,34),(335323,11,414546597016815089,1,2,97),(335347,11,192008262029322473,1,2,65),(335383,11,630516838716103949,1,1,1),(335417,11,504307013735598979,1,2,65),(335429,11,15826213677446575,1,2,69),(335449,11,203502733916464163,1,2,33),(335453,11,221157410187137575,1,2,35),(335459,11,341758909330912153,1,2,35),(335473,11,365803950247401563,1,2,65),(335477,11,219176534204219935,1,2,69),(335507,11,18612712466298121,1,2,66),(335519,11,118579091059567861,1,2,162),(335527,11,367335180708252893,1,2,33),(335557,11,410857312400630831,1,2,65),(335579,11,368694160864719601,1,2,34),(335633,11,204851511093587323,1,2,65),(335653,11,572616347786971919,1,1,2),(335663,11,96781011178040773,1,2,35),(335669,11,427398071776473055,1,2,65),(335689,11,502851400620005843,1,1,1),(335719,11,333158098314803357,1,2,33),(335729,11,19245025887522139,1,2,130),(335743,11,491817335034880853,1,1,1),(335747,11,120970336595223097,1,2,34),(335807,11,344851539999500437,1,2,34),(335809,11,158325854289495275,1,2,35),(335843,11,49123724179412761,1,2,65),(335857,11,201272863813601243,1,2,65),(335879,11,327731373546834877,1,2,66),(335893,11,510574497104097599,1,1,1),(335897,11,691440080863253731,1,1,1),(335953,11,175865393166737339,1,2,33),(335957,11,203250842460622975,1,2,65),(335999,11,647019806067179605,1,1,3)]
def pmLateBlock314953_27 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(336059,11,573584278172280145,1,1,1),(336079,11,103354820523536357,1,2,33),(336103,11,270887847824928797,1,2,33),(336143,11,573389880384220453,1,1,3),(336157,11,60142481796300263,1,2,34),(336163,11,97377362629138265,1,2,33),(336199,11,393758718703442429,1,2,33),(336223,11,323315944726689461,1,2,33),(336227,11,212608910652570265,1,2,65),(336247,11,302401288350632429,1,2,34),(336263,11,685736272973955901,1,1,1),(336307,11,106346436996477353,1,2,65),(336317,11,536973228387460615,1,1,6),(336353,11,414041620090348939,1,2,129),(336373,11,468514505212016543,1,1,1),(336397,11,47623333825619735,1,2,65),(336403,11,21552248404818569,1,2,97),(336419,11,504298781411572825,1,1,1),(336437,11,453164659160127199,1,2,65),(336499,11,352995224672818025,1,2,33),(336503,11,354808313342195437,1,2,34),(336527,11,324799234642730149,1,2,66),(336529,11,443319327911143163,1,1,1),(336563,11,413644433649071785,1,1,4),(336577,11,563388408390321131,1,1,2),(336587,11,347853867777327649,1,2,34),(336593,11,631273883182785595,1,1,1),(336599,11,710790314188152013,1,1,1),(336613,11,218526987041187791,1,2,65),(336643,11,617100974575581113,1,1,5),(336649,11,33799617615678611,1,2,97),(336653,11,560748114942067735,1,1,4),(336667,11,179031812567887409,1,2,34),(336683,11,518976199333225729,1,1,2),(336689,11,395006118069695515,1,1,1),(336703,11,278579781442744853,1,2,33),(336727,11,107747739962490701,1,2,65),(336767,11,134971932628701013,1,2,65),(336769,11,489423171234395051,1,1,1),(336773,11,280051503763742191,1,2,65),(336793,11,85403117342193251,1,2,65),(336803,11,341474271381477337,1,2,97),(336823,11,544255828555906349,1,1,1),(336829,11,381031890456408071,1,1,2),(336857,11,265530055504777123,1,2,65),(336863,11,28839151049450293,1,2,67),(336887,11,111501812817673837,1,2,226),(336899,11,209359148514335929,1,2,98),(336929,11,52514714108626123,1,2,65),(336977,11,260114372559827899,1,2,66),(336983,11,667193351121105997,1,1,1),(336989,11,551479926750797863,1,1,1)]
def pmLateBlock314953_28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(337013,11,280669455602098207,1,2,129),(337039,11,552269972720330405,1,1,1),(337049,11,276080647559600995,1,2,68),(337069,11,276228266584059191,1,2,34),(337097,11,467033409962669395,1,1,3),(337153,11,171921909739713323,1,2,65),(337189,11,652777911111276815,1,1,1),(337213,10,435905462507983751,1,1,1),(337217,10,592511687112464491,1,1,2),(337223,10,716694690868635133,1,1,3),(337277,10,47840913469804231,1,2,65),(337279,10,85519578574676309,1,2,129),(337283,10,145326975529805881,1,2,34),(337313,10,302407664802178123,1,2,65),(337327,10,629805619315209797,1,1,1),(337339,10,548710433888112209,1,1,1),(337343,10,335533693171056277,1,2,34),(337349,10,449989895799975727,1,2,66),(337369,10,284834048462494115,1,2,35),(337397,10,282522270431083423,1,2,65),(337427,10,285661631356929673,1,2,66),(337453,10,395371794670629047,1,2,34),(337487,10,202750548075948901,1,2,66),(337489,10,620971450582392251,1,1,1),(337517,10,260174745143563255,1,2,35),(337529,10,590115777120468163,1,1,1),(337537,10,632197399868535467,1,1,2),(337543,10,203589266524668989,1,2,34),(337607,10,639279805256689021,1,1,1),(337609,10,331720354055962451,1,2,161),(337627,10,446297546616627953,1,1,1),(337633,10,36476339516165771,1,2,33),(337669,10,509700467191698287,1,1,1),(337697,10,420018706850694091,1,2,66),(337759,10,193081103218871477,1,2,34),(337817,10,118928272747244131,1,2,34),(337837,10,394819750238762039,1,1,1),(337853,10,499251382454387719,1,1,2),(337859,10,136127652695070073,1,2,37),(337867,10,105503013995283233,1,2,33),(337873,10,21847817348787515,1,2,65),(337903,10,80346050052652421,1,2,65),(337907,10,80310387619781353,1,2,65),(337949,10,631615692735797479,1,1,2),(337957,10,499899288120872975,1,1,1),(337969,10,176851241387883803,1,2,33),(337973,10,97504760941827295,1,2,35),(337999,10,431998835749397861,1,1,1)]
def pmLateBlock314953_29 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(338027,10,625793495499916609,1,1,2),(338119,10,514334120764352381,1,1,1),(338137,10,299365774429972643,1,2,34),(338153,10,585435130490097139,1,1,2),(338159,10,686729480707084933,1,1,1),(338167,10,249640037633453933,1,2,34),(338183,10,105880344572704957,1,2,34),(338197,10,671628657925617215,1,1,1),(338203,10,345294992061389873,1,1,3),(338207,10,508466585191256437,1,1,2),(338237,10,40728190001383303,1,2,66),(338263,10,180781638222261581,1,2,34),(338267,10,40659140268444529,1,2,65),(338279,10,424713705760940701,1,1,1),(338287,10,359252929386945797,1,2,33),(338293,10,363701099308744991,1,1,2),(338309,10,473493166672948207,1,1,2),(338323,10,432060164396340233,1,1,1),(338347,10,315118985691283841,1,1,2),(338369,10,552692541410563819,1,1,1),(338383,10,307862619422110949,1,2,193),(338389,10,4288750638105599,1,2,33),(338407,10,43902852648375581,1,2,65),(338413,10,372390769246994807,1,1,1),(338449,10,211615342489465979,1,2,34),(338473,10,114177394165498931,1,2,65),(338497,10,479123657498476907,1,1,2),(338543,10,25703199540148741,1,2,66),(338567,10,147143464124614717,1,2,34),(338573,10,84893086931158423,1,2,65),(338579,10,165604242066088201,1,2,98),(338609,10,476520480350151067,1,1,2),(338659,10,186667720128036377,1,2,33),(338669,10,418393740404862583,1,1,4),(338683,10,638893800381019793,1,1,1),(338687,10,60555645869169877,1,2,34),(338707,10,5144481624690569,1,2,33),(338747,10,1820550973797841,1,2,66),(338753,10,676136180136023659,1,1,2),(338777,10,541941767881876771,1,1,2),(338803,10,563229981302841449,1,1,1),(338839,10,581865378733955213,1,1,7),(338867,10,176500046024706985,1,2,65),(338893,10,606874965918246359,1,1,2),(338909,10,220030850571538855,1,1,1),(338959,10,240532662584507429,1,2,33),(338993,10,349112738197475611,1,1,2),(338999,10,262143458189942701,1,1,1)]
def pmLateBlock314953_30 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(339023,10,479356203762043237,1,1,2),(339049,10,530419412909735795,1,1,5),(339103,10,109791719244533,1,2,65),(339107,10,617311364765629657,1,1,1),(339127,10,208432018515253805,1,2,33),(339139,10,400955065499958905,1,1,3),(339173,10,573837305774021071,1,1,2),(339187,10,98116362717193193,1,2,34),(339223,10,216016964479959053,1,2,35),(339239,10,360175847099188573,1,1,1),(339247,10,153713789628826565,1,2,33),(339257,10,612330497446770307,1,1,1),(339289,10,387125559316885283,1,1,4),(339307,10,318355057696427585,1,1,3),(339323,10,525687214789269265,1,1,3),(339373,10,212747508131336759,1,2,34),(339413,10,71744787157084159,1,2,161),(339433,10,629913444548282099,1,1,1),(339467,10,707606531327238241,1,1,2),(339517,10,130528711181379719,1,2,34),(339527,10,558986040401675005,1,1,3),(339539,10,432939756326701513,1,1,3),(339583,10,424932017597392469,1,1,2),(339589,10,32104239429774575,1,2,36),(339617,10,450334039055720779,1,1,2),(339637,10,570755915977994591,1,1,2),(339649,10,527440100780638187,1,1,1),(339653,10,567158312334427183,1,1,1),(339659,10,361933951316262433,1,1,3),(339673,10,575803680274089635,1,1,3),(339679,10,355999881320809013,1,1,1),(339707,10,482226919356787345,1,1,1),(339727,10,137153293053074213,1,2,65),(339749,10,254183718544083727,1,1,1),(339769,10,202440526687961219,1,1,2),(339799,9,384801812096760653,1,1,6),(339817,9,29796742446968435,1,2,65),(339827,9,555359363862295657,1,1,2),(339839,9,218781026613044053,1,2,72),(339863,9,30529786921483405,1,2,67),(339887,9,551858885834672197,1,1,2),(339943,9,190503620615596829,1,2,34),(339959,9,717031294693728877,1,1,1)]
def pmLateBlock314953_31 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(340007,9,575175946226424925,1,1,1),(340027,9,488859151406581457,1,1,2),(340037,9,310596175551791023,1,1,1),(340049,9,433993333600300987,1,1,1),(340057,9,657845635161939491,1,1,1),(340063,9,103922497159809461,1,2,34),(340073,9,441865209217119091,1,1,2),(340079,9,91504079725930501,1,2,161),(340127,9,68618816748470005,1,2,65),(340129,9,271861570313259851,1,1,1),(340169,9,200804236844609875,1,2,65),(340183,9,718332986180047565,1,1,1),(340237,9,498140823239932439,1,1,1),(340267,9,337169728911776513,1,1,1),(340283,9,25855351424025553,1,2,67),(340297,9,485307823968539603,1,1,1),(340337,9,304874182491768667,1,1,2),(340339,9,64930007328667241,1,2,33),(340387,9,582823042578048473,1,1,1),(340393,9,14653614137379251,1,2,34),(340409,9,502899012315208963,1,1,5),(340429,9,559544162998481879,1,1,2),(340447,9,646853001223246133,1,1,2),(340477,9,348462911392895303,1,1,1),(340519,9,419721325419740765,1,1,3),(340559,9,418375720813436773,1,1,1),(340573,9,646983511634593319,1,1,1),(340577,9,600699217773756427,1,1,2),(340583,9,538499752192915357,1,1,2),(340619,9,682874082785399521,1,1,1),(340633,9,326085481643573603,1,1,1),(340643,9,269979942923721433,1,1,4),(340657,9,110418027931191707,1,2,34),(340687,9,220795885911429605,1,1,1),(340693,9,696630383228512511,1,1,2),(340709,9,510178672178763727,1,1,2),(340723,9,97254582039923177,1,2,97),(340757,9,229810609411569727,1,1,2),(340777,9,182640116267168051,1,2,34),(340787,9,405415509006177577,1,1,1),(340793,9,480451826684859523,1,1,3),(340819,9,39288228042228425,1,2,65),(340849,9,359071488609644891,1,1,2),(340877,9,714794302502791831,1,1,2),(340889,9,259255282307008099,1,1,2),(340897,9,8138492671347275,1,2,33),(340903,9,176997887445030365,1,1,4),(340909,9,402896795406659639,1,1,1),(340913,9,649274885668814491,1,1,1),(340927,9,70349167809850517,1,2,34),(340933,9,146650479107130671,1,2,33),(340937,9,699971580206882899,1,1,2),(340939,9,158155797059168033,1,2,35),(340979,9,671016400980588265,1,1,1)]
def pmLateBlock314953_32 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(341017,9,703289693432223971,1,1,1),(341057,9,11578806181892971,1,2,34),(341059,9,247332949856200697,1,1,1),(341063,9,488518008267596029,1,1,2),(341087,9,263559312482278837,1,1,1),(341123,9,392917806166848313,1,1,3),(341179,9,474073006642032977,1,1,1),(341203,9,310796750255019593,1,1,3),(341219,9,714320592924352537,1,1,2),(341227,9,680178199903569857,1,1,1),(341233,9,568561646440325339,1,1,2),(341269,9,722579400982463039,1,1,1),(341273,9,318960956251725283,1,1,3),(341287,9,26516020730531165,1,2,35),(341303,9,632350099475397805,1,1,4),(341323,9,269657091683689121,1,1,2),(341333,9,255845834503418239,1,1,1),(341339,9,365453803501952881,1,1,2),(341347,9,113453237170259609,1,2,65),(341357,9,93750349766874871,1,1,2),(341423,9,83528609695247941,1,1,2),(341443,9,578785176643847033,1,1,3),(341459,9,654039501251765065,1,1,3),(341477,9,193298774822080207,1,1,2),(341507,9,273755793730698937,1,1,2),(341543,9,398482082207148637,1,1,2),(341557,9,50862796570266335,1,2,35),(341569,9,182967938821569899,1,1,2),(341597,9,190769908780022311,1,1,2),(341603,9,332132434706017177,1,1,1),(341617,9,272811834668240987,1,1,1),(341623,9,282991431186303725,1,1,4),(341647,9,503046991629547685,1,1,1),(341687,9,403129107892237357,1,1,2),(341729,9,561177306823171723,1,1,6),(341743,9,635847349904392325,1,1,8),(341749,9,558604992716552351,1,1,2),(341773,9,342712213902059543,1,1,3),(341777,9,709933126188967291,1,1,2),(341813,9,114379888491243487,1,1,1),(341827,9,121216633455867641,1,1,1),(341863,9,443543606667212957,1,1,2),(341879,9,273363890657847277,1,1,1),(341927,9,614453853310904797,1,1,2),(341947,9,409749837110478929,1,1,2),(341953,9,680848888715902187,1,1,1),(341959,9,472526558734557821,1,1,1),(341963,9,357265889530022689,1,1,2),(341983,9,459961963877164853,1,1,1)]
def pmLateBlock314953_33 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(342037,9,650692421996112191,1,1,1),(342047,9,532237668608152693,1,1,2),(342059,9,69127264304279041,1,2,34),(342073,9,662976406763089283,1,1,1),(342107,9,628672850981815921,1,1,2),(342143,9,423199758579732565,1,1,3),(342179,9,580127048578369753,1,1,1),(342187,9,547157635267859585,1,1,3),(342197,9,246326411784495967,1,1,2),(342233,9,100410163134978211,1,1,2),(342239,9,587541893141820469,1,1,2),(342257,9,346946212590662875,1,1,1),(342283,9,256453647245244257,1,1,2),(342299,9,137817795825835057,1,1,2),(342319,9,65888537945669573,1,1,1),(342337,9,182191262328536171,1,1,2),(342347,9,726670698225424033,1,1,2),(342359,9,364380954949123405,1,1,1),(342373,9,641255546816005199,1,1,2),(342379,9,169022202678563393,1,1,3),(342389,9,414559807863542047,1,1,2),(342449,9,486867261382753435,1,1,5),(342467,9,176924429290940281,1,1,2),(342527,9,481256031877677013,1,1,1),(342569,9,81740733574927411,1,1,1),(342593,9,516765378094109035,1,1,3),(342599,9,1276948077768445,1,1,3),(342607,9,291292542911168357,1,1,1),(342647,9,389343430366316269,1,1,2),(342653,9,334539321426055111,1,1,2),(342659,9,210207469061941561,1,1,1),(342673,9,132976059916525307,1,1,1),(342697,9,8350824588007091,1,2,33),(342733,9,552600894947223767,1,1,1),(342757,9,344461974151704527,1,1,2),(342799,9,268587079119423269,1,1,2),(342803,9,328206155187136393,1,1,1),(342863,8,658842883936019557,1,1,2),(342869,8,578456188120784767,1,1,1),(342899,8,290193046606803049,1,1,2),(342929,8,721972014787875835,1,1,3),(342949,8,660176076396127631,1,1,1),(342989,8,202661477351892439,1,1,2)]
def pmLateBlock314953_34 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(343019,8,78445193663464129,1,1,2),(343037,8,214444964948996935,1,1,3),(343073,8,321306145877949643,1,1,3),(343087,8,153773992508143301,1,1,2),(343153,8,681838758814371419,1,1,2),(343163,8,295057371596354065,1,1,3),(343177,8,406171661092301843,1,1,1),(343193,8,468243197039227747,1,1,2),(343199,8,340576090015906549,1,1,2),(343219,8,482223877358129321,1,1,2),(343237,8,646141512826587695,1,1,1),(343243,8,304345749571828769,1,1,1),(343289,8,82179769214287171,1,1,2),(343303,8,182882347878487229,1,1,1),(343307,8,134176599738133345,1,1,1),(343313,8,487380184489812859,1,1,1),(343327,8,301447801537279349,1,1,1),(343333,8,178963011489526031,1,1,2),(343373,8,171886831851362647,1,1,2),(343423,8,709659187647965525,1,1,3),(343433,8,464858305093382419,1,1,2),(343489,8,508834427244542699,1,1,1),(343517,8,361851745940474791,1,1,2),(343529,8,53127920021452531,1,1,2),(343543,8,12082883017013357,1,2,34),(343559,8,578191368088025533,1,1,4),(343579,8,572326599346953521,1,1,2),(343627,8,704056260988069793,1,1,2),(343639,8,451089894924344909,1,1,2),(343649,8,480604079724821515,1,1,1),(343667,8,628544725073690473,1,1,2),(343709,8,134672008518757735,1,1,1),(343727,8,229849447161592645,1,1,1),(343769,8,726276600874366627,1,1,2),(343787,8,310932742605007297,1,1,2),(343817,8,13962660989679763,1,1,2),(343823,8,511773466851423013,1,1,3),(343829,8,242813228520678463,1,1,4),(343913,8,282186082956148339,1,1,2),(343933,8,207116302795251911,1,1,1),(343943,8,372427567646867773,1,1,3),(343963,8,549770435567292593,1,1,3),(343997,8,623188231559728135,1,1,4)]
def pmLateBlock314953_35 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(344017,8,96280576040576315,1,1,3),(344039,8,538300725924424477,1,1,1),(344053,8,732456286587035039,1,1,1),(344083,8,245551519632064649,1,1,1),(344117,8,576444384091757791,1,1,2),(344153,8,355850364434452003,1,1,1),(344167,8,535850069921381789,1,1,2),(344173,8,618589446785369591,1,1,2),(344189,8,102167655757233607,1,1,2),(344207,8,227351961841136293,1,1,2),(344209,8,503861192850103547,1,1,1),(344213,8,237508483899469759,1,1,2),(344237,8,468262322344171831,1,1,2),(344243,8,670975494746926249,1,0,0),(344257,8,184559642958526955,1,1,3),(344263,8,628957837787355005,1,1,4),(344269,8,21406389903054551,1,1,2),(344273,8,334099188793055803,1,1,1),(344293,8,545024269401963983,1,1,1),(344327,8,11814363867302077,1,2,97),(344347,8,691696982341903409,1,1,2),(344353,8,345251595689453003,1,1,3),(344363,8,229791983341622017,1,1,2),(344417,8,577074335974701835,1,1,1),(344423,8,708117722711868061,1,0,0),(344453,8,436493012521350127,1,1,1),(344479,8,345501737059277813,1,1,1),(344483,8,377665482586631641,1,1,2),(344497,8,66644035942720667,1,1,1),(344543,8,356625473631772981,1,1,1),(344567,8,509637812572025965,1,1,9),(344587,8,98492950830883937,1,1,1),(344599,8,137890229131026701,1,1,2),(344629,8,464961922829616863,1,1,5),(344683,8,35967145707913025,1,1,1),(344719,8,77220271658470565,1,1,1),(344749,8,457019010124006199,1,1,1),(344753,8,171870030575294875,1,1,3),(344759,8,407554431069577261,1,1,2),(344797,8,303369677057252519,1,1,1),(344819,8,628431246055776745,1,1,3),(344843,8,170734913516945761,1,1,1),(344857,8,555925672986846179,1,1,2),(344873,8,110359954175459635,1,1,1),(344887,8,330568787324005037,1,1,1),(344893,8,585082795322681735,1,0,0),(344909,8,153438691046229847,1,1,1),(344917,8,284411726636066687,1,1,1),(344957,8,451483671318537415,1,1,5),(344959,8,235988684601491285,1,1,1),(344963,8,722488717292881465,1,0,0),(344969,8,460572353719127827,1,1,2),(344987,8,397463498842959025,1,1,1)]
def pmLateBlock314953_36 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(345019,8,262345875967302737,1,1,1),(345047,8,701426092848288205,1,0,0),(345067,8,76904608119057089,1,1,2),(345089,8,329868442161790507,1,1,2),(345109,8,10268097585587519,1,1,2),(345133,8,63848911718311607,1,1,2),(345139,8,215883682985445929,1,1,1),(345193,8,543470774343120755,1,1,1),(345229,8,364639090997000087,1,1,1),(345259,8,250437249275881601,1,1,1),(345263,8,725848683593337157,1,0,0),(345307,8,325990969730953457,1,1,1),(345329,8,544799823512645851,1,1,2),(345379,8,484229631026031449,1,1,1),(345413,8,288254966246117551,1,1,1),(345463,8,79145344761730541,1,1,1),(345473,8,602553739642125739,1,0,0),(345487,8,606061735362050981,1,0,0),(345517,8,309932073362954807,1,1,1),(345533,8,1861966409427463,1,1,1),(345547,8,339273016504127777,1,1,1),(345599,8,475741478193087445,1,1,1),(345607,8,355793191290517949,1,1,1),(345637,8,4778181351564815,1,1,3),(345643,8,5394858574603265,1,1,1),(345659,8,656382299293328593,1,0,0),(345673,8,289854219997404371,1,1,1),(345679,8,284062937080406885,1,1,5),(345707,8,609117872094950209,1,1,1),(345727,8,336168812217255509,1,1,1),(345733,8,551007402775127279,1,1,1),(345739,8,555317546144364257,1,1,1),(345749,8,2365443927780799,1,1,2),(345757,8,677536153808225639,1,0,0),(345769,8,206881419694404275,1,1,6),(345817,8,630137043683647139,1,0,0),(345823,8,633302927014574645,1,0,0),(345853,8,157546414712934983,1,1,1),(345869,8,126837530837534743,1,1,1),(345887,8,367954010253737845,1,1,4),(345889,8,171124580104790987,1,1,1),(345907,8,389127138748866857,1,1,1),(345923,8,48863524927241977,1,1,2),(345937,8,19831814138950331,1,1,2),(345953,8,116544902106265867,1,1,2),(345979,8,736238795448744209,1,0,0)]
def pmLateBlock314953_37 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(346013,8,127817320428913255,1,1,7),(346043,8,214300782380118097,1,1,1),(346079,8,174122059991488309,1,1,2),(346097,8,579456476844363739,1,0,0),(346117,8,198777539685343343,1,1,2),(346133,8,641996833595578687,1,0,0),(346139,8,281849703239218993,1,1,4),(346147,8,116354780490613337,1,1,1),(346169,8,108985995733998979,1,1,1),(346187,8,441556359493728673,1,1,1),(346217,8,325247452306361203,1,1,2),(346223,8,620857160527511557,1,0,0),(346259,8,579924538329638665,1,0,0),(346303,8,314569174181436821,1,1,1),(346309,8,295190746708157999,1,1,1),(346337,8,124543833428859019,1,1,1),(346349,8,398136678711354487,1,1,1),(346369,8,513615258689890091,1,0,0),(346373,8,600511063385300335,1,0,0),(346393,8,289832651379728867,1,1,2),(346397,8,486955245614749159,1,1,2),(346399,8,288256299625025909,1,1,1),(346429,8,350409648713643911,1,1,1),(346433,8,141272808211549291,1,1,2),(346439,8,27530310072400381,1,1,1),(346447,8,345449730499177061,1,1,1),(346453,8,549099660136867199,1,0,0),(346547,8,11414916159580585,1,1,4),(346553,8,723622795067004163,1,0,0),(346559,8,627273312505178773,1,0,0),(346589,8,261989588389263271,1,1,1),(346607,8,142791135019257733,1,1,2),(346639,7,89662803961248293,1,1,1),(346649,7,367890537608169187,1,1,2),(346657,7,436550127883559627,1,1,1),(346667,7,270392906193899521,1,1,1),(346699,7,658279688706055073,1,1,1),(346763,7,443176883458200289,1,1,2),(346793,7,408306513375938227,1,1,2),(346849,7,395630323556532875,1,1,1),(346867,7,335099228386537961,1,1,2),(346873,7,490519249437221699,1,1,2),(346877,7,229125418146801223,1,1,2),(346903,7,563755324825232909,1,1,1),(346933,7,559475846234381279,1,1,2),(346939,7,479064615685133777,1,1,2),(346943,7,89487533177741845,1,1,1)]
def pmLateBlock314953_38 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(347003,7,42437190209907985,1,1,1),(347057,7,237000249375323803,1,1,2),(347059,7,277301067090578345,1,1,1),(347063,7,181917401137855789,1,1,2),(347069,7,312850908996556807,1,1,2),(347099,7,98654600997176305,1,1,1),(347129,7,622966244428130371,1,0,0),(347143,7,111877333744748477,1,1,1),(347167,7,590096466167914613,1,1,1),(347177,7,312878099766521395,1,1,4),(347183,7,409546657938079429,1,1,1),(347197,7,664067702195101319,1,1,1),(347227,7,108912106600794737,1,1,1),(347233,7,520158789793325579,1,1,1),(347239,7,664348386736183709,1,0,0),(347287,7,382079866761850253,1,1,2),(347297,7,601047755597502283,1,0,0),(347317,7,401242755885659999,1,1,1),(347329,7,600392766075270635,1,0,0),(347359,7,712780105300150325,1,0,0),(347437,7,629998347774434231,1,0,0),(347443,7,117386501127202601,1,1,2),(347489,7,285363097495713547,1,1,1),(347513,7,338289387431518147,1,1,2),(347519,7,266911986228248917,1,1,1),(347533,7,405156929183829143,1,1,3),(347539,7,355581314215227401,1,1,1),(347563,7,510303584719234433,1,0,0),(347587,7,180528990033259385,1,1,7),(347609,7,637510066030543267,1,0,0),(347629,7,579349033617941879,1,0,0),(347707,7,489005687397897425,1,1,1),(347717,7,264606823664031151,1,1,1),(347729,7,224310196136502715,1,1,3),(347759,7,463046095546365445,1,1,1),(347773,7,707239101404165063,1,0,0),(347779,7,334828991297938745,1,1,1),(347813,7,343467372479519887,1,1,1),(347849,7,51418628001441619,1,1,2),(347899,7,484503798374832785,1,0,0),(347933,7,343814821157086183,1,1,4),(347959,7,531149540356394669,1,1,2),(347969,7,31484662222817899,1,1,1),(347983,7,685016789264388197,1,0,0),(347987,7,422200407751397065,1,1,4),(347989,7,518248177585832831,1,1,2),(347993,7,471616966686742819,1,1,2)]
def pmLateBlock314953_39 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(348017,7,421136889870187867,1,1,1),(348043,7,51282697387650017,1,1,1),(348053,7,317094069598851775,1,1,4),(348077,7,368488097470540855,1,1,1),(348149,7,264079573775502751,1,1,2),(348163,7,622370021133471929,1,0,0),(348217,7,668662504716649859,1,0,0),(348239,7,497256461935246693,1,0,0),(348247,7,500444235757031501,1,1,2),(348253,7,544836115638311975,1,1,1),(348259,7,327129355967417753,1,1,1),(348269,7,131008340126410231,1,1,2),(348287,7,131731396724625493,1,1,2),(348323,7,704885920380365017,1,0,0),(348353,7,405422003277646315,1,1,7),(348367,7,161510786289416165,1,1,1),(348389,7,416046977936293327,1,1,2),(348407,7,87830253555853165,1,1,1),(348437,7,425148205240958527,1,1,2),(348443,7,139148787065852977,1,1,1),(348457,7,411929134564730675,1,1,1),(348463,7,309200014838063045,1,1,1),(348487,7,167665686026373629,1,1,1),(348527,7,11150887031483653,1,1,2),(348547,7,724133282659079225,1,0,0),(348553,7,175587207571461395,1,1,1),(348563,7,520063559088587785,1,1,3),(348583,7,461270135365694429,1,1,1),(348617,7,71620254487139923,1,1,1),(348637,7,366232216747638695,1,1,1),(348709,7,679422806694052367,1,0,0),(348739,7,176076258700973561,1,1,1),(348757,7,304101030630976127,1,1,2),(348779,7,621671120308494145,1,0,0),(348827,7,538618644637644721,1,0,0),(348833,7,470588168812385611,1,1,2),(348883,7,590605707798891593,1,0,0),(348889,7,278681481404267171,1,1,1),(348917,7,126184220220470431,1,1,2),(348919,7,714510236554346861,1,0,0),(348949,7,425988011170887743,1,1,1),(348989,7,268610041397201287,1,1,1)]
def pmLateBlock314953_40 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(349039,7,65379347284307717,1,1,1),(349043,7,338417572210819177,1,1,2),(349079,7,131505836341350541,1,1,1),(349093,7,286021901669092751,1,1,1),(349099,7,417830177376193409,1,1,1),(349109,7,540355566080594527,1,0,0),(349177,7,367893950931103811,1,1,2),(349183,7,736828342377325013,1,0,0),(349187,7,570251250575885497,1,0,0),(349199,7,676160799383878693,1,0,0),(349303,7,299074586501679341,1,1,1),(349313,7,320372370164365483,1,1,5),(349337,7,578413011890711395,1,0,0),(349369,7,300053906487569411,1,1,2),(349373,7,486090566930558215,1,0,0),(349379,7,534125745401433721,1,0,0),(349387,7,616502785015055393,1,0,0),(349397,7,34157810275599103,1,1,2),(349403,7,192146703118338289,1,1,1),(349409,7,354342931419042955,1,1,1),(349423,7,333733560256106117,1,1,1),(349477,7,478681094537304335,1,1,3),(349493,7,386608479706570207,1,1,2),(349499,7,427674204833028049,1,0,0),(349507,7,105588296113077497,1,1,2),(349519,7,662009344463359589,1,0,0),(349529,7,102389978098169635,1,1,3),(349579,7,9167172824781281,1,1,1),(349589,7,730829709771997375,1,0,0),(349603,7,104582579289029081,1,1,1),(349663,7,669121775557594421,1,0,0),(349667,7,513793657617474841,1,0,0),(349697,7,103861872362993707,1,1,2),(349709,7,156293226177678103,1,1,3),(349717,7,605011765894631231,1,0,0),(349729,7,320625616885980875,1,1,1),(349753,7,549533250914943875,1,0,0),(349759,7,269089991703279893,1,1,1),(349787,7,133692355567477873,1,1,1),(349793,7,581476714783241227,1,0,0),(349813,7,256140106268936735,1,1,1),(349829,7,285697217620518127,1,1,2),(349837,7,176361579462193559,1,1,1),(349849,7,176497565264622947,1,1,2),(349907,7,168441319657556041,1,1,2),(349913,7,462328273739239075,1,0,0),(349919,7,475390926349867573,1,0,0),(349927,7,672958810273795613,1,0,0),(349933,7,744582232485898871,1,0,0),(349939,7,274251957558668777,1,1,1),(349949,7,467867657825882695,1,0,0),(349963,7,296424465829426529,1,1,1),(349967,7,644800831490734885,1,0,0)]
def pmLateBlock314953_41 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(350003,7,249552322340331817,1,1,2),(350033,7,719281198772814523,1,0,0),(350039,7,599043837459538765,1,0,0),(350087,7,66979729431363901,1,1,1),(350089,7,407367377837142803,1,1,1),(350093,7,393293334976642711,1,1,2),(350107,7,606719917231708337,1,0,0),(350137,7,61289484011903747,1,1,1),(350159,7,700097601204196069,1,0,0),(350179,7,480426791838623513,1,0,0),(350213,7,132024313791705199,1,1,2),(350219,7,123853743504708193,1,1,5),(350237,7,150700539407263975,1,1,1),(350249,7,2026072623049267,1,1,1),(350257,7,151805157268040987,1,1,2),(350293,7,593432596646828159,1,0,0),(350347,7,7479145013799137,1,1,2),(350377,7,163250464240659635,1,1,3),(350423,7,359158933328030413,1,1,1),(350429,7,243127452291803815,1,1,3),(350437,7,703786330720654799,1,0,0),(350443,7,272247868120189889,1,1,2),(350447,7,226831338638817925,1,1,1),(350453,7,291153342641193631,1,1,2),(350459,7,128130101577139345,1,1,1),(350503,7,738621137657018717,1,0,0),(350549,7,527254397473498495,1,0,0),(350563,7,423848428070572697,1,0,0),(350587,7,588652122012476177,1,0,0),(350593,7,64745917148324267,1,1,1),(350629,7,604576566293232527,1,0,0),(350657,7,285500737922975467,1,1,2),(350663,7,230593806062597245,1,1,1),(350677,7,506099295145509887,1,0,0),(350699,7,343161969731352769,1,0,0),(350719,7,626637661436571605,1,0,0),(350737,7,499079837078414459,1,0,0),(350747,7,581381539576635697,1,0,0),(350767,7,406050400583058629,1,0,0),(350783,7,667614684696929557,1,0,0),(350789,7,706105723374842287,1,0,0),(350803,7,128449839348327881,1,1,1),(350809,7,132334004728516643,1,1,1),(350843,7,695063855946831889,1,0,0),(350887,7,64441900796866781,1,1,2),(350899,7,385863773000435369,1,1,2),(350947,7,456162169277816345,1,0,0),(350963,7,708683489468115433,1,0,0),(350989,7,35981078971653143,1,1,3)]
def pmLateBlock314953_42 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(351047,7,475260291822466045,1,0,0),(351053,7,533867989807578967,1,0,0),(351059,7,216926870174548681,1,1,2),(351077,7,291416954352557647,1,1,2),(351097,7,313606960433898947,1,1,2),(351133,7,744831140403689063,1,0,0),(351157,7,612649410926455391,1,0,0),(351179,7,47304005666201377,1,1,2),(351217,7,144497190143161307,1,1,1),(351223,7,497248457445961325,1,0,0),(351229,7,238496732249678663,1,1,1),(351257,7,725339208347255011,1,0,0),(351259,7,232566785091169073,1,1,4),(351269,7,564653834134672399,1,0,0),(351287,7,404096015835353005,1,0,0),(351293,7,521874443887914631,1,0,0),(351343,6,124218462225564677,1,1,2),(351347,6,6049723780697449,1,1,1),(351383,6,464059036078906765,1,0,0),(351397,6,42496750829867663,1,1,1),(351413,6,201402294615877471,1,1,2),(351437,6,630007784080098007,1,0,0),(351469,6,207405292294232183,1,1,1),(351479,6,178399896059702125,1,1,4),(351497,6,455491841452633747,1,0,0),(351503,6,427970629286193445,1,1,3),(351517,6,401724985926793703,1,1,1),(351529,6,426845660656763699,1,1,1),(351563,6,554311265239966369,1,0,0),(351587,6,564276922940509849,1,0,0),(351599,6,298199821072507141,1,1,2),(351643,6,589954613719275185,1,0,0),(351707,6,197947556664200689,1,1,2),(351727,6,327803485361331077,1,1,1),(351733,6,414002159205049247,1,0,0),(351749,6,286623564959624815,1,1,6),(351763,6,87946797679425161,1,1,1),(351773,6,347085337687824103,1,1,7),(351803,6,24209194209146065,1,1,1),(351829,6,401173428189910655,1,1,1),(351847,6,52806172980214685,1,1,1),(351859,6,21833353655445353,1,1,3),(351887,6,334232939088511141,1,1,2),(351913,6,72095827966683827,1,1,2),(351929,6,574844842702601731,1,0,0),(351959,6,65922182145263821,1,1,2)]
def pmLateBlock314953_43 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(352007,6,181469251589129917,1,1,2),(352043,6,185402014311600385,1,1,3),(352049,6,681625669833269275,1,0,0),(352057,6,178910460449132675,1,1,3),(352069,6,233100269559358127,1,1,1),(352097,6,168600566918951179,1,1,2),(352109,6,318603502660098295,1,1,1),(352123,6,256646763454226705,1,1,4),(352133,6,445905332408818159,1,0,0),(352193,6,74979662171981035,1,1,1),(352217,6,66404315558419363,1,1,1),(352229,6,716474463907201231,1,0,0),(352237,6,149891623307763575,1,1,1),(352249,6,284307441258744899,1,1,1),(352267,6,306884349650063969,1,1,1),(352273,6,716979541596070523,1,0,0),(352309,6,563088387458010335,1,0,0),(352327,6,658319234552993021,1,0,0),(352333,6,421687962695266391,1,0,0),(352349,6,459498480224336935,1,0,0),(352357,6,330401931365912399,1,1,2),(352369,6,504341524554383963,1,0,0),(352399,6,41198929591444133,1,1,1),(352403,6,646036112597122825,1,0,0),(352459,6,712678368813320225,1,0,0),(352483,6,446334617557181465,1,1,6),(352489,6,220820173224150515,1,1,3),(352523,6,265738034597410657,1,1,2),(352543,6,113363966268744053,1,1,1),(352579,6,266910735590365433,1,1,1),(352589,6,4406177250979159,1,1,2),(352607,6,73315201376147125,1,1,3),(352637,6,69562818879134407,1,1,2),(352739,6,396244092537884953,1,1,1),(352753,6,369298849138979291,1,1,1),(352757,6,439213759274018719,1,0,0),(352813,6,249024280118795447,1,1,1),(352817,6,317673509971164955,1,1,4),(352819,6,19734861969733673,1,1,1),(352837,6,627988549544786351,1,0,0),(352853,6,175077504375286399,1,1,2),(352867,6,563921077891719065,1,0,0),(352883,6,752065504723174249,1,0,0),(352909,6,355993825027710359,1,1,2),(352939,6,725392585213308545,1,0,0),(352949,6,70744266983474527,1,1,2),(352973,6,729284619407126743,1,0,0)]
def pmLateBlock314953_44 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(353047,6,464126079699062285,1,0,0),(353057,6,639654863104487371,1,0,0),(353069,6,135527851647682999,1,1,1),(353099,6,138843916033507489,1,1,2),(353117,6,415102223908324135,1,0,0),(353147,6,435624447894400273,1,0,0),(353149,6,302373157607609543,1,1,1),(353173,6,89355059462751935,1,1,1),(353237,6,19962338187421183,1,1,1),(353293,6,471625284995772695,1,0,0),(353317,6,614007734710750223,1,0,0),(353329,6,598901131879721243,1,0,0),(353359,6,599101654947436901,1,0,0),(353429,6,242321768006169535,1,1,1),(353443,6,572180726712220889,1,0,0),(353453,6,736274120873348407,1,0,0),(353489,6,572164561640033851,1,0,0),(353527,6,737581750183488365,1,0,0),(353567,6,13759169023694197,1,1,2),(353603,6,700941165126919417,1,0,0),(353629,6,44950385361722663,1,1,1),(353653,6,731446748310076703,1,0,0),(353657,6,52545992557156291,1,1,2),(353677,6,555931715193042071,1,0,0),(353687,6,169046681567511181,1,1,1),(353699,6,433324963461343705,1,0,0),(353737,6,111207032637332051,1,1,2),(353747,6,626196294013342537,1,0,0),(353777,6,626426450557191643,1,0,0),(353783,6,145069658932396141,1,1,2),(353797,6,721180790490928751,1,0,0),(353807,6,753669554625314341,1,0,0),(353813,6,738045105701101375,1,0,0),(353819,6,287103039570505009,1,0,0),(353833,6,612953063072215091,1,0,0),(353867,6,711113225213122465,1,0,0),(353897,6,394166165061263731,1,0,0),(353917,6,581939042782788551,1,0,0),(353929,6,296710444184346131,1,1,2),(353939,6,199319821834171657,1,1,2)]
def pmLateBlock314953_45 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(354007,6,100190537463636173,1,1,1),(354023,6,158458250537512477,1,1,2),(354037,6,350991804406261919,1,1,1),(354043,6,491595882338773649,1,0,0),(354073,6,447344349723031523,1,0,0),(354097,6,2555817808480283,1,1,2),(354139,6,741344306323116401,1,0,0),(354143,6,512141746203565237,1,0,0),(354149,6,97685132067261007,1,1,2),(354163,6,669485510925304937,1,0,0),(354169,6,177934834188919235,1,1,3),(354209,6,447021080139828811,1,0,0),(354247,6,260157043318491773,1,0,0),(354253,6,414325956445258199,1,0,0),(354259,6,596141167834770761,1,0,0),(354307,6,539258683056298169,1,0,0),(354317,6,310376605028021527,1,1,2),(354323,6,653025904251195529,1,0,0),(354329,6,485694506586979555,1,0,0),(354337,6,420629024043964619,1,0,0),(354353,6,705891191240457499,1,0,0),(354373,6,303470537238923183,1,0,0),(354377,6,243126837912602323,1,0,0),(354443,6,471880390769361121,1,0,0),(354463,6,319914635035578101,1,0,0),(354469,6,336522244662099599,1,0,0),(354479,6,577926211885225285,1,0,0),(354533,6,642082868669814223,1,0,0),(354539,6,147688340580158401,1,1,2),(354553,6,146349422594169155,1,1,1),(354587,6,489219329321118769,1,0,0),(354619,6,136910270356722641,1,1,2),(354643,6,714300783848554697,1,0,0),(354647,6,119813587748347213,1,1,1),(354667,6,293395752156615233,1,1,1),(354689,6,449441904277696939,1,0,0),(354703,6,434795092233621413,1,0,0),(354727,6,701659549917955037,1,0,0),(354737,6,368590785444113563,1,0,0),(354743,6,17198216752286509,1,1,2),(354763,6,143292245492731169,1,1,1),(354779,6,694614437982906865,1,0,0),(354799,6,284222259057876869,1,1,2),(354829,6,264170451530186519,1,0,0),(354833,6,131157752252363899,1,1,2),(354839,6,641325290341867789,1,0,0),(354847,6,500814095114425973,1,0,0),(354869,6,312262802037923551,1,0,0),(354877,6,627318710920696967,1,0,0),(354883,6,249881338037872121,1,1,1),(354953,6,92095833769726483,1,1,1),(354973,6,32698338856839527,1,1,1),(354983,6,225276830939267293,1,1,3),(354997,6,282544438823460191,1,0,0)]
def pmLateBlock314953_46 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(355007,6,630378182190053269,1,0,0),(355009,6,519885099652115435,1,0,0),(355037,6,190698147167003815,1,1,3),(355039,6,570713190389872181,1,0,0),(355049,6,437710761842456563,1,0,0),(355057,6,71687704201645787,1,1,1),(355063,6,90278445369065837,1,1,2),(355073,6,77202352706466091,1,1,2),(355087,6,663983230629705509,1,0,0),(355093,6,190711221539065919,1,1,2),(355099,6,9630646084435505,1,1,1),(355109,6,586764979729172239,1,0,0),(355193,6,533795028867069379,1,0,0),(355297,6,161900975514711947,1,1,1),(355339,6,98388811556105825,1,1,3),(355343,6,364057815567461413,1,0,0),(355379,6,68114999282780713,1,1,5),(355417,6,82948113947920931,1,1,2),(355427,6,632686629736815001,1,0,0),(355457,6,194643929946861739,1,1,2),(355463,6,615339382320493117,1,0,0),(355483,6,253189161943902641,1,1,2),(355499,6,713537600041154689,1,0,0),(355507,6,288267290333065385,1,0,0),(355513,6,269647333447255043,1,0,0),(355519,6,525108605805554069,1,0,0),(355529,6,582014958695800147,1,0,0),(355549,6,692577999495949991,1,0,0),(355609,6,323002406694696419,1,0,0),(355633,6,271016794411583003,1,0,0),(355669,6,547235627981519231,1,0,0),(355679,6,518810419885558453,1,0,0),(355697,6,614572476970414939,1,0,0),(355717,6,317250896631721967,1,0,0),(355723,6,712751116750809569,1,0,0),(355753,6,519520153220117939,1,0,0),(355763,6,382917289417008553,1,0,0),(355777,6,144696417436658411,1,1,1),(355799,6,236507680873931725,1,0,0),(355819,6,311723675338525889,1,0,0),(355847,6,515451919740531133,1,0,0),(355913,6,581146136874992851,1,0,0),(355933,6,273862484700328487,1,1,1),(355939,6,736584575700753305,1,0,0),(355967,6,69155241107547733,1,1,1),(355969,6,154148977373141675,1,1,1)]
def pmLateBlock314953_47 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(356023,6,407336646928084013,1,0,0),(356039,6,414192345973833085,1,0,0),(356093,6,34279033258138183,1,1,7),(356113,6,398910237586767227,1,0,0),(356123,6,159874706743743025,1,1,1),(356129,6,59638775957007307,1,1,2),(356137,6,177937971530620211,1,1,1),(356143,6,424494337424080325,1,0,0),(356173,6,59491136488473431,1,1,2),(356197,6,564257397658960463,1,0,0),(356219,6,493785346185785617,1,0,0),(356243,6,494277665860807177,1,0,0),(356263,6,623926976536273373,1,0,0),(356299,6,95435036476486433,1,1,1),(356327,6,495550671076905757,1,0,0),(356333,6,400121188931161975,1,0,0),(356387,6,301895605823871577,1,0,0),(356443,6,201330736923846257,1,0,0),(356449,6,305401654823720459,1,0,0),(356453,6,594353384988528463,1,0,0),(356467,6,527829445211588969,1,0,0),(356479,6,220348984640290901,1,0,0),(356509,6,470351730804229991,1,0,0),(356549,6,481833912016690735,1,0,0),(356563,6,742578381275765321,1,0,0),(356579,6,196180190751992857,1,1,1),(356647,6,588598531752767837,1,0,0),(356663,6,587760473376862381,1,0,0),(356737,6,297593590241843627,1,0,0),(356803,6,473780367934041977,1,0,0),(356869,6,303625249650156143,1,0,0),(356887,6,207585895768062221,1,0,0),(356893,6,387316248542165735,1,0,0),(356927,6,551595783051506965,1,0,0),(356929,6,534652974525360491,1,0,0),(356933,6,210591200233331119,1,0,0),(356947,6,529628620293692873,1,0,0),(356969,6,406504627559816563,1,0,0),(356989,6,463790751603771335,1,0,0),(356999,6,236286462237831229,1,0,0)]
def pmLateBlock314953_48 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(357047,6,127803633753849901,1,1,2),(357073,6,111868374998922299,1,1,1),(357079,6,157257592897592525,1,0,0),(357083,6,391358284979959537,1,0,0),(357103,6,121855387908859013,1,1,3),(357107,6,161192608391416297,1,1,2),(357109,6,413812280957035679,1,0,0),(357139,6,759998635433734025,1,0,0),(357179,6,50850539355600337,1,1,1),(357229,6,574272598868970743,1,0,0),(357263,6,720077355940829605,1,0,0),(357283,6,632150437809237977,1,0,0),(357293,6,81831919180750903,1,1,3),(357319,6,61717520284792445,1,1,1),(357349,6,447924401293337807,1,0,0),(357353,6,224367288929354995,1,0,0),(357359,6,633450782017980805,1,0,0),(357377,6,294739948005895723,1,0,0),(357389,6,565273842009100567,1,0,0),(357437,6,720970981855303303,1,0,0),(357473,5,275654601526635019,1,1,2),(357503,5,82655656306043989,1,1,2),(357509,5,720003269330959087,1,0,0),(357517,5,660481242651920279,1,0,0),(357559,5,392686551704605229,1,0,0),(357563,5,746439476507345233,1,0,0),(357583,5,309732009013842917,1,0,0),(357587,5,227748554583092809,1,0,0),(357593,5,444555889266312355,1,0,0),(357613,5,22535443322585207,1,1,1),(357619,5,545097760669858793,1,0,0),(357649,5,319105543922285435,1,0,0),(357653,5,601305724775162431,1,0,0),(357667,5,131517245133644633,1,1,1),(357677,5,139183398777144247,1,1,2),(357683,5,12267700890672937,1,1,2),(357689,5,196470947977830019,1,1,2),(357703,5,170473818451179005,1,1,4),(357727,5,261488514295372469,1,0,0),(357733,5,397385719497121871,1,0,0),(357737,5,370877159209454707,1,0,0),(357739,5,148950151773697601,1,1,2),(357767,5,587260554122665789,1,0,0),(357779,5,309091889834186761,1,0,0),(357787,5,740249759646625457,1,0,0),(357793,5,615300378746270795,1,0,0),(357809,5,439104319566620827,1,0,0),(357817,5,72868815630905603,1,1,1),(357823,5,110648654012604053,1,1,1),(357829,5,698487713679204143,1,0,0),(357839,5,103263957966194917,1,1,2),(357859,5,233314341244351769,1,1,1),(357913,5,353405831372554979,1,0,0),(357977,5,328279539536878627,1,0,0),(357983,5,665653703636094901,1,0,0),(357989,5,123968197768199503,1,1,3),(357997,5,461851633834677239,1,0,0)]
def pmLateBlock314953_49 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(358069,5,172214548679285087,1,1,2),(358073,5,758364794565408259,1,0,0),(358103,5,319943402458245325,1,0,0),(358109,5,394582687797076135,1,0,0),(358153,5,304574295615328403,1,0,0),(358157,5,685891718895478807,1,0,0),(358159,5,711220456979034917,1,0,0),(358213,5,971706274679471,1,1,1),(358223,5,741476733424357477,1,0,0),(358229,5,534001872625576831,1,0,0),(358243,5,244188616093061273,1,0,0),(358273,5,288958170090264491,1,0,0),(358277,5,119538396001030639,1,1,2),(358279,5,631420039050750269,1,0,0),(358297,5,394371253171206755,1,0,0),(358313,5,567849693241534387,1,0,0),(358327,5,146708762193940781,1,1,2),(358349,5,484735701227696599,1,0,0),(358417,5,671559086631524987,1,0,0),(358427,5,289122283712825137,1,0,0),(358447,5,502712903156366021,1,0,0),(358459,5,292727957803814609,1,0,0),(358483,5,341338024564933577,1,0,0),(358487,5,440236852933929037,1,0,0),(358573,5,329507326013165879,1,0,0),(358607,5,140102008680595429,1,1,1),(358613,5,160469756384765695,1,1,7),(358637,5,193000517760631927,1,1,1),(358669,5,202249392594289175,1,1,1),(358697,5,246104707051188019,1,1,2),(358703,5,466197149286266821,1,0,0),(358727,5,677600587176262141,1,0,0),(358733,5,11470048313435479,1,1,1),(358747,5,340257033920398193,1,0,0),(358769,5,145317787255533403,1,1,6),(358783,5,618162022325800277,1,0,0),(358829,5,610935790302481975,1,0,0),(358847,5,480134300890847893,1,0,0),(358859,5,265600818011796769,1,0,0),(358867,5,720609849468815177,1,0,0),(358879,5,542576933743149365,1,0,0),(358903,5,667165543736679533,1,0,0),(358907,5,750010706829855121,1,0,0),(358909,5,12775889856616775,1,1,1),(358973,5,564385980868818055,1,0,0),(358979,5,309086947367796217,1,0,0),(358987,5,561707515594666913,1,0,0),(358993,5,139435418575946171,1,1,1),(358999,5,13285104619897421,1,1,2)]
def pmLateBlock314953_50 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(359027,5,103216018368312169,1,1,1),(359063,5,369279615365233549,1,0,0),(359069,5,151464732164409703,1,1,3),(359137,5,706909972696248971,1,0,0),(359147,5,531787877891904961,1,0,0),(359153,5,476082831262752475,1,0,0),(359167,5,283037871747820757,1,0,0),(359207,5,307501934864399197,1,0,0),(359209,5,680928490969127219,1,0,0),(359243,5,279942392637532321,1,1,2),(359263,5,224003348618107061,1,0,0),(359267,5,342286120176987289,1,0,0),(359279,5,214053408087760645,1,1,5),(359299,5,571793465279702585,1,0,0),(359323,5,326566048927739057,1,0,0),(359327,5,147589859286068725,1,1,3),(359357,5,368091356140529671,1,0,0),(359377,5,5013353841643835,1,1,6),(359389,5,295159282940998055,1,0,0),(359407,5,511533459233630597,1,0,0),(359417,5,540311843812890691,1,0,0),(359449,5,671968392339259619,1,0,0),(359477,5,719520609465759967,1,0,0),(359483,5,90386981240402641,1,1,1),(359509,5,283390945934457983,1,0,0),(359539,5,416617800315348329,1,0,0),(359587,5,640996090280178905,1,0,0),(359599,5,2388706522138949,1,1,2),(359657,5,425816509358789107,1,0,0),(359663,5,521773144321408645,1,0,0),(359713,5,153241727105552843,1,0,0),(359719,5,615399222482007389,1,0,0),(359747,5,206128131217712377,1,0,0),(359753,5,531874971682336723,1,0,0),(359767,5,287418495027519821,1,0,0),(359783,5,285357444876775069,1,0,0),(359837,5,547090930965799015,1,0,0),(359869,5,468287101575877127,1,0,0),(359897,5,726129480285385123,1,0,0),(359929,5,326022589695058499,1,0,0),(359987,5,229221382138643497,1,0,0)]
def pmLateBlock314953_51 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(360007,5,471768172107518717,1,0,0),(360023,5,753271733551777357,1,0,0),(360037,5,324807229501130063,1,0,0),(360049,5,707972689426708571,1,0,0),(360089,5,536441158849871203,1,0,0),(360163,5,593213963478389273,1,0,0),(360167,5,40166329246289437,1,1,1),(360169,5,489548367033129971,1,0,0),(360187,5,15490013019656849,1,1,1),(360197,5,546264550691707759,1,0,0),(360223,5,378062528569282421,1,0,0),(360229,5,512999565729291023,1,0,0),(360257,5,339474880118520427,1,0,0),(360287,5,511724115236945077,1,0,0),(360289,5,572599748393259275,1,0,0),(360293,5,321911313583022671,1,0,0),(360317,5,316492486007500999,1,0,0),(360323,5,466749485646246457,1,0,0),(360337,5,344593946243786747,1,0,0),(360407,5,756641702792914381,1,0,0),(360439,5,477226772854526573,1,0,0),(360457,5,582090175298649491,1,0,0),(360497,5,321587912564634907,1,0,0),(360509,5,693850745675928199,1,0,0),(360589,5,544987749373727639,1,0,0),(360593,5,133204663959280891,1,1,1),(360637,5,470442503875762439,1,0,0),(360649,5,296836650309337427,1,0,0),(360653,5,754692805549151959,1,0,0),(360749,5,587538366588305335,1,0,0),(360769,5,578892293035828331,1,0,0),(360779,5,726024570240501409,1,0,0),(360803,5,468338890035206809,1,0,0),(360817,5,540534492727777115,1,0,0),(360827,5,630136183662234385,1,0,0),(360853,5,215924733164977343,1,0,0),(360863,5,740639620233483253,1,0,0),(360869,5,58438209880839055,1,1,1),(360947,5,606019517949320425,1,0,0),(360953,5,436165199166051907,1,0,0),(360959,5,119334721113989077,1,1,2),(360979,5,760283719837518473,1,0,0),(360989,5,293555969110637287,1,0,0)]
def pmLateBlock314953_52 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(361003,5,336217054379653121,1,0,0),(361013,5,126479092176213727,1,0,0),(361069,5,431471287151378423,1,0,0),(361093,5,33454471377973487,1,1,2),(361183,5,572146700947146293,1,0,0),(361213,5,701481346923548231,1,0,0),(361217,5,529508275421751595,1,0,0),(361219,5,525439201656948665,1,0,0),(361223,5,174479056036924093,1,1,5),(361237,5,638172329284548671,1,0,0),(361279,5,336901497752936981,1,0,0),(361337,5,353038283666918851,1,0,0),(361349,5,260287423627255279,1,0,0),(361357,5,32841740038118039,1,1,2),(361363,5,82280191642267145,1,1,1),(361373,5,260684188650118759,1,0,0),(361409,5,337349319976335595,1,0,0),(361433,5,213556171196747683,1,0,0),(361447,5,351562061064853277,1,0,0),(361463,5,398947966788601453,1,0,0),(361469,5,743762089882880839,1,0,0),(361499,5,622202444312451889,1,0,0),(361507,5,696073653050611289,1,0,0),(361549,5,572865824786736215,1,0,0),(361577,5,657265948551780211,1,0,0),(361637,5,616491692115462799,1,0,0),(361643,5,728347523085826177,1,0,0),(361679,5,730953407834604517,1,0,0),(361687,5,766708110336362189,1,0,0),(361723,5,42732120371556497,1,1,1),(361727,5,69741949938112213,1,1,1),(361763,5,365654599493661529,1,0,0),(361769,5,589708583877241651,1,0,0),(361793,5,510320152411830379,1,0,0),(361799,5,71393214898372093,1,1,3),(361807,5,17932101814482533,1,1,1),(361843,5,633503855553356393,1,0,0),(361877,5,659311583744110783,1,0,0),(361903,5,52861278544819781,1,1,2),(361909,5,698140896986913887,1,0,0),(361919,5,175510785052806805,1,0,0),(361927,5,58050224332548221,1,1,2),(361967,5,24397011817108357,1,1,2),(361973,5,359559076106378143,1,0,0),(361979,5,146909038651471249,1,0,0),(361993,5,86756608974658451,1,0,0)]
def pmLateBlock314953_53 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(362003,5,201648128785444489,1,0,0),(362053,5,535422954638060975,1,0,0),(362059,5,658282164666142625,1,0,0),(362093,5,68478533710726135,1,0,0),(362099,5,124315113689446249,1,0,0),(362107,5,105931068023165969,1,0,0),(362137,5,594438881511015779,1,0,0),(362143,5,191476792393639157,1,0,0),(362147,5,630068646624757465,1,0,0),(362177,5,273226797393688555,1,0,0),(362203,5,486591733485093617,1,0,0),(362213,5,273034644158913487,1,0,0),(362233,5,593483351524585283,1,0,0),(362303,5,362452850120865301,1,0,0),(362309,5,649055394575977135,1,0,0),(362333,5,133883447748663079,1,0,0),(362339,5,43802972018446489,1,0,0),(362347,5,457577234402924609,1,0,0),(362353,5,559844666547656027,1,0,0),(362357,5,212135784011560735,1,0,0),(362393,5,32912884722010723,1,1,1),(362407,5,744356885410918877,1,0,0),(362429,5,250176189031658503,1,0,0),(362443,5,749328037697510177,1,0,0),(362449,5,346840435561991483,1,0,0),(362459,5,641396570535485425,1,0,0),(362473,5,315488712684161267,1,0,0),(362569,5,157190965396973267,1,0,0),(362599,5,612937404709567901,1,0,0),(362633,5,171693538422786067,1,0,0),(362693,5,37069663323129391,1,1,1),(362707,5,243127406795799113,1,0,0),(362717,5,99535143688551079,1,0,0),(362723,5,512089565395762201,1,0,0),(362743,5,527581916115875693,1,0,0),(362753,5,506677677218572075,1,0,0),(362759,5,336185877484392637,1,0,0),(362863,5,22950710705995013,1,1,1),(362903,5,633786653184589453,1,0,0),(362927,5,646574160496548421,1,0,0),(362953,5,697288714354847315,1,0,0),(362969,5,43849648713534883,1,1,1),(362977,5,109891496657415563,1,0,0),(362983,5,239916469140012317,1,0,0),(362987,5,171352399856130241,1,0,0)]
def pmLateBlock314953_54 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(363017,5,620466832164343699,1,0,0),(363019,5,271505832648764513,1,0,0),(363037,5,615888182672806631,1,0,0),(363043,5,27567112699868249,1,1,1),(363047,5,130843757336960605,1,0,0),(363059,5,552062284711694377,1,0,0),(363067,5,73888591035402449,1,1,1),(363149,5,139979633234847127,1,0,0),(363157,5,568894394039546303,1,0,0),(363173,5,287615455219116175,1,0,0),(363179,5,84888709263531649,1,0,0),(363199,5,276137960318427029,1,0,0),(363257,5,662183034584187715,1,0,0),(363269,5,106503483488540527,1,0,0),(363277,5,475653337225829399,1,0,0),(363313,5,73773042622708763,1,0,0),(363317,5,314555596312996831,1,0,0),(363359,5,312378247908126901,1,0,0),(363367,5,626561415745635485,1,0,0),(363373,5,257269136743773431,1,0,0),(363379,5,325925755023140969,1,0,0),(363397,5,62743737061484015,1,0,0),(363403,5,623954524220491745,1,0,0),(363437,5,699528990331705399,1,0,0),(363439,5,0,0,0,0),(363463,5,702845829015215741,1,0,0),(363523,5,466317699532600505,1,0,0),(363529,5,706390544574626195,1,0,0),(363533,5,289712743639103767,1,0,0),(363557,5,78948406159430671,1,0,0),(363569,5,213835295964229915,1,0,0),(363577,5,521450212962947459,1,0,0),(363589,5,699111503445588911,1,0,0),(363619,5,227865352821158297,1,0,0),(363659,5,287384261207563489,1,0,0),(363677,5,472604866363908967,1,0,0),(363683,5,0,0,0,0),(363719,5,645634928271436669,1,0,0),(363757,5,724404298824394871,1,0,0),(363767,5,114262270666335085,1,0,0),(363773,5,660350861378490439,1,0,0),(363799,5,82915763083528205,1,0,0),(363809,5,0,0,0,0),(363829,5,66959286861186527,1,0,0),(363887,5,0,0,0,0),(363947,5,577006547300275585,1,0,0),(363949,5,557122965982429751,1,0,0),(363967,5,0,0,0,0),(363977,5,0,0,0,0),(363989,5,466831353652373503,1,0,0)]
def pmLateBlock314953_55 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(364027,5,581614424374072721,1,0,0),(364069,5,551763447195282959,1,0,0),(364073,5,720227809843615795,1,0,0),(364079,5,0,0,0,0),(364103,5,111443171199650557,1,0,0),(364129,5,52991888722955,1,1,4),(364187,5,0,0,0,0),(364193,5,305219820094636363,1,0,0),(364213,5,532290252815077727,1,0,0),(364223,5,0,0,0,0),(364289,5,0,0,0,0),(364313,5,134269542555451363,1,0,0),(364333,5,231615339936032183,1,0,0),(364349,5,0,0,0,0),(364373,5,588398925325210495,1,0,0),(364417,5,0,0,0,0),(364423,5,660494014320359741,1,0,0),(364433,5,152686826148575227,1,0,0),(364447,5,614524037421185525,1,0,0),(364459,5,0,0,0,0),(364499,5,756077473029113161,1,0,0),(364513,5,0,0,0,0),(364523,5,529159446907670209,1,0,0),(364537,5,0,0,0,0),(364543,5,0,0,0,0),(364583,5,335076383846597725,1,0,0),(364607,5,335283331376245525,1,0,0),(364627,5,756976459944096713,1,0,0),(364643,5,132406720406437273,1,0,0),(364657,5,0,0,0,0),(364669,5,272643711821774279,1,0,0),(364699,5,0,0,0,0),(364717,5,485923857423415607,1,0,0),(364739,5,685945581205455481,1,0,0),(364753,5,0,0,0,0),(364759,5,0,0,0,0),(364829,5,286962257471831527,1,0,0),(364853,5,0,0,0,0),(364873,5,0,0,0,0),(364879,5,0,0,0,0),(364909,5,474613675372274423,1,0,0),(364919,5,0,0,0,0),(364937,5,575307623511840019,1,0,0),(364943,5,0,0,0,0),(364979,5,749752613395417513,1,0,0),(364993,5,390497939690643179,1,0,0),(364997,5,753802403142245167,1,0,0)]
def pmLateBlock314953_56 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(365003,5,7663442734740769,1,0,0),(365017,5,248772442003412387,1,0,0),(365039,5,0,0,0,0),(365063,5,0,0,0,0),(365069,5,0,0,0,0),(365089,5,754931783283411659,1,0,0),(365119,5,0,0,0,0),(365129,5,439397638051141843,1,0,0),(365137,5,101329085365500347,1,0,0),(365147,5,697204530802049137,1,0,0),(365159,5,0,0,0,0),(365173,5,690189361431582239,1,0,0),(365179,5,0,0,0,0),(365213,5,0,0,0,0),(365249,5,0,0,0,0),(365257,5,0,0,0,0),(365293,5,0,0,0,0),(365297,5,0,0,0,0),(365327,5,263082078749845285,1,0,0),(365333,5,0,0,0,0),(365357,5,265031512047040951,1,0,0),(365369,5,232246331908158595,1,0,0),(365377,5,494091150712807019,1,0,0),(365419,5,0,0,0,0),(365423,5,0,0,0,0),(365467,5,0,0,0,0),(365473,5,0,0,0,0),(365479,5,0,0,0,0),(365489,5,0,0,0,0),(365507,5,0,0,0,0),(365509,5,0,0,0,0),(365537,5,0,0,0,0),(365557,5,98290874172707231,1,0,0),(365567,5,0,0,0,0),(365587,5,0,0,0,0),(365627,5,0,0,0,0),(365669,5,358403687667217231,1,0,0),(365683,5,0,0,0,0),(365689,5,0,0,0,0),(365699,5,156058628459340601,1,0,0),(365747,5,0,0,0,0),(365749,4,684982881742593887,1,0,0),(365759,4,143447852022563221,1,0,0),(365773,4,189825907294800599,1,0,0),(365797,4,558662503495266767,1,0,0),(365809,4,270373685607760091,1,0,0),(365837,4,334442815648607767,1,0,0),(365839,4,375182060720019749,1,0,0),(365903,4,378785972788399717,1,0,0),(365929,4,668019357852175475,1,0,0),(365969,4,375484934235452923,1,0,0),(365983,4,229081999636412405,1,0,0)]
def pmLateBlock314953_57 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(366013,4,443843962722609671,1,0,0),(366019,4,500663913229620089,1,0,0),(366029,4,713847658716309463,1,0,0),(366053,4,754974574059085519,1,0,0),(366077,4,182613211710088519,1,0,0),(366097,4,749884794344198267,1,0,0),(366103,4,241708080350346509,1,0,0),(366127,4,295244877923279045,1,0,0),(366133,4,440264574759717599,1,0,0),(366139,4,40951877115995345,1,1,3),(366167,4,651528423373895245,1,0,0),(366169,4,147816625662606371,1,0,0),(366173,4,200139157702621735,1,0,0),(366193,4,87074334731726939,1,1,1),(366217,4,112449657868946963,1,0,0),(366239,4,229041285288252661,1,0,0),(366259,4,615515815819299497,1,0,0),(366277,4,633012002549824559,1,0,0),(366287,4,196789757024538085,1,0,0),(366293,4,472410099545464063,1,0,0),(366307,4,414886818397565465,1,0,0),(366313,4,178728404153988083,1,0,0),(366329,4,499806108788948803,1,0,0),(366343,4,374176483843120829,1,0,0),(366347,4,594451320609453409,1,0,0),(366383,4,770312860736533957,1,0,0),(366397,4,500765604356881799,1,0,0),(366419,4,607006697256535753,1,0,0),(366433,4,81478156395137291,1,0,0),(366439,4,299371120246227101,1,0,0),(366463,4,750798278109627221,1,0,0),(366467,4,223288273304957497,1,0,0),(366497,4,269045920051396171,1,0,0),(366517,4,25458090723018335,1,0,0),(366547,4,496707851326657865,1,0,0),(366593,4,74884351482143275,1,1,3),(366599,4,127900884931128253,1,1,6),(366607,4,755181565821650981,1,0,0),(366677,4,209084380034869375,1,0,0),(366683,4,46738010153881201,1,1,2),(366697,4,113637879654972275,1,0,0),(366713,4,31593701286844099,1,0,0),(366727,4,266335543768178237,1,0,0),(366733,4,532600991898499991,1,0,0),(366853,4,631138284259044719,1,0,0),(366859,4,302105328995391329,1,0,0),(366869,4,32503535616116287,1,1,2),(366889,4,41601879221661491,1,1,1),(366907,4,308626706009568209,1,0,0),(366917,4,168751837507212463,1,0,0),(366923,4,356391277100203681,1,0,0),(366953,4,455753967305810035,1,0,0),(366973,4,287591507959132871,1,0,0)]
def pmLateBlock314953_58 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(367007,4,452979241206162421,1,0,0),(367019,4,31635798373988737,1,1,2),(367027,4,202718179348261289,1,0,0),(367033,4,443982752232211715,1,0,0),(367049,4,502557686038896211,1,0,0),(367069,4,274544865319253927,1,0,0),(367097,4,678031658270903875,1,0,0),(367127,4,417342949923682573,1,0,0),(367139,4,224375109102230617,1,0,0),(367163,4,583585996641898705,1,0,0),(367219,4,11541078043222889,1,1,1),(367229,4,530279324761759687,1,0,0),(367243,4,392082385266432737,1,0,0),(367259,4,120274654165575601,1,0,0),(367273,4,189558338591774387,1,0,0),(367307,4,234222687964099105,1,0,0),(367309,4,342131533247834327,1,0,0),(367313,4,699536923809348667,1,0,0),(367357,4,722655958729569863,1,0,0),(367369,4,310839456264995987,1,0,0),(367397,4,479705915604051727,1,0,0),(367427,4,595911247041321721,1,0,0),(367453,4,0,0,0,0),(367457,4,98111251710057739,1,0,0),(367469,4,541696190350513399,1,0,0),(367519,4,189319415496381941,1,0,0),(367547,4,546355415154685009,1,0,0),(367573,4,568647232499572223,1,0,0),(367597,4,0,0,0,0),(367603,4,732871142009427689,1,0,0),(367637,4,719866634585287999,1,0,0),(367649,4,298873479104224459,1,0,0),(367663,4,581795034001018565,1,0,0),(367673,4,690312055573774723,1,0,0),(367687,4,0,0,0,0),(367699,4,54026409823715273,1,1,1),(367733,4,698783895716149279,1,0,0),(367777,4,628332959805007691,1,0,0),(367789,4,250640351435400503,1,0,0),(367819,4,264872950413962273,1,0,0),(367849,4,402872591932887539,1,0,0),(367853,4,666072116957886583,1,0,0),(367867,4,247638834871478417,1,0,0),(367883,4,183167865145375585,1,0,0),(367889,4,563175347865568123,1,0,0),(367909,4,3065841599672591,1,1,1),(367957,4,8371104077949311,1,1,1)]
def pmLateBlock314953_59 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(368029,4,189216452562436199,1,0,0),(368059,4,475254837207629393,1,0,0),(368083,4,707285610502771529,1,0,0),(368099,4,0,0,0,0),(368107,4,0,0,0,0),(368129,4,0,0,0,0),(368149,4,0,0,0,0),(368153,4,647770823155526371,1,0,0),(368189,4,116276263837223047,1,0,0),(368197,4,229369887773697455,1,0,0),(368227,4,0,0,0,0),(368233,4,262777729799879027,1,0,0),(368273,4,126425872063599355,1,0,0),(368279,4,0,0,0,0),(368287,4,0,0,0,0),(368293,4,330385391724973199,1,0,0),(368323,4,622642645600061561,1,0,0),(368359,4,757930908841078301,1,0,0),(368363,4,0,0,0,0),(368399,4,732986959513768741,1,0,0),(368443,4,0,0,0,0),(368507,4,649804669664598289,1,0,0),(368513,4,202178359367081899,1,0,0),(368539,4,0,0,0,0),(368597,4,0,0,0,0),(368609,4,79872097718778763,1,0,0),(368633,4,88404050130938947,1,0,0),(368647,4,0,0,0,0),(368653,4,757471600054308119,1,0,0),(368689,4,355014897777759515,1,0,0),(368717,4,270748806285414487,1,0,0),(368729,4,0,0,0,0),(368737,4,0,0,0,0),(368773,4,0,0,0,0),(368783,4,0,0,0,0),(368833,4,0,0,0,0),(368857,4,0,0,0,0),(368899,4,627591325543617977,1,0,0),(368939,4,233601734324263681,1,0,0),(368947,4,0,0,0,0)]
def pmLateBlock314953_60 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(369007,4,0,0,0,0),(369023,4,714013106876699989,1,0,0),(369029,4,158273582238028783,1,0,0),(369067,4,0,0,0,0),(369077,4,718993314951833695,1,0,0),(369079,4,384127840934353709,1,0,0),(369119,4,0,0,0,0),(369133,4,147881946026142071,1,0,0),(369137,4,0,0,0,0),(369143,4,723480961335198829,1,0,0),(369169,4,0,0,0,0),(369197,4,0,0,0,0),(369247,4,0,0,0,0),(369253,4,0,0,0,0),(369263,4,243535804449276421,1,0,0),(369269,4,75234420620281375,1,0,0),(369283,4,0,0,0,0),(369319,4,692636648523835613,1,0,0),(369353,4,0,0,0,0),(369407,4,486015352503375061,1,0,0),(369469,4,301346179747625351,1,0,0),(369487,4,382785419594271845,1,0,0),(369539,4,56278522239798841,1,0,0),(369553,4,0,0,0,0),(369637,4,0,0,0,0),(369647,4,0,0,0,0),(369659,4,0,0,0,0),(369673,4,688952142770579,1,1,2),(369703,4,655328850502768733,1,0,0),(369709,4,0,0,0,0),(369739,4,395479280225826209,1,0,0),(369793,4,31342387486509227,1,0,0),(369827,4,500147739500117209,1,0,0),(369829,4,0,0,0,0),(369833,4,0,0,0,0),(369877,4,0,0,0,0),(369893,4,0,0,0,0),(369913,4,0,0,0,0),(369917,4,221355967693432903,1,0,0),(369947,4,241587035948636209,1,0,0),(369959,4,0,0,0,0),(369983,4,0,0,0,0),(369997,4,0,0,0,0)]
def pmLateBlock314953_61 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(370003,4,437601602390039753,1,0,0),(370009,4,0,0,0,0),(370033,4,0,0,0,0),(370057,4,0,0,0,0),(370067,4,0,0,0,0),(370103,4,353519164248897325,1,0,0),(370159,4,685422758121866117,1,0,0),(370169,4,0,0,0,0),(370193,4,0,0,0,0),(370199,4,0,0,0,0),(370207,4,0,0,0,0),(370213,4,0,0,0,0),(370247,4,504968623718030077,1,0,0),(370373,4,0,0,0,0),(370387,4,726441429635688521,1,0,0),(370423,4,0,0,0,0),(370439,4,0,0,0,0),(370463,4,681898893104236405,1,0,0),(370477,4,0,0,0,0),(370493,4,0,0,0,0),(370529,4,0,0,0,0),(370537,4,0,0,0,0),(370547,4,0,0,0,0),(370597,4,0,0,0,0),(370603,4,0,0,0,0),(370613,4,0,0,0,0),(370619,4,0,0,0,0),(370663,4,441288757238643485,1,0,0),(370673,4,0,0,0,0),(370687,4,0,0,0,0),(370723,4,0,0,0,0),(370759,4,0,0,0,0),(370793,4,0,0,0,0),(370813,4,0,0,0,0),(370837,4,0,0,0,0),(370873,4,0,0,0,0),(370879,4,0,0,0,0),(370883,4,0,0,0,0),(370897,4,0,0,0,0),(370919,4,348818079868448797,1,0,0),(370949,4,0,0,0,0)]
def pmLateBlock314953_62 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(371027,4,532097255546570953,1,0,0),(371069,4,0,0,0,0),(371083,4,0,0,0,0),(371087,4,0,0,0,0),(371143,4,0,0,0,0),(371153,4,0,0,0,0),(371177,4,1259082927780595,1,1,3),(371179,4,0,0,0,0),(371213,4,0,0,0,0),(371227,4,0,0,0,0),(371233,4,0,0,0,0),(371237,4,0,0,0,0),(371249,4,0,0,0,0),(371257,4,0,0,0,0),(371299,4,0,0,0,0),(371303,4,0,0,0,0),(371339,4,0,0,0,0),(371353,4,0,0,0,0),(371359,4,0,0,0,0),(371383,4,0,0,0,0),(371387,4,0,0,0,0),(371389,4,0,0,0,0),(371417,4,0,0,0,0),(371447,4,0,0,0,0),(371453,4,0,0,0,0),(371479,4,0,0,0,0),(371509,4,0,0,0,0),(371513,4,0,0,0,0),(371549,4,0,0,0,0),(371573,4,0,0,0,0),(371587,4,0,0,0,0),(371627,4,0,0,0,0),(371633,4,0,0,0,0),(371639,4,0,0,0,0),(371663,4,0,0,0,0),(371669,4,0,0,0,0),(371699,4,0,0,0,0),(371719,4,0,0,0,0),(371737,4,0,0,0,0),(371779,4,0,0,0,0),(371797,4,0,0,0,0),(371837,4,0,0,0,0),(371843,4,0,0,0,0),(371857,4,0,0,0,0),(371873,4,0,0,0,0),(371927,4,0,0,0,0),(371929,4,0,0,0,0),(371957,4,0,0,0,0)]
def pmLateBlock314953_63 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(372013,4,0,0,0,0),(372049,4,0,0,0,0),(372059,4,0,0,0,0),(372067,4,0,0,0,0),(372137,4,0,0,0,0),(372167,4,0,0,0,0),(372173,4,0,0,0,0),(372179,4,0,0,0,0),(372223,4,0,0,0,0),(372263,4,0,0,0,0),(372269,4,0,0,0,0),(372277,4,0,0,0,0),(372293,4,0,0,0,0),(372299,4,0,0,0,0),(372313,4,0,0,0,0),(372353,4,0,0,0,0),(372367,4,0,0,0,0),(372377,4,0,0,0,0),(372397,4,0,0,0,0),(372409,4,0,0,0,0),(372413,4,0,0,0,0),(372473,4,0,0,0,0),(372497,4,0,0,0,0),(372523,4,0,0,0,0),(372539,4,0,0,0,0),(372607,4,0,0,0,0),(372613,4,0,0,0,0),(372629,4,0,0,0,0),(372637,4,0,0,0,0),(372677,4,0,0,0,0),(372689,4,0,0,0,0),(372707,4,0,0,0,0),(372719,4,0,0,0,0),(372733,4,0,0,0,0),(372763,4,0,0,0,0),(372769,4,0,0,0,0),(372773,4,0,0,0,0),(372797,4,0,0,0,0),(372803,4,0,0,0,0),(372809,4,0,0,0,0),(372817,4,0,0,0,0),(372829,4,0,0,0,0),(372833,4,0,0,0,0),(372839,4,0,0,0,0),(372847,4,0,0,0,0),(372859,4,0,0,0,0),(372917,4,0,0,0,0),(372943,4,0,0,0,0),(372973,4,0,0,0,0),(372979,4,0,0,0,0)]
def pmLateBlock314953_64 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(373007,4,0,0,0,0),(373019,4,0,0,0,0),(373049,4,0,0,0,0),(373063,4,0,0,0,0),(373127,4,0,0,0,0),(373187,4,0,0,0,0),(373193,4,0,0,0,0),(373207,4,0,0,0,0),(373229,4,0,0,0,0),(373273,4,0,0,0,0),(373327,4,0,0,0,0),(373343,4,0,0,0,0),(373349,4,0,0,0,0),(373357,4,0,0,0,0),(373363,4,0,0,0,0),(373379,4,0,0,0,0),(373393,4,0,0,0,0),(373447,4,0,0,0,0),(373453,4,0,0,0,0),(373459,4,0,0,0,0),(373463,4,0,0,0,0),(373487,4,0,0,0,0),(373489,4,0,0,0,0),(373517,4,0,0,0,0),(373567,4,0,0,0,0),(373613,4,0,0,0,0),(373649,4,0,0,0,0),(373657,4,0,0,0,0),(373669,4,0,0,0,0),(373693,4,0,0,0,0),(373753,4,0,0,0,0),(373757,4,0,0,0,0),(373777,4,0,0,0,0),(373783,4,0,0,0,0),(373823,4,0,0,0,0),(373837,4,0,0,0,0),(373859,4,0,0,0,0),(373903,4,0,0,0,0),(373909,4,0,0,0,0),(373937,4,0,0,0,0),(373943,4,0,0,0,0),(373963,4,0,0,0,0),(373987,4,0,0,0,0),(373999,4,0,0,0,0)]
def pmLateBlock314953_68 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(377717,4,0,0,0,0),(377737,4,0,0,0,0),(377779,4,0,0,0,0),(377789,4,0,0,0,0),(377809,3,0,0,0,0),(377827,3,0,0,0,0),(377843,3,0,0,0,0),(377873,3,0,0,0,0),(377887,3,0,0,0,0),(377963,3,0,0,0,0),(377999,3,0,0,0,0)]
def pmLateBlock314953_69 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(378019,3,0,0,0,0),(378023,3,0,0,0,0),(378083,3,0,0,0,0),(378089,3,0,0,0,0),(378137,3,0,0,0,0),(378149,3,0,0,0,0),(378163,3,0,0,0,0),(378167,3,0,0,0,0),(378179,3,0,0,0,0),(378193,3,0,0,0,0),(378223,3,0,0,0,0),(378229,3,0,0,0,0),(378269,3,0,0,0,0),(378277,3,0,0,0,0),(378283,3,0,0,0,0),(378317,3,0,0,0,0),(378353,3,0,0,0,0),(378439,3,0,0,0,0),(378467,3,0,0,0,0),(378493,3,0,0,0,0),(378503,3,0,0,0,0),(378509,3,0,0,0,0),(378523,3,0,0,0,0),(378559,3,0,0,0,0),(378569,3,0,0,0,0),(378583,3,0,0,0,0),(378593,3,0,0,0,0),(378619,3,0,0,0,0),(378629,3,0,0,0,0),(378667,3,0,0,0,0),(378683,3,0,0,0,0),(378713,3,0,0,0,0),(378739,3,0,0,0,0),(378779,3,0,0,0,0),(378793,3,0,0,0,0),(378809,3,0,0,0,0),(378817,3,0,0,0,0),(378823,3,0,0,0,0),(378893,3,0,0,0,0),(378919,3,0,0,0,0),(378929,3,0,0,0,0),(378949,3,0,0,0,0),(378977,3,0,0,0,0),(378997,3,0,0,0,0)]
def pmLateBlock314953_70 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(379007,3,0,0,0,0),(379013,3,0,0,0,0),(379033,3,0,0,0,0),(379039,3,0,0,0,0),(379073,3,0,0,0,0),(379087,3,0,0,0,0),(379097,3,0,0,0,0),(379123,3,0,0,0,0),(379133,3,0,0,0,0),(379147,3,0,0,0,0),(379157,3,0,0,0,0),(379187,3,0,0,0,0),(379189,3,0,0,0,0),(379199,3,0,0,0,0),(379207,3,0,0,0,0),(379273,3,0,0,0,0),(379277,3,0,0,0,0),(379283,3,0,0,0,0),(379307,3,0,0,0,0),(379319,3,0,0,0,0),(379333,3,0,0,0,0),(379343,3,0,0,0,0),(379369,3,0,0,0,0),(379397,3,0,0,0,0),(379417,3,0,0,0,0),(379433,3,0,0,0,0),(379439,3,0,0,0,0),(379459,3,0,0,0,0),(379549,3,0,0,0,0),(379573,3,0,0,0,0),(379579,3,0,0,0,0),(379607,3,0,0,0,0),(379633,3,0,0,0,0),(379649,3,0,0,0,0),(379663,3,0,0,0,0),(379679,3,0,0,0,0),(379693,3,0,0,0,0),(379699,3,0,0,0,0),(379703,3,0,0,0,0),(379727,3,0,0,0,0),(379777,3,0,0,0,0),(379787,3,0,0,0,0),(379817,3,0,0,0,0),(379837,3,0,0,0,0),(379853,3,0,0,0,0),(379859,3,0,0,0,0),(379889,3,0,0,0,0),(379903,3,0,0,0,0),(379909,3,0,0,0,0),(379913,3,0,0,0,0),(379927,3,0,0,0,0),(379963,3,0,0,0,0),(379979,3,0,0,0,0),(379993,3,0,0,0,0),(379997,3,0,0,0,0),(379999,3,0,0,0,0)]
def pmLateBlock314953_71 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(380047,3,0,0,0,0),(380117,3,0,0,0,0),(380147,3,0,0,0,0),(380179,3,0,0,0,0),(380189,3,0,0,0,0),(380197,3,0,0,0,0),(380203,3,0,0,0,0),(380207,3,0,0,0,0),(380267,3,0,0,0,0),(380299,3,0,0,0,0),(380309,3,0,0,0,0),(380327,3,0,0,0,0),(380329,3,0,0,0,0),(380333,3,0,0,0,0),(380363,3,0,0,0,0),(380377,3,0,0,0,0),(380383,3,0,0,0,0)]
def pmScan3LateData314953 : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := [[],[],[],[],pmLateBlock314953_4,pmLateBlock314953_5,pmLateBlock314953_6,pmLateBlock314953_7,pmLateBlock314953_8,pmLateBlock314953_9,pmLateBlock314953_10,pmLateBlock314953_11,pmLateBlock314953_12,pmLateBlock314953_13,pmLateBlock314953_14,pmLateBlock314953_15,pmLateBlock314953_16,pmLateBlock314953_17,pmLateBlock314953_18,pmLateBlock314953_19,pmLateBlock314953_20,pmLateBlock314953_21,pmLateBlock314953_22,pmLateBlock314953_23,pmLateBlock314953_24,pmLateBlock314953_25,pmLateBlock314953_26,pmLateBlock314953_27,pmLateBlock314953_28,pmLateBlock314953_29,pmLateBlock314953_30,pmLateBlock314953_31,pmLateBlock314953_32,pmLateBlock314953_33,pmLateBlock314953_34,pmLateBlock314953_35,pmLateBlock314953_36,pmLateBlock314953_37,pmLateBlock314953_38,pmLateBlock314953_39,pmLateBlock314953_40,pmLateBlock314953_41,pmLateBlock314953_42,pmLateBlock314953_43,pmLateBlock314953_44,pmLateBlock314953_45,pmLateBlock314953_46,pmLateBlock314953_47,pmLateBlock314953_48,pmLateBlock314953_49,pmLateBlock314953_50,pmLateBlock314953_51,pmLateBlock314953_52,pmLateBlock314953_53,pmLateBlock314953_54,pmLateBlock314953_55,pmLateBlock314953_56,pmLateBlock314953_57,pmLateBlock314953_58,pmLateBlock314953_59,pmLateBlock314953_60,pmLateBlock314953_61,pmLateBlock314953_62,pmLateBlock314953_63,pmLateBlock314953_64,[],[],[],pmLateBlock314953_68,pmLateBlock314953_69,pmLateBlock314953_70,pmLateBlock314953_71,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_4 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 4 pmScan3LateData314953[4]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_5 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 5 pmScan3LateData314953[5]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_6 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 6 pmScan3LateData314953[6]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_7 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 7 pmScan3LateData314953[7]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_8 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 8 pmScan3LateData314953[8]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_9 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 9 pmScan3LateData314953[9]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_10 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 10 pmScan3LateData314953[10]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_11 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 11 pmScan3LateData314953[11]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_12 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 12 pmScan3LateData314953[12]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_13 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 13 pmScan3LateData314953[13]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_14 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 14 pmScan3LateData314953[14]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_15 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 15 pmScan3LateData314953[15]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_16 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 16 pmScan3LateData314953[16]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_17 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 17 pmScan3LateData314953[17]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_18 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 18 pmScan3LateData314953[18]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_19 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 19 pmScan3LateData314953[19]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_20 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 20 pmScan3LateData314953[20]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_21 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 21 pmScan3LateData314953[21]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_22 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 22 pmScan3LateData314953[22]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_23 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 23 pmScan3LateData314953[23]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_24 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 24 pmScan3LateData314953[24]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_25 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 25 pmScan3LateData314953[25]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_26 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 26 pmScan3LateData314953[26]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_27 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 27 pmScan3LateData314953[27]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_28 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 28 pmScan3LateData314953[28]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_29 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 29 pmScan3LateData314953[29]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_30 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 30 pmScan3LateData314953[30]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_31 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 31 pmScan3LateData314953[31]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_32 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 32 pmScan3LateData314953[32]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_33 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 33 pmScan3LateData314953[33]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_34 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 34 pmScan3LateData314953[34]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_35 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 35 pmScan3LateData314953[35]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_36 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 36 pmScan3LateData314953[36]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_37 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 37 pmScan3LateData314953[37]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_38 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 38 pmScan3LateData314953[38]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_39 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 39 pmScan3LateData314953[39]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_40 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 40 pmScan3LateData314953[40]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_41 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 41 pmScan3LateData314953[41]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_42 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 42 pmScan3LateData314953[42]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_43 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 43 pmScan3LateData314953[43]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_44 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 44 pmScan3LateData314953[44]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_45 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 45 pmScan3LateData314953[45]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_46 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 46 pmScan3LateData314953[46]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_47 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 47 pmScan3LateData314953[47]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_48 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 48 pmScan3LateData314953[48]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_49 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 49 pmScan3LateData314953[49]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_50 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 50 pmScan3LateData314953[50]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_51 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 51 pmScan3LateData314953[51]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_52 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 52 pmScan3LateData314953[52]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_53 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 53 pmScan3LateData314953[53]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_54 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 54 pmScan3LateData314953[54]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_55 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 55 pmScan3LateData314953[55]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_56 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 56 pmScan3LateData314953[56]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_57 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 57 pmScan3LateData314953[57]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_58 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 58 pmScan3LateData314953[58]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_59 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 59 pmScan3LateData314953[59]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_60 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 60 pmScan3LateData314953[60]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_61 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 61 pmScan3LateData314953[61]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_62 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 62 pmScan3LateData314953[62]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_63 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 63 pmScan3LateData314953[63]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_64 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 64 pmScan3LateData314953[64]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_68 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 68 pmScan3LateData314953[68]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_69 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 69 pmScan3LateData314953[69]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_70 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 70 pmScan3LateData314953[70]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953_71 : pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 71 pmScan3LateData314953[71]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314953All (i : ℕ) (ha : BlueP411SparseU.scan3Allowed i) :
    pmScan3ResidualBlockCert pmScan3SharedUAt 314953 397243 i pmScan3LateData314953[i]! := by
  unfold BlueP411SparseU.scan3Allowed at ha
  by_cases hh36 : i<36
  ·
    by_cases hh20 : i<20
    ·
      by_cases hh12 : i<12
      ·
        by_cases hh8 : i<8
        ·
          by_cases hh6 : i<6
          ·
            by_cases hh5 : i<5
            ·
              have he : i=4 := by omega
              subst i
              exact pmScan3LateCert314953_4
            ·
              have he : i=5 := by omega
              subst i
              exact pmScan3LateCert314953_5
          ·
            by_cases hh7 : i<7
            ·
              have he : i=6 := by omega
              subst i
              exact pmScan3LateCert314953_6
            ·
              have he : i=7 := by omega
              subst i
              exact pmScan3LateCert314953_7
        ·
          by_cases hh10 : i<10
          ·
            by_cases hh9 : i<9
            ·
              have he : i=8 := by omega
              subst i
              exact pmScan3LateCert314953_8
            ·
              have he : i=9 := by omega
              subst i
              exact pmScan3LateCert314953_9
          ·
            by_cases hh11 : i<11
            ·
              have he : i=10 := by omega
              subst i
              exact pmScan3LateCert314953_10
            ·
              have he : i=11 := by omega
              subst i
              exact pmScan3LateCert314953_11
      ·
        by_cases hh16 : i<16
        ·
          by_cases hh14 : i<14
          ·
            by_cases hh13 : i<13
            ·
              have he : i=12 := by omega
              subst i
              exact pmScan3LateCert314953_12
            ·
              have he : i=13 := by omega
              subst i
              exact pmScan3LateCert314953_13
          ·
            by_cases hh15 : i<15
            ·
              have he : i=14 := by omega
              subst i
              exact pmScan3LateCert314953_14
            ·
              have he : i=15 := by omega
              subst i
              exact pmScan3LateCert314953_15
        ·
          by_cases hh18 : i<18
          ·
            by_cases hh17 : i<17
            ·
              have he : i=16 := by omega
              subst i
              exact pmScan3LateCert314953_16
            ·
              have he : i=17 := by omega
              subst i
              exact pmScan3LateCert314953_17
          ·
            by_cases hh19 : i<19
            ·
              have he : i=18 := by omega
              subst i
              exact pmScan3LateCert314953_18
            ·
              have he : i=19 := by omega
              subst i
              exact pmScan3LateCert314953_19
    ·
      by_cases hh28 : i<28
      ·
        by_cases hh24 : i<24
        ·
          by_cases hh22 : i<22
          ·
            by_cases hh21 : i<21
            ·
              have he : i=20 := by omega
              subst i
              exact pmScan3LateCert314953_20
            ·
              have he : i=21 := by omega
              subst i
              exact pmScan3LateCert314953_21
          ·
            by_cases hh23 : i<23
            ·
              have he : i=22 := by omega
              subst i
              exact pmScan3LateCert314953_22
            ·
              have he : i=23 := by omega
              subst i
              exact pmScan3LateCert314953_23
        ·
          by_cases hh26 : i<26
          ·
            by_cases hh25 : i<25
            ·
              have he : i=24 := by omega
              subst i
              exact pmScan3LateCert314953_24
            ·
              have he : i=25 := by omega
              subst i
              exact pmScan3LateCert314953_25
          ·
            by_cases hh27 : i<27
            ·
              have he : i=26 := by omega
              subst i
              exact pmScan3LateCert314953_26
            ·
              have he : i=27 := by omega
              subst i
              exact pmScan3LateCert314953_27
      ·
        by_cases hh32 : i<32
        ·
          by_cases hh30 : i<30
          ·
            by_cases hh29 : i<29
            ·
              have he : i=28 := by omega
              subst i
              exact pmScan3LateCert314953_28
            ·
              have he : i=29 := by omega
              subst i
              exact pmScan3LateCert314953_29
          ·
            by_cases hh31 : i<31
            ·
              have he : i=30 := by omega
              subst i
              exact pmScan3LateCert314953_30
            ·
              have he : i=31 := by omega
              subst i
              exact pmScan3LateCert314953_31
        ·
          by_cases hh34 : i<34
          ·
            by_cases hh33 : i<33
            ·
              have he : i=32 := by omega
              subst i
              exact pmScan3LateCert314953_32
            ·
              have he : i=33 := by omega
              subst i
              exact pmScan3LateCert314953_33
          ·
            by_cases hh35 : i<35
            ·
              have he : i=34 := by omega
              subst i
              exact pmScan3LateCert314953_34
            ·
              have he : i=35 := by omega
              subst i
              exact pmScan3LateCert314953_35
  ·
    by_cases hh52 : i<52
    ·
      by_cases hh44 : i<44
      ·
        by_cases hh40 : i<40
        ·
          by_cases hh38 : i<38
          ·
            by_cases hh37 : i<37
            ·
              have he : i=36 := by omega
              subst i
              exact pmScan3LateCert314953_36
            ·
              have he : i=37 := by omega
              subst i
              exact pmScan3LateCert314953_37
          ·
            by_cases hh39 : i<39
            ·
              have he : i=38 := by omega
              subst i
              exact pmScan3LateCert314953_38
            ·
              have he : i=39 := by omega
              subst i
              exact pmScan3LateCert314953_39
        ·
          by_cases hh42 : i<42
          ·
            by_cases hh41 : i<41
            ·
              have he : i=40 := by omega
              subst i
              exact pmScan3LateCert314953_40
            ·
              have he : i=41 := by omega
              subst i
              exact pmScan3LateCert314953_41
          ·
            by_cases hh43 : i<43
            ·
              have he : i=42 := by omega
              subst i
              exact pmScan3LateCert314953_42
            ·
              have he : i=43 := by omega
              subst i
              exact pmScan3LateCert314953_43
      ·
        by_cases hh48 : i<48
        ·
          by_cases hh46 : i<46
          ·
            by_cases hh45 : i<45
            ·
              have he : i=44 := by omega
              subst i
              exact pmScan3LateCert314953_44
            ·
              have he : i=45 := by omega
              subst i
              exact pmScan3LateCert314953_45
          ·
            by_cases hh47 : i<47
            ·
              have he : i=46 := by omega
              subst i
              exact pmScan3LateCert314953_46
            ·
              have he : i=47 := by omega
              subst i
              exact pmScan3LateCert314953_47
        ·
          by_cases hh50 : i<50
          ·
            by_cases hh49 : i<49
            ·
              have he : i=48 := by omega
              subst i
              exact pmScan3LateCert314953_48
            ·
              have he : i=49 := by omega
              subst i
              exact pmScan3LateCert314953_49
          ·
            by_cases hh51 : i<51
            ·
              have he : i=50 := by omega
              subst i
              exact pmScan3LateCert314953_50
            ·
              have he : i=51 := by omega
              subst i
              exact pmScan3LateCert314953_51
    ·
      by_cases hh60 : i<60
      ·
        by_cases hh56 : i<56
        ·
          by_cases hh54 : i<54
          ·
            by_cases hh53 : i<53
            ·
              have he : i=52 := by omega
              subst i
              exact pmScan3LateCert314953_52
            ·
              have he : i=53 := by omega
              subst i
              exact pmScan3LateCert314953_53
          ·
            by_cases hh55 : i<55
            ·
              have he : i=54 := by omega
              subst i
              exact pmScan3LateCert314953_54
            ·
              have he : i=55 := by omega
              subst i
              exact pmScan3LateCert314953_55
        ·
          by_cases hh58 : i<58
          ·
            by_cases hh57 : i<57
            ·
              have he : i=56 := by omega
              subst i
              exact pmScan3LateCert314953_56
            ·
              have he : i=57 := by omega
              subst i
              exact pmScan3LateCert314953_57
          ·
            by_cases hh59 : i<59
            ·
              have he : i=58 := by omega
              subst i
              exact pmScan3LateCert314953_58
            ·
              have he : i=59 := by omega
              subst i
              exact pmScan3LateCert314953_59
      ·
        by_cases hh64 : i<64
        ·
          by_cases hh62 : i<62
          ·
            by_cases hh61 : i<61
            ·
              have he : i=60 := by omega
              subst i
              exact pmScan3LateCert314953_60
            ·
              have he : i=61 := by omega
              subst i
              exact pmScan3LateCert314953_61
          ·
            by_cases hh63 : i<63
            ·
              have he : i=62 := by omega
              subst i
              exact pmScan3LateCert314953_62
            ·
              have he : i=63 := by omega
              subst i
              exact pmScan3LateCert314953_63
        ·
          by_cases hh69 : i<69
          ·
            by_cases hh68 : i<68
            ·
              have he : i=64 := by omega
              subst i
              exact pmScan3LateCert314953_64
            ·
              have he : i=68 := by omega
              subst i
              exact pmScan3LateCert314953_68
          ·
            by_cases hh70 : i<70
            ·
              have he : i=69 := by omega
              subst i
              exact pmScan3LateCert314953_69
            ·
              by_cases hh71 : i<71
              ·
                have he : i=70 := by omega
                subst i
                exact pmScan3LateCert314953_70
              ·
                have he : i=71 := by omega
                subst i
                exact pmScan3LateCert314953_71

def pmLateBlock314957_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmLateBlock314957_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(314983,42,131673681932099929,1,10,37487617543233),(314989,42,168350614093891243,1,10,73703854540834)]
def pmLateBlock314957_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(315013,42,387708968911592515,1,9,1170414306371),(315037,42,198224412899101531,1,9,3337257846818),(315047,42,180770390903686553,1,9,1169340531777),(315059,42,633221617025885045,1,9,1136053519394),(315067,41,515591371405125373,1,9,3335177537571),(315083,41,564338128836604301,1,9,3334036555809),(315097,41,320149820790379495,1,9,2235632259107),(315103,41,496469699904496657,1,9,1171488048258),(315109,41,197432750809156003,1,10,73703854573602),(315179,41,299586685365145325,1,9,1136053519394),(315193,41,207137185787217991,1,9,1170414339138),(315199,41,465582716943956593,1,9,1170414339138),(315223,41,205882566556647241,1,9,1170414339138),(315247,41,436377345888653473,1,9,1170414339139),(315257,41,650094516690815111,1,9,3334036555809),(315269,41,142681347061497155,1,9,1238060008513),(315313,40,87189055180867711,1,9,1170414339138),(315349,40,38197336924726291,1,10,106723532670018),(315373,40,450070949767400491,1,9,3335110363170),(315377,40,196833629679971519,1,9,2234524928033),(315409,40,7438278796104415,1,9,2303245456449),(315437,40,178043973776623211,1,9,1169340531809),(315467,40,378188355946483469,1,9,1137127261218),(315493,40,39396566235494179,1,9,1239133783106),(315517,40,252991778503187515,1,9,2235632258084),(315527,40,600510742564821881,1,8,69828904033),(315529,40,332692662266646679,1,9,2235699365924),(315559,39,584633634138370969,1,9,2235632257059),(315569,39,318041029361179007,1,9,2234524928033),(315593,39,626764675699476695,1,8,36541891619),(315599,39,18382703017695233,1,9,4433548183585),(315613,39,321105440870664091,1,9,5534133651490),(315643,39,77993548432620349,1,9,2235598703650),(315677,39,610052368134965723,1,8,36541924387),(315697,39,301660690339701247,1,9,2235598703650),(315703,39,298680322115240233,1,9,1170415354946),(315739,39,211549164430264477,1,9,2236672444450),(315779,39,120170246086489541,1,9,2234524928033),(315803,39,462252221116783325,1,8,69828904001),(315829,38,7210249818325747,1,9,2237746186274),(315857,38,438440700304990367,1,8,310348121153),(315893,38,562547261445886259,1,8,36541891618),(315899,38,170287873904229437,1,9,2234524928033),(315937,38,110073902505043183,1,9,4434655545380),(315949,38,375958886220861547,1,8,38722930722),(315977,38,3396077657082455,1,9,1272419746881)]
def pmLateBlock314957_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(316003,38,468940889348893093,1,8,70903727170),(316033,38,297599748181531471,1,8,36575479842),(316067,38,607818676847802341,1,8,35501672481),(316073,38,603845211017214647,1,8,38689375266),(316087,37,379533955396108969,1,8,69864556641),(316097,37,440319449564551055,1,8,104188642369),(316109,37,162869312835377675,1,9,1272419746881),(316133,37,279811403489246627,1,8,35501672481),(316139,37,32370825889781933,1,9,3334036555809),(316153,37,672276685640002567,1,8,38722930722),(316189,37,192579656721357787,1,9,1171488048258),(316193,37,124170004100093423,1,8,35501672481),(316213,37,431442378714943603,1,8,36575447074),(316223,37,413384950910344817,1,8,35501672481),(316243,37,48421043114425621,1,8,69862459457),(316259,37,416863698634110629,1,8,35535226913),(316297,37,168677615663334295,1,8,104255755329),(316339,37,323659387116918901,1,8,36575447074),(316343,37,298088085716667305,1,8,69828904001),(316363,36,144046563087823501,1,8,69862459457),(316403,36,304362419130804917,1,8,35501672481),(316423,36,401430186368059129,1,8,105262416962),(316439,36,96825567778789385,1,8,35501673505),(316453,36,228836251600975075,1,8,36642555939),(316469,36,40772927986852211,1,8,36541891618),(316493,36,131169406077433739,1,8,104188642369),(316507,36,232703520460579741,1,8,37649221666),(316567,36,519386098008077449,1,7,1144031329),(316577,36,312367358485315439,1,8,38689375266),(316633,36,558321765155531239,1,7,2215709730),(316637,36,232349270428926875,1,8,172908119105),(316649,36,583827021941601527,1,7,1141934113),(316663,35,127018268538079465,1,8,70902678595),(316697,35,558609133702085159,1,7,1141934113),(316699,35,598250077735971421,1,7,2184250434),(316703,35,458494535342343761,1,8,36541924386),(316717,35,443209588550181739,1,8,71977469122),(316753,35,429177891272727583,1,7,2215708706),(316759,35,189789707156074825,1,8,36575448098),(316769,35,45910423572980783,1,8,69828904001),(316777,35,550901021770876279,1,7,1144031393),(316783,35,663215360968867489,1,7,2183201858),(316817,35,395908173313732703,1,8,35568781345),(316819,35,312219690969771349,1,8,70902678596),(316847,35,314449725310461665,1,8,35535227937),(316853,35,504395553115813619,1,7,1141935137),(316859,35,617429280580522493,1,7,2182186018),(316879,35,494826433503706369,1,7,2249263140),(316903,35,640856471075226841,1,7,2183234626),(316907,35,670268825557814189,1,7,3255895074),(316937,35,355781796236686871,1,7,3255927842),(316957,35,291041543969095387,1,8,105264514114)]
def pmLateBlock314957_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(317029,34,457999165350526243,1,7,1142982721),(317047,34,625121497066343017,1,7,2215709730),(317063,34,432463936749115769,1,7,1141935137),(317077,34,295865021268372691,1,7,3289483298),(317089,34,344937919805890927,1,7,1142982753),(317123,34,517979026368672005,1,7,2182153251),(317159,34,556515639690068441,1,7,2182153250),(317179,34,132342675470984509,1,8,69896013889),(317189,34,109278951730614467,1,8,37615633442),(317197,34,102539299742224459,1,8,43017898018),(317209,34,634264327118457895,1,7,2215709730),(317257,34,498758044460318551,1,7,1142982785),(317263,34,472495002824696449,1,7,2183201858),(317267,34,154053528081157397,1,7,1110475841),(317279,34,630978589029022865,1,7,1141935137),(317323,33,415519563528151117,1,7,3256943778),(317327,33,368196682557929153,1,7,1109427265),(317333,33,183081581349461459,1,7,1141937185),(317363,33,93731234781968501,1,8,69828904001),(317399,33,652140172532686793,1,7,2182186018),(317419,33,591539953025874349,1,7,2249263140),(317453,33,565075821577984331,1,7,2182186018),(317459,33,504188203759862741,1,7,2182153250),(317483,33,675361766207778797,1,7,1109427297),(317489,33,243722798930229503,1,7,1109427265),(317503,33,629764730570710897,1,7,1142982753),(317539,33,574088611430712229,1,7,2249263139),(317557,33,568537375327472563,1,7,1210091585),(317587,33,485666571005282389,1,7,6510676002),(317593,33,548273723079998887,1,7,1142982785),(317599,33,141833051191165393,1,7,2183234626),(317617,33,440932226112905599,1,7,1144031329),(317663,32,513002208950929937,1,7,1109427297),(317693,32,591057764122359995,1,7,2182153251),(317729,32,612407066678950895,1,7,1141935137),(317743,32,552117575458490977,1,7,1142982753),(317777,32,441775716756594719,1,7,1111524481),(317783,32,198749065561255241,1,7,1141934113),(317789,32,479596390487487515,1,7,2182153250),(317797,32,222186728562581539,1,7,3289450530),(317827,32,11264533125459397,1,7,1144033345),(317839,32,385579450705923265,1,7,1142983745),(317887,32,293401861990800625,1,7,2249264163),(317903,32,209533065325636865,1,7,2182153252),(317923,32,522729508643400997,1,7,3289450530),(317957,32,474612633937597379,1,7,1110475873),(317959,32,27419247768386809,1,7,1176537153),(317963,32,554547590668781261,1,6,34702370),(317987,32,1490374960300901,1,7,3255927842)]
def pmLateBlock314957_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(318007,31,553984295180759593,1,7,1176537153),(318023,31,626645222304766265,1,6,34669603),(318077,31,36635249053201979,1,7,3255895074),(318103,31,479675444375642761,1,6,69240897),(318107,31,26726044484331485,1,7,1175490593),(318173,31,406045601066019227,1,7,4329636898),(318203,31,653814687348136253,1,6,34669602),(318209,31,592829814021258191,1,6,34669602),(318229,31,276738494158271827,1,7,3256943810),(318233,31,293996475485302823,1,7,1110475841),(318247,31,522106135655278105,1,6,35718212),(318259,31,523598965756139509,1,6,35718211),(318287,31,605694041372480129,1,6,68192289),(318289,31,347629734952026655,1,6,69241921),(318299,31,115901222014899869,1,7,1109427265),(318313,31,334590732420995959,1,6,69241921),(318323,31,280586862063014453,1,7,1141934113),(318337,31,519966753961202767,1,6,68226082),(318377,31,458410147814347703,1,6,34702372),(318407,30,471704026195174073,1,6,34866213),(318419,30,163546261147569557,1,7,1109427297),(318443,30,33303479255254445,1,7,1109427265),(318457,30,231746101780776199,1,7,5436934178),(318467,30,41117005698406469,1,7,3255895074),(318503,30,187842617803360025,1,7,2182153255),(318523,30,112403163092919421,1,7,2183234626),(318559,30,607159000012046737,1,6,69241057),(318569,30,44219359228836983,1,7,2182186018),(318589,30,571438217749047355,1,6,69241921),(318629,30,420012447065669987,1,6,34669602),(318653,30,329917412644565627,1,6,68192289),(318677,30,215338553347000595,1,7,2182153251),(318679,30,623213841262585033,1,6,35750978),(318713,30,440834931766117895,1,6,34669603),(318737,30,304417678959914975,1,6,34669605),(318743,30,128250247355109641,1,6,68192289),(318749,30,15980188229150171,1,7,1141934113),(318817,29,18318190857497647,1,7,2215709730),(318833,29,86156549976650303,1,7,2182153250),(318863,29,335708584112966849,1,6,68193313),(318883,29,435982901835419365,1,6,35718212),(318889,29,284470002381948343,1,6,68257826),(318917,29,395405171238459779,1,6,68192289),(318919,29,560048427268776121,1,6,37815362),(318979,29,200491518839362117,1,6,35718306)]
def pmLateBlock314957_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(319027,29,35373451982906101,1,7,1142982753),(319037,29,282898211886696443,1,6,35685441),(319049,29,394408667334608471,1,6,34669602),(319057,29,88243043134076191,1,6,69240929),(319069,29,266421598179612955,1,6,69241921),(319093,29,453810383199766963,1,6,70289473),(319097,29,57668056479160199,1,6,34669602),(319127,29,504506241710860937,1,6,36734017),(319129,29,550914702406493095,1,6,35718210),(319133,29,620674843228654427,1,6,34669602),(319147,29,340534720141318765,1,6,101780515),(319169,29,123407208585388943,1,6,68192289),(319183,29,1831888020801025,1,6,35718211),(319223,28,178847267788648169,1,6,34669602),(319259,28,108446212559648861,1,6,68192289),(319279,28,384645522602628193,1,6,68290594),(319289,28,575767885909383239,1,6,35685441),(319339,28,367521765069564205,1,6,68226082),(319343,28,16122487625521313,1,6,68192289),(319357,28,123746556225536827,1,6,37815362),(319387,28,5441941367143645,1,6,102796353),(319399,28,506581120422963865,1,6,35718210),(319427,28,102844474493489669,1,6,34669602),(319433,28,80470168554649559,1,6,68197409),(319469,28,505221040079273003,1,6,35685441),(319477,28,185468184574699315,1,6,101780523),(319483,28,650257437676561981,1,5,2132033),(319489,28,45269939564867791,1,6,71338049),(319499,28,34174217943491789,1,6,34669603),(319519,28,202242551037404497,1,6,69240929),(319547,28,505270531946207357,1,6,68193313),(319567,28,237722646264359809,1,6,68225058),(319577,28,436275742543512935,1,5,1115172),(319589,28,174599098448385827,1,6,35685473),(319639,28,40840686236933257,1,6,35718274),(319673,27,409224845415217607,1,6,68192289),(319679,27,665586035288198129,1,5,1083425),(319687,27,574785955101754297,1,6,71339073),(319699,27,650089205008979605,1,5,2133057),(319727,27,431024074921289249,1,6,34669602),(319729,27,511645641954528703,1,5,1148962),(319757,27,91681250645176907,1,6,37782593),(319763,27,142706231008938197,1,6,68192289),(319819,27,392935032101532685,1,6,35718210),(319849,27,318302918179815799,1,6,101779491),(319883,27,337276121103456845,1,6,101746721),(319897,27,489205216047462055,1,5,2133057),(319919,27,251235387756377825,1,6,34669602),(319927,27,236300428616554921,1,6,69240929),(319937,27,359825811681080975,1,6,34669604),(319967,27,405656913194856209,1,5,3179649),(319973,27,29919738463181987,1,6,34669602),(319993,27,149860077867731719,1,6,35718210)]
def pmLateBlock314957_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(320009,27,53163846979564055,1,6,68194337),(320039,27,1843751166612761,1,6,68192289),(320053,27,131075363188246387,1,6,68225058),(320057,27,63954908650875719,1,6,68192289),(320063,27,159006492508218737,1,6,68192289),(320107,27,264532016000625709,1,6,70289537),(320113,27,614041009758119743,1,5,4260930),(320119,27,484419564461539945,1,5,1119266),(320143,26,89695165906587073,1,6,36766786),(320149,26,655481269303376083,1,5,1214498),(320179,26,427707636826434421,1,5,1116194),(320213,26,139201124839694099,1,6,68193313),(320219,26,484450639828167197,1,5,1083425),(320239,26,382933154870050849,1,5,1116195),(320267,26,502520812725060557,1,5,3179585),(320269,26,551658416564177995,1,5,2163778),(320303,26,62214935515181153,1,6,36734017),(320317,26,323819390777793787,1,5,3212354),(320329,26,514904956031740759,1,5,1116198),(320339,26,10751071397414165,1,6,34669602),(320387,26,406362417519204293,1,5,1083425),(320389,26,172768168240449859,1,6,101779495),(320417,26,170016373267504751,1,6,35685505),(320449,26,315994198524680335,1,5,2163778),(320477,26,362843643827145371,1,5,1083425),(320483,26,76380826722784037,1,6,68192289),(320513,26,573896530516849871,1,5,2131009),(320533,26,144331222535138899,1,6,69241921),(320539,26,338323205387839837,1,5,1116194),(320563,26,542106502032275701,1,5,1148962),(320609,26,653416113488167727,1,5,2131041),(320627,26,39519141468012341,1,6,35685473),(320647,26,203732013759333241,1,5,2294882),(320659,25,4929239212864597,1,6,35718242),(320669,25,679451061813614939,1,5,1115176),(320687,25,128559704542333409,1,6,68192289),(320693,25,424266927524845043,1,5,3179585),(320759,25,23931935760792809,1,6,35685441),(320767,25,568005738142525489,1,5,3212386),(320833,25,60101751388086799,1,6,68226082),(320843,25,300768556353470477,1,5,1083425),(320899,25,289012632764124613,1,5,2132033),(320927,25,10161060279808721,1,6,68192289),(320953,25,636812033239432903,1,5,7406658)]
def pmLateBlock314957_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(321017,25,646905246000582407,1,5,4228161),(321037,25,244317167380545355,1,5,1117220),(321047,25,454066964354759177,1,5,3179585),(321053,25,555141416521848539,1,5,1086497),(321073,25,680052076895274751,1,4,34881),(321109,25,591670564498581139,1,5,2132033),(321143,25,8154496158530153,1,5,1083425),(321163,25,187144549621281613,1,5,1116194),(321169,25,180781405237571935,1,5,1117218),(321187,25,48231011468498917,1,5,3212354),(321193,25,391821958585564855,1,5,1116195),(321199,25,384550741142878177,1,5,2163842),(321227,24,80384225468290445,1,5,1084449),(321239,24,313516801135878857,1,5,1083425),(321247,24,64285260731629585,1,5,2163779),(321289,24,164876371042240279,1,5,2132033),(321313,24,357822327935986159,1,5,2133057),(321319,24,2848729631749657,1,6,68225058),(321323,24,649544204301635309,1,5,1115170),(321359,24,351593540246471297,1,5,2131041),(321367,24,94070961889478473,1,5,2132033),(321397,24,238996928796064435,1,5,1117219),(321403,24,6147173497209277,1,5,2132065),(321443,24,594019556213964005,1,5,1083425),(321449,24,365815531267252151,1,5,1083425),(321467,24,472096326874056701,1,5,2131041),(321509,24,16186857006105251,1,5,5276737),(321547,24,30682028636399821,1,5,2132065),(321569,24,129350495214721775,1,5,1084449),(321577,24,124795967054819383,1,5,1247267),(321593,24,55330769448575303,1,5,6325313),(321617,24,586240248456175391,1,4,33889),(321619,24,178266817378501141,1,5,6358082),(321647,24,531281812707661217,1,4,66594),(321709,24,503493433584057067,1,4,66658),(321733,24,314216653171819651,1,5,2132033),(321743,24,350428464910947329,1,5,1084449),(321757,24,586247191056242587,1,4,66626),(321779,24,117296303044072373,1,5,1083425),(321799,23,3541973447926777,1,5,2132097),(321817,23,415467666952924711,1,5,2229474),(321823,23,535729912686698065,1,5,2163781),(321829,23,197849829602468323,1,5,1148962),(321947,23,489915328292639453,1,4,33857),(321949,23,656420366597254747,1,4,34913),(321983,23,135154401288623345,1,5,1083425)]
def pmLateBlock314957_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(322009,23,242136971901161191,1,5,4260930),(322013,23,490647783416653979,1,5,1115170),(322037,23,558241725503936819,1,4,33889),(322039,23,258659595772552681,1,5,3212354),(322067,23,281735984485823957,1,5,1088545),(322073,23,555702065033760551,1,4,33857),(322079,23,211282376930435921,1,5,1083425),(322093,23,577354151072669803,1,4,34881),(322097,23,193961957396589311,1,5,2131073),(322109,23,501067132226427899,1,4,66595),(322139,23,268423558357423517,1,5,1083425),(322193,23,602162084321064287,1,4,33889),(322213,23,1984898071863139,1,5,2163778),(322229,23,2383998481210355,1,5,2131009),(322237,23,492168059545194619,1,4,34945),(322243,23,329645799097523461,1,5,1214498),(322247,23,208159888404249017,1,5,1115170),(322249,23,244396244609950423,1,5,2132033),(322319,23,223974426017084993,1,5,1180706),(322327,23,588167470182499081,1,4,197730),(322339,23,107909798619855973,1,5,1148962),(322349,23,638133483568941419,1,4,66595),(322397,23,136295618648706587,1,5,3179585),(322403,23,70878041868712613,1,5,5276737),(322409,23,53120104004905847,1,5,1083425),(322417,23,80632780693209151,1,5,2132065),(322429,22,492598932917624635,1,4,35905),(322433,22,60551827382133839,1,5,1084449),(322459,22,74783968184109277,1,5,2132161),(322513,22,460705493799090847,1,4,66690),(322523,22,391407741932034845,1,4,34849),(322537,22,587385691420896247,1,4,69666),(322549,22,480941056950852403,1,4,99394),(322559,22,542110327585457969,1,4,66596),(322573,22,227705652778315,1,5,2163779),(322583,22,558210680389944329,1,4,66594),(322607,22,93335147224563041,1,5,1083425),(322613,22,583896779616393587,1,4,33889),(322627,22,421384326365087365,1,4,36929),(322633,22,118635399297971287,1,5,1116194),(322649,22,381421641810616679,1,4,66595),(322669,22,130889805339821227,1,5,1116194),(322709,22,566712541276904147,1,4,34849),(322727,22,47210720897129369,1,5,1115170),(322747,22,458398554867588349,1,4,67618),(322769,22,150763284238543775,1,5,1115170),(322783,22,237148157287124497,1,5,1116194),(322807,22,254016027066094825,1,4,69667),(322849,22,131114003438653423,1,5,2132033),(322859,22,614283954360443117,1,4,34849),(322877,22,243281235510333179,1,4,66594),(322919,22,94514750293472345,1,5,2131009),(322963,22,465934749523309909,1,4,69666),(322969,22,177972012184007335,1,5,1118242),(322997,22,635560006861962995,1,4,33857),(322999,22,123183866981206441,1,5,1116194)]
def pmLateBlock314957_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(323003,22,25556689198313981,1,5,2131009),(323027,22,355253968189250453,1,4,33857),(323053,22,628834167604775467,1,4,35105),(323077,22,655746655941171139,1,4,34913),(323083,22,94019012679569101,1,4,100386),(323087,22,329995973473077569,1,4,66594),(323123,21,681021116378559221,1,4,33857),(323137,21,71318832418282255,1,5,2163780),(323207,21,670991224671142265,1,4,66596),(323243,21,391973931800542829,1,4,66594),(323249,21,407419191445206911,1,4,66594),(323273,21,61908622766397143,1,5,1083425),(323333,21,269120134414119107,1,4,34849),(323339,21,442601069021318093,1,4,99362),(323369,21,369513266742449975,1,4,36897),(323377,21,470072866136268799,1,4,67618),(323383,21,265597128352865065,1,4,67619),(323413,21,103358343468099475,1,5,2163780),(323419,21,535761548792547997,1,4,34977),(323467,21,529731883917123661,1,4,100386),(323473,21,589848118695144031,1,4,99394),(323507,21,325638308314852469,1,4,33921),(323509,21,224089830682323187,1,4,66658),(323537,21,19957124328939167,1,5,1084449),(323549,21,77527485214355099,1,5,1115171),(323567,21,480124917671772449,1,4,34849),(323579,21,88481734127686205,1,4,66594),(323599,21,211970486756815681,1,4,66626),(323623,21,604977496741239577,1,4,67618),(323647,21,272903112400545649,1,4,34913),(323699,21,339327109005285173,1,4,99362),(323707,21,562996184482200253,1,4,34881),(323717,21,26929205476724291,1,4,34849),(323759,21,522165606913731041,1,4,66594),(323767,21,178002938130739369,1,4,66658),(323789,21,88409267847303179,1,4,66596),(323797,21,200316237091822867,1,4,66626),(323803,21,143690689708666909,1,4,35905),(323819,21,97145030490564269,1,4,34849),(323837,20,576880497309780155,1,4,66597),(323879,20,266275145299747865,1,4,33857),(323903,20,525080482177907825,1,4,34849),(323923,20,22377202720636693,1,5,3180609),(323927,20,310898028957932873,1,4,34849),(323957,20,578204120651443379,1,4,34849),(323987,20,610254471136690517,1,4,35873)]
def pmLateBlock314957_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(324053,20,249793346816372243,1,4,34849),(324067,20,239215477676014885,1,4,66627),(324089,20,208448242878860039,1,4,33857),(324097,20,217448057336619727,1,4,66626),(324113,20,590350971923436767,1,4,34849),(324119,20,41856068702592521,1,4,33857),(324179,20,458739132418304021,1,4,33857),(324209,20,576506806721034047,1,4,33921),(324217,20,301180420689406855,1,4,68643),(324223,20,294952859271623089,1,4,43073),(324239,20,683051247949876673,1,3,2081),(324293,20,61774056705314435,1,4,34849),(324299,20,580193392082357645,1,3,1058),(324319,20,119178287193132049,1,4,67619),(324329,20,186966442770047735,1,4,36897),(324397,20,54752754941667691,1,4,100386),(324403,20,4684320338414581,1,4,133154),(324419,20,291363478653407621,1,4,33857),(324427,20,308723929770640909,1,4,66658),(324439,20,604669992552030025,1,3,1090),(324449,20,482087091539059247,1,4,33889),(324469,20,163564017463269043,1,4,99394),(324473,20,651675480675961991,1,3,2081),(324497,20,519182638062915167,1,3,5153),(324503,20,375251079341535113,1,4,34849),(324517,20,107568304651411555,1,4,40001),(324523,20,478169673882111853,1,4,66626),(324529,20,195531535915527295,1,4,66626),(324557,20,41724308966075147,1,4,66594),(324587,20,218686458386985389,1,4,66594),(324589,20,186778086493931563,1,4,99394),(324593,20,599791882353684671,1,3,1089),(324617,20,210271624288699415,1,4,66598),(324637,19,628800303000859867,1,3,3106),(324673,19,516163257424576783,1,4,67618),(324697,19,506111884197841255,1,4,66627),(324707,19,674385752144172965,1,3,1089),(324733,19,251608879988725819,1,4,66626),(324743,19,301386173004833657,1,4,34849),(324757,19,214316830190185171,1,4,34945),(324763,19,300915976422136285,1,4,67622),(324799,19,393111314570235889,1,4,67619),(324809,19,1933952617454807,1,4,34849),(324839,19,330436711569741785,1,4,33857),(324847,19,21817492929017377,1,4,66626),(324869,19,210045448146835139,1,4,66595),(324889,19,313257035149826599,1,4,67619),(324893,19,392730319890206171,1,4,34849),(324949,19,25175647571998099,1,4,67619),(324953,19,592244579231443559,1,3,3105),(324977,19,180671640695458367,1,4,66594),(324979,19,332907998564412469,1,4,67620)]
def pmLateBlock314957_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(325019,19,675283324314330845,1,3,1058),(325027,19,459881823570433765,1,3,4131),(325043,19,477087220219478645,1,4,66596),(325063,19,510993548365583545,1,3,2083),(325079,19,580051998692442569,1,3,1089),(325093,19,327632648779075747,1,4,34913),(325133,19,668648471118735179,1,3,1089),(325153,19,509224251312441583,1,3,1090),(325163,19,254979575297256941,1,4,34849),(325187,19,378995529493405829,1,4,33889),(325189,19,523945920325195267,1,3,2145),(325217,19,660139630889710895,1,3,7201),(325219,19,53613692837910949,1,4,66628),(325229,19,181181861288623787,1,4,66594),(325307,19,527017134230190845,1,3,3105),(325309,19,509313189792504955,1,3,4161),(325343,19,692972854134829073,1,3,2081),(325349,19,157431049939655075,1,4,35873),(325439,19,621890055593507441,1,3,2081),(325447,19,20153565346891321,1,4,34913),(325463,19,294555038927639369,1,4,66594),(325477,19,139907221521141283,1,4,197699),(325513,18,325067431067944855,1,4,34881),(325517,18,334203479710534859,1,4,34849),(325537,18,288018633798988399,1,4,34945),(325597,18,504029671567574683,1,3,2083),(325607,18,491050506871833305,1,3,1089),(325643,18,27858520416763085,1,4,66595),(325667,18,169639362412894565,1,4,66596),(325673,18,136714082951618615,1,4,33857),(325693,18,247958022250578427,1,4,34913),(325709,18,317689949353493387,1,4,34849),(325723,18,275385769938522013,1,4,66626),(325729,18,177373178317117231,1,4,34881),(325747,18,619942343579074357,1,3,1090),(325769,18,287359872512727191,1,4,34849),(325777,18,546024791516463967,1,3,1090),(325783,18,538022322662088841,1,3,2113),(325807,18,489720098221302241,1,3,2082),(325813,18,283286797198885363,1,4,34881),(325849,18,665398461497687527,1,3,2082),(325877,18,681006753337167923,1,3,1089),(325883,18,590722321134211901,1,3,2081),(325889,18,680938896104176079,1,3,1089),(325939,18,33291160762836469,1,4,66627),(325943,18,618272757679610153,1,3,2081),(325957,18,308584093985489155,1,3,3137),(325987,18,374556632699908261,1,3,1122),(325993,18,456623016655796599,1,3,4130),(325999,18,22650811203576481,1,4,67618)]
def pmLateBlock314957_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(326023,18,432571507956464761,1,3,2082),(326057,18,311944955824734647,1,3,1089),(326063,18,8459925673891553,1,4,34849),(326083,18,290363423967180805,1,3,2083),(326087,18,477775893053322425,1,3,1060),(326099,18,98971264414246805,1,4,66594),(326113,18,541035972506960047,1,3,2177),(326143,18,290962485267762481,1,3,2082),(326147,18,350205613048406597,1,3,3105),(326149,18,119849229218640835,1,4,69666),(326153,18,332670380909099543,1,3,1058),(326189,18,316053443857692779,1,3,2081),(326203,18,210452975630681725,1,4,66627),(326219,18,670675233406092557,1,3,1058),(326309,18,668734024599668579,1,3,2081),(326323,18,493362326500428661,1,3,2113),(326353,18,249170280711592351,1,3,1090),(326437,18,197451549354943459,1,3,2145),(326449,18,561568651629267967,1,3,2145),(326479,17,401032741683815041,1,3,2082),(326497,17,259923857180437039,1,3,1122),(326503,17,385453705926961753,1,3,1090),(326539,17,671594525695963213,1,3,2082),(326549,17,672513699601705427,1,3,1121),(326567,17,519941750449075865,1,3,1059),(326597,17,84149639766169475,1,4,33857),(326609,17,481836588215691935,1,3,3105),(326617,17,313159219769823463,1,3,2113),(326633,17,97535403420965879,1,4,33857),(326657,17,583011481304812751,1,3,2081),(326659,17,10828600159750213,1,4,132162),(326687,17,624816409687782737,1,3,1089),(326693,17,533023693600570595,1,3,2081),(326707,17,56418822461496565,1,4,66627),(326737,17,445166727940363039,1,3,1186),(326773,17,170523736165226419,1,3,3137),(326779,17,73647659650673341,1,4,34881),(326863,17,598066655389329409,1,3,1090),(326867,17,2302312186179221,1,4,99362),(326869,17,414832849220636947,1,3,1250),(326903,17,674801508708907241,1,3,2081),(326923,17,525416971160628685,1,3,2083),(326939,17,426451388389276253,1,3,1058),(326947,17,393532588102029925,1,3,3137),(326983,17,209336128150463545,1,3,2113),(326993,17,127062241971733535,1,4,34849)]
def pmLateBlock314957_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(327017,17,305062071778934135,1,3,1060),(327023,17,649680995305284257,1,3,2081),(327059,17,127145127088616789,1,3,2081),(327079,17,345390202408634521,1,3,2113),(327127,17,548114719220625865,1,3,4161),(327133,17,212727213902953627,1,3,2177),(327163,17,380965347088069693,1,3,1090),(327179,17,20344461862873805,1,4,66594),(327193,17,281267429009355559,1,3,3106),(327203,17,351419630550310757,1,3,1058),(327247,17,133069793524866433,1,3,2084),(327263,17,654406257300254609,1,3,3105),(327277,17,268310520837371563,1,3,2083),(327289,17,385239701055850375,1,3,5185),(327317,17,653580884378506451,1,3,1121),(327319,17,612423795773731465,1,3,4161),(327337,17,355257388813719223,1,3,1091),(327343,17,305343904050649057,1,3,1186),(327347,17,647060343342065525,1,3,1089),(327407,17,468372965737407521,1,3,1058),(327409,17,172423166669294527,1,3,2145),(327443,17,568601325853784789,1,3,1089),(327463,17,218645543485466137,1,3,1122),(327469,17,233139407797458283,1,3,1090),(327473,17,166010776468156415,1,3,2081),(327479,17,360916401224242985,1,3,1058),(327493,17,249975573709045507,1,3,2082),(327499,17,64924551488905741,1,3,2082),(327529,16,353009204791824247,1,3,1122),(327553,16,664328487662303311,1,3,1090),(327557,16,402552023047824707,1,3,1058),(327583,16,414275694829896913,1,3,2082),(327619,16,183841815046112773,1,3,2113),(327647,16,538743751417969937,1,3,1058),(327667,16,474846523874001589,1,3,1186),(327689,16,670297282653548567,1,3,2081),(327707,16,50437678701347165,1,3,1059),(327737,16,10706484554295623,1,4,33857),(327739,16,507617910750507133,1,3,1090),(327757,16,1631054151316363,1,3,2083),(327779,16,265299478575725477,1,3,1217),(327799,16,472979101020839017,1,3,1186),(327809,16,647496573620250959,1,3,1059),(327823,16,489809765148414913,1,3,1090),(327827,16,695329201203709013,1,3,1089),(327829,16,44588007419365075,1,4,35905),(327869,16,15813695774985851,1,3,2081),(327889,16,585997581566050207,1,3,1122),(327917,16,59908335313818923,1,3,1059),(327953,16,153100451285685215,1,3,1089),(327967,16,539820184186782289,1,3,2082),(327983,16,8628084386755169,1,3,1089)]
def pmLateBlock314957_19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(328037,16,298486072898322467,1,3,1089),(328067,16,572310035912812997,1,3,1089),(328093,16,308530627086048859,1,3,3137),(328103,16,174149355763297433,1,3,2081),(328109,16,496723033804239851,1,3,1089),(328127,16,394751054860675313,1,3,1089),(328129,16,360353723451184783,1,3,1090),(328177,16,466953285973835455,1,3,4161),(328213,16,650607654920281171,1,2,34),(328243,16,150878000222193397,1,3,2082),(328249,16,376194105094277959,1,3,2113),(328277,16,345196683436020371,1,3,1058),(328283,16,5348187685512605,1,3,2081),(328303,16,292388180627251105,1,3,2084),(328327,16,482568974409958777,1,3,6209),(328333,16,209760111070408651,1,3,2082),(328373,16,359252535481304051,1,3,1058),(328379,16,417824913490498301,1,3,2081),(328397,16,375681019178334731,1,3,1058),(328429,16,492832997015516971,1,3,2082),(328439,16,607753112906387177,1,2,33),(328513,16,526279503775621135,1,2,67),(328519,16,138887586213048889,1,3,2113),(328543,16,440304243871417489,1,3,1090),(328579,16,72667756350053317,1,3,2145),(328589,16,235142747858632907,1,3,1185),(328619,16,349198732767945581,1,3,2081),(328633,16,685901845358226631,1,2,34),(328639,16,554970861775910641,1,2,66),(328667,16,259712599472834333,1,3,2081),(328687,15,337300811667302689,1,3,1154),(328753,15,659300575083603199,1,2,66),(328787,15,278974974784776725,1,3,1060),(328789,15,456700818017201299,1,3,2083),(328813,15,686242063091952811,1,2,66),(328829,15,695618157176045627,1,2,34),(328837,15,347921412523024963,1,3,2113),(328849,15,81631861464600415,1,3,3106),(328883,15,498150714381811061,1,3,2081),(328897,15,685276942694656399,1,2,129),(328919,15,28148117207813321,1,3,2081)]
def pmLateBlock314957_20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(329009,15,198404535757346303,1,3,2081),(329027,15,218107558001708933,1,3,2081),(329053,15,610058240926449691,1,2,66),(329059,15,495081639586066597,1,3,1122),(329083,15,562802342921857981,1,2,34),(329089,15,569684324662107727,1,2,129),(329123,15,181167187822869221,1,3,2081),(329143,15,527455799236582825,1,2,67),(329167,15,153782642493249793,1,3,2084),(329177,15,399219156533877479,1,3,1121),(329207,15,605612000828270057,1,2,65),(329209,15,314961706227908359,1,3,2083),(329233,15,198484044049582303,1,3,1090),(329243,15,440151444500453213,1,3,2081),(329257,15,421187234555383351,1,3,1122),(329269,15,16156556736799603,1,3,2082),(329293,15,10640603595475339,1,3,1090),(329297,15,671259850989813023,1,2,65),(329299,15,440194580422245397,1,3,1122),(329317,15,685320899656109347,1,2,65),(329333,15,263449844546208179,1,3,3105),(329347,15,525570419781412549,1,2,194),(329387,15,629758975149594221,1,2,34),(329419,15,265727097470183821,1,3,1090),(329473,15,469767606070273999,1,2,65),(329489,15,597168178261088735,1,2,34),(329503,15,386575413237114961,1,2,34),(329557,15,222272744711788435,1,3,4133),(329587,15,302807805729826357,1,3,3137),(329627,15,142346343897689309,1,3,2081),(329629,15,427929143056112731,1,2,66),(329639,15,32897484997970585,1,3,1058),(329657,15,165742283675361479,1,3,1058),(329663,15,262689538456903409,1,3,1058),(329677,15,486755410642231051,1,2,97),(329683,15,297804684800607637,1,3,2082),(329717,15,435752199188588339,1,2,33),(329723,15,628596318527053373,1,2,33),(329773,15,298756754250593899,1,3,3137),(329779,15,218254806607576309,1,3,1091),(329789,15,500581808669659643,1,2,34),(329803,15,5808226802120461,1,3,2113),(329863,15,157306466975466361,1,3,1090),(329867,15,432709869995116877,1,2,33),(329873,15,51783964523410271,1,3,1089),(329899,15,658732286167219309,1,2,35),(329947,15,114879806577474589,1,3,1122),(329957,15,621172710474238883,1,2,65),(329969,15,487048094058165695,1,2,33),(329977,15,106071032623071751,1,3,2145),(329993,14,25726793897842967,1,3,2081),(329999,14,519852939118049345,1,2,65)]
def pmLateBlock314957_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(330017,14,574833941922786287,1,2,34),(330019,14,148159877989727845,1,3,4161),(330047,14,3471075886507121,1,3,2081),(330053,14,603641375908071683,1,2,65),(330067,14,263560120066746133,1,3,2113),(330097,14,461116482004549183,1,3,2113),(330103,14,94791394532834665,1,3,2113),(330133,14,411058763512674259,1,2,34),(330139,14,404369547020775133,1,2,65),(330167,14,153665214461666729,1,3,2081),(330199,14,321997673807607241,1,3,2082),(330203,14,273595603105538333,1,3,1058),(330217,14,291495717331872247,1,3,5185),(330227,14,693558856903370933,1,2,65),(330229,14,161135610769029427,1,3,1122),(330287,14,242860106685642593,1,3,1089),(330313,14,28305075592467031,1,3,1090),(330329,14,159390327935799143,1,3,2081),(330347,14,341729272511654957,1,2,33),(330383,14,205095034776453569,1,3,1089),(330389,14,82770141556400339,1,3,1089),(330409,14,199492599052010167,1,3,1122),(330413,14,251561184483914987,1,3,1058),(330427,14,590634957977157373,1,2,70),(330433,14,449428360222003087,1,2,161),(330439,14,600760852008356281,1,2,34),(330469,14,533017200750826915,1,2,65),(330509,14,267146392213640267,1,3,1121),(330557,14,390678152335752443,1,2,33),(330563,14,575564857677487493,1,2,65),(330587,14,62696828075882141,1,3,1121),(330607,14,508839247141600417,1,2,65),(330623,14,466895165010561713,1,2,65),(330643,14,466041647050786645,1,2,35),(330679,14,195411865793151913,1,3,2082),(330683,14,80437149005769725,1,3,1059),(330689,14,61097369838649487,1,3,2081),(330697,14,67641026283586519,1,3,1122),(330703,14,296055900861739777,1,2,194),(330719,14,35847006264151313,1,3,1058),(330749,14,141898236338373563,1,3,1058),(330767,14,45253639530286913,1,3,2081),(330787,14,345103632179780965,1,2,67),(330823,14,57185728680439609,1,3,3106),(330839,14,681426291025884233,1,2,34),(330853,14,108672234045299491,1,3,2113),(330857,14,557703453626109047,1,2,33),(330859,14,457294427927420461,1,2,34),(330887,14,273878366139330425,1,2,36),(330899,14,162631766952911957,1,3,1121),(330907,14,57537522493579741,1,3,2145),(330917,14,391431872727894371,1,2,97),(330943,14,325916662791863281,1,2,34),(330983,14,192906771100805081,1,3,2081),(330997,14,124913897104804915,1,3,1092)]
def pmLateBlock314957_22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(331013,14,534627533013704387,1,2,161),(331027,14,611736926389501141,1,2,34),(331043,14,641680202297095781,1,2,65),(331063,14,300234433543100713,1,2,34),(331099,14,35567350167709,1,3,2083),(331127,14,471356957569604969,1,2,33),(331147,14,136591572718185037,1,3,4130),(331153,14,306190488831199327,1,2,161),(331159,14,649734227147171209,1,2,67),(331183,14,135269086338327265,1,3,2085),(331207,14,90866520347602105,1,3,3107),(331217,14,499217135055051935,1,2,33),(331249,14,357535340710591,1,3,2113),(331259,14,596934109848822845,1,2,65),(331277,14,696916918232807243,1,2,33),(331307,14,106211588728677869,1,3,1121),(331319,14,556628268251721257,1,2,34),(331333,14,399859553680778755,1,2,65),(331337,14,262737531417032279,1,2,34),(331349,14,613895795038074515,1,2,34),(331369,14,124168255441579639,1,3,2083),(331399,14,702872094761483641,1,2,65),(331489,13,282834483823232431,1,2,66),(331519,13,484396212354688561,1,2,66),(331523,13,380400116207754053,1,2,33),(331537,13,353379074202362335,1,2,35),(331543,13,443289381127703305,1,2,48),(331547,13,46833542622755933,1,3,1089),(331553,13,36443176021496303,1,3,2081),(331579,13,18163482744861565,1,3,1090),(331589,13,282849183739846403,1,2,34),(331603,13,277395114676869397,1,2,97),(331609,13,314248938871809127,1,2,97),(331613,13,551808651840983579,1,2,34),(331663,13,391521977017385665,1,2,35),(331693,13,450518549075751403,1,2,34),(331697,13,572191525966686335,1,2,35),(331739,13,321811759264838429,1,2,38),(331753,13,635083027065389047,1,2,98),(331769,13,239371339717662983,1,2,65),(331777,13,144605611158249679,1,3,2145),(331819,13,658249753219880941,1,2,66),(331883,13,63423507980799533,1,3,1089),(331889,13,186757496390702399,1,3,1061),(331897,13,68347817334393223,1,3,2113),(331907,13,22844119447136453,1,3,1089),(331909,13,122189784295091779,1,3,1092),(331937,13,523732475185757039,1,2,97),(331943,13,399357904813295513,1,2,34),(331957,13,225307989717160435,1,2,65),(331967,13,379290879551197169,1,2,33),(331973,13,693688563593972867,1,2,34),(331999,13,42886526234511889,1,3,2083)]
def pmLateBlock314957_23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(332009,13,91304805096669431,1,3,1089),(332069,13,90955946499928547,1,3,1121),(332099,13,526028849554936709,1,2,33),(332117,13,583742516015460755,1,2,36),(332147,13,433958769659464757,1,2,34),(332159,13,140429417533144241,1,2,34),(332183,13,58814222046998921,1,3,1089),(332203,13,153038477911040365,1,3,2113),(332219,13,682119257072950781,1,2,65),(332273,13,310417188226838207,1,2,33),(332287,13,327691914036359473,1,2,67),(332303,13,253389670907024705,1,2,35),(332309,13,24795198294770771,1,3,1089),(332317,13,306790061782747867,1,2,34),(332393,13,60927578783703671,1,2,33),(332399,13,246002976096249761,1,2,34),(332447,13,240593706971984849,1,2,33),(332467,13,619576107304349557,1,2,34),(332477,13,335565998709979259,1,2,97),(332489,13,273617868738120407,1,2,33),(332509,13,69577719461122459,1,2,65),(332513,13,569065825273203119,1,2,34),(332567,13,433144009335293705,1,2,33),(332569,13,552077318859483175,1,2,34),(332573,13,706918167243451355,1,2,65),(332617,13,16356569549966167,1,3,5185),(332623,13,706027545732587137,1,2,97),(332687,13,395353686723584705,1,2,33),(332699,13,165066253012878557,1,2,34),(332729,13,512261843776261319,1,2,65),(332743,13,70896001587370681,1,2,34),(332749,13,245041689311032075,1,2,65),(332803,13,260964747143243845,1,2,65),(332873,13,214065083180567639,1,2,65),(332887,13,617055443619161161,1,2,226),(332903,13,709520535975746393,1,1,2),(332933,13,590467394221396547,1,2,97),(332947,13,698680218190467157,1,1,1),(332987,13,540852081685740797,1,2,65),(332989,13,3206295318678139,1,2,68),(332993,13,697477485261535631,1,1,1)]
def pmLateBlock314957_24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(333023,13,44060264653816337,1,2,193),(333029,13,414366939677075363,1,2,33),(333049,13,18448057346698759,1,2,35),(333097,12,218623281032367415,1,2,65),(333107,12,248099663593269749,1,2,129),(333139,12,47079987952510741,1,2,34),(333197,12,218138204217998027,1,2,33),(333209,12,139386765803100839,1,2,65),(333227,12,94511445244225901,1,2,33),(333233,12,376324760851328639,1,2,65),(333253,12,190698476523901315,1,2,69),(333269,12,504830426706901523,1,2,34),(333283,12,658266593998321957,1,2,97),(333287,12,232575036018909401,1,2,33),(333323,12,418341305318393549,1,2,34),(333337,12,179864947225029415,1,2,67),(333349,12,76081186772260579,1,2,65),(333367,12,339754488015778345,1,2,35),(333419,12,290404170032304173,1,2,34),(333427,12,70784796361351477,1,3,3106),(333433,12,208745181103296391,1,2,66),(333449,12,509793508187940503,1,2,33),(333457,12,618504823031873887,1,2,66),(333479,12,459975969618276761,1,2,33),(333493,12,265791642420586483,1,2,34),(333497,12,600051404497792967,1,2,65),(333503,12,384712165530464753,1,2,65),(333517,12,251936485990358539,1,2,34),(333533,12,170702138452561307,1,2,34),(333539,12,110178803418724901,1,2,34),(333563,12,190156383524361533,1,2,34),(333589,12,334851477912217939,1,2,67),(333623,12,467740668931882793,1,2,33),(333647,12,696559049201222273,1,1,3),(333673,12,565564556652533623,1,2,34),(333679,12,309798839981576353,1,2,34),(333713,12,573786632977199711,1,2,34),(333737,12,339617467685425079,1,2,33),(333757,12,538747702043219323,1,2,38),(333769,12,361175076789608407,1,2,97),(333779,12,43138264711064981,1,2,33),(333787,12,286827343114278685,1,2,65),(333793,12,686677426766593711,1,1,1),(333857,12,74028535211150063,1,2,33),(333923,12,573404514098021285,1,2,65),(333959,12,681763332066354041,1,1,1),(333973,12,700719360414906067,1,1,1),(333989,12,38501181719324003,1,2,33),(333997,12,147540889934056171,1,2,194)]
def pmLateBlock314957_25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(334043,12,444147404825106461,1,2,33),(334049,12,525080534430101423,1,2,65),(334057,12,543793643861354743,1,2,65),(334093,12,77365734422417995,1,2,67),(334099,12,415055956733461717,1,2,97),(334127,12,150595298325872225,1,2,33),(334133,12,357742417716074099,1,2,33),(334157,12,557672683994131595,1,2,65),(334177,12,655400351378253871,1,1,1),(334183,12,319866511391439961,1,2,66),(334189,12,198792285984307627,1,2,34),(334199,12,307070785472128361,1,2,65),(334247,12,612221683987014809,1,1,1),(334289,12,105675655873120415,1,2,33),(334297,12,520799366400270055,1,2,36),(334319,12,44558412920951585,1,2,33),(334379,12,501925950725958125,1,2,33),(334387,12,544298678634071797,1,2,65),(334393,12,291278688012911431,1,2,65),(334403,12,343570550116661381,1,2,34),(334423,12,158560869259986505,1,2,67),(334427,12,412756455884292509,1,2,289),(334429,12,546210224635868443,1,2,65),(334487,12,236897580002109065,1,2,65),(334493,12,80232829829003099,1,2,65),(334507,12,473367148971446893,1,2,67),(334513,12,22858805428839295,1,2,35),(334547,12,315853908166450325,1,2,33),(334549,12,608185384842833683,1,1,2),(334603,12,406693822579105741,1,2,34),(334619,12,585397182964769885,1,1,1),(334637,12,688645691440585067,1,1,1),(334667,12,472271281789974029,1,2,33),(334693,12,74465026715566627,1,2,97),(334717,12,326854780894033723,1,2,67),(334753,12,72490290521265775,1,2,67),(334759,12,159357803071963801,1,2,34),(334787,12,482092148370009605,1,2,33),(334793,12,123214564037604311,1,2,65),(334843,12,310855152911402557,1,2,34),(334877,12,79021610268843227,1,2,33),(334889,12,12980412963214391,1,2,33),(334897,12,107384588317072639,1,2,129),(334963,12,72282808752190261,1,2,34),(334973,12,698521943531495483,1,1,2),(334987,12,194534985218932045,1,2,68)]
def pmLateBlock314957_26 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(335009,11,486649395381454703,1,2,65),(335029,11,557736382847849971,1,1,2),(335033,11,109801158512022983,1,2,33),(335047,11,583579348657996729,1,2,97),(335057,11,392966836926200735,1,2,65),(335089,11,390981578250447295,1,2,66),(335107,11,605187125624039749,1,2,34),(335113,11,646008967190969623,1,2,66),(335117,11,194855724411786827,1,2,34),(335123,11,563632218376273109,1,2,34),(335149,11,574199897695079275,1,2,34),(335173,11,552837145051936003,1,2,34),(335207,11,148613990272745561,1,2,33),(335213,11,152821109362933163,1,2,33),(335249,11,124843852080126047,1,2,33),(335299,11,259021688074155013,1,2,65),(335323,11,226878703239891229,1,2,34),(335347,11,335796185437959349,1,2,98),(335383,11,170412746452489,1,2,66),(335417,11,126953897271813959,1,2,34),(335429,11,598033584656170499,1,1,3),(335449,11,167430890111460199,1,2,65),(335453,11,507071009826961691,1,1,2),(335459,11,497605300716519845,1,2,33),(335473,11,337965942717621055,1,2,35),(335477,11,535286529352012211,1,2,33),(335507,11,639300665666137685,1,1,4),(335519,11,446663707803433937,1,2,33),(335527,11,579765615030344089,1,1,1),(335557,11,404679438816578179,1,2,129),(335579,11,180378125388738077,1,2,97),(335633,11,455147176133702111,1,2,65),(335653,11,157055978358386659,1,2,66),(335663,11,13639411255309409,1,2,34),(335669,11,582977661042771059,1,1,1),(335689,11,492182769832515415,1,2,66),(335719,11,336351031507787353,1,2,66),(335729,11,64189802234958911,1,2,34),(335743,11,692706851773289137,1,1,2),(335747,11,254451420706367429,1,2,129),(335807,11,460799171939739377,1,1,2),(335809,11,582211311835010191,1,1,2),(335843,11,335070907146254117,1,2,33),(335857,11,31242712871484607,1,2,34),(335879,11,305425761893459705,1,2,65),(335893,11,486476163649561171,1,2,66),(335897,11,529175161270469927,1,1,2),(335953,11,88465814454482719,1,2,65),(335957,11,1576612520247443,1,2,36),(335999,11,630249428008218545,1,1,2)]
def pmLateBlock314957_27 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(336059,11,102040347492379901,1,2,65),(336079,11,544185118243636225,1,1,2),(336103,11,233329370167763929,1,2,65),(336143,11,348076482311860289,1,2,65),(336157,11,686424952004432347,1,1,1),(336163,11,491753509033673317,1,2,34),(336199,11,653016890704918585,1,1,2),(336223,11,575924304781100689,1,1,2),(336227,11,120350134550411429,1,2,161),(336247,11,609655179093793129,1,1,1),(336263,11,310380449520710777,1,2,33),(336307,11,165639412091209333,1,2,67),(336317,11,117948110596976507,1,2,65),(336353,11,250640909324904623,1,2,33),(336373,11,504175309015173427,1,1,1),(336397,11,421527535601883979,1,1,2),(336403,11,427706066685069781,1,2,65),(336419,11,175698493970768741,1,2,65),(336437,11,454888993872177011,1,1,2),(336499,11,426788220362601781,1,1,2),(336503,11,12223414444561001,1,2,65),(336527,11,668322593135542721,1,1,1),(336529,11,663577462368775519,1,1,1),(336563,11,305810355546092405,1,2,65),(336577,11,346359570568243087,1,2,34),(336587,11,659619148838343053,1,1,1),(336593,11,340900472762958239,1,1,2),(336599,11,618072423719400137,1,1,1),(336613,11,261228387297435043,1,2,34),(336643,11,253692138628643653,1,2,65),(336649,11,301912922316260119,1,2,35),(336653,11,5878247780363339,1,2,65),(336667,11,310392321129312349,1,2,98),(336683,11,457445035769856749,1,1,1),(336689,11,659216839854019583,1,1,1),(336703,11,457629453001608817,1,1,2),(336727,11,111583759261837129,1,2,34),(336767,11,231596687461303985,1,2,65),(336769,11,44222106201332815,1,2,34),(336773,11,329568569796593987,1,2,34),(336793,11,702017635651315879,1,1,2),(336803,11,694939405408159973,1,1,1),(336823,11,657453109316614057,1,1,2),(336829,11,533836103653466491,1,1,1),(336857,11,306307336433813735,1,2,65),(336863,11,409594968499933457,1,1,1),(336887,11,690938190142683113,1,1,1),(336899,11,505434111098673221,1,1,1),(336929,11,508028788985845487,1,1,1),(336977,11,685559494355999519,1,1,1),(336983,11,511259166786205769,1,1,1),(336989,11,544643280190543643,1,1,1)]
def pmLateBlock314957_28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(337013,11,164935642967185331,1,2,65),(337039,11,296097611703436225,1,1,2),(337049,11,331294172597848487,1,1,2),(337069,11,620899306811395819,1,1,1),(337097,11,267489323317767383,1,2,33),(337153,11,116515933847922127,1,2,97),(337189,10,249602279301570019,1,2,35),(337213,10,428693797093783291,1,1,1),(337217,10,665960822822265359,1,1,1),(337223,10,700133949302862905,1,1,1),(337277,10,521734131065766203,1,1,3),(337279,10,662321489147303089,1,1,1),(337283,10,717250586832521669,1,1,1),(337313,10,392856843911364719,1,2,33),(337327,10,331069738718038753,1,2,35),(337339,10,13501538592361981,1,2,66),(337343,10,488532973012403441,1,1,1),(337349,10,377824334738647427,1,2,34),(337369,10,312731829202062055,1,2,34),(337397,10,239485739971634483,1,2,33),(337427,10,65650462359353813,1,2,35),(337453,10,229760727679825003,1,2,66),(337487,10,446140498148252033,1,2,33),(337489,10,262890934136634655,1,2,34),(337517,10,171993590022817451,1,2,34),(337529,10,118903393629953927,1,2,97),(337537,10,409270766922968911,1,1,2),(337543,10,638994742127372665,1,1,3),(337607,10,638927229189546425,1,1,4),(337609,10,581982608781536983,1,1,2),(337627,10,497653437963338269,1,1,1),(337633,10,155839292946210223,1,2,34),(337669,10,331060899088040131,1,2,66),(337697,10,308061059626478063,1,2,33),(337759,10,169895403234837649,1,2,65),(337817,10,538338412560608423,1,1,1),(337837,10,359291595296227819,1,2,34),(337853,10,675031308413646203,1,1,1),(337859,10,242844659620210181,1,2,34),(337867,10,226801925552234125,1,2,35),(337873,10,269658626468148895,1,2,65),(337903,10,580619077401591073,1,1,1),(337907,10,639393959095747253,1,1,1),(337949,10,591009978207371483,1,1,1),(337957,10,506674261025534179,1,1,2),(337969,10,44800845896648959,1,2,65),(337973,10,582127970241654131,1,1,1),(337999,10,433135057063626625,1,1,2)]
def pmLateBlock314957_29 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(338027,10,76170267264916013,1,2,65),(338119,10,15375053616426937,1,2,97),(338137,10,557131124210347495,1,1,1),(338153,10,536490769011558647,1,1,1),(338159,10,480614679510159905,1,1,1),(338167,10,57738352111382761,1,2,225),(338183,10,245621049219118073,1,2,33),(338197,10,463111396616813395,1,1,3),(338203,10,698248272087671389,1,1,1),(338207,10,291666557495971409,1,2,33),(338237,10,141118533287312123,1,2,33),(338263,10,305064292376155465,1,2,68),(338267,10,9509177788211357,1,2,65),(338279,10,640953667682423897,1,1,1),(338287,10,415889025474232993,1,1,1),(338293,10,80088558450431155,1,2,68),(338309,10,162570719822532419,1,2,65),(338323,10,227526898854558037,1,2,194),(338347,10,232806920553842029,1,2,34),(338369,10,682476282023198351,1,1,1),(338383,10,706901882841989377,1,1,1),(338389,10,318692420359644691,1,2,34),(338407,10,605964842556696793,1,1,1),(338413,10,665995062776962603,1,1,1),(338449,10,411570370638007519,1,1,1),(338473,10,35933568712217143,1,2,66),(338497,10,322984870348543759,1,2,34),(338543,10,36737996857464737,1,2,97),(338567,10,309796031878195577,1,1,1),(338573,10,332664100877381579,1,2,65),(338579,10,489107597743094357,1,1,2),(338609,10,133457828053504895,1,2,33),(338659,10,563314748010213925,1,1,2),(338669,10,266951444255848235,1,1,1),(338683,10,633353073041644861,1,1,2),(338687,10,525954464847706673,1,1,1),(338707,10,327226357181186773,1,1,3),(338747,10,246251655230297981,1,1,2),(338753,10,472591259695548431,1,1,1),(338777,10,209511909612003431,1,2,33),(338803,10,383671948813151797,1,1,1),(338839,10,673101833165902729,1,1,3),(338867,10,130354804523657333,1,2,38),(338893,10,407600264310223627,1,1,2),(338909,10,659672254337677979,1,1,1),(338959,10,550549759025921857,1,1,1),(338993,10,21752439416548607,1,2,34),(338999,10,234498637336670249,1,1,3)]
def pmLateBlock314957_30 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(339023,10,153622530842277761,1,2,34),(339049,10,419899646074772599,1,1,3),(339103,10,419811582736599505,1,1,1),(339107,10,40522683800436197,1,2,34),(339127,10,229414951670062249,1,1,2),(339139,10,451902193981172485,1,1,2),(339173,10,685895794574858147,1,1,1),(339187,10,541015447562672053,1,1,4),(339223,10,226225191252345097,1,1,2),(339239,10,529914813475373081,1,1,1),(339247,10,167115794167097953,1,2,68),(339257,10,255834082351388231,1,1,2),(339289,10,20110230344753767,1,2,129),(339307,10,239833409570354989,1,1,1),(339323,10,77529169108242365,1,2,35),(339373,10,397439138606915563,1,1,2),(339413,10,169029340327197203,1,1,1),(339433,10,31445389098491383,1,2,65),(339467,10,335017974962383565,1,1,5),(339517,10,642188666499796987,1,1,2),(339527,10,222985604237529401,1,1,2),(339539,10,366956507907384341,1,1,1),(339583,10,364585762454440369,1,1,1),(339589,10,646944748027714627,1,1,2),(339617,10,13511900514728303,1,2,33),(339637,10,236420312463245299,1,1,2),(339649,10,548700374559372175,1,1,2),(339653,10,277009390632313475,1,1,3),(339659,10,398922721719676301,1,1,2),(339673,10,170339662253831143,1,2,65),(339679,10,519662378145185809,1,1,6),(339707,10,351758175039228221,1,1,1),(339727,10,165331754952306241,1,1,2),(339749,10,691110702993731555,1,1,2),(339769,10,373633290147903559,1,1,3),(339799,9,250348821902743369,1,2,68),(339817,9,591578570323451767,1,1,2),(339827,9,527721506820155957,1,1,1),(339839,9,130808972963761841,1,2,34),(339863,9,136609541256518537,1,2,97),(339887,9,140325548283598049,1,2,33),(339943,9,311023307775816409,1,1,2),(339959,9,469582927642098665,1,1,1)]
def pmLateBlock314957_31 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(340007,9,8760312889001753,1,2,33),(340027,9,178606243846286461,1,2,98),(340037,9,96459418078171139,1,2,34),(340049,9,520573125698496287,1,1,1),(340057,9,337937825830298983,1,1,1),(340063,9,687016692069104017,1,1,2),(340073,9,182144538490024055,1,2,36),(340079,9,367200386146888097,1,1,2),(340127,9,250672406905656785,1,2,65),(340129,9,104795528403884911,1,2,65),(340169,9,213051560031320279,1,2,35),(340183,9,75988870420606153,1,2,66),(340237,9,281523792630493771,1,2,34),(340267,9,44097026790735085,1,2,65),(340283,9,468673015036615037,1,1,1),(340297,9,559230063032973655,1,1,5),(340337,9,623305992740374079,1,1,1),(340339,9,180986055632255029,1,1,1),(340387,9,302772126907479781,1,1,2),(340393,9,657141885096401335,1,1,3),(340409,9,590478882597362375,1,1,1),(340429,9,460124161359364363,1,1,1),(340447,9,260964302839151377,1,1,1),(340477,9,75961554646243771,1,2,97),(340519,9,230277152437161241,1,1,2),(340559,9,613355447817905537,1,1,1),(340573,9,625044868243965211,1,1,2),(340577,9,255615545387725103,1,1,6),(340583,9,614618024237465945,1,1,3),(340619,9,528868242832313165,1,1,1),(340633,9,664347733819164583,1,1,1),(340643,9,58971910417344485,1,2,65),(340657,9,191348279063698303,1,2,35),(340687,9,424845577900368385,1,1,3),(340693,9,348281374477784851,1,1,1),(340709,9,409122709670956451,1,1,1),(340723,9,194379495368914357,1,1,2),(340757,9,429383859251993939,1,1,2),(340777,9,163282179126577975,1,2,65),(340787,9,111785785684996085,1,2,35),(340793,9,704772186446097479,1,1,1),(340819,9,519297234604999957,1,1,2),(340849,9,102694198057363519,1,1,3),(340877,9,723757873168146635,1,1,1),(340889,9,45114301005170855,1,2,33),(340897,9,33713131229687407,1,2,34),(340903,9,679645799505401497,1,1,2),(340909,9,323155967207448043,1,1,1),(340913,9,281880880668961919,1,1,1),(340927,9,648683953200984817,1,1,1),(340933,9,346921295166013315,1,1,3),(340937,9,633701666132011991,1,1,1),(340939,9,488247401521981069,1,1,1),(340979,9,323563739305663157,1,1,2)]
def pmLateBlock314957_32 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(341017,9,655633437307189543,1,1,1),(341057,9,114913660108226831,1,2,33),(341059,9,72564201991657093,1,2,65),(341063,9,422754876507426617,1,1,1),(341087,9,14348380003974545,1,2,35),(341123,9,326872761097961669,1,1,2),(341179,9,168591688944104701,1,1,2),(341203,9,512507990703624853,1,1,2),(341219,9,235823521048815653,1,1,2),(341227,9,13706802365854381,1,2,97),(341233,9,362610388717846975,1,1,3),(341269,9,434994662083233619,1,1,3),(341273,9,217127962784238119,1,1,1),(341287,9,405943266194522137,1,1,2),(341303,9,275074636939059497,1,1,1),(341323,9,254066441085358093,1,1,2),(341333,9,428465714471191955,1,1,1),(341339,9,108980038605353117,1,1,2),(341347,9,609752241949883557,1,1,1),(341357,9,329610416595346859,1,1,2),(341423,9,487026227245108961,1,1,1),(341443,9,154772715836564485,1,1,7),(341459,9,313193390721909653,1,1,1),(341477,9,598638839225190563,1,1,1),(341507,9,62119978169752133,1,2,33),(341543,9,25255952789840153,1,2,34),(341557,9,178889989793477491,1,1,1),(341569,9,192531659382956815,1,1,2),(341597,9,535740014863649051,1,1,1),(341603,9,272923426711607717,1,1,1),(341617,9,158447750301670207,1,1,2),(341623,9,407907830563955305,1,1,1),(341647,9,522389863069110721,1,1,2),(341687,9,195504871562016425,1,1,1),(341729,9,477481858902175151,1,1,1),(341743,9,454518760942744609,1,1,2),(341749,9,660116793243395635,1,1,1),(341773,9,355823954141728843,1,1,1),(341777,9,612055375771011551,1,1,2),(341813,9,279971566765696115,1,1,1),(341827,9,177338085373694341,1,1,1),(341863,9,566724822510499417,1,1,1),(341879,9,728794386359251817,1,1,1),(341927,9,454538729028228761,1,1,2),(341947,9,195151751919428605,1,1,4),(341953,9,619433012713843855,1,1,4),(341959,9,426557175342318265,1,1,1),(341963,9,727834596800907917,1,1,2),(341983,9,357815761950567697,1,1,1)]
def pmLateBlock314957_33 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(342037,9,649139834945458771,1,1,2),(342047,9,318309725141801297,1,1,1),(342059,9,426299557878279149,1,1,1),(342073,9,679820538623549767,1,1,1),(342107,9,249185406123305885,1,1,7),(342143,9,722611131912188849,1,0,0),(342179,9,407258614824951269,1,1,1),(342187,9,185489918242458733,1,1,4),(342197,9,524105179817261555,1,1,1),(342233,9,56007331435851239,1,1,2),(342239,9,317613540620226065,1,1,2),(342257,9,189871955823519167,1,1,1),(342283,9,127664040501558733,1,1,2),(342299,9,698001088460864093,1,1,1),(342319,9,607311796852336225,1,1,2),(342337,9,228651513146160655,1,1,3),(342347,9,520439998698883085,1,1,3),(342359,9,640025994674476361,1,1,2),(342373,9,448742901400051747,1,1,2),(342379,9,175135184301550381,1,1,2),(342389,9,435399486309854387,1,1,1),(342449,9,185783987072701055,1,1,1),(342467,9,697226134722385925,1,1,1),(342527,9,649659683856943409,1,1,1),(342569,9,684014365020373559,1,0,0),(342593,9,528076491394148111,1,1,2),(342599,9,315426717486103865,1,1,1),(342607,9,461913761225527681,1,1,1),(342647,9,45453698301493865,1,1,3),(342653,9,468466578337254971,1,1,1),(342659,9,3490340551617221,1,1,1),(342673,9,146123721053037919,1,1,2),(342697,9,551040644041896631,1,1,2),(342733,9,1514583498418699,1,1,1),(342757,9,260361435592009123,1,1,1),(342799,9,113703698944014913,1,1,2),(342803,9,632709780232996565,1,0,0),(342863,8,611353036680515201,1,1,1),(342869,8,13156148636758931,1,2,33),(342899,8,353900023965037109,1,1,4),(342929,8,127640752834451039,1,2,65),(342949,8,503062222220456035,1,1,1),(342989,8,308767509495362315,1,1,1)]
def pmLateBlock314957_34 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(343019,8,6797456594315693,1,2,34),(343037,8,654522133713603515,1,1,1),(343073,8,76460654757195503,1,1,2),(343087,8,704247837445956961,1,1,2),(343153,8,524687864266850623,1,1,2),(343163,8,530171783566056125,1,1,1),(343177,8,354349114815581335,1,1,9),(343193,8,195614011777630631,1,1,1),(343199,8,634328922606621137,1,1,1),(343219,8,404696304879971701,1,1,2),(343237,8,545402905260480643,1,1,1),(343243,8,417998911999944589,1,1,2),(343289,8,355277507294361095,1,1,1),(343303,8,634963234351818745,1,1,6),(343307,8,494614591664391629,1,1,1),(343313,8,474969436720566239,1,1,1),(343327,8,402521463209846353,1,1,3),(343333,8,414033028880131555,1,1,1),(343373,8,384901914586046603,1,1,1),(343423,8,321989210877721777,1,1,2),(343433,8,439634048046738839,1,1,1),(343489,8,545329298124903055,1,1,2),(343517,8,432802790502638747,1,1,2),(343529,8,54519345165536759,1,2,33),(343543,8,720154200138038761,1,1,2),(343559,8,360119888754139385,1,1,1),(343579,8,391138827754514269,1,1,1),(343627,8,730029930790136077,1,1,1),(343639,8,278904895957731913,1,1,1),(343649,8,625515300382260527,1,1,1),(343667,8,217406635611008309,1,1,1),(343709,8,171538786500315995,1,1,2),(343727,8,673913410103251937,1,1,1),(343769,8,126212473375232999,1,1,3),(343787,8,50797330711634093,1,1,3),(343817,8,394805122722205463,1,1,3),(343823,8,204854041246517825,1,1,3),(343829,8,77644878170544467,1,1,1),(343913,8,481152788856622967,1,1,1),(343933,8,674176683235728187,1,1,2),(343943,8,46637231950408313,1,1,1),(343963,8,412982580325652701,1,1,2),(343997,8,483670565044084091,1,1,2)]
def pmLateBlock314957_35 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(344017,8,466951669404806815,1,1,1),(344039,8,634730400094374617,1,1,1),(344053,8,646828980181956403,1,1,2),(344083,8,89648394365490133,1,1,1),(344117,8,703635271746801011,1,1,1),(344153,8,455448709272941927,1,1,2),(344167,8,172579349812475737,1,1,2),(344173,8,33359053290354859,1,1,1),(344189,8,518064998945535035,1,1,2),(344207,8,731225759531356097,1,0,0),(344209,8,513934718793821023,1,1,2),(344213,8,674593177989211859,1,1,1),(344237,8,289914849184391915,1,1,1),(344243,8,506472490752213365,1,1,1),(344257,8,476715568934856079,1,1,1),(344263,8,60976604012252089,1,1,1),(344269,8,74369005556099083,1,1,2),(344273,8,466395754043080607,1,1,1),(344293,8,111753451045387171,1,1,2),(344327,8,410404238512287737,1,1,2),(344347,8,481285257380634205,1,1,4),(344353,8,136110024232559599,1,1,2),(344363,8,277740753449305325,1,1,1),(344417,8,145612009343520815,1,1,1),(344423,8,245637506356946009,1,1,2),(344453,8,688202787871754051,1,0,0),(344479,8,193159035909277393,1,1,2),(344483,8,662094576955557605,1,0,0),(344497,8,390064728781724287,1,1,2),(344543,8,219639194097338129,1,1,2),(344567,8,621591539423848937,1,1,2),(344587,8,627849188438475469,1,0,0),(344599,8,176669284371083785,1,1,2),(344629,8,274499149392744307,1,1,2),(344683,8,125605651583417389,1,1,1),(344719,8,184653307595700673,1,1,1),(344749,8,389612575321826539,1,1,3),(344753,8,102761371405626239,1,1,1),(344759,8,682384765753162409,1,1,1),(344797,8,366048593170991515,1,1,4),(344819,8,74111879362649525,1,1,1),(344843,8,101936510326108109,1,1,2),(344857,8,676061636299724839,1,0,0),(344873,8,48164230448306999,1,1,1),(344887,8,655986361252497193,1,0,0),(344893,8,234803943437960443,1,1,1),(344909,8,324015994319314571,1,1,2),(344917,8,92509482471400339,1,1,2),(344957,8,432855654909398843,1,1,3),(344959,8,217899285306341041,1,1,1),(344963,8,677167092237696965,1,0,0),(344969,8,639209417268257687,1,1,1),(344987,8,561718563849627869,1,1,1)]
def pmLateBlock314957_36 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(345019,8,624184846114094077,1,1,2),(345047,8,658823340952725449,1,0,0),(345067,8,490601307670509997,1,1,2),(345089,8,59593111031223503,1,1,1),(345109,8,697591466779543123,1,0,0),(345133,8,720528647485336171,1,0,0),(345139,8,193013953538850037,1,1,2),(345193,8,650476104104416375,1,1,5),(345229,8,498112010341876171,1,1,2),(345259,8,727669307599503469,1,0,0),(345263,8,219480896390026721,1,1,1),(345307,8,233319914880868381,1,1,1),(345329,8,21435588375499199,1,1,1),(345379,8,480739438362114661,1,1,1),(345413,8,409544396047959299,1,1,1),(345463,8,312864602392830313,1,1,2),(345473,8,509235048508366415,1,1,3),(345487,8,315814585411418305,1,1,5),(345517,8,20384958646147051,1,1,2),(345533,8,245182581873472379,1,1,1),(345547,8,30980062489719949,1,1,2),(345599,8,359156049908690225,1,1,2),(345607,8,403819346555834617,1,1,2),(345637,8,182503078165700323,1,1,3),(345643,8,545041741334836717,1,1,2),(345659,8,309357405933089405,1,1,1),(345673,8,362081592694885975,1,1,1),(345679,8,122404275729841537,1,1,2),(345707,8,35604331751309357,1,1,2),(345727,8,558847772956327345,1,0,0),(345733,8,382161910432422979,1,1,1),(345739,8,450561478206563149,1,1,5),(345749,8,482083672065172691,1,1,1),(345757,8,124878779278738267,1,1,2),(345769,8,347439672268689079,1,1,1),(345817,8,404929429157977063,1,1,1),(345823,8,393340835872769041,1,1,2),(345853,8,458650893233456827,1,1,1),(345869,8,225123094224042059,1,1,3),(345887,8,707753505123283025,1,0,0),(345889,8,220977714019453423,1,1,2),(345907,8,474944214502499317,1,1,2),(345923,8,701568970854377861,1,0,0),(345937,8,694233373628542495,1,0,0),(345953,8,728994309916374575,1,0,0),(345979,8,504894329364191677,1,1,1)]
def pmLateBlock314957_37 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(346013,8,34053113983421531,1,1,1),(346043,8,126160674435780605,1,1,3),(346079,8,176629259952555281,1,1,1),(346097,8,467327984213345471,1,1,1),(346117,8,437420136063498691,1,1,1),(346133,8,378562927614098003,1,1,1),(346139,8,624387998429815133,1,0,0),(346147,8,505655744428743013,1,1,6),(346169,8,299109519442964807,1,1,2),(346187,8,335491681435485965,1,1,1),(346217,8,630431735652120695,1,0,0),(346223,8,468827388777399713,1,1,1),(346259,8,403413621307672661,1,1,2),(346303,8,667470237326629873,1,0,0),(346309,8,380495475385392259,1,1,3),(346337,8,564694980085637039,1,0,0),(346349,8,278497450885162283,1,1,2),(346369,8,28895833241192911,1,1,1),(346373,8,155544455898286787,1,1,1),(346393,8,272499328629571111,1,1,2),(346397,8,133176989635772891,1,1,1),(346399,8,671241037221697105,1,0,0),(346429,8,480086995079947003,1,1,2),(346433,8,196827508072498703,1,1,1),(346439,8,80005591618414649,1,1,1),(346447,8,470142942894248065,1,1,3),(346453,8,284515459308669331,1,1,2),(346547,8,510516707867182709,1,1,2),(346553,8,652939277605733063,1,0,0),(346559,8,568299675892212977,1,0,0),(346589,8,279332538533793947,1,1,1),(346607,8,481995339410653985,1,1,1),(346639,7,699643912430086465,1,0,0),(346649,7,465555427417632551,1,1,1),(346657,7,128478599142087919,1,1,2),(346667,7,250311334138575341,1,1,2),(346699,7,199750890480801037,1,1,2),(346763,7,282127462204779341,1,1,2),(346793,7,113398317163205303,1,1,2),(346849,7,204860792613306799,1,1,3),(346867,7,6189383176420789,1,1,2),(346873,7,478070940126852103,1,1,1),(346877,7,656129085853799099,1,1,1),(346903,7,725109554184092425,1,0,0),(346933,7,507218704257982579,1,1,1),(346939,7,68586336352729981,1,1,1),(346943,7,474724939921393265,1,1,4)]
def pmLateBlock314957_38 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(347003,7,496191223851846077,1,1,2),(347057,7,571456506744202367,1,1,1),(347059,7,61766110821455989,1,1,3),(347063,7,567954879087742889,1,1,1),(347069,7,614177075905792379,1,1,1),(347099,7,634635805534341917,1,1,2),(347129,7,213334710285874439,1,1,1),(347143,7,541630389017057017,1,1,1),(347167,7,376867934857399633,1,1,3),(347177,7,20540711570338871,1,1,2),(347183,7,729659687031106913,1,0,0),(347197,7,688417577932469755,1,0,0),(347227,7,569999637434054557,1,1,2),(347233,7,692738931399650095,1,0,0),(347239,7,415270045887955801,1,1,1),(347287,7,228716310697250953,1,1,1),(347297,7,179751788335527791,1,1,2),(347317,7,532228103460124147,1,1,2),(347329,7,11182518948721039,1,1,3),(347359,7,452743364830922257,1,1,2),(347437,7,78987715357596523,1,1,8),(347443,7,93947862233399797,1,1,1),(347489,7,717932313978559535,1,0,0),(347513,7,246697140832097927,1,1,2),(347519,7,271723694909312177,1,1,2),(347533,7,248654304696828619,1,1,2),(347539,7,19125891028042069,1,1,1),(347563,7,444503890546623853,1,1,1),(347587,7,438234816530250757,1,1,1),(347609,7,709829336704512743,1,0,0),(347629,7,269307904118088235,1,1,2),(347707,7,513247889542109821,1,1,2),(347717,7,424794230614294019,1,1,2),(347729,7,458296611402089759,1,1,1),(347759,7,247960624180138913,1,1,1),(347773,7,272818819533386299,1,1,2),(347779,7,307859547899262661,1,1,2),(347813,7,6121570408977251,1,1,1),(347849,7,387210549249210071,1,1,2),(347899,7,440977921343280445,1,1,2),(347933,7,582311286792382427,1,0,0),(347959,7,471655287364595497,1,1,2),(347969,7,486084516002130959,1,1,1),(347983,7,376103620950152833,1,1,2),(347987,7,268804015361671445,1,1,4),(347989,7,414057689884682131,1,1,1),(347993,7,556238035028792423,1,0,0)]
def pmLateBlock314957_39 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(348017,7,177861105137804351,1,1,1),(348043,7,107651122639686733,1,1,2),(348053,7,357689900615783891,1,1,2),(348077,7,244538966423101931,1,1,2),(348149,7,205391742846332723,1,1,1),(348163,7,562087160767989829,1,0,0),(348217,7,213550141806573895,1,1,3),(348239,7,268119737818205057,1,1,1),(348247,7,365928159805246537,1,1,2),(348253,7,354351548884701979,1,1,2),(348259,7,294411811917968293,1,1,1),(348269,7,635300577871665323,1,0,0),(348287,7,472845776454027185,1,1,1),(348323,7,431580666169568741,1,1,1),(348353,7,321365066853856655,1,1,6),(348367,7,633899422481525761,1,0,0),(348389,7,62586747367236515,1,1,1),(348407,7,356661623896873193,1,1,1),(348437,7,527226354199954259,1,0,0),(348443,7,246846158043015773,1,1,1),(348457,7,316571993195743543,1,1,3),(348463,7,136220127886960225,1,1,1),(348487,7,645250618163737657,1,0,0),(348527,7,242460164686487201,1,1,1),(348547,7,56527081830756805,1,1,1),(348553,7,485103772575703447,1,1,1),(348563,7,125559248707547477,1,1,1),(348583,7,123783407397253273,1,1,1),(348617,7,284878069117786583,1,1,1),(348637,7,367938855348211867,1,1,1),(348709,7,312749283787236067,1,1,2),(348739,7,211189514402823301,1,1,1),(348757,7,391877484896578195,1,1,3),(348779,7,649235631755912237,1,0,0),(348827,7,184158122869110749,1,1,1),(348833,7,28398271903243631,1,1,2),(348883,7,438960789862707349,1,1,2),(348889,7,56196140176603111,1,1,1),(348917,7,3423778276903475,1,1,1),(348919,7,197902079924792041,1,1,2),(348949,7,342254485108200787,1,1,2),(348989,7,217917203875814651,1,1,1)]
def pmLateBlock314957_40 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(349039,7,53971389910117537,1,1,1),(349043,7,342693399743577653,1,1,2),(349079,7,517958828754832265,1,0,0),(349093,7,384839638549964899,1,1,2),(349099,7,700616821053134701,1,0,0),(349109,7,295706035090685171,1,1,1),(349177,7,189627584910777607,1,1,1),(349183,7,268390180818220849,1,1,2),(349187,7,358792728795561029,1,1,2),(349199,7,737834115897388865,1,0,0),(349303,7,81504843495543913,1,1,2),(349313,7,723388036350213455,1,0,0),(349337,7,371595605412202919,1,1,1),(349369,7,263296219728285127,1,1,2),(349373,7,579933867960699515,1,0,0),(349379,7,567983810931733253,1,0,0),(349387,7,464940635725481869,1,0,0),(349397,7,75897563349737747,1,1,1),(349403,7,383470956426971165,1,1,1),(349409,7,555499163574840239,1,0,0),(349423,7,540712897083936289,1,0,0),(349477,7,246780313333095907,1,1,2),(349493,7,588132118853311091,1,0,0),(349499,7,437553682159115645,1,1,2),(349507,7,718154651641059205,1,0,0),(349519,7,649719056729193601,1,0,0),(349529,7,691347012646984295,1,0,0),(349579,7,481847756469335629,1,0,0),(349589,7,36504595897809875,1,1,1),(349603,7,454045426144314085,1,0,0),(349663,7,125827100732620561,1,1,2),(349667,7,709536273668699429,1,0,0),(349697,7,152949916470150863,1,1,1),(349709,7,68040102193114955,1,1,1),(349717,7,474809676080771155,1,1,1),(349729,7,324744582678997231,1,1,2),(349753,7,118266136979595079,1,1,2),(349759,7,353732268839437681,1,1,1),(349787,7,185806737787125149,1,1,1),(349793,7,410311342529549615,1,0,0),(349813,7,585345349945754035,1,0,0),(349829,7,533365782578271299,1,0,0),(349837,7,227730785739623371,1,1,2),(349849,7,278345079108012967,1,1,1),(349907,7,249958962273586325,1,1,1),(349913,7,19396271389461479,1,1,2),(349919,7,41964355000215569,1,1,1),(349927,7,559517582525527513,1,0,0),(349933,7,61650703119821611,1,1,1),(349939,7,36918523086869941,1,1,1),(349949,7,160178116249626299,1,1,1),(349963,7,276626211534730189,1,1,2),(349967,7,286332283622773313,1,1,1)]
def pmLateBlock314957_41 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(350003,7,528922980010731509,1,0,0),(350033,7,143963589848923679,1,1,1),(350039,7,33803155004229449,1,1,1),(350087,7,597814660733828729,1,0,0),(350089,7,42675702153090967,1,1,2),(350093,7,67807185737770187,1,1,1),(350107,7,187868672724660445,1,1,3),(350137,7,275821888590717127,1,1,1),(350159,7,72237083972092673,1,1,2),(350179,7,318511737981128485,1,1,2),(350213,7,285155989672659395,1,1,1),(350219,7,116478789416565965,1,1,1),(350237,7,317279722389813467,1,1,1),(350249,7,496152687022366775,1,0,0),(350257,7,605772115953744127,1,0,0),(350293,7,709788110066182291,1,0,0),(350347,7,408425296223571277,1,0,0),(350377,7,551316229505511607,1,0,0),(350423,7,256360621877789897,1,1,2),(350429,7,566281627183071131,1,0,0),(350437,7,417884909389978531,1,0,0),(350443,7,80303695998121645,1,1,1),(350447,7,255255146536237601,1,1,2),(350453,7,513374538675925043,1,0,0),(350459,7,49357650158609213,1,1,1),(350503,7,712613948737953817,1,0,0),(350549,7,680284654460778899,1,0,0),(350563,7,434778166951930021,1,1,2),(350587,7,492046598427032509,1,0,0),(350593,7,364858505575592527,1,0,0),(350629,7,29607067894210147,1,1,1),(350657,7,314601257785585295,1,1,1),(350663,7,404538323156121785,1,0,0),(350677,7,713455784776859155,1,0,0),(350699,7,365896675108805549,1,0,0),(350719,7,469003747679510833,1,0,0),(350737,7,310187906238766303,1,1,7),(350747,7,314789646611158877,1,1,1),(350767,7,383965586178211681,1,0,0),(350783,7,50823879102230897,1,1,2),(350789,7,502141752866685443,1,0,0),(350803,7,688837113173595157,1,0,0),(350809,7,107209681146376039,1,1,1),(350843,7,674730058899578045,1,0,0),(350887,7,374473564549199257,1,0,0),(350899,7,40808224032419701,1,1,2),(350947,7,611504787070450213,1,0,0),(350963,7,159051235077455285,1,1,1),(350989,7,633953466680704075,1,0,0)]
def pmLateBlock314957_42 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(351047,7,634166482300284473,1,0,0),(351053,7,276727559551364747,1,1,1),(351059,7,63108796417727765,1,1,1),(351077,7,568018255777276451,1,0,0),(351097,7,626136876679914631,1,0,0),(351133,7,713318981625317467,1,0,0),(351157,7,219723123574967539,1,1,1),(351179,7,475602688765972109,1,0,0),(351217,7,706756915796007103,1,0,0),(351223,7,118858505127106537,1,1,2),(351229,7,529883953710349243,1,0,0),(351257,7,531045854811492647,1,0,0),(351259,7,29479736812671325,1,1,2),(351269,7,414892483584648419,1,0,0),(351287,7,703441615271709737,1,0,0),(351293,7,464550059929189883,1,0,0),(351343,6,128366372077312417,1,1,1),(351347,6,1496503567857461,1,1,1),(351383,6,252249233761698953,1,1,1),(351397,6,226311659939279203,1,1,1),(351413,6,647654675901126131,1,0,0),(351437,6,655648526211750923,1,0,0),(351469,6,256502313691455787,1,1,2),(351479,6,659671906579347689,1,0,0),(351497,6,405080108917406999,1,1,1),(351503,6,86218680225484865,1,1,1),(351517,6,262307049685122523,1,1,3),(351529,6,538192844796536119,1,0,0),(351563,6,429507543997960205,1,1,1),(351587,6,276061990312804517,1,1,2),(351599,6,414264299604601505,1,0,0),(351643,6,99073372778994397,1,1,2),(351707,6,297763691789570333,1,1,3),(351727,6,178904032875146017,1,1,2),(351733,6,212457937428858163,1,1,2),(351749,6,295132522390130627,1,1,1),(351763,6,192322592954754517,1,1,1),(351773,6,454560802632761051,1,1,1),(351803,6,357057634966737533,1,1,1),(351829,6,712798001373793939,1,0,0),(351847,6,449904575046378841,1,1,2),(351859,6,166939389604597045,1,1,2),(351887,6,39075118455865793,1,1,1),(351913,6,4103960758658743,1,1,1),(351929,6,293912914397984711,1,1,2),(351959,6,409985782501657289,1,0,0)]
def pmLateBlock314957_43 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(352007,6,222076267955937785,1,1,1),(352043,6,451167656472106733,1,0,0),(352049,6,332305886198353919,1,1,1),(352057,6,496873280580491335,1,0,0),(352069,6,482623007791075075,1,0,0),(352097,6,576832838723882543,1,0,0),(352109,6,596146880700899243,1,0,0),(352123,6,561579129906708925,1,0,0),(352133,6,689449397497918787,1,0,0),(352193,6,692494013966521487,1,0,0),(352217,6,634509369769198823,1,0,0),(352229,6,258061969471945379,1,1,1),(352237,6,337134328015948843,1,1,1),(352249,6,353732216066681095,1,1,1),(352267,6,193017863763867853,1,1,3),(352273,6,49997934012572383,1,1,1),(352309,6,648254904084780403,1,0,0),(352327,6,205107389424223033,1,1,3),(352333,6,553929673320899467,1,0,0),(352349,6,403197626072306459,1,0,0),(352357,6,387084210889002787,1,1,2),(352369,6,581126682656326975,1,0,0),(352399,6,563411017662859201,1,0,0),(352403,6,691883262425844821,1,0,0),(352459,6,305670434076216205,1,1,1),(352483,6,542789452882437157,1,0,0),(352489,6,27609309506801911,1,1,2),(352523,6,593996279880330701,1,0,0),(352543,6,570425293009781329,1,0,0),(352579,6,198791636954779525,1,1,2),(352589,6,370522678601958539,1,1,1),(352607,6,711693912673891985,1,0,0),(352637,6,525481078637315387,1,0,0),(352739,6,331791576899939621,1,1,1),(352753,6,555473374719336127,1,0,0),(352757,6,366581415460913459,1,1,1),(352813,6,319754565275519083,1,1,2),(352817,6,561612894416364287,1,0,0),(352819,6,486932809963315957,1,0,0),(352837,6,521401534287559171,1,0,0),(352853,6,460191771683906195,1,0,0),(352867,6,497391966770510245,1,0,0),(352883,6,299224297080569141,1,1,1),(352909,6,471150035369686987,1,0,0),(352939,6,545126232945769069,1,0,0),(352949,6,674920118615657459,1,0,0),(352973,6,590547537857020427,1,0,0)]
def pmLateBlock314957_44 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(353047,6,502098200644751113,1,0,0),(353057,6,83610598927115759,1,1,1),(353069,6,102839375240198507,1,1,2),(353099,6,624367219212262925,1,0,0),(353117,6,184875361861727771,1,1,2),(353147,6,168191383624496573,1,1,1),(353149,6,571580813410412347,1,0,0),(353173,6,312287696874623443,1,1,1),(353237,6,10532100961398803,1,1,1),(353293,6,552258912066899275,1,0,0),(353317,6,105514613184724195,1,1,1),(353329,6,409729903839167743,1,0,0),(353359,6,99965131821661057,1,1,2),(353429,6,59351289690872531,1,1,2),(353443,6,594197029541286373,1,0,0),(353453,6,420476969248112363,1,0,0),(353489,6,619976019515409311,1,0,0),(353527,6,219213840779973865,1,1,5),(353567,6,376383743956749905,1,0,0),(353603,6,201694854151804805,1,1,4),(353629,6,358494818545807387,1,1,2),(353653,6,48260013355901107,1,1,2),(353657,6,677228383917149831,1,0,0),(353677,6,201399274952497867,1,1,1),(353687,6,384248459851154825,1,0,0),(353699,6,590291249948187365,1,0,0),(353737,6,728597747863100887,1,0,0),(353747,6,307582128898505621,1,1,1),(353777,6,371209037098345151,1,1,1),(353783,6,557595385585581545,1,0,0),(353797,6,642812570811754435,1,0,0),(353807,6,28882848458052929,1,1,2),(353813,6,542894836685776979,1,0,0),(353819,6,132095546516459357,1,1,1),(353833,6,131695240836017719,1,1,2),(353867,6,392122428448220429,1,0,0),(353897,6,724304355791058551,1,0,0),(353917,6,391168056664234555,1,0,0),(353929,6,96181247860201111,1,1,2),(353939,6,537136186410104405,1,0,0)]
def pmLateBlock314957_45 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(354007,6,543361915338294985,1,0,0),(354023,6,437177726604921305,1,0,0),(354037,6,383121907984231987,1,0,0),(354043,6,361332436765236541,1,0,0),(354073,6,453353528718797863,1,0,0),(354097,6,133065338917345279,1,1,1),(354139,6,454440391971648157,1,0,0),(354143,6,117003012503114897,1,1,1),(354149,6,82195490959578659,1,1,3),(354163,6,3580969855322677,1,1,1),(354169,6,221556804105564295,1,1,1),(354209,6,705190600911839855,1,0,0),(354247,6,334242557663115961,1,0,0),(354253,6,283559043561750283,1,1,2),(354259,6,532609203121331605,1,0,0),(354307,6,519758191499103301,1,0,0),(354317,6,73262532955052363,1,1,1),(354323,6,158732524272214997,1,1,1),(354329,6,321943318157212967,1,0,0),(354337,6,1469997811636975,1,1,1),(354353,6,257898361493891327,1,1,1),(354373,6,616137105254668291,1,0,0),(354377,6,264532208105160791,1,0,0),(354443,6,244266012612009293,1,1,1),(354463,6,503559682654987729,1,0,0),(354469,6,151686667944760675,1,1,1),(354479,6,509527728517436897,1,0,0),(354533,6,52839098746514339,1,1,2),(354539,6,18134038191616685,1,1,2),(354553,6,706070277444665863,1,0,0),(354587,6,206153453993927261,1,1,1),(354619,6,149816943469217149,1,1,1),(354643,6,702466226699469589,1,0,0),(354647,6,285394564184770889,1,0,0),(354667,6,631803411751942957,1,0,0),(354689,6,460162218219930191,1,0,0),(354703,6,694491355839974593,1,0,0),(354727,6,624863139188798617,1,0,0),(354737,6,388201254904586879,1,0,0),(354743,6,659653686855650729,1,0,0),(354763,6,466345259237269645,1,0,0),(354779,6,210526110341639453,1,1,1),(354799,6,123283140006511393,1,1,1),(354829,6,134342490217597771,1,1,2),(354833,6,153664167843613919,1,1,1),(354839,6,421730004512864777,1,0,0),(354847,6,439968482251329361,1,0,0),(354869,6,658967078596087667,1,0,0),(354877,6,415046965693240315,1,0,0),(354883,6,617922482778267781,1,0,0),(354953,6,81991187977263767,1,1,1),(354973,6,226335607467181915,1,1,3),(354983,6,738659881276097945,1,0,0),(354997,6,329281993015251955,1,0,0)]
def pmLateBlock314957_46 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(355007,6,45482255457774065,1,1,1),(355009,6,204248376605749135,1,1,1),(355037,6,343766075177001371,1,0,0),(355039,6,271428477789974545,1,0,0),(355049,6,146116559645555447,1,1,2),(355057,6,597742161603041215,1,0,0),(355063,6,473623363443333865,1,0,0),(355073,6,113128777267743695,1,1,3),(355087,6,605907359474058817,1,0,0),(355093,6,567018338543224147,1,0,0),(355099,6,108787266953122909,1,1,3),(355109,6,482098299575354339,1,0,0),(355193,6,665488672655541383,1,0,0),(355297,6,339474203578520239,1,0,0),(355339,6,479247075656506573,1,0,0),(355343,6,152457844298278721,1,1,1),(355379,6,558866892856138997,1,0,0),(355417,6,605942020274438503,1,0,0),(355427,6,16097952183149477,1,1,2),(355457,6,232189096825034063,1,0,0),(355463,6,721447009429173113,1,0,0),(355483,6,27945518040688093,1,1,2),(355499,6,178960672591049837,1,1,1),(355507,6,578059527507662197,1,0,0),(355513,6,195108711505188295,1,1,3),(355519,6,85179817013398513,1,1,2),(355529,6,632971495444276439,1,0,0),(355549,6,193210424513866651,1,1,1),(355609,6,57103467241681447,1,1,1),(355633,6,718157767298276863,1,0,0),(355669,6,469709107199284627,1,0,0),(355679,6,285258223903186577,1,0,0),(355697,6,688544742019990079,1,0,0),(355717,6,493553077841019715,1,0,0),(355723,6,161059599795315277,1,1,2),(355753,6,547978328143635895,1,0,0),(355763,6,383456882735604341,1,0,0),(355777,6,320170415610151567,1,0,0),(355799,6,584454403070055881,1,0,0),(355819,6,669697655326079917,1,0,0),(355847,6,672201836525966585,1,0,0),(355913,6,569497576488466007,1,0,0),(355933,6,425039105008662811,1,0,0),(355939,6,68653866531431845,1,1,2),(355967,6,50724335693117873,1,1,3),(355969,6,725735155657602895,1,0,0)]
def pmLateBlock314957_47 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(356023,6,728496149446467241,1,0,0),(356039,6,2359735869698489,1,1,1),(356093,6,22368908610913979,1,1,2),(356113,6,225662398944567775,1,0,0),(356123,6,45659426057517149,1,1,2),(356129,6,694359667662565871,1,0,0),(356137,6,195556297040103223,1,0,0),(356143,6,37781377871824993,1,1,1),(356173,6,303024977645572747,1,0,0),(356197,6,549195391677466147,1,0,0),(356219,6,155884994882879933,1,1,1),(356243,6,300689694184957781,1,0,0),(356263,6,97190008048437913,1,1,2),(356299,6,50079858792756877,1,1,2),(356327,6,662353497745707737,1,0,0),(356333,6,417534776293350443,1,0,0),(356387,6,124931905799589221,1,1,2),(356443,6,348992430937154461,1,0,0),(356449,6,106167108912009007,1,1,2),(356453,6,24720083227875107,1,1,1),(356467,6,74830794714196789,1,1,2),(356479,6,35557307654561713,1,1,2),(356509,6,405273003167470939,1,0,0),(356549,6,72076723574344835,1,1,2),(356563,6,90138484845493909,1,1,1),(356579,6,482545781868666917,1,0,0),(356647,6,511923732427133977,1,0,0),(356663,6,575573783430091049,1,0,0),(356737,6,693409749748910671,1,0,0),(356803,6,152709215200729093,1,0,0),(356869,6,428524875228609475,1,0,0),(356887,6,735493537551040009,1,0,0),(356893,6,33955841096401627,1,1,2),(356927,6,464565486297307505,1,0,0),(356929,6,98354272361357071,1,1,1),(356933,6,389515397498087939,1,0,0),(356947,6,58235719050262549,1,1,2),(356969,6,40676441929069175,1,1,1),(356989,6,315855095893909051,1,0,0),(356999,6,651435508819037561,1,0,0)]
def pmLateBlock314957_48 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(357047,6,16195790846926505,1,1,1),(357073,6,317569891084554655,1,0,0),(357079,6,596857458332233417,1,0,0),(357083,6,425486179000613405,1,0,0),(357103,6,199704311347640353,1,0,0),(357107,6,137008429942892981,1,1,2),(357109,6,519183435168813619,1,0,0),(357139,6,10488254134210261,1,1,2),(357179,6,423225466138593149,1,0,0),(357229,6,571241401504172971,1,0,0),(357263,6,458132266553699009,1,0,0),(357283,6,566332896720700645,1,0,0),(357293,6,54739705543579115,1,1,3),(357319,6,32381559525329593,1,1,2),(357349,6,143566445649888931,1,0,0),(357353,6,465011885149008887,1,0,0),(357359,6,219512278178397473,1,0,0),(357377,6,196330340843046095,1,1,4),(357389,6,448675698619245899,1,0,0),(357437,6,758708548649084411,1,0,0),(357473,5,12018244772647727,1,1,2),(357503,5,339334927288154033,1,0,0),(357509,5,675035714441468483,1,0,0),(357517,5,203476337304562123,1,1,3),(357559,5,22976108229292201,1,1,1),(357563,5,379496799452032253,1,0,0),(357583,5,303514867147680769,1,0,0),(357587,5,183097043928006293,1,1,1),(357593,5,604208314140953063,1,0,0),(357613,5,16525527962771755,1,1,4),(357619,5,485922154299384757,1,0,0),(357649,5,80722153483823071,1,1,2),(357653,5,190893191196325715,1,1,1),(357667,5,644344812824777317,1,0,0),(357677,5,320460354828989291,1,1,1),(357683,5,753794508714251765,1,0,0),(357689,5,416452501637033543,1,0,0),(357703,5,350814526551153721,1,0,0),(357727,5,494693676222224017,1,0,0),(357733,5,283754107911892003,1,1,2),(357737,5,426973971146569079,1,0,0),(357739,5,563165652584357677,1,0,0),(357767,5,649801744687218809,1,0,0),(357779,5,439056241133451605,1,0,0),(357787,5,153555527247984349,1,1,1),(357793,5,102832693358350447,1,1,2),(357809,5,317146115577187967,1,0,0),(357817,5,207131812200353479,1,1,2),(357823,5,31774341792798961,1,1,2),(357829,5,708915868560050563,1,0,0),(357839,5,113207362837398785,1,1,1),(357859,5,668965022587984165,1,0,0),(357913,5,706340557376285479,1,0,0),(357977,5,418785681410726759,1,0,0),(357983,5,340772121375125393,1,0,0),(357989,5,81626908757925155,1,1,1),(357997,5,230848542927869611,1,0,0)]
def pmLateBlock314957_49 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(358069,5,181805985096464371,1,1,2),(358073,5,645525013964988359,1,0,0),(358103,5,710138196006550217,1,0,0),(358109,5,152259855983412635,1,1,2),(358153,5,393682639861942039,1,0,0),(358157,5,449959454852642891,1,0,0),(358159,5,514957388163816001,1,0,0),(358213,5,596050275698216707,1,0,0),(358223,5,524006242999422593,1,0,0),(358229,5,485809032302419859,1,0,0),(358243,5,540611142580257445,1,0,0),(358273,5,582018621242388559,1,0,0),(358277,5,459771369713857859,1,0,0),(358279,5,372103630343794297,1,0,0),(358297,5,181543643918044327,1,1,2),(358313,5,436259414563860407,1,0,0),(358327,5,571136986742766505,1,0,0),(358349,5,305298062569756427,1,0,0),(358417,5,629918209058314975,1,0,0),(358427,5,760797036592713053,1,0,0),(358447,5,395498009851876705,1,0,0),(358459,5,571270371303259261,1,0,0),(358483,5,143033674561643029,1,1,2),(358487,5,227490735310658633,1,1,4),(358573,5,510364318443004651,1,0,0),(358607,5,100947736464658433,1,1,5),(358613,5,473113162343574803,1,0,0),(358637,5,25258445059003691,1,1,1),(358669,5,538854218195302987,1,0,0),(358697,5,19548113276596535,1,1,1),(358703,5,173898150283499105,1,1,4),(358727,5,747285018677728313,1,0,0),(358733,5,362754652760605835,1,0,0),(358747,5,726425978195484829,1,0,0),(358769,5,451991758279413311,1,0,0),(358783,5,521763433980021937,1,0,0),(358829,5,383551466340494315,1,0,0),(358847,5,553744740982273265,1,0,0),(358859,5,19801785866839181,1,1,1),(358867,5,346644661465300885,1,0,0),(358879,5,704651198527180561,1,0,0),(358903,5,442035610325423593,1,0,0),(358907,5,319384996562047037,1,0,0),(358909,5,21863792075227579,1,1,1),(358973,5,535581021129376763,1,0,0),(358979,5,14528415364679813,1,1,1),(358987,5,661208758482440461,1,0,0),(358993,5,240999010618904863,1,1,1),(358999,5,588565472441449033,1,0,0)]
def pmLateBlock314957_50 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(359027,5,253179792049513781,1,0,0),(359063,5,79629433893508745,1,1,1),(359069,5,667987405360713563,1,0,0),(359137,5,22390083575411119,1,1,2),(359147,5,613108352694663341,1,0,0),(359153,5,688043032271177663,1,0,0),(359167,5,229528090856692273,1,1,4),(359207,5,118522682547907097,1,1,1),(359209,5,20416502514746167,1,1,2),(359243,5,670920809098803725,1,0,0),(359263,5,15933654188851345,1,1,4),(359267,5,581307474890210981,1,0,0),(359279,5,575812316777963681,1,0,0),(359299,5,117802643851204549,1,1,3),(359323,5,610021680808598749,1,0,0),(359327,5,729087878532894929,1,0,0),(359357,5,178362062615916923,1,1,1),(359377,5,651769516326152863,1,0,0),(359389,5,11912421863455387,1,1,2),(359407,5,342636399602719009,1,0,0),(359417,5,142870765826909447,1,1,2),(359449,5,666910358020374823,1,0,0),(359477,5,361942315093592435,1,0,0),(359483,5,342680466937298045,1,0,0),(359509,5,142729748235025555,1,1,2),(359539,5,306013853556022069,1,0,0),(359587,5,765770096993085925,1,0,0),(359599,5,657938839919035873,1,0,0),(359657,5,167862805793778935,1,1,1),(359663,5,568701983372083745,1,0,0),(359713,5,31675206230532079,1,1,2),(359719,5,184224432077266969,1,0,0),(359747,5,81777395095488389,1,1,1),(359753,5,12857518447338839,1,1,1),(359767,5,301250895875471689,1,0,0),(359783,5,696370565526647897,1,0,0),(359837,5,623643664917316187,1,0,0),(359869,5,409491650432451451,1,0,0),(359897,5,111190983956288231,1,1,2),(359929,5,519407842418415367,1,0,0),(359987,5,523623326992698101,1,0,0)]
def pmLateBlock314957_51 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(360007,5,643356692127031609,1,0,0),(360023,5,414861240874192457,1,0,0),(360037,5,265642202606458147,1,0,0),(360049,5,443375316769522495,1,0,0),(360089,5,314191633676575655,1,0,0),(360163,5,19960685527782949,1,1,2),(360167,5,446066414297266649,1,0,0),(360169,5,693438832107658999,1,0,0),(360187,5,708811616285859133,1,0,0),(360197,5,26437102179012803,1,1,1),(360223,5,24811127489308753,1,1,2),(360229,5,461048794657769443,1,0,0),(360257,5,546174050566151183,1,0,0),(360287,5,104077131410096273,1,1,1),(360289,5,221423256337837615,1,0,0),(360293,5,219887697721468451,1,0,0),(360317,5,89349119385385787,1,1,1),(360323,5,442977475924049861,1,0,0),(360337,5,430522943839672927,1,0,0),(360407,5,549804895340405705,1,0,0),(360439,5,349686098056292329,1,0,0),(360457,5,128735399721021463,1,0,0),(360497,5,46174144390504703,1,1,3),(360509,5,559976777467499003,1,0,0),(360589,5,127946107008247243,1,1,2),(360593,5,137232617380498271,1,1,1),(360637,5,469261571384155771,1,0,0),(360649,5,107292830432196823,1,1,2),(360653,5,16371531686959115,1,1,1),(360749,5,663495975338026859,1,0,0),(360769,5,574615867526282767,1,0,0),(360779,5,528571168294131725,1,0,0),(360803,5,351519785128177829,1,0,0),(360817,5,392859151855736383,1,0,0),(360827,5,417938519521821629,1,0,0),(360853,5,630871306262566867,1,0,0),(360863,5,454145940546624209,1,0,0),(360869,5,642543303149971043,1,0,0),(360947,5,333740331029248181,1,0,0),(360953,5,57310973964827399,1,1,1),(360959,5,358557033769230641,1,0,0),(360979,5,676058660809574869,1,0,0),(360989,5,545183294103411419,1,0,0)]
def pmLateBlock314957_52 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(361003,5,152361418146616813,1,1,1),(361013,5,165996863011168115,1,1,1),(361069,5,611855893107053227,1,0,0),(361093,5,318643137698328643,1,0,0),(361183,5,553559987575261201,1,0,0),(361213,5,659302453351930555,1,0,0),(361217,5,85817008571261903,1,1,5),(361219,5,711377954194128709,1,0,0),(361223,5,219747276326315513,1,0,0),(361237,5,173911651787853139,1,0,0),(361279,5,222446296499571313,1,0,0),(361337,5,479060925301603463,1,0,0),(361349,5,177769005592885571,1,0,0),(361357,5,577315880179865803,1,0,0),(361363,5,624503288055884629,1,0,0),(361373,5,532996061063213147,1,0,0),(361409,5,22441983776323727,1,1,1),(361433,5,396487015360735463,1,0,0),(361447,5,310878259751665369,1,0,0),(361463,5,51909016078563305,1,1,1),(361469,5,572947625809771451,1,0,0),(361499,5,378026562329479517,1,0,0),(361507,5,158296741551250789,1,0,0),(361549,5,153880813383092107,1,0,0),(361577,5,416975591574279287,1,0,0),(361637,5,473098361026048355,1,0,0),(361643,5,492186743687815277,1,0,0),(361679,5,575147098230697985,1,0,0),(361687,5,470595728053365961,1,0,0),(361723,5,60846427280087869,1,1,2),(361727,5,309614622291948593,1,0,0),(361763,5,459765905525614181,1,0,0),(361769,5,397300407578017079,1,0,0),(361793,5,639622720758596111,1,0,0),(361799,5,212792721487235129,1,0,0),(361807,5,734289264348117121,1,0,0),(361843,5,475669619742891061,1,0,0),(361877,5,84590299856417747,1,1,1),(361903,5,611475168099633889,1,0,0),(361909,5,756459244264169203,1,0,0),(361919,5,370078981449748721,1,0,0),(361927,5,54429091201694905,1,1,1),(361967,5,716088705628523297,1,0,0),(361973,5,564333971944367411,1,0,0),(361979,5,546257959984943165,1,0,0),(361993,5,8717778679662103,1,1,2)]
def pmLateBlock314957_53 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(362003,5,605012919461709269,1,0,0),(362053,5,645859617652125187,1,0,0),(362059,5,1005576218052877,1,1,2),(362093,5,128173764327835307,1,0,0),(362099,5,757016403475721525,1,0,0),(362107,5,629428356200366269,1,0,0),(362137,5,34487668625009575,1,1,3),(362143,5,128503176223675345,1,1,4),(362147,5,311559474661615589,1,0,0),(362177,5,433760921244666767,1,0,0),(362203,5,442509011241505309,1,0,0),(362213,5,490752514953738659,1,0,0),(362233,5,254071150130184199,1,0,0),(362303,5,242960255523119729,1,0,0),(362309,5,503896010758397699,1,0,0),(362333,5,149250621138131483,1,0,0),(362339,5,165391884434461349,1,0,0),(362347,5,559537148504270125,1,0,0),(362353,5,646738086742998079,1,0,0),(362357,5,299748893242096307,1,0,0),(362393,5,752969197471313063,1,0,0),(362407,5,713628460606853785,1,0,0),(362429,5,725156751257961851,1,0,0),(362443,5,157434187321540237,1,0,0),(362449,5,493051935746414239,1,0,0),(362459,5,662469716941290269,1,0,0),(362473,5,589246632452270071,1,0,0),(362569,5,762589525348225111,1,0,0),(362599,5,506026800451037017,1,0,0),(362633,5,674563531891222679,1,0,0),(362693,5,324613262393361539,1,0,0),(362707,5,726302386597291669,1,0,0),(362717,5,184262156882139035,1,0,0),(362723,5,612530463858128933,1,0,0),(362743,5,240790150613448937,1,0,0),(362753,5,343848423209224655,1,0,0),(362759,5,48351008033974265,1,0,0),(362863,5,312016130203097761,1,0,0),(362903,5,16659473855059337,1,1,1),(362927,5,729312939525934817,1,0,0),(362953,5,549039739475403223,1,0,0),(362969,5,167625676979248871,1,0,0),(362977,5,763213847742763183,1,0,0),(362983,5,442175492892859609,1,0,0),(362987,5,214457437653191597,1,0,0)]
def pmLateBlock314957_54 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(363017,5,607005750721903127,1,0,0),(363019,5,683353276299207373,1,0,0),(363037,5,193963182174655195,1,0,0),(363043,5,396188627324940133,1,0,0),(363047,5,602102158917068057,1,0,0),(363059,5,499800132096579317,1,0,0),(363067,5,383893921821758077,1,0,0),(363149,5,463889923783819211,1,0,0),(363157,5,446103563097606355,1,0,0),(363173,5,580424923217682275,1,0,0),(363179,5,229678762484234861,1,0,0),(363199,5,184180604924104177,1,0,0),(363257,5,343145087924343815,1,0,0),(363269,5,58785718893667523,1,0,0),(363277,5,731832619983490123,1,0,0),(363313,5,100291345478982655,1,0,0),(363317,5,0,0,0,0),(363359,5,752507709604560017,1,0,0),(363367,5,512844952611742297,1,0,0),(363373,5,81490579983868843,1,0,0),(363379,5,7111844251994677,1,1,2),(363397,5,666154159046132035,1,0,0),(363403,5,450653557069660237,1,0,0),(363437,5,145239557746873835,1,0,0),(363439,5,0,0,0,0),(363463,5,581886789902601913,1,0,0),(363523,5,0,0,0,0),(363529,5,638586212595350551,1,0,0),(363533,5,132573690595751243,1,0,0),(363557,5,0,0,0,0),(363569,5,729177380628368639,1,0,0),(363577,5,383049555792864583,1,0,0),(363589,5,438793800009303043,1,0,0),(363619,5,620323183823178661,1,0,0),(363659,5,580729142287542605,1,0,0),(363677,5,774528268727458139,1,0,0),(363683,5,112324509229704677,1,0,0),(363719,5,0,0,0,0),(363757,5,208700500532437291,1,0,0),(363767,5,687486922725184745,1,0,0),(363773,5,311417045968596155,1,0,0),(363799,5,156053404768309513,1,0,0),(363809,5,122968098228170735,1,0,0),(363829,5,660715874994614899,1,0,0),(363887,5,240340599381508769,1,0,0),(363947,5,342925812853484909,1,0,0),(363949,5,537298626550448107,1,0,0),(363967,5,294231850144039153,1,0,0),(363977,5,375027083609302487,1,0,0),(363989,5,184260121097007635,1,0,0)]
def pmLateBlock314957_55 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(364027,5,0,0,0,0),(364069,5,238300525007122147,1,0,0),(364073,5,426738743248225847,1,0,0),(364079,5,0,0,0,0),(364103,5,709369059222796601,1,0,0),(364129,5,0,0,0,0),(364187,5,672431646908686301,1,0,0),(364193,5,0,0,0,0),(364213,5,0,0,0,0),(364223,5,361600957757442545,1,0,0),(364289,5,86860082308313039,1,0,0),(364313,5,309065180880929831,1,0,0),(364333,5,0,0,0,0),(364349,5,580624973237827835,1,0,0),(364373,5,735261429643751315,1,0,0),(364417,5,0,0,0,0),(364423,5,312129909150755449,1,0,0),(364433,5,0,0,0,0),(364447,5,284211177815423185,1,0,0),(364459,5,0,0,0,0),(364499,5,0,0,0,0),(364513,5,438076676447811247,1,0,0),(364523,5,0,0,0,0),(364537,5,533828103863318791,1,0,0),(364543,5,625122870186446641,1,0,0),(364583,5,0,0,0,0),(364607,5,748679175143086961,1,0,0),(364627,5,0,0,0,0),(364643,5,394946720106525605,1,0,0),(364657,5,0,0,0,0),(364669,5,220159383812049979,1,0,0),(364699,5,0,0,0,0),(364717,5,145176864752730859,1,0,0),(364739,5,498765697522511621,1,0,0),(364753,5,0,0,0,0),(364759,5,0,0,0,0),(364829,5,0,0,0,0),(364853,5,402123819953811059,1,0,0),(364873,5,207994704782518615,1,0,0),(364879,5,0,0,0,0),(364909,5,175840532653418923,1,0,0),(364919,5,0,0,0,0),(364937,5,0,0,0,0),(364943,5,0,0,0,0),(364979,5,0,0,0,0),(364993,5,0,0,0,0),(364997,5,0,0,0,0)]
def pmLateBlock314957_56 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(365003,5,0,0,0,0),(365017,5,507544656925083367,1,0,0),(365039,5,0,0,0,0),(365063,5,0,0,0,0),(365069,5,455930304845275979,1,0,0),(365089,5,49052626684568815,1,0,0),(365119,5,0,0,0,0),(365129,5,0,0,0,0),(365137,5,306925910003689759,1,0,0),(365147,5,0,0,0,0),(365159,5,0,0,0,0),(365173,5,0,0,0,0),(365179,5,527841802078302397,1,0,0),(365213,5,241606570076217179,1,0,0),(365249,5,0,0,0,0),(365257,5,0,0,0,0),(365293,5,0,0,0,0),(365297,5,72178965411241919,1,0,0),(365327,5,0,0,0,0),(365333,5,19982230010013011,1,1,2),(365357,5,373294415225882987,1,0,0),(365369,5,140670262162775111,1,0,0),(365377,5,614730717195071503,1,0,0),(365419,5,0,0,0,0),(365423,5,71072158019279009,1,0,0),(365467,5,0,0,0,0),(365473,5,0,0,0,0),(365479,5,0,0,0,0),(365489,5,55889682919976063,1,0,0),(365507,5,601166323368070661,1,0,0),(365509,5,0,0,0,0),(365537,5,336755491792960175,1,0,0),(365557,5,0,0,0,0),(365567,5,0,0,0,0),(365587,5,0,0,0,0),(365627,5,144243423544403069,1,0,0),(365669,5,0,0,0,0),(365683,5,0,0,0,0),(365689,5,356248818730233223,1,0,0),(365699,5,757782321654666437,1,0,0),(365747,4,393410612922692981,1,0,0),(365749,4,283498999979486707,1,0,0),(365759,4,296530269274327025,1,0,0),(365773,4,56919297991033867,1,0,0),(365797,4,481721497349883811,1,0,0),(365809,4,50076474959012287,1,1,2),(365837,4,399310252726066763,1,0,0),(365839,4,577821166246651969,1,0,0),(365903,4,638453104720529537,1,0,0),(365929,4,7992278780413303,1,1,1),(365969,4,375716532307316831,1,0,0),(365983,4,391090234146859729,1,0,0)]
def pmLateBlock314957_57 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(366013,4,54868795348904827,1,1,1),(366019,4,476204888686069765,1,0,0),(366029,4,266880857593386251,1,0,0),(366053,4,504631762034464931,1,0,0),(366077,4,512581621085666747,1,0,0),(366097,4,580988936819153119,1,0,0),(366103,4,11752835254240777,1,1,2),(366127,4,531956821391899489,1,0,0),(366133,4,67230443055287155,1,1,4),(366139,4,766059322996408957,1,0,0),(366167,4,650217443392084553,1,0,0),(366169,4,452788144209587047,1,0,0),(366173,4,523791030418450715,1,0,0),(366193,4,194242418184682303,1,0,0),(366217,4,486570875956151959,1,0,0),(366239,4,410454194942291921,1,0,0),(366259,4,288859644423249781,1,0,0),(366277,4,646955044446339715,1,0,0),(366287,4,705445592496060929,1,0,0),(366293,4,189101178459683603,1,0,0),(366307,4,452592078963826213,1,0,0),(366313,4,119017850105304823,1,0,0),(366329,4,438932650816036871,1,0,0),(366343,4,295542671824715257,1,0,0),(366347,4,461350284042684365,1,0,0),(366383,4,504567839326505057,1,0,0),(366397,4,720878179560587515,1,0,0),(366419,4,52076271808230677,1,0,0),(366433,4,691735591071434287,1,0,0),(366439,4,769840330651036249,1,0,0),(366463,4,678146724561613489,1,0,0),(366467,4,512498469148300229,1,0,0),(366497,4,439070442360902255,1,0,0),(366517,4,277340055720202483,1,0,0),(366547,4,593115981068526997,1,0,0),(366593,4,513292560664340687,1,0,0),(366599,4,159834306574673657,1,0,0),(366607,4,427265096340270913,1,0,0),(366677,4,201261081077688467,1,0,0),(366683,4,277034870025273245,1,0,0),(366697,4,321231847438690423,1,0,0),(366713,4,144864232104952199,1,1,1),(366727,4,14598223072190329,1,1,2),(366733,4,465776838793913803,1,0,0),(366853,4,100361381039194819,1,0,0),(366859,4,213973392803579341,1,0,0),(366869,4,190015236927456083,1,0,0),(366889,4,389127682711052599,1,0,0),(366907,4,168973464874277245,1,0,0),(366917,4,471285869647649027,1,0,0),(366923,4,369924210589517837,1,0,0),(366953,4,134390850006579575,1,0,0),(366973,4,271723622737835323,1,0,0)]
def pmLateBlock314957_58 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(367007,4,308652851343816401,1,0,0),(367019,4,103403385493454189,1,0,0),(367027,4,229912844026705525,1,0,0),(367033,4,408772463127937735,1,0,0),(367049,4,80817989297414615,1,1,1),(367069,4,598748092436615323,1,0,0),(367097,4,0,0,0,0),(367127,4,260789886210386441,1,0,0),(367139,4,773353242278806373,1,0,0),(367163,4,62087672429695613,1,0,0),(367219,4,450534578939926837,1,0,0),(367229,4,390544991638132283,1,0,0),(367243,4,585429475795771213,1,0,0),(367259,4,758945707774191581,1,0,0),(367273,4,32147333952512695,1,0,0),(367307,4,453561126264985997,1,0,0),(367309,4,659138422630816267,1,0,0),(367313,4,282982154995997087,1,0,0),(367357,4,510550507221729979,1,0,0),(367369,4,680578751889054487,1,0,0),(367397,4,210016973459209187,1,0,0),(367427,4,274625993978871173,1,0,0),(367453,4,422705951226543643,1,0,0),(367457,4,53509282256128559,1,0,0),(367469,4,375108632380142507,1,0,0),(367519,4,187926614403249361,1,0,0),(367547,4,574728934836958205,1,0,0),(367573,4,0,0,0,0),(367597,4,61731287134709803,1,0,0),(367603,4,83196674995069621,1,0,0),(367637,4,258406397504712275,1,0,0),(367649,4,555138522644614895,1,0,0),(367663,4,0,0,0,0),(367673,4,89620145617139015,1,0,0),(367687,4,326027242359148345,1,0,0),(367699,4,147153649871342101,1,0,0),(367733,4,136740136412950451,1,0,0),(367777,4,359835035927644015,1,0,0),(367789,4,209264655121043179,1,0,0),(367819,4,150898257645986701,1,0,0),(367849,4,270955282319809783,1,0,0),(367853,4,765229267611273515,1,0,0),(367867,4,424610924334131005,1,0,0),(367883,4,269752274375197133,1,0,0),(367889,4,744360918294278111,1,0,0),(367909,4,613454489280228835,1,0,0),(367957,4,516599797170245011,1,0,0)]
def pmLateBlock314957_59 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(368029,4,0,0,0,0),(368059,4,249816722484774397,1,0,0),(368083,4,0,0,0,0),(368099,4,331242414223221029,1,0,0),(368107,4,154304539726835629,1,0,0),(368129,4,426569380325674703,1,0,0),(368149,4,0,0,0,0),(368153,4,0,0,0,0),(368189,4,0,0,0,0),(368197,4,41111806082444803,1,1,3),(368227,4,0,0,0,0),(368233,4,207874612952608375,1,0,0),(368273,4,361239662062389599,1,0,0),(368279,4,452483738765001353,1,0,0),(368287,4,0,0,0,0),(368293,4,139896095981437795,1,0,0),(368323,4,0,0,0,0),(368359,4,151502978671628761,1,0,0),(368363,4,198526525442497709,1,0,0),(368399,4,0,0,0,0),(368443,4,358397114695412605,1,0,0),(368507,4,0,0,0,0),(368513,4,624399943623006287,1,0,0),(368539,4,472299162877820125,1,0,0),(368597,4,0,0,0,0),(368609,4,632866560075564719,1,0,0),(368633,4,315110907623418119,1,0,0),(368647,4,0,0,0,0),(368653,4,238507103841220939,1,0,0),(368689,4,126907559446823167,1,0,0),(368717,4,0,0,0,0),(368729,4,382228187226535271,1,0,0),(368737,4,0,0,0,0),(368773,4,407112080027942467,1,0,0),(368783,4,134693232961046465,1,0,0),(368833,4,460658604554159503,1,0,0),(368857,4,0,0,0,0),(368899,4,186800796439649605,1,0,0),(368939,4,0,0,0,0),(368947,4,0,0,0,0)]
def pmLateBlock314957_60 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(369007,4,0,0,0,0),(369023,4,520966903707717809,1,0,0),(369029,4,460938560122326851,1,0,0),(369067,4,0,0,0,0),(369077,4,714560783772900083,1,0,0),(369079,4,0,0,0,0),(369119,4,687077944191671057,1,0,0),(369133,4,0,0,0,0),(369137,4,0,0,0,0),(369143,4,333348101165275625,1,0,0),(369169,4,174464831566341343,1,0,0),(369197,4,252199955990968427,1,0,0),(369247,4,741959879309836177,1,0,0),(369253,4,377359517662468387,1,0,0),(369263,4,0,0,0,0),(369269,4,0,0,0,0),(369283,4,228368889245461189,1,0,0),(369319,4,0,0,0,0),(369353,4,0,0,0,0),(369407,4,256742062104999473,1,0,0),(369469,4,0,0,0,0),(369487,4,0,0,0,0),(369539,4,0,0,0,0),(369553,4,0,0,0,0),(369637,4,29775933944815267,1,1,2),(369647,4,101373423561284897,1,0,0),(369659,4,0,0,0,0),(369673,4,522068170784470039,1,0,0),(369703,4,231003557799190297,1,0,0),(369709,4,0,0,0,0),(369739,4,448197345988347661,1,0,0),(369793,4,289057833115077967,1,0,0),(369827,4,311356040844786149,1,0,0),(369829,4,493233197113012579,1,0,0),(369833,4,0,0,0,0),(369877,4,0,0,0,0),(369893,4,0,0,0,0),(369913,4,390954305461452295,1,0,0),(369917,4,0,0,0,0),(369947,4,0,0,0,0),(369959,4,0,0,0,0),(369983,4,0,0,0,0),(369997,4,0,0,0,0)]
def pmLateBlock314957_61 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(370003,4,0,0,0,0),(370009,4,13452705246337639,1,1,4),(370033,4,764704504845056575,1,0,0),(370057,4,0,0,0,0),(370067,4,0,0,0,0),(370103,4,0,0,0,0),(370159,4,457913554777778977,1,0,0),(370169,4,0,0,0,0),(370193,4,0,0,0,0),(370199,4,0,0,0,0),(370207,4,0,0,0,0),(370213,4,0,0,0,0),(370247,4,321261017261507897,1,0,0),(370373,4,0,0,0,0),(370387,4,0,0,0,0),(370423,4,629426628332808937,1,0,0),(370439,4,353365771975137785,1,0,0),(370463,4,0,0,0,0),(370477,4,0,0,0,0),(370493,4,0,0,0,0),(370529,4,0,0,0,0),(370537,4,605959201352128375,1,0,0),(370547,4,0,0,0,0),(370597,4,0,0,0,0),(370603,4,0,0,0,0),(370613,4,0,0,0,0),(370619,4,0,0,0,0),(370663,4,496557711218695897,1,0,0),(370673,4,0,0,0,0),(370687,4,0,0,0,0),(370723,4,0,0,0,0),(370759,4,0,0,0,0),(370793,4,0,0,0,0),(370813,4,0,0,0,0),(370837,4,0,0,0,0),(370873,4,0,0,0,0),(370879,4,0,0,0,0),(370883,4,0,0,0,0),(370897,4,0,0,0,0),(370919,4,0,0,0,0),(370949,4,624641579479315139,1,0,0)]
def pmLateBlock314957_62 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(371027,4,614787716690122517,1,0,0),(371069,4,0,0,0,0),(371083,4,0,0,0,0),(371087,4,0,0,0,0),(371143,4,0,0,0,0),(371153,4,0,0,0,0),(371177,4,0,0,0,0),(371179,4,0,0,0,0),(371213,4,0,0,0,0),(371227,4,0,0,0,0),(371233,4,0,0,0,0),(371237,4,0,0,0,0),(371249,4,0,0,0,0),(371257,4,0,0,0,0),(371299,4,0,0,0,0),(371303,4,0,0,0,0),(371339,4,0,0,0,0),(371353,4,0,0,0,0),(371359,4,0,0,0,0),(371383,4,0,0,0,0),(371387,4,0,0,0,0),(371389,4,0,0,0,0),(371417,4,0,0,0,0),(371447,4,0,0,0,0),(371453,4,0,0,0,0),(371479,4,0,0,0,0),(371509,4,0,0,0,0),(371513,4,0,0,0,0),(371549,4,0,0,0,0),(371573,4,0,0,0,0),(371587,4,0,0,0,0),(371627,4,0,0,0,0),(371633,4,0,0,0,0),(371639,4,0,0,0,0),(371663,4,0,0,0,0),(371669,4,0,0,0,0),(371699,4,0,0,0,0),(371719,4,0,0,0,0),(371737,4,0,0,0,0),(371779,4,0,0,0,0),(371797,4,0,0,0,0),(371837,4,0,0,0,0),(371843,4,0,0,0,0),(371857,4,0,0,0,0),(371873,4,0,0,0,0),(371927,4,0,0,0,0),(371929,4,0,0,0,0),(371957,4,0,0,0,0)]
def pmLateBlock314957_63 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(372013,4,0,0,0,0),(372049,4,0,0,0,0),(372059,4,0,0,0,0),(372067,4,0,0,0,0),(372137,4,0,0,0,0),(372167,4,0,0,0,0),(372173,4,0,0,0,0),(372179,4,0,0,0,0),(372223,4,0,0,0,0),(372263,4,0,0,0,0),(372269,4,0,0,0,0),(372277,4,0,0,0,0),(372293,4,0,0,0,0),(372299,4,0,0,0,0),(372313,4,0,0,0,0),(372353,4,0,0,0,0),(372367,4,0,0,0,0),(372377,4,0,0,0,0),(372397,4,0,0,0,0),(372409,4,0,0,0,0),(372413,4,0,0,0,0),(372473,4,0,0,0,0),(372497,4,0,0,0,0),(372523,4,0,0,0,0),(372539,4,0,0,0,0),(372607,4,0,0,0,0),(372613,4,0,0,0,0),(372629,4,0,0,0,0),(372637,4,0,0,0,0),(372677,4,0,0,0,0),(372689,4,0,0,0,0),(372707,4,0,0,0,0),(372719,4,0,0,0,0),(372733,4,0,0,0,0),(372763,4,0,0,0,0),(372769,4,0,0,0,0),(372773,4,0,0,0,0),(372797,4,0,0,0,0),(372803,4,0,0,0,0),(372809,4,0,0,0,0),(372817,4,0,0,0,0),(372829,4,0,0,0,0),(372833,4,0,0,0,0),(372839,4,0,0,0,0),(372847,4,0,0,0,0),(372859,4,0,0,0,0),(372917,4,0,0,0,0),(372943,4,0,0,0,0),(372973,4,0,0,0,0),(372979,4,0,0,0,0)]
def pmLateBlock314957_64 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(373007,4,0,0,0,0),(373019,4,0,0,0,0),(373049,4,0,0,0,0),(373063,4,0,0,0,0),(373127,4,0,0,0,0),(373187,4,0,0,0,0),(373193,4,0,0,0,0),(373207,4,0,0,0,0),(373229,4,0,0,0,0),(373273,4,0,0,0,0),(373327,4,0,0,0,0),(373343,4,0,0,0,0),(373349,4,0,0,0,0),(373357,4,0,0,0,0),(373363,4,0,0,0,0),(373379,4,0,0,0,0),(373393,4,0,0,0,0),(373447,4,0,0,0,0),(373453,4,0,0,0,0),(373459,4,0,0,0,0),(373463,4,0,0,0,0),(373487,4,0,0,0,0),(373489,4,0,0,0,0),(373517,4,0,0,0,0),(373567,4,0,0,0,0),(373613,4,0,0,0,0),(373649,4,0,0,0,0),(373657,4,0,0,0,0),(373669,4,0,0,0,0),(373693,4,0,0,0,0),(373753,4,0,0,0,0),(373757,4,0,0,0,0),(373777,4,0,0,0,0),(373783,4,0,0,0,0),(373823,4,0,0,0,0),(373837,4,0,0,0,0),(373859,4,0,0,0,0),(373903,4,0,0,0,0),(373909,4,0,0,0,0),(373937,4,0,0,0,0),(373943,4,0,0,0,0),(373963,4,0,0,0,0),(373987,4,0,0,0,0),(373999,4,0,0,0,0)]
def pmLateBlock314957_68 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(377717,4,0,0,0,0),(377737,4,0,0,0,0),(377779,4,0,0,0,0),(377789,4,0,0,0,0),(377809,3,0,0,0,0),(377827,3,0,0,0,0),(377843,3,0,0,0,0),(377873,3,0,0,0,0),(377887,3,0,0,0,0),(377963,3,0,0,0,0),(377999,3,0,0,0,0)]
def pmLateBlock314957_69 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(378019,3,0,0,0,0),(378023,3,0,0,0,0),(378083,3,0,0,0,0),(378089,3,0,0,0,0),(378137,3,0,0,0,0),(378149,3,0,0,0,0),(378163,3,0,0,0,0),(378167,3,0,0,0,0),(378179,3,0,0,0,0),(378193,3,0,0,0,0),(378223,3,0,0,0,0),(378229,3,0,0,0,0),(378269,3,0,0,0,0),(378277,3,0,0,0,0),(378283,3,0,0,0,0),(378317,3,0,0,0,0),(378353,3,0,0,0,0),(378439,3,0,0,0,0),(378467,3,0,0,0,0),(378493,3,0,0,0,0),(378503,3,0,0,0,0),(378509,3,0,0,0,0),(378523,3,0,0,0,0),(378559,3,0,0,0,0),(378569,3,0,0,0,0),(378583,3,0,0,0,0),(378593,3,0,0,0,0),(378619,3,0,0,0,0),(378629,3,0,0,0,0),(378667,3,0,0,0,0),(378683,3,0,0,0,0),(378713,3,0,0,0,0),(378739,3,0,0,0,0),(378779,3,0,0,0,0),(378793,3,0,0,0,0),(378809,3,0,0,0,0),(378817,3,0,0,0,0),(378823,3,0,0,0,0),(378893,3,0,0,0,0),(378919,3,0,0,0,0),(378929,3,0,0,0,0),(378949,3,0,0,0,0),(378977,3,0,0,0,0),(378997,3,0,0,0,0)]
def pmLateBlock314957_70 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(379007,3,0,0,0,0),(379013,3,0,0,0,0),(379033,3,0,0,0,0),(379039,3,0,0,0,0),(379073,3,0,0,0,0),(379087,3,0,0,0,0),(379097,3,0,0,0,0),(379123,3,0,0,0,0),(379133,3,0,0,0,0),(379147,3,0,0,0,0),(379157,3,0,0,0,0),(379187,3,0,0,0,0),(379189,3,0,0,0,0),(379199,3,0,0,0,0),(379207,3,0,0,0,0),(379273,3,0,0,0,0),(379277,3,0,0,0,0),(379283,3,0,0,0,0),(379307,3,0,0,0,0),(379319,3,0,0,0,0),(379333,3,0,0,0,0),(379343,3,0,0,0,0),(379369,3,0,0,0,0),(379397,3,0,0,0,0),(379417,3,0,0,0,0),(379433,3,0,0,0,0),(379439,3,0,0,0,0),(379459,3,0,0,0,0),(379549,3,0,0,0,0),(379573,3,0,0,0,0),(379579,3,0,0,0,0),(379607,3,0,0,0,0),(379633,3,0,0,0,0),(379649,3,0,0,0,0),(379663,3,0,0,0,0),(379679,3,0,0,0,0),(379693,3,0,0,0,0),(379699,3,0,0,0,0),(379703,3,0,0,0,0),(379727,3,0,0,0,0),(379777,3,0,0,0,0),(379787,3,0,0,0,0),(379817,3,0,0,0,0),(379837,3,0,0,0,0),(379853,3,0,0,0,0),(379859,3,0,0,0,0),(379889,3,0,0,0,0),(379903,3,0,0,0,0),(379909,3,0,0,0,0),(379913,3,0,0,0,0),(379927,3,0,0,0,0),(379963,3,0,0,0,0),(379979,3,0,0,0,0),(379993,3,0,0,0,0),(379997,3,0,0,0,0),(379999,3,0,0,0,0)]
def pmLateBlock314957_71 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(380047,3,0,0,0,0),(380117,3,0,0,0,0),(380147,3,0,0,0,0),(380179,3,0,0,0,0),(380189,3,0,0,0,0),(380197,3,0,0,0,0),(380203,3,0,0,0,0),(380207,3,0,0,0,0),(380267,3,0,0,0,0),(380299,3,0,0,0,0),(380309,3,0,0,0,0),(380327,3,0,0,0,0),(380329,3,0,0,0,0),(380333,3,0,0,0,0),(380363,3,0,0,0,0),(380377,3,0,0,0,0),(380383,3,0,0,0,0)]
def pmScan3LateData314957 : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := [[],[],[],[],pmLateBlock314957_4,pmLateBlock314957_5,pmLateBlock314957_6,pmLateBlock314957_7,pmLateBlock314957_8,pmLateBlock314957_9,pmLateBlock314957_10,pmLateBlock314957_11,pmLateBlock314957_12,pmLateBlock314957_13,pmLateBlock314957_14,pmLateBlock314957_15,pmLateBlock314957_16,pmLateBlock314957_17,pmLateBlock314957_18,pmLateBlock314957_19,pmLateBlock314957_20,pmLateBlock314957_21,pmLateBlock314957_22,pmLateBlock314957_23,pmLateBlock314957_24,pmLateBlock314957_25,pmLateBlock314957_26,pmLateBlock314957_27,pmLateBlock314957_28,pmLateBlock314957_29,pmLateBlock314957_30,pmLateBlock314957_31,pmLateBlock314957_32,pmLateBlock314957_33,pmLateBlock314957_34,pmLateBlock314957_35,pmLateBlock314957_36,pmLateBlock314957_37,pmLateBlock314957_38,pmLateBlock314957_39,pmLateBlock314957_40,pmLateBlock314957_41,pmLateBlock314957_42,pmLateBlock314957_43,pmLateBlock314957_44,pmLateBlock314957_45,pmLateBlock314957_46,pmLateBlock314957_47,pmLateBlock314957_48,pmLateBlock314957_49,pmLateBlock314957_50,pmLateBlock314957_51,pmLateBlock314957_52,pmLateBlock314957_53,pmLateBlock314957_54,pmLateBlock314957_55,pmLateBlock314957_56,pmLateBlock314957_57,pmLateBlock314957_58,pmLateBlock314957_59,pmLateBlock314957_60,pmLateBlock314957_61,pmLateBlock314957_62,pmLateBlock314957_63,pmLateBlock314957_64,[],[],[],pmLateBlock314957_68,pmLateBlock314957_69,pmLateBlock314957_70,pmLateBlock314957_71,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_4 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 4 pmScan3LateData314957[4]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_5 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 5 pmScan3LateData314957[5]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_6 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 6 pmScan3LateData314957[6]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_7 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 7 pmScan3LateData314957[7]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_8 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 8 pmScan3LateData314957[8]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_9 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 9 pmScan3LateData314957[9]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_10 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 10 pmScan3LateData314957[10]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_11 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 11 pmScan3LateData314957[11]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_12 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 12 pmScan3LateData314957[12]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_13 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 13 pmScan3LateData314957[13]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_14 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 14 pmScan3LateData314957[14]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_15 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 15 pmScan3LateData314957[15]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_16 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 16 pmScan3LateData314957[16]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_17 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 17 pmScan3LateData314957[17]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_18 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 18 pmScan3LateData314957[18]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_19 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 19 pmScan3LateData314957[19]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_20 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 20 pmScan3LateData314957[20]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_21 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 21 pmScan3LateData314957[21]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_22 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 22 pmScan3LateData314957[22]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_23 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 23 pmScan3LateData314957[23]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_24 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 24 pmScan3LateData314957[24]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_25 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 25 pmScan3LateData314957[25]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_26 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 26 pmScan3LateData314957[26]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_27 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 27 pmScan3LateData314957[27]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_28 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 28 pmScan3LateData314957[28]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_29 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 29 pmScan3LateData314957[29]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_30 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 30 pmScan3LateData314957[30]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_31 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 31 pmScan3LateData314957[31]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_32 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 32 pmScan3LateData314957[32]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_33 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 33 pmScan3LateData314957[33]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_34 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 34 pmScan3LateData314957[34]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_35 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 35 pmScan3LateData314957[35]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_36 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 36 pmScan3LateData314957[36]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_37 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 37 pmScan3LateData314957[37]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_38 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 38 pmScan3LateData314957[38]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_39 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 39 pmScan3LateData314957[39]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_40 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 40 pmScan3LateData314957[40]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_41 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 41 pmScan3LateData314957[41]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_42 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 42 pmScan3LateData314957[42]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_43 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 43 pmScan3LateData314957[43]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_44 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 44 pmScan3LateData314957[44]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_45 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 45 pmScan3LateData314957[45]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_46 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 46 pmScan3LateData314957[46]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_47 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 47 pmScan3LateData314957[47]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_48 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 48 pmScan3LateData314957[48]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_49 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 49 pmScan3LateData314957[49]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_50 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 50 pmScan3LateData314957[50]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_51 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 51 pmScan3LateData314957[51]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_52 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 52 pmScan3LateData314957[52]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_53 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 53 pmScan3LateData314957[53]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_54 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 54 pmScan3LateData314957[54]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_55 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 55 pmScan3LateData314957[55]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_56 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 56 pmScan3LateData314957[56]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_57 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 57 pmScan3LateData314957[57]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_58 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 58 pmScan3LateData314957[58]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_59 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 59 pmScan3LateData314957[59]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_60 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 60 pmScan3LateData314957[60]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_61 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 61 pmScan3LateData314957[61]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_62 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 62 pmScan3LateData314957[62]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_63 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 63 pmScan3LateData314957[63]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_64 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 64 pmScan3LateData314957[64]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_68 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 68 pmScan3LateData314957[68]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_69 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 69 pmScan3LateData314957[69]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_70 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 70 pmScan3LateData314957[70]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957_71 : pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 71 pmScan3LateData314957[71]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314957All (i : ℕ) (ha : BlueP411SparseU.scan3Allowed i) :
    pmScan3ResidualBlockCert pmScan3SharedUAt 314957 397237 i pmScan3LateData314957[i]! := by
  unfold BlueP411SparseU.scan3Allowed at ha
  by_cases hh36 : i<36
  ·
    by_cases hh20 : i<20
    ·
      by_cases hh12 : i<12
      ·
        by_cases hh8 : i<8
        ·
          by_cases hh6 : i<6
          ·
            by_cases hh5 : i<5
            ·
              have he : i=4 := by omega
              subst i
              exact pmScan3LateCert314957_4
            ·
              have he : i=5 := by omega
              subst i
              exact pmScan3LateCert314957_5
          ·
            by_cases hh7 : i<7
            ·
              have he : i=6 := by omega
              subst i
              exact pmScan3LateCert314957_6
            ·
              have he : i=7 := by omega
              subst i
              exact pmScan3LateCert314957_7
        ·
          by_cases hh10 : i<10
          ·
            by_cases hh9 : i<9
            ·
              have he : i=8 := by omega
              subst i
              exact pmScan3LateCert314957_8
            ·
              have he : i=9 := by omega
              subst i
              exact pmScan3LateCert314957_9
          ·
            by_cases hh11 : i<11
            ·
              have he : i=10 := by omega
              subst i
              exact pmScan3LateCert314957_10
            ·
              have he : i=11 := by omega
              subst i
              exact pmScan3LateCert314957_11
      ·
        by_cases hh16 : i<16
        ·
          by_cases hh14 : i<14
          ·
            by_cases hh13 : i<13
            ·
              have he : i=12 := by omega
              subst i
              exact pmScan3LateCert314957_12
            ·
              have he : i=13 := by omega
              subst i
              exact pmScan3LateCert314957_13
          ·
            by_cases hh15 : i<15
            ·
              have he : i=14 := by omega
              subst i
              exact pmScan3LateCert314957_14
            ·
              have he : i=15 := by omega
              subst i
              exact pmScan3LateCert314957_15
        ·
          by_cases hh18 : i<18
          ·
            by_cases hh17 : i<17
            ·
              have he : i=16 := by omega
              subst i
              exact pmScan3LateCert314957_16
            ·
              have he : i=17 := by omega
              subst i
              exact pmScan3LateCert314957_17
          ·
            by_cases hh19 : i<19
            ·
              have he : i=18 := by omega
              subst i
              exact pmScan3LateCert314957_18
            ·
              have he : i=19 := by omega
              subst i
              exact pmScan3LateCert314957_19
    ·
      by_cases hh28 : i<28
      ·
        by_cases hh24 : i<24
        ·
          by_cases hh22 : i<22
          ·
            by_cases hh21 : i<21
            ·
              have he : i=20 := by omega
              subst i
              exact pmScan3LateCert314957_20
            ·
              have he : i=21 := by omega
              subst i
              exact pmScan3LateCert314957_21
          ·
            by_cases hh23 : i<23
            ·
              have he : i=22 := by omega
              subst i
              exact pmScan3LateCert314957_22
            ·
              have he : i=23 := by omega
              subst i
              exact pmScan3LateCert314957_23
        ·
          by_cases hh26 : i<26
          ·
            by_cases hh25 : i<25
            ·
              have he : i=24 := by omega
              subst i
              exact pmScan3LateCert314957_24
            ·
              have he : i=25 := by omega
              subst i
              exact pmScan3LateCert314957_25
          ·
            by_cases hh27 : i<27
            ·
              have he : i=26 := by omega
              subst i
              exact pmScan3LateCert314957_26
            ·
              have he : i=27 := by omega
              subst i
              exact pmScan3LateCert314957_27
      ·
        by_cases hh32 : i<32
        ·
          by_cases hh30 : i<30
          ·
            by_cases hh29 : i<29
            ·
              have he : i=28 := by omega
              subst i
              exact pmScan3LateCert314957_28
            ·
              have he : i=29 := by omega
              subst i
              exact pmScan3LateCert314957_29
          ·
            by_cases hh31 : i<31
            ·
              have he : i=30 := by omega
              subst i
              exact pmScan3LateCert314957_30
            ·
              have he : i=31 := by omega
              subst i
              exact pmScan3LateCert314957_31
        ·
          by_cases hh34 : i<34
          ·
            by_cases hh33 : i<33
            ·
              have he : i=32 := by omega
              subst i
              exact pmScan3LateCert314957_32
            ·
              have he : i=33 := by omega
              subst i
              exact pmScan3LateCert314957_33
          ·
            by_cases hh35 : i<35
            ·
              have he : i=34 := by omega
              subst i
              exact pmScan3LateCert314957_34
            ·
              have he : i=35 := by omega
              subst i
              exact pmScan3LateCert314957_35
  ·
    by_cases hh52 : i<52
    ·
      by_cases hh44 : i<44
      ·
        by_cases hh40 : i<40
        ·
          by_cases hh38 : i<38
          ·
            by_cases hh37 : i<37
            ·
              have he : i=36 := by omega
              subst i
              exact pmScan3LateCert314957_36
            ·
              have he : i=37 := by omega
              subst i
              exact pmScan3LateCert314957_37
          ·
            by_cases hh39 : i<39
            ·
              have he : i=38 := by omega
              subst i
              exact pmScan3LateCert314957_38
            ·
              have he : i=39 := by omega
              subst i
              exact pmScan3LateCert314957_39
        ·
          by_cases hh42 : i<42
          ·
            by_cases hh41 : i<41
            ·
              have he : i=40 := by omega
              subst i
              exact pmScan3LateCert314957_40
            ·
              have he : i=41 := by omega
              subst i
              exact pmScan3LateCert314957_41
          ·
            by_cases hh43 : i<43
            ·
              have he : i=42 := by omega
              subst i
              exact pmScan3LateCert314957_42
            ·
              have he : i=43 := by omega
              subst i
              exact pmScan3LateCert314957_43
      ·
        by_cases hh48 : i<48
        ·
          by_cases hh46 : i<46
          ·
            by_cases hh45 : i<45
            ·
              have he : i=44 := by omega
              subst i
              exact pmScan3LateCert314957_44
            ·
              have he : i=45 := by omega
              subst i
              exact pmScan3LateCert314957_45
          ·
            by_cases hh47 : i<47
            ·
              have he : i=46 := by omega
              subst i
              exact pmScan3LateCert314957_46
            ·
              have he : i=47 := by omega
              subst i
              exact pmScan3LateCert314957_47
        ·
          by_cases hh50 : i<50
          ·
            by_cases hh49 : i<49
            ·
              have he : i=48 := by omega
              subst i
              exact pmScan3LateCert314957_48
            ·
              have he : i=49 := by omega
              subst i
              exact pmScan3LateCert314957_49
          ·
            by_cases hh51 : i<51
            ·
              have he : i=50 := by omega
              subst i
              exact pmScan3LateCert314957_50
            ·
              have he : i=51 := by omega
              subst i
              exact pmScan3LateCert314957_51
    ·
      by_cases hh60 : i<60
      ·
        by_cases hh56 : i<56
        ·
          by_cases hh54 : i<54
          ·
            by_cases hh53 : i<53
            ·
              have he : i=52 := by omega
              subst i
              exact pmScan3LateCert314957_52
            ·
              have he : i=53 := by omega
              subst i
              exact pmScan3LateCert314957_53
          ·
            by_cases hh55 : i<55
            ·
              have he : i=54 := by omega
              subst i
              exact pmScan3LateCert314957_54
            ·
              have he : i=55 := by omega
              subst i
              exact pmScan3LateCert314957_55
        ·
          by_cases hh58 : i<58
          ·
            by_cases hh57 : i<57
            ·
              have he : i=56 := by omega
              subst i
              exact pmScan3LateCert314957_56
            ·
              have he : i=57 := by omega
              subst i
              exact pmScan3LateCert314957_57
          ·
            by_cases hh59 : i<59
            ·
              have he : i=58 := by omega
              subst i
              exact pmScan3LateCert314957_58
            ·
              have he : i=59 := by omega
              subst i
              exact pmScan3LateCert314957_59
      ·
        by_cases hh64 : i<64
        ·
          by_cases hh62 : i<62
          ·
            by_cases hh61 : i<61
            ·
              have he : i=60 := by omega
              subst i
              exact pmScan3LateCert314957_60
            ·
              have he : i=61 := by omega
              subst i
              exact pmScan3LateCert314957_61
          ·
            by_cases hh63 : i<63
            ·
              have he : i=62 := by omega
              subst i
              exact pmScan3LateCert314957_62
            ·
              have he : i=63 := by omega
              subst i
              exact pmScan3LateCert314957_63
        ·
          by_cases hh69 : i<69
          ·
            by_cases hh68 : i<68
            ·
              have he : i=64 := by omega
              subst i
              exact pmScan3LateCert314957_64
            ·
              have he : i=68 := by omega
              subst i
              exact pmScan3LateCert314957_68
          ·
            by_cases hh70 : i<70
            ·
              have he : i=69 := by omega
              subst i
              exact pmScan3LateCert314957_69
            ·
              by_cases hh71 : i<71
              ·
                have he : i=70 := by omega
                subst i
                exact pmScan3LateCert314957_70
              ·
                have he : i=71 := by omega
                subst i
                exact pmScan3LateCert314957_71

def pmLateBlock314983_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmLateBlock314983_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(314989,42,562786056170209721,1,9,1137127293986)]
def pmLateBlock314983_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(315013,42,98158202860586561,1,9,1136053519394),(315037,42,531037885156554569,1,9,1136053519394),(315047,41,649286085735339955,1,9,2268919269441),(315059,41,556463451550933927,1,9,2337606241345),(315067,41,377596557388877183,1,9,2234524928033),(315083,41,651102788951254447,1,9,1171488113762),(315097,41,37420766813420237,1,10,36353712620705),(315103,41,316262960834803163,1,9,1272419746881),(315109,41,378420400308311393,1,9,3334070110241),(315179,41,556862691088053967,1,9,2303246502977),(315193,41,30786852936238829,1,10,141876763100194),(315199,41,279799576522794491,1,9,1169340531841),(315223,41,479221105348543043,1,9,1136053519395),(315247,41,472984753127695883,1,9,1169341580353),(315257,41,211634566485846445,1,9,2235632257059),(315269,41,461480938368022849,1,9,2236672444450),(315313,40,316279163872024661,1,9,1203701318721),(315349,40,282827660212727345,1,9,1136053519396),(315373,40,69534949767577145,1,9,1136053584935),(315377,40,305863267681660693,1,9,1170415354946),(315409,40,104721102630024821,1,9,4433548183585),(315437,40,379292882888966905,1,9,2235632257059),(315467,40,271442068956992047,1,9,1172561790050),(315493,40,398783232438590945,1,9,1136053552164),(315517,40,286655939433179369,1,9,2234524929057),(315527,39,22847642084464723,1,9,1170415354946),(315529,39,33011468728202333,1,9,1136053552163),(315559,39,113143155056620979,1,9,1169345774689),(315569,39,55204912078295893,1,9,3368430897217),(315593,39,330081025901494045,1,9,7733190428707),(315599,39,367119855878778667,1,9,1239134831682),(315613,39,193944126884730377,1,9,1169340531809),(315643,39,64951421659223615,1,9,1169340531777),(315677,39,13625985520920265,1,9,2268919269441),(315697,39,267415653750542549,1,9,2234524929057),(315703,39,176505702810484451,1,9,2234524931105),(315739,39,10042780713963359,1,9,2234524928033),(315779,39,331168355242992919,1,8,38722930722),(315803,38,398763051109114399,1,8,71979566178),(315829,38,156673281576679889,1,9,2234524928033),(315857,38,342138965355730357,1,9,1171488048258),(315893,38,653562172887203473,1,8,104289308737),(315899,38,73351176214842175,1,9,1204774044739),(315937,38,522559954311298853,1,8,35501672481),(315949,38,647237565549489401,1,8,69828904033),(315977,38,472934720899587997,1,8,69862459489)]
def pmLateBlock314983_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(316003,38,81650813182221239,1,9,1169341580385),(316033,38,346767155523371333,1,8,35535227937),(316067,37,90964017424162423,1,9,1170416403522),(316073,37,533726755308830653,1,8,104389971009),(316087,37,562966363807761251,1,8,35501672481),(316097,37,393980955304878085,1,8,70902678595),(316109,37,503199003094153945,1,8,36609003555),(316133,37,573743133795105121,1,8,104224296001),(316139,37,103181291094378511,1,9,1171488179298),(316153,37,3702103655438381,1,9,1136053519394),(316189,37,567865079232859337,1,8,35501673505),(316193,37,640537735922440741,1,8,36575448098),(316213,37,234917672751160913,1,8,36541891619),(316223,37,291799171627163131,1,8,36575448098),(316243,37,222520435985350535,1,8,36541924393),(316259,37,312932166313305271,1,8,37649319970),(316297,37,375766271682897245,1,8,36541891619),(316339,36,212170219763357351,1,8,35501672481),(316343,36,439535347863608419,1,8,37649188898),(316363,36,281035553251712687,1,8,37615666210),(316403,36,338626598684836711,1,8,105263465538),(316423,36,270361855185301715,1,8,36541924387),(316439,36,490354914584840323,1,8,69896013889),(316453,36,495292193401523489,1,8,37615633442),(316469,36,303349208802300241,1,8,71976453250),(316493,36,587299808360705881,1,8,104223251521),(316507,36,286843885027488863,1,8,69829952577),(316567,36,441253491977704451,1,8,36541957154),(316577,36,270468934534787749,1,8,173981893698),(316633,35,667275436952353997,1,7,3256026146),(316637,35,430354747759585801,1,8,36575545378),(316649,35,266491295334600829,1,8,38722930722),(316663,35,134218467942670883,1,8,36541891619),(316697,35,393087817646802829,1,8,36575449122),(316699,35,577977836706521759,1,7,3255895074),(316703,35,181905239611650715,1,8,69896013889),(316717,35,323953408014976505,1,8,69828904001),(316753,35,469075959762318389,1,7,1141934113),(316759,35,468173957360705603,1,7,1209042977),(316769,35,118722420757667557,1,8,36575448098),(316777,35,418195612071202301,1,8,36541924386),(316783,35,577354717459573259,1,7,1110475905),(316817,35,116954177958120181,1,8,36575479842),(316819,35,485439995619557447,1,7,2182153250),(316847,35,330240421197346507,1,8,69862459489),(316853,35,499545895693714897,1,7,1142982785),(316859,35,473015134901634175,1,7,2183201860),(316879,35,407714573374002731,1,7,1109427297),(316903,35,114595632150047603,1,8,36541891623),(316907,35,309677710750473487,1,7,3289450530),(316937,35,373313812952152285,1,7,2183201859),(316957,34,611875344276859337,1,7,1109427329)]
def pmLateBlock314983_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(317029,34,464237656496947169,1,7,1141934113),(317047,34,586851431699627171,1,7,1141934113),(317063,34,315794956823439955,1,8,69996677185),(317077,34,596240387499370097,1,7,1109427297),(317089,34,583001557587273893,1,7,1175488545),(317123,34,138586672114622167,1,8,71976453218),(317159,34,645698563425300595,1,7,2249264164),(317179,34,333957452313270335,1,7,1175490593),(317189,34,216596282177029057,1,7,1144032321),(317197,34,282039475458244505,1,7,1109427265),(317209,34,579696975039210893,1,7,1109427265),(317257,34,111420554634774173,1,8,36541891618),(317263,34,378940756707685547,1,7,1109427297),(317267,34,331235958763146631,1,7,2183332930),(317279,33,313734491857658203,1,7,2183234627),(317323,33,659472474729049583,1,7,1109427265),(317327,33,228478711082228587,1,7,3256943714),(317333,33,248691208461605233,1,7,2249264170),(317363,33,19164674484571303,1,8,105262416963),(317399,33,18570091378452931,1,8,39796705314),(317419,33,473812320337260815,1,7,2182153251),(317453,33,521808825765878425,1,7,2249295907),(317459,33,666742564441616839,1,7,9731901474),(317483,33,563939795438452687,1,7,1142982753),(317489,33,41099152974695893,1,8,70902711367),(317503,33,500584482669230843,1,7,1109427265),(317539,33,163612452915147191,1,7,1109427297),(317557,33,215450137125560849,1,7,1141935137),(317587,33,385514323457571143,1,7,2182153250),(317593,33,45044169769211405,1,7,1175488545),(317599,33,587669714751708443,1,7,2182218787),(317617,32,401077158325971797,1,7,3255895074),(317663,32,358260475855746523,1,7,2316373027),(317693,32,450224008068639337,1,7,1142982753),(317729,32,323667688484576293,1,7,2349959206),(317743,32,396767694061369163,1,7,2182153251),(317777,32,658492925035188277,1,6,69240993),(317783,32,124183380644539459,1,7,3259040866),(317789,32,541214211641385865,1,7,2249264163),(317797,32,266297580963532001,1,7,2182218786),(317827,32,305385454807849751,1,7,1109427265),(317839,32,249910405384589675,1,7,2182153251),(317887,32,633807135174325115,1,6,34669603),(317903,32,602571472538492971,1,6,36766786),(317923,32,370286553493453367,1,7,1141934113),(317957,32,518747236419803329,1,6,69241921),(317959,32,306529650586028243,1,7,2182186019),(317963,32,40838213880286063,1,7,2183201859),(317987,31,67286820224521975,1,7,2249263139)]
def pmLateBlock314983_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(318007,31,370932221531410403,1,7,1111524417),(318023,31,123708053430606739,1,7,3262186594),(318077,31,589901631830403817,1,6,69240929),(318103,31,391673300586698243,1,7,2182153251),(318107,31,281519390278366495,1,7,1176537153),(318173,31,357319976727356425,1,7,2183234627),(318203,31,385206016357539391,1,7,2215709730),(318209,31,381060986600027845,1,7,1176538177),(318229,31,471438117245689841,1,6,34702370),(318233,31,336455270796816781,1,7,2185299010),(318247,31,457313521245096755,1,6,34669603),(318259,31,224652892134547751,1,7,3255927842),(318287,31,353188064701427371,1,6,69240897),(318289,31,526854025879266869,1,6,34669602),(318299,31,354836068272345439,1,7,3289450530),(318313,31,656775505632186365,1,6,34767908),(318323,31,603632006340592615,1,6,136349761),(318337,31,639481096588153925,1,6,101746721),(318377,30,558463519728743101,1,6,35750978),(318407,30,627057727964269075,1,6,237013057),(318419,30,292617218816975623,1,7,2183234627),(318443,30,395148429254679823,1,6,101780516),(318457,30,518847093665768237,1,6,34669602),(318467,30,175900150337214103,1,7,1144031297),(318503,30,307464616678223923,1,6,101780515),(318523,30,134508476620615679,1,7,1110475873),(318559,30,340496762139994715,1,6,35685441),(318569,30,176490989339779837,1,7,1144032321),(318589,30,661884335651942633,1,6,34702372),(318629,30,83725941470294689,1,7,7552959586),(318653,30,569876561719114153,1,6,102800449),(318677,30,426958491490586929,1,6,69241921),(318679,30,225018639332377283,1,7,1209042977),(318713,30,613547444368078381,1,6,36766786),(318737,30,260593716256785781,1,6,35750978),(318743,30,583398983954795395,1,6,35750981),(318749,30,379651093177481929,1,6,36766818),(318817,29,527476008393676517,1,6,35685473),(318833,29,522951842349419413,1,6,168889380),(318863,29,561871916310268267,1,6,68257826),(318883,29,388238723547171191,1,6,68193313),(318889,29,146420698937225405,1,6,135302177),(318917,29,225417996459626497,1,6,69240993),(318919,29,415630832623272467,1,6,36734017),(318979,29,592403025653670551,1,6,34702370)]
def pmLateBlock314983_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(319027,29,638252000461036583,1,6,34669602),(319037,29,193867338111784489,1,6,35718210),(319049,29,391602215607946141,1,6,68257826),(319057,29,516948896649582389,1,6,34669602),(319069,29,106732573244281481,1,6,34702370),(319093,29,613116506322536465,1,6,35685441),(319097,29,161847915874944685,1,6,102795329),(319127,29,201055669580055043,1,6,71338049),(319129,29,558781911001378829,1,6,34669602),(319133,29,491793575864467273,1,6,102798401),(319147,29,513962535494209871,1,6,35685441),(319169,29,539637636140917765,1,6,101781539),(319183,28,677622647870692139,1,6,36734113),(319223,28,161050115501282851,1,6,68229154),(319259,28,218255428286230687,1,6,68226082),(319279,28,386210858069961035,1,6,101747745),(319289,28,546731104742246125,1,6,101780518),(319339,28,648030948723610511,1,5,2131041),(319343,28,608331783259722763,1,6,35718211),(319357,28,352200116412047849,1,6,34669602),(319387,28,291782552273314847,1,6,68192289),(319399,28,484846715830840499,1,6,34669602),(319427,28,338657744843587543,1,6,68225058),(319433,28,621262096820476957,1,6,35751202),(319469,28,577455494204396089,1,6,71338113),(319477,28,165910910997280913,1,6,34669602),(319483,28,157916885417049407,1,6,68192289),(319489,28,6664817141882309,1,6,68192289),(319499,28,396765460175779183,1,6,101812261),(319519,28,74085665759885723,1,6,34767908),(319547,28,275176608348455935,1,6,101779491),(319567,28,642207441553038251,1,5,2131009),(319577,28,161983296557282125,1,6,101779492),(319589,28,453697046360221153,1,6,303138852),(319639,27,227987997828657155,1,6,168856609),(319673,27,575486942166378349,1,6,68225058),(319679,27,372095342138692219,1,6,70289505),(319687,27,664110501063240467,1,5,1083425),(319699,27,651293513475813383,1,5,1083425),(319727,27,469003724084453515,1,5,2163779),(319729,27,625530742380091925,1,5,1085473),(319757,27,388537270483946905,1,6,102795329),(319763,27,325062808624734919,1,6,36766818),(319819,27,492150946861771055,1,6,34669603),(319849,27,385659515788173821,1,6,35685473),(319883,27,571881848691990511,1,5,3182657),(319897,27,29239208637886733,1,6,36734017),(319919,27,648495297748654795,1,5,2163779),(319927,27,313081803495309923,1,6,36734017),(319937,27,444598264272950533,1,5,1116194),(319967,27,44431595265369307,1,6,35718370),(319973,27,108535958001274465,1,6,35750979),(319993,27,33367358727808301,1,6,36734017)]
def pmLateBlock314983_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(320009,27,517479280415347933,1,5,2132033),(320039,27,293020210434130483,1,6,102795329),(320053,27,158703676753345361,1,6,68193313),(320057,27,630370510247524333,1,5,3180609),(320063,27,41901731972867323,1,6,101781539),(320107,27,321981363383533199,1,5,1115170),(320113,27,120127269970616981,1,6,34669602),(320119,26,165558271407892643,1,6,35685441),(320143,26,236240654602208363,1,6,101747745),(320149,26,133793165542344305,1,6,101747745),(320179,26,288646485841503143,1,6,35685441),(320213,26,212940521017777969,1,6,70289537),(320219,26,192009116309252575,1,6,35718214),(320239,26,471652577667440267,1,5,1084449),(320267,26,206604040135175791,1,6,35750978),(320269,26,294759824157271961,1,6,68192289),(320303,26,537455820549404491,1,5,3212354),(320317,26,317549481712597289,1,6,34669602),(320329,26,232519768999695005,1,6,168856609),(320339,26,358052364960550279,1,5,1116194),(320387,26,654066821709618967,1,5,2163810),(320389,26,285155792467580225,1,5,1115172),(320417,26,16611775394293669,1,6,69241921),(320449,26,234319044315286277,1,5,3179585),(320477,26,311538681758814985,1,5,2163779),(320483,26,278555515809957943,1,5,2134081),(320513,26,330569097852553669,1,5,6358114),(320533,26,370193145574277873,1,5,2131009),(320539,26,407839809842898335,1,5,2131009),(320563,26,502310705973745703,1,5,2131009),(320609,26,582569278733833189,1,5,1116194),(320627,25,158490198797925607,1,6,68225058),(320647,25,281587115179981907,1,5,2131041),(320659,25,83387621101824839,1,6,68192289),(320669,25,80676320079122761,1,6,69240961),(320687,25,561205830139981771,1,5,2132033),(320693,25,183082189917266641,1,5,1117218),(320759,25,270262903750292515,1,5,1117223),(320767,25,294216138871381307,1,5,2131073),(320833,25,602460394190971781,1,5,3179585),(320843,25,603087766066874671,1,5,3181633),(320899,25,344312349883633943,1,5,2131009),(320927,25,671214261306317851,1,5,1148962),(320953,25,386558587689105005,1,5,1083425)]
def pmLateBlock314983_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(321017,25,302278416056881453,1,5,1116194),(321037,25,501004057550772377,1,5,1115170),(321047,25,176231873525944963,1,5,4260930),(321053,25,522002984686611913,1,5,2133057),(321073,25,594629722771494869,1,5,8422497),(321109,25,446289771279693233,1,5,2131009),(321143,25,15737906007277219,1,6,36766978),(321163,25,339683129590133999,1,5,3179617),(321169,25,3023615111214581,1,5,2131041),(321187,24,674441636790391415,1,5,2131009),(321193,24,495566345994089405,1,5,2131009),(321199,24,421979075086288331,1,5,2131073),(321227,24,75105687944925103,1,5,4229185),(321239,24,504659209719702211,1,5,1148962),(321247,24,540012928471941083,1,5,1083425),(321289,24,665540123471672285,1,5,1115171),(321313,24,528819775276996133,1,5,2131009),(321319,24,680580810906442547,1,5,3179585),(321323,24,71271253603321039,1,5,5277793),(321359,24,418125960451906219,1,5,4229281),(321367,24,28891775509381187,1,5,1115170),(321397,24,99538063270162193,1,5,1115170),(321403,24,583549624554572735,1,5,1083425),(321443,24,516841100081405815,1,5,2196547),(321449,24,226621694427309757,1,5,4230209),(321467,24,369095419964436607,1,5,2132065),(321509,24,646430722169011297,1,4,70690),(321547,24,133863722300823407,1,5,1083425),(321569,24,124893862324195621,1,5,2229346),(321577,24,663575301074615357,1,4,34849),(321593,24,242427575027601901,1,5,3183681),(321617,24,339529903298360629,1,5,1117218),(321619,24,397769202149336711,1,5,2131041),(321647,24,336107448430634251,1,5,2132033),(321709,24,208257644435584121,1,5,1083425),(321733,24,401668115631704321,1,5,1115170),(321743,24,237458349884775211,1,5,3212354),(321757,24,517918281850058249,1,4,35873),(321779,23,604073323490829415,1,4,35905),(321799,23,291889258278718931,1,5,1311778),(321817,23,241564520333441933,1,5,1115170),(321823,23,276698346320663195,1,5,2131009),(321829,23,374258886277812257,1,5,1115170),(321947,23,527672936020174879,1,4,66626),(321949,23,169237718035363913,1,5,2131009),(321983,23,332024477181810043,1,5,2163779)]
def pmLateBlock314983_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(322009,23,440090002441788365,1,5,1115172),(322013,23,363553624954076425,1,5,2294851),(322037,23,302666483068718737,1,5,2163938),(322039,23,664379326516229411,1,4,34849),(322067,23,71271988348699591,1,5,2196546),(322073,23,399417037025040013,1,5,2163782),(322079,23,623410127005909915,1,4,66627),(322093,23,77680556248629497,1,5,1147938),(322097,23,87196013668680661,1,5,2229314),(322109,23,483872256740155945,1,4,66629),(322139,23,469383815440925791,1,4,100386),(322193,23,377277709158498805,1,5,1214500),(322213,23,439034922039684257,1,4,33889),(322229,23,402370188249860305,1,4,68645),(322237,23,631795437040959401,1,4,34849),(322243,23,451972222411768535,1,4,33857),(322247,23,635225064776146195,1,4,66627),(322249,23,622477492334308637,1,4,33857),(322319,23,568816955484940267,1,4,66626),(322327,23,371792297621889923,1,4,34849),(322339,23,41678517022668791,1,5,1213474),(322349,23,117971119783513081,1,5,2229346),(322397,22,621673074508955017,1,4,35009),(322403,22,241789224412847287,1,5,2262114),(322409,22,148435086589401085,1,5,2137153),(322417,22,310177270476576149,1,5,1085473),(322429,22,58988620583067113,1,5,1180707),(322433,22,16166751737611333,1,5,2136129),(322459,22,136102843326201887,1,5,4228161),(322513,22,680308741349344181,1,4,33857),(322523,22,38092589849827039,1,5,3180641),(322537,22,45864768639018365,1,5,1115171),(322549,22,521218963546596497,1,4,33857),(322559,22,683720939459654203,1,4,99396),(322573,22,541710965167553177,1,4,33889),(322583,22,245630019890343043,1,5,1118243),(322607,22,43197932943118411,1,5,2132033),(322613,22,99888214769105233,1,5,1117219),(322627,22,662563020179788631,1,4,164898),(322633,22,88352494451303837,1,5,1180706),(322649,22,62473619140331341,1,5,1148962),(322669,22,116484492139359161,1,5,1083425),(322709,22,168768593562260593,1,5,1148963),(322727,22,373950702389428147,1,4,34913),(322747,22,340522858105239935,1,4,66596),(322769,22,570237402919939765,1,4,36929),(322783,22,254061888140849627,1,4,99362),(322807,22,57035535516956195,1,5,2131009),(322849,22,635937153748842533,1,4,34849),(322859,22,653281693448625871,1,4,34913),(322877,22,275545812649749289,1,4,36929),(322919,22,77710534569972211,1,5,1181730),(322963,22,196692865358780999,1,5,1083425),(322969,22,378732763190486285,1,4,33857),(322997,22,95189825231353297,1,5,1116194),(322999,22,443130439378953827,1,4,33857)]
def pmLateBlock314983_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(323003,22,481554457406375551,1,4,68642),(323027,22,367119323878790407,1,4,67618),(323053,22,377928613378248761,1,4,66594),(323077,21,662552587868671169,1,4,33857),(323083,21,172476257912894831,1,5,1115170),(323087,21,327370764374364907,1,4,66658),(323123,21,231320121572548135,1,5,2132033),(323137,21,76883770033354373,1,5,1083425),(323207,21,479837754170978899,1,4,35905),(323243,21,504724123563088207,1,4,34977),(323249,21,669203288854732117,1,4,35905),(323273,21,103737962913679645,1,5,1181731),(323333,21,192937872930930625,1,4,100389),(323339,21,534789827473698415,1,4,35905),(323369,21,279179912706185533,1,4,34881),(323377,21,269944147345791701,1,4,34849),(323383,21,290868041406778595,1,4,99365),(323413,21,324483296456533169,1,4,34849),(323419,21,86838467512952159,1,5,4228193),(323467,21,401710606519384559,1,4,33857),(323473,21,283922099963750645,1,4,34849),(323507,21,520236341328120487,1,4,67618),(323509,21,112296900671110097,1,4,36897),(323537,21,210444458675077045,1,4,67623),(323549,21,638431526009756425,1,4,35905),(323567,21,14383033104202123,1,5,3180609),(323579,21,389482862411403583,1,4,34881),(323599,21,522279869098237163,1,4,99363),(323623,21,187449531452624435,1,4,132131),(323647,21,536908061145188603,1,4,34849),(323699,21,85425184440454375,1,4,35905),(323707,21,123275757413967551,1,4,33857),(323717,21,371446838277797953,1,4,67618),(323759,21,176482512701606347,1,4,68642),(323767,21,519117615288506723,1,4,34849),(323789,21,204813092901602521,1,4,34977),(323797,21,298328603930192177,1,4,66594),(323803,21,315441473169916895,1,4,34849),(323819,20,72101817168626191,1,5,1148962),(323837,20,93139121576988265,1,5,2163779),(323879,20,630158176132706611,1,4,99426),(323903,20,86325169016303611,1,4,66626),(323923,20,682388269879300487,1,4,34849),(323927,20,398083416831383107,1,4,66690),(323957,20,285938569562340625,1,4,66628),(323987,20,630119579873309767,1,4,67618)]
def pmLateBlock314983_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(324053,20,667008559811285041,1,4,36929),(324067,20,119315122657137719,1,4,66594),(324089,20,219015536606936365,1,4,68643),(324097,20,212662816665256901,1,4,197666),(324113,20,433630630231579765,1,4,133155),(324119,20,5783781228594307,1,4,35905),(324179,20,548867578079423623,1,4,100387),(324209,20,247638305404232341,1,4,34913),(324217,20,289562032552917677,1,4,66594),(324223,20,456039948681331643,1,4,36897),(324239,20,487990259239480939,1,4,34913),(324293,20,42787693321756417,1,4,132194),(324299,20,660532566487413679,1,3,2082),(324319,20,243223379591749595,1,4,66595),(324329,20,581480267307000445,1,3,1092),(324397,20,514202199773961209,1,4,66594),(324403,20,508084221326435111,1,4,66594),(324419,20,158596244334648919,1,4,34913),(324427,20,583307292699384623,1,3,2081),(324439,20,19302993539127875,1,4,33857),(324449,20,579637488239806693,1,4,34881),(324469,20,383631004684444433,1,4,33857),(324473,20,671591501384719789,1,3,2082),(324497,20,31987339907523829,1,4,70690),(324503,20,452095352246529283,1,4,36929),(324517,20,465379153525368737,1,4,66594),(324523,20,5919132821650511,1,4,33857),(324529,20,587468830655435861,1,3,1058),(324557,20,29060017448478169,1,4,68642),(324587,20,209716256949508879,1,4,36929),(324589,20,566903858981812793,1,3,1089),(324593,20,250881177482193685,1,4,133156),(324617,19,226027208477903581,1,4,100386),(324637,19,303142552870397897,1,4,66594),(324673,19,161099168681777285,1,4,34849),(324697,19,291988297962796877,1,4,34849),(324707,19,79136293864844215,1,4,67620),(324733,19,570633640330982633,1,3,1059),(324743,19,339523122275555923,1,4,66627),(324757,19,646294380859450481,1,3,2081),(324763,19,513903731702638367,1,3,2081),(324799,19,92936735963433083,1,4,132131),(324809,19,586875861847753501,1,3,2082),(324839,19,329891270487847027,1,4,66626),(324847,19,112855314481145483,1,4,34849),(324869,19,460731909419356609,1,4,34913),(324889,19,641907356715749261,1,3,1121),(324893,19,94832293782383305,1,4,231459),(324949,19,347129025513849521,1,4,132130),(324953,19,382943264797127245,1,4,34881),(324977,19,140342322400588693,1,4,66626),(324979,19,633524169561606119,1,3,1121)]
def pmLateBlock314983_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(325019,19,430030021766799391,1,4,34913),(325027,19,672806558617533815,1,3,1059),(325043,19,50282641555596967,1,4,100386),(325063,19,101580154961585171,1,4,35873),(325079,19,118680933035058115,1,4,35905),(325093,19,178962173062160993,1,4,35873),(325133,19,83167219065404569,1,4,34913),(325153,19,427711073118055205,1,3,1059),(325163,19,201173106781904335,1,4,34881),(325187,19,414759581402663767,1,4,67618),(325189,19,499676975224843649,1,3,1058),(325217,19,448204544936032741,1,3,2082),(325219,19,87825565946165687,1,4,66594),(325229,19,549510114180284857,1,3,1090),(325307,19,378042084858635647,1,3,1218),(325309,19,250075844047035305,1,4,35873),(325343,19,64848668241434587,1,4,133154),(325349,19,447920951102410081,1,3,1186),(325439,19,632257110728851963,1,3,2113),(325447,19,630865122971305619,1,3,1089),(325463,19,281565790912730179,1,3,2082),(325477,19,305934625557169889,1,4,66594),(325513,18,413958287960148317,1,4,34849),(325517,18,25097310749266201,1,4,34881),(325537,18,573770755073860517,1,3,1058),(325597,18,41388441270960905,1,4,33857),(325607,18,688462556050479475,1,3,2083),(325643,18,201764398594879855,1,4,133158),(325667,18,304455552286771447,1,4,67618),(325673,18,301014678984465469,1,4,34913),(325693,18,677922395611898921,1,3,3105),(325709,18,507415302543918937,1,3,4130),(325723,18,634524184931782751,1,3,3105),(325729,18,421815012735340517,1,3,1089),(325747,18,414526353391822055,1,3,1089),(325769,18,306811843513695325,1,4,68646),(325777,18,351699183711677429,1,4,66594),(325783,18,328433318439062531,1,3,3105),(325807,18,227920828637697995,1,4,34849),(325813,18,85556440594245329,1,4,66594),(325849,18,201787019819241677,1,4,35873),(325877,18,104799455903257489,1,4,38977),(325883,18,379279504446046783,1,3,3107),(325889,18,397299154540421317,1,3,3106),(325939,18,230597517102308135,1,4,33857),(325943,18,162434963249334499,1,4,67618),(325957,18,141553188456161921,1,4,132130),(325987,18,214749179826550967,1,4,34849),(325993,18,618159859342012925,1,3,2081),(325999,18,189876021443521547,1,4,33857)]
def pmLateBlock314983_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(326023,18,65460318942816083,1,4,66598),(326057,18,346565849391428797,1,3,2082),(326063,18,382057661864115403,1,3,6179),(326083,18,231902430131854295,1,3,2081),(326087,18,214526423883832339,1,3,1090),(326099,18,640448431992864007,1,3,1090),(326113,18,29276700315273317,1,4,33889),(326143,18,663801805533035579,1,3,1121),(326147,18,258487973976967831,1,3,1090),(326149,18,251831931860331713,1,3,1060),(326153,18,120350850492118237,1,4,165922),(326189,18,242644486826405113,1,3,2083),(326203,18,256659699248509439,1,3,1058),(326219,18,545205787602085423,1,3,2113),(326309,18,575443066451640481,1,3,2082),(326323,18,499660479637938599,1,3,1058),(326353,18,332621088470001845,1,3,1059),(326437,17,479072107259723297,1,3,1058),(326449,17,618352249822572245,1,3,1059),(326479,17,52768608173135531,1,4,263202),(326497,17,311219147366293733,1,3,2081),(326503,17,169468727335635443,1,4,33857),(326539,17,665122306525265903,1,3,2081),(326549,17,175967680538033521,1,4,34913),(326567,17,442675338368118451,1,3,2082),(326597,17,532524947532710401,1,3,2113),(326609,17,184207045604107189,1,3,2145),(326617,17,604114259927519693,1,3,1089),(326633,17,43741209601697149,1,4,66658),(326657,17,263784620431151557,1,3,2082),(326659,17,616200696194544791,1,3,1121),(326687,17,8450968119960475,1,4,34881),(326693,17,110647644819422497,1,4,100386),(326707,17,390004069309213223,1,3,1058),(326737,17,395679631882760501,1,3,1058),(326773,17,198032388423894545,1,4,34849),(326779,17,471014483731753151,1,3,1121),(326863,17,680215903170678059,1,3,1153),(326867,17,500478424103115271,1,3,2113),(326869,17,534445167338619185,1,3,4129),(326903,17,236603688521130019,1,3,2082),(326923,17,91080491224693871,1,4,66594),(326939,17,361336186510200991,1,3,1122),(326947,17,675287644987764215,1,3,1089),(326983,17,85697912002081427,1,3,1121),(326993,17,318155536779447349,1,3,2082)]
def pmLateBlock314983_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(327017,17,489924341583574525,1,3,2083),(327023,17,494226872911451659,1,3,2082),(327059,17,673265576231449159,1,3,1122),(327079,17,340860687091754675,1,3,1060),(327127,17,323914705306211267,1,3,2081),(327133,17,204722182692813065,1,3,2081),(327163,17,238145460753667391,1,3,1089),(327179,17,576030138608448367,1,3,3137),(327193,17,1241632214532749,1,3,1058),(327203,17,55754948380529911,1,3,3106),(327247,17,25252228261284779,1,4,66594),(327263,17,492400378277498971,1,3,5154),(327277,17,535361635474433465,1,3,2081),(327289,17,129128225919825581,1,3,1121),(327317,17,553179160584859249,1,3,1090),(327319,17,622731504483307523,1,2,35),(327337,17,575921059074235325,1,3,1059),(327343,17,205503564032405963,1,3,1089),(327347,17,570913672734146983,1,3,2113),(327407,17,77340726955009675,1,3,2113),(327409,17,310624149187441685,1,3,3105),(327443,17,269340302295581383,1,3,1092),(327463,17,213923339225293619,1,3,1121),(327469,17,89533598332443641,1,3,2081),(327473,17,203366721986054869,1,3,2082),(327479,17,393453991862959843,1,3,2083),(327493,16,668849759217321089,1,3,1058),(327499,16,537761864692585775,1,3,1062),(327529,16,491535291862559741,1,3,1058),(327553,16,562940902606217285,1,3,1089),(327557,16,275673925908803905,1,3,2084),(327583,16,90163616693001755,1,3,2081),(327619,16,109179702751707095,1,4,35873),(327647,16,78917519912019163,1,3,2082),(327667,16,324071975701085543,1,3,1058),(327689,16,277075346206455517,1,3,4161),(327707,16,158294331226827679,1,3,1090),(327737,16,122984486712134125,1,3,2113),(327739,16,296835299389260287,1,3,4129),(327757,16,564173146697479001,1,3,1089),(327779,16,671575381195149751,1,3,2082),(327799,16,106712845476994211,1,3,2081),(327809,16,652376397493492549,1,2,98),(327823,16,128979436534298219,1,3,2081),(327827,16,27531362589952327,1,3,1122),(327829,16,423722812048103537,1,3,1089),(327869,16,151645149767365033,1,3,2083),(327889,16,26366134530910901,1,3,1058),(327917,16,164532938703483193,1,3,2082),(327953,16,302456421608042869,1,3,1122),(327967,16,369495492417077915,1,3,1089),(327983,16,637091133442434379,1,2,97)]
def pmLateBlock314983_19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(328037,16,72450624737225953,1,3,1090),(328067,16,65839185247093015,1,3,1093),(328093,16,138766546275613769,1,3,1153),(328103,16,282478218853231795,1,3,1092),(328109,16,586774906321143673,1,3,2083),(328127,16,276803312993930107,1,3,2082),(328129,16,584762008362595589,1,2,33),(328177,16,337088812534826261,1,3,1058),(328213,16,106929061320223985,1,3,1089),(328243,16,401965687832635943,1,3,1089),(328249,16,655224808326180845,1,2,35),(328277,16,240672432634396081,1,3,2113),(328283,16,345079220020831327,1,3,1154),(328303,16,482292990007143179,1,3,2081),(328327,16,108502374893939795,1,3,2081),(328333,16,429212271353287193,1,3,1089),(328373,16,218051371773572305,1,3,1091),(328379,16,121603522154681215,1,3,1094),(328397,16,416688571772379865,1,3,1092),(328429,16,103787185743596345,1,3,4129),(328439,16,291357147961802275,1,3,4161),(328513,16,536880739105656197,1,2,34),(328519,16,589189632647407763,1,2,35),(328543,16,662528229597164891,1,2,33),(328579,16,562088232635405591,1,2,33),(328589,16,480675526320853273,1,3,1091),(328619,16,652396265716110415,1,2,35),(328633,16,516843263898892397,1,3,1121),(328639,16,568499792560424315,1,2,33),(328667,15,494413012226639071,1,3,1090),(328687,15,589823372194498955,1,2,33),(328753,15,391543286796046805,1,3,2081),(328787,15,167555329478915719,1,3,4130),(328789,15,219499801554422705,1,3,1059),(328813,15,27397596032948153,1,3,1060),(328829,15,194909537392901353,1,3,2113),(328837,15,367298386325735489,1,3,1089),(328849,15,676251972654702581,1,2,97),(328883,15,622747230001993639,1,2,34),(328897,15,658928491610088965,1,2,35),(328919,15,600989683630116547,1,2,65)]
def pmLateBlock314983_20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(329009,15,556959753722297557,1,3,3137),(329027,15,143824668423315031,1,3,2082),(329053,15,290244388186712969,1,3,1058),(329059,15,388574354913683639,1,3,1058),(329083,15,282914240533385663,1,3,3105),(329089,15,459488860208726597,1,3,1089),(329123,15,524348131817327479,1,2,97),(329143,15,587624308421760611,1,2,34),(329167,15,21747317428602923,1,3,1089),(329177,15,551240211222648781,1,2,34),(329207,15,292432955745504547,1,3,1122),(329209,15,332578161453764909,1,3,1121),(329233,15,509396105484818549,1,2,97),(329243,15,255494047729559455,1,3,1091),(329257,15,456456651568778813,1,3,2081),(329269,15,268820312298792785,1,3,1059),(329293,15,124038484812831065,1,3,2081),(329297,15,437827546420076341,1,2,66),(329299,15,22307909513120903,1,3,2081),(329317,15,108169156987496417,1,3,1121),(329333,15,39606523182276625,1,3,1091),(329347,15,244303558145091095,1,3,2081),(329387,15,611784278102588239,1,2,34),(329419,15,417307355099188655,1,3,5153),(329473,15,151530453073992389,1,3,2081),(329489,15,601118371025699701,1,2,97),(329503,15,357058244281998491,1,3,1058),(329557,15,418049157623748785,1,2,65),(329587,15,239415786770356199,1,3,4129),(329627,15,322104291867176479,1,3,6209),(329629,15,443376446358745673,1,2,33),(329639,15,625804197844938931,1,2,97),(329657,15,397731692787084397,1,2,129),(329663,15,343687818952159099,1,2,98),(329677,15,86384643368562137,1,3,2081),(329683,15,661783629453978887,1,2,34),(329717,15,19773412207964305,1,3,2113),(329723,15,44133120837527359,1,3,2145),(329773,15,331548618048919289,1,2,97),(329779,15,505599081469631015,1,2,35),(329789,15,295119273225525289,1,3,1122),(329803,15,155945225348716079,1,3,1058),(329863,15,382569211629777491,1,2,33),(329867,15,699106566991021807,1,2,161),(329873,15,455390646127352821,1,2,34),(329899,15,382938013176078671,1,2,129),(329947,15,166361771985390047,1,3,1153),(329957,14,449656065962453857,1,2,161),(329969,14,504440614911525397,1,2,66),(329977,14,201673183234155053,1,3,2081),(329993,14,501527333942082013,1,2,35),(329999,14,496898634132617707,1,2,66)]
def pmLateBlock314983_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(330017,14,502133822555802661,1,2,34),(330019,14,591455669653913591,1,2,34),(330047,14,350316156998292475,1,3,2084),(330053,14,111212793986592385,1,3,1091),(330067,14,614608808246935943,1,2,34),(330097,14,155435742085119893,1,3,1058),(330103,14,6298449698599331,1,3,3105),(330133,14,530032895957081969,1,2,97),(330139,14,658825431889028639,1,2,33),(330167,14,65127142929167971,1,3,1090),(330199,14,5688911894427587,1,3,1089),(330203,14,302221838849449183,1,3,1093),(330217,14,370151437218500477,1,3,2081),(330227,14,641690724800422759,1,2,66),(330229,14,76849010562956945,1,3,1089),(330287,14,443380704884426827,1,2,193),(330313,14,155594546313021341,1,3,3105),(330329,14,361980570722044237,1,3,5185),(330347,14,54837040926127759,1,3,4130),(330383,14,183986233170325099,1,3,1154),(330389,14,489453999927792241,1,2,98),(330409,14,497294064856240061,1,2,34),(330413,14,508167644524178041,1,2,66),(330427,14,316474315848627071,1,3,1089),(330433,14,272476500284590085,1,2,35),(330439,14,624045978885739283,1,2,65),(330469,14,237774598517440865,1,3,1089),(330509,14,560013746266836889,1,2,97),(330557,14,622843677652750633,1,2,34),(330563,14,197633153474758231,1,3,1090),(330587,14,596739780325673311,1,2,34),(330607,14,511395468433499147,1,2,33),(330623,14,360309396297592507,1,2,34),(330643,14,476833555942858823,1,2,65),(330679,14,513051472126966883,1,2,33),(330683,14,493636188627417727,1,2,129),(330689,14,658051483337327365,1,2,35),(330697,14,504177746070153245,1,2,33),(330703,14,354049111652588075,1,2,35),(330719,14,284601812530790107,1,2,66),(330749,14,429852934719423337,1,2,66),(330767,14,48384887055532267,1,3,2241),(330787,14,136560357924931319,1,3,1089),(330823,14,425063602368208787,1,2,97),(330839,14,89127513205643587,1,3,1090),(330853,14,19869821765064161,1,3,1058),(330857,14,639002437837865725,1,2,65),(330859,14,378457885593448079,1,2,34),(330887,14,563741966450974291,1,2,66),(330899,14,641597956769596231,1,2,225),(330907,14,702914193545311007,1,2,33),(330917,14,689034245474132641,1,2,34),(330943,14,56303256589359227,1,3,1058),(330983,14,279831386425920115,1,2,35),(330997,14,24610534685474705,1,3,1061)]
def pmLateBlock314983_22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(331013,14,207494132913659329,1,2,34),(331027,14,287507613997992647,1,2,34),(331043,14,219211190426842615,1,2,67),(331063,14,104168131677089507,1,3,1058),(331099,14,427295701935944543,1,2,65),(331127,14,299298996735972259,1,2,65),(331147,14,61928072479123439,1,3,3105),(331153,14,578364927775179509,1,2,97),(331159,14,457476562017109763,1,2,35),(331183,14,361619770183032011,1,2,33),(331207,14,426462907648480787,1,2,34),(331217,14,667577906955966901,1,2,65),(331249,14,462876983285377301,1,2,33),(331259,14,15415162334071615,1,3,5155),(331277,14,664255144784880793,1,2,65),(331307,14,397449824584375759,1,2,66),(331319,14,385713073593017827,1,2,65),(331333,14,608011658235250049,1,2,34),(331337,14,606291513266627485,1,2,35),(331349,14,612546493396626865,1,2,68),(331369,14,60321763754518781,1,3,2081),(331399,14,685473597217325651,1,2,97),(331489,13,82980836717756261,1,3,1121),(331519,13,160464869257048379,1,3,1058),(331523,13,373819635836217751,1,2,34),(331537,13,546972615933348725,1,2,33),(331543,13,590690709240752003,1,2,33),(331547,13,583525824619122847,1,2,162),(331553,13,523373556858883621,1,2,34),(331579,13,595276943512618751,1,2,97),(331589,13,577448766312512641,1,2,97),(331603,13,339514844087205767,1,2,34),(331609,13,522342330282688589,1,2,34),(331613,13,583146606649191817,1,2,34),(331663,13,629935492518920555,1,2,33),(331693,13,3068588302593401,1,3,1089),(331697,13,648010380062042197,1,2,98),(331739,13,110292705205960927,1,3,3137),(331753,13,202303804759826813,1,2,35),(331769,13,607157629439319853,1,2,36),(331777,13,248628121970355653,1,2,65),(331819,13,198391146098638799,1,2,34),(331883,13,241401749469808783,1,2,65),(331889,13,16616600616234133,1,3,2083),(331897,13,283582015904910509,1,2,65),(331907,13,173276254701432343,1,2,66),(331909,13,384763411100206145,1,2,36),(331937,13,246365639691208357,1,2,34),(331943,13,404373733922959795,1,2,68),(331957,13,693111924424948433,1,2,33),(331967,13,203253989067011707,1,2,97),(331973,13,60689457362493697,1,3,2082),(331999,13,350126784013679579,1,2,33)]
def pmLateBlock314983_23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(332009,13,363848454887208061,1,2,97),(332069,13,501756331422079009,1,2,130),(332099,13,314665110057504343,1,2,67),(332117,13,380926109578720945,1,2,67),(332147,13,64566684437605351,1,3,1090),(332159,13,14214441961855675,1,3,3137),(332183,13,209497639921547011,1,2,34),(332203,13,301759924606630991,1,2,33),(332219,13,40288897443171967,1,3,3137),(332273,13,285075506210116885,1,2,68),(332287,13,62721365227934267,1,2,33),(332303,13,413258156328969451,1,2,65),(332309,13,64206097134926065,1,3,1091),(332317,13,218675237272106441,1,2,65),(332393,13,636825551150214397,1,2,130),(332399,13,237551095376109835,1,2,35),(332447,13,278623541298794779,1,2,66),(332467,13,232328136577862567,1,2,33),(332477,13,378424688611907497,1,2,98),(332489,13,592138714025424157,1,2,34),(332509,13,303032419029472265,1,2,35),(332513,13,66756989528189797,1,3,1122),(332567,13,123157512637128067,1,2,161),(332569,13,690627520299016589,1,2,129),(332573,13,390261341337994441,1,2,34),(332617,13,603157962206106269,1,2,65),(332623,13,397603771572070571,1,2,34),(332687,13,116534282202725227,1,2,98),(332699,13,320741060444132383,1,2,65),(332729,13,41608252260655213,1,2,35),(332743,13,487779324938616851,1,2,65),(332749,13,250295729866592729,1,2,97),(332803,13,706120352127167639,1,1,1),(332873,13,557767745860619677,1,2,34),(332887,13,633506844446212931,1,2,65),(332903,13,631906268668868851,1,1,2),(332933,13,532516277268804673,1,2,35),(332947,13,61885036572368711,1,2,34),(332987,13,241180938575656831,1,2,66),(332989,13,557723786232573353,1,2,35),(332993,13,430327718201792005,1,2,68)]
def pmLateBlock314983_24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(333023,13,617816426680796635,1,2,35),(333029,13,298363898322512737,1,2,66),(333049,13,2716243458776621,1,2,33),(333097,12,163678138847433533,1,2,65),(333107,12,677322260405394727,1,2,34),(333139,12,462675257423546759,1,2,33),(333197,12,698590518958553881,1,2,66),(333209,12,675628870516131085,1,2,35),(333227,12,276665195870300239,1,2,66),(333233,12,564453762310642261,1,2,34),(333253,12,605409638956598273,1,2,36),(333269,12,344998729757408305,1,2,65),(333283,12,441918083152236599,1,2,34),(333287,12,65320000173798259,1,2,65),(333323,12,283583204485444975,1,2,65),(333337,12,342210157069984397,1,2,34),(333349,12,307942971392867105,1,2,33),(333367,12,338475346752764387,1,2,34),(333419,12,178727260096239247,1,2,66),(333427,12,280238068673394407,1,2,33),(333433,12,649750773133641389,1,2,34),(333449,12,266015993502486109,1,2,34),(333457,12,528054972063872501,1,2,34),(333479,12,335972661664028083,1,2,36),(333493,12,448621317410172113,1,2,65),(333497,12,67824168328534381,1,3,2082),(333503,12,445757382812635771,1,2,65),(333517,12,705139219272385241,1,2,34),(333533,12,164077282881516553,1,2,35),(333539,12,12384284550728503,1,2,65),(333563,12,543791235998388799,1,2,97),(333589,12,20740716149255153,1,2,65),(333623,12,695045293656567523,1,1,3),(333647,12,594681830401257643,1,2,66),(333673,12,239547746813692925,1,2,39),(333679,12,113942814237275147,1,2,33),(333713,12,21560477013672181,1,3,4130),(333737,12,314240489180460733,1,2,34),(333757,12,616503020140492457,1,2,33),(333769,12,254931392508122141,1,2,97),(333779,12,526016344924183303,1,2,67),(333787,12,94240542295088351,1,2,65),(333793,12,684807414982464101,1,1,2),(333857,12,114257395367837989,1,2,65),(333923,12,630346228955397559,1,2,162),(333959,12,339273846494282323,1,2,68),(333973,12,36751458705988721,1,2,33),(333989,12,19312977528029857,1,2,66),(333997,12,206826544491126905,1,2,36)]
def pmLateBlock314983_25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(334043,12,615992051770485727,1,2,97),(334049,12,689084691796544869,1,1,2),(334057,12,249141871234133117,1,2,34),(334093,12,429998058441002393,1,2,37),(334099,12,166295709835599047,1,2,34),(334127,12,208311773705888587,1,2,98),(334133,12,382630250441159761,1,2,65),(334157,12,190160883327240793,1,2,65),(334177,12,460100553157708517,1,2,33),(334183,12,240765917327026163,1,2,65),(334189,12,442017491975732921,1,2,33),(334199,12,590500737155851171,1,2,129),(334247,12,711091397041702579,1,1,2),(334289,12,265022265124638133,1,2,70),(334297,12,566831735704036301,1,1,1),(334319,12,132307168589539723,1,2,35),(334379,12,210394792348004815,1,2,65),(334387,12,96732538181262887,1,2,97),(334393,12,339690611497562093,1,2,65),(334403,12,101807472982232407,1,2,130),(334423,12,606669668883004739,1,2,97),(334427,12,161883667869099103,1,2,34),(334429,12,497396277908273801,1,2,97),(334487,12,55101150921763843,1,2,34),(334493,12,298775558188588873,1,2,67),(334507,12,358086408609150287,1,2,33),(334513,12,179945366711415125,1,2,33),(334547,12,13526151158842375,1,2,67),(334549,12,121888898910408497,1,2,33),(334603,12,212289682807350383,1,2,33),(334619,12,205405601568907423,1,2,67),(334637,12,583835054405353465,1,1,3),(334667,12,322130989670132527,1,2,129),(334693,12,260205456343834337,1,2,97),(334717,12,295058564770393577,1,2,34),(334753,12,488376911765139365,1,1,1),(334759,12,74933533297866419,1,2,34),(334787,12,128551751645526487,1,2,34),(334793,12,111827330447452189,1,2,162),(334843,12,294138577168074047,1,2,33),(334877,12,452911698199930825,1,1,3),(334889,12,660585757291358269,1,1,2),(334897,12,356850669088000469,1,2,65),(334963,11,560869898490441959,1,2,97),(334973,11,410041770634382569,1,2,34),(334987,11,305252878591509743,1,2,33)]
def pmLateBlock314983_26 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(335009,11,443335195960863397,1,2,34),(335029,11,227314232602667729,1,2,34),(335033,11,228028521052681069,1,2,34),(335047,11,619852066215486227,1,1,2),(335057,11,697754625030360757,1,1,2),(335089,11,389549067173576213,1,2,65),(335107,11,602981588895338903,1,2,34),(335113,11,334171543204048349,1,2,97),(335117,11,100703601407668633,1,2,66),(335123,11,666328612271227591,1,1,2),(335149,11,266887001728221689,1,2,34),(335173,11,185435140135640705,1,2,33),(335207,11,241466163645693427,1,2,98),(335213,11,671740361110140601,1,1,2),(335249,11,525115631257080565,1,2,65),(335299,11,89681114770792919,1,2,97),(335323,11,654372759467968223,1,1,1),(335347,11,684177462544936295,1,1,3),(335383,11,619362983779902083,1,1,1),(335417,11,102334229596881901,1,2,34),(335429,11,155182983514128769,1,2,34),(335449,11,689840611652222285,1,1,3),(335453,11,362884494639560329,1,2,34),(335459,11,311640840498641335,1,2,67),(335473,11,561461898460411541,1,1,1),(335477,11,586787478432284689,1,1,2),(335507,11,607971118336322887,1,1,1),(335519,11,260655133861744411,1,2,34),(335527,11,253898327528788403,1,2,34),(335557,11,123777637269419777,1,2,97),(335579,11,525327631211673055,1,2,35),(335633,11,80184144303647605,1,2,37),(335653,11,17378160038329889,1,2,34),(335663,11,71830099245230923,1,2,40),(335669,11,446016099785213521,1,2,34),(335689,11,396768003766812317,1,2,65),(335719,11,235488835924024307,1,2,34),(335729,11,418255339657339285,1,2,35),(335743,11,195230706098031803,1,2,65),(335747,11,136596884855852311,1,2,65),(335807,11,291967439383198075,1,2,37),(335809,11,378525162054295301,1,2,129),(335843,11,169762257403378231,1,2,66),(335857,11,9204396313411349,1,2,33),(335879,11,490636626265820371,1,1,2),(335893,11,368282443868061425,1,2,35),(335897,11,393595871372800141,1,2,66),(335953,11,527642972507823413,1,1,1),(335957,11,615239505809045425,1,1,1),(335999,11,321018451375636411,1,2,34)]
def pmLateBlock314983_27 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(336059,11,117902815042697599,1,2,97),(336079,11,153999976944046379,1,2,193),(336103,11,498681926323626611,1,1,1),(336143,11,464225562692130283,1,1,1),(336157,11,379824721316030153,1,2,65),(336163,11,466966802699477495,1,1,4),(336199,11,125562043087969427,1,2,33),(336223,11,555211125658561883,1,1,1),(336227,11,163467156206035639,1,2,66),(336247,11,21086435745715619,1,2,65),(336263,11,363052409031021907,1,2,34),(336307,11,627839226178424999,1,1,1),(336317,11,366781693912043689,1,2,65),(336353,11,141354836666409061,1,2,66),(336373,11,136714567321506449,1,2,34),(336397,11,612553025361628313,1,1,1),(336403,11,619744472310574535,1,1,3),(336419,11,168349983435122935,1,2,65),(336437,11,288417783630611281,1,2,65),(336499,11,341428660916947175,1,2,36),(336503,11,636223889211053731,1,1,1),(336527,11,245136246101680747,1,2,34),(336529,11,288722908550298101,1,2,33),(336563,11,671976667968429991,1,1,2),(336577,11,363694589894332421,1,2,34),(336587,11,337510968056017327,1,2,34),(336593,11,170294157689745589,1,2,34),(336599,11,376107435428360899,1,1,1),(336613,11,425046901536255329,1,1,1),(336643,11,564187251966663575,1,1,1),(336649,11,274362765296441309,1,2,34),(336653,11,357293914048268185,1,2,36),(336667,11,544691071141557407,1,1,2),(336683,11,619671129415604431,1,1,2),(336689,11,179431359410116309,1,2,97),(336703,11,699677027955503099,1,1,2),(336727,11,510916095083763779,1,1,1),(336767,11,342490260462145723,1,2,34),(336769,11,431053087730035781,1,1,1),(336773,11,41951776813318465,1,2,67),(336793,11,122396510636085005,1,2,36),(336803,11,617071056965792119,1,1,2),(336823,11,525227354573450339,1,1,1),(336829,11,595516093517122217,1,1,1),(336857,11,71075295837090253,1,2,34),(336863,11,587378063199027931,1,1,1),(336887,11,332096101763972899,1,1,2),(336899,11,227602925233353367,1,2,34),(336929,11,400115031638549797,1,1,2),(336977,11,624493267421759797,1,1,2),(336983,11,127563203416549699,1,2,97),(336989,11,568787428370462857,1,1,1)]
def pmLateBlock314983_28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(337013,11,459333710526631441,1,1,2),(337039,11,379553134694366315,1,1,3),(337049,11,456235910443123213,1,1,4),(337069,11,145420159669166201,1,2,34),(337097,11,495659625551409949,1,1,1),(337153,11,102588841590654149,1,2,129),(337189,10,320329127311929377,1,2,33),(337213,10,274382055622285097,1,2,34),(337217,10,451050802290156421,1,2,66),(337223,10,16735678471648915,1,2,65),(337277,10,267418010611430377,1,2,97),(337279,10,401283711759209147,1,2,33),(337283,10,9826163449549591,1,2,65),(337313,10,575620759038533029,1,1,1),(337327,10,187962135273895115,1,2,33),(337339,10,309345635139501695,1,2,33),(337343,10,368371630010931067,1,2,97),(337349,10,710405281799245825,1,1,1),(337369,10,464051403771183053,1,1,4),(337397,10,243370352358471313,1,2,34),(337427,10,477397285748329927,1,1,1),(337453,10,518390745853918457,1,1,1),(337487,10,620996648691439531,1,1,2),(337489,10,657427148156722997,1,1,1),(337517,10,657412604592867769,1,1,1),(337529,10,89488465449576109,1,2,34),(337537,10,359247774305754437,1,1,1),(337543,10,542971483163730515,1,1,3),(337607,10,378052017694530835,1,1,3),(337609,10,473628283316080925,1,1,1),(337627,10,259035185510875103,1,2,65),(337633,10,276248770508719973,1,2,33),(337669,10,506246006773673921,1,1,1),(337697,10,142670788013913637,1,2,161),(337759,10,11809809568071515,1,2,35),(337817,10,490393714823535373,1,1,1),(337837,10,54971222943274361,1,2,33),(337853,10,240478318817220265,1,2,35),(337859,10,27231098954499031,1,2,34),(337867,10,182791963075688111,1,2,34),(337873,10,352422905148655541,1,2,65),(337903,10,437937281822936459,1,1,1),(337907,10,254722880502038887,1,2,34),(337949,10,688109413973863369,1,1,2),(337957,10,103831218352885025,1,2,35),(337969,10,695529532367482325,1,1,1),(337973,10,393462363577307473,1,2,67),(337999,10,544932493298863019,1,1,1)]
def pmLateBlock314983_29 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(338027,10,57186487386684559,1,2,34),(338119,10,536358300604731155,1,1,1),(338137,10,422544631917383885,1,1,1),(338153,10,229642689757961341,1,2,34),(338159,10,146847572965360267,1,2,65),(338167,10,471255926191084067,1,1,2),(338183,10,47088877893910483,1,2,35),(338197,10,659928269941610993,1,1,1),(338203,10,641514129742269599,1,1,1),(338207,10,35905039541651611,1,2,34),(338237,10,383800624643324713,1,1,2),(338263,10,622548750368711747,1,1,1),(338267,10,252647176850216287,1,1,2),(338279,10,118242202652418547,1,2,66),(338287,10,95102361779380235,1,2,33),(338293,10,133273079064234257,1,2,34),(338309,10,698763029313407809,1,1,1),(338323,10,596257325156952647,1,1,2),(338347,10,693799539230841935,1,1,1),(338369,10,192881335892405509,1,2,97),(338383,10,591865280106790955,1,1,1),(338389,10,190183112879377457,1,2,34),(338407,10,76691571104111987,1,2,129),(338413,10,506088253398926393,1,1,1),(338449,10,317247338566292597,1,1,2),(338473,10,383428561841783357,1,1,1),(338497,10,688950187476667013,1,1,2),(338543,10,206377697136343819,1,2,97),(338567,10,126180212175190099,1,2,34),(338573,10,658713063532718617,1,1,2),(338579,10,36034322419611463,1,2,65),(338609,10,76025365816131925,1,2,35),(338659,10,479013592377993527,1,1,1),(338669,10,643542295340889913,1,1,3),(338683,10,574380114975669311,1,1,1),(338687,10,702074046448496443,1,1,2),(338707,10,189480826298320583,1,2,33),(338747,10,513894903180720895,1,1,4),(338753,10,360230599839663493,1,1,1),(338777,10,160169804041370701,1,2,66),(338803,10,422451400659190247,1,1,1),(338839,10,454282648290052355,1,1,4),(338867,10,644322791997467815,1,1,1),(338893,10,580527556050030041,1,1,1),(338909,10,704337368475324169,1,1,1),(338959,10,320114030891035883,1,1,3),(338993,10,37907608494397909,1,2,97),(338999,10,648453467152293859,1,1,1)]
def pmLateBlock314983_30 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(339023,10,33515160192390571,1,2,66),(339049,10,173971397086178045,1,2,37),(339103,10,345231477048439067,1,1,1),(339107,10,439015830187931767,1,1,2),(339127,10,598892464157922659,1,1,2),(339139,10,616433339106894551,1,1,1),(339173,10,436279455226058593,1,1,5),(339187,10,61007238799559783,1,2,34),(339223,10,458689325516892035,1,1,1),(339239,10,395816975096234803,1,1,4),(339247,10,619365898770565451,1,1,1),(339257,10,722909340046520557,1,1,2),(339289,10,171018038881356365,1,2,35),(339307,10,294047740982007695,1,1,1),(339323,10,639866135422364095,1,1,3),(339373,10,722306524124622713,1,1,1),(339413,10,670247329198488625,1,1,1),(339433,10,182194105939422077,1,1,1),(339467,10,690146902247508847,1,1,2),(339517,10,65700693752034857,1,2,34),(339527,10,372333356879491987,1,1,1),(339539,10,180675843840976519,1,2,129),(339583,10,701036274730606523,1,1,1),(339589,10,583457316517212737,1,1,1),(339617,10,361400070642110629,1,1,1),(339637,10,320018372220226769,1,1,1),(339649,10,405159889543959557,1,1,2),(339653,10,602440211332200193,1,1,3),(339659,10,209380395707838895,1,1,1),(339673,10,232800183707194061,1,1,2),(339679,10,145161713344238555,1,2,65),(339707,10,235169682677311039,1,1,2),(339727,10,362106599791024619,1,1,2),(339749,9,625414942225738273,1,1,4),(339769,9,487106019342548717,1,1,1),(339799,9,309785667044449859,1,1,2),(339817,9,279134243161121789,1,1,2),(339827,9,62831398155255271,1,2,66),(339839,9,146058104210081467,1,2,65),(339863,9,135304819053966595,1,2,35),(339887,9,435175646487007435,1,1,1),(339943,9,303937646752149875,1,1,3),(339959,9,474240066660968227,1,1,1)]
def pmLateBlock314983_31 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(340007,9,218144351703138355,1,2,35),(340027,9,242971822325088767,1,2,97),(340037,9,516844542399788929,1,1,1),(340049,9,320471932126121269,1,1,1),(340057,9,446074615531070285,1,1,4),(340063,9,311821807394395739,1,1,1),(340073,9,20559464481529597,1,2,97),(340079,9,74646015828151051,1,2,98),(340127,9,484190253725838619,1,1,1),(340129,9,642809609253406373,1,1,1),(340169,9,695367466937370397,1,1,1),(340183,9,630978610765322435,1,1,1),(340237,9,70552702102556057,1,2,129),(340267,9,302024919758566607,1,1,2),(340283,9,81345356681714431,1,2,66),(340297,9,73742327498964125,1,2,33),(340337,9,713061223724562325,1,1,7),(340339,9,293465834063227367,1,1,2),(340387,9,10894000890113399,1,2,34),(340393,9,633936870964487357,1,1,2),(340409,9,32904278566752877,1,2,65),(340429,9,612115790379097049,1,1,1),(340447,9,304602032736730331,1,1,1),(340477,9,193690099797382505,1,2,65),(340519,9,503530176526012979,1,1,2),(340559,9,261863606057463211,1,1,1),(340573,9,650087117412739721,1,1,1),(340577,9,225050647376915941,1,1,2),(340583,9,441797248831831795,1,1,3),(340619,9,201465504518038255,1,1,3),(340633,9,219094172047074317,1,1,1),(340643,9,157828870188866167,1,2,97),(340657,9,132075551931119957,1,2,33),(340687,9,521022126904887083,1,1,1),(340693,9,589059997579771697,1,1,1),(340709,9,410595391003885921,1,1,2),(340723,9,628616015366279783,1,1,1),(340757,9,607220968288347121,1,1,2),(340777,9,115169130444795197,1,2,34),(340787,9,704395477837113127,1,1,2),(340793,9,76938107553671917,1,2,97),(340819,9,75253721254513031,1,2,97),(340849,9,404530432071130517,1,1,1),(340877,9,642607372212998425,1,1,4),(340889,9,688934073653714701,1,1,2),(340897,9,474418655067101093,1,1,1),(340903,9,302994942819132083,1,1,1),(340909,9,573188961764619641,1,1,2),(340913,9,623632184348759125,1,1,3),(340927,9,380488489341133691,1,1,1),(340933,9,95306729174577665,1,2,65),(340937,9,2709033506103325,1,2,69),(340939,9,235587542039101103,1,1,1),(340979,9,336687761430101863,1,1,4)]
def pmLateBlock314983_32 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(341017,9,561818506714207373,1,1,1),(341057,9,448230741614106757,1,1,2),(341059,9,46455626479658327,1,2,34),(341063,9,645982567847955859,1,1,1),(341087,9,382051989095818843,1,1,1),(341123,9,323513578964212759,1,1,2),(341179,9,452586196498620287,1,1,2),(341203,9,595781137673187335,1,1,5),(341219,9,278398695935996215,1,1,4),(341227,9,37759100861657615,1,2,33),(341233,9,588358477969376789,1,1,2),(341269,9,97302140038767089,1,1,2),(341273,9,674465601675425677,1,1,2),(341287,9,394263645207925043,1,1,1),(341303,9,8319110432772835,1,2,65),(341323,9,152539480500035375,1,1,1),(341333,9,440015039038749361,1,1,2),(341339,9,316933441228228447,1,1,2),(341347,9,449316152475657911,1,1,1),(341357,9,120952750048835257,1,2,34),(341423,9,406520010469145803,1,1,1),(341443,9,590213860465798103,1,1,3),(341459,9,12429351161140999,1,2,34),(341477,9,531972859602089569,1,1,2),(341507,9,679836866420150935,1,1,7),(341543,9,305221294474273843,1,1,3),(341557,9,611622200352896849,1,1,1),(341569,9,322752787162238597,1,1,1),(341597,9,143750022079387273,1,1,1),(341603,9,450423663716032951,1,1,2),(341617,9,667505499261906581,1,1,2),(341623,9,228723805946477219,1,1,1),(341647,9,423910735839178859,1,1,1),(341687,9,714129203814694243,1,1,1),(341729,9,245257399549187941,1,1,1),(341743,9,111391675474750091,1,1,1),(341749,9,150728172557497745,1,1,3),(341773,9,690986769495023513,1,1,3),(341777,9,175430862098084725,1,1,3),(341813,9,673019723392603729,1,1,2),(341827,9,200563077248038487,1,1,1),(341863,9,286661372745269747,1,1,2),(341879,9,264709840062880675,1,1,3),(341927,9,435182441944607923,1,1,2),(341947,9,705934840226266751,1,1,1),(341953,9,552135938401773317,1,1,2),(341959,9,411690439421831699,1,1,1),(341963,9,306660209752244911,1,1,2),(341983,9,122751428203090139,1,1,1)]
def pmLateBlock314983_33 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(342037,9,374200789031798513,1,1,1),(342047,9,8587911120989083,1,1,2),(342059,9,52641357769683919,1,1,2),(342073,9,715127192156613101,1,1,1),(342107,9,141558107496224863,1,1,2),(342143,9,199175335510283707,1,1,2),(342179,9,547807533935043703,1,1,5),(342187,9,23736991447291727,1,1,1),(342197,9,231239454116607697,1,1,2),(342233,9,317848261741412557,1,1,1),(342239,9,309959399343899611,1,1,2),(342257,9,37544595691397653,1,2,65),(342283,9,574540950682591343,1,1,3),(342299,9,647592353997548191,1,1,2),(342319,9,356702174924373323,1,1,3),(342337,9,722798199635099525,1,1,1),(342347,9,336232470096827695,1,1,4),(342359,9,402885731873862211,1,1,2),(342373,9,356273830319013089,1,1,1),(342379,9,62789320733699471,1,1,2),(342389,9,639147485056120081,1,1,1),(342449,9,557463677671208533,1,1,1),(342467,9,14072659417405399,1,2,34),(342527,9,421428732233386555,1,1,3),(342569,9,213328464251116093,1,1,1),(342593,9,399035695131622021,1,1,2),(342599,9,21419610564394387,1,1,2),(342607,9,542670975183009707,1,1,1),(342647,9,519989888198503075,1,1,1),(342653,9,117429395941798633,1,1,4),(342659,9,463871901296221207,1,1,1),(342673,9,340710441187574261,1,1,1),(342697,9,142677539435347901,1,1,1),(342733,9,262497915398077145,1,1,1),(342757,9,718901380871068001,1,0,0),(342799,9,606468100173642731,1,1,1),(342803,9,364329113297524423,1,1,3),(342863,8,220673527540524715,1,1,3),(342869,8,709952313299980465,1,1,3),(342899,8,110931725452800487,1,1,2),(342929,8,458899134392487157,1,1,2),(342949,8,529919853032703905,1,1,5),(342989,8,620528961056077273,1,1,3)]
def pmLateBlock314983_34 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(343019,8,708752727875848975,1,1,3),(343037,8,464337033641083753,1,1,1),(343073,8,120101886950731045,1,1,3),(343087,8,60958609462352459,1,2,65),(343153,8,13027538404565141,1,1,1),(343163,8,467080762277714623,1,1,1),(343177,8,187467816650172509,1,1,1),(343193,8,398026676713007629,1,1,2),(343199,8,133320209119251739,1,1,2),(343219,8,97013731724375975,1,2,33),(343237,8,474374786688123137,1,1,2),(343243,8,486032582200294319,1,1,2),(343289,8,621918366255070765,1,1,1),(343303,8,80719385898487763,1,2,35),(343307,8,341191670374534255,1,1,1),(343313,8,153869975202641269,1,1,1),(343327,8,36479748385655963,1,1,1),(343333,8,530354755689122849,1,1,1),(343373,8,659274260137356889,1,1,2),(343423,8,522687802814163131,1,1,1),(343433,8,435196175141012317,1,1,2),(343489,8,296153605666507013,1,1,1),(343517,8,274486384652541193,1,1,2),(343529,8,229183792954278781,1,1,2),(343543,8,160492792793446691,1,1,1),(343559,8,550415624360153299,1,1,1),(343579,8,663253615414039967,1,1,1),(343627,8,332170163061723695,1,1,1),(343639,8,577572559485909827,1,1,1),(343649,8,218298300650418661,1,1,2),(343667,8,373682614413039847,1,1,1),(343709,8,211358746382497609,1,1,2),(343727,8,76334650122215371,1,1,1),(343769,8,221248494063358669,1,1,2),(343787,8,78629058991418383,1,1,1),(343817,8,481412827944477661,1,1,2),(343823,8,682303249754056171,1,1,2),(343829,8,535191775127265265,1,1,3),(343913,8,352062176140291069,1,1,2),(343933,8,285744573206043113,1,1,3),(343943,8,121980618809239891,1,1,2),(343963,8,415042242824636447,1,1,1),(343997,8,5220353280781993,1,1,2)]
def pmLateBlock314983_35 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(344017,8,32405078773698485,1,2,65),(344039,8,267137441208466291,1,1,2),(344053,8,361767186859896977,1,1,2),(344083,8,283273004040333767,1,1,2),(344117,8,510847159941000529,1,1,2),(344153,8,616714659322819405,1,1,3),(344167,8,496490344623045875,1,1,1),(344173,8,194139638378681273,1,1,1),(344189,8,405205871613996265,1,1,3),(344207,8,457380309549897835,1,1,3),(344209,8,300226098469270517,1,1,1),(344213,8,477392533706359921,1,1,1),(344237,8,643549058052550777,1,1,2),(344243,8,683214259335885223,1,1,1),(344257,8,60770761106864645,1,1,1),(344263,8,142398031215291155,1,1,3),(344269,8,218806800207342809,1,1,1),(344273,8,462347073896938165,1,1,1),(344293,8,113399151665813345,1,1,1),(344327,8,531472762587851731,1,1,2),(344347,8,652788421331979935,1,1,1),(344353,8,148712683542074405,1,1,7),(344363,8,158854160916504271,1,1,2),(344417,8,315655808137732837,1,1,1),(344423,8,199178984185601011,1,1,2),(344453,8,472423278752301889,1,1,1),(344479,8,321326840174465051,1,1,2),(344483,8,671105974486774135,1,1,1),(344497,8,407452959261068885,1,1,1),(344543,8,135291963587283163,1,1,3),(344567,8,503819331001033507,1,1,1),(344587,8,275911552912430447,1,1,2),(344599,8,452875007863431299,1,1,1),(344629,8,289388141446966097,1,1,1),(344683,8,148492951692030095,1,1,3),(344719,8,515254521415331435,1,1,1),(344749,8,649919478128378489,1,1,2),(344753,8,723464446286539093,1,0,0),(344759,8,495741548424998755,1,1,1),(344797,8,262817696824730633,1,1,1),(344819,8,529920857207424103,1,1,3),(344843,8,143331808568661103,1,1,1),(344857,8,627539689126003085,1,1,1),(344873,8,357594163431535933,1,1,6),(344887,8,131530293982094051,1,1,2),(344893,8,491143737912492329,1,1,1),(344909,8,214234330034908249,1,1,2),(344917,8,147874535312261297,1,1,1),(344957,8,31589124468324841,1,1,2),(344959,8,151954314859158203,1,1,9),(344963,8,284265432497826583,1,1,3),(344969,8,729450374083648861,1,0,0),(344987,8,220739083961467423,1,1,2)]
def pmLateBlock314983_36 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(345019,8,118705371836674175,1,1,6),(345047,8,607774082883181507,1,1,2),(345067,8,283782489746563343,1,1,2),(345089,8,656135616725985733,1,0,0),(345109,8,666901262691514097,1,0,0),(345133,8,665999397864327929,1,0,0),(345139,8,9994601544810023,1,1,1),(345193,8,12580278137330429,1,1,2),(345229,8,90469984695227417,1,1,2),(345259,8,414992646298597199,1,1,1),(345263,8,86231565745947595,1,1,3),(345307,8,513284482872223199,1,1,2),(345329,8,458555462935823893,1,1,1),(345379,8,654194718888740855,1,1,5),(345413,8,513207450789592705,1,1,4),(345463,8,614287253462881187,1,1,1),(345473,8,133311236502635077,1,1,2),(345487,8,301837663405156715,1,1,1),(345517,8,581904253167905657,1,1,1),(345533,8,736770562861670569,1,0,0),(345547,8,13572941739830447,1,1,2),(345599,8,11429984811995707,1,1,2),(345607,8,278556373715707091,1,1,1),(345637,8,275471583310340897,1,1,1),(345643,8,352618059473557967,1,1,1),(345659,8,707933534415845887,1,0,0),(345673,8,390019801950086045,1,1,1),(345679,8,254071795207054763,1,1,1),(345707,8,696084628305325711,1,0,0),(345727,8,367736732684267963,1,1,1),(345733,8,624405754483729985,1,1,1),(345739,8,638563395031528175,1,0,0),(345749,8,90152540390041201,1,1,1),(345757,8,182619940619491145,1,1,3),(345769,8,353779227197629373,1,1,1),(345817,8,614248492252295885,1,1,3),(345823,8,488343870893263835,1,1,1),(345853,8,61260752193689705,1,1,6),(345869,8,723395771266669465,1,0,0),(345887,8,294736220328714907,1,1,1),(345889,8,691781619111130661,1,0,0),(345907,8,564753798611473703,1,1,1),(345923,8,563519988890916439,1,1,1),(345937,8,3472170998082101,1,1,1),(345953,8,266762695864009957,1,1,2),(345979,8,100803423464562623,1,1,9)]
def pmLateBlock314983_37 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(346013,8,506022653575552585,1,1,1),(346043,8,516714226101007999,1,1,1),(346079,8,546696983779746523,1,1,3),(346097,8,308818528387315477,1,1,2),(346117,8,177937800663133889,1,1,1),(346133,8,558258029131700977,1,0,0),(346139,8,601326559439570335,1,0,0),(346147,8,308633131310433527,1,1,1),(346169,8,460772893012267501,1,1,2),(346187,8,430969544678073391,1,1,2),(346217,8,46749156654012157,1,1,2),(346223,8,146273281544433931,1,1,1),(346259,8,268199872743783751,1,1,2),(346303,8,481777275420265595,1,1,1),(346309,8,205713820385360129,1,1,1),(346337,8,68575962235485541,1,1,2),(346349,8,714589557158965561,1,0,0),(346369,8,27268658998825157,1,1,1),(346373,8,682292650787751361,1,0,0),(346393,8,577314134685244301,1,0,0),(346397,8,44047136328409801,1,1,2),(346399,8,323125897309069979,1,1,1),(346429,8,458630253455650601,1,1,1),(346433,8,394079849668538245,1,1,3),(346439,8,725436936343340179,1,0,0),(346447,8,624180327665856683,1,0,0),(346453,8,687072188775230129,1,0,0),(346547,8,528410328081872551,1,0,0),(346553,8,386501977256323693,1,1,1),(346559,8,214775031822866299,1,1,1),(346589,7,390047511853182217,1,1,2),(346607,7,235949915411806603,1,1,2),(346639,7,715546610786839787,1,0,0),(346649,7,320152889691973261,1,1,2),(346657,7,343269022784374565,1,1,1),(346667,7,260667433914971599,1,1,1),(346699,7,471349208077178927,1,1,2),(346763,7,97116405769432303,1,1,3),(346793,7,35983159342905277,1,1,2),(346849,7,53569055740269413,1,1,3),(346867,7,629727422827535975,1,0,0),(346873,7,436648413553842221,1,1,1),(346877,7,560463661857366121,1,1,2),(346903,7,388609427145212291,1,1,1),(346933,7,188317574868609617,1,1,1),(346939,7,446287593259690751,1,1,1),(346943,7,230002953408339451,1,1,1)]
def pmLateBlock314983_38 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(347003,7,417098983275543487,1,1,2),(347057,7,373213036389067861,1,1,2),(347059,7,3724128506161319,1,1,2),(347063,7,185577474127919203,1,1,1),(347069,7,413689931620167337,1,1,2),(347099,7,233114119385014495,1,1,3),(347129,7,531037734122396461,1,1,1),(347143,7,726899759044552403,1,0,0),(347167,7,558829961083027355,1,0,0),(347177,7,134057857864900669,1,1,2),(347183,7,548124441276141643,1,1,4),(347197,7,66418061395510313,1,1,2),(347227,7,261439625815503455,1,1,3),(347233,7,184536079934114789,1,1,1),(347239,7,179536259938058483,1,1,1),(347287,7,646971212801850371,1,1,1),(347297,7,343058303661996709,1,1,2),(347317,7,555146888611124945,1,0,0),(347329,7,107451913428647429,1,1,1),(347359,7,140463877905764315,1,1,3),(347437,7,301059243629584889,1,1,1),(347443,7,559960351684957991,1,1,1),(347489,7,571597310412596965,1,0,0),(347513,7,156808298214257581,1,1,1),(347519,7,739248978812908219,1,0,0),(347533,7,301272595129152281,1,1,1),(347539,7,455997293888403527,1,1,1),(347563,7,545737700190390863,1,1,1),(347587,7,419082854927487959,1,1,1),(347609,7,335258280449701837,1,1,1),(347629,7,584089839704772665,1,0,0),(347707,7,533433285200477183,1,1,1),(347717,7,421746766799634817,1,1,2),(347729,7,324842469831407413,1,1,1),(347759,7,358488523066421515,1,1,3),(347773,7,304779836766583529,1,1,2),(347779,7,515136636316025879,1,0,0),(347813,7,538416671898481825,1,1,3),(347849,7,701624934694242589,1,0,0),(347899,7,191697969464262719,1,1,1),(347933,7,677705508101530825,1,0,0),(347959,7,693850161285935843,1,0,0),(347969,7,731310686260515205,1,0,0),(347983,7,705163581366643883,1,0,0),(347987,7,491080668297720199,1,1,2),(347989,7,190465018973263025,1,1,1),(347993,7,139809536533127245,1,1,3)]
def pmLateBlock314983_39 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(348017,7,689453884108472725,1,0,0),(348043,7,14198207358570479,1,1,1),(348053,7,65140977455027569,1,1,2),(348077,7,545680937107368313,1,0,0),(348149,7,738829678417824913,1,0,0),(348163,7,244009305809324183,1,1,3),(348217,7,734788641517515245,1,0,0),(348239,7,36604342454021035,1,1,4),(348247,7,536282909730843971,1,1,2),(348253,7,491768474900392073,1,1,1),(348259,7,526620489048953783,1,0,0),(348269,7,46257707815299001,1,1,2),(348287,7,546995925610542523,1,1,2),(348323,7,567131976583631479,1,0,0),(348353,7,356071414424168965,1,1,3),(348367,7,346356197503356203,1,1,2),(348389,7,497802050331968353,1,0,0),(348407,7,413854119212002339,1,1,1),(348437,7,525387343042568689,1,0,0),(348443,7,401608015006879903,1,1,3),(348457,7,79757344177645373,1,1,1),(348463,7,680390304265282379,1,0,0),(348487,7,722403692263752851,1,0,0),(348527,7,322344146979175435,1,1,1),(348547,7,177948839737853207,1,1,1),(348553,7,391750534161401693,1,1,1),(348563,7,391602051551951431,1,1,2),(348583,7,186047304286459571,1,1,1),(348617,7,477713588871156253,1,1,1),(348637,7,132257763185253641,1,1,1),(348709,7,197290037224375073,1,1,1),(348739,7,605282441856523607,1,0,0),(348757,7,107546958644424113,1,1,1),(348779,7,449916542113794703,1,1,3),(348827,7,699031198483945759,1,0,0),(348833,7,441421904747232421,1,0,0),(348883,7,153306860850826247,1,1,1),(348889,7,148872131219293901,1,1,1),(348917,7,215416595720846737,1,1,2),(348919,7,337631760228440099,1,1,1),(348949,7,586321558918639601,1,0,0),(348989,7,6178437378703657,1,1,2)]
def pmLateBlock314983_40 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(349039,7,360979033128019979,1,1,1),(349043,7,34113118355394535,1,1,1),(349079,7,597523740764657923,1,0,0),(349093,7,716507980996234145,1,0,0),(349099,7,281033645861903951,1,1,2),(349109,7,391486869932457937,1,1,1),(349177,7,419922445130591021,1,1,1),(349183,7,545624095975008827,1,0,0),(349187,7,577008718071154327,1,0,0),(349199,7,287495925770643691,1,1,1),(349303,7,258698701405335203,1,1,3),(349313,7,147191244016301893,1,1,4),(349337,7,357078416412412429,1,1,2),(349369,7,681684437862800237,1,0,0),(349373,7,651694711677412777,1,0,0),(349379,7,36903449141123287,1,1,1),(349387,7,162961236736260527,1,1,2),(349397,7,723890821637645617,1,0,0),(349403,7,170637075227442655,1,1,1),(349409,7,15280025914630501,1,1,2),(349423,7,23521348285909643,1,1,1),(349477,7,38648002237076513,1,1,2),(349493,7,250009841616034897,1,1,2),(349499,7,343437854229548287,1,1,1),(349507,7,433687601039400023,1,1,1),(349519,7,630840094916489387,1,0,0),(349529,7,529719046224839245,1,0,0),(349579,7,347396856061960175,1,1,1),(349589,7,136563045738021745,1,1,1),(349603,7,728740272669297527,1,0,0),(349663,7,491222639199032027,1,0,0),(349667,7,536243807506252855,1,0,0),(349697,7,733836944342470597,1,0,0),(349709,7,373155823405176985,1,1,3),(349717,7,222159505955627249,1,1,1),(349729,7,711457311419976485,1,0,0),(349753,7,432745987928177645,1,0,0),(349759,7,196342483424313083,1,1,1),(349787,7,382129006706034271,1,1,2),(349793,7,588940125114989029,1,0,0),(349813,7,129284170659750929,1,1,2),(349829,7,740571701797180993,1,0,0),(349837,7,390512087688299033,1,1,1),(349849,7,63985986313338893,1,1,1),(349907,7,456103170871919623,1,0,0),(349913,7,150765272747979469,1,1,1),(349919,7,211448004030417883,1,1,5),(349927,7,454841391364579955,1,0,0),(349933,7,198816040932249401,1,1,1),(349939,7,308622079861585511,1,1,2),(349949,7,578558408883374185,1,0,0),(349963,7,609642113105623151,1,0,0),(349967,7,667722250430170603,1,0,0)]
def pmLateBlock314983_41 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(350003,7,469305179218898215,1,0,0),(350033,7,458589164803738165,1,0,0),(350039,7,320674281344795203,1,1,4),(350087,7,75576490982455123,1,1,1),(350089,7,91156717245098333,1,1,1),(350093,7,673665371475252505,1,0,0),(350107,7,488777786098464287,1,0,0),(350137,7,323341096557245549,1,1,1),(350159,7,312437778550007851,1,1,1),(350179,7,724473678583088183,1,0,0),(350213,7,116402146993946305,1,1,3),(350219,7,204397018583676271,1,1,1),(350237,7,442052192099852233,1,0,0),(350249,7,228000558030928957,1,1,1),(350257,7,704667718643080661,1,0,0),(350293,7,154161150949423025,1,1,1),(350347,7,455954023609748207,1,0,0),(350377,7,502305347525945789,1,0,0),(350423,7,464196289192691395,1,0,0),(350429,7,56350625919556105,1,1,3),(350437,7,537017967170382689,1,0,0),(350443,7,603642944441222159,1,0,0),(350447,7,202555987521653899,1,1,2),(350453,7,317749267303588753,1,1,1),(350459,7,404232479249548351,1,0,0),(350503,7,377417159399425331,1,1,2),(350549,7,236803300329080497,1,1,2),(350563,7,90016249461555383,1,1,1),(350587,7,519003292864150463,1,0,0),(350593,7,519974334655061573,1,0,0),(350629,7,157399309795374497,1,1,1),(350657,7,578913537851899141,1,0,0),(350663,7,62583880073845267,1,1,2),(350677,7,128459749478782001,1,1,1),(350699,7,271200582300759823,1,1,1),(350719,7,367019993952600635,1,1,1),(350737,7,688919644063990901,1,0,0),(350747,7,293396820636039583,1,1,2),(350767,7,33845335874522699,1,1,2),(350783,7,302442600299155195,1,1,3),(350789,7,371065082265274753,1,1,4),(350803,7,45429186102402695,1,1,3),(350809,7,432500532341621069,1,0,0),(350843,7,153911753479186111,1,1,2),(350887,7,425987142544026035,1,0,0),(350899,7,406463074067418023,1,0,0),(350947,7,138281103498820919,1,1,1),(350963,7,496695173665374823,1,0,0),(350989,7,638011161261883289,1,0,0)]
def pmLateBlock314983_42 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(351047,7,35231107106818195,1,1,5),(351053,7,213487570406266969,1,1,2),(351059,7,4779154273067911,1,1,2),(351077,7,736617627876344545,1,0,0),(351097,7,135381307662630317,1,1,2),(351133,7,214973758506792521,1,1,2),(351157,7,286413613437334481,1,0,0),(351179,7,198618358891281583,1,1,3),(351217,7,69511536501347093,1,1,1),(351223,7,42517125164635427,1,1,1),(351229,7,569660356392843113,1,0,0),(351257,7,324120836100324493,1,0,0),(351259,7,471479832422935967,1,0,0),(351269,7,292266843013641505,1,1,4),(351287,7,611779634444087779,1,0,0),(351293,7,487669835916898345,1,0,0),(351343,6,616248070852258571,1,0,0),(351347,6,434365461490510567,1,1,2),(351383,6,600484657174812163,1,0,0),(351397,6,633168138455997089,1,0,0),(351413,6,323730967695007441,1,1,1),(351437,6,187273498987579609,1,1,1),(351469,6,411999720146105657,1,0,0),(351479,6,384718783232752675,1,1,3),(351497,6,553449102436529629,1,0,0),(351503,6,88943038622250475,1,1,3),(351517,6,554827344064337609,1,0,0),(351529,6,79237503820897085,1,1,1),(351563,6,194068847940399919,1,1,2),(351587,6,589330040919365815,1,0,0),(351599,6,244309036210320907,1,1,2),(351643,6,546751828752604703,1,0,0),(351707,6,739126047352387807,1,0,0),(351727,6,65892586204116875,1,1,1),(351733,6,57093938808667793,1,1,4),(351749,6,697539284817512641,1,0,0),(351763,6,253255349798168519,1,1,2),(351773,6,338259729358796233,1,1,1),(351803,6,674429251395696127,1,0,0),(351829,6,471345555714368945,1,0,0),(351847,6,708432645152072435,1,0,0),(351859,6,342521504913963239,1,1,1),(351887,6,683382938568601195,1,0,0),(351913,6,560616110039165885,1,0,0),(351929,6,740933045903470957,1,0,0),(351959,6,688787128390945987,1,0,0)]
def pmLateBlock314983_43 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(352007,6,429909684473956819,1,0,0),(352043,6,517654531903747279,1,0,0),(352049,6,676885181728078549,1,0,0),(352057,6,114941123463976685,1,1,3),(352069,6,74226791405570177,1,1,2),(352097,6,78806880037039333,1,1,2),(352109,6,83311993338365113,1,1,1),(352123,6,412325986950639551,1,0,0),(352133,6,447162450044490049,1,0,0),(352193,6,91164104347852549,1,1,2),(352217,6,149350570318423501,1,1,2),(352229,6,144607857278509153,1,1,3),(352237,6,367270313259743801,1,1,2),(352249,6,663016591422689069,1,0,0),(352267,6,392120819253179759,1,0,0),(352273,6,236109942209111669,1,1,1),(352309,6,532851817057291601,1,0,0),(352327,6,68857768959252371,1,1,2),(352333,6,456870555762392921,1,0,0),(352349,6,362865408702630025,1,1,3),(352357,6,398551635969086945,1,0,0),(352369,6,649643599634033813,1,0,0),(352399,6,662940086747844203,1,0,0),(352403,6,129025174145324359,1,1,2),(352459,6,637872415101980591,1,0,0),(352483,6,681174050763135287,1,0,0),(352489,6,348115276315542653,1,1,3),(352523,6,396021367906401391,1,1,1),(352543,6,278659508208106139,1,1,2),(352579,6,477614806474700375,1,0,0),(352589,6,526028339614458457,1,0,0),(352607,6,99528965982450523,1,1,2),(352637,6,213778329740089321,1,1,2),(352739,6,117161048380839991,1,1,1),(352753,6,195633591139628309,1,1,2),(352757,6,479063675155711633,1,0,0),(352813,6,319133062053844217,1,1,1),(352817,6,152243723904416725,1,1,1),(352819,6,387007784748231719,1,1,2),(352837,6,445828955347861889,1,0,0),(352853,6,102188649881782705,1,1,3),(352867,6,212134371661831607,1,1,1),(352883,6,140589200098561255,1,1,3),(352909,6,700073635800274457,1,0,0),(352939,6,420828695116791119,1,0,0),(352949,6,552880671669905617,1,0,0),(352973,6,335612228764301017,1,0,0)]
def pmLateBlock314983_44 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(353047,6,602770964523403139,1,0,0),(353057,6,229854345593965093,1,1,1),(353069,6,616513539286710265,1,0,0),(353099,6,643770705413039407,1,0,0),(353117,6,634992511948918153,1,0,0),(353147,6,703883709244535743,1,0,0),(353149,6,700560507292163561,1,0,0),(353173,6,37070466284377457,1,1,1),(353237,6,7931635737100849,1,1,1),(353293,6,105839797894312601,1,1,1),(353317,6,82682017238625569,1,1,1),(353329,6,77085556343529941,1,1,1),(353359,6,251910354407966123,1,1,1),(353429,6,623418369982051441,1,0,0),(353443,6,122761683961635959,1,1,1),(353453,6,76732021414063225,1,1,1),(353489,6,281262520169731765,1,1,6),(353527,6,84122374123596323,1,1,1),(353567,6,156223463221727899,1,1,1),(353603,6,311428636892743255,1,1,1),(353629,6,596116503379289993,1,0,0),(353653,6,630462878483305745,1,0,0),(353657,6,239985904728867757,1,1,2),(353677,6,989112528904985,1,1,5),(353687,6,406064834189327107,1,0,0),(353699,6,570719677895683447,1,0,0),(353737,6,690954415638928925,1,0,0),(353747,6,477779116079506183,1,0,0),(353777,6,345145741004550421,1,1,2),(353783,6,237797573898887971,1,1,2),(353797,6,447268432200276161,1,0,0),(353807,6,386965475181129451,1,0,0),(353813,6,242284079341664497,1,1,1),(353819,6,557868488028523423,1,0,0),(353833,6,722695159848437309,1,0,0),(353867,6,90660818092216879,1,1,2),(353897,6,183943206295025917,1,1,2),(353917,6,49860462096398057,1,1,2),(353929,6,597758618285657693,1,0,0),(353939,6,449216097194250055,1,0,0)]
def pmLateBlock314983_45 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(354007,6,729854495885989571,1,0,0),(354023,6,645552918783043699,1,0,0),(354037,6,44441158274669969,1,1,2),(354043,6,661223382638411327,1,0,0),(354073,6,118254467406976397,1,1,2),(354097,6,615862195586814677,1,0,0),(354139,6,321767314479502175,1,0,0),(354143,6,524334344466746203,1,0,0),(354149,6,57907068159212257,1,1,2),(354163,6,48839612619015143,1,1,1),(354169,6,665129428276668845,1,0,0),(354209,6,739145697725379493,1,0,0),(354247,6,287966717002072595,1,0,0),(354253,6,373199895386011097,1,0,0),(354259,6,309943997191036679,1,1,1),(354307,6,608943208555615895,1,0,0),(354317,6,216653043480919705,1,1,6),(354323,6,411137434299036103,1,0,0),(354329,6,686965711150108813,1,0,0),(354337,6,387512189523087653,1,0,0),(354353,6,453910059941428693,1,0,0),(354373,6,186508353381620609,1,1,1),(354377,6,619407056733747613,1,0,0),(354443,6,711254364701550319,1,0,0),(354463,6,609859139104886555,1,0,0),(354469,6,418307864745392801,1,0,0),(354479,6,429065490865724875,1,0,0),(354533,6,451686830146855777,1,0,0),(354539,6,591044129515929103,1,0,0),(354553,6,98832113044544045,1,1,1),(354587,6,450260407957955743,1,0,0),(354619,6,16416414236343551,1,1,1),(354643,6,206173222479379847,1,1,1),(354647,6,50994959234580547,1,1,2),(354667,6,469156625601636239,1,0,0),(354689,6,572460454650973765,1,0,0),(354703,6,526640247806844779,1,0,0),(354727,6,543955982836079795,1,0,0),(354737,6,270728530283472469,1,1,2),(354743,6,189481403164573795,1,1,3),(354763,6,170987571114586799,1,1,1),(354779,6,753957230885873887,1,0,0),(354799,6,120827101401264011,1,1,2),(354829,6,228049174757547161,1,0,0),(354833,6,279980113289589877,1,0,0),(354839,6,471091418957949571,1,0,0),(354847,6,391581689750949275,1,0,0),(354869,6,717238936742395729,1,0,0),(354877,6,534989896126628393,1,0,0),(354883,6,315970592640428375,1,0,0),(354953,6,171862148625650269,1,1,1),(354973,6,415006226097498953,1,0,0),(354983,6,446299704270196147,1,0,0),(354997,6,420416635693025489,1,0,0)]
def pmLateBlock314983_46 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(355007,6,677028128201380987,1,0,0),(355009,6,625272709376649221,1,0,0),(355037,6,227110131920475145,1,0,0),(355039,6,587968538096091611,1,0,0),(355049,6,677496269799002749,1,0,0),(355057,6,485410603766036501,1,0,0),(355063,6,174601191187805219,1,1,2),(355073,6,70422459794532037,1,1,2),(355087,6,577575990546739691,1,0,0),(355093,6,692238919529443313,1,0,0),(355099,6,234853577758129823,1,0,0),(355109,6,588033434705027617,1,0,0),(355193,6,730993889756511661,1,0,0),(355297,6,531221066491743845,1,0,0),(355339,6,434136613189438319,1,0,0),(355343,6,111940345252933867,1,1,1),(355379,6,666885188991275047,1,0,0),(355417,6,387945638167619405,1,0,0),(355427,6,254411939707330999,1,1,1),(355457,6,303529045903425349,1,0,0),(355463,6,44762752964882515,1,1,3),(355483,6,206963130966996767,1,1,2),(355499,6,340765732934529871,1,0,0),(355507,6,158407737734047655,1,1,3),(355513,6,22906465505444717,1,1,2),(355519,6,181926991827763835,1,0,0),(355529,6,25840636761479965,1,1,1),(355549,6,125665041441697289,1,1,1),(355609,6,73131394345310093,1,1,7),(355633,6,481040036963235029,1,0,0),(355669,6,453575360723694257,1,0,0),(355679,6,679211279112043867,1,0,0),(355697,6,220868677204700053,1,0,0),(355717,6,76163549471705921,1,1,1),(355723,6,216571785796085231,1,1,1),(355753,6,522442830916935869,1,0,0),(355763,6,738270494185516711,1,0,0),(355777,6,541262502351165701,1,0,0),(355799,6,332425136094909379,1,0,0),(355819,6,2462850883271951,1,1,1),(355847,6,183344008017739987,1,1,2),(355913,6,71860836286225309,1,1,1),(355933,6,354973226889266825,1,0,0),(355939,6,182205929064594359,1,1,2),(355967,6,248023305423041467,1,0,0),(355969,6,79238442628756805,1,1,8)]
def pmLateBlock314983_47 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(356023,6,744342104025741155,1,0,0),(356039,6,727642193067621139,1,0,0),(356093,6,417734531578682473,1,0,0),(356113,6,421422277826976629,1,0,0),(356123,6,592659350934639775,1,0,0),(356129,6,123841594372173349,1,1,2),(356137,6,163012919200026941,1,1,1),(356143,6,444461678581607243,1,0,0),(356173,6,485698770117912665,1,0,0),(356197,6,35582522268156641,1,1,1),(356219,6,754965224448870847,1,0,0),(356243,6,700196863427641927,1,0,0),(356263,6,566647483276425395,1,0,0),(356299,6,14318777314189487,1,1,2),(356327,6,641192895131986291,1,0,0),(356333,6,731558266890187321,1,0,0),(356387,6,5218435320843511,1,1,2),(356443,6,647106364338104927,1,0,0),(356449,6,753651353359038437,1,0,0),(356453,6,111667407270838753,1,1,3),(356467,6,729374247274834151,1,0,0),(356479,6,48858133338653627,1,1,2),(356509,6,111166640624471369,1,1,2),(356549,6,454588834464260353,1,0,0),(356563,6,512442427247977991,1,0,0),(356579,6,401759507777154871,1,0,0),(356647,6,554117879236784435,1,0,0),(356663,6,683881937868724963,1,0,0),(356737,6,695464932009502277,1,0,0),(356803,6,265466179372830167,1,0,0),(356869,6,142751933722971329,1,1,1),(356887,6,221105351384842883,1,1,1),(356893,6,684273591042074057,1,0,0),(356927,6,123617591913603835,1,1,3),(356929,6,109488213232296581,1,1,2),(356933,6,540522647536804225,1,0,0),(356947,6,143669626905410183,1,1,1),(356969,6,671932519006074109,1,0,0),(356989,6,290050191135189737,1,0,0),(356999,6,139139985548340307,1,1,2)]
def pmLateBlock314983_48 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(357047,6,303189199432165219,1,0,0),(357073,6,658790839232671925,1,0,0),(357079,6,64210051198291139,1,1,2),(357083,6,72012294551392735,1,1,3),(357103,6,39536128324435595,1,1,1),(357107,6,195578441360899687,1,0,0),(357109,6,514085341505805713,1,0,0),(357139,6,184997468092744391,1,1,1),(357179,6,278427777893440255,1,0,0),(357229,6,703319401989642425,1,0,0),(357263,6,487575099438879595,1,0,0),(357283,6,200312770180714871,1,0,0),(357293,6,86605339167042937,1,1,1),(357319,6,742320241407417875,1,0,0),(357349,6,745876108691605601,1,0,0),(357353,6,699830038314358141,1,0,0),(357359,6,73706038068864907,1,1,1),(357377,6,345374852735187397,1,0,0),(357389,6,200642937783628441,1,0,0),(357437,5,281213316987539497,1,0,0),(357473,5,549787322215048165,1,0,0),(357503,5,275439019833848251,1,0,0),(357509,5,633628949795290177,1,0,0),(357517,5,54217492925802521,1,1,1),(357559,5,52439736951163235,1,1,1),(357563,5,441668173417182079,1,0,0),(357583,5,675783431355609899,1,0,0),(357587,5,707399015648027143,1,0,0),(357593,5,633329717596419277,1,0,0),(357613,5,461953546267215161,1,0,0),(357619,5,353872925309673575,1,0,0),(357649,5,693405436405194101,1,0,0),(357653,5,366610980489590257,1,0,0),(357667,5,197944305776754167,1,1,1),(357677,5,5091577939624441,1,1,1),(357683,5,406899995598479143,1,0,0),(357689,5,480228215891298541,1,0,0),(357703,5,339174752459033747,1,0,0),(357727,5,439515656826277211,1,0,0),(357733,5,479183038299355361,1,0,0),(357737,5,735041235782202877,1,0,0),(357739,5,355927999113553295,1,0,0),(357767,5,641158751160890707,1,0,0),(357779,5,510844729726398535,1,0,0),(357787,5,69620432064463391,1,1,1),(357793,5,122995940171607461,1,1,1),(357809,5,303652493830556245,1,0,0),(357817,5,112427583327282797,1,1,2),(357823,5,474594393982711163,1,0,0),(357829,5,462588692229148673,1,0,0),(357839,5,118511268824085547,1,1,2),(357859,5,557925706669605431,1,0,0),(357913,5,130419160012376717,1,1,1),(357977,5,251215018626577741,1,1,1),(357983,5,145030786074822235,1,1,4),(357989,5,94565310620850145,1,1,3),(357997,5,126446927198852537,1,1,1)]
def pmLateBlock314983_49 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(358069,5,289026063525931217,1,1,1),(358073,5,519190366140238189,1,0,0),(358103,5,611480815192474819,1,0,0),(358109,5,431347742918072329,1,0,0),(358153,5,345335838813273053,1,0,0),(358157,5,671402083698559897,1,0,0),(358159,5,256270212820195307,1,1,1),(358213,5,360556940756507777,1,0,0),(358223,5,686112728030986411,1,0,0),(358229,5,139091299194834097,1,1,2),(358243,5,735922641469534391,1,0,0),(358273,5,567953159416727621,1,0,0),(358277,5,81846274574691649,1,1,1),(358279,5,416053814880285011,1,0,0),(358297,5,203258655183936269,1,1,1),(358313,5,77472356456521405,1,1,3),(358327,5,369727701172173923,1,0,0),(358349,5,549093543758984665,1,0,0),(358417,5,9263205981036149,1,1,1),(358427,5,327453913958922655,1,0,0),(358447,5,179620610133733451,1,1,1),(358459,5,575977066395188735,1,0,0),(358483,5,460107639813326471,1,0,0),(358487,5,183129698110719811,1,1,1),(358573,5,277764101687677049,1,0,0),(358607,5,650723515297212715,1,0,0),(358613,5,434578309299212593,1,0,0),(358637,5,530521392995540281,1,0,0),(358669,5,8804938633468313,1,1,1),(358697,5,307976580610871101,1,1,2),(358703,5,518412525859065163,1,0,0),(358727,5,1145434861026451,1,1,2),(358733,5,565493496930948697,1,0,0),(358747,5,100105280470217567,1,1,2),(358769,5,151382351757852565,1,1,3),(358783,5,656131210695625403,1,0,0),(358829,5,268735498095548281,1,0,0),(358847,5,140643106973188987,1,1,2),(358859,5,292431573460047535,1,0,0),(358867,5,248651381199392519,1,0,0),(358879,5,525058740579393755,1,0,0),(358903,5,213223429096436003,1,1,5),(358907,5,307746903141482815,1,0,0),(358909,5,739639228253317481,1,0,0),(358973,5,676015275799195177,1,0,0),(358979,5,98036928167072599,1,1,1),(358987,5,477174751960197167,1,0,0),(358993,5,523247740360256309,1,0,0),(358999,5,253120360583101763,1,0,0)]
def pmLateBlock314983_50 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(359027,5,3835884175581415,1,1,4),(359063,5,151423428465422851,1,1,2),(359069,5,428164445412271945,1,0,0),(359137,5,482885102305788773,1,0,0),(359147,5,396483386833008655,1,0,0),(359153,5,332501568667863061,1,0,0),(359167,5,514041020708609339,1,0,0),(359207,5,300505704580130611,1,0,0),(359209,5,274692741367452989,1,0,0),(359243,5,241388026229621551,1,0,0),(359263,5,476696524595379035,1,0,0),(359267,5,286476566114807479,1,0,0),(359279,5,280910137602644491,1,0,0),(359299,5,64588295107383575,1,1,3),(359323,5,72823318145930783,1,1,4),(359327,5,7572078917490715,1,1,1),(359357,5,25065469270018729,1,1,2),(359377,5,169476959991206837,1,1,1),(359389,5,154696517632124681,1,1,1),(359407,5,138813012113879435,1,1,3),(359417,5,183363713258267437,1,1,1),(359449,5,66895006896260237,1,1,2),(359477,5,716431898558564689,1,0,0),(359483,5,306575248915269631,1,0,0),(359509,5,552664040042637233,1,0,0),(359539,5,662523103981953767,1,0,0),(359587,5,477352823934618743,1,0,0),(359599,5,310723387857737675,1,0,0),(359657,5,256503418667350141,1,0,0),(359663,5,239584057466795659,1,0,0),(359713,5,361414625869244453,1,0,0),(359719,5,622771529634385715,1,0,0),(359747,5,145533441294158935,1,1,1),(359753,5,11294365984788637,1,1,2),(359767,5,560128721824460867,1,0,0),(359783,5,179749629540740083,1,1,5),(359837,5,6532559298766921,1,1,2),(359869,5,217357042344998057,1,0,0),(359897,5,743208597617035213,1,0,0),(359929,5,381665161451782445,1,0,0),(359987,5,584674602645631015,1,0,0)]
def pmLateBlock314983_51 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(360007,5,278995189444400531,1,0,0),(360023,5,165675735818675011,1,1,2),(360037,5,472810958042038241,1,0,0),(360049,5,140012286772311701,1,1,2),(360089,5,386169789776173069,1,0,0),(360163,5,228480717700639031,1,1,1),(360167,5,371015748239872627,1,0,0),(360169,5,564649890706288253,1,0,0),(360187,5,682869073500784703,1,0,0),(360197,5,588161572944775105,1,0,0),(360223,5,674099090106896027,1,0,0),(360229,5,169453369166896673,1,1,1),(360257,5,573225846307758469,1,0,0),(360287,5,204571944074134363,1,0,0),(360289,5,553419720983563493,1,0,0),(360293,5,179100740385552097,1,0,0),(360317,5,487530586083095017,1,0,0),(360323,5,392039567086429975,1,0,0),(360337,5,504467645571705077,1,0,0),(360407,5,305731265770950595,1,0,0),(360439,5,156048320632297763,1,0,0),(360457,5,539536386914244317,1,0,0),(360497,5,86616485525161429,1,1,2),(360509,5,547958944007094313,1,0,0),(360589,5,312428222930649113,1,0,0),(360593,5,679163910712230901,1,0,0),(360637,5,243612852488506793,1,0,0),(360649,5,682721073390911261,1,0,0),(360653,5,168710681880428761,1,1,1),(360749,5,123612730889358841,1,1,2),(360769,5,743275470575998853,1,0,0),(360779,5,237018728199875887,1,0,0),(360803,5,81127991029660855,1,1,3),(360817,5,401908233568872341,1,0,0),(360827,5,372256319155462591,1,0,0),(360853,5,25802023106040689,1,1,1),(360863,5,450211444858937371,1,0,0),(360869,5,530995175736626593,1,0,0),(360947,5,501861788265199975,1,0,0),(360953,5,483011055196812589,1,0,0),(360959,5,47740690968429115,1,1,1),(360979,5,645692462453737415,1,0,0),(360989,5,309668490806222281,1,0,0)]
def pmLateBlock314983_52 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(361003,5,54582856768998863,1,1,1),(361013,5,534071587522214737,1,0,0),(361069,5,209309935882023353,1,0,0),(361093,5,68372224358705729,1,1,2),(361183,5,41822612920498139,1,1,1),(361213,5,8337591949568105,1,1,1),(361217,5,325755228246617797,1,0,0),(361219,5,768949624685092247,1,0,0),(361223,5,474759959519271379,1,0,0),(361237,5,549999568620290033,1,0,0),(361279,5,229604171413823483,1,0,0),(361337,5,733619628527918509,1,0,0),(361349,5,543689342563453249,1,0,0),(361357,5,23745794689474841,1,1,1),(361363,5,396297366798721607,1,0,0),(361373,5,283598341154247241,1,0,0),(361409,5,550024033579084549,1,0,0),(361433,5,238683248745507277,1,0,0),(361447,5,19358632229516147,1,1,2),(361463,5,607070584831280419,1,0,0),(361469,5,723041799576405865,1,0,0),(361499,5,527807525022858655,1,0,0),(361507,5,61732142665148663,1,1,2),(361549,5,295884336419282777,1,0,0),(361577,5,360966589086221053,1,0,0),(361637,5,760516666841011873,1,0,0),(361643,5,346748339635827535,1,0,0),(361679,5,429067127024272171,1,0,0),(361687,5,237904817679322307,1,0,0),(361723,5,668204684306376767,1,0,0),(361727,5,711378184657368379,1,0,0),(361763,5,753126628446694903,1,0,0),(361769,5,431335756329542461,1,0,0),(361793,5,690919216522986373,1,0,0),(361799,5,599572527804647059,1,0,0),(361807,5,60113513326702763,1,1,2),(361843,5,412539204449193959,1,0,0),(361877,5,272618191643839345,1,0,0),(361903,5,676844119516772555,1,0,0),(361909,5,40574785531849169,1,1,1),(361919,5,123841172713003387,1,0,0),(361927,5,678997768950556691,1,0,0),(361967,5,241357694547934603,1,0,0),(361973,5,678077620161151633,1,0,0),(361979,5,77422599920028991,1,0,0),(361993,5,525838303451873501,1,0,0)]
def pmLateBlock314983_53 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(362003,5,577814622285051847,1,0,0),(362053,5,233331866033422721,1,0,0),(362059,5,423384292944806447,1,0,0),(362093,5,601862058951602617,1,0,0),(362099,5,474289685767351015,1,0,0),(362107,5,650200540806658751,1,0,0),(362137,5,668683735892119565,1,0,0),(362143,5,170390052895218971,1,0,0),(362147,5,346487520839335543,1,0,0),(362177,5,330932041820380165,1,0,0),(362203,5,659982826121136095,1,0,0),(362213,5,611635806971660641,1,0,0),(362233,5,676115323791475757,1,0,0),(362303,5,617211873261540859,1,0,0),(362309,5,150538523693507713,1,1,4),(362333,5,270503365080752521,1,0,0),(362339,5,47743974917143735,1,0,0),(362347,5,653375227949923727,1,0,0),(362353,5,27006738424617365,1,1,3),(362357,5,254439621737210641,1,0,0),(362393,5,265357175464495885,1,0,0),(362407,5,373947561953105075,1,0,0),(362429,5,165026410947101353,1,0,0),(362443,5,150388761457942703,1,0,0),(362449,5,46569205176510389,1,1,1),(362459,5,348754066257701599,1,0,0),(362473,5,513011696263829885,1,0,0),(362569,5,328352417134885277,1,0,0),(362599,5,333879026685736691,1,0,0),(362633,5,321752600756030557,1,0,0),(362693,5,390565264089884929,1,0,0),(362707,5,92369673359080967,1,0,0),(362717,5,327506404824357385,1,0,0),(362723,5,471087307785335095,1,0,0),(362743,5,138344132493359651,1,0,0),(362753,5,186583168084545733,1,0,0),(362759,5,435418198030190035,1,0,0),(362863,5,703114800618399755,1,0,0),(362903,5,615470922958974211,1,0,0),(362927,5,349779251956266187,1,0,0),(362953,5,486214184045093405,1,0,0),(362969,5,748688757035502541,1,0,0),(362977,5,240922223635986533,1,0,0),(362983,5,502083348769752947,1,0,0),(362987,5,232693301284451599,1,0,0)]
def pmLateBlock314983_54 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(363017,5,234168922372164829,1,0,0),(363019,5,390950682545857391,1,0,0),(363037,5,100468863081755081,1,0,0),(363043,5,446060727328785143,1,0,0),(363047,5,293901196491102259,1,0,0),(363059,5,264879576767102503,1,0,0),(363067,5,200421779233631231,1,0,0),(363149,5,297527917508648473,1,0,0),(363157,5,0,0,0,0),(363173,5,33786170754692257,1,1,2),(363179,5,36495804333189967,1,1,1),(363199,5,41108000301433979,1,1,1),(363257,5,446039361414584365,1,0,0),(363269,5,331409676122690497,1,0,0),(363277,5,737484228360944537,1,0,0),(363313,5,409858461186592469,1,0,0),(363317,5,0,0,0,0),(363359,5,578027615663369563,1,0,0),(363367,5,378974233835412467,1,0,0),(363373,5,600360962721230009,1,0,0),(363379,5,337179900756848615,1,0,0),(363397,5,450850613386871105,1,0,0),(363403,5,0,0,0,0),(363437,5,205707739566793081,1,0,0),(363439,5,337300094824667339,1,0,0),(363463,5,501376619962289171,1,0,0),(363523,5,653752486917024407,1,0,0),(363529,5,151966425221006045,1,0,0),(363533,5,773325979103369881,1,0,0),(363557,5,0,0,0,0),(363569,5,228986825062312405,1,0,0),(363577,5,687459961188785645,1,0,0),(363589,5,690641369519775617,1,0,0),(363619,5,276242903605621175,1,0,0),(363659,5,656640478564874479,1,0,0),(363677,5,0,0,0,0),(363683,5,684404989980786295,1,0,0),(363719,5,251770835614232851,1,0,0),(363757,5,150223665841555769,1,0,0),(363767,5,516828875585623075,1,0,0),(363773,5,617646647583249001,1,0,0),(363799,5,91417000467416963,1,0,0),(363809,5,64972400250402853,1,0,0),(363829,5,774814401648392273,1,0,0),(363887,5,323091478248836107,1,0,0),(363947,5,604749472778749519,1,0,0),(363949,5,0,0,0,0),(363967,5,72969388098665339,1,0,0),(363977,5,427451294978614813,1,0,0),(363989,5,666945800622750769,1,0,0)]
def pmLateBlock314983_55 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(364027,5,0,0,0,0),(364069,5,0,0,0,0),(364073,5,661306597912413757,1,0,0),(364079,5,235008268441411147,1,0,0),(364103,5,685417375785154963,1,0,0),(364129,5,0,0,0,0),(364187,5,626803603027661599,1,0,0),(364193,5,0,0,0,0),(364213,5,245478586842485969,1,0,0),(364223,5,170454340780516987,1,0,0),(364289,5,0,0,0,0),(364313,5,0,0,0,0),(364333,5,0,0,0,0),(364349,5,182152327912198441,1,0,0),(364373,5,446738705368594609,1,0,0),(364417,5,0,0,0,0),(364423,5,290488649686681427,1,0,0),(364433,5,0,0,0,0),(364447,5,0,0,0,0),(364459,5,524307098018340431,1,0,0),(364499,5,734863854631711495,1,0,0),(364513,5,0,0,0,0),(364523,5,0,0,0,0),(364537,5,719402709758238509,1,0,0),(364543,5,0,0,0,0),(364583,5,0,0,0,0),(364607,5,0,0,0,0),(364627,5,622891485816820871,1,0,0),(364643,5,173274213602527159,1,0,0),(364657,5,703371751228664981,1,0,0),(364669,5,0,0,0,0),(364699,5,188222715717490463,1,0,0),(364717,5,114934816570811513,1,0,0),(364739,5,0,0,0,0),(364753,5,0,0,0,0),(364759,5,0,0,0,0),(364829,5,0,0,0,0),(364853,5,0,0,0,0),(364873,5,724504284274293917,1,0,0),(364879,5,592537955882459819,1,0,0),(364909,5,0,0,0,0),(364919,5,152973831619918243,1,0,0),(364937,5,0,0,0,0),(364943,5,0,0,0,0),(364979,5,0,0,0,0),(364993,5,324351506137392389,1,0,0),(364997,5,161417617014478849,1,0,0)]
def pmLateBlock314983_56 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(365003,5,0,0,0,0),(365017,5,0,0,0,0),(365039,5,0,0,0,0),(365063,5,0,0,0,0),(365069,5,0,0,0,0),(365089,5,0,0,0,0),(365119,5,0,0,0,0),(365129,5,0,0,0,0),(365137,5,0,0,0,0),(365147,5,0,0,0,0),(365159,5,326347350519229171,1,0,0),(365173,5,753408231730083857,1,0,0),(365179,5,251021133256224959,1,0,0),(365213,5,0,0,0,0),(365249,5,254518979548602373,1,0,0),(365257,5,0,0,0,0),(365293,5,0,0,0,0),(365297,5,0,0,0,0),(365327,5,0,0,0,0),(365333,5,281744539511068657,1,0,0),(365357,5,0,0,0,0),(365369,5,0,0,0,0),(365377,5,91415439220669829,1,0,0),(365419,5,0,0,0,0),(365423,5,0,0,0,0),(365467,5,0,0,0,0),(365473,5,0,0,0,0),(365479,5,0,0,0,0),(365489,5,747300898447561813,1,0,0),(365507,5,0,0,0,0),(365509,5,0,0,0,0),(365537,5,642126841010194021,1,0,0),(365557,5,0,0,0,0),(365567,5,764284711953717307,1,0,0),(365587,5,0,0,0,0),(365627,5,0,0,0,0),(365669,5,0,0,0,0),(365683,5,114421894338515687,1,0,0),(365689,5,615235663212146861,1,0,0),(365699,5,262273947984031255,1,0,0),(365747,4,712040037639648679,1,0,0),(365749,4,567652109259354833,1,0,0),(365759,4,91898207438806651,1,1,2),(365773,4,450736925048175833,1,0,0),(365797,4,409090952530435937,1,0,0),(365809,4,302631493133055509,1,0,0),(365837,4,511409461541112217,1,0,0),(365839,4,658518566089961963,1,0,0),(365903,4,346887787354562731,1,0,0),(365929,4,6367700605535741,1,1,1),(365969,4,395937152607013621,1,0,0),(365983,4,220812977998949915,1,0,0)]
def pmLateBlock314983_57 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(366013,4,623496506151832745,1,0,0),(366019,4,430931571799888343,1,0,0),(366029,4,413847801258127321,1,0,0),(366053,4,42771484527693409,1,1,2),(366077,4,352657604124045673,1,0,0),(366097,4,596401742986459253,1,0,0),(366103,4,153792038416126595,1,0,0),(366127,4,428651890124553803,1,0,0),(366133,4,40713412642526033,1,1,1),(366139,4,449724395700063743,1,0,0),(366167,4,268894614976714051,1,0,0),(366169,4,337156459280276813,1,0,0),(366173,4,372433263931970185,1,0,0),(366193,4,191699814249340565,1,0,0),(366217,4,524905122775385693,1,0,0),(366239,4,757571689670730523,1,0,0),(366259,4,226208169696615335,1,0,0),(366277,4,658193893051455233,1,0,0),(366287,4,17329135615221547,1,1,2),(366293,4,241243480024124209,1,0,0),(366307,4,226608412135230263,1,0,0),(366313,4,509249018747395709,1,0,0),(366329,4,336993220958995501,1,0,0),(366343,4,50943023222127059,1,0,0),(366347,4,629253563000673391,1,0,0),(366383,4,704624373999517003,1,0,0),(366397,4,178705249276399913,1,0,0),(366419,4,486289048363867015,1,0,0),(366433,4,639677777852290277,1,0,0),(366439,4,386229624407814131,1,0,0),(366463,4,260008946120283323,1,0,0),(366467,4,638042497157596951,1,0,0),(366497,4,619892666243916709,1,0,0),(366517,4,73461736097520593,1,1,2),(366547,4,471450144904244999,1,0,0),(366593,4,411774923896161733,1,0,0),(366599,4,727931044133824723,1,0,0),(366607,4,48151960706316011,1,0,0),(366677,4,743986576819610545,1,0,0),(366683,4,704362558136359519,1,0,0),(366697,4,570993510019639037,1,0,0),(366713,4,656804859334741165,1,0,0),(366727,4,436277981604014675,1,0,0),(366733,4,720049373285678105,1,0,0),(366853,4,424364143781385665,1,0,0),(366859,4,371673431269336175,1,0,0),(366869,4,301304950893207025,1,0,0),(366889,4,378655567030611773,1,0,0),(366907,4,0,0,0,0),(366917,4,671446102906972801,1,0,0),(366923,4,531559259325056815,1,0,0),(366953,4,130272272110137853,1,0,0),(366973,4,614093924116252649,1,0,0)]
def pmLateBlock314983_58 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(367007,4,150128321920671259,1,0,0),(367019,4,0,0,0,0),(367027,4,329865234606459047,1,0,0),(367033,4,291176314885634669,1,0,0),(367049,4,182374209186644509,1,0,0),(367069,4,468618675004641545,1,0,0),(367097,4,0,0,0,0),(367127,4,38642246061668995,1,0,0),(367139,4,109177906933452535,1,0,0),(367163,4,341948614173283327,1,0,0),(367219,4,0,0,0,0),(367229,4,652538147197096681,1,0,0),(367243,4,52257904569862895,1,1,1),(367259,4,93485974715033887,1,0,0),(367273,4,307979634758215613,1,0,0),(367307,4,688697061229682095,1,0,0),(367309,4,0,0,0,0),(367313,4,0,0,0,0),(367357,4,0,0,0,0),(367369,4,395421145427777501,1,0,0),(367397,4,603991109726066209,1,0,0),(367427,4,98920231535535703,1,0,0),(367453,4,431442506051772809,1,0,0),(367457,4,425820124740894949,1,0,0),(367469,4,581980368263063737,1,0,0),(367519,4,385504064450432027,1,0,0),(367547,4,447323841157824127,1,0,0),(367573,4,400600544518870577,1,0,0),(367597,4,279117805690961465,1,0,0),(367603,4,153446865882069863,1,0,0),(367637,4,766671963174870769,1,0,0),(367649,4,736668597861739813,1,0,0),(367663,4,0,0,0,0),(367673,4,712348257069198829,1,0,0),(367687,4,0,0,0,0),(367699,4,168501637632416903,1,0,0),(367733,4,548102974647177745,1,0,0),(367777,4,64285558307531429,1,1,1),(367789,4,131974576025101433,1,0,0),(367819,4,326457006442918319,1,0,0),(367849,4,700016396023855229,1,0,0),(367853,4,108930486842821945,1,0,0),(367867,4,511276846039550015,1,0,0),(367883,4,392492604421024879,1,0,0),(367889,4,193750272002577781,1,0,0),(367909,4,348106551152184353,1,0,0),(367957,4,312548419115053745,1,0,0)]
def pmLateBlock314983_59 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(368029,4,514079161947286601,1,0,0),(368059,4,519218698014251135,1,0,0),(368083,4,658568904043598087,1,0,0),(368099,4,623070847872251959,1,0,0),(368107,4,414279441798861071,1,0,0),(368129,4,0,0,0,0),(368149,4,704202985266245873,1,0,0),(368153,4,290851184369033869,1,0,0),(368189,4,566603945326347817,1,0,0),(368197,4,16678390005364097,1,1,1),(368227,4,0,0,0,0),(368233,4,292957087140813053,1,0,0),(368273,4,296757079316061685,1,0,0),(368279,4,0,0,0,0),(368287,4,0,0,0,0),(368293,4,141203027263693985,1,0,0),(368323,4,128631147074379479,1,0,0),(368359,4,0,0,0,0),(368363,4,595806788581977103,1,0,0),(368399,4,296458551546277867,1,0,0),(368443,4,369268987526161151,1,0,0),(368507,4,470544170704713151,1,0,0),(368513,4,644070291438764101,1,0,0),(368539,4,0,0,0,0),(368597,4,94326754501148209,1,0,0),(368609,4,0,0,0,0),(368633,4,319254149359290157,1,0,0),(368647,4,0,0,0,0),(368653,4,0,0,0,0),(368689,4,0,0,0,0),(368717,4,0,0,0,0),(368729,4,642591253399581517,1,0,0),(368737,4,162970435601795045,1,0,0),(368773,4,379946296711766081,1,0,0),(368783,4,118685829695636587,1,0,0),(368833,4,383467137807751685,1,0,0),(368857,4,780824422181220557,1,0,0),(368899,4,109886761302700439,1,0,0),(368939,4,0,0,0,0),(368947,4,0,0,0,0)]
def pmLateBlock314983_60 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(369007,4,0,0,0,0),(369023,4,266754318870346939,1,0,0),(369029,4,0,0,0,0),(369067,4,0,0,0,0),(369077,4,0,0,0,0),(369079,4,0,0,0,0),(369119,4,202386372616828123,1,0,0),(369133,4,0,0,0,0),(369137,4,160224512647173397,1,0,0),(369143,4,0,0,0,0),(369169,4,0,0,0,0),(369197,4,0,0,0,0),(369247,4,468546483002997851,1,0,0),(369253,4,469599692490169313,1,0,0),(369263,4,208980619367896843,1,0,0),(369269,4,560570322647404561,1,0,0),(369283,4,0,0,0,0),(369319,4,253356784811663795,1,0,0),(369353,4,0,0,0,0),(369407,4,0,0,0,0),(369469,4,274543474339291433,1,0,0),(369487,4,0,0,0,0),(369539,4,338718901839176983,1,0,0),(369553,4,0,0,0,0),(369637,4,0,0,0,0),(369647,4,0,0,0,0),(369659,4,112844058808480063,1,0,0),(369673,4,0,0,0,0),(369703,4,0,0,0,0),(369709,4,767797920042216185,1,0,0),(369739,4,5077381125766703,1,1,3),(369793,4,317969253678950213,1,0,0),(369827,4,0,0,0,0),(369829,4,0,0,0,0),(369833,4,0,0,0,0),(369877,4,0,0,0,0),(369893,4,0,0,0,0),(369913,4,622706793480392237,1,0,0),(369917,4,41437930561511017,1,0,0),(369947,4,0,0,0,0),(369959,4,0,0,0,0),(369983,4,0,0,0,0),(369997,4,0,0,0,0)]
def pmLateBlock314983_61 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(370003,4,77046363148919687,1,0,0),(370009,4,0,0,0,0),(370033,4,0,0,0,0),(370057,4,0,0,0,0),(370067,4,0,0,0,0),(370103,4,0,0,0,0),(370159,4,0,0,0,0),(370169,4,0,0,0,0),(370193,4,149146292436318325,1,0,0),(370199,4,0,0,0,0),(370207,4,0,0,0,0),(370213,4,511237372513204001,1,0,0),(370247,4,0,0,0,0),(370373,4,0,0,0,0),(370387,4,0,0,0,0),(370423,4,402168106969792547,1,0,0),(370439,4,402329885009267155,1,0,0),(370463,4,565460905169116315,1,0,0),(370477,4,0,0,0,0),(370493,4,0,0,0,0),(370529,4,0,0,0,0),(370537,4,0,0,0,0),(370547,4,0,0,0,0),(370597,4,0,0,0,0),(370603,4,0,0,0,0),(370613,4,711242819362215889,1,0,0),(370619,4,0,0,0,0),(370663,4,0,0,0,0),(370673,4,0,0,0,0),(370687,4,0,0,0,0),(370723,4,0,0,0,0),(370759,4,133224367902331283,1,0,0),(370793,4,0,0,0,0),(370813,4,0,0,0,0),(370837,4,0,0,0,0),(370873,4,0,0,0,0),(370879,4,0,0,0,0),(370883,4,0,0,0,0),(370897,4,0,0,0,0),(370919,4,0,0,0,0),(370949,4,0,0,0,0)]
def pmLateBlock314983_62 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(371027,4,0,0,0,0),(371069,4,0,0,0,0),(371083,4,0,0,0,0),(371087,4,0,0,0,0),(371143,4,0,0,0,0),(371153,4,0,0,0,0),(371177,4,0,0,0,0),(371179,4,0,0,0,0),(371213,4,0,0,0,0),(371227,4,0,0,0,0),(371233,4,0,0,0,0),(371237,4,0,0,0,0),(371249,4,0,0,0,0),(371257,4,0,0,0,0),(371299,4,0,0,0,0),(371303,4,0,0,0,0),(371339,4,0,0,0,0),(371353,4,0,0,0,0),(371359,4,0,0,0,0),(371383,4,0,0,0,0),(371387,4,0,0,0,0),(371389,4,0,0,0,0),(371417,4,0,0,0,0),(371447,4,0,0,0,0),(371453,4,0,0,0,0),(371479,4,0,0,0,0),(371509,4,0,0,0,0),(371513,4,0,0,0,0),(371549,4,0,0,0,0),(371573,4,0,0,0,0),(371587,4,0,0,0,0),(371627,4,0,0,0,0),(371633,4,0,0,0,0),(371639,4,0,0,0,0),(371663,4,0,0,0,0),(371669,4,0,0,0,0),(371699,4,0,0,0,0),(371719,4,0,0,0,0),(371737,4,0,0,0,0),(371779,4,0,0,0,0),(371797,4,0,0,0,0),(371837,4,0,0,0,0),(371843,4,0,0,0,0),(371857,4,0,0,0,0),(371873,4,0,0,0,0),(371927,4,0,0,0,0),(371929,4,0,0,0,0),(371957,4,0,0,0,0)]
def pmLateBlock314983_63 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(372013,4,0,0,0,0),(372049,4,0,0,0,0),(372059,4,0,0,0,0),(372067,4,0,0,0,0),(372137,4,0,0,0,0),(372167,4,0,0,0,0),(372173,4,0,0,0,0),(372179,4,0,0,0,0),(372223,4,0,0,0,0),(372263,4,0,0,0,0),(372269,4,0,0,0,0),(372277,4,0,0,0,0),(372293,4,0,0,0,0),(372299,4,0,0,0,0),(372313,4,0,0,0,0),(372353,4,0,0,0,0),(372367,4,0,0,0,0),(372377,4,0,0,0,0),(372397,4,0,0,0,0),(372409,4,0,0,0,0),(372413,4,0,0,0,0),(372473,4,0,0,0,0),(372497,4,0,0,0,0),(372523,4,0,0,0,0),(372539,4,0,0,0,0),(372607,4,0,0,0,0),(372613,4,0,0,0,0),(372629,4,0,0,0,0),(372637,4,0,0,0,0),(372677,4,0,0,0,0),(372689,4,0,0,0,0),(372707,4,0,0,0,0),(372719,4,0,0,0,0),(372733,4,0,0,0,0),(372763,4,0,0,0,0),(372769,4,0,0,0,0),(372773,4,0,0,0,0),(372797,4,0,0,0,0),(372803,4,0,0,0,0),(372809,4,0,0,0,0),(372817,4,0,0,0,0),(372829,4,0,0,0,0),(372833,4,0,0,0,0),(372839,4,0,0,0,0),(372847,4,0,0,0,0),(372859,4,0,0,0,0),(372917,4,0,0,0,0),(372943,4,0,0,0,0),(372973,4,0,0,0,0),(372979,4,0,0,0,0)]
def pmLateBlock314983_64 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(373007,4,0,0,0,0),(373019,4,0,0,0,0),(373049,4,0,0,0,0),(373063,4,0,0,0,0),(373127,4,0,0,0,0),(373187,4,0,0,0,0),(373193,4,0,0,0,0),(373207,4,0,0,0,0),(373229,4,0,0,0,0),(373273,4,0,0,0,0),(373327,4,0,0,0,0),(373343,4,0,0,0,0),(373349,4,0,0,0,0),(373357,4,0,0,0,0),(373363,4,0,0,0,0),(373379,4,0,0,0,0),(373393,4,0,0,0,0),(373447,4,0,0,0,0),(373453,4,0,0,0,0),(373459,4,0,0,0,0),(373463,4,0,0,0,0),(373487,4,0,0,0,0),(373489,4,0,0,0,0),(373517,4,0,0,0,0),(373567,4,0,0,0,0),(373613,4,0,0,0,0),(373649,4,0,0,0,0),(373657,4,0,0,0,0),(373669,4,0,0,0,0),(373693,4,0,0,0,0),(373753,4,0,0,0,0),(373757,4,0,0,0,0),(373777,4,0,0,0,0),(373783,4,0,0,0,0),(373823,4,0,0,0,0),(373837,4,0,0,0,0),(373859,4,0,0,0,0),(373903,4,0,0,0,0),(373909,4,0,0,0,0),(373937,4,0,0,0,0),(373943,4,0,0,0,0),(373963,4,0,0,0,0),(373987,4,0,0,0,0),(373999,4,0,0,0,0)]
def pmLateBlock314983_68 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(377717,4,0,0,0,0),(377737,4,0,0,0,0),(377779,3,0,0,0,0),(377789,3,0,0,0,0),(377809,3,0,0,0,0),(377827,3,0,0,0,0),(377843,3,0,0,0,0),(377873,3,0,0,0,0),(377887,3,0,0,0,0),(377963,3,0,0,0,0),(377999,3,0,0,0,0)]
def pmLateBlock314983_69 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(378019,3,0,0,0,0),(378023,3,0,0,0,0),(378083,3,0,0,0,0),(378089,3,0,0,0,0),(378137,3,0,0,0,0),(378149,3,0,0,0,0),(378163,3,0,0,0,0),(378167,3,0,0,0,0),(378179,3,0,0,0,0),(378193,3,0,0,0,0),(378223,3,0,0,0,0),(378229,3,0,0,0,0),(378269,3,0,0,0,0),(378277,3,0,0,0,0),(378283,3,0,0,0,0),(378317,3,0,0,0,0),(378353,3,0,0,0,0),(378439,3,0,0,0,0),(378467,3,0,0,0,0),(378493,3,0,0,0,0),(378503,3,0,0,0,0),(378509,3,0,0,0,0),(378523,3,0,0,0,0),(378559,3,0,0,0,0),(378569,3,0,0,0,0),(378583,3,0,0,0,0),(378593,3,0,0,0,0),(378619,3,0,0,0,0),(378629,3,0,0,0,0),(378667,3,0,0,0,0),(378683,3,0,0,0,0),(378713,3,0,0,0,0),(378739,3,0,0,0,0),(378779,3,0,0,0,0),(378793,3,0,0,0,0),(378809,3,0,0,0,0),(378817,3,0,0,0,0),(378823,3,0,0,0,0),(378893,3,0,0,0,0),(378919,3,0,0,0,0),(378929,3,0,0,0,0),(378949,3,0,0,0,0),(378977,3,0,0,0,0),(378997,3,0,0,0,0)]
def pmLateBlock314983_70 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(379007,3,0,0,0,0),(379013,3,0,0,0,0),(379033,3,0,0,0,0),(379039,3,0,0,0,0),(379073,3,0,0,0,0),(379087,3,0,0,0,0),(379097,3,0,0,0,0),(379123,3,0,0,0,0),(379133,3,0,0,0,0),(379147,3,0,0,0,0),(379157,3,0,0,0,0),(379187,3,0,0,0,0),(379189,3,0,0,0,0),(379199,3,0,0,0,0),(379207,3,0,0,0,0),(379273,3,0,0,0,0),(379277,3,0,0,0,0),(379283,3,0,0,0,0),(379307,3,0,0,0,0),(379319,3,0,0,0,0),(379333,3,0,0,0,0),(379343,3,0,0,0,0),(379369,3,0,0,0,0),(379397,3,0,0,0,0),(379417,3,0,0,0,0),(379433,3,0,0,0,0),(379439,3,0,0,0,0),(379459,3,0,0,0,0),(379549,3,0,0,0,0),(379573,3,0,0,0,0),(379579,3,0,0,0,0),(379607,3,0,0,0,0),(379633,3,0,0,0,0),(379649,3,0,0,0,0),(379663,3,0,0,0,0),(379679,3,0,0,0,0),(379693,3,0,0,0,0),(379699,3,0,0,0,0),(379703,3,0,0,0,0),(379727,3,0,0,0,0),(379777,3,0,0,0,0),(379787,3,0,0,0,0),(379817,3,0,0,0,0),(379837,3,0,0,0,0),(379853,3,0,0,0,0),(379859,3,0,0,0,0),(379889,3,0,0,0,0),(379903,3,0,0,0,0),(379909,3,0,0,0,0),(379913,3,0,0,0,0),(379927,3,0,0,0,0),(379963,3,0,0,0,0),(379979,3,0,0,0,0),(379993,3,0,0,0,0),(379997,3,0,0,0,0),(379999,3,0,0,0,0)]
def pmLateBlock314983_71 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(380047,3,0,0,0,0),(380117,3,0,0,0,0),(380147,3,0,0,0,0),(380179,3,0,0,0,0),(380189,3,0,0,0,0),(380197,3,0,0,0,0),(380203,3,0,0,0,0),(380207,3,0,0,0,0),(380267,3,0,0,0,0),(380299,3,0,0,0,0),(380309,3,0,0,0,0),(380327,3,0,0,0,0),(380329,3,0,0,0,0),(380333,3,0,0,0,0),(380363,3,0,0,0,0),(380377,3,0,0,0,0),(380383,3,0,0,0,0)]
def pmScan3LateData314983 : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := [[],[],[],[],pmLateBlock314983_4,pmLateBlock314983_5,pmLateBlock314983_6,pmLateBlock314983_7,pmLateBlock314983_8,pmLateBlock314983_9,pmLateBlock314983_10,pmLateBlock314983_11,pmLateBlock314983_12,pmLateBlock314983_13,pmLateBlock314983_14,pmLateBlock314983_15,pmLateBlock314983_16,pmLateBlock314983_17,pmLateBlock314983_18,pmLateBlock314983_19,pmLateBlock314983_20,pmLateBlock314983_21,pmLateBlock314983_22,pmLateBlock314983_23,pmLateBlock314983_24,pmLateBlock314983_25,pmLateBlock314983_26,pmLateBlock314983_27,pmLateBlock314983_28,pmLateBlock314983_29,pmLateBlock314983_30,pmLateBlock314983_31,pmLateBlock314983_32,pmLateBlock314983_33,pmLateBlock314983_34,pmLateBlock314983_35,pmLateBlock314983_36,pmLateBlock314983_37,pmLateBlock314983_38,pmLateBlock314983_39,pmLateBlock314983_40,pmLateBlock314983_41,pmLateBlock314983_42,pmLateBlock314983_43,pmLateBlock314983_44,pmLateBlock314983_45,pmLateBlock314983_46,pmLateBlock314983_47,pmLateBlock314983_48,pmLateBlock314983_49,pmLateBlock314983_50,pmLateBlock314983_51,pmLateBlock314983_52,pmLateBlock314983_53,pmLateBlock314983_54,pmLateBlock314983_55,pmLateBlock314983_56,pmLateBlock314983_57,pmLateBlock314983_58,pmLateBlock314983_59,pmLateBlock314983_60,pmLateBlock314983_61,pmLateBlock314983_62,pmLateBlock314983_63,pmLateBlock314983_64,[],[],[],pmLateBlock314983_68,pmLateBlock314983_69,pmLateBlock314983_70,pmLateBlock314983_71,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_4 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 4 pmScan3LateData314983[4]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_5 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 5 pmScan3LateData314983[5]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_6 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 6 pmScan3LateData314983[6]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_7 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 7 pmScan3LateData314983[7]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_8 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 8 pmScan3LateData314983[8]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_9 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 9 pmScan3LateData314983[9]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_10 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 10 pmScan3LateData314983[10]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_11 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 11 pmScan3LateData314983[11]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_12 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 12 pmScan3LateData314983[12]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_13 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 13 pmScan3LateData314983[13]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_14 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 14 pmScan3LateData314983[14]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_15 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 15 pmScan3LateData314983[15]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_16 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 16 pmScan3LateData314983[16]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_17 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 17 pmScan3LateData314983[17]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_18 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 18 pmScan3LateData314983[18]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_19 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 19 pmScan3LateData314983[19]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_20 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 20 pmScan3LateData314983[20]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_21 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 21 pmScan3LateData314983[21]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_22 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 22 pmScan3LateData314983[22]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_23 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 23 pmScan3LateData314983[23]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_24 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 24 pmScan3LateData314983[24]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_25 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 25 pmScan3LateData314983[25]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_26 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 26 pmScan3LateData314983[26]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_27 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 27 pmScan3LateData314983[27]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_28 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 28 pmScan3LateData314983[28]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_29 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 29 pmScan3LateData314983[29]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_30 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 30 pmScan3LateData314983[30]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_31 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 31 pmScan3LateData314983[31]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_32 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 32 pmScan3LateData314983[32]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_33 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 33 pmScan3LateData314983[33]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_34 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 34 pmScan3LateData314983[34]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_35 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 35 pmScan3LateData314983[35]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_36 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 36 pmScan3LateData314983[36]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_37 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 37 pmScan3LateData314983[37]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_38 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 38 pmScan3LateData314983[38]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_39 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 39 pmScan3LateData314983[39]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_40 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 40 pmScan3LateData314983[40]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_41 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 41 pmScan3LateData314983[41]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_42 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 42 pmScan3LateData314983[42]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_43 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 43 pmScan3LateData314983[43]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_44 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 44 pmScan3LateData314983[44]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_45 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 45 pmScan3LateData314983[45]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_46 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 46 pmScan3LateData314983[46]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_47 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 47 pmScan3LateData314983[47]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_48 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 48 pmScan3LateData314983[48]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_49 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 49 pmScan3LateData314983[49]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_50 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 50 pmScan3LateData314983[50]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_51 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 51 pmScan3LateData314983[51]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_52 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 52 pmScan3LateData314983[52]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_53 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 53 pmScan3LateData314983[53]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_54 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 54 pmScan3LateData314983[54]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_55 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 55 pmScan3LateData314983[55]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_56 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 56 pmScan3LateData314983[56]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_57 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 57 pmScan3LateData314983[57]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_58 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 58 pmScan3LateData314983[58]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_59 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 59 pmScan3LateData314983[59]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_60 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 60 pmScan3LateData314983[60]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_61 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 61 pmScan3LateData314983[61]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_62 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 62 pmScan3LateData314983[62]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_63 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 63 pmScan3LateData314983[63]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_64 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 64 pmScan3LateData314983[64]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_68 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 68 pmScan3LateData314983[68]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_69 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 69 pmScan3LateData314983[69]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_70 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 70 pmScan3LateData314983[70]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983_71 : pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 71 pmScan3LateData314983[71]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314983All (i : ℕ) (ha : BlueP411SparseU.scan3Allowed i) :
    pmScan3ResidualBlockCert pmScan3SharedUAt 314983 397197 i pmScan3LateData314983[i]! := by
  unfold BlueP411SparseU.scan3Allowed at ha
  by_cases hh36 : i<36
  ·
    by_cases hh20 : i<20
    ·
      by_cases hh12 : i<12
      ·
        by_cases hh8 : i<8
        ·
          by_cases hh6 : i<6
          ·
            by_cases hh5 : i<5
            ·
              have he : i=4 := by omega
              subst i
              exact pmScan3LateCert314983_4
            ·
              have he : i=5 := by omega
              subst i
              exact pmScan3LateCert314983_5
          ·
            by_cases hh7 : i<7
            ·
              have he : i=6 := by omega
              subst i
              exact pmScan3LateCert314983_6
            ·
              have he : i=7 := by omega
              subst i
              exact pmScan3LateCert314983_7
        ·
          by_cases hh10 : i<10
          ·
            by_cases hh9 : i<9
            ·
              have he : i=8 := by omega
              subst i
              exact pmScan3LateCert314983_8
            ·
              have he : i=9 := by omega
              subst i
              exact pmScan3LateCert314983_9
          ·
            by_cases hh11 : i<11
            ·
              have he : i=10 := by omega
              subst i
              exact pmScan3LateCert314983_10
            ·
              have he : i=11 := by omega
              subst i
              exact pmScan3LateCert314983_11
      ·
        by_cases hh16 : i<16
        ·
          by_cases hh14 : i<14
          ·
            by_cases hh13 : i<13
            ·
              have he : i=12 := by omega
              subst i
              exact pmScan3LateCert314983_12
            ·
              have he : i=13 := by omega
              subst i
              exact pmScan3LateCert314983_13
          ·
            by_cases hh15 : i<15
            ·
              have he : i=14 := by omega
              subst i
              exact pmScan3LateCert314983_14
            ·
              have he : i=15 := by omega
              subst i
              exact pmScan3LateCert314983_15
        ·
          by_cases hh18 : i<18
          ·
            by_cases hh17 : i<17
            ·
              have he : i=16 := by omega
              subst i
              exact pmScan3LateCert314983_16
            ·
              have he : i=17 := by omega
              subst i
              exact pmScan3LateCert314983_17
          ·
            by_cases hh19 : i<19
            ·
              have he : i=18 := by omega
              subst i
              exact pmScan3LateCert314983_18
            ·
              have he : i=19 := by omega
              subst i
              exact pmScan3LateCert314983_19
    ·
      by_cases hh28 : i<28
      ·
        by_cases hh24 : i<24
        ·
          by_cases hh22 : i<22
          ·
            by_cases hh21 : i<21
            ·
              have he : i=20 := by omega
              subst i
              exact pmScan3LateCert314983_20
            ·
              have he : i=21 := by omega
              subst i
              exact pmScan3LateCert314983_21
          ·
            by_cases hh23 : i<23
            ·
              have he : i=22 := by omega
              subst i
              exact pmScan3LateCert314983_22
            ·
              have he : i=23 := by omega
              subst i
              exact pmScan3LateCert314983_23
        ·
          by_cases hh26 : i<26
          ·
            by_cases hh25 : i<25
            ·
              have he : i=24 := by omega
              subst i
              exact pmScan3LateCert314983_24
            ·
              have he : i=25 := by omega
              subst i
              exact pmScan3LateCert314983_25
          ·
            by_cases hh27 : i<27
            ·
              have he : i=26 := by omega
              subst i
              exact pmScan3LateCert314983_26
            ·
              have he : i=27 := by omega
              subst i
              exact pmScan3LateCert314983_27
      ·
        by_cases hh32 : i<32
        ·
          by_cases hh30 : i<30
          ·
            by_cases hh29 : i<29
            ·
              have he : i=28 := by omega
              subst i
              exact pmScan3LateCert314983_28
            ·
              have he : i=29 := by omega
              subst i
              exact pmScan3LateCert314983_29
          ·
            by_cases hh31 : i<31
            ·
              have he : i=30 := by omega
              subst i
              exact pmScan3LateCert314983_30
            ·
              have he : i=31 := by omega
              subst i
              exact pmScan3LateCert314983_31
        ·
          by_cases hh34 : i<34
          ·
            by_cases hh33 : i<33
            ·
              have he : i=32 := by omega
              subst i
              exact pmScan3LateCert314983_32
            ·
              have he : i=33 := by omega
              subst i
              exact pmScan3LateCert314983_33
          ·
            by_cases hh35 : i<35
            ·
              have he : i=34 := by omega
              subst i
              exact pmScan3LateCert314983_34
            ·
              have he : i=35 := by omega
              subst i
              exact pmScan3LateCert314983_35
  ·
    by_cases hh52 : i<52
    ·
      by_cases hh44 : i<44
      ·
        by_cases hh40 : i<40
        ·
          by_cases hh38 : i<38
          ·
            by_cases hh37 : i<37
            ·
              have he : i=36 := by omega
              subst i
              exact pmScan3LateCert314983_36
            ·
              have he : i=37 := by omega
              subst i
              exact pmScan3LateCert314983_37
          ·
            by_cases hh39 : i<39
            ·
              have he : i=38 := by omega
              subst i
              exact pmScan3LateCert314983_38
            ·
              have he : i=39 := by omega
              subst i
              exact pmScan3LateCert314983_39
        ·
          by_cases hh42 : i<42
          ·
            by_cases hh41 : i<41
            ·
              have he : i=40 := by omega
              subst i
              exact pmScan3LateCert314983_40
            ·
              have he : i=41 := by omega
              subst i
              exact pmScan3LateCert314983_41
          ·
            by_cases hh43 : i<43
            ·
              have he : i=42 := by omega
              subst i
              exact pmScan3LateCert314983_42
            ·
              have he : i=43 := by omega
              subst i
              exact pmScan3LateCert314983_43
      ·
        by_cases hh48 : i<48
        ·
          by_cases hh46 : i<46
          ·
            by_cases hh45 : i<45
            ·
              have he : i=44 := by omega
              subst i
              exact pmScan3LateCert314983_44
            ·
              have he : i=45 := by omega
              subst i
              exact pmScan3LateCert314983_45
          ·
            by_cases hh47 : i<47
            ·
              have he : i=46 := by omega
              subst i
              exact pmScan3LateCert314983_46
            ·
              have he : i=47 := by omega
              subst i
              exact pmScan3LateCert314983_47
        ·
          by_cases hh50 : i<50
          ·
            by_cases hh49 : i<49
            ·
              have he : i=48 := by omega
              subst i
              exact pmScan3LateCert314983_48
            ·
              have he : i=49 := by omega
              subst i
              exact pmScan3LateCert314983_49
          ·
            by_cases hh51 : i<51
            ·
              have he : i=50 := by omega
              subst i
              exact pmScan3LateCert314983_50
            ·
              have he : i=51 := by omega
              subst i
              exact pmScan3LateCert314983_51
    ·
      by_cases hh60 : i<60
      ·
        by_cases hh56 : i<56
        ·
          by_cases hh54 : i<54
          ·
            by_cases hh53 : i<53
            ·
              have he : i=52 := by omega
              subst i
              exact pmScan3LateCert314983_52
            ·
              have he : i=53 := by omega
              subst i
              exact pmScan3LateCert314983_53
          ·
            by_cases hh55 : i<55
            ·
              have he : i=54 := by omega
              subst i
              exact pmScan3LateCert314983_54
            ·
              have he : i=55 := by omega
              subst i
              exact pmScan3LateCert314983_55
        ·
          by_cases hh58 : i<58
          ·
            by_cases hh57 : i<57
            ·
              have he : i=56 := by omega
              subst i
              exact pmScan3LateCert314983_56
            ·
              have he : i=57 := by omega
              subst i
              exact pmScan3LateCert314983_57
          ·
            by_cases hh59 : i<59
            ·
              have he : i=58 := by omega
              subst i
              exact pmScan3LateCert314983_58
            ·
              have he : i=59 := by omega
              subst i
              exact pmScan3LateCert314983_59
      ·
        by_cases hh64 : i<64
        ·
          by_cases hh62 : i<62
          ·
            by_cases hh61 : i<61
            ·
              have he : i=60 := by omega
              subst i
              exact pmScan3LateCert314983_60
            ·
              have he : i=61 := by omega
              subst i
              exact pmScan3LateCert314983_61
          ·
            by_cases hh63 : i<63
            ·
              have he : i=62 := by omega
              subst i
              exact pmScan3LateCert314983_62
            ·
              have he : i=63 := by omega
              subst i
              exact pmScan3LateCert314983_63
        ·
          by_cases hh69 : i<69
          ·
            by_cases hh68 : i<68
            ·
              have he : i=64 := by omega
              subst i
              exact pmScan3LateCert314983_64
            ·
              have he : i=68 := by omega
              subst i
              exact pmScan3LateCert314983_68
          ·
            by_cases hh70 : i<70
            ·
              have he : i=69 := by omega
              subst i
              exact pmScan3LateCert314983_69
            ·
              by_cases hh71 : i<71
              ·
                have he : i=70 := by omega
                subst i
                exact pmScan3LateCert314983_70
              ·
                have he : i=71 := by omega
                subst i
                exact pmScan3LateCert314983_71

def pmLateBlock314989_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmLateBlock314989_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := []
def pmLateBlock314989_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(315013,42,123428551614674531,1,10,38518408644641),(315037,41,159999433178146427,1,10,37418897016865),(315047,41,440539831159778809,1,9,1170414306372),(315059,41,579281164478535253,1,9,2371998486593),(315067,41,310846787027315933,1,9,6632571439137),(315083,41,502606745767316845,1,9,2235632259107),(315097,41,276271345874030471,1,9,1169344726081),(315103,41,289609528068083057,1,9,1136053519394),(315109,41,356961149363220419,1,9,1169341580449),(315179,41,48967254502461133,1,9,2303279008833),(315193,41,383260744800417767,1,9,2234524929057),(315199,41,422451357871562705,1,9,1136053552165),(315223,41,377372151031041449,1,9,2234524928033),(315247,41,238185643299672065,1,9,1272419746881),(315257,41,376896351614869543,1,9,4467908970561),(315269,41,312456379342444387,1,9,1172561822946),(315313,40,571261848045217055,1,9,1136053519395),(315349,40,318152562271597619,1,9,2234524928033),(315373,40,399146660738981195,1,9,1203700270145),(315377,40,357191405453418847,1,9,2268885715201),(315409,40,618715113297449855,1,8,69828904001),(315437,40,800639253630859,1,9,2235632257059),(315467,40,383215138918698733,1,9,3335110428706),(315493,40,54324313643658563,1,9,1169340531777),(315517,40,172744484442628955,1,9,1136053519394),(315527,39,174505842748220377,1,9,2236672444450),(315529,39,556246186279157303,1,9,1203700270145),(315559,39,555211553538548729,1,8,38689375266),(315569,39,359289804552156703,1,9,2303312563265),(315593,39,590253975490956919,1,8,73051210946),(315599,39,443805260876885857,1,9,3368397342817),(315613,39,530629971976676027,1,8,36541891618),(315643,39,140129859132901661,1,9,3334036555809),(315677,39,478721671210450171,1,8,36575447074),(315697,39,549762555580739231,1,8,36541891618),(315703,39,536630257505569673,1,8,36541957155),(315739,39,163639126063621757,1,9,6632571439137),(315779,38,500539799856614053,1,8,36609002533),(315803,38,227757836610602173,1,9,1170414371907),(315829,38,352457482409701139,1,9,2234524928033),(315857,38,44533566242064703,1,9,1170414437442),(315893,38,594446818304312659,1,8,69863508065),(315899,38,648060142165408285,1,8,70902776899),(315937,38,236071753322969999,1,8,35535226913),(315949,38,666880209231729035,1,8,69828904001),(315977,38,68672849253928951,1,9,2268886763585)]
def pmLateBlock314989_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(316003,38,453695780305047173,1,8,35568781345),(316033,38,371638846126011887,1,8,35501673505),(316067,37,504263484006241477,1,8,71976420546),(316073,37,344149435028227159,1,8,71979566338),(316087,37,529477122030924041,1,8,36541891618),(316097,37,380647061375355439,1,8,36609001508),(316109,37,260123254144939819,1,8,69864556641),(316133,37,236680941700594627,1,8,138582985793),(316139,37,448276883923179661,1,8,207302465601),(316153,37,193077242219312039,1,8,37615633442),(316189,37,429325152142407419,1,8,37615633442),(316193,37,374981475889826959,1,8,71977469090),(316213,37,409179690711458963,1,8,36541957155),(316223,37,280534685547230161,1,8,71976486018),(316243,37,267946311565603829,1,8,69829952609),(316259,37,479861033101311877,1,8,38723094562),(316297,37,231287820575170871,1,8,35501672481),(316339,36,541770520008633173,1,8,36541891622),(316343,36,16647178207260169,1,9,1171493291106),(316363,36,389863472732128877,1,8,104190739521),(316403,36,496841396038448533,1,8,70902711366),(316423,36,30257693138682713,1,9,1169340531777),(316439,36,354507707232792169,1,8,37649188898),(316453,36,609444325750133507,1,8,104189690945),(316469,36,480955615006946707,1,8,71976485986),(316493,36,603211901367712939,1,8,75198694498),(316507,36,262191719434391933,1,8,35501672481),(316567,36,339974827695644393,1,8,35501672481),(316577,36,225027127383950863,1,8,36575545378),(316633,35,99623469827704199,1,8,37615633442),(316637,35,332557163623909051,1,8,36575447074),(316649,35,621164396653782679,1,7,1144031329),(316663,35,458074698602461001,1,8,35501672481),(316697,35,556931823542881735,1,7,1142983745),(316699,35,536892874597476413,1,7,1109427265),(316703,35,394702765361773489,1,8,69865605217),(316717,35,552623977891812491,1,7,1110475841),(316753,35,218684105506084031,1,8,69828904033),(316759,35,176957113065319337,1,8,35501672481),(316769,35,98667076327486159,1,8,71979566178),(316777,35,569201381301397271,1,7,1141934113),(316783,35,312782736208139777,1,8,36541891618),(316817,35,327506965213315327,1,8,69862459489),(316819,35,107476024303626293,1,8,36541891619),(316847,35,499163082336802369,1,7,1243646017),(316853,35,554973957746062099,1,7,1144031361),(316859,35,590874012042728413,1,7,2183201859),(316879,35,6203135917130849,1,8,37615633442),(316903,35,75187509602975033,1,8,36541957156),(316907,35,105037015929691021,1,8,70903727170),(316937,34,269287529416831927,1,8,69862459489),(316957,34,596313819322315259,1,7,1209042977)]
def pmLateBlock314989_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(317029,34,280548105015851843,1,8,36541891622),(317047,34,305653496975777993,1,8,35501672481),(317063,34,243705471757897177,1,8,138582986817),(317077,34,469918979903845619,1,7,2182153252),(317089,34,427911091053799439,1,7,1141934113),(317123,34,132489205301418469,1,8,69863508097),(317159,34,513397752609607225,1,7,2183234627),(317179,34,164493914370893597,1,8,35501672481),(317189,34,412444987297764067,1,7,3257042018),(317197,34,258145725561703787,1,7,1141934113),(317209,34,191937611408150471,1,7,1141935137),(317257,34,310730668216296695,1,7,1141935137),(317263,33,624001076027859425,1,7,1109427265),(317267,33,70902522388316149,1,8,69896013889),(317279,33,543472204675568113,1,7,2183201860),(317323,33,130600227761573933,1,7,1109427265),(317327,33,385568722753925665,1,7,2215709730),(317333,33,258308456209806835,1,7,2183201861),(317363,33,292421356471441237,1,7,1144036417),(317399,33,536912486718954025,1,7,2183300163),(317419,33,555131910981861773,1,7,2182153252),(317453,33,184299477386284651,1,7,3257009474),(317459,33,28456251132197557,1,7,1142982753),(317483,33,168407458164262861,1,7,3289516066),(317489,33,394763101839271327,1,7,3289483298),(317503,33,207004616090883281,1,7,4329735202),(317539,33,223804411800641669,1,7,5403378722),(317557,33,340314427925977043,1,7,1109427265),(317587,33,494832613056301877,1,7,3255895074),(317593,33,202628137195520327,1,7,1141935137),(317599,33,164377309535654705,1,7,1242597409),(317617,32,676087171705527839,1,7,1109427265),(317663,32,322061528150734705,1,7,1210092609),(317693,32,534646711477176283,1,7,2282850339),(317729,32,489370200396755599,1,7,1144031329),(317743,32,572207872374033857,1,7,2182153250),(317777,32,162456365462952127,1,7,3256943810),(317783,32,498288994688250793,1,7,2249328675),(317789,32,61123786695407419,1,7,3259040866),(317797,32,596097639000053315,1,6,68193313),(317827,32,257878918611284645,1,7,2182153250),(317839,32,300417306120424481,1,7,1111524417),(317887,32,387307194149127761,1,7,2182153250),(317903,32,97934598983353441,1,7,3257107554),(317923,32,474397287605497349,1,7,1141934113),(317957,32,403789122891640291,1,7,2184250434),(317959,32,376579402577872217,1,7,1141934113),(317963,32,336579195219011245,1,7,2249264166),(317987,31,222823716502187077,1,7,6478169186)]
def pmLateBlock314989_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(318007,31,643369452743199881,1,6,36734017),(318023,31,350209317913679257,1,7,2215709730),(318077,31,228799004663014747,1,7,3256943778),(318103,31,472950381223121129,1,6,36734049),(318107,31,198476846649130429,1,7,2183201860),(318173,31,93400623238714555,1,7,1344310337),(318203,31,489970335705624349,1,6,37815458),(318209,31,625259732756317807,1,6,68257826),(318229,31,485667686512094579,1,6,34669602),(318233,31,414523382387086279,1,6,38864034),(318247,31,561289556200847993,1,6,68192289),(318259,31,84252822737022677,1,7,3255927842),(318287,31,335485466170294753,1,7,2215741474),(318289,31,332557572260412095,1,7,1175488545),(318299,31,450738052722424957,1,6,68257826),(318313,31,564962143440641303,1,6,202410017),(318323,31,523276005356369173,1,6,35750979),(318337,31,595892107418783471,1,6,34669602),(318377,30,221885211736010071,1,7,2215708706),(318407,30,11975415545819929,1,7,2183201860),(318419,30,172337406460444789,1,7,1145079905),(318443,30,77083025689187725,1,7,2249265187),(318457,30,61955765221125287,1,7,1141934113),(318467,30,402730276295109925,1,6,35718210),(318503,30,560863947154954105,1,6,35718211),(318523,30,512399189725925981,1,6,68192289),(318559,30,656202275094202097,1,6,68192289),(318569,30,514975327978356247,1,6,69240929),(318589,30,261150698963154779,1,6,68192289),(318629,30,246049011358377859,1,6,68225058),(318653,30,369289349760932251,1,6,68257826),(318677,30,517288001638398259,1,6,35718211),(318679,30,19755464464752425,1,7,1109427265),(318713,30,367687448435154343,1,6,102795329),(318737,30,176749598992822399,1,6,35718212),(318743,30,403539207758486377,1,6,68226082),(318749,29,102228620815229179,1,7,1144031329),(318817,29,435656152289114831,1,6,68192289),(318833,29,29517981494662879,1,7,3261138018),(318863,29,315859073132950561,1,6,35751010),(318883,29,271959376433959877,1,6,34669602),(318889,29,71691211228004183,1,7,1109427265),(318917,29,101035022975620003,1,6,68257826),(318919,29,116926440419730713,1,7,2182153258),(318979,29,325477624048618277,1,6,35685473)]
def pmLateBlock314989_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(319027,29,395066254578064853,1,6,34702370),(319037,29,605751752290254619,1,6,35718212),(319049,29,678958520892845047,1,6,69240993),(319057,29,285901909943979455,1,6,34669602),(319069,29,230610163726150715,1,6,34702371),(319093,29,488313761826291155,1,6,135302177),(319097,29,22766081200135975,1,7,2183201858),(319127,29,344458065408945385,1,6,69241921),(319129,29,267663335928457031,1,6,36734017),(319133,29,416340359314286203,1,6,35783747),(319147,29,160656899732857421,1,6,38831169),(319169,29,428348827223184943,1,6,35718211),(319183,28,308771431322192225,1,6,35685441),(319223,28,36124138945946953,1,7,1176537153),(319259,28,231162873382378045,1,6,35750979),(319279,28,264994500068271041,1,6,38831169),(319289,28,511504884273797095,1,6,102795329),(319339,28,431568461932732685,1,6,35685441),(319343,28,521048321641288705,1,6,35718211),(319357,28,16330022040812123,1,6,35685441),(319387,28,519978723291065021,1,6,68192289),(319399,28,647742787338529529,1,5,4228193),(319427,28,558525318247635685,1,5,2163778),(319433,28,19904576496483703,1,6,102795329),(319469,28,354992285507085643,1,6,35718211),(319477,28,186108884732308307,1,6,34669602),(319483,28,214828508408223773,1,6,101746721),(319489,28,147918660600830831,1,6,39879745),(319499,28,120835467732485293,1,6,202443813),(319519,28,64024242666483377,1,6,68192289),(319547,28,477209928125450845,1,6,68226082),(319567,28,389351806831095521,1,6,34669602),(319577,28,131217652415516935,1,6,68226082),(319589,28,487792830184635715,1,6,101812259),(319639,27,359338089792560873,1,6,135302177),(319673,27,334397228707371367,1,6,70290497),(319679,27,413240616661620049,1,6,36766882),(319687,27,308361630232410137,1,6,34669602),(319699,27,369360260231953781,1,6,36734017),(319727,27,103863427690727809,1,6,101779494),(319729,27,666814427918221919,1,5,3179617),(319757,27,631726313268952939,1,5,2163779),(319763,27,413351676977898421,1,6,35751042),(319819,27,485062976022236141,1,6,38831169),(319849,27,609592365695103767,1,5,1147938),(319883,27,271359759581404717,1,6,36766786),(319897,27,494772407991704135,1,5,2131009),(319919,27,308611322195672641,1,6,36766786),(319927,27,576437211881894921,1,5,1083425),(319937,27,512254777953716527,1,5,1116194),(319967,27,659120219483497585,1,5,2133057),(319973,27,382254101339181763,1,5,2262083),(319993,27,141976168387134119,1,6,68192289)]
def pmLateBlock314989_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(320009,27,449584196567760823,1,5,2133057),(320039,27,291322633028415865,1,5,2132033),(320053,27,242051476792150931,1,6,34702370),(320057,27,121860039144323815,1,6,68228130),(320063,27,393370834679999185,1,5,2133057),(320107,27,27099373163760653,1,6,35685441),(320113,26,359768213829463007,1,6,34669602),(320119,26,189569085380750537,1,6,34702370),(320143,26,461850049676821793,1,5,1083425),(320149,26,263465488968993011,1,6,68193313),(320179,26,615500331516812885,1,5,1083425),(320213,26,369226543670816563,1,5,2132033),(320219,26,99751041017979901,1,6,68227106),(320239,26,232975598131642241,1,6,36734017),(320267,26,472218151531339693,1,5,1181730),(320269,26,114789735409056107,1,6,35685473),(320303,26,330879343409809345,1,5,1118243),(320317,26,82289970970919963,1,6,68192289),(320329,26,276109580812189943,1,5,1084449),(320339,26,149048552085786613,1,6,135334947),(320387,26,328945108231871653,1,5,2196546),(320389,26,119101157734056803,1,6,35685441),(320417,26,432160957436642575,1,5,1117218),(320449,26,398457288410573615,1,5,1180707),(320477,26,339802297757668795,1,5,2163778),(320483,26,537500542318389253,1,5,2229315),(320513,26,673366093170335599,1,5,3212386),(320533,26,552061714162267763,1,5,1083425),(320539,26,117631303678714685,1,5,1180710),(320563,26,224433287496944597,1,5,1115170),(320609,26,21840323834130895,1,6,101943331),(320627,25,246001142430145045,1,5,2163778),(320647,25,165191183373105113,1,6,35685441),(320659,25,22901305821435701,1,6,68193313),(320669,25,347754571617166459,1,5,1116194),(320687,25,158415877062526273,1,6,68257826),(320693,25,627363423009090067,1,5,1118242),(320759,25,518533887870631753,1,5,2133057),(320767,25,558093962834605457,1,5,1115170),(320833,25,338005335634773167,1,5,1115170),(320843,25,147742172313641965,1,5,2163779),(320899,25,247453194030717605,1,5,2131009),(320927,25,542875890550570033,1,5,2132033),(320953,25,533278701545545319,1,5,1083425)]
def pmLateBlock314989_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(321017,25,270134397150852775,1,5,2163778),(321037,25,473855143031221355,1,5,1085473),(321047,25,89033416520237161,1,5,1116194),(321053,25,523997895398164987,1,5,3212354),(321073,25,103688416960115615,1,5,1094689),(321109,25,73934192747275955,1,5,1180707),(321143,25,676526616127590601,1,4,100386),(321163,25,221453781152249645,1,5,2131009),(321169,24,243179215398633983,1,5,1084449),(321187,24,572165539396758725,1,5,2131009),(321193,24,105861090550175831,1,5,1180706),(321199,24,353995083285520193,1,5,1115171),(321227,24,497822154054487405,1,5,2133057),(321239,24,409719555383551273,1,5,2133057),(321247,24,436230977569172849,1,5,2131009),(321289,24,487408489007129783,1,5,1084449),(321313,24,667063925308760207,1,5,3179585),(321319,24,663422230013447801,1,4,66594),(321323,24,180633532851718861,1,5,1148962),(321359,24,222744754818192865,1,5,2132033),(321367,24,151464903287946665,1,5,2131009),(321397,24,554115434766532307,1,5,1115170),(321403,24,140101109432904605,1,5,2131009),(321443,24,1390739848490437,1,5,5278785),(321449,24,322283675958122839,1,5,5277857),(321467,24,174508992664361437,1,5,1116194),(321509,24,304242090338117827,1,5,1148962),(321547,24,273802752337815725,1,5,2131009),(321569,24,130429053093425551,1,5,6358082),(321577,24,616052557173586391,1,4,66594),(321593,24,459842799013126375,1,5,2163779),(321617,24,613891466249336767,1,4,67618),(321619,24,504185310303771893,1,4,66595),(321647,24,356956052322102529,1,5,2132033),(321709,24,131321320460295179,1,5,4228193),(321733,24,505455072651601571,1,4,34849),(321743,24,2671243053226849,1,5,1116194),(321757,23,147418437804382907,1,5,1115170),(321779,23,11524778813157013,1,5,2163779),(321799,23,470957608846832729,1,5,1115170),(321817,23,591653332811207111,1,5,1083425),(321823,23,381514050000635825,1,5,1115174),(321829,23,607738766713290755,1,4,99363),(321947,23,378352658570380477,1,5,2163810),(321949,23,474082488429857147,1,5,2131041),(321983,23,503940888112440913,1,4,34881)]
def pmLateBlock314989_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(322009,23,240197184479251079,1,5,3179649),(322013,23,428418441607238587,1,5,1117218),(322037,23,280093325625036115,1,5,2136129),(322039,23,480645138678390857,1,4,34849),(322067,23,561995329738724533,1,4,99394),(322073,23,241621861492732615,1,5,1123363),(322079,23,85323816928835761,1,5,1118242),(322093,23,89244472370792843,1,5,2131009),(322097,23,149939436630849439,1,5,2163779),(322109,23,400892578040898331,1,4,66626),(322139,23,496382539547544445,1,4,164932),(322193,23,418703108255303167,1,4,68642),(322213,23,246082887390369155,1,5,1087521),(322229,23,268260666820706323,1,5,2163779),(322237,23,549386975478083483,1,4,34849),(322243,23,445840782450066917,1,4,35873),(322247,23,349727547732211225,1,5,2163778),(322249,23,32018352002144375,1,5,1083425),(322319,23,272921585157321121,1,5,3212354),(322327,23,281532366527113577,1,5,1083425),(322339,23,87194696144318789,1,5,1083425),(322349,23,637793087023563403,1,4,35905),(322397,22,321762197252331835,1,5,2133057),(322403,22,232770572585251717,1,5,4230209),(322409,22,386291083552464151,1,5,8425537),(322417,22,621927150967432415,1,4,33857),(322429,22,580637233984990811,1,4,33857),(322433,22,674669809688633071,1,4,263266),(322459,22,282906882166745789,1,5,1115170),(322513,22,157721499003749183,1,5,2131009),(322523,22,619198787282703613,1,4,100387),(322537,22,613720711228910999,1,4,33857),(322549,22,650077424273483603,1,4,37921),(322559,22,8833666809329809,1,5,6326401),(322573,22,296940661182546539,1,5,1115170),(322583,22,165212785223346793,1,5,1214499),(322607,22,384941842111998145,1,4,66626),(322613,22,104566494138725779,1,5,3212386),(322627,22,461971085406650213,1,4,33857),(322633,22,78766342455687671,1,5,1083425),(322649,22,419113936496196871,1,4,35905),(322669,22,193808213981429195,1,5,1147940),(322709,22,480294279228232435,1,4,133155),(322727,22,607510425367663609,1,4,66627),(322747,22,616832477741287133,1,4,34849),(322769,22,468532127890478143,1,4,68644),(322783,22,566720181097492337,1,4,35873),(322807,22,677826105088237385,1,4,33857),(322849,22,567021321617917583,1,4,66596),(322859,22,274567839745290445,1,4,100388),(322877,22,149712012928953883,1,4,34881),(322919,22,264378590094255289,1,4,34945),(322963,22,677526133746069557,1,4,36897),(322969,22,671638735701726791,1,4,33857),(322997,22,196702480920048403,1,4,165922),(322999,22,287397403782106121,1,4,66594)]
def pmLateBlock314989_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(323003,22,118057033584672733,1,5,2196547),(323027,22,338321291473683061,1,4,34881),(323053,22,98213274873750347,1,4,33857),(323077,21,363696969564477923,1,4,34849),(323083,21,146159217804363437,1,5,3179585),(323087,21,601181716019579041,1,4,67618),(323123,21,532021233436520917,1,4,70690),(323137,21,353672111613582767,1,4,33889),(323207,21,433198154739178969,1,4,67627),(323243,21,59175321437946445,1,5,1118243),(323249,21,493536514275873823,1,4,36929),(323273,21,685109705369578615,1,4,69667),(323333,21,292427837686672099,1,4,67618),(323339,21,287928972173663149,1,4,34945),(323369,21,424472731060207831,1,4,35905),(323377,21,308701703582649503,1,4,99362),(323383,21,345807378012732809,1,4,33889),(323413,21,98223670522642355,1,4,66596),(323419,21,609568091975989373,1,4,66595),(323467,21,242758442868134957,1,4,34849),(323473,21,527442587081030399,1,4,33889),(323507,21,592320388255436629,1,4,34881),(323509,21,184472012582710547,1,4,33921),(323537,21,97671393749731135,1,4,66626),(323549,21,500824215959189947,1,4,198690),(323567,21,545645963802569857,1,4,67618),(323579,21,42145618243346461,1,5,3182657),(323599,21,546742762849190561,1,4,33857),(323623,21,603071896927886201,1,4,34849),(323647,21,394210840238223569,1,4,66595),(323699,21,104788622986481173,1,4,66627),(323707,21,483228472337726621,1,4,66594),(323717,21,220401904296589411,1,4,67618),(323759,21,507800118993065281,1,4,71714),(323767,21,92047018445804297,1,4,34849),(323789,21,122751963697710379,1,4,67618),(323797,21,566103918464675123,1,4,132130),(323803,20,253899066431551997,1,4,66594),(323819,20,336613283676619405,1,4,34881),(323837,20,647515639685298139,1,4,34881),(323879,20,418849661900556409,1,4,34913),(323903,20,198972258021004753,1,4,164932),(323923,20,667479382965813749,1,4,33921),(323927,20,530129426806884265,1,4,35905),(323957,20,241933802158842067,1,4,34913),(323987,20,592398502635886645,1,4,35905)]
def pmLateBlock314989_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(324053,20,237489195275494963,1,4,100387),(324067,20,646119423739095557,1,4,66594),(324089,20,363396777168065191,1,4,74786),(324097,20,21666636098293103,1,4,33857),(324113,20,194791702073136511,1,4,34913),(324119,20,462845189937952873,1,4,68645),(324179,20,585206078791318261,1,4,66626),(324209,20,598875039014124511,1,4,35905),(324217,20,341264004610077479,1,4,66597),(324223,20,265936391297065745,1,4,66595),(324239,20,314884312600194337,1,4,100386),(324293,20,273358242464950435,1,4,68643),(324299,20,603594524509261165,1,3,1091),(324319,20,446979819015496049,1,4,66594),(324329,20,520411328433521815,1,4,165923),(324397,20,630409254317988491,1,3,1058),(324403,20,534000321002404565,1,4,33857),(324419,20,57475397814657637,1,4,34977),(324427,20,361684619068623341,1,4,33857),(324439,20,484139398925608361,1,3,1058),(324449,20,687648727361056975,1,3,1091),(324469,20,394491240176593619,1,4,66594),(324473,20,117702350169416743,1,4,100387),(324497,20,373936288819347199,1,4,67619),(324503,20,655021526739829225,1,3,1091),(324517,20,303804187017537155,1,4,66594),(324523,20,677595179095247693,1,3,1089),(324529,20,532075652456343839,1,3,1121),(324557,20,682882109457279019,1,3,2083),(324587,20,177606864813800845,1,4,68642),(324589,20,303768853103675723,1,4,35873),(324593,20,406639946252502367,1,3,4130),(324617,19,186173023695286711,1,4,66626),(324637,19,382835777226594299,1,4,34849),(324673,19,563322147476341679,1,4,33953),(324697,19,572495088722175239,1,4,66595),(324707,19,409326503305602181,1,4,67618),(324733,19,339236544199731035,1,4,33857),(324743,19,364516117993544665,1,4,66627),(324757,19,310233589428892403,1,4,33857),(324763,19,108497649672385469,1,4,66594),(324799,19,268358843899052369,1,4,34849),(324809,19,110949067673862775,1,4,100390),(324839,19,526144835601903673,1,3,3137),(324847,19,373120328754494849,1,4,66595),(324869,19,61226353348585699,1,4,67618),(324889,19,692465194324909511,1,3,1089),(324893,19,664721817972525307,1,3,3137),(324949,19,164793289244423603,1,4,66595),(324953,19,407123129698665991,1,4,34913),(324977,19,595906022220984031,1,3,2113),(324979,19,462157128936216341,1,4,66594)]
def pmLateBlock314989_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(325019,19,411948736751079613,1,4,35905),(325027,19,63899181839896517,1,4,66594),(325043,19,540085410217659733,1,3,1095),(325063,19,532063592105536793,1,3,1060),(325079,19,174252679195059241,1,4,66626),(325093,19,6997814156474051,1,4,34849),(325133,19,544367647755957355,1,3,3108),(325153,19,58163328773103503,1,4,33857),(325163,19,608543467687559629,1,3,2082),(325187,19,574141714145689957,1,3,2082),(325189,19,527071790354571299,1,3,1058),(325217,19,614137081668150223,1,3,1090),(325219,19,366515565220884101,1,3,3105),(325229,19,481898114876633035,1,3,2084),(325307,19,640270184112969949,1,3,2113),(325309,19,566057386503291803,1,3,1059),(325343,19,526037856222749041,1,3,1250),(325349,19,349319685013790659,1,4,66690),(325439,19,70415168836101073,1,4,66627),(325447,19,476977644996323993,1,3,1089),(325463,19,300980110536538537,1,4,66626),(325477,18,340283485537727555,1,4,66594),(325513,18,612629332474426679,1,3,2081),(325517,18,660162424224739819,1,3,2113),(325537,18,147399644827359503,1,4,33857),(325597,18,680606125322576315,1,3,3105),(325607,18,134476528581690169,1,4,34881),(325643,18,423022702159944877,1,4,66626),(325667,18,604123877676241477,1,3,2145),(325673,18,153834076721662423,1,4,34881),(325693,18,401187999560298779,1,4,34849),(325709,18,90832858262499499,1,4,35009),(325723,18,545929102721608061,1,3,2081),(325729,18,417622079405262287,1,3,1121),(325747,18,209804409795087893,1,4,33857),(325769,18,420175239770224183,1,3,4161),(325777,18,656415101671977983,1,3,2081),(325783,18,386228738442367721,1,4,34849),(325807,18,312856714248596801,1,4,33857),(325813,18,38639803204779539,1,4,66594),(325849,18,230738704721127815,1,4,99366),(325877,18,17270595501151315,1,4,68642),(325883,18,80564605643352349,1,4,66658),(325889,18,401351230683268207,1,3,1122),(325939,18,17444269279812821,1,4,66594),(325943,18,416300255173121929,1,3,2145),(325957,18,110344351291853603,1,4,132130),(325987,18,337514736701857157,1,3,2081),(325993,18,462853229426977559,1,3,1121),(325999,18,315233199499778561,1,3,1058)]
def pmLateBlock314989_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(326023,18,358845211151992025,1,3,1089),(326057,18,178768287162297175,1,4,68642),(326063,18,355866354236169793,1,3,1092),(326083,18,554628795687322853,1,3,2081),(326087,18,316920274002305305,1,3,3106),(326099,18,593197842838200949,1,3,1122),(326113,18,692813308507750223,1,3,1089),(326143,18,210556527768796817,1,4,33857),(326147,18,169270321971585829,1,3,1092),(326149,18,590239119479924195,1,3,1059),(326153,18,256235032533518263,1,3,2113),(326189,18,572922597008470411,1,3,3137),(326203,18,366407881502535773,1,3,1089),(326219,18,457367899462681837,1,3,1186),(326309,18,641436113976982915,1,3,2083),(326323,18,215195271613282901,1,3,1217),(326353,18,318008453332992575,1,3,1089),(326437,17,40381428592988675,1,4,35873),(326449,17,386754820291549343,1,3,1089),(326479,17,591257999771066849,1,3,1058),(326497,17,604101940447705295,1,3,1089),(326503,17,157671332923891385,1,4,33857),(326539,17,261077130207653933,1,3,1089),(326549,17,219642273150333427,1,3,2082),(326567,17,213303979968346873,1,4,133154),(326597,17,595800811219927459,1,3,2113),(326609,17,474429137351177023,1,3,1098),(326617,17,130126201371081863,1,4,33857),(326633,17,461797102319984023,1,3,2084),(326657,17,172229547017860975,1,4,66626),(326659,17,374253897143725349,1,3,1058),(326687,17,691670992174503601,1,3,1090),(326693,17,668145307843527427,1,3,1090),(326707,17,199466975309300693,1,3,2081),(326737,17,397314231121324991,1,3,1089),(326773,17,160983258536852435,1,3,1089),(326779,17,546222196014306461,1,3,1058),(326863,17,659828614492012385,1,3,5153),(326867,17,612061090389006709,1,3,2113),(326869,17,88965008134586675,1,3,2081),(326903,17,401390334219323209,1,3,1122),(326923,17,416395838095579565,1,3,4129),(326939,17,480816829781320765,1,3,1091),(326947,17,120102590407765829,1,3,1089),(326983,17,546314419876739225,1,3,1060),(326993,17,73985890836896959,1,4,66658)]
def pmLateBlock314989_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(327017,17,675509328312495895,1,3,1090),(327023,17,353303384528205313,1,3,1091),(327059,17,205490090664083509,1,3,2145),(327079,17,482052006319576313,1,3,1059),(327127,17,273304903034345513,1,3,1058),(327133,17,107835813794779067,1,3,1089),(327163,17,13414727723570717,1,4,33857),(327179,17,93054638822741677,1,3,2145),(327193,17,302421756002186951,1,3,1121),(327203,17,231258737453013061,1,3,2145),(327247,17,242633472932833505,1,3,1089),(327263,17,666617130816811249,1,3,2145),(327277,17,233540735060408267,1,3,2081),(327289,17,564622716466802471,1,3,3105),(327317,17,314705367634846963,1,3,2082),(327319,17,337918634952735977,1,3,1058),(327337,17,279200745516523607,1,3,2081),(327343,17,236461881969027905,1,3,1059),(327347,17,100214394861181525,1,3,3106),(327407,17,453582173876882305,1,3,3106),(327409,17,256815054584979551,1,3,12321),(327443,17,629100570566408629,1,3,1154),(327463,17,672230762349624953,1,2,33),(327469,17,38131686006072971,1,3,3105),(327473,17,331438078706424991,1,3,2145),(327479,16,297612269999660425,1,3,1091),(327493,16,584612139615156515,1,3,1060),(327499,16,167860959704934893,1,3,7201),(327529,16,80187969989144855,1,4,132134),(327553,16,682898593978200815,1,3,4129),(327557,16,419364376712683363,1,3,1090),(327583,16,558433167742988849,1,3,1058),(327619,16,245995275584283365,1,3,2081),(327647,16,696367900497546865,1,2,66),(327667,16,147626279543395733,1,3,2081),(327689,16,274368849955937719,1,3,1122),(327707,16,646681641812838205,1,3,3106),(327737,16,49753160772782311,1,3,2082),(327739,16,352059448360056413,1,3,1089),(327757,16,530318888784435371,1,3,1058),(327779,16,492273615232530565,1,3,2113),(327799,16,321590244810139337,1,3,1058),(327809,16,658168970614981615,1,3,2083),(327823,16,442116190867706657,1,3,3105),(327827,16,482764593941698357,1,3,2145),(327829,16,32114858688052979,1,3,1058),(327869,16,384586284150959515,1,3,2084),(327889,16,390302517578442815,1,3,2081),(327917,16,167865929719885387,1,3,2145),(327953,16,428873373977121919,1,3,2177),(327967,16,112221290612465585,1,3,5153),(327983,16,157260173761246657,1,3,4130)]
def pmLateBlock314989_19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(328037,16,448469721002774083,1,3,2082),(328067,16,643510284220277413,1,2,65),(328093,16,654340278188142971,1,2,33),(328103,16,634333474767720697,1,2,65),(328109,16,605593121549083915,1,2,65),(328127,16,578247146141241937,1,3,1218),(328129,16,435822966005639471,1,3,1089),(328177,16,177873948471227231,1,3,1058),(328213,16,185371442725891187,1,3,1058),(328243,16,117588845945197013,1,3,1060),(328249,16,426168304342665959,1,3,1058),(328277,16,247135443865596595,1,3,3106),(328283,16,99223086130489213,1,3,2113),(328303,16,62208419681481473,1,3,1064),(328327,16,370708131914130905,1,3,3105),(328333,16,259655472757673195,1,3,1089),(328373,16,366205966420475923,1,3,2113),(328379,16,49995279774587101,1,3,5185),(328397,16,696120365760624427,1,2,98),(328429,16,284487509312774219,1,3,2081),(328439,16,97979012536644937,1,3,1122),(328513,16,687674319206482607,1,2,65),(328519,16,203731628628707993,1,3,3105),(328543,16,69547794127024625,1,3,1089),(328579,16,195382445911107749,1,3,2081),(328589,16,301642206543801835,1,3,2083),(328619,16,326247310478554957,1,3,2082),(328633,16,210302909607083111,1,3,2081),(328639,16,652404776962814033,1,2,33),(328667,15,317708093802980605,1,3,3106),(328687,15,634511243258811521,1,3,1058),(328753,15,32036589498438047,1,3,7201),(328787,15,612016465765019893,1,2,65),(328789,15,675510056458577075,1,2,35),(328813,15,483596005600849355,1,3,1089),(328829,15,423805556388953947,1,3,1122),(328837,15,191890980501546083,1,3,1058),(328849,15,163390049296220159,1,3,1058),(328883,15,642555014709630037,1,2,34),(328897,15,297601731714604079,1,3,2081),(328919,15,358699532617776937,1,3,1154)]
def pmLateBlock314989_20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(329009,15,409793025940693663,1,3,1091),(329027,15,506122484668387429,1,2,65),(329053,15,279454535318704955,1,3,1089),(329059,15,354812822008031621,1,3,1058),(329083,15,79178263600730525,1,3,5153),(329089,15,305163579577374959,1,3,1058),(329123,15,322380797974609861,1,3,2145),(329143,15,182865425193872393,1,3,1089),(329167,15,66680949906208865,1,3,3105),(329177,15,561696592305088135,1,2,65),(329207,15,486206029394614345,1,2,66),(329209,15,411072977351345831,1,3,1058),(329233,15,566769718405048703,1,2,33),(329243,15,285039109620623677,1,3,1090),(329257,15,202380922092120023,1,3,1058),(329269,15,633983728535107475,1,2,37),(329293,15,587582675061335723,1,2,65),(329297,15,594262374473651647,1,2,34),(329299,15,677972427853189877,1,2,33),(329317,15,428156619882730307,1,3,2081),(329333,15,533580216414762451,1,2,98),(329347,15,533445226664374181,1,2,65),(329387,15,508888891847882317,1,2,162),(329419,15,388092570400149869,1,3,1058),(329473,15,639678346826527343,1,2,35),(329489,15,431757165593688703,1,2,35),(329503,15,628253096346877361,1,2,34),(329557,15,655347854434557875,1,2,65),(329587,15,607921370189830421,1,2,34),(329627,15,441303066598099645,1,2,66),(329629,15,448207307555284859,1,2,34),(329639,15,98700344699559673,1,3,1092),(329657,15,473343931051536487,1,2,98),(329663,15,535862216064913489,1,2,34),(329677,15,110983529995033643,1,3,2081),(329683,15,592807237244441717,1,2,34),(329717,15,509346398535361363,1,2,34),(329723,15,629452263164002333,1,2,65),(329773,15,428252178810398603,1,2,35),(329779,15,694064201348560853,1,2,41),(329789,15,560726971532740891,1,2,65),(329803,15,52680012687007469,1,3,1058),(329863,15,505916663319010265,1,2,65),(329867,15,262893509398382893,1,3,2082),(329873,15,522624708747797503,1,2,35),(329899,15,593406045234938957,1,2,33),(329947,14,571126472187110909,1,2,33),(329957,14,107105815685530051,1,3,2113),(329969,14,499614889960606303,1,2,68),(329977,14,500207627514571175,1,2,33),(329993,14,72440025412196023,1,3,2083),(329999,14,119973239532426145,1,3,2113)]
def pmLateBlock314989_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(330017,14,200142058640843407,1,3,1122),(330019,14,595005914718440261,1,2,65),(330047,14,3588771144715729,1,3,2084),(330053,14,426575050400627491,1,2,129),(330067,14,172761923324862965,1,3,1058),(330097,14,495931766082634463,1,2,33),(330103,14,79416171116064713,1,3,1089),(330133,14,390603946292822003,1,2,35),(330139,14,561985828632750269,1,2,97),(330167,14,481059872199866377,1,2,130),(330199,14,304509795915491369,1,3,2081),(330203,14,85086432081667837,1,3,1090),(330217,14,624248170675837847,1,2,34),(330227,14,656094683321465749,1,2,65),(330229,14,32352264311457107,1,3,1185),(330287,14,379627792368173761,1,2,66),(330313,14,472838288588072951,1,2,97),(330329,14,546520130992319239,1,2,34),(330347,14,582320782433762317,1,2,193),(330383,14,121201905722103073,1,3,2113),(330389,14,432472988108437747,1,2,98),(330409,14,609911561765313623,1,2,38),(330413,14,166137306782942731,1,3,1122),(330427,14,597976125217179869,1,2,65),(330433,14,181142744807588399,1,3,2081),(330439,14,484199576452791833,1,2,65),(330469,14,668420071240086467,1,2,33),(330509,14,306202297175591275,1,2,65),(330557,14,54432881571288091,1,3,1090),(330563,14,657057129247485541,1,2,34),(330587,14,691360388510170237,1,2,34),(330607,14,405927689525926913,1,2,34),(330623,14,660831472638402577,1,2,65),(330643,14,266464930769453621,1,3,1153),(330679,14,142451648597047817,1,3,1058),(330683,14,138224586468555229,1,3,2082),(330689,14,263237320014910255,1,2,65),(330697,14,302598679009409399,1,2,33),(330703,14,687822140653608545,1,2,65),(330719,14,340523718183595633,1,2,65),(330749,14,42711633790251739,1,3,1122),(330767,14,339251809775718049,1,2,68),(330787,14,490657655390973509,1,2,35),(330823,14,188751319667607449,1,3,1121),(330839,14,489519191690648233,1,2,65),(330853,14,405408355972454723,1,2,65),(330857,14,15107186750021143,1,3,1090),(330859,14,522172525843829261,1,2,65),(330887,14,444568015367735257,1,2,34),(330899,14,181583597409140533,1,2,67),(330907,14,82591930434917309,1,3,2081),(330917,14,453385296112557955,1,2,65),(330943,14,73151471519423825,1,3,1059),(330983,14,463083260561185849,1,2,97),(330997,14,395410478152470611,1,2,65)]
def pmLateBlock314989_22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(331013,14,327861038692800739,1,2,34),(331027,14,701413128976710581,1,2,33),(331043,14,17282580479040325,1,3,3137),(331063,14,116172119783535497,1,3,1089),(331099,14,560393419179944573,1,2,35),(331127,14,360564802335309769,1,2,35),(331147,14,583858100480029229,1,2,35),(331153,14,322260239286229247,1,2,34),(331159,14,340590547514635241,1,2,65),(331183,14,43246234316459585,1,3,3105),(331207,14,52073525197722905,1,3,3105),(331217,14,320409679457289535,1,2,66),(331249,14,364087938662735711,1,2,33),(331259,14,579359481844657693,1,2,70),(331277,14,686759104213965931,1,2,34),(331307,14,403912405484543437,1,2,98),(331319,14,166240534198022281,1,2,66),(331333,14,168870322764361763,1,2,33),(331337,14,151350979543690231,1,3,2082),(331349,14,119093386478982835,1,2,67),(331369,14,612653305279733783,1,2,33),(331399,14,74788623625685465,1,2,35),(331489,13,590446419832284239,1,2,33),(331519,13,631236539417781137,1,2,34),(331523,13,251270153708070949,1,3,2145),(331537,13,268977351592657535,1,3,3105),(331543,13,333306872428478825,1,2,33),(331547,13,506537829957825085,1,2,66),(331553,13,337346505999534223,1,2,65),(331579,13,26823800017620317,1,3,1121),(331589,13,408868539947671843,1,2,67),(331603,13,145334635199792117,1,3,1058),(331609,13,22792047857410055,1,3,2081),(331613,13,453608249134824763,1,2,37),(331663,13,407737922951808545,1,2,35),(331693,13,258190058553748235,1,2,35),(331697,13,578191210591757599,1,2,65),(331739,13,392435836121195773,1,2,69),(331753,13,168091125676769687,1,3,3105),(331769,13,484816229869899943,1,2,36),(331777,13,367896697826626415,1,2,34),(331819,13,431247158169810893,1,2,65),(331883,13,594132712084968973,1,2,65),(331889,13,387659146939849183,1,2,65),(331897,13,35656961455329575,1,3,4129),(331907,13,39009914383276453,1,3,1090),(331909,13,654538780473417827,1,2,97),(331937,13,236850418246025743,1,2,65),(331943,13,707673381278412793,1,2,35),(331957,13,225598310462637587,1,2,33),(331967,13,702510299593866577,1,2,98),(331973,13,638640771892883107,1,2,65),(331999,13,275921662360883057,1,2,33)]
def pmLateBlock314989_23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(332009,13,479233527194497687,1,2,225),(332069,13,541067427024449539,1,2,97),(332099,13,61206727014118501,1,3,3137),(332117,13,108335798508200371,1,3,2113),(332147,13,76547860775127829,1,2,35),(332159,13,1921462172464657,1,3,2082),(332183,13,428298308206503913,1,2,35),(332203,13,168150660046555469,1,2,129),(332219,13,204099160227904477,1,2,97),(332273,13,39641834459390815,1,3,3109),(332287,13,93896227155047057,1,3,2081),(332303,13,343776536191348897,1,2,34),(332309,13,449652728718695539,1,2,129),(332317,13,430576977337091579,1,2,33),(332393,13,547551373381231639,1,2,34),(332399,13,49575241307960065,1,3,2083),(332447,13,115954453400382769,1,2,35),(332467,13,607515745558904405,1,2,34),(332477,13,670356648968619931,1,2,34),(332489,13,646113629124141175,1,2,35),(332509,13,57229390678783163,1,3,1059),(332513,13,25241412821870671,1,3,1250),(332567,13,37588562995117417,1,2,34),(332569,13,475986339223817159,1,2,129),(332573,13,656717387108656891,1,2,98),(332617,13,57209151031828727,1,2,33),(332623,13,450932058617519585,1,2,33),(332687,13,101489984861711905,1,2,66),(332699,13,179868177297813181,1,2,65),(332729,13,175506026740792423,1,2,36),(332743,13,304721352022596377,1,2,33),(332749,13,479726727976063019,1,2,33),(332803,13,18971350483753253,1,3,1059),(332873,13,557514507166540279,1,2,98),(332887,13,534869514670838441,1,2,34),(332903,13,95436033339064249,1,2,97),(332933,13,388208827480087651,1,2,97),(332947,13,349865173444977461,1,2,65),(332987,13,683471102145869533,1,1,2),(332989,13,510495150113970587,1,2,34),(332993,13,171259064691485743,1,2,36)]
def pmLateBlock314989_24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(333023,13,144083343564567409,1,2,34),(333029,13,169364879772227011,1,2,66),(333049,13,294472550694548903,1,2,33),(333097,12,256943688434505431,1,2,33),(333107,12,552297663856304341,1,2,34),(333139,12,247697687906073077,1,2,33),(333197,12,296774309448331243,1,2,66),(333209,12,416660039138676295,1,2,69),(333227,12,194307317564235085,1,2,66),(333233,12,184751273379982111,1,2,130),(333253,12,391676542232695715,1,2,65),(333269,12,315216429989851699,1,2,98),(333283,12,299104340728896005,1,2,36),(333287,12,329453620307269945,1,2,66),(333323,12,362429413363176109,1,2,98),(333337,12,146285848198594247,1,2,289),(333349,12,86082916125574403,1,2,33),(333367,12,59319758968572041,1,3,1058),(333419,12,579912593777224717,1,2,34),(333427,12,465522910059690005,1,2,33),(333433,12,126774044614059815,1,2,65),(333449,12,175671961988232247,1,2,97),(333457,12,178360507260080639,1,2,33),(333479,12,535644544517020153,1,2,36),(333493,12,445021416533994515,1,2,65),(333497,12,692307641681551207,1,2,97),(333503,12,21949575662894929,1,2,129),(333517,12,278865404467014443,1,2,65),(333533,12,459088293952690363,1,2,35),(333539,12,527955730187522821,1,2,66),(333563,12,608300440470048541,1,2,97),(333589,12,347939050332426611,1,2,33),(333623,12,497518907971579273,1,2,35),(333647,12,474397346850429409,1,2,65),(333673,12,375375688521906455,1,2,35),(333679,12,470448858788884481,1,2,65),(333713,12,654790673922376447,1,2,34),(333737,12,160267009457891671,1,2,66),(333757,12,367368599940517019,1,2,35),(333769,12,362041570324395383,1,2,35),(333779,12,101047689587467381,1,2,66),(333787,12,377034942947538173,1,2,65),(333793,12,214528232058781007,1,2,65),(333857,12,282066536716804495,1,2,66),(333923,12,51086118306379909,1,2,98),(333959,12,572378964273792985,1,2,68),(333973,12,563384021023332083,1,2,33),(333989,12,267588737055421315,1,2,65),(333997,12,498941525180875787,1,2,34)]
def pmLateBlock314989_25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(334043,12,210387052389417469,1,2,34),(334049,12,14175257637981775,1,2,70),(334057,12,481288666850773655,1,2,33),(334093,12,454264043537446763,1,2,33),(334099,12,505463444859711413,1,2,33),(334127,12,191910269859369409,1,2,67),(334133,12,71931567872971411,1,2,289),(334157,12,242644052118436267,1,2,130),(334177,12,69617312848033487,1,2,33),(334183,12,601324577243679929,1,2,97),(334189,12,558119805563318987,1,2,161),(334199,12,504786390834722761,1,2,66),(334247,12,193579578849522937,1,2,34),(334289,12,42564569952473407,1,2,97),(334297,12,107353799407774343,1,2,34),(334319,12,487809999784368769,1,2,34),(334379,12,36431302705713613,1,2,35),(334387,12,336791775752391125,1,2,65),(334393,12,20413853184627431,1,2,34),(334403,12,450970777363447141,1,2,130),(334423,12,421723534935894185,1,2,65),(334427,12,427925692464316285,1,2,66),(334429,12,227675325415157819,1,2,161),(334487,12,216095124143203561,1,2,65),(334493,12,295164949772841595,1,2,35),(334507,12,43331834268578381,1,2,33),(334513,12,583206178094153759,1,1,1),(334547,12,238306970016256885,1,2,34),(334549,12,71518189665208115,1,2,36),(334603,12,1617888480139181,1,2,34),(334619,12,658475166280223293,1,1,3),(334637,12,339477480915092107,1,2,34),(334667,12,81209380801124845,1,2,65),(334693,12,568123296872132675,1,1,1),(334717,12,530962897811637851,1,1,1),(334753,12,526700370101484815,1,1,4),(334759,12,539687013268470521,1,1,2),(334787,12,578981913655058149,1,1,3),(334793,12,397541578592635255,1,2,35),(334843,12,313365415876942877,1,2,34),(334877,12,465432224190142459,1,2,35),(334889,12,323508652366720471,1,2,66),(334897,12,139529032285825439,1,2,35),(334963,11,625205614942513685,1,2,33),(334973,11,167607086382303067,1,2,34),(334987,11,655960070580662573,1,1,1)]
def pmLateBlock314989_26 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(335009,11,372882786111933967,1,2,98),(335029,11,381665439969825299,1,2,97),(335033,11,646820983915357543,1,2,69),(335047,11,388900876436850713,1,2,34),(335057,11,246028498259731519,1,2,67),(335089,11,501976088819916383,1,2,65),(335107,11,258952097054683685,1,2,65),(335113,11,304875272559004343,1,2,37),(335117,11,609354896711138155,1,1,2),(335123,11,192299615366376373,1,2,65),(335149,11,250360697387748491,1,2,33),(335173,11,618755847856039715,1,2,35),(335207,11,548083381453233337,1,2,129),(335213,11,141035006535454411,1,2,130),(335249,11,691986335868479743,1,1,4),(335299,11,335706662974578917,1,2,97),(335323,11,629702907790970621,1,1,1),(335347,11,594862060098236309,1,1,1),(335383,11,441406978216445033,1,2,65),(335417,11,619632184567031527,1,1,2),(335429,11,95081395652753443,1,2,65),(335449,11,345375606991486727,1,2,33),(335453,11,266470775673242683,1,2,65),(335459,11,447695740173006469,1,2,98),(335473,11,536569116923365343,1,2,65),(335477,11,636011601469341139,1,1,4),(335507,11,309636557798846773,1,2,65),(335519,11,337982958086617393,1,2,65),(335527,11,378471319124282873,1,2,33),(335557,11,376780285004723363,1,2,33),(335579,11,684496408658891773,1,1,3),(335633,11,283395810686956159,1,2,354),(335653,11,317870276492203523,1,2,35),(335663,11,416888223756531649,1,2,162),(335669,11,643022900388389011,1,1,2),(335689,11,253568795881299191,1,2,34),(335719,11,643299102475224761,1,1,1),(335729,11,548311977141786847,1,1,1),(335743,11,709594580734064657,1,1,2),(335747,11,8362643643621541,1,2,66),(335807,11,669858502093914193,1,1,2),(335809,11,531228053930026799,1,1,1),(335843,11,640879351593042949,1,1,2),(335857,11,533212717977080159,1,1,1),(335879,11,668060336404696921,1,1,1),(335893,11,201768910392744563,1,2,65),(335897,11,386187975444867271,1,2,65),(335953,11,613238848050859967,1,1,2),(335957,11,81347099164455091,1,2,65),(335999,11,377710567618177297,1,2,98)]
def pmLateBlock314989_27 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(336059,11,697651159259754205,1,1,4),(336079,11,467873121253520225,1,1,1),(336103,11,104343807937095737,1,2,34),(336143,11,48389254865368993,1,2,69),(336157,11,437356622851015931,1,2,33),(336163,11,304954482253310789,1,2,34),(336199,11,176821048424431769,1,2,129),(336223,11,120741628896530417,1,2,33),(336227,11,525524727326901637,1,1,2),(336247,11,626966975181671369,1,1,1),(336263,11,244764389291971801,1,2,34),(336307,11,183709344704990549,1,2,33),(336317,11,600440660159426203,1,1,1),(336353,11,118645210632890191,1,2,98),(336373,11,301990383027006803,1,2,35),(336397,11,290984187968120939,1,2,33),(336403,11,136455553282217141,1,2,97),(336419,11,334983554960333893,1,2,68),(336437,11,127865769283036051,1,2,66),(336499,11,254972666379223061,1,2,34),(336503,11,633519292231103689,1,1,2),(336527,11,450433925415472417,1,1,2),(336529,11,643191838260100607,1,1,1),(336563,11,389475577810942549,1,2,34),(336577,11,54557551325305391,1,2,34),(336587,11,243799786092124525,1,2,66),(336593,11,138831209498593855,1,2,67),(336599,11,406391129784669481,1,2,65),(336613,11,563361448977361859,1,1,1),(336643,11,548637811475135525,1,1,1),(336649,11,194500413973655735,1,2,65),(336653,11,530726371494191467,1,1,2),(336667,11,265455073229788733,1,2,65),(336683,11,290748885048823501,1,2,98),(336689,11,615804944000942239,1,1,2),(336703,11,407747434192672721,1,1,2),(336727,11,11855529495844265,1,2,33),(336767,11,418986659459803153,1,1,2),(336769,11,397658529746425583,1,1,1),(336773,11,424924516589701987,1,1,1),(336793,11,632755345218432071,1,1,1),(336803,11,305039925331978693,1,2,35),(336823,11,3582138690238985,1,2,33),(336829,11,656935031138746523,1,1,1),(336857,11,312388216728134791,1,2,34),(336863,11,198401561732346481,1,2,34),(336887,11,588670297079539273,1,1,1),(336899,11,480728454106864933,1,1,3),(336929,11,702637017252097423,1,1,1),(336977,11,22098362414699455,1,2,34),(336983,11,287630882405251753,1,1,3),(336989,11,485588296383111739,1,1,1)]
def pmLateBlock314989_28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(337013,11,440669287764671443,1,1,4),(337039,11,168604152498511649,1,2,33),(337049,11,335791063038438727,1,2,34),(337069,11,364073103221649419,1,2,33),(337097,11,394586584654234231,1,1,2),(337153,10,24913267700510831,1,2,33),(337189,10,129732109415017475,1,2,33),(337213,10,28601869276112411,1,2,97),(337217,10,289002785781040303,1,2,34),(337223,10,478597829337791641,1,1,2),(337277,10,512406485799819355,1,1,2),(337279,10,255603833485767185,1,2,35),(337283,10,5469284878058149,1,2,97),(337313,10,468812059012818703,1,1,4),(337327,10,677872736290715201,1,1,1),(337339,10,516881312492981213,1,1,1),(337343,10,85370878276303441,1,2,130),(337349,10,251033481455143843,1,2,67),(337369,10,115858695432533639,1,2,97),(337397,10,637194072623018323,1,1,2),(337427,10,10055420036385973,1,2,65),(337453,10,327458916213562763,1,2,65),(337487,10,571804410145082593,1,1,2),(337489,10,127658071434958271,1,2,34),(337517,10,701224051438251979,1,1,3),(337529,10,477230805746517799,1,1,2),(337537,10,231862748285389295,1,2,33),(337543,10,3654951735724505,1,2,33),(337607,10,572761400967802393,1,1,2),(337609,10,655081594726007927,1,1,1),(337627,10,137307707846998013,1,2,33),(337633,10,106739509757934671,1,2,34),(337669,10,506721560567235299,1,1,1),(337697,10,272584975280316559,1,2,65),(337759,10,209981334897420785,1,2,65),(337817,10,278274644048506951,1,2,65),(337837,10,545004202452351755,1,1,1),(337853,10,520678835008179355,1,1,7),(337859,10,93808184206628581,1,2,65),(337867,10,601872602082330221,1,1,2),(337873,10,625717730470108991,1,1,1),(337903,10,151097317087465601,1,2,33),(337907,10,571481811836305813,1,1,2),(337949,10,327945870311236603,1,1,1),(337957,10,107924617479997187,1,2,33),(337969,10,10029186530588063,1,2,38),(337973,10,419500708494950803,1,1,1),(337999,10,170335511055689441,1,2,65)]
def pmLateBlock314989_29 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(338027,10,399546465028286989,1,1,5),(338119,10,145317941277506585,1,2,65),(338137,10,251525239346993543,1,1,1),(338153,10,364258551742057111,1,2,98),(338159,10,553410269873956225,1,1,3),(338167,10,276857273673199433,1,2,33),(338183,10,542967115505693785,1,1,3),(338197,10,322940931819889523,1,2,65),(338203,10,448762614293595197,1,1,1),(338207,10,610345386809237425,1,1,2),(338237,10,20091575791131163,1,2,34),(338263,10,565186386224362409,1,1,1),(338267,10,548618144586212989,1,1,3),(338279,10,288570970021188793,1,1,5),(338287,10,555095392282859009,1,1,3),(338293,10,184869076930293971,1,2,33),(338309,10,211766097722272099,1,2,161),(338323,10,709745183964266549,1,1,1),(338347,10,696715211152234829,1,1,1),(338369,10,139159150771720495,1,2,35),(338383,10,411739490744227937,1,1,2),(338389,10,38572039028536883,1,2,65),(338407,10,392120961089619257,1,1,1),(338413,10,717176248446953291,1,1,1),(338449,10,105369543861341567,1,2,34),(338473,10,457979399723391959,1,1,1),(338497,10,295103425637063087,1,1,2),(338543,10,444794898989504257,1,1,2),(338567,10,214260612926391769,1,2,35),(338573,10,278341075062033643,1,1,3),(338579,10,540690856882088245,1,1,3),(338609,10,162592513419816991,1,2,65),(338659,10,12808019847122693,1,2,65),(338669,10,627652985447759947,1,1,2),(338683,10,704811734700669725,1,1,1),(338687,10,166974967911992209,1,2,35),(338707,10,473895777398784437,1,1,1),(338747,10,542020995003863389,1,1,1),(338753,10,564159913046813359,1,1,1),(338777,10,128235074534267911,1,2,65),(338803,10,606191992055677205,1,1,3),(338839,10,710267547193014761,1,1,1),(338867,10,203733586189956949,1,2,37),(338893,10,31060897965439019,1,2,97),(338909,10,265907061606389179,1,1,2),(338959,10,80259177080391329,1,2,34),(338993,10,624547399903771039,1,1,1),(338999,10,520290045181913737,1,1,2)]
def pmLateBlock314989_30 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(339023,10,198749771074224865,1,1,8),(339049,10,470739000132607511,1,1,1),(339103,10,596348094906573617,1,1,1),(339107,10,572529649388947141,1,1,2),(339127,10,269896929218107145,1,1,2),(339139,10,494380803099017189,1,1,1),(339173,10,475686497972088259,1,1,2),(339187,10,46266080230771349,1,2,36),(339223,10,423217763707588457,1,1,1),(339239,10,213503607994564729,1,1,1),(339247,10,184788173925083585,1,2,34),(339257,10,152724436152137191,1,1,2),(339289,10,347342154087001607,1,1,1),(339307,10,28105859826012941,1,2,33),(339323,10,552154763738412445,1,1,6),(339373,10,461351886186979595,1,1,3),(339413,10,637908824416791091,1,1,2),(339433,10,261233647012290455,1,1,1),(339467,10,90958134479794861,1,2,65),(339517,10,714138255284416283,1,1,2),(339527,10,433983221532921241,1,1,2),(339539,10,555132519683420917,1,1,2),(339583,10,565488148037164817,1,1,1),(339589,10,90961453503336035,1,1,5),(339617,10,369069452688474127,1,1,1),(339637,10,585234458272039955,1,1,1),(339649,10,189034514529068591,1,1,1),(339653,10,186812255565241507,1,1,1),(339659,10,663826413987126637,1,1,2),(339673,10,116908850573107079,1,1,2),(339679,10,199740859157716337,1,1,1),(339707,10,268713173718644509,1,1,1),(339727,10,527541942906334625,1,1,1),(339749,9,635695726289110531,1,1,1),(339769,9,427521738705242087,1,1,1),(339799,9,332439385375728041,1,1,1),(339817,9,518722098905182487,1,1,1),(339827,9,208014226874142997,1,2,193),(339839,9,46168419592844305,1,2,65),(339863,9,709704518248806889,1,1,1),(339887,9,720106296829623361,1,1,2),(339943,9,172039341979299641,1,2,34),(339959,9,56057196525931081,1,2,65)]
def pmLateBlock314989_31 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(340007,9,506631719946569593,1,1,2),(340027,9,561297555608718941,1,1,1),(340037,9,41339074164517411,1,2,65),(340049,9,313793725576470463,1,1,4),(340057,9,573567448371536135,1,1,1),(340063,9,42463696619602673,1,2,36),(340073,9,594195957975171607,1,1,2),(340079,9,26258232309438721,1,2,66),(340127,9,307454746659868465,1,1,2),(340129,9,271933926529671695,1,1,1),(340169,9,79626000249450103,1,2,36),(340183,9,624690592379738921,1,1,2),(340237,9,223531574195230571,1,1,2),(340267,9,73743686700928205,1,2,33),(340283,9,191636340378456925,1,2,67),(340297,9,429572177539682039,1,1,1),(340337,9,157561101351160543,1,2,34),(340339,9,365934025792822037,1,1,2),(340387,9,189005661991939013,1,1,1),(340393,9,64810130510668631,1,2,97),(340409,9,457966771740179047,1,1,2),(340429,9,671349850117895723,1,1,1),(340447,9,320594692257008753,1,1,1),(340477,9,650376120175573211,1,1,1),(340519,9,656140180552341881,1,1,1),(340559,9,310344975328362721,1,1,2),(340573,9,94665015724529723,1,2,65),(340577,9,537766647356923855,1,1,2),(340583,9,651294167941102009,1,1,2),(340619,9,567339932806737709,1,1,2),(340633,9,354323285463214919,1,1,1),(340643,9,118871652899892421,1,2,98),(340657,9,406982154209843231,1,1,2),(340687,9,624404314445285729,1,1,1),(340693,9,718506822169208627,1,1,1),(340709,9,519166762166531011,1,1,2),(340723,9,556808460442146965,1,1,1),(340757,9,595079117054662003,1,1,1),(340777,9,313717220309701847,1,1,1),(340787,9,298174226119974613,1,1,2),(340793,9,639048734705306599,1,1,1),(340819,9,254646047182532597,1,1,2),(340849,9,217223354378472671,1,1,1),(340877,9,185534443813250539,1,1,4),(340889,9,418151019530992711,1,1,2),(340897,9,691531028524143887,1,1,1),(340903,9,625783365804531449,1,1,2),(340909,9,434671690555703051,1,1,1),(340913,9,447434722865359135,1,1,3),(340927,9,611221418657285201,1,1,1),(340933,9,128470462687476131,1,2,33),(340937,9,781004780425591,1,2,34),(340939,9,96507615431033453,1,1,3),(340979,9,144400436738941333,1,2,36)]
def pmLateBlock314989_32 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(341017,9,672838911738797255,1,1,2),(341057,9,615527326682923951,1,1,2),(341059,9,326907972363931493,1,1,3),(341063,9,332754698003013529,1,1,2),(341087,9,264430570257830641,1,1,2),(341123,9,623403670211690917,1,1,2),(341179,9,520675350175446749,1,1,1),(341203,9,681622616221871477,1,1,1),(341219,9,420447997611154693,1,1,3),(341227,9,222674698738748045,1,1,2),(341233,9,508492456593692255,1,1,1),(341269,9,709472244828600179,1,1,1),(341273,9,155886280904625607,1,1,2),(341287,9,240388086057106553,1,1,1),(341303,9,30850677812566921,1,2,34),(341323,9,64432458079506413,1,2,33),(341333,9,612943192941215155,1,1,7),(341339,9,659475578651523709,1,1,1),(341347,9,661319228191374725,1,1,1),(341357,9,615238262720327371,1,1,1),(341423,9,12121451542100545,1,2,65),(341443,9,54536510012489957,1,1,1),(341459,9,600185844841131637,1,1,2),(341477,9,668490084284976835,1,1,2),(341507,9,576124262223075109,1,1,3),(341543,9,512767612659446137,1,1,2),(341557,9,546821704755062675,1,1,1),(341569,9,354521145907799471,1,1,1),(341597,9,606840449678763067,1,1,2),(341603,9,204635761045867141,1,1,2),(341617,9,395253224171356127,1,1,1),(341623,9,336261031010662601,1,1,1),(341647,9,109214192252944673,1,1,1),(341687,9,11658109761927433,1,2,65),(341729,9,408059984061582415,1,1,1),(341743,9,502304697904349057,1,1,2),(341749,9,583808468016462419,1,1,1),(341773,9,83186844876576107,1,2,34),(341777,9,539875095924533887,1,1,2),(341813,9,477067883830687891,1,1,2),(341827,9,85152279699506789,1,1,1),(341863,9,551887666200095417,1,1,1),(341879,9,621757314862651849,1,1,1),(341927,9,298592269830226681,1,1,2),(341947,9,645894143650067933,1,1,1),(341953,9,890787031072559,1,1,1),(341959,9,368967089808745241,1,1,1),(341963,9,313589893547899501,1,1,2),(341983,9,633450520269510257,1,1,1)]
def pmLateBlock314989_33 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(342037,9,625701827338871411,1,1,2),(342047,9,700969730839652017,1,1,1),(342059,9,248829009272298445,1,1,3),(342073,9,69513865511751911,1,1,2),(342107,9,337222841708840317,1,1,2),(342143,9,143742299762293009,1,1,2),(342179,9,636592482063784645,1,1,4),(342187,9,485066869884198989,1,1,1),(342197,9,237728492960110099,1,1,3),(342233,9,6216977607334279,1,1,1),(342239,9,216415905798171505,1,1,4),(342257,9,313179623709899359,1,1,3),(342283,9,189989926264724909,1,1,2),(342299,9,103118201088651325,1,1,3),(342319,9,495727351791194561,1,1,1),(342337,9,352848658316695727,1,1,2),(342347,9,283049214118237165,1,1,2),(342359,9,348494811478085545,1,1,1),(342373,9,46400617101293123,1,1,3),(342379,9,466555870003588877,1,1,2),(342389,9,216819631098912979,1,1,2),(342449,9,711805250305281823,1,0,0),(342467,9,439948296168093925,1,1,2),(342527,9,208752599600306833,1,1,2),(342569,9,707349197319871447,1,1,1),(342593,9,235760986829957551,1,1,2),(342599,9,454091083186591129,1,1,2),(342607,9,218252793320646881,1,1,2),(342647,9,294923960221324489,1,1,1),(342653,9,511851882069343579,1,1,2),(342659,9,336584575015629733,1,1,3),(342673,9,64956357485950463,1,1,3),(342697,9,704186515470040151,1,0,0),(342733,9,570078683791486763,1,1,1),(342757,9,256992267440950211,1,1,1),(342799,9,91457529315344801,1,1,1),(342803,9,97327849234878901,1,1,2),(342863,8,239320783348636129,1,1,1),(342869,8,385825079288189875,1,1,1),(342899,8,159859438981917973,1,1,1),(342929,8,351372965768816383,1,1,3),(342949,8,105921610698659459,1,1,1),(342989,8,531145802088898603,1,1,1)]
def pmLateBlock314989_34 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(343019,8,452635960509730189,1,1,1),(343037,8,141339803918871259,1,1,3),(343073,8,653373620129269135,1,1,3),(343087,8,699181529882699969,1,1,1),(343153,8,367025011173983711,1,1,1),(343163,8,76400733570164893,1,2,35),(343177,8,488286547765324343,1,1,2),(343193,8,492511535315412295,1,1,3),(343199,8,27352388277369649,1,2,34),(343219,8,451551586074195029,1,1,1),(343237,8,413216221712433827,1,1,1),(343243,8,97922819272100717,1,2,33),(343289,8,145869742591446439,1,1,2),(343303,8,491348263272201305,1,1,1),(343307,8,183131548329902509,1,1,1),(343313,8,343670764881555583,1,1,3),(343327,8,598888205396179889,1,1,3),(343333,8,666517214511973379,1,1,2),(343373,8,598142407598742955,1,1,5),(343423,8,133732670319837713,1,1,3),(343433,8,582768604628368183,1,1,3),(343489,8,320657329925596463,1,1,1),(343517,8,229331150805385147,1,1,1),(343529,8,93915729008250775,1,1,3),(343543,8,39497840003605577,1,2,34),(343559,8,646739591022011737,1,1,2),(343579,8,512594491964344637,1,1,1),(343627,8,226607510935427309,1,1,3),(343639,8,82840305018726569,1,1,1),(343649,8,564550441402772431,1,1,2),(343667,8,447139639220098069,1,1,1),(343709,8,205222240293580411,1,1,1),(343727,8,147672250738541377,1,1,1),(343769,8,33992061903613831,1,1,2),(343787,8,579597864888371341,1,1,1),(343817,8,602208578446597303,1,1,2),(343823,8,230284600061372833,1,1,3),(343829,8,221039306689237363,1,1,3),(343913,8,318975320304136471,1,1,2),(343933,8,419838441773263451,1,1,1),(343943,8,363593963456402137,1,1,2),(343963,8,4181684093728445,1,2,35),(343997,8,463145489716186267,1,1,2)]
def pmLateBlock314989_35 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(344017,8,70507489937602367,1,1,1),(344039,8,199532818010476345,1,1,3),(344053,8,721661833402792787,1,1,1),(344083,8,279929162018767541,1,1,1),(344117,8,582962183075555731,1,1,1),(344153,8,144779840710295815,1,1,3),(344167,8,706422834464312249,1,0,0),(344173,8,480271256548082123,1,1,1),(344189,8,170947946622014299,1,1,1),(344207,8,559934546010499873,1,1,2),(344209,8,433450036200274943,1,1,1),(344213,8,31232833550481139,1,1,2),(344237,8,460169447226862603,1,1,2),(344243,8,140601660789461077,1,1,2),(344257,8,284132973523753007,1,1,1),(344263,8,535583665161180185,1,1,1),(344269,8,693586673964610859,1,1,1),(344273,8,466265172897826879,1,1,2),(344293,8,372280440914428355,1,1,1),(344327,8,501456723523745881,1,1,2),(344347,8,245919856300088381,1,1,2),(344353,8,69333467203263119,1,1,1),(344363,8,558069472801600717,1,1,2),(344417,8,705422822646226639,1,0,0),(344423,8,523993603231450297,1,1,1),(344453,8,110421150167365987,1,1,2),(344479,8,574508227893068849,1,1,1),(344483,8,368902333546023877,1,1,1),(344497,8,459539729883871007,1,1,1),(344543,8,509845842554393713,1,1,3),(344567,8,469330600598903881,1,1,2),(344587,8,728184036056139437,1,0,0),(344599,8,383175263135498345,1,1,1),(344629,8,108084379292396435,1,1,1),(344683,8,727736088547833869,1,0,0),(344719,8,572061389686479137,1,1,1),(344749,8,6212323034088971,1,1,1),(344753,8,150853199906187295,1,1,3),(344759,8,342898690337049865,1,1,5),(344797,8,250346288208600251,1,1,2),(344819,8,81327405305265301,1,1,1),(344843,8,653083462848089005,1,0,0),(344857,8,510913889064074183,1,1,1),(344873,8,26545959797372119,1,1,2),(344887,8,466537202453301641,1,1,1),(344893,8,349717484597881883,1,1,1),(344909,8,488148611612048299,1,1,2),(344917,8,519004160461652915,1,1,1),(344957,8,287382864115527259,1,1,3),(344959,8,725048842213214225,1,0,0),(344963,8,165660284944255141,1,1,2),(344969,8,627761213940003127,1,0,0),(344987,8,518886890971597501,1,1,2)]
def pmLateBlock314989_36 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(345019,8,153411124410982877,1,1,2),(345047,8,5535198248519209,1,1,1),(345067,8,416511650574113165,1,1,1),(345089,8,288498268425174895,1,1,3),(345109,8,680920053569709683,1,0,0),(345133,8,628697629509118859,1,0,0),(345139,8,314673501259447253,1,1,5),(345193,8,429782760289187351,1,1,1),(345229,8,548467223357884139,1,1,2),(345259,8,284649442998973517,1,1,2),(345263,8,549519654186419521,1,1,2),(345307,8,104300002778895869,1,1,4),(345329,8,252479809819076191,1,1,2),(345379,8,46450414322706245,1,1,1),(345413,8,656817954872948515,1,0,0),(345463,8,669413461244636105,1,0,0),(345473,8,137428097735973103,1,1,3),(345487,8,170911244301784097,1,1,2),(345517,8,589635842042796299,1,1,1),(345533,8,44814672095619739,1,1,1),(345547,8,208251262983743597,1,1,1),(345599,8,376415621769186961,1,1,2),(345607,8,406947295771336025,1,1,1),(345637,8,340585812264893699,1,1,4),(345643,8,69753850193725901,1,1,2),(345659,8,534949402678276189,1,1,2),(345673,8,221300725337891831,1,1,2),(345679,8,110824665792847073,1,1,1),(345707,8,646656659650707469,1,0,0),(345727,8,234044896763778833,1,1,1),(345733,8,97101182761565795,1,1,4),(345739,8,535306472305560365,1,1,1),(345749,8,290616269379994867,1,1,1),(345757,8,435275119721936507,1,1,1),(345769,8,605468089382611031,1,0,0),(345817,8,640398287655905159,1,0,0),(345823,8,299310119291212145,1,1,1),(345853,8,494347605039441371,1,1,1),(345869,8,317335855427784043,1,1,3),(345887,8,700577067396941233,1,0,0),(345889,8,209596204869795983,1,1,1),(345907,8,301730346717877973,1,1,2),(345923,8,673632130360234597,1,0,0),(345937,8,324971072959415999,1,1,3),(345953,8,709957062735496399,1,0,0),(345979,8,513701242571187101,1,1,1)]
def pmLateBlock314989_37 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(346013,8,583188038290061179,1,0,0),(346043,8,73295973254896093,1,1,4),(346079,8,367378894928487025,1,1,3),(346097,8,174695323560417631,1,1,2),(346117,8,524265468450915299,1,1,3),(346133,8,647892527304442483,1,0,0),(346139,8,469280282654976829,1,1,2),(346147,8,37380813432029765,1,1,2),(346169,8,369637169975873767,1,1,1),(346187,8,387291930669873901,1,1,2),(346217,8,258743043727940119,1,1,3),(346223,8,14252040048183553,1,1,4),(346259,8,57501430201531189,1,1,2),(346303,8,271068282204688721,1,1,2),(346309,8,546788147471369891,1,0,0),(346337,8,487358238204034639,1,1,1),(346349,8,702722539179773515,1,0,0),(346369,8,9003826020095087,1,1,1),(346373,8,34961508785399011,1,1,2),(346393,8,43091128644772295,1,1,1),(346397,8,158736080434500859,1,1,3),(346399,8,164539150197245873,1,1,1),(346429,8,149123989257572891,1,1,1),(346433,8,170614626742610095,1,1,3),(346439,8,316417805168435353,1,1,3),(346447,8,113396566588606433,1,1,2),(346453,8,319925824003862963,1,1,3),(346547,8,360996293776803157,1,1,2),(346553,8,60275147617325671,1,1,2),(346559,8,665349777522075217,1,0,0),(346589,7,721621538273385403,1,0,0),(346607,7,581362734539430529,1,0,0),(346639,7,157764114474768545,1,1,9),(346649,7,586069509790438087,1,1,2),(346657,7,677578779359146895,1,0,0),(346667,7,439569488275015117,1,1,2),(346699,7,327275656420871405,1,1,1),(346763,7,342014461350867757,1,1,1),(346793,7,201838877852609623,1,1,3),(346849,7,717274080864575567,1,0,0),(346867,7,731712073810142357,1,0,0),(346873,7,610935003564141479,1,1,2),(346877,7,251369178921916891,1,1,1),(346903,7,475846885524733289,1,1,1),(346933,7,436190267087056019,1,1,1),(346939,7,715238674830475613,1,0,0),(346943,7,418409268690865105,1,1,1)]
def pmLateBlock314989_38 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(347003,7,535630857033923485,1,1,1),(347057,7,638183484784591135,1,1,1),(347059,7,178872489427035989,1,1,1),(347063,7,675261699367148041,1,0,0),(347069,7,121675378752309403,1,1,4),(347099,7,100089187871987965,1,1,1),(347129,7,145805298036571303,1,1,3),(347143,7,427671062379366233,1,1,1),(347167,7,226008611119648433,1,1,2),(347177,7,545951647699828183,1,1,1),(347183,7,248549328933823681,1,1,2),(347197,7,620142211781088539,1,0,0),(347227,7,120931931868874109,1,1,1),(347233,7,41864576861919695,1,1,6),(347239,7,26775762498684857,1,1,1),(347287,7,343364042979801833,1,1,2),(347297,7,681423141313166863,1,0,0),(347317,7,217859839602330131,1,1,1),(347329,7,193531651100845103,1,1,1),(347359,7,176914216343732081,1,1,1),(347437,7,527946232631336075,1,1,1),(347443,7,377016283411236053,1,1,4),(347489,7,135687707077290703,1,1,4),(347513,7,703320360784109095,1,0,0),(347519,7,256628053859700241,1,1,2),(347533,7,273340762497247211,1,1,2),(347539,7,419655526480582709,1,1,1),(347563,7,541300909595700557,1,0,0),(347587,7,253042554099666149,1,1,1),(347609,7,254510300582940295,1,1,1),(347629,7,78888822274065227,1,1,1),(347707,7,716847933258054749,1,0,0),(347717,7,512190045646303267,1,1,2),(347729,7,373392548755791295,1,1,3),(347759,7,342556976692799233,1,1,3),(347773,7,389815276666816859,1,1,1),(347779,7,57032570072183717,1,1,1),(347813,7,95909750302622083,1,1,3),(347849,7,120952748616608887,1,1,2),(347899,7,142047079879791389,1,1,1),(347933,7,188201310278284027,1,1,1),(347959,7,614353516629647753,1,0,0),(347969,7,300890072867016367,1,1,1),(347983,7,315709766510882273,1,1,1),(347987,7,223810978670800885,1,1,1),(347989,7,378307049705850803,1,1,3),(347993,7,193037818041335815,1,1,3)]
def pmLateBlock314989_39 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(348017,7,243533345102481631,1,1,2),(348043,7,473824781218669613,1,1,3),(348053,7,38730505877573107,1,1,2),(348077,7,189057669916652299,1,1,4),(348149,7,512664063708545875,1,0,0),(348163,7,604676332984212773,1,0,0),(348217,7,412784531469240551,1,1,2),(348239,7,334440409183902433,1,1,1),(348247,7,272536422057633449,1,1,1),(348253,7,321983488956366395,1,1,1),(348259,7,186999590820594821,1,1,1),(348269,7,716474168602968523,1,0,0),(348287,7,700066849511674129,1,0,0),(348323,7,343147967703343813,1,1,3),(348353,7,207764713072781359,1,1,2),(348367,7,530437168151837537,1,1,1),(348389,7,279564381298176451,1,1,1),(348407,7,660848456120126281,1,0,0),(348437,7,469979117622651763,1,0,0),(348443,7,320868776364530749,1,1,2),(348457,7,79595741645394647,1,1,1),(348463,7,69619334902275521,1,1,1),(348487,7,100415565537920153,1,1,1),(348527,7,633321912783426049,1,0,0),(348547,7,31896667125452453,1,1,1),(348553,7,530131034206588727,1,0,0),(348563,7,82227133712645173,1,1,1),(348583,7,377053430016859385,1,1,3),(348617,7,693981508691029879,1,0,0),(348637,7,114997786267648955,1,1,1),(348709,7,347023151061637379,1,1,2),(348739,7,552304007697272165,1,0,0),(348757,7,551550299440292531,1,0,0),(348779,7,474702238426454029,1,0,0),(348827,7,586673201382553021,1,0,0),(348833,7,691789817573303311,1,0,0),(348883,7,712389504804722549,1,0,0),(348889,7,228056519980348295,1,1,1),(348917,7,374985615050573395,1,1,1),(348919,7,473824720455656777,1,1,2),(348949,7,96331260039791987,1,1,1),(348989,7,705486931600129051,1,0,0)]
def pmLateBlock314989_40 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(349039,7,649447184163819521,1,0,0),(349043,7,581045431690494229,1,0,0),(349079,7,395716797441151465,1,1,3),(349093,7,344125012992861827,1,1,1),(349099,7,663934005944709965,1,0,0),(349109,7,679387362726545683,1,0,0),(349177,7,241807882283062439,1,1,5),(349183,7,686763283521830033,1,0,0),(349187,7,281583196293404965,1,1,2),(349199,7,37409026793592481,1,1,1),(349303,7,736036279102010057,1,0,0),(349313,7,711828960099981295,1,0,0),(349337,7,205482363234749767,1,1,2),(349369,7,1726279900167527,1,1,1),(349373,7,62757153259037083,1,1,6),(349379,7,685279050091657189,1,0,0),(349387,7,362123296653743981,1,1,1),(349397,7,253487469332429107,1,1,1),(349403,7,38353546597014013,1,1,3),(349409,7,388649197318605391,1,1,2),(349423,7,103724478119416193,1,1,3),(349477,7,435810873739394051,1,1,1),(349493,7,457085887939896979,1,0,0),(349499,7,80105624422879069,1,1,1),(349507,7,152679695593144421,1,1,2),(349519,7,628631924379365345,1,0,0),(349529,7,694287245438264839,1,0,0),(349579,7,133569723492084269,1,1,2),(349589,7,344849594851263475,1,1,3),(349603,7,604936505523066821,1,0,0),(349663,7,489971122114977905,1,0,0),(349667,7,173160738274750981,1,1,2),(349697,7,510970325650010479,1,0,0),(349709,7,43599545259846763,1,1,1),(349717,7,133813384088639603,1,1,2),(349729,7,127508956264136591,1,1,2),(349753,7,262236061599649511,1,1,1),(349759,7,376477610097959633,1,1,1),(349787,7,430410162851017597,1,1,1),(349793,7,166517226220454863,1,1,3),(349813,7,475251010801776083,1,1,1),(349829,7,328352005442936419,1,1,2),(349837,7,334870129279043819,1,1,1),(349849,7,227812799242239815,1,1,1),(349907,7,697540756657292149,1,0,0),(349913,7,703152200902424455,1,0,0),(349919,7,564965147546690929,1,0,0),(349927,7,483027742162314809,1,0,0),(349933,7,422806320782474315,1,0,0),(349939,7,330907664960194709,1,1,2),(349949,7,452153186953393627,1,0,0),(349963,7,33058417296102317,1,1,2),(349967,7,297932055167906209,1,1,1)]
def pmLateBlock314989_41 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(350003,7,502939011026104021,1,0,0),(350033,7,486799077317514943,1,0,0),(350039,7,404587464645110185,1,1,3),(350087,7,169579232119635673,1,1,1),(350089,7,204177340851963191,1,1,1),(350093,7,594616085102207467,1,0,0),(350107,7,365867293065910973,1,0,0),(350137,7,159340947471683687,1,1,1),(350159,7,55834790345129569,1,1,2),(350179,7,114198872288185349,1,1,2),(350213,7,215864547759356899,1,1,2),(350219,7,163329832205177005,1,1,7),(350237,7,607006323975220219,1,0,0),(350249,7,287395886897625559,1,1,2),(350257,7,512642335906039199,1,0,0),(350293,7,182472069866496179,1,1,1),(350347,7,647450623449321773,1,0,0),(350377,7,195372280462412375,1,1,1),(350423,7,725604014934140713,1,0,0),(350429,7,558757592562578107,1,0,0),(350437,7,96406889728387523,1,1,1),(350443,7,731231131427709581,1,0,0),(350447,7,698091112965802369,1,0,0),(350453,7,466575708583826515,1,0,0),(350459,7,554043986954325277,1,0,0),(350503,7,4211376859383929,1,1,2),(350549,7,369324596971319731,1,1,1),(350563,7,452183424029884805,1,0,0),(350587,7,678820719260873117,1,0,0),(350593,7,12972695449119983,1,1,1),(350629,7,676874351975881859,1,0,0),(350657,7,645938242883191087,1,0,0),(350663,7,704182973381829913,1,0,0),(350677,7,517287772280510003,1,0,0),(350699,7,619236841731672973,1,0,0),(350719,7,66301608331889297,1,1,1),(350737,7,507801387319238015,1,0,0),(350747,7,554829151641967933,1,0,0),(350767,7,614266900657096385,1,0,0),(350783,7,732225298909729489,1,0,0),(350789,7,680380118609386531,1,0,0),(350803,7,1400755232927477,1,1,1),(350809,7,361173338770610951,1,1,2),(350843,7,188104445605532317,1,1,2),(350887,7,68726226983600633,1,1,2),(350899,7,37936857176297045,1,1,4),(350947,7,71882940157787909,1,1,1),(350963,7,205195944532505749,1,1,2),(350989,7,81834644060561771,1,1,1)]
def pmLateBlock314989_42 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(351047,7,706286522153732761,1,0,0),(351053,7,51125122441505707,1,1,2),(351059,7,73617465209478133,1,1,1),(351077,7,615001285684869187,1,0,0),(351097,7,211294899399253031,1,1,1),(351133,7,563916236516754299,1,0,0),(351157,7,576167052005222675,1,0,0),(351179,7,947427054328429,1,1,1),(351217,7,117873915128450399,1,1,1),(351223,7,289363120197079625,1,1,1),(351229,7,474678482397303515,1,0,0),(351257,7,633227520198374599,1,0,0),(351259,7,157765195425127229,1,1,2),(351269,7,527566913076386563,1,0,0),(351287,7,209501034488218249,1,1,3),(351293,6,93307160710130971,1,1,2),(351343,6,479468461473254657,1,1,1),(351347,6,455303117980347925,1,0,0),(351383,6,301640951463982825,1,1,3),(351397,6,633088389546753923,1,0,0),(351413,6,415999278403754515,1,1,3),(351437,6,624644450675185963,1,0,0),(351469,6,305908434384151115,1,1,1),(351479,6,481919700184508233,1,1,5),(351497,6,646195192785705655,1,0,0),(351503,6,196173628089986977,1,1,2),(351517,6,673145340775194875,1,0,0),(351529,6,521536796840849111,1,0,0),(351563,6,425612722534154221,1,0,0),(351587,6,188068123634582917,1,1,2),(351599,6,337312288378827265,1,1,1),(351643,6,472511229214023869,1,0,0),(351707,6,527278027537823485,1,0,0),(351727,6,18332974775667329,1,1,1),(351733,6,417537641703772499,1,1,1),(351749,6,591155883923114467,1,0,0),(351763,6,44870662904271029,1,1,2),(351773,6,643143964348568059,1,0,0),(351803,6,171543359538986077,1,1,2),(351829,6,36660317661710003,1,1,3),(351847,6,285263555163208121,1,1,2),(351859,6,518733267523309589,1,0,0),(351887,6,137296218443584801,1,1,2),(351913,6,529484602943172695,1,0,0),(351929,6,60944737986979687,1,1,1),(351959,6,616795942626015529,1,0,0)]
def pmLateBlock314989_43 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(352007,6,430554408779898457,1,0,0),(352043,6,2102689182989005,1,1,6),(352049,6,533605538266971295,1,0,0),(352057,6,646492122399369191,1,0,0),(352069,6,708776274399605027,1,0,0),(352097,6,19817409246272719,1,1,3),(352109,6,615089957867479243,1,0,0),(352123,6,176339091052067741,1,1,1),(352133,6,7573332154603363,1,1,3),(352193,6,265947690319079215,1,1,5),(352217,6,174192026085351559,1,1,3),(352229,6,425128370660620483,1,1,1),(352237,6,189494036413214027,1,1,1),(352249,6,482495564609200295,1,0,0),(352267,6,548750750397213869,1,0,0),(352273,6,461366961764885375,1,0,0),(352309,6,573571306729038227,1,0,0),(352327,6,161491389682139033,1,1,1),(352333,6,518924774282940587,1,0,0),(352349,6,232106956863292987,1,1,2),(352357,6,451614357488784707,1,0,0),(352369,6,317035324881783263,1,1,5),(352399,6,462001578771385121,1,0,0),(352403,6,692459005715585845,1,0,0),(352459,6,657133499219560301,1,0,0),(352483,6,369645824343707909,1,0,0),(352489,6,385199965385880215,1,1,3),(352523,6,666326729919585709,1,0,0),(352543,6,377334015251054513,1,1,1),(352579,6,402306968445496421,1,1,1),(352589,6,2183210224441771,1,1,2),(352607,6,603949610333255665,1,0,0),(352637,6,493894239909891163,1,0,0),(352739,6,420855428871887365,1,0,0),(352753,6,385989175630246751,1,0,0),(352757,6,337183529817109843,1,1,1),(352813,6,696138909324933515,1,0,0),(352817,6,738314837036257183,1,0,0),(352819,6,507949995245004245,1,0,0),(352837,6,301459014991211555,1,1,1),(352853,6,668334821713681075,1,0,0),(352867,6,78646121788618373,1,1,1),(352883,6,198689923438922773,1,1,3),(352909,6,564716110566532331,1,0,0),(352939,6,355623087543261773,1,1,1),(352949,6,644566977112037395,1,0,0),(352973,6,560069894309908267,1,0,0)]
def pmLateBlock314989_44 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(353047,6,286468355178656105,1,1,1),(353057,6,713725663614835855,1,0,0),(353069,6,110126710204156555,1,1,6),(353099,6,132662286073602541,1,1,2),(353117,6,705725838113425723,1,0,0),(353147,6,314792099924251549,1,1,1),(353149,6,382323565030151771,1,0,0),(353173,6,403129026430751219,1,0,0),(353237,6,157682762786037811,1,1,1),(353293,6,173209248129968747,1,1,1),(353317,6,551223945299143427,1,0,0),(353329,6,51230362587025823,1,1,3),(353359,6,531806190343081697,1,0,0),(353429,6,135546140939467507,1,1,2),(353443,6,251362057759139525,1,1,8),(353453,6,154044606384975883,1,1,3),(353489,6,471111618837646399,1,0,0),(353527,6,674903225579718473,1,0,0),(353567,6,640969439200787377,1,0,0),(353603,6,460287368878091365,1,0,0),(353629,6,94697574254709563,1,1,3),(353653,6,298335881150749907,1,1,1),(353657,6,52879994697614887,1,1,1),(353677,6,716495784196493291,1,0,0),(353687,6,732001716629508073,1,0,0),(353699,6,505597312433878981,1,0,0),(353737,6,662967722739721079,1,0,0),(353747,6,670778282401689205,1,0,0),(353777,6,32422386990618463,1,1,2),(353783,6,400622268213734473,1,0,0),(353797,6,665073328896598499,1,0,0),(353807,6,647158580986287265,1,0,0),(353813,6,129729413883826291,1,1,1),(353819,6,12633427656249661,1,1,1),(353833,6,48470214874851287,1,1,2),(353867,6,673029244592837869,1,0,0),(353897,6,458950707472775191,1,0,0),(353917,6,20358226296711515,1,1,1),(353929,6,9936413287011383,1,1,5),(353939,6,615108899602183477,1,0,0)]
def pmLateBlock314989_45 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(354007,6,469260405117130025,1,0,0),(354023,6,68306283461876281,1,1,1),(354037,6,723021903305476691,1,0,0),(354043,6,366206343923402525,1,1,1),(354073,6,506021532400664519,1,0,0),(354097,6,747260518590989471,1,0,0),(354139,6,320072795444754557,1,1,1),(354143,6,287378962838909425,1,1,1),(354149,6,331874391592381507,1,1,1),(354163,6,735466037252079893,1,0,0),(354169,6,54518584090867751,1,1,1),(354209,6,410743843406137615,1,0,0),(354247,6,526024204287917849,1,0,0),(354253,6,659218756153799723,1,0,0),(354259,6,752340647752168565,1,0,0),(354307,6,646168423468013861,1,0,0),(354317,6,472056301005721195,1,0,0),(354323,6,664834995184421557,1,0,0),(354329,6,116747364684153031,1,1,1),(354337,6,516647684986106255,1,0,0),(354353,6,263763490575996319,1,1,2),(354373,6,131690777495284259,1,1,1),(354377,6,611894306650134007,1,0,0),(354443,6,516020186987606317,1,0,0),(354463,6,457400762836176689,1,0,0),(354469,6,421114297426520963,1,0,0),(354479,6,59777092032188737,1,1,1),(354533,6,736551100289851843,1,0,0),(354539,6,419984714681388685,1,0,0),(354553,6,632930566770428327,1,0,0),(354587,6,399725224738842685,1,0,0),(354619,6,731706520184186717,1,0,0),(354643,6,181418706269309429,1,1,2),(354647,6,693940366631873449,1,0,0),(354667,6,292488759980662541,1,0,0),(354689,6,273468591176563951,1,0,0),(354703,6,8652969794926625,1,1,3),(354727,6,659717406042488057,1,0,0),(354737,6,248623829070929695,1,1,2),(354743,6,242350931135583241,1,1,2),(354763,6,623874066864551021,1,0,0),(354779,6,395232739320823549,1,0,0),(354799,6,53178643412573825,1,1,3),(354829,6,670624531499305067,1,0,0),(354833,6,155625432251608447,1,1,1),(354839,6,692362925845199977,1,0,0),(354847,6,577383243710714033,1,0,0),(354869,6,615330851649035155,1,0,0),(354877,6,406615670058556187,1,0,0),(354883,6,57959517949144421,1,1,2),(354953,6,391494977543190583,1,0,0),(354973,6,536719995530367611,1,0,0),(354983,6,217669865859646969,1,1,2),(354997,6,520399922937407507,1,0,0)]
def pmLateBlock314989_46 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(355007,6,636602404807122769,1,0,0),(355009,6,312673317262828079,1,0,0),(355037,6,188751302663322811,1,1,1),(355039,6,82441542916045169,1,1,1),(355049,6,692887074908064919,1,0,0),(355057,6,603249010495417439,1,0,0),(355063,6,533067577666680137,1,0,0),(355073,6,234361637235283567,1,1,1),(355087,6,239655389428957601,1,1,1),(355093,6,125771745688231283,1,1,3),(355099,6,555290266067164733,1,0,0),(355109,6,595925958860872195,1,0,0),(355193,6,326228491096665127,1,0,0),(355297,6,573963774416818511,1,0,0),(355339,6,542624445319799981,1,0,0),(355343,6,717950738478465697,1,0,0),(355379,6,46791072786833365,1,1,1),(355417,6,148157521140120839,1,1,3),(355427,6,124585041788900485,1,1,2),(355457,6,380805666298785775,1,0,0),(355463,6,692880668354833369,1,0,0),(355483,6,403015814537192381,1,0,0),(355499,6,283217442705505357,1,1,2),(355507,6,478258038354021461,1,0,0),(355513,6,434531084281746791,1,0,0),(355519,6,319698175610365265,1,0,0),(355529,6,141204663300004471,1,1,1),(355549,6,140623311832387259,1,1,2),(355609,6,13090497978873287,1,1,1),(355633,6,243201359334476447,1,0,0),(355669,6,203788527699172787,1,1,1),(355679,6,198825807516666865,1,0,0),(355697,6,263522989313607391,1,0,0),(355717,6,583666322677237091,1,0,0),(355723,6,401033827490402861,1,0,0),(355753,6,130828395442065239,1,1,2),(355763,6,467964928375436629,1,0,0),(355777,6,314656431164871983,1,0,0),(355799,6,50926981847217193,1,1,1),(355819,6,100695037018413965,1,1,3),(355847,6,67560128924318041,1,1,1),(355913,6,370673641292360695,1,0,0),(355933,6,626579578009328699,1,0,0),(355939,6,161897328148423301,1,1,2),(355967,6,534188903262504721,1,0,0),(355969,6,180764744425214447,1,1,1)]
def pmLateBlock314989_47 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(356023,6,161184891359712521,1,1,2),(356039,6,265653645313153561,1,0,0),(356093,6,348701461148962267,1,0,0),(356113,6,270662630148006527,1,0,0),(356123,6,146367563701403197,1,1,1),(356129,6,355062876229118095,1,0,0),(356137,6,621196186431394007,1,0,0),(356143,6,125948310698531777,1,1,2),(356173,6,286181954549907371,1,0,0),(356197,6,523208622813432899,1,0,0),(356219,6,561118175325574045,1,0,0),(356243,6,591348596715940405,1,0,0),(356263,6,443784810401256185,1,0,0),(356299,6,549299600914522733,1,0,0),(356327,6,742538626679554873,1,0,0),(356333,6,153144144389631307,1,1,2),(356387,6,651732867104971333,1,0,0),(356443,6,510506419343305085,1,0,0),(356449,6,38506224412048847,1,1,2),(356453,6,353903709162411331,1,0,0),(356467,6,83779265414913557,1,1,1),(356479,6,281420257631894801,1,0,0),(356509,6,436342258168309883,1,0,0),(356549,6,408690652853982883,1,0,0),(356563,6,212619396782418293,1,1,1),(356579,6,341774121007126789,1,0,0),(356647,6,355971637140686969,1,0,0),(356663,6,759533241060415369,1,0,0),(356737,6,339340293660460271,1,0,0),(356803,6,157685908161197285,1,1,5),(356869,6,314350217140776419,1,0,0),(356887,6,456903928711878761,1,0,0),(356893,6,358096120257736187,1,0,0),(356927,6,567264072604754641,1,0,0),(356929,6,297423973240529327,1,0,0),(356933,6,302792419139861539,1,0,0),(356947,6,538279458249610997,1,0,0),(356969,6,174306665279353879,1,0,0),(356989,6,439926665860851035,1,0,0),(356999,6,388962858819240409,1,0,0)]
def pmLateBlock314989_48 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(357047,6,267183388834701577,1,0,0),(357073,6,524836433179367999,1,0,0),(357079,6,326096188654641449,1,0,0),(357083,6,640937882288954365,1,0,0),(357103,6,618607885078198145,1,0,0),(357107,6,374574368378295445,1,0,0),(357109,6,237780683625979475,1,0,0),(357139,6,657767408558945717,1,0,0),(357179,6,138111036588110173,1,1,1),(357229,6,742799046352911563,1,0,0),(357263,6,545129233214708257,1,0,0),(357283,6,225312221314267589,1,0,0),(357293,6,429611617550954251,1,0,0),(357319,6,485862685253199641,1,0,0),(357349,6,15830104292670659,1,1,1),(357353,6,243202650489107863,1,0,0),(357359,6,761928102018159745,1,0,0),(357377,6,561820147491762031,1,0,0),(357389,6,162615849944279659,1,0,0),(357437,5,45950044831835419,1,1,1),(357473,5,480182871940252111,1,0,0),(357503,5,325714369258307857,1,0,0),(357509,5,621148496541432931,1,0,0),(357517,5,316262801309957867,1,0,0),(357559,5,80828473697301257,1,1,1),(357563,5,332140996130750173,1,0,0),(357583,5,284669668563470177,1,1,1),(357587,5,415531191771817333,1,0,0),(357593,5,424646952814458247,1,0,0),(357613,5,400562031419695691,1,0,0),(357619,5,327839787440635541,1,0,0),(357649,5,555455585465313407,1,0,0),(357653,5,13757664132892531,1,1,1),(357667,5,27077981287492421,1,1,1),(357677,5,762592506402837643,1,0,0),(357683,5,592851408269000917,1,0,0),(357689,5,726315837790879207,1,0,0),(357703,5,456500785025825945,1,0,0),(357727,5,522043167952962545,1,0,0),(357733,5,69244374951711299,1,1,1),(357737,5,493049408595732247,1,0,0),(357739,5,259051213906951949,1,1,1),(357767,5,414941823867964633,1,0,0),(357779,5,635633921292317749,1,0,0),(357787,5,67019213228856509,1,1,3),(357793,5,307718655204636431,1,1,1),(357809,5,721233554748353311,1,0,0),(357817,5,152799205479542375,1,1,1),(357823,5,537560519641025105,1,0,0),(357829,5,248766692252828579,1,1,1),(357839,5,309137376393713761,1,0,0),(357859,5,583953849783071237,1,0,0),(357913,5,418371806101782215,1,0,0),(357977,5,489593801788462855,1,0,0),(357983,5,619363570878674161,1,0,0),(357989,5,564475705860361027,1,0,0),(357997,5,389814178137382859,1,0,0)]
def pmLateBlock314989_49 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(358069,5,753045131501261843,1,0,0),(358073,5,515913340936929127,1,0,0),(358103,5,395790509489499433,1,0,0),(358109,5,54786413946415291,1,1,1),(358153,5,444204898448884919,1,0,0),(358157,5,643616921131740523,1,0,0),(358159,5,321747394759621025,1,1,3),(358213,5,67164202839056675,1,1,3),(358223,5,694737858948950497,1,0,0),(358229,5,637248202239104947,1,0,0),(358243,5,403008168775884677,1,0,0),(358273,5,272080771556780783,1,1,1),(358277,5,230902812467799907,1,0,0),(358279,5,469683082875466457,1,0,0),(358297,5,34083253796917319,1,1,1),(358313,5,285471752317741399,1,1,1),(358327,5,587760412798618121,1,0,0),(358349,5,306080154834478123,1,0,0),(358417,5,534992589680073599,1,0,0),(358427,5,593827708967102269,1,0,0),(358447,5,132493070399528129,1,1,6),(358459,5,222362358840988253,1,0,0),(358483,5,410340393186724085,1,0,0),(358487,5,716735079451703977,1,0,0),(358573,5,219558389934019595,1,1,1),(358607,5,625765583373042529,1,0,0),(358613,5,642953994429982003,1,0,0),(358637,5,314108979557602891,1,0,0),(358669,5,70914129128396651,1,1,1),(358697,5,744556519908084439,1,0,0),(358703,5,557046053757781441,1,0,0),(358727,5,254321205526921369,1,1,5),(358733,5,743401002470203819,1,0,0),(358747,5,480243844421052029,1,0,0),(358769,5,765087378275357407,1,0,0),(358783,5,756148473504308753,1,0,0),(358829,5,636108182441178379,1,0,0),(358847,5,724678566798252625,1,0,0),(358859,5,654625970371187821,1,0,0),(358867,5,123065654504402549,1,1,1),(358879,5,340959465577506929,1,0,0),(358903,5,735806571514467401,1,0,0),(358907,5,635471671288231453,1,0,0),(358909,5,490347634312048859,1,0,0),(358973,5,308685039445922587,1,0,0),(358979,5,295602792680559973,1,0,0),(358987,5,370011380038695149,1,0,0),(358993,5,747395414656895423,1,0,0),(358999,5,62967058654560425,1,1,1)]
def pmLateBlock314989_50 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(359027,5,265878802961711125,1,0,0),(359063,5,395395492513965289,1,0,0),(359069,5,269398329416180347,1,0,0),(359137,5,668038479893303375,1,0,0),(359147,5,297719942951197837,1,0,0),(359153,5,562335578061446239,1,0,0),(359167,5,548565484703068049,1,0,0),(359207,5,666229585549407865,1,0,0),(359209,5,530572306962349271,1,0,0),(359243,5,166966357019683309,1,1,1),(359263,5,74847059244988913,1,1,1),(359267,5,671487509952418693,1,0,0),(359279,5,639290949362543617,1,0,0),(359299,5,712235040535743653,1,0,0),(359323,5,685566424286614205,1,0,0),(359327,5,33999695790567985,1,1,2),(359357,5,752400671950715035,1,0,0),(359377,5,689295899138331455,1,0,0),(359389,5,425704358344523195,1,0,0),(359407,5,50626184205059201,1,1,2),(359417,5,748548459473902759,1,0,0),(359449,5,89543553424295111,1,1,1),(359477,5,649001560629095827,1,0,0),(359483,5,349312500536250973,1,0,0),(359509,5,471798150159031475,1,0,0),(359539,5,156006110981972501,1,0,0),(359587,5,32910502101026501,1,1,1),(359599,5,208547863820500289,1,0,0),(359657,5,610832910466653847,1,0,0),(359663,5,625907963673821569,1,0,0),(359713,5,115491238732715663,1,1,1),(359719,5,74873330562417785,1,1,1),(359747,5,722871343834502245,1,0,0),(359753,5,5354560940641015,1,1,3),(359767,5,688415316580275113,1,0,0),(359783,5,194704320448234681,1,0,0),(359837,5,122626961857361275,1,0,0),(359869,5,307500526016113307,1,0,0),(359897,5,287673639758118535,1,0,0),(359929,5,90983231620615847,1,1,2),(359987,5,64457636554942933,1,1,2)]
def pmLateBlock314989_51 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(360007,5,735937561631377817,1,0,0),(360023,5,159732210680208553,1,0,0),(360037,5,619855238606707523,1,0,0),(360049,5,197658418482440159,1,0,0),(360089,5,256911281618995015,1,0,0),(360163,5,97088276547094277,1,1,1),(360167,5,108191334120891961,1,1,2),(360169,5,154640152493424791,1,0,0),(360187,5,658382615723864861,1,0,0),(360197,5,32433449275724515,1,1,1),(360223,5,222114618515802545,1,0,0),(360229,5,531749436214877699,1,0,0),(360257,5,231163235244228271,1,0,0),(360287,5,40519799189796337,1,1,2),(360289,5,372624285217553615,1,0,0),(360293,5,6091636589614147,1,1,1),(360317,5,514922214546879067,1,0,0),(360323,5,198721489862309029,1,0,0),(360337,5,76996090127715071,1,1,1),(360407,5,432702229457965609,1,0,0),(360439,5,646091303181397577,1,0,0),(360457,5,360758310404119991,1,0,0),(360497,5,686769116896300447,1,0,0),(360509,5,336030168134910235,1,0,0),(360589,5,341978368034159339,1,0,0),(360593,5,376142465518631935,1,0,0),(360637,5,459252026856990107,1,0,0),(360649,5,728499843273162359,1,0,0),(360653,5,242261320947221803,1,0,0),(360749,5,235956774517702795,1,0,0),(360769,5,473907114512441519,1,0,0),(360779,5,28884171738675181,1,1,1),(360803,5,557017619688756613,1,0,0),(360817,5,140340469560302303,1,0,0),(360827,5,96509361712873885,1,1,2),(360853,5,110349625583456243,1,1,3),(360863,5,610327312444959793,1,0,0),(360869,5,27739479957595267,1,1,2),(360947,5,294932399162286997,1,0,0),(360953,5,549806667861430951,1,0,0),(360959,5,26289664389806737,1,1,2),(360979,5,727730536424759477,1,0,0),(360989,5,317620183409757691,1,0,0)]
def pmLateBlock314989_52 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(361003,5,93120415494814157,1,0,0),(361013,5,233224226784766867,1,0,0),(361069,5,338438141637139403,1,0,0),(361093,5,672724578293109347,1,0,0),(361183,5,520281112988448113,1,0,0),(361213,5,670343005733147099,1,0,0),(361217,5,203122588760862319,1,0,0),(361219,5,101288040539035685,1,0,0),(361223,5,422846588837542489,1,0,0),(361237,5,275912829081634163,1,0,0),(361279,5,552974442759334865,1,0,0),(361337,5,384827789774070823,1,0,0),(361349,5,72414813818805091,1,1,2),(361357,5,213350913498805739,1,0,0),(361363,5,342037232540763701,1,0,0),(361373,5,82457655699454843,1,0,0),(361409,5,514112663749806895,1,0,0),(361433,5,289074515266966663,1,0,0),(361447,5,6030114246945593,1,1,2),(361463,5,123341089302990409,1,0,0),(361469,5,148822577074406107,1,0,0),(361499,5,708425218062235453,1,0,0),(361507,5,475971111265048133,1,0,0),(361549,5,325441314076335275,1,0,0),(361577,5,740744409373468183,1,0,0),(361637,5,242997166284914563,1,0,0),(361643,5,443881910794996813,1,0,0),(361679,5,650204965261453153,1,0,0),(361687,5,376063850471258921,1,0,0),(361723,5,406141058002706717,1,0,0),(361727,5,583268687513108881,1,0,0),(361763,5,405774132946331461,1,0,0),(361769,5,608290717659473623,1,0,0),(361793,5,390729914388685999,1,0,0),(361799,5,417995442598995097,1,0,0),(361807,5,559893351546955745,1,0,0),(361843,5,770782578334138133,1,0,0),(361877,5,307491473684906995,1,0,0),(361903,5,647597659884860993,1,0,0),(361909,5,96355294208162579,1,1,2),(361919,5,525385211842611793,1,0,0),(361927,5,117873105273695513,1,0,0),(361967,5,376586830154593921,1,0,0),(361973,5,461191784537712979,1,0,0),(361979,5,128620872257888797,1,0,0),(361993,5,723885868244198327,1,0,0)]
def pmLateBlock314989_53 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(362003,5,74851662963367093,1,1,3),(362053,5,462496437369790499,1,0,0),(362059,5,152656290564132077,1,0,0),(362093,5,141054457380759499,1,0,0),(362099,5,598254745421003797,1,0,0),(362107,5,137798945301036701,1,0,0),(362137,5,447122445748240199,1,0,0),(362143,5,700947245256628529,1,0,0),(362147,5,15054891223590085,1,1,2),(362177,5,579904529090215471,1,0,0),(362203,5,154690374617633789,1,0,0),(362213,5,274341633777508291,1,0,0),(362233,5,146811715630593959,1,0,0),(362303,5,579235892178751441,1,0,0),(362309,5,540889569824297251,1,0,0),(362333,5,483533033357550907,1,0,0),(362339,5,570951123162114949,1,0,0),(362347,5,451277104333418765,1,0,0),(362353,5,178925225211437279,1,0,0),(362357,5,60742656086177491,1,0,0),(362393,5,483405049702412359,1,0,0),(362407,5,410437376411001593,1,0,0),(362429,5,742275083954048155,1,0,0),(362443,5,229314430986801773,1,0,0),(362449,5,37137316220952383,1,0,0),(362459,5,102741780183662845,1,1,3),(362473,5,743804783202601367,1,0,0),(362569,5,118785278103512567,1,0,0),(362599,5,268866609616144313,1,0,0),(362633,5,155907555821188663,1,0,0),(362693,5,54546847318218403,1,1,3),(362707,5,506855361815910773,1,0,0),(362717,5,183462193944064699,1,0,0),(362723,5,11009660027699461,1,1,1),(362743,5,266199669964135241,1,0,0),(362753,5,284270325911016559,1,0,0),(362759,5,431702562440634457,1,0,0),(362863,5,370577396922817025,1,0,0),(362903,5,709410086359354345,1,0,0),(362927,5,299802967321780801,1,0,0),(362953,5,769287919133452151,1,0,0),(362969,5,368233252302178951,1,0,0),(362977,5,596176479790960463,1,0,0),(362983,5,346651960827812153,1,0,0),(362987,5,34254829970981773,1,1,2)]
def pmLateBlock314989_54 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(363017,5,749823278631679927,1,0,0),(363019,5,752444752911158957,1,0,0),(363037,5,157202198753568251,1,0,0),(363043,5,332247654826999877,1,0,0),(363047,5,656341330582031737,1,0,0),(363059,5,536178823971653077,1,0,0),(363067,5,95171832966898781,1,0,0),(363149,5,722139570473395435,1,0,0),(363157,5,385743578591062259,1,0,0),(363173,5,255504695721328003,1,0,0),(363179,5,656926426965645901,1,0,0),(363199,5,602354168682881873,1,0,0),(363257,5,538418815221599143,1,0,0),(363269,5,271200375208867555,1,0,0),(363277,5,385507472240863595,1,0,0),(363313,5,517541440250734751,1,0,0),(363317,5,430248621563776147,1,0,0),(363359,5,433906396713645553,1,0,0),(363367,5,156668537077781177,1,0,0),(363373,5,380804287130361035,1,0,0),(363379,5,409683805349374229,1,0,0),(363397,5,495944957974588259,1,0,0),(363403,5,585604536021503021,1,0,0),(363437,5,492881253438541579,1,0,0),(363439,5,152454199580467265,1,0,0),(363463,5,146121946059545,1,1,1),(363523,5,648093880555075877,1,0,0),(363529,5,82788216209803703,1,0,0),(363533,5,330827981433133675,1,0,0),(363557,5,70300032087341827,1,0,0),(363569,5,675799066309712287,1,0,0),(363577,5,708267676816692455,1,0,0),(363589,5,0,0,0,0),(363619,5,293794551025374341,1,0,0),(363659,5,114998369591531821,1,0,0),(363677,5,250890033513997435,1,0,0),(363683,5,387435757323547333,1,0,0),(363719,5,468096550136924185,1,0,0),(363757,5,0,0,0,0),(363767,5,430082900751440713,1,0,0),(363773,5,1514363487251419,1,1,2),(363799,5,0,0,0,0),(363809,5,0,0,0,0),(363829,5,0,0,0,0),(363887,5,624510055265413633,1,0,0),(363947,5,673181546448944461,1,0,0),(363949,5,520459531061123339,1,0,0),(363967,5,695808596667129425,1,0,0),(363977,5,416884338419346295,1,0,0),(363989,5,337642068780659251,1,0,0)]
def pmLateBlock314989_55 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(364027,5,493539756767851037,1,0,0),(364069,5,603706303102969091,1,0,0),(364073,5,769379886632927191,1,0,0),(364079,5,423635361999392449,1,0,0),(364103,5,0,0,0,0),(364129,5,631752752347511759,1,0,0),(364187,5,92989627501314493,1,0,0),(364193,5,596920977928806415,1,0,0),(364213,5,0,0,0,0),(364223,5,558584774035395409,1,0,0),(364289,5,776481833436428911,1,0,0),(364313,5,0,0,0,0),(364333,5,0,0,0,0),(364349,5,434322800092094491,1,0,0),(364373,5,769402002591639475,1,0,0),(364417,5,757180013447004911,1,0,0),(364423,5,0,0,0,0),(364433,5,270566752776477439,1,0,0),(364447,5,762940863543616049,1,0,0),(364459,5,670714648047044429,1,0,0),(364499,5,0,0,0,0),(364513,5,761722646424352079,1,0,0),(364523,5,223370983489207693,1,0,0),(364537,5,329348902487138471,1,0,0),(364543,5,0,0,0,0),(364583,5,0,0,0,0),(364607,5,0,0,0,0),(364627,5,142093208806134005,1,0,0),(364643,5,0,0,0,0),(364657,5,0,0,0,0),(364669,5,325437254275699547,1,0,0),(364699,5,0,0,0,0),(364717,5,0,0,0,0),(364739,5,588012637975988197,1,0,0),(364753,5,25947584475502655,1,1,1),(364759,5,0,0,0,0),(364829,5,0,0,0,0),(364853,5,655330026519720595,1,0,0),(364873,5,0,0,0,0),(364879,5,0,0,0,0),(364909,5,253970339668185803,1,0,0),(364919,5,0,0,0,0),(364937,5,0,0,0,0),(364943,5,0,0,0,0),(364979,5,0,0,0,0),(364993,5,753652857582074159,1,0,0),(364997,5,178817942845622179,1,0,0)]
def pmLateBlock314989_56 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(365003,5,0,0,0,0),(365017,5,0,0,0,0),(365039,5,662254073455171201,1,0,0),(365063,5,0,0,0,0),(365069,5,139015168569251947,1,0,0),(365089,5,0,0,0,0),(365119,5,0,0,0,0),(365129,5,403204482010746871,1,0,0),(365137,5,533013842140848575,1,0,0),(365147,5,0,0,0,0),(365159,5,34669365930800569,1,0,0),(365173,5,643261518948925907,1,0,0),(365179,5,149680118244971165,1,0,0),(365213,5,0,0,0,0),(365249,5,0,0,0,0),(365257,5,584149793017614455,1,0,0),(365293,5,0,0,0,0),(365297,5,0,0,0,0),(365327,5,81818915069130145,1,0,0),(365333,5,0,0,0,0),(365357,5,492162251627051659,1,0,0),(365369,5,0,0,0,0),(365377,5,0,0,0,0),(365419,5,0,0,0,0),(365423,5,0,0,0,0),(365467,5,0,0,0,0),(365473,5,0,0,0,0),(365479,5,0,0,0,0),(365489,5,386713486586046751,1,0,0),(365507,5,0,0,0,0),(365509,5,0,0,0,0),(365537,5,0,0,0,0),(365557,5,0,0,0,0),(365567,5,0,0,0,0),(365587,5,147363269623277237,1,0,0),(365627,5,0,0,0,0),(365669,5,0,0,0,0),(365683,5,338013346733553173,1,0,0),(365689,5,407951884461503783,1,0,0),(365699,5,130116574684886437,1,0,0),(365747,4,86701184367648853,1,1,1),(365749,4,11021147403721235,1,1,3),(365759,4,572931029476531537,1,0,0),(365773,4,793781720813867,1,1,1),(365797,4,329150430675574211,1,0,0),(365809,4,729347608194135647,1,0,0),(365837,4,629251952023249771,1,0,0),(365839,4,303682898658823073,1,0,0),(365903,4,179536043077077985,1,0,0),(365929,4,728991584784332567,1,0,0),(365969,4,773835387202060543,1,0,0),(365983,4,575703289090647089,1,0,0)]
def pmLateBlock314989_57 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(366013,4,548240319658547867,1,0,0),(366019,4,708525925093470437,1,0,0),(366029,4,703232806018374187,1,0,0),(366053,4,233715141480855235,1,0,0),(366077,4,504702467746763995,1,0,0),(366097,4,452229681399699839,1,0,0),(366103,4,32530749261541481,1,1,2),(366127,4,458284352723198657,1,0,0),(366133,4,392312826259242899,1,0,0),(366139,4,121484033897726045,1,0,0),(366167,4,419602901737654441,1,0,0),(366169,4,210174116330067719,1,0,0),(366173,4,116320029117658171,1,0,0),(366193,4,122215802113654751,1,1,1),(366217,4,639498438347674679,1,0,0),(366239,4,537785750308045105,1,0,0),(366259,4,538724353385963093,1,0,0),(366277,4,686876083967626403,1,0,0),(366287,4,72635600623066465,1,0,0),(366293,4,580842222610531123,1,0,0),(366307,4,407137104985900805,1,0,0),(366313,4,590368753756653719,1,0,0),(366329,4,711577202279049127,1,0,0),(366343,4,17460039934923353,1,0,0),(366347,4,274689273664422829,1,0,0),(366383,4,279754625277696961,1,0,0),(366397,4,61203685019273243,1,1,2),(366419,4,655728475331251189,1,0,0),(366433,4,223052766383559887,1,0,0),(366439,4,414588983686811321,1,0,0),(366463,4,524446081794647057,1,0,0),(366467,4,314755926104166565,1,0,0),(366497,4,206199489905719567,1,0,0),(366517,4,150296759691316499,1,0,0),(366547,4,763981237150969973,1,0,0),(366593,4,474673617405989743,1,0,0),(366599,4,475593458288261977,1,0,0),(366607,4,353898298076855969,1,0,0),(366677,4,71278176069288115,1,0,0),(366683,4,253190089629503869,1,0,0),(366697,4,600007005580171799,1,0,0),(366713,4,289647269121558823,1,0,0),(366727,4,344732491567821785,1,0,0),(366733,4,528710578614954731,1,0,0),(366853,4,469085902922726627,1,0,0),(366859,4,208997693494928813,1,0,0),(366869,4,523463339029304179,1,0,0),(366889,4,250266911604914903,1,0,0),(366907,4,503444447798120285,1,0,0),(366917,4,455969650036054819,1,0,0),(366923,4,165223300019253229,1,0,0),(366953,4,309626349744257815,1,0,0),(366973,4,576551460050068571,1,0,0)]
def pmLateBlock314989_58 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(367007,4,37204299489106993,1,1,2),(367019,4,23942926846109005,1,1,8),(367027,4,738260035473466709,1,0,0),(367033,4,26957366858953319,1,1,2),(367049,4,286923142626908023,1,0,0),(367069,4,494982388588823483,1,0,0),(367097,4,484133642401168039,1,0,0),(367127,4,20878454042638441,1,1,1),(367139,4,132894743022699589,1,0,0),(367163,4,25456974491158621,1,1,2),(367219,4,207236316371747861,1,0,0),(367229,4,101070782249354587,1,0,0),(367243,4,435279022545552173,1,0,0),(367259,4,733549960206563773,1,0,0),(367273,4,292234692568276055,1,0,0),(367307,4,526815422859294061,1,0,0),(367309,4,127746881749514027,1,1,2),(367313,4,0,0,0,0),(367357,4,775049253402978779,1,0,0),(367369,4,388227598721816759,1,0,0),(367397,4,0,0,0,0),(367427,4,5430740567317093,1,1,1),(367453,4,496728311116833083,1,0,0),(367457,4,437826755620821199,1,0,0),(367469,4,502388810075178187,1,0,0),(367519,4,0,0,0,0),(367547,4,555281298935662045,1,0,0),(367573,4,82433188815312947,1,0,0),(367597,4,663109685496058187,1,0,0),(367603,4,120370001103909269,1,0,0),(367637,4,119934975771133555,1,0,0),(367649,4,0,0,0,0),(367663,4,643102896179998913,1,0,0),(367673,4,0,0,0,0),(367687,4,633517943220105113,1,0,0),(367699,4,209157779073460469,1,0,0),(367733,4,394542435645236179,1,0,0),(367777,4,371061764798402063,1,0,0),(367789,4,605035405030361099,1,0,0),(367819,4,297605584501990253,1,0,0),(367849,4,0,0,0,0),(367853,4,168538544798431819,1,0,0),(367867,4,397069392376454429,1,0,0),(367883,4,334864219459050925,1,0,0),(367889,4,633855392476483711,1,0,0),(367909,4,447022972062657539,1,0,0),(367957,4,73807737504828851,1,0,0)]
def pmLateBlock314989_59 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(368029,4,340971732474527099,1,0,0),(368059,4,315462807935159261,1,0,0),(368083,4,313127505647957621,1,0,0),(368099,4,397941036872632837,1,0,0),(368107,4,209065877415785357,1,0,0),(368129,4,39208776001075567,1,0,0),(368149,4,0,0,0,0),(368153,4,0,0,0,0),(368189,4,0,0,0,0),(368197,4,49714507861162019,1,0,0),(368227,4,640590446495594117,1,0,0),(368233,4,483474990357295127,1,0,0),(368273,4,525653948620388863,1,0,0),(368279,4,0,0,0,0),(368287,4,0,0,0,0),(368293,4,503843407908565379,1,0,0),(368323,4,235346243031577061,1,0,0),(368359,4,0,0,0,0),(368363,4,149993020409921677,1,0,0),(368399,4,0,0,0,0),(368443,4,0,0,0,0),(368507,4,619469928213750685,1,0,0),(368513,4,0,0,0,0),(368539,4,0,0,0,0),(368597,4,376948572679257139,1,0,0),(368609,4,0,0,0,0),(368633,4,274336760230965415,1,0,0),(368647,4,251912645996468057,1,0,0),(368653,4,611079419564035691,1,0,0),(368689,4,336465366587567519,1,0,0),(368717,4,0,0,0,0),(368729,4,96845119192224007,1,0,0),(368737,4,686207870884277711,1,0,0),(368773,4,215672291548319843,1,0,0),(368783,4,199753438433856289,1,0,0),(368833,4,0,0,0,0),(368857,4,157069523065348487,1,0,0),(368899,4,0,0,0,0),(368939,4,550277447592898765,1,0,0),(368947,4,623020367479663829,1,0,0)]
def pmLateBlock314989_60 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(369007,4,0,0,0,0),(369023,4,750093036874737169,1,0,0),(369029,4,0,0,0,0),(369067,4,0,0,0,0),(369077,4,0,0,0,0),(369079,4,0,0,0,0),(369119,4,298654713739673713,1,0,0),(369133,4,0,0,0,0),(369137,4,28055977172775775,1,1,2),(369143,4,0,0,0,0),(369169,4,55117729999709567,1,0,0),(369197,4,589919672026032523,1,0,0),(369247,4,383744685906497777,1,0,0),(369253,4,673675053406607171,1,0,0),(369263,4,0,0,0,0),(369269,4,32414424082067923,1,0,0),(369283,4,0,0,0,0),(369319,4,208453625875969529,1,0,0),(369353,4,0,0,0,0),(369407,4,89029731679439761,1,0,0),(369469,4,0,0,0,0),(369487,4,17873558128799201,1,0,0),(369539,4,0,0,0,0),(369553,4,0,0,0,0),(369637,4,0,0,0,0),(369647,4,0,0,0,0),(369659,4,0,0,0,0),(369673,4,211811443705704887,1,0,0),(369703,4,0,0,0,0),(369709,4,0,0,0,0),(369739,4,0,0,0,0),(369793,4,0,0,0,0),(369827,4,0,0,0,0),(369829,4,0,0,0,0),(369833,4,0,0,0,0),(369877,4,0,0,0,0),(369893,4,0,0,0,0),(369913,4,680591246009529767,1,0,0),(369917,4,0,0,0,0),(369947,4,436480498051461181,1,0,0),(369959,4,0,0,0,0),(369983,4,0,0,0,0),(369997,4,0,0,0,0)]
def pmLateBlock314989_61 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(370003,4,0,0,0,0),(370009,4,684578661866526215,1,0,0),(370033,4,0,0,0,0),(370057,4,0,0,0,0),(370067,4,0,0,0,0),(370103,4,0,0,0,0),(370159,4,0,0,0,0),(370169,4,0,0,0,0),(370193,4,383996041767176575,1,0,0),(370199,4,0,0,0,0),(370207,4,748854547633679537,1,0,0),(370213,4,0,0,0,0),(370247,4,0,0,0,0),(370373,4,0,0,0,0),(370387,4,0,0,0,0),(370423,4,331024144415862089,1,0,0),(370439,4,0,0,0,0),(370463,4,0,0,0,0),(370477,4,715784147365078667,1,0,0),(370493,4,0,0,0,0),(370529,4,616862868018537679,1,0,0),(370537,4,0,0,0,0),(370547,4,57885395499980053,1,0,0),(370597,4,247807875627311747,1,0,0),(370603,4,0,0,0,0),(370613,4,0,0,0,0),(370619,4,0,0,0,0),(370663,4,0,0,0,0),(370673,4,0,0,0,0),(370687,4,0,0,0,0),(370723,4,0,0,0,0),(370759,4,0,0,0,0),(370793,4,0,0,0,0),(370813,4,0,0,0,0),(370837,4,0,0,0,0),(370873,4,0,0,0,0),(370879,4,0,0,0,0),(370883,4,0,0,0,0),(370897,4,0,0,0,0),(370919,4,0,0,0,0),(370949,4,0,0,0,0)]
def pmLateBlock314989_62 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(371027,4,0,0,0,0),(371069,4,0,0,0,0),(371083,4,0,0,0,0),(371087,4,0,0,0,0),(371143,4,0,0,0,0),(371153,4,0,0,0,0),(371177,4,0,0,0,0),(371179,4,0,0,0,0),(371213,4,0,0,0,0),(371227,4,0,0,0,0),(371233,4,0,0,0,0),(371237,4,0,0,0,0),(371249,4,0,0,0,0),(371257,4,0,0,0,0),(371299,4,0,0,0,0),(371303,4,0,0,0,0),(371339,4,0,0,0,0),(371353,4,0,0,0,0),(371359,4,0,0,0,0),(371383,4,0,0,0,0),(371387,4,0,0,0,0),(371389,4,0,0,0,0),(371417,4,0,0,0,0),(371447,4,0,0,0,0),(371453,4,0,0,0,0),(371479,4,0,0,0,0),(371509,4,0,0,0,0),(371513,4,0,0,0,0),(371549,4,0,0,0,0),(371573,4,0,0,0,0),(371587,4,0,0,0,0),(371627,4,0,0,0,0),(371633,4,0,0,0,0),(371639,4,0,0,0,0),(371663,4,0,0,0,0),(371669,4,0,0,0,0),(371699,4,0,0,0,0),(371719,4,0,0,0,0),(371737,4,0,0,0,0),(371779,4,0,0,0,0),(371797,4,0,0,0,0),(371837,4,0,0,0,0),(371843,4,0,0,0,0),(371857,4,0,0,0,0),(371873,4,0,0,0,0),(371927,4,0,0,0,0),(371929,4,0,0,0,0),(371957,4,0,0,0,0)]
def pmLateBlock314989_63 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(372013,4,0,0,0,0),(372049,4,0,0,0,0),(372059,4,0,0,0,0),(372067,4,0,0,0,0),(372137,4,0,0,0,0),(372167,4,0,0,0,0),(372173,4,0,0,0,0),(372179,4,0,0,0,0),(372223,4,0,0,0,0),(372263,4,0,0,0,0),(372269,4,0,0,0,0),(372277,4,0,0,0,0),(372293,4,0,0,0,0),(372299,4,0,0,0,0),(372313,4,0,0,0,0),(372353,4,0,0,0,0),(372367,4,0,0,0,0),(372377,4,0,0,0,0),(372397,4,0,0,0,0),(372409,4,0,0,0,0),(372413,4,0,0,0,0),(372473,4,0,0,0,0),(372497,4,0,0,0,0),(372523,4,0,0,0,0),(372539,4,0,0,0,0),(372607,4,0,0,0,0),(372613,4,0,0,0,0),(372629,4,0,0,0,0),(372637,4,0,0,0,0),(372677,4,0,0,0,0),(372689,4,0,0,0,0),(372707,4,0,0,0,0),(372719,4,0,0,0,0),(372733,4,0,0,0,0),(372763,4,0,0,0,0),(372769,4,0,0,0,0),(372773,4,0,0,0,0),(372797,4,0,0,0,0),(372803,4,0,0,0,0),(372809,4,0,0,0,0),(372817,4,0,0,0,0),(372829,4,0,0,0,0),(372833,4,0,0,0,0),(372839,4,0,0,0,0),(372847,4,0,0,0,0),(372859,4,0,0,0,0),(372917,4,0,0,0,0),(372943,4,0,0,0,0),(372973,4,0,0,0,0),(372979,4,0,0,0,0)]
def pmLateBlock314989_64 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(373007,4,0,0,0,0),(373019,4,0,0,0,0),(373049,4,0,0,0,0),(373063,4,0,0,0,0),(373127,4,0,0,0,0),(373187,4,0,0,0,0),(373193,4,0,0,0,0),(373207,4,0,0,0,0),(373229,4,0,0,0,0),(373273,4,0,0,0,0),(373327,4,0,0,0,0),(373343,4,0,0,0,0),(373349,4,0,0,0,0),(373357,4,0,0,0,0),(373363,4,0,0,0,0),(373379,4,0,0,0,0),(373393,4,0,0,0,0),(373447,4,0,0,0,0),(373453,4,0,0,0,0),(373459,4,0,0,0,0),(373463,4,0,0,0,0),(373487,4,0,0,0,0),(373489,4,0,0,0,0),(373517,4,0,0,0,0),(373567,4,0,0,0,0),(373613,4,0,0,0,0),(373649,4,0,0,0,0),(373657,4,0,0,0,0),(373669,4,0,0,0,0),(373693,4,0,0,0,0),(373753,4,0,0,0,0),(373757,4,0,0,0,0),(373777,4,0,0,0,0),(373783,4,0,0,0,0),(373823,4,0,0,0,0),(373837,4,0,0,0,0),(373859,4,0,0,0,0),(373903,4,0,0,0,0),(373909,4,0,0,0,0),(373937,4,0,0,0,0),(373943,4,0,0,0,0),(373963,4,0,0,0,0),(373987,4,0,0,0,0),(373999,4,0,0,0,0)]
def pmLateBlock314989_68 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(377717,4,0,0,0,0),(377737,4,0,0,0,0),(377779,3,0,0,0,0),(377789,3,0,0,0,0),(377809,3,0,0,0,0),(377827,3,0,0,0,0),(377843,3,0,0,0,0),(377873,3,0,0,0,0),(377887,3,0,0,0,0),(377963,3,0,0,0,0),(377999,3,0,0,0,0)]
def pmLateBlock314989_69 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(378019,3,0,0,0,0),(378023,3,0,0,0,0),(378083,3,0,0,0,0),(378089,3,0,0,0,0),(378137,3,0,0,0,0),(378149,3,0,0,0,0),(378163,3,0,0,0,0),(378167,3,0,0,0,0),(378179,3,0,0,0,0),(378193,3,0,0,0,0),(378223,3,0,0,0,0),(378229,3,0,0,0,0),(378269,3,0,0,0,0),(378277,3,0,0,0,0),(378283,3,0,0,0,0),(378317,3,0,0,0,0),(378353,3,0,0,0,0),(378439,3,0,0,0,0),(378467,3,0,0,0,0),(378493,3,0,0,0,0),(378503,3,0,0,0,0),(378509,3,0,0,0,0),(378523,3,0,0,0,0),(378559,3,0,0,0,0),(378569,3,0,0,0,0),(378583,3,0,0,0,0),(378593,3,0,0,0,0),(378619,3,0,0,0,0),(378629,3,0,0,0,0),(378667,3,0,0,0,0),(378683,3,0,0,0,0),(378713,3,0,0,0,0),(378739,3,0,0,0,0),(378779,3,0,0,0,0),(378793,3,0,0,0,0),(378809,3,0,0,0,0),(378817,3,0,0,0,0),(378823,3,0,0,0,0),(378893,3,0,0,0,0),(378919,3,0,0,0,0),(378929,3,0,0,0,0),(378949,3,0,0,0,0),(378977,3,0,0,0,0),(378997,3,0,0,0,0)]
def pmLateBlock314989_70 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(379007,3,0,0,0,0),(379013,3,0,0,0,0),(379033,3,0,0,0,0),(379039,3,0,0,0,0),(379073,3,0,0,0,0),(379087,3,0,0,0,0),(379097,3,0,0,0,0),(379123,3,0,0,0,0),(379133,3,0,0,0,0),(379147,3,0,0,0,0),(379157,3,0,0,0,0),(379187,3,0,0,0,0),(379189,3,0,0,0,0),(379199,3,0,0,0,0),(379207,3,0,0,0,0),(379273,3,0,0,0,0),(379277,3,0,0,0,0),(379283,3,0,0,0,0),(379307,3,0,0,0,0),(379319,3,0,0,0,0),(379333,3,0,0,0,0),(379343,3,0,0,0,0),(379369,3,0,0,0,0),(379397,3,0,0,0,0),(379417,3,0,0,0,0),(379433,3,0,0,0,0),(379439,3,0,0,0,0),(379459,3,0,0,0,0),(379549,3,0,0,0,0),(379573,3,0,0,0,0),(379579,3,0,0,0,0),(379607,3,0,0,0,0),(379633,3,0,0,0,0),(379649,3,0,0,0,0),(379663,3,0,0,0,0),(379679,3,0,0,0,0),(379693,3,0,0,0,0),(379699,3,0,0,0,0),(379703,3,0,0,0,0),(379727,3,0,0,0,0),(379777,3,0,0,0,0),(379787,3,0,0,0,0),(379817,3,0,0,0,0),(379837,3,0,0,0,0),(379853,3,0,0,0,0),(379859,3,0,0,0,0),(379889,3,0,0,0,0),(379903,3,0,0,0,0),(379909,3,0,0,0,0),(379913,3,0,0,0,0),(379927,3,0,0,0,0),(379963,3,0,0,0,0),(379979,3,0,0,0,0),(379993,3,0,0,0,0),(379997,3,0,0,0,0),(379999,3,0,0,0,0)]
def pmLateBlock314989_71 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(380047,3,0,0,0,0),(380117,3,0,0,0,0),(380147,3,0,0,0,0),(380179,3,0,0,0,0),(380189,3,0,0,0,0),(380197,3,0,0,0,0),(380203,3,0,0,0,0),(380207,3,0,0,0,0),(380267,3,0,0,0,0),(380299,3,0,0,0,0),(380309,3,0,0,0,0),(380327,3,0,0,0,0),(380329,3,0,0,0,0),(380333,3,0,0,0,0),(380363,3,0,0,0,0),(380377,3,0,0,0,0),(380383,3,0,0,0,0)]
def pmScan3LateData314989 : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := [[],[],[],[],pmLateBlock314989_4,pmLateBlock314989_5,pmLateBlock314989_6,pmLateBlock314989_7,pmLateBlock314989_8,pmLateBlock314989_9,pmLateBlock314989_10,pmLateBlock314989_11,pmLateBlock314989_12,pmLateBlock314989_13,pmLateBlock314989_14,pmLateBlock314989_15,pmLateBlock314989_16,pmLateBlock314989_17,pmLateBlock314989_18,pmLateBlock314989_19,pmLateBlock314989_20,pmLateBlock314989_21,pmLateBlock314989_22,pmLateBlock314989_23,pmLateBlock314989_24,pmLateBlock314989_25,pmLateBlock314989_26,pmLateBlock314989_27,pmLateBlock314989_28,pmLateBlock314989_29,pmLateBlock314989_30,pmLateBlock314989_31,pmLateBlock314989_32,pmLateBlock314989_33,pmLateBlock314989_34,pmLateBlock314989_35,pmLateBlock314989_36,pmLateBlock314989_37,pmLateBlock314989_38,pmLateBlock314989_39,pmLateBlock314989_40,pmLateBlock314989_41,pmLateBlock314989_42,pmLateBlock314989_43,pmLateBlock314989_44,pmLateBlock314989_45,pmLateBlock314989_46,pmLateBlock314989_47,pmLateBlock314989_48,pmLateBlock314989_49,pmLateBlock314989_50,pmLateBlock314989_51,pmLateBlock314989_52,pmLateBlock314989_53,pmLateBlock314989_54,pmLateBlock314989_55,pmLateBlock314989_56,pmLateBlock314989_57,pmLateBlock314989_58,pmLateBlock314989_59,pmLateBlock314989_60,pmLateBlock314989_61,pmLateBlock314989_62,pmLateBlock314989_63,pmLateBlock314989_64,[],[],[],pmLateBlock314989_68,pmLateBlock314989_69,pmLateBlock314989_70,pmLateBlock314989_71,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_4 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 4 pmScan3LateData314989[4]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_5 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 5 pmScan3LateData314989[5]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_6 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 6 pmScan3LateData314989[6]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_7 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 7 pmScan3LateData314989[7]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_8 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 8 pmScan3LateData314989[8]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_9 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 9 pmScan3LateData314989[9]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_10 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 10 pmScan3LateData314989[10]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_11 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 11 pmScan3LateData314989[11]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_12 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 12 pmScan3LateData314989[12]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_13 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 13 pmScan3LateData314989[13]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_14 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 14 pmScan3LateData314989[14]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_15 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 15 pmScan3LateData314989[15]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_16 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 16 pmScan3LateData314989[16]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_17 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 17 pmScan3LateData314989[17]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_18 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 18 pmScan3LateData314989[18]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_19 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 19 pmScan3LateData314989[19]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_20 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 20 pmScan3LateData314989[20]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_21 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 21 pmScan3LateData314989[21]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_22 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 22 pmScan3LateData314989[22]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_23 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 23 pmScan3LateData314989[23]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_24 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 24 pmScan3LateData314989[24]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_25 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 25 pmScan3LateData314989[25]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_26 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 26 pmScan3LateData314989[26]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_27 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 27 pmScan3LateData314989[27]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_28 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 28 pmScan3LateData314989[28]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_29 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 29 pmScan3LateData314989[29]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_30 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 30 pmScan3LateData314989[30]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_31 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 31 pmScan3LateData314989[31]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_32 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 32 pmScan3LateData314989[32]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_33 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 33 pmScan3LateData314989[33]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_34 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 34 pmScan3LateData314989[34]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_35 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 35 pmScan3LateData314989[35]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_36 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 36 pmScan3LateData314989[36]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_37 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 37 pmScan3LateData314989[37]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_38 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 38 pmScan3LateData314989[38]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_39 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 39 pmScan3LateData314989[39]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_40 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 40 pmScan3LateData314989[40]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_41 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 41 pmScan3LateData314989[41]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_42 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 42 pmScan3LateData314989[42]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_43 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 43 pmScan3LateData314989[43]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_44 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 44 pmScan3LateData314989[44]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_45 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 45 pmScan3LateData314989[45]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_46 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 46 pmScan3LateData314989[46]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_47 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 47 pmScan3LateData314989[47]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_48 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 48 pmScan3LateData314989[48]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_49 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 49 pmScan3LateData314989[49]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_50 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 50 pmScan3LateData314989[50]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_51 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 51 pmScan3LateData314989[51]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_52 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 52 pmScan3LateData314989[52]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_53 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 53 pmScan3LateData314989[53]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_54 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 54 pmScan3LateData314989[54]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_55 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 55 pmScan3LateData314989[55]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_56 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 56 pmScan3LateData314989[56]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_57 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 57 pmScan3LateData314989[57]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_58 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 58 pmScan3LateData314989[58]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_59 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 59 pmScan3LateData314989[59]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_60 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 60 pmScan3LateData314989[60]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_61 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 61 pmScan3LateData314989[61]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_62 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 62 pmScan3LateData314989[62]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_63 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 63 pmScan3LateData314989[63]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_64 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 64 pmScan3LateData314989[64]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_68 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 68 pmScan3LateData314989[68]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_69 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 69 pmScan3LateData314989[69]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_70 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 70 pmScan3LateData314989[70]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989_71 : pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 71 pmScan3LateData314989[71]! := by
  unfold pmScan3ResidualBlockCert
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan3LateCert314989All (i : ℕ) (ha : BlueP411SparseU.scan3Allowed i) :
    pmScan3ResidualBlockCert pmScan3SharedUAt 314989 397187 i pmScan3LateData314989[i]! := by
  unfold BlueP411SparseU.scan3Allowed at ha
  by_cases hh36 : i<36
  ·
    by_cases hh20 : i<20
    ·
      by_cases hh12 : i<12
      ·
        by_cases hh8 : i<8
        ·
          by_cases hh6 : i<6
          ·
            by_cases hh5 : i<5
            ·
              have he : i=4 := by omega
              subst i
              exact pmScan3LateCert314989_4
            ·
              have he : i=5 := by omega
              subst i
              exact pmScan3LateCert314989_5
          ·
            by_cases hh7 : i<7
            ·
              have he : i=6 := by omega
              subst i
              exact pmScan3LateCert314989_6
            ·
              have he : i=7 := by omega
              subst i
              exact pmScan3LateCert314989_7
        ·
          by_cases hh10 : i<10
          ·
            by_cases hh9 : i<9
            ·
              have he : i=8 := by omega
              subst i
              exact pmScan3LateCert314989_8
            ·
              have he : i=9 := by omega
              subst i
              exact pmScan3LateCert314989_9
          ·
            by_cases hh11 : i<11
            ·
              have he : i=10 := by omega
              subst i
              exact pmScan3LateCert314989_10
            ·
              have he : i=11 := by omega
              subst i
              exact pmScan3LateCert314989_11
      ·
        by_cases hh16 : i<16
        ·
          by_cases hh14 : i<14
          ·
            by_cases hh13 : i<13
            ·
              have he : i=12 := by omega
              subst i
              exact pmScan3LateCert314989_12
            ·
              have he : i=13 := by omega
              subst i
              exact pmScan3LateCert314989_13
          ·
            by_cases hh15 : i<15
            ·
              have he : i=14 := by omega
              subst i
              exact pmScan3LateCert314989_14
            ·
              have he : i=15 := by omega
              subst i
              exact pmScan3LateCert314989_15
        ·
          by_cases hh18 : i<18
          ·
            by_cases hh17 : i<17
            ·
              have he : i=16 := by omega
              subst i
              exact pmScan3LateCert314989_16
            ·
              have he : i=17 := by omega
              subst i
              exact pmScan3LateCert314989_17
          ·
            by_cases hh19 : i<19
            ·
              have he : i=18 := by omega
              subst i
              exact pmScan3LateCert314989_18
            ·
              have he : i=19 := by omega
              subst i
              exact pmScan3LateCert314989_19
    ·
      by_cases hh28 : i<28
      ·
        by_cases hh24 : i<24
        ·
          by_cases hh22 : i<22
          ·
            by_cases hh21 : i<21
            ·
              have he : i=20 := by omega
              subst i
              exact pmScan3LateCert314989_20
            ·
              have he : i=21 := by omega
              subst i
              exact pmScan3LateCert314989_21
          ·
            by_cases hh23 : i<23
            ·
              have he : i=22 := by omega
              subst i
              exact pmScan3LateCert314989_22
            ·
              have he : i=23 := by omega
              subst i
              exact pmScan3LateCert314989_23
        ·
          by_cases hh26 : i<26
          ·
            by_cases hh25 : i<25
            ·
              have he : i=24 := by omega
              subst i
              exact pmScan3LateCert314989_24
            ·
              have he : i=25 := by omega
              subst i
              exact pmScan3LateCert314989_25
          ·
            by_cases hh27 : i<27
            ·
              have he : i=26 := by omega
              subst i
              exact pmScan3LateCert314989_26
            ·
              have he : i=27 := by omega
              subst i
              exact pmScan3LateCert314989_27
      ·
        by_cases hh32 : i<32
        ·
          by_cases hh30 : i<30
          ·
            by_cases hh29 : i<29
            ·
              have he : i=28 := by omega
              subst i
              exact pmScan3LateCert314989_28
            ·
              have he : i=29 := by omega
              subst i
              exact pmScan3LateCert314989_29
          ·
            by_cases hh31 : i<31
            ·
              have he : i=30 := by omega
              subst i
              exact pmScan3LateCert314989_30
            ·
              have he : i=31 := by omega
              subst i
              exact pmScan3LateCert314989_31
        ·
          by_cases hh34 : i<34
          ·
            by_cases hh33 : i<33
            ·
              have he : i=32 := by omega
              subst i
              exact pmScan3LateCert314989_32
            ·
              have he : i=33 := by omega
              subst i
              exact pmScan3LateCert314989_33
          ·
            by_cases hh35 : i<35
            ·
              have he : i=34 := by omega
              subst i
              exact pmScan3LateCert314989_34
            ·
              have he : i=35 := by omega
              subst i
              exact pmScan3LateCert314989_35
  ·
    by_cases hh52 : i<52
    ·
      by_cases hh44 : i<44
      ·
        by_cases hh40 : i<40
        ·
          by_cases hh38 : i<38
          ·
            by_cases hh37 : i<37
            ·
              have he : i=36 := by omega
              subst i
              exact pmScan3LateCert314989_36
            ·
              have he : i=37 := by omega
              subst i
              exact pmScan3LateCert314989_37
          ·
            by_cases hh39 : i<39
            ·
              have he : i=38 := by omega
              subst i
              exact pmScan3LateCert314989_38
            ·
              have he : i=39 := by omega
              subst i
              exact pmScan3LateCert314989_39
        ·
          by_cases hh42 : i<42
          ·
            by_cases hh41 : i<41
            ·
              have he : i=40 := by omega
              subst i
              exact pmScan3LateCert314989_40
            ·
              have he : i=41 := by omega
              subst i
              exact pmScan3LateCert314989_41
          ·
            by_cases hh43 : i<43
            ·
              have he : i=42 := by omega
              subst i
              exact pmScan3LateCert314989_42
            ·
              have he : i=43 := by omega
              subst i
              exact pmScan3LateCert314989_43
      ·
        by_cases hh48 : i<48
        ·
          by_cases hh46 : i<46
          ·
            by_cases hh45 : i<45
            ·
              have he : i=44 := by omega
              subst i
              exact pmScan3LateCert314989_44
            ·
              have he : i=45 := by omega
              subst i
              exact pmScan3LateCert314989_45
          ·
            by_cases hh47 : i<47
            ·
              have he : i=46 := by omega
              subst i
              exact pmScan3LateCert314989_46
            ·
              have he : i=47 := by omega
              subst i
              exact pmScan3LateCert314989_47
        ·
          by_cases hh50 : i<50
          ·
            by_cases hh49 : i<49
            ·
              have he : i=48 := by omega
              subst i
              exact pmScan3LateCert314989_48
            ·
              have he : i=49 := by omega
              subst i
              exact pmScan3LateCert314989_49
          ·
            by_cases hh51 : i<51
            ·
              have he : i=50 := by omega
              subst i
              exact pmScan3LateCert314989_50
            ·
              have he : i=51 := by omega
              subst i
              exact pmScan3LateCert314989_51
    ·
      by_cases hh60 : i<60
      ·
        by_cases hh56 : i<56
        ·
          by_cases hh54 : i<54
          ·
            by_cases hh53 : i<53
            ·
              have he : i=52 := by omega
              subst i
              exact pmScan3LateCert314989_52
            ·
              have he : i=53 := by omega
              subst i
              exact pmScan3LateCert314989_53
          ·
            by_cases hh55 : i<55
            ·
              have he : i=54 := by omega
              subst i
              exact pmScan3LateCert314989_54
            ·
              have he : i=55 := by omega
              subst i
              exact pmScan3LateCert314989_55
        ·
          by_cases hh58 : i<58
          ·
            by_cases hh57 : i<57
            ·
              have he : i=56 := by omega
              subst i
              exact pmScan3LateCert314989_56
            ·
              have he : i=57 := by omega
              subst i
              exact pmScan3LateCert314989_57
          ·
            by_cases hh59 : i<59
            ·
              have he : i=58 := by omega
              subst i
              exact pmScan3LateCert314989_58
            ·
              have he : i=59 := by omega
              subst i
              exact pmScan3LateCert314989_59
      ·
        by_cases hh64 : i<64
        ·
          by_cases hh62 : i<62
          ·
            by_cases hh61 : i<61
            ·
              have he : i=60 := by omega
              subst i
              exact pmScan3LateCert314989_60
            ·
              have he : i=61 := by omega
              subst i
              exact pmScan3LateCert314989_61
          ·
            by_cases hh63 : i<63
            ·
              have he : i=62 := by omega
              subst i
              exact pmScan3LateCert314989_62
            ·
              have he : i=63 := by omega
              subst i
              exact pmScan3LateCert314989_63
        ·
          by_cases hh69 : i<69
          ·
            by_cases hh68 : i<68
            ·
              have he : i=64 := by omega
              subst i
              exact pmScan3LateCert314989_64
            ·
              have he : i=68 := by omega
              subst i
              exact pmScan3LateCert314989_68
          ·
            by_cases hh70 : i<70
            ·
              have he : i=69 := by omega
              subst i
              exact pmScan3LateCert314989_69
            ·
              by_cases hh71 : i<71
              ·
                have he : i=70 := by omega
                subst i
                exact pmScan3LateCert314989_70
              ·
                have he : i=71 := by omega
                subst i
                exact pmScan3LateCert314989_71

def pmScan3LateCertData (t i : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  if t=314927 then pmScan3LateData314927[i]! else
  if t=314933 then pmScan3LateData314933[i]! else
  if t=314953 then pmScan3LateData314953[i]! else
  if t=314957 then pmScan3LateData314957[i]! else
  if t=314983 then pmScan3LateData314983[i]! else
  if t=314989 then pmScan3LateData314989[i]! else
  []

set_option maxHeartbeats 400000 in
theorem pmScan3LateAllNumeric : pmScan3LateSharedCertStmt pmScan3LateCertData := by
  intro t ht i hi _h98
  unfold pmScan3LateKnown at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with ha|hb|hc|hd|he|hf <;> subst t
  · have he : pmScan1Top 314927 = 397284 := by decide +kernel
    rw [he]
    exact pmScan3LateCert314927All i hi
  · have he : pmScan1Top 314933 = 397274 := by decide +kernel
    rw [he]
    exact pmScan3LateCert314933All i hi
  · have he : pmScan1Top 314953 = 397243 := by decide +kernel
    rw [he]
    exact pmScan3LateCert314953All i hi
  · have he : pmScan1Top 314957 = 397237 := by decide +kernel
    rw [he]
    exact pmScan3LateCert314957All i hi
  · have he : pmScan1Top 314983 = 397197 := by decide +kernel
    rw [he]
    exact pmScan3LateCert314983All i hi
  · have he : pmScan1Top 314989 = 397187 := by decide +kernel
    rw [he]
    exact pmScan3LateCert314989All i hi

#print axioms pmScan3LateAllNumeric
set_option maxHeartbeats 400000 in
theorem pmScan3LateExactConditional (hU : pmScan3ExactSharedU) :
∀ bits : ℕ, bits = 26 →
∀ lo len : ℕ, lo = 314920 → len = 80 →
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
 :=
  pmScan3LateRowsExactFromShared hU pmScan3LateCertData pmScan3LateAllNumeric

#print axioms pmScan3LateExactConditional
