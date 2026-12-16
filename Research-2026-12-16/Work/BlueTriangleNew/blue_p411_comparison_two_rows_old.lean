import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
section
namespace ProofMesh.Node_blue_p411_comparison_two_rows_old
private abbrev proofMeshFrozenType : Prop :=
  (
    (let test (s v : ℕ) : Bool :=
      let f := 1692576*(s-1)*(v-1)
      let e := f-1692565*s*v
      let h := 2*f/e
      decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
    let cut (w : ℕ → Bool) : ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) id
        (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) 26 0
    let t : ℕ := 311603
    let A := 1692576*(t-1)
    let B := 1692565*t
    let top := min 653999 (min (17*A/(8*(A-B))) (cut (test t)))
    ∀ u ∈ List.range' (t+1) (top-t), (¬5 ∣ u-1 ∧ ¬7 ∣ u-1 ∧ ¬37 ∣ u-1 ∧ ¬1307 ∣ u-1 ∧ u.Prime) →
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
    else true) = true) ∧
    (let test (s v : ℕ) : Bool :=
      let f := 1692576*(s-1)*(v-1)
      let e := f-1692565*s*v
      let h := 2*f/e
      decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
    let cut (w : ℕ → Bool) : ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) id
        (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) 26 0
    let t : ℕ := 313163
    let A := 1692576*(t-1)
    let B := 1692565*t
    let top := min 653999 (min (17*A/(8*(A-B))) (cut (test t)))
    ∀ u ∈ List.range' (t+1) (top-t), (¬5 ∣ u-1 ∧ ¬7 ∣ u-1 ∧ ¬37 ∣ u-1 ∧ ¬1307 ∣ u-1 ∧ u.Prime) →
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
    else true) = true)
  )
section ProofMeshHelpers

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



def pmScan2PackedBench311603Block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(311609,107,5558804778393401,1,26,44198172075114135893721634187234019361),(311653,106,359257056326451037,1,26,86527074179721183684755848366672349281),(311659,106,140383887072211795,1,26,171557426876990231454400475474794942529),(311677,106,361269412508138053,1,25,4031901068914693888017914070325855298),(311687,106,533464105050565127,1,25,1413645960787156234702399829475100705),(311713,105,472154324070836497,1,25,2702713562435851921653313877487748194),(311737,105,143426861846271673,1,25,4031901029300612630885956379785364546),(311743,105,644521483022825359,1,24,44338776018777105148651203239937218),(311747,104,390319834462758011,1,25,1496722710523713476650803578708985889),(311749,104,398515405400825341,1,25,2702835254417593716211608862704371010),(311803,103,518306679447238723,1,24,46813150761164506807147569996694595),(311807,103,511529594297263439,1,24,46772584703866046145337577474917441),(311827,103,196595157299075755,1,25,2742917057930533244531697223078053923),(311867,102,428946035593501187,1,24,84417965002240361762563972175792161),(311869,102,617906764574208901,1,24,127254453701651909114901301030848609),(311897,102,368685542001932825,1,24,42918888501897607220452937012675619),(311957,100,358830621078618797,1,24,42959453321067131629437879722247202),(312007,99,240734351146398919,1,24,90908375768070368527903307723739201),(312023,99,579553970225754551,1,23,1341215343060275047458291108059169),(312029,99,201209134966484453,1,24,125957607521119210948152945020012577),(312043,99,318878859979230163,1,24,84459798826120371398744554031090723),(312073,98,349147327319328361,1,24,45515116160498720234413440132777026),(312083,98,319470032149611947,1,24,43000019378214474255666045902750754),(312107,98,431823508171940243,1,23,2638101020401268434997121091929153),(312197,96,280372860288841277,1,23,1341215265683119670047233889306657),(312199,96,295809284878453255,1,23,3938671038212233981670825119484993),(312203,96,169525823036083763,1,23,3936135620953718211086951385171009),(312209,96,639139463910002465,1,22,82439418985281590919351510303779),(312217,96,256947896726206681,1,23,2678628701445247086232710670287938),(312233,95,408534788359110089,1,23,2638140639318228845624434561680481),(312253,95,356116157806842373,1,23,1383049012342992614372174229213219),(312269,95,479445115930305653,1,22,44408701649640956290608059680801),(312283,95,378931263106371427,1,22,43180672384298600874510244677729),(312289,95,578238109760502481,1,22,123045095011914071659246679852194),(312343,94,279743462019554935,1,22,82483986035693172112596479902787),(312349,94,612718910106672805,1,22,92580701159540509118206359702565),(312353,93,123462091612704401,1,23,1380513633581211872102396388770850),(312407,93,49662394941958199,1,22,41912977052597488563179231413313),(312413,92,184557380701529189,1,22,43141051054135129397479452215329),(312427,92,297983319384375379,1,22,82479034237722505453936341746754),(312469,92,273152996513518765,1,22,84974797595948911650678661779492),(312517,91,391686539104830205,1,22,82479034275499133725649743709251),(312527,91,143594376819294335,1,22,45676352249869185688806228002849),(312553,90,545103956511153289,1,21,2655463632618631482995471583361),(312563,90,556348619942733515,1,21,3843882442337615441614045480993),(312583,90,382450512705063559,1,21,1428625194553601902513002447970),(312589,90,561671154609713461,1,21,1350634972189303374453315568738),(312617,89,44574413167400009,1,22,43141089735038954553946378636321),(312619,89,134867019295780243,1,21,1350633838747561635340311692355),(312623,89,608569824129221663,1,21,1309780646231620027972221731876),(312643,89,400241129552938747,1,21,2615848341365840601987919415393),(312673,88,566492235194265937,1,21,1351872912154801778431229101154),(312679,88,587123369646678055,1,21,5151187018411920032521575763009),(312703,88,322012956379115983,1,21,3883536418183690630990512819265),(312709,88,132585031705061437,1,21,2577508506737881440069358784546),(312727,88,343312964816618743,1,21,1507852148142046625475224208450),(312737,87,308777831448519953,1,21,1387771926551279883978425795649),(312743,87,433370574280574951,1,21,1309780532894824474285108692002),(312757,87,262830875913567373,1,21,2577469822289939514459593705506),(312773,87,371755829611401725,1,20,43367910483659359331487482917),(312779,87,199873241160546803,1,21,5111533042565844843110748686369),(312839,86,45553752961291655,1,21,1348157845294148841115916207169),(312857,86,412247196729644633,1,20,120121326323050482481719444545),(312863,86,41122525138631471,1,21,1309780532894824509469480780834),(312899,85,192649239212706299,1,20,120122535248870097110895199361),(312937,85,545605066139429641,1,20,43406559511582816221403383842),(312967,84,649895043290320135,1,19,2554575994097129007415887907),(312979,84,16542953587496491,1,20,82984371924180484811340743810),(312989,84,508117827970312229,1,20,40930642833590913236328286241),(313003,84,445658352472069651,1,19,1356456165328583724334354497),(313009,84,447396360736562689,1,19,2554539395973094735191541794),(313037,83,569730966084484469,1,19,1279082551653976160121947201),(313087,83,443726074591234639,1,19,1395140610964631140509453377),(313109,82,63349713956893229,1,20,120123744174689711740068856929),(313127,82,375643993279636583,1,19,1279082551653976091403519041),(313129,82,506500265262371401,1,19,3756209373022659066082723106),(313133,82,435219381192951317,1,19,1316560395867124821656635425),(313147,82,85342991537455363,1,20,121359304142420752772578214978),(313163,82,452664761217619571,1,19,1279082551653976125763257409),(313207,81,176043024787947799,1,19,2517060372177097552482600002),(313219,81,476879968783985851,1,19,1323814024536886028791744609),(313249,80,656225613169001233,1,18,79829356118529710940522561),(313267,80,14838888029725195,1,19,2517135928889027827746276420),(313273,80,164624925851506873,1,19,2631947250011229788484733987),(313289,80,124926331645649321,1,19,1280291514367078867996279905),(313297,80,447605647541704417,1,19,2521896074302634532362323074),(313333,79,635060263456581709,1,18,83457277310407966024829025),(313343,79,484138263307255631,1,18,155992789556642837800455201),(313373,79,358292378760757925,1,18,41142549263209863829292097),(313387,79,213813877624219795,1,19,2517135928889027827746276420),(313399,79,654926301461880919,1,18,78660497813810919857260578),(313409,78,485753804204286065,1,18,117305982737353986932771873),(313477,78,564477794448629053,1,18,41180292453450648091952194),(313507,77,56113111372415131,1,19,1317769395402784085899249729),(313543,77,62510386828953799,1,18,81040606298828222106732641),(313549,77,80582695724819317,1,18,465515581768685747325439010),(313553,77,528917674071061985,1,18,78620356509686952887355425),(313567,77,374550137007851119,1,18,117343763975095138619822114),(313583,76,53078251501063775,1,18,40009108671049710018200611),(313589,76,560786786585568077,1,18,155992789556642837800457249),(313597,76,7582407923860165,1,19,2554575994097129007415887907),(313603,76,476836155506274619,1,18,81039425707207504695429217),(313619,76,136806387911425451,1,18,39971329739186753930134562),(313637,76,67823506718534045,1,18,78620356509685853275064353),(313639,76,650586078899454055,1,17,1324665376875199717248035),(313669,75,573440946734660221,1,17,3703628938850107794785378),(313679,75,343543908453886463,1,18,41142696837162453505705025),(313717,75,254023639167195853,1,18,78661678369402837028374562),(313739,75,84073271313327155,1,18,155991608965022120422706209),(313763,74,444590001388890011,1,17,1285705817396812851512354),(313777,74,582658428747393793,1,17,2459247360199014302648385),(313829,74,3182824347999965,1,18,117305982737353986832108577),(313849,73,650956948209784441,1,17,3667029589768564050528353),(313879,73,68828340651224695,1,18,117419321838821052976794659),(313883,73,583251966724730147,1,17,1285703511518620339536930),(313889,73,150150305708886161,1,17,1249104090381681580607521),(313897,73,166163682060347209,1,17,2458066768578399967417409),(313933,72,278051863456203253,1,17,2532446313909525975991363),(313949,72,24520411991041637,1,17,1285704664475308244665378),(313969,72,14819715345436225,1,17,2458066769704265648737345),(313987,72,321771687286134715,1,17,1362442002895147598153764),(313997,72,405468306264418229,1,17,2456886140927751632225345),(314003,72,176557285859660843,1,17,1323483596303081034286115),(314059,71,426955548249000691,1,17,3667029553739767031564385),(314107,71,551767520846534467,1,16,77958427640997270849570),(314113,70,205621552335022513,1,17,1324668835639713604897827),(314117,70,400406608768933565,1,17,1249104054349586060314657),(314129,70,285755941235703713,1,17,1249104054350685605496865),(314137,70,146744881584677209,1,17,1286886445012242454875170),(314159,70,531177494836839455,1,16,39034502824358829917249),(314173,70,27993799135594117,1,17,3667029517710970012600417),(314213,69,78535276170954077,1,17,1285703511518620339504162),(314219,69,471958947525054803,1,16,152335555629904414475300),(314227,69,647876375640567883,1,16,79138911210505849866274),(314233,69,233810889496143097,1,16,40252058868182000109697),(314239,69,639593852175299023,1,16,114667306483223684547653),(314243,69,62078562524666555,1,17,2456923041171229772907585),(314257,69,600525176570046241,1,16,77958319557902601390114),(314263,69,652984170576387319,1,16,76814586588441597772898),(314267,69,492273896780899235,1,16,39034502824324470178881),(314299,69,129889072979059843,1,16,40252023964185409914945),(314339,68,147529723618139483,1,16,39108289800619308385345),(314359,68,206186838932816023,1,16,153516183282717446735909),(314407,68,50849000704354663,1,16,79138911316058966132770),(314423,67,640496886934062167,1,15,1366250299909658936417),(314453,67,124887481883720429,1,16,76777691939176610595874),(314467,67,609841204343391451,1,15,2400455829789254715426),(314513,67,2557421630248481,1,16,76778844895863442048034),(314527,66,533495414650460335,1,15,2436199737881224316993),(314543,66,570991966114480799,1,15,1219828213261213434914),(314549,66,154434941214881165,1,16,40178234734956885609505),(314569,66,40756668332805289,1,16,76814586553258298377314),(314597,66,112747016210317277,1,16,76777691903991164765218),(314599,66,618910308066368167,1,15,1257875784065166148674),(314603,66,404476371962100179,1,15,4760522142231531915297),(314627,66,269060749848234299,1,15,1255569835536121103425),(314719,65,300394303559795695,1,15,2436198612015677217857),(314747,64,556920740013870275,1,15,1219828178075767604260),(314779,64,328985427391155619,1,15,1256722968080389571714),(314807,64,538554307094907095,1,15,1255570961367308469313)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block0Good : pmScan2PackedBench311603Block0.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(314813,64,596840769159800837,1,14,38155661560909957153),(314827,64,592442423884786675,1,14,76133423239856718915),(314879,63,237398305650910031,1,15,2399483017084296792097),(314927,63,367677343715180831,1,15,1292463323614820729921),(314933,63,643728238872589325,1,14,38119632763924547617),(314953,63,117069428542006057,1,15,1293616280305947247714),(314957,63,36510674170130933,1,15,1219828213260139693090),(314983,62,294629491197456679,1,15,3581083513390692894754),(314989,62,370462429129790677,1,15,3584506249105346989090),(315013,62,62138246224119613,1,15,2436198612015677213761),(315037,62,526815331421709349,1,14,75014244680914211905),(315047,62,572175206934659303,1,14,74978214749991371841),(315059,62,505273625373894923,1,14,111872828797316269121),(315067,62,634383389796048259,1,14,75014244680914210881),(315083,62,637478238003731699,1,14,74978214749992420449),(315097,61,80097048735446425,1,15,2400455828689810163747),(315103,61,39099885228862063,1,15,1257876839630687503429),(315109,61,513699517725507037,1,14,41578465448506231842),(315179,61,646040661513794963,1,14,39236557358356333603),(315193,61,361241231915041081,1,14,75014244749634735169),(315199,61,405390901243767823,1,14,149919273634788115523),(315223,60,161898988040244535,1,14,39272592752545728547),(315247,60,439973723189908447,1,14,39308616054086895650),(315257,60,53706410986256633,1,14,38119630564867737633),(315269,60,632471121892214333,1,14,111875080597129954369),(315313,60,32280120517870849,1,14,39308651238458984482),(315349,59,234392426088460141,1,14,185730738985342371937),(315373,59,472889116925541205,1,13,1228396450679916609),(315377,59,656679031500734657,1,13,2343069212010939426),(315409,59,364918679109311137,1,14,78437049667990651970),(315437,59,95811880248961301,1,14,111871702897409426497),(315467,59,463094157894577523,1,13,1226142417448634401),(315493,58,173995841002055773,1,14,75016496480962776129),(315517,58,632279128721146693,1,13,2379134291873433634),(315527,58,170152268964457223,1,14,38119630564867737633),(315529,58,257972713187256553,1,14,113025785487369012291),(315559,58,457852218002872039,1,13,2415198274338228258),(315569,58,441765429703398401,1,13,2343069212011004962),(315593,58,16757622584953001,1,14,74978214784351110209),(315599,58,413598283868099711,1,13,2343069212010972194),(315613,57,545161423495029733,1,13,3532020612141749283),(315643,57,444977247835912003,1,13,3498242584078255171),(315677,57,19445465504518565,1,14,39236557358356300835),(315697,57,396448978986662785,1,13,1228394251723769921),(315703,57,310606478419604311,1,13,3497187121636115522),(315739,57,374773682037172195,1,13,4651164088685102147),(315779,56,328149591650793659,1,13,1334228808505526305),(315803,56,155839889617031075,1,13,1226143517094479905),(315829,56,456100912569275533,1,13,2345321045111702596),(315857,56,263209878906395873,1,13,1191238455153165377),(315893,56,347817785321212493,1,13,1194616189232383041),(315899,55,522112961151694403,1,13,1226143517060925473),(315937,55,449952656799596689,1,13,1227268386076004417),(315949,55,114141337084961557,1,13,1227268386077055041),(315977,55,389854010072276777,1,13,2343069212010939426),(316003,55,190254465984345307,1,13,2415130104617371682),(316033,55,170826747871689265,1,13,2345321045111702598),(316067,54,612762080255120027,1,12,38316950545269857),(316073,54,496617599571171017,1,12,37226204944761890),(316087,54,233703988417410007,1,13,1263297148735228033),(316097,54,178563366120938993,1,13,1191238455157359681),(316109,54,73693945660939637,1,13,3496096268660311074),(316133,54,377398831294610909,1,12,37261387169334306),(316139,54,313078063045869011,1,12,37226202797474850),(316153,54,600549540740664697,1,12,38352137064907938),(316189,54,119494558962191269,1,13,2415163089966139426),(316193,54,637744689595019153,1,12,73220912875344929),(316213,53,102680305714047757,1,13,2344195147352343650),(316223,53,60589307066765327,1,13,2343069213084714018),(316243,53,533696781401613163,1,12,39478070257714243),(316259,53,409135341091410395,1,12,73220912875342881),(316297,53,437639771263630825,1,12,73256098321205284),(316339,53,485753964257764363,1,12,75474946073069633),(316343,53,216888126734662871,1,12,37402123583947810),(316363,52,352906977408186355,1,12,73258297378048037),(316403,52,352922476686475211,1,12,38316984906056769),(316423,52,469292776671971719,1,12,253470453200390178),(316439,52,82510046536685687,1,12,73220912841791521),(316453,52,495010406842821277,1,12,110376743640008801),(316469,52,299956025264135693,1,12,39442850452112449),(316493,52,14428488144194549,1,12,37296571541423138),(316507,52,310508618507852515,1,12,39478035897975876),(316567,51,236802892210181623,1,12,74346847110465601),(316577,51,347178865201571345,1,12,40568750358955073),(316633,51,435306595787853721,1,11,2358592064783426),(316637,51,256423919866588133,1,12,73220912841787425),(316649,51,331201234463591561,1,12,109251908884006945),(316663,51,210878382269011351,1,12,73291282659740706),(316697,50,30511590785732441,1,12,73224211376670753),(316699,50,580967560528005667,1,11,2358557706093634),(316703,50,371324127893389871,1,11,2288187888141377),(316717,50,197224512620317717,1,12,145313698768029730),(316753,50,135002800569221473,1,12,39478104617452612),(316759,50,290493205055612215,1,11,4541087278471233),(316769,50,466693212020162897,1,11,1163318803860513),(316777,50,579693693087941641,1,11,2323338972300354),(316783,50,54112430276947423,1,12,73256098321207331),(316817,50,238125451714432289,1,11,2288187886044225),(316819,50,174137237373533995,1,11,1198504283278373),(316847,50,18814343639236511,1,12,38316950545269825),(316853,50,325348087429849229,1,11,1232592297853986),(316859,49,192313097207204483,1,12,37226201723536420),(316879,49,595028698714387327,1,11,2289287432279105),(316903,49,31830991011119527,1,12,110377843151636609),(316907,49,226641026903770835,1,11,1163318904522785),(316937,49,629073871894870889,1,11,1163318803860513),(316957,49,297696614180758693,1,11,2289253072537665),(317029,49,592224450717535837,1,11,2393742077133890),(317047,48,397564183439667223,1,11,2428892089484354),(317063,48,84470415655876871,1,11,2288187889189953),(317077,48,435724374458469037,1,11,2323341119652962),(317089,48,402654040261501969,1,11,2393708792185954),(317123,48,100822563900731771,1,11,2288222246831169),(317159,48,480292303846324391,1,11,1197407925797922),(317179,48,408762080727486787,1,11,1304057365991458),(317189,48,367580834148397757,1,11,2288222246831169),(317197,48,9435635913043765,1,11,3449238879011907),(317209,48,315703238242248025,1,11,3449273238750275),(317257,47,505823850129660457,1,11,1198505323464738),(317263,47,45797766494607871,1,11,2289321792015425),(317267,47,632672654543384939,1,10,71504797697058),(317279,47,91433685708470255,1,11,1197404704539683),(317323,47,185404294992114739,1,11,1233689695553570),(317327,47,320120067441293759,1,11,1197404704539682),(317333,47,254185319843293613,1,11,5665887606572097),(317363,47,442650841576782347,1,10,36353712620641),(317399,47,489692324572951223,1,10,39617953826849),(317419,46,474775282117320403,1,10,38552802986049),(317453,46,567570773024527925,1,10,36353712620609),(317459,46,445178352548125355,1,10,36388072358977),(317483,46,532344804112735379,1,10,212244433536034),(317489,46,304839923180475521,1,10,71505871471650),(317503,46,128288335362651919,1,11,2393708791137378),(317539,46,608381657278457563,1,10,71539158516804),(317557,46,359198800755840973,1,10,106723533718594),(317587,46,271925564077817899,1,10,71573518222402),(317593,46,374672792069432281,1,10,141942263448642),(317599,46,324375201268720303,1,10,71539158516806),(317617,45,374003692557745153,1,10,107788714969122),(317663,45,216145158787752047,1,11,1165517827115041),(317693,45,594496343928417989,1,10,106690243527714),(317729,45,62109531992918417,1,10,36456792884289),(317743,45,480748358316335647,1,10,73708149606434),(317777,45,259901244947230049,1,10,36388072358977),(317783,45,229669466359781687,1,10,71505871471650),(317789,45,280769216469750629,1,10,37418897016865),(317797,45,312211779996369757,1,10,37453257803873),(317827,44,262000208875667131,1,10,74803366168610),(317839,44,136371108085019071,1,10,71544527225954),(317887,44,182801394852585871,1,10,71539158549570),(317903,44,147115198001652095,1,10,38518576416801),(317923,44,151063471399432027,1,10,71541306000482),(317957,44,201072890686470077,1,10,36353712620769),(317959,44,571658575446066055,1,9,1204774044739),(317963,44,559620195149541299,1,10,106690243527714),(317987,44,165317051572911899,1,10,37418897018913),(318007,44,359405043961838167,1,10,71540232225954),(318023,44,647097776962742087,1,9,4433548183585),(318077,43,388253945542967621,1,10,36353712620609),(318103,43,43492761194630647,1,10,38552769431649)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block1Good : pmScan2PackedBench311603Block1.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(318107,43,4053364734295715,1,10,36353712620609),(318173,43,58309769607168485,1,10,36353712620609),(318203,43,409875912579341123,1,9,2234558483489),(318209,43,574976315730221489,1,9,2234524928033),(318229,43,600257626905510445,1,9,2235732921379),(318233,43,567731003611842905,1,9,1136053552163),(318247,43,54481155139072615,1,10,72604376434723),(318259,43,166042977402674827,1,10,142973087060002),(318287,42,99925694368396799,1,10,71504797697058),(318289,42,187832196854274913,1,10,71539158516803),(318299,42,572398579785150947,1,9,1203705513025),(318313,42,15429157462111753,1,10,71573518222403),(318323,42,29311178819414603,1,10,37418930573345),(318337,42,392617749021311281,1,9,3335110395938),(318377,42,663814260108768713,1,9,2234524928033),(318407,42,564710912798194631,1,9,1136053552162),(318419,42,660563272983247595,1,9,2234558491681),(318443,42,93856241141518547,1,10,71506945279010),(318457,42,193542293337547897,1,10,72605416622114),(318467,42,571254971288242235,1,9,1169340531777),(318503,41,627977598663418727,1,9,1169340531809),(318523,41,628727082258873859,1,9,1172562838626),(318559,41,402482739998125807,1,9,1204778239042),(318569,41,306179034504119561,1,9,3334036555809),(318589,41,310098764265227077,1,9,1273494570050),(318629,41,345014666465014301,1,9,4433548183585),(318653,41,586041422169374981,1,9,2234524930081),(318677,41,507537460361216621,1,9,1136053552162),(318679,41,546337609202057143,1,9,3368430897217),(318713,41,201299548481960825,1,9,1169340531777),(318737,41,609118057907969441,1,8,36541989922),(318743,40,420704142614529911,1,9,1136053519394),(318749,40,12482357311381925,1,10,36422432097345),(318817,40,141859895391910225,1,9,1170414306371),(318833,40,177746023121627969,1,9,1169342628961),(318863,40,8263000564522943,1,9,1272419746881),(318883,40,297302149095404443,1,9,1273493521482),(318889,40,178326622749504457,1,9,2235598703650),(318917,40,189633447308851709,1,9,2234524929057),(318919,40,167716340060962759,1,9,1171489096834),(318979,40,627057339323777083,1,8,69929568321),(319027,39,31035386866075531,1,9,1170414339138),(319037,39,31476962648609669,1,9,1203700270145),(319049,39,172069963078644521,1,9,1169340531841),(319057,39,281994785473579105,1,9,2268919269441),(319069,39,10529483545664101,1,9,3368397342817),(319093,39,138603798080224717,1,9,1171488113858),(319097,39,415611129825513977,1,9,2234524928033),(319127,39,451165522338845687,1,8,69828904033),(319129,39,165950926921752025,1,9,2235665814563),(319133,39,604510207324202021,1,8,104193885249),(319147,39,198624376173577747,1,9,2236672444450),(319169,39,622392326598513137,1,8,207268906049),(319183,39,668539462245666943,1,8,105262416963),(319223,39,262280272981398935,1,9,1136053617699),(319259,38,139633078177946147,1,9,1136053519394),(319279,38,159970239883877407,1,9,1204776141890),(319289,38,431386445422723385,1,9,1136053519396),(319339,38,491689917562137427,1,8,310381677633),(319343,38,493003107468048863,1,8,35535232033),(319357,38,417738331436671045,1,8,69896013889),(319387,38,545650959505687459,1,8,207301413953),(319399,38,189666329434881511,1,8,73050195074),(319427,38,161737971817332347,1,9,1137127261218),(319433,38,211879791544338857,1,9,3334036555809),(319469,38,79352938664818517,1,9,1136053519394),(319477,38,332914881969007693,1,8,70903727170),(319483,38,647325397347343939,1,8,69863508225),(319489,38,7045457189364913,1,9,3335177504803),(319499,38,146583805160690099,1,9,1169341580385),(319519,38,476884087513991983,1,8,36609067043),(319547,37,282997464426205187,1,8,37615633442),(319567,37,312660249377691391,1,8,70902744130),(319577,37,157031508649575449,1,8,138548380737),(319589,37,280337176255705181,1,8,69828904033),(319639,37,93357887624922103,1,9,1170414371907),(319673,37,495932197741828025,1,8,69828904001),(319679,37,579001579336046735,1,8,104188642369),(319687,37,498084226764059335,1,8,36810328099),(319699,37,123747130607830507,1,8,207302462529),(319727,37,106769732930049119,1,9,2234524930081),(319729,37,106060941698117569,1,8,39796672546),(319757,37,643020680788343093,1,8,35501672481),(319763,37,459859372044908459,1,8,37615633442),(319819,36,414679194927120499,1,8,71977469090),(319849,36,451495100415539209,1,8,38722930722),(319883,36,181282908414640691,1,8,35501673505),(319897,36,628896675211670233,1,8,69864556609),(319919,36,82507350689777567,1,8,104189690945),(319927,36,134813551058399959,1,8,36575449122),(319937,36,67671694199488241,1,8,69828904001),(319967,36,572886383933951855,1,8,35568781345),(319973,36,377391575168733917,1,8,37615698978),(319993,36,594202106180685433,1,7,2183201859),(320009,36,133245977165125481,1,8,35501672481),(320039,36,49006303714833767,1,8,36541891618),(320053,36,413026966173729805,1,8,69896013889),(320057,36,131824914162404921,1,8,35501672481),(320063,36,666017538608650511,1,7,2182153250),(320107,36,663179212830156883,1,7,2184250434),(320113,36,656848622316119617,1,7,4363225122),(320119,36,616302844226275351,1,7,1142982753),(320143,35,567784840180158655,1,8,69929568321),(320149,35,554396781201390253,1,7,2249328675),(320179,35,614859090106184971,1,7,4330718306),(320213,35,352753653733666925,1,8,36541924387),(320219,35,87391940679019619,1,8,35501672481),(320239,35,354839026575031903,1,8,70902711364),(320267,35,423858709401534131,1,8,69828904001),(320269,35,301912851959767861,1,8,69862459489),(320303,35,143256129879964703,1,8,104188642369),(320317,35,337823767593918085,1,8,36609001507),(320329,35,196252114715760169,1,8,69864556641),(320339,35,466073983386606443,1,7,1109427265),(320387,35,220468133720819387,1,8,69828904033),(320389,35,648609070378965565,1,7,2183201859),(320417,35,57094890467067665,1,8,36541891619),(320449,34,5938431346695409,1,8,38722930722),(320477,34,200923578344688869,1,8,35501674529),(320483,34,242589784578569051,1,8,36541891618),(320513,34,134543193319841969,1,8,39763117090),(320533,34,267032465784954157,1,8,71976485986),(320539,34,565524003261536035,1,7,1243647041),(320563,34,265163597058953611,1,8,207304559681),(320609,34,163745330441626193,1,8,69828904001),(320627,34,382120493983816523,1,7,1141934113),(320647,34,185517133259302663,1,7,1144031297),(320659,34,12353607693325867,1,8,105265562690),(320669,34,290891555767274021,1,7,1109427297),(320687,34,540270879390700703,1,7,1141934113),(320693,34,407144515598562701,1,7,1141935137),(320759,34,336113436214542743,1,7,1109427265),(320767,34,235991108110571599,1,7,2215709730),(320833,33,139985725423997809,1,8,71977469122),(320843,33,442811295073982579,1,7,1110475905),(320899,33,620835387379707067,1,7,2184250434),(320927,33,491854328179977647,1,7,5403378722),(320953,33,566885395315385017,1,7,1142982753),(321017,33,424274630311817849,1,7,1141935137),(321037,33,189533961875757109,1,7,2183201858),(321047,33,73844684339822711,1,7,1141934113),(321053,33,468977356280886437,1,7,1109427297),(321073,33,619500975602005633,1,7,1176539201),(321109,33,174142265759036653,1,7,2282915875),(321143,32,629518977514968599,1,7,1110475873),(321163,32,400019247896554291,1,7,2215712802),(321169,32,501700362051386401,1,7,4330718338),(321187,32,351528954580074139,1,7,1142983745),(321193,32,510189518246286025,1,7,2183234628),(321199,32,559653854459863711,1,7,4363225122),(321227,32,554201695190076659,1,7,2182153250),(321239,32,150243103871969207,1,7,1141935137),(321247,32,59757929977924207,1,7,1142982753),(321289,32,422855868024590953,1,7,1210091585),(321313,32,79284079400614801,1,7,1144032321),(321319,32,373456808021820007,1,7,2187396162),(321323,32,462238883375688083,1,7,1175492641),(321359,32,546661414352681471,1,7,1109427297),(321367,32,657418279376345911,1,6,35849282),(321397,32,54628348930649293,1,7,2185299010)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block2Good : pmScan2PackedBench311603Block2.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(321403,32,24101988131690179,1,7,5436934178),(321443,32,636168986649003419,1,6,44074081),(321449,32,518928862711521737,1,6,36734017),(321467,32,20260961534464643,1,7,1110475841),(321509,31,568585374940938461,1,6,34702370),(321547,31,583840517010507187,1,6,35718242),(321569,31,132041068056775313,1,7,1109427265),(321577,31,352059648432589129,1,7,2183201858),(321593,31,657132689446774841,1,6,34669602),(321617,31,677476252824759905,1,6,34669603),(321619,31,197020411712626795,1,7,2249264166),(321647,31,360974367498648287,1,7,1109427425),(321709,31,464378361425104021,1,6,69240961),(321733,31,591476351475119869,1,6,70289537),(321743,31,29764527265380479,1,7,1141934113),(321757,31,371823988281631717,1,7,3289450530),(321779,31,7174368927212747,1,7,2182153250),(321799,31,206165063269574791,1,7,3289516066),(321817,31,495797151746528089,1,6,69241921),(321823,31,53173546531725871,1,7,2184250434),(321829,31,547922607174054301,1,6,35816546),(321947,30,104421014697409955,1,7,1209042977),(321949,30,106423683203324197,1,7,2187396162),(321983,30,34927941896421263,1,7,1109427265),(322009,30,306411593380414105,1,6,35718211),(322013,30,492231570449568485,1,6,34702371),(322037,30,621766079701225037,1,6,35685473),(322039,30,281667602729349271,1,6,69240929),(322067,30,458101693026530987,1,6,35685473),(322073,30,266580061867473497,1,7,1141934113),(322079,30,128434846107568943,1,7,1175488545),(322093,30,641809259740900117,1,6,69240961),(322097,30,324437491464082049,1,6,34669602),(322109,30,388589880100775813,1,6,34702371),(322139,30,481435933284097763,1,6,34767907),(322193,30,577363493057361953,1,6,135302177),(322213,30,449545290525427741,1,6,71339073),(322229,30,242215401884832653,1,6,35685441),(322237,30,478568115627881221,1,6,35750978),(322243,30,196959638825020795,1,6,35750979),(322247,30,366041089764217031,1,6,35685441),(322249,30,648973512745643689,1,6,68225058),(322319,29,124306766341376063,1,7,2182251555),(322327,29,435582350851570039,1,6,69242945),(322339,29,589328216499397147,1,6,68230178),(322349,29,557788909629754901,1,6,68192289),(322397,29,490849265013174629,1,6,68193313),(322403,29,444704087989194203,1,6,34669604),(322409,29,192562168579759625,1,6,101759009),(322417,29,15231060737011009,1,7,1142983745),(322429,29,639693246989836357,1,6,68226082),(322433,29,668789292887912753,1,6,34669603),(322459,29,426821811084805027,1,6,70291521),(322513,29,62786293728420577,1,7,3256976514),(322523,29,175053988312494947,1,6,35685473),(322537,29,278314866075372937,1,6,69240929),(322549,29,543287691453363277,1,6,38863938),(322559,29,120275350383704399,1,6,34669602),(322573,29,536991716094004789,1,6,72386721),(322583,29,250212367295788151,1,6,68193313),(322607,29,354844597947242783,1,6,68192289),(322613,29,456172470947269133,1,6,34669603),(322627,29,425370380375368699,1,6,35718210),(322633,29,106828313415243049,1,6,68225058),(322649,29,235261284048363545,1,6,34669606),(322669,29,71661996240383701,1,6,68257826),(322709,29,428523116926141613,1,6,35685441),(322727,28,132483581315999975,1,7,1109427265),(322747,28,368444534100413827,1,6,68225058),(322769,28,276693154511307233,1,6,35685441),(322783,28,114651678205209199,1,6,68225058),(322807,28,9066418362757015,1,7,2249263140),(322849,28,356658831203210641,1,6,68257826),(322859,28,287790265595378579,1,6,37782625),(322877,28,281868612583810181,1,6,35685441),(322919,28,345031806478046759,1,6,68192289),(322963,28,404945770524981547,1,6,35751010),(322969,28,204610074015727321,1,6,68257826),(322997,28,602800931956794509,1,5,1115170),(322999,28,173368179952148695,1,6,35718211),(323003,28,542036117387206787,1,6,35685473),(323027,28,239896127076697835,1,6,35685441),(323053,28,351196547834734933,1,6,101780517),(323077,28,623415596888271805,1,5,2163779),(323083,28,651607529741486515,1,5,2132033),(323087,28,487043227286407487,1,5,1083425),(323123,28,557725296167127947,1,5,1083425),(323137,28,315758983152114289,1,6,69241921),(323207,27,642501509666708231,1,5,2131009),(323243,27,516138038029915667,1,6,68192289),(323249,27,449778734577911297,1,6,37782593),(323273,27,669012152531149481,1,5,1085473),(323333,27,650382486384172733,1,5,1084449),(323339,27,572315691847199411,1,5,2131073),(323369,27,355704366745014857,1,6,34669602),(323377,27,556515234728365441,1,5,2196546),(323383,27,606697798143639895,1,5,2132033),(323413,27,577566937824511981,1,5,3212354),(323419,27,1873200245432803,1,6,35750981),(323467,27,574962954930124339,1,5,2163778),(323473,27,295428771677631265,1,6,102795329),(323507,27,389924540492809739,1,6,68193313),(323509,27,636040588697210509,1,5,4229217),(323537,27,105155253629673185,1,6,269518881),(323549,27,385058284001775845,1,5,2131009),(323567,27,564312885395835743,1,5,1083425),(323579,27,672240181459239491,1,5,1213474),(323599,27,281568568831961407,1,6,71340097),(323623,27,138381029377020775,1,6,35750979),(323647,27,160177473685945615,1,6,35718211),(323699,26,446540237609009483,1,5,1083425),(323707,26,492423164777859523,1,5,1116194),(323717,26,426439088544881981,1,5,2131009),(323759,26,121017287530437791,1,6,35685473),(323767,26,21211216820823511,1,6,68257826),(323789,26,429483789177612149,1,5,1115170),(323797,26,463323062902636141,1,5,2262082),(323803,26,591241361712970339,1,5,3212386),(323819,26,264986002949732819,1,6,36734049),(323837,26,378651961222949573,1,5,1083425),(323879,26,309335264569093223,1,5,1083425),(323903,26,491997876365846543,1,5,1115173),(323923,26,561830066043994987,1,5,2132065),(323927,26,12738769823161655,1,6,35685441),(323957,26,551586372600984269,1,5,2131009),(323987,26,139395335982165803,1,6,34669602),(324053,26,277341743709069677,1,5,1083425),(324067,26,512839756208000347,1,5,2163874),(324089,26,330574708842811001,1,5,2131073),(324097,26,99157746607125169,1,6,69241921),(324113,26,86343063810410657,1,6,35685473),(324119,26,8696302127459447,1,6,68193313),(324179,26,252179710744638059,1,5,5276769),(324209,25,66885522972501569,1,6,36734049),(324217,25,147483272379184633,1,6,36766786),(324223,25,211915132000020175,1,5,2132033),(324239,25,102314714760401087,1,6,34669602),(324293,25,540631400523314429,1,5,1115170),(324299,25,179032200339937523,1,6,101746721),(324319,25,494209920614987887,1,5,3181633),(324329,25,616231353303295625,1,5,1084449),(324397,25,293831377380897301,1,5,2132033),(324403,25,657644191071307915,1,5,2132033),(324419,25,301699641523068155,1,5,2131009),(324427,25,287206704754684531,1,5,2132033),(324439,25,593096609357596471,1,5,2262114),(324449,25,223167074751169361,1,5,1083425),(324469,25,434583498973477069,1,5,3212386),(324473,25,351414855571094777,1,5,1083425),(324497,25,333156323579215649,1,5,1115170),(324503,25,598620955335011063,1,5,1088545),(324517,25,185730358160894749,1,5,1117218),(324523,25,456605579178047251,1,5,1117218),(324529,25,334098988841627905,1,5,2135105),(324557,25,221488075781467253,1,5,4228161),(324587,25,490903016588042963,1,5,1115170),(324589,25,292440086182223701,1,5,2132065),(324593,25,9674949359303873,1,5,1115171),(324617,25,432614469070536041,1,5,1147938),(324637,25,29454169145867941,1,6,35816514)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block3Good : pmScan2PackedBench311603Block3.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(324673,25,99061793054913649,1,5,4260994),(324697,25,453927668140044313,1,5,6358082),(324707,25,523214889818942171,1,5,1147938),(324733,25,623319510334594885,1,5,1148964),(324743,25,134974567067549447,1,5,1083425),(324757,25,460251225998277805,1,5,2163780),(324763,25,598514579326631587,1,5,2196578),(324799,24,233495164185267343,1,5,1148963),(324809,24,129491702383946921,1,5,1083425),(324839,24,262442761587846311,1,5,1083425),(324847,24,159630288439797343,1,5,1116194),(324869,24,375971991889406141,1,5,1147938),(324889,24,611180457160826713,1,5,2132033),(324893,24,611586665636798885,1,5,1083425),(324949,24,30621744181703149,1,5,1116194),(324953,24,669982959171958553,1,5,1115171),(324977,24,428626054658716481,1,5,1083425),(324979,24,33383404565171275,1,5,2163780),(325019,24,412248503587208099,1,5,3179649),(325027,24,109149263864412571,1,5,2132033),(325043,24,431747944758293003,1,5,1084449),(325063,24,640332294269338567,1,4,100386),(325079,24,118802721313767095,1,5,1084449),(325093,24,591052221890909917,1,4,99426),(325133,24,574972823159036981,1,4,66594),(325153,24,611883146906827921,1,5,4230209),(325163,24,403619175195415187,1,5,1083425),(325187,24,280790016280319483,1,5,3179585),(325189,24,429224101456473469,1,5,3180673),(325217,24,616039288419725393,1,4,34849),(325219,24,386389143885927643,1,5,2132033),(325229,24,511239139894888661,1,4,34849),(325307,24,400647926739154307,1,5,1083425),(325309,24,598243585601522437,1,4,38977),(325343,24,26693919279598703,1,5,2131009),(325349,24,153170956695081437,1,5,3179585),(325439,23,73981847319776783,1,5,2131009),(325447,23,587582778795270727,1,4,34945),(325463,23,170740812047700791,1,5,1115170),(325477,23,115821326142935389,1,5,2163778),(325513,23,620071234172422633,1,4,66627),(325517,23,5808311401567925,1,5,1083425),(325537,23,304151085551784721,1,5,2132033),(325597,23,259891924869313765,1,5,1116197),(325607,23,152436359954303399,1,5,1084449),(325643,23,458186959215867827,1,4,164898),(325667,23,623024171069087003,1,4,34849),(325673,23,484247239338602825,1,4,33857),(325693,23,349645403658577285,1,5,2327619),(325709,23,544643379539117045,1,4,33857),(325723,23,299260322844532963,1,5,2163779),(325729,23,549103741402041937,1,4,36929),(325747,23,552175126180870987,1,4,66658),(325769,23,120004368705085673,1,5,1147942),(325777,23,374685538767841825,1,4,67620),(325783,23,276223950076151287,1,5,2196610),(325807,23,303143390611293343,1,5,1116194),(325813,23,70313531968269709,1,5,3180737),(325849,23,102793214171122585,1,5,2163779),(325877,23,236363272907382605,1,5,1115171),(325883,23,472478843398134083,1,4,33857),(325889,23,660256477510179761,1,4,34849),(325939,23,157057372612121227,1,5,3181633),(325943,23,306011238981559127,1,5,2131041),(325957,23,159328043531597437,1,5,2132193),(325987,23,243363562378340827,1,5,2132097),(325993,23,250821956432195593,1,4,68651),(325999,23,395520255246031327,1,4,69666),(326023,22,87298460307838471,1,5,1118242),(326057,22,268262655620229065,1,5,2131009),(326063,22,426192341333191583,1,4,33857),(326083,22,532591958351402107,1,4,34913),(326087,22,181892291819962823,1,5,1115170),(326099,22,640829990865459947,1,4,33857),(326113,22,654162298216113361,1,4,69666),(326143,22,649772717579215183,1,4,35905),(326147,22,646291540652886587,1,4,34849),(326149,22,106961553602035645,1,5,2133057),(326153,22,44800217886775145,1,5,2131009),(326189,22,678517777395594005,1,4,35873),(326203,22,294425324754075139,1,5,3180673),(326219,22,65834711415669107,1,5,4228161),(326309,22,428349802818355229,1,4,34849),(326323,22,650401463781474571,1,4,68642),(326353,22,257073668246549473,1,4,69667),(326437,22,163852777484916637,1,5,1116194),(326449,22,72944412482556289,1,5,3180705),(326479,22,123581259040620031,1,5,2132065),(326497,22,134965276918602577,1,5,2132065),(326503,22,379440577879470631,1,4,66626),(326539,22,591214597532502067,1,4,71714),(326549,22,376017354737580461,1,4,34849),(326567,22,133135345992285671,1,5,1083425),(326597,22,646631276365543421,1,4,33857),(326609,22,464929303861297889,1,4,66594),(326617,22,517918597894561945,1,4,66627),(326633,22,561160042898496905,1,4,99363),(326657,22,315930410788456625,1,4,33857),(326659,22,197763134257224763,1,4,99395),(326687,22,161985203328441647,1,4,66594),(326693,22,296598505178999453,1,4,33857),(326707,21,170338571905483147,1,5,1116194),(326737,21,507525835351964257,1,4,66722),(326773,21,601680991547861965,1,4,100387),(326779,21,554647229641261507,1,4,66626),(326863,21,142407704281047679,1,4,67618),(326867,21,527811155956977131,1,4,99362),(326869,21,225535232797091437,1,4,69666),(326903,21,118031642882966423,1,5,2131009),(326923,21,129496415650216627,1,5,1181730),(326939,21,477032987053009955,1,4,35873),(326947,21,227784311679533083,1,4,67618),(326983,21,486200968735302727,1,4,99426),(326993,21,137410940779260257,1,4,132130),(327017,21,108214632060873737,1,4,34849),(327023,21,591399034247745503,1,4,33857),(327059,21,400899521866786091,1,4,33921),(327079,21,495996695348079079,1,4,67618),(327127,21,537939533160288439,1,4,70690),(327133,21,633831478500908773,1,4,66631),(327163,21,87593370988187203,1,4,66629),(327179,21,640512587641881011,1,4,33889),(327193,21,328136439062621785,1,4,34881),(327203,21,389280484631018267,1,4,33953),(327247,21,474545235773039359,1,4,68642),(327263,21,579910373488205039,1,4,33889),(327277,21,476525462339209429,1,4,68642),(327289,21,217966461180187129,1,4,66658),(327317,21,558858408859851437,1,4,34849),(327319,21,592013549146800631,1,4,99426),(327337,21,257269592097727177,1,4,34913),(327343,21,296101851496431775,1,4,132163),(327347,21,505493405701147403,1,4,33857),(327407,21,207606880217002079,1,4,33857),(327409,21,113185802268373441,1,4,100386),(327443,21,300284547888970667,1,4,33889),(327463,20,239234396671420519,1,4,34945),(327469,20,35064739667481109,1,5,4229217),(327473,20,138656285734325633,1,5,1115172),(327479,20,410530901868836183,1,4,33857),(327493,20,114898566674054269,1,4,66658),(327499,20,158353445698833523,1,4,34881),(327529,20,590813240407298569,1,4,34945),(327553,20,243584619192311089,1,4,66722),(327557,20,509754194161188413,1,4,34849),(327583,20,482552655539861935,1,4,34881),(327619,20,167165516574874747,1,4,69666),(327647,20,83768043977258351,1,4,33857),(327667,20,270951985091742667,1,4,66690),(327689,20,233606245103982953,1,4,34849),(327707,20,393370550312387363,1,4,33857),(327737,20,203184531700484153,1,4,33857),(327739,20,488841096251642371,1,4,34913),(327757,20,77465544158020597,1,4,67618),(327779,20,663142707645606107,1,4,42017),(327799,20,273429850578344983,1,4,198691),(327809,20,399157494131436593,1,4,34849),(327823,20,33312161528496319,1,4,34913),(327827,20,259436347690660907,1,4,34849),(327829,20,686923054359047341,1,3,2177)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block4Good : pmScan2PackedBench311603Block4.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(327869,20,382112927099869445,1,4,35873),(327889,20,681714922291768801,1,3,2145),(327917,20,323778528323379797,1,4,33889),(327953,20,648262139215554977,1,3,2081),(327967,20,358169775020374063,1,4,67618),(327983,20,678690446435026463,1,3,1061),(328037,20,485275110583010141,1,4,33857),(328067,20,57797277217993403,1,4,33857),(328093,20,20146493111183653,1,4,66628),(328103,20,146311704060145127,1,4,33889),(328109,20,42067376935072661,1,4,99362),(328127,20,397964213624610191,1,4,34849),(328129,20,389639901388070641,1,4,165922),(328177,20,396529270949285569,1,4,68642),(328213,20,377249347513167661,1,4,66626),(328243,20,128021425846802827,1,4,100386),(328249,20,663610642691278393,1,3,1092),(328277,19,347215524369342701,1,4,34849),(328283,19,252728350174874339,1,4,33921),(328303,19,485857153008588511,1,4,66626),(328327,19,422926995947133703,1,4,67618),(328333,19,552472436882271157,1,4,100386),(328373,19,645634116991002509,1,3,2081),(328379,19,322128955101988739,1,4,66594),(328397,19,282303296112173429,1,4,33857),(328429,19,519896209167347797,1,4,68642),(328439,19,688329624968901527,1,3,1058),(328513,19,282316082157786481,1,4,36929),(328519,19,63863540090734663,1,4,198691),(328543,19,505462624523438575,1,4,34881),(328579,19,365676111825888955,1,4,35905),(328589,19,30011232880831157,1,4,33857),(328619,19,418413856704054035,1,4,33857),(328633,19,542505962999334073,1,3,3107),(328639,19,443212142726313871,1,4,133154),(328667,19,215725833184229219,1,4,66594),(328687,19,669376831741782367,1,3,2082),(328753,19,562790882791020673,1,3,4161),(328787,19,488151446366891627,1,3,2081),(328789,19,401849062222829293,1,3,1091),(328813,19,424456111718209237,1,4,34913),(328829,19,104847715040458565,1,4,33857),(328837,19,126834795923745085,1,4,67619),(328849,19,480957341630631457,1,3,1090),(328883,19,502660890979469579,1,3,2081),(328897,19,149507077072620529,1,4,68642),(328919,19,491897558217764279,1,3,1058),(329009,19,535820012720043905,1,3,1060),(329027,19,196426006508983547,1,4,34849),(329053,19,500394553559359333,1,3,4131),(329059,19,233799518830651867,1,4,68642),(329083,19,39468367534571203,1,4,66627),(329089,19,196875598687516465,1,4,66627),(329123,19,404660568438531995,1,3,2081),(329143,19,119319505593559,1,4,34945),(329167,18,677474110161388927,1,3,1186),(329177,18,131869397753964185,1,4,66596),(329207,18,512396955790781591,1,3,1058),(329209,18,489547249632225913,1,3,2113),(329233,18,270534974247277729,1,4,66658),(329243,18,647786141293336355,1,3,2081),(329257,18,440970563120161609,1,3,4130),(329269,18,688648251361004557,1,3,5185),(329293,18,328458045930226165,1,4,99395),(329297,18,653160017860870241,1,3,2081),(329299,18,216135551704769131,1,4,624674),(329317,18,432212345299565149,1,3,3106),(329333,18,162857483766227405,1,4,33857),(329347,18,312126380640245179,1,4,68642),(329387,18,18783938869331987,1,4,66594),(329419,18,163610628440859379,1,4,67618),(329473,18,166621892962250161,1,4,35905),(329489,18,492970980418548641,1,3,2081),(329503,18,144369225226185775,1,4,100387),(329557,18,111664190520995821,1,4,100386),(329587,18,432962011586547787,1,3,2082),(329627,18,576064881354756515,1,3,1089),(329629,18,78462653708901157,1,4,35905),(329639,18,187139725935786983,1,4,34849),(329657,18,350370040884633785,1,3,2081),(329663,18,581246165254034831,1,3,1089),(329677,18,203568982318455925,1,4,67619),(329683,18,483630496558914283,1,3,1091),(329717,18,622118574375727181,1,3,2081),(329723,18,72805090250048579,1,4,66594),(329773,18,637694656497893653,1,3,1091),(329779,18,673139228599124875,1,3,1092),(329789,18,576668385217496453,1,3,1089),(329803,18,217434377339181427,1,4,99426),(329863,18,329753819257903879,1,3,1186),(329867,18,367509379115028275,1,3,2081),(329873,18,690459144725576225,1,3,2081),(329899,18,313334094884716051,1,3,2082),(329947,18,586799901537995875,1,3,2084),(329957,18,598956121106363357,1,3,1058),(329969,18,523870631841228737,1,3,3105),(329977,18,261897342157084537,1,3,2082),(329993,18,468530995673206889,1,3,1058),(329999,18,201357713744196671,1,3,1058),(330017,18,654031476019599761,1,3,1089),(330019,18,349706544895975963,1,3,2083),(330047,18,13050743677806095,1,4,66597),(330053,18,627633668645543549,1,3,1058),(330067,18,68358359506186603,1,4,34881),(330097,18,171168922895744833,1,3,2082),(330103,18,113224759360630039,1,4,34945),(330133,18,330199579520861101,1,3,3137),(330139,17,83552508438075811,1,4,132194),(330167,17,38648262820904663,1,4,34849),(330199,17,201563619284532919,1,4,67618),(330203,17,281632688446823267,1,3,1058),(330217,17,600196068162373513,1,3,2113),(330227,17,389479634076129227,1,3,1058),(330229,17,238979071785016909,1,3,2082),(330287,17,434512405282667807,1,3,2081),(330313,17,234360967587901225,1,4,99395),(330329,17,383450742262735385,1,3,3105),(330347,17,167952988668076115,1,4,66597),(330383,17,492887327299300031,1,3,1089),(330389,17,483325883539902125,1,3,1089),(330409,17,593400079148881609,1,3,2145),(330413,17,639425863350984341,1,3,1089),(330427,17,117177826757294467,1,3,2433),(330433,17,398889123021563377,1,3,2082),(330439,17,483863361857779399,1,3,1250),(330469,17,123190258048845277,1,4,68642),(330509,17,108259422350740277,1,4,66594),(330557,17,249561680506124933,1,3,1089),(330563,17,525106824707600123,1,3,1061),(330587,17,580799032003025891,1,3,2081),(330607,17,100591022450360287,1,4,66690),(330623,17,445555496159689679,1,3,1058),(330643,17,371660214446618923,1,3,3109),(330679,17,626951523515709655,1,3,1091),(330683,17,603337348927067267,1,3,2081),(330689,17,564662612256142577,1,3,1058),(330697,17,404936673970937257,1,3,2177),(330703,17,306925443661387135,1,3,2113),(330719,17,486350632593546095,1,3,1059),(330749,17,54127646546271173,1,3,1089),(330767,17,111917066961718079,1,4,66594),(330787,17,594782406552007963,1,3,2113),(330823,17,290682537166288711,1,3,1090),(330839,17,500309399951503415,1,3,3105),(330853,17,280704141383766109,1,3,2209),(330857,17,279159929448881417,1,3,1058),(330859,17,503846156696026195,1,3,1095),(330887,17,519968095554542855,1,3,2081),(330899,17,79431960896467499,1,3,2081),(330907,17,346305199965900451,1,3,2082),(330917,17,614700372430738973,1,3,1089),(330943,17,619689180652554895,1,3,2083),(330983,17,649975182499522727,1,3,1153),(330997,17,112606643594941261,1,3,2113),(331013,17,545092643219542205,1,3,1089),(331027,17,493296770518866859,1,3,1090),(331043,17,93323148828732443,1,3,1059),(331063,17,258090600484384087,1,3,1186),(331099,17,103762777009947619,1,3,2082),(331127,17,260129971048763159,1,3,1058)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block5Good : pmScan2PackedBench311603Block5.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(331147,17,398350155444832819,1,3,3137),(331153,17,367307041511654689,1,3,1122),(331159,17,619347445423505143,1,2,65),(331183,17,10854163780817311,1,3,1090),(331207,17,116482782663024583,1,3,1090),(331217,16,435316590842532065,1,3,2081),(331249,16,426633130379408065,1,3,3137),(331259,16,380839298272064579,1,3,1058),(331277,16,420150284252608565,1,3,1059),(331307,16,180214584216705683,1,3,1089),(331319,16,645824536565230679,1,3,2081),(331333,16,136442736734501245,1,3,2113),(331337,16,451029674611581737,1,3,1058),(331349,16,513022088731222253,1,3,1059),(331369,16,310135383615214345,1,3,3137),(331399,16,70020125270688007,1,4,35905),(331489,16,694295441503371217,1,2,34),(331519,16,437476834420042831,1,3,1122),(331523,16,60204482720972603,1,3,1059),(331537,16,318365349282904993,1,3,2082),(331543,16,138400945636587895,1,3,2113),(331547,16,8514724583608355,1,3,1089),(331553,16,553963100147495825,1,3,1059),(331579,16,249198132092289283,1,3,1091),(331589,16,244932218212466813,1,3,1089),(331603,16,6120036464928619,1,3,1346),(331609,16,346462374416792857,1,3,4161),(331613,16,20191147262935397,1,3,1153),(331663,16,178709654619362239,1,3,2082),(331693,16,166034854631714197,1,3,2177),(331697,16,505805674210956545,1,3,1089),(331739,16,569264888650837859,1,3,2081),(331753,16,585783163535270281,1,3,1090),(331769,16,175016006039406713,1,3,1062),(331777,16,235719564684178609,1,3,4130),(331819,16,422460384481197715,1,3,1091),(331883,16,166584898253391443,1,3,1089),(331889,16,206777981541685313,1,3,1089),(331897,16,274663826281324537,1,3,1122),(331907,16,130633181958242747,1,3,2081),(331909,16,592122253429351741,1,3,1122),(331937,16,81361536620014097,1,3,2081),(331943,16,555017396456754407,1,2,97),(331957,16,601395073595099533,1,2,65),(331967,16,353613848441118863,1,3,1058),(331973,16,367794964039427837,1,3,2081),(331999,16,200970768604510831,1,3,1122),(332009,16,257376087840583817,1,3,3105),(332069,16,385251588607476125,1,3,1089),(332099,16,122593221248841467,1,3,4129),(332117,16,502133837628814829,1,3,1089),(332147,16,342705974396285003,1,3,1058),(332159,16,197157352449260495,1,3,1089),(332183,16,498288673056268535,1,3,2081),(332203,16,222717616276846867,1,3,2145),(332219,16,292895657200843907,1,3,3105),(332273,16,303956713695522497,1,3,1121),(332287,16,566170149608602447,1,2,130),(332303,16,159400204458330431,1,3,1058),(332309,16,517356548043153197,1,2,34),(332317,16,234639786981032101,1,3,2082),(332393,16,253558093888222985,1,3,1089),(332399,16,136288517673204959,1,3,2081),(332447,15,372680701394085551,1,3,1089),(332467,15,670128804092700427,1,2,34),(332477,15,518675951726476037,1,3,1058),(332489,15,215827421217257129,1,3,1058),(332509,15,534815341419263461,1,3,1122),(332513,15,72307907769539537,1,3,1121),(332567,15,205191802819145591,1,3,1058),(332569,15,298481508092318041,1,3,2082),(332573,15,646902039120476069,1,2,33),(332617,15,83648435845113385,1,3,2083),(332623,15,120609130850886655,1,3,2083),(332687,15,655719698377383359,1,2,33),(332699,15,310526373453352355,1,3,7201),(332729,15,468896228878734521,1,3,2081),(332743,15,207212048381624263,1,3,4161),(332749,15,199098430477309045,1,3,3137),(332803,15,692775142930549819,1,2,194),(332873,15,142132894188969257,1,3,1058),(332887,15,123269813673335863,1,3,2082),(332903,15,240247066853649191,1,3,1058),(332933,15,455169831031333181,1,2,65),(332947,15,269632081651478059,1,3,3106),(332987,15,166040829253208963,1,3,2081),(332989,15,630409652586831109,1,2,98),(332993,15,53160325684640753,1,3,1089),(333023,15,619809585812200559,1,2,97),(333029,15,545643267844605917,1,2,34),(333049,15,286789388852681593,1,3,2113),(333097,15,110798453222427721,1,3,1090),(333107,15,316346668566223499,1,3,1058),(333139,15,478492736223949675,1,2,35),(333197,15,358462649102497973,1,3,1089),(333209,15,289325675985843929,1,3,2081),(333227,15,550770599773785875,1,2,65),(333233,15,423454151186517761,1,2,33),(333253,15,617276407286073853,1,2,65),(333269,15,135087789401076077,1,3,1058),(333283,15,636398450721109339,1,2,97),(333287,15,179944314448168871,1,3,2081),(333323,15,14088904231115699,1,3,2081),(333337,15,200624685526472281,1,3,2113),(333349,15,485370487960777885,1,2,65),(333367,15,166829673299066455,1,3,2113),(333419,15,172854370803557459,1,3,1121),(333427,15,363798064944286027,1,2,97),(333433,15,437645578382383609,1,2,129),(333449,15,257005215707761385,1,3,1059),(333457,15,362497824743492641,1,2,65),(333479,15,446979752414061287,1,2,33),(333493,15,400054249266516877,1,2,98),(333497,15,634743939691710905,1,2,37),(333503,15,621822101746056335,1,2,33),(333517,15,642633702661401973,1,2,65),(333533,15,86390390829650405,1,3,2081),(333539,15,23537425377310811,1,3,1058),(333563,15,10055985257460035,1,3,1089),(333589,15,251616126807619117,1,3,3106),(333623,15,416417700995051351,1,2,65),(333647,15,384995825875689983,1,2,34),(333673,15,67973270527939081,1,3,3137),(333679,15,246154171774991839,1,3,2177),(333713,15,386664489614650145,1,2,65),(333737,14,1224438147666377,1,3,2081),(333757,14,272067590578330117,1,3,1122),(333769,14,698037330993668521,1,2,34),(333779,14,543458080532984555,1,2,65),(333787,14,32439194815273315,1,3,2083),(333793,14,189406848225126097,1,3,1122),(333857,14,573378089765919377,1,2,161),(333923,14,462414035889774299,1,2,97),(333959,14,275867805544372487,1,3,1058),(333973,14,619377208857165997,1,2,34),(333989,14,81110641506353693,1,3,2081),(333997,14,671219333966615701,1,2,66),(334043,14,520383982438320227,1,2,97),(334049,14,52284640217806289,1,3,2081),(334057,14,49162636715860105,1,3,2113),(334093,14,635152223222174005,1,2,35),(334099,14,313681321732255147,1,3,3137),(334127,14,694046477807229983,1,2,65),(334133,14,471258581774109965,1,2,35),(334157,14,502978077663275765,1,2,35),(334177,14,32877793907703121,1,3,1090),(334183,14,562512014810512423,1,2,35),(334189,14,374035748580025813,1,2,68),(334199,14,430900820472930071,1,2,97),(334247,14,646347254788380647,1,2,34),(334289,14,703642238182630625,1,2,33),(334297,14,556281678133047961,1,2,34),(334319,14,348293617332009311,1,2,34),(334379,14,584172509941107347,1,2,33),(334387,14,151559125793795467,1,3,2082),(334393,14,232678566980351545,1,3,2113),(334403,14,120321311987388923,1,3,1059),(334423,14,440249805129954871,1,2,65),(334427,14,339159185271544547,1,2,129),(334429,14,75818348008375909,1,3,2082)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block6Good : pmScan2PackedBench311603Block6.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(334487,14,180456659563633655,1,3,1089),(334493,14,184470769671783461,1,3,5153),(334507,14,139022610021639187,1,3,1122),(334513,14,477228782047246849,1,2,34),(334547,14,421203488563794923,1,2,33),(334549,14,283554750580770925,1,3,3108),(334603,14,145053905014286515,1,3,2086),(334619,14,531545409928728611,1,2,34),(334637,14,212304928946279957,1,3,2081),(334667,14,336282803706172019,1,2,33),(334693,14,619204277844978013,1,2,65),(334717,14,354340542940241989,1,2,34),(334753,14,225564573896773393,1,3,3107),(334759,14,684443491255279591,1,2,34),(334787,14,649450078914163835,1,2,65),(334793,14,340847918756871593,1,2,33),(334843,14,456262215055580227,1,2,129),(334877,14,543777015844031141,1,2,33),(334889,14,274890321310614857,1,2,33),(334897,14,196310708545319041,1,2,34),(334963,14,335633366187259723,1,2,35),(334973,14,385157339133542213,1,2,65),(334987,14,701378306948002099,1,2,34),(335009,14,560566743470218769,1,2,33),(335029,14,259162103749420429,1,2,34),(335033,14,209842305137990585,1,2,33),(335047,14,695340589621093063,1,2,34),(335057,14,375827648967651809,1,2,33),(335089,14,429676247627674561,1,2,130),(335107,14,131100413318396731,1,3,2082),(335113,14,666812251446369385,1,2,69),(335117,14,321059876147112245,1,2,65),(335123,14,274259930224346027,1,2,34),(335149,14,174873360194348053,1,2,36),(335173,14,101280197131518589,1,3,2177),(335207,14,556013845063811111,1,2,34),(335213,14,286760783888401877,1,2,33),(335249,13,349758582185375009,1,2,34),(335299,13,111568286400546427,1,3,4161),(335323,13,19889143563227491,1,3,4161),(335347,13,440761277041817035,1,2,67),(335383,13,538660028690154103,1,2,67),(335417,13,649599062822922809,1,2,34),(335429,13,60687252120685949,1,3,1058),(335449,13,531509103050755609,1,2,34),(335453,13,299935312553737829,1,2,33),(335459,13,461437571813915867,1,2,65),(335473,13,425936588595751489,1,2,98),(335477,13,191483266390598093,1,3,2081),(335507,13,476275141022503979,1,2,34),(335519,13,646151863142931119,1,2,97),(335527,13,689037368065732327,1,2,34),(335557,13,139638669753314557,1,3,2082),(335579,13,31692607406064227,1,3,1058),(335633,13,243854808073612193,1,2,65),(335653,13,547800219934348189,1,2,98),(335663,13,152285066710034975,1,3,1059),(335669,13,339349471793582861,1,2,129),(335689,13,98912096563526185,1,3,3112),(335719,13,287919107609049127,1,2,65),(335729,13,77833244995426625,1,3,1089),(335743,13,147633955921746895,1,3,2083),(335747,13,587580623951414459,1,2,34),(335807,13,334799190921256847,1,2,129),(335809,13,85136237933224177,1,3,3106),(335843,13,595338857761309019,1,2,33),(335857,13,537980704087277761,1,2,66),(335879,13,232786979540949383,1,2,36),(335893,13,599540392921166125,1,2,35),(335897,13,314153333850442841,1,2,33),(335953,13,301290895400461921,1,2,65),(335957,13,391355435278891757,1,2,34),(335999,13,245040450927899855,1,2,33),(336059,13,383291048344030595,1,2,33),(336079,13,367188314117151871,1,2,130),(336103,13,680148509319775399,1,2,97),(336143,13,556302019679085119,1,2,33),(336157,13,489696560462764453,1,2,65),(336163,13,541525821751960603,1,2,65),(336199,13,217243351853734471,1,2,97),(336223,13,463808912110843375,1,2,65),(336227,13,376266284183539163,1,2,65),(336247,13,298562101471957783,1,2,66),(336263,13,479126929256246279,1,2,97),(336307,13,144516215147883019,1,2,34),(336317,13,427393916706554885,1,2,65),(336353,13,536216032613735633,1,2,65),(336373,13,333021113511617101,1,2,65),(336397,13,191321454141734965,1,2,39),(336403,13,398471793389802667,1,2,130),(336419,13,607631372858412827,1,2,65),(336437,13,605785799760332813,1,2,34),(336499,13,94911488590691659,1,2,34),(336503,13,88124650649464343,1,2,35),(336527,13,363055604316274367,1,2,34),(336529,13,613452293503467553,1,2,68),(336563,13,154875394019307275,1,2,33),(336577,13,483053711723580913,1,2,34),(336587,13,493962171422813939,1,2,65),(336593,13,298323316797078497,1,2,33),(336599,13,509939408395399607,1,2,33),(336613,13,341617200273959389,1,2,34),(336643,13,322237234291399483,1,2,37),(336649,13,161906741105798761,1,2,129),(336653,13,50879587630719797,1,2,34),(336667,13,123390015174637603,1,2,66),(336683,13,522628670442951059,1,2,97),(336689,13,524253252379801985,1,2,33),(336703,13,26975194831046671,1,2,66),(336727,13,261850358669186359,1,2,34),(336767,13,361616802442741199,1,2,34),(336769,13,657314877775051057,1,2,65),(336773,13,186154460132738621,1,2,65),(336793,13,523579414106388697,1,2,193),(336803,13,103343103860389787,1,2,34),(336823,13,328046334340582615,1,2,65),(336829,13,601293959592674821,1,2,34),(336857,13,495064270967619737,1,2,34),(336863,13,578450596791040367,1,2,34),(336887,13,680911594252752023,1,1,1),(336899,13,442260421045475387,1,2,65),(336929,12,399223095096544913,1,2,35),(336977,12,223988845875655265,1,2,36),(336983,12,12093779283954743,1,3,1089),(336989,12,652906783288031333,1,2,65),(337013,12,471558400134573005,1,2,35),(337039,12,500409330959701183,1,2,65),(337049,12,672433074314043353,1,2,65),(337069,12,349865179345522837,1,2,66),(337097,12,621681046572442793,1,2,33),(337153,12,222633065783865265,1,2,36),(337189,12,584190000232829341,1,2,98),(337213,12,413489254772794501,1,2,65),(337217,12,576719342783239025,1,2,33),(337223,12,52296583729215047,1,2,34),(337277,12,425940851704477253,1,2,34),(337279,12,678002889624264655,1,2,65),(337283,12,67692682778678459,1,2,34),(337313,12,216726963248055569,1,2,97),(337327,12,296369453381173663,1,2,66),(337339,12,136325028157307011,1,2,193),(337343,12,251970302893520783,1,2,65),(337349,12,272836176903272957,1,2,65),(337369,12,294194458275274393,1,2,35),(337397,12,17345195569006157,1,3,1058),(337427,12,361772154146300075,1,2,65),(337453,12,111944634075603733,1,2,35),(337487,12,352894038879574271,1,2,65),(337489,12,24937874707181665,1,2,67),(337517,12,420317837225449685,1,2,65),(337529,12,207806278963708409,1,2,34),(337537,12,684539381913183793,1,2,34),(337543,12,24284178440685319,1,3,2241),(337607,12,316157067890170055,1,2,33),(337609,12,347197455498072745,1,2,65),(337627,12,48600711563244643,1,2,65),(337633,12,348822753414088657,1,2,97),(337669,12,602383114600043197,1,2,66),(337697,12,522394601603971985,1,2,65),(337759,12,561475652447737327,1,2,65)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block7Good : pmScan2PackedBench311603Block7.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(337817,12,466559614077408473,1,2,65),(337837,12,172843230257714581,1,2,34),(337853,12,628713445717817861,1,2,33),(337859,12,705393574991326331,1,1,2),(337867,12,631814951677580275,1,1,3),(337873,12,56233817915909857,1,2,129),(337903,12,613244841505208671,1,2,34),(337907,12,614605307807372747,1,2,257),(337949,12,408021659854873253,1,2,33),(337957,12,697533610635680413,1,1,1),(337969,12,512413648164680833,1,2,67),(337973,12,429141586043931149,1,2,33),(337999,12,191897128023015679,1,2,97),(338027,12,103753123807279187,1,2,34),(338119,12,112405200891175111,1,2,34),(338137,12,149022131814314905,1,2,35),(338153,12,229465196080736393,1,2,65),(338159,12,83541839339768927,1,2,34),(338167,12,272479906921154455,1,2,65),(338183,12,414543431584816775,1,2,65),(338197,12,587419102444641325,1,1,3),(338203,12,279239063436494371,1,2,65),(338207,12,18791484264907823,1,2,34),(338237,12,710564300745794693,1,1,1),(338263,12,458197750941286711,1,2,34),(338267,12,111973761477836771,1,2,65),(338279,12,447841224051458087,1,2,33),(338287,12,533660736980650975,1,1,1),(338293,12,537935234824745677,1,2,130),(338309,12,129504804352611389,1,2,33),(338323,12,683911844734355755,1,1,1),(338347,12,541981458998703379,1,1,2),(338369,12,173247956972451569,1,2,33),(338383,12,708684590087016319,1,1,2),(338389,12,515289532802122093,1,2,65),(338407,12,80525737132819879,1,2,65),(338413,12,543906115337710933,1,2,35),(338449,12,643637533138215073,1,1,1),(338473,12,192242131716407113,1,2,35),(338497,12,183404250926816881,1,2,34),(338543,12,71217925984857311,1,2,65),(338567,12,661822007492280071,1,1,1),(338573,12,398067203414509493,1,2,35),(338579,12,680003479915734059,1,1,1),(338609,12,10258048323590657,1,2,34),(338659,12,600130147593916507,1,1,2),(338669,12,391317357171647573,1,2,65),(338683,12,505525007738479939,1,2,130),(338687,12,398805510013285967,1,2,33),(338707,12,204962344973800363,1,2,65),(338747,12,588844179594176771,1,1,2),(338753,12,699376747086409073,1,1,1),(338777,12,343913241525117209,1,2,34),(338803,12,204622107974308939,1,2,258),(338839,12,644621360037032695,1,1,6),(338867,11,647032748895195659,1,1,1),(338893,11,380503898124842101,1,2,66),(338909,11,5645483576526053,1,2,35),(338959,11,516869595161291071,1,2,130),(338993,11,136940803145904257,1,2,193),(338999,11,129087435327586391,1,2,161),(339023,11,29097312385166591,1,2,33),(339049,11,66240933309994249,1,2,98),(339103,11,702203413576681135,1,1,5),(339107,11,358300794551219867,1,2,97),(339127,11,266804845444850647,1,2,34),(339139,11,209114800697166715,1,2,35),(339173,11,486873450126260189,1,2,33),(339187,11,271627305514522315,1,2,65),(339223,11,465245486761646455,1,2,68),(339239,11,67069683700636775,1,2,65),(339247,11,439200753664280095,1,2,67),(339257,11,402430789875858233,1,2,33),(339289,11,617718339771332377,1,1,2),(339307,11,410184567678570835,1,2,67),(339323,11,54621233918694083,1,2,33),(339373,11,564662494203217813,1,1,3),(339413,11,484475074232930669,1,2,97),(339433,11,359825583256746889,1,2,129),(339467,11,712036649355744179,1,1,1),(339517,11,168954231259607941,1,2,34),(339527,11,30220843725590855,1,2,65),(339539,11,27926172976668779,1,2,34),(339583,11,498833074004033743,1,2,67),(339589,11,165030755292482365,1,2,69),(339617,11,587572406514060305,1,1,1),(339637,11,477109167263467405,1,1,5),(339649,11,431014267574239729,1,2,34),(339653,11,590603939636860157,1,1,1),(339659,11,533415523813489907,1,2,65),(339673,11,48223229712338329,1,2,98),(339679,11,465706296087691375,1,2,65),(339707,11,671476397762863427,1,1,1),(339727,11,335715768943337023,1,2,34),(339749,11,635923409244729245,1,1,1),(339769,11,189504506263572793,1,2,65),(339799,11,516892158409171255,1,2,36),(339817,11,213234200172800521,1,2,66),(339827,11,411972776079916619,1,2,65),(339839,11,205042540645728719,1,2,97),(339863,11,475981149739213559,1,2,34),(339887,11,153581094526411679,1,2,65),(339943,11,300660592950034855,1,2,35),(339959,11,595747102114963607,1,1,1),(340007,11,430089953498531687,1,2,34),(340027,11,415876522791102979,1,1,2),(340037,11,669431602412050301,1,1,1),(340049,11,486853055882630753,1,1,1),(340057,11,277256783783193625,1,2,67),(340063,11,199931267154061039,1,2,34),(340073,11,682417756346036489,1,1,1),(340079,11,591681788471220959,1,1,1),(340127,11,325914516035189423,1,2,34),(340129,11,183331829356603921,1,2,34),(340169,11,563899748177957033,1,1,3),(340183,11,612805000220125111,1,1,2),(340237,11,294727894395339061,1,2,34),(340267,11,51802181059355539,1,2,65),(340283,11,443428184015563523,1,2,33),(340297,11,119076944487299113,1,2,34),(340337,11,102819713791805249,1,2,33),(340339,11,262422928517246539,1,2,34),(340387,11,224149877429752219,1,2,65),(340393,11,16134229758261193,1,2,65),(340409,11,599664230181508793,1,1,1),(340429,11,456960212690730613,1,1,1),(340447,11,222825432241995631,1,2,65),(340477,11,149215110061026757,1,2,129),(340519,11,108101598741698407,1,2,66),(340559,11,94232841028031231,1,2,129),(340573,11,64862328186609253,1,2,65),(340577,11,159056435962188881,1,2,33),(340583,11,606125681691829031,1,1,1),(340619,11,675307797687369011,1,1,1),(340633,11,214760473495015897,1,2,34),(340643,11,162481073933351579,1,2,33),(340657,11,575262775889527297,1,1,2),(340687,11,446953282618848895,1,1,1),(340693,11,337624406706045037,1,2,129),(340709,11,660324179478389213,1,1,1),(340723,11,386743889710759627,1,1,2),(340757,11,507353857235334701,1,1,1),(340777,11,105783784350082633,1,2,66),(340787,11,546951288784554635,1,1,1),(340793,11,522732799037578553,1,1,1),(340819,11,224144494267926379,1,2,129),(340849,11,659251279271437633,1,1,1),(340877,11,409016061131630261,1,1,2),(340889,11,41864293484959961,1,2,34),(340897,11,455565411926316817,1,1,2),(340903,11,477540577636559335,1,1,3),(340909,11,279876111624445333,1,2,35),(340913,11,624597825273864449,1,1,1),(340927,11,534508625631803791,1,1,2),(340933,11,297751797927027709,1,1,2),(340937,11,109444599053989289,1,2,33),(340939,11,523412325810498547,1,1,2),(340979,11,111385701971292107,1,2,33),(341017,11,316343031064862809,1,1,2),(341057,11,2992895018579057,1,2,34)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block8Good : pmScan2PackedBench311603Block8.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(341059,11,654174857853327355,1,1,12),(341063,11,157165201078219079,1,2,33),(341087,11,462235760872595183,1,1,2),(341123,10,72106236310681019,1,2,33),(341179,10,219466477243379587,1,2,65),(341203,10,423365440791877099,1,1,2),(341219,10,585286785735264347,1,1,1),(341227,10,478513988695277011,1,1,2),(341233,10,663868679777139649,1,1,2),(341269,10,682279896772609069,1,1,2),(341273,10,251966563741996889,1,2,34),(341287,10,495162976317557863,1,1,2),(341303,10,221652338166240599,1,2,33),(341323,10,582447303476943475,1,1,4),(341333,10,453625024724706797,1,1,2),(341339,10,481609072792021475,1,1,4),(341347,10,625392058404543451,1,1,2),(341357,10,363615005250335189,1,2,34),(341423,10,429343048530811295,1,2,65),(341443,10,43701562967448187,1,2,34),(341459,10,524103917571944171,1,1,1),(341477,10,561725173709631197,1,1,1),(341507,10,543007497605594171,1,1,2),(341543,10,478461436801226087,1,1,2),(341557,10,471738409878343693,1,1,2),(341569,10,539334569602388593,1,1,3),(341597,10,418248835757308517,1,1,1),(341603,10,610244440721167067,1,1,1),(341617,10,320602649622798913,1,2,66),(341623,10,399018015759225367,1,1,2),(341647,10,671575680338286271,1,1,1),(341687,10,558123388469742551,1,1,1),(341729,10,470187654169139153,1,1,1),(341743,10,516858867236495455,1,1,1),(341749,10,412133558121994573,1,2,65),(341773,10,690179736209614645,1,1,3),(341777,10,274341509205750689,1,2,65),(341813,10,184614271974680333,1,2,65),(341827,10,275544362335401211,1,2,66),(341863,10,154283688540720679,1,2,34),(341879,10,442478825006749463,1,1,1),(341927,10,199388556237995495,1,2,33),(341947,10,391831868465858179,1,1,1),(341953,10,36652357194565873,1,2,67),(341959,10,547675933819884487,1,1,2),(341963,10,263533799292607475,1,2,35),(341983,10,292688888942604655,1,2,37),(342037,10,104940643795252525,1,2,35),(342047,10,618851027047031087,1,1,2),(342059,10,306600829126968467,1,1,2),(342073,10,481080825493116985,1,1,3),(342107,10,475912699630195427,1,1,2),(342143,10,28848852804022991,1,2,34),(342179,10,229402948188341915,1,2,35),(342187,10,306144466126118419,1,1,2),(342197,10,566775172385419661,1,1,1),(342233,10,501770052685507481,1,1,2),(342239,10,391096243865240687,1,1,2),(342257,10,419742718160254913,1,1,1),(342283,10,141787323940226227,1,2,98),(342299,10,332900314378395683,1,1,3),(342319,10,697816308821408287,1,1,1),(342337,10,182545689771147121,1,2,34),(342347,10,233578691817585779,1,2,34),(342359,10,330300108814683959,1,2,33),(342373,10,674859309152500573,1,1,1),(342379,10,393893312681768275,1,1,3),(342389,10,121980866629511885,1,2,35),(342449,10,382953104832023297,1,1,1),(342467,10,372385929260633723,1,1,1),(342527,10,329713937802234191,1,2,65),(342569,10,365733909539956553,1,1,1),(342593,10,39077941239565937,1,2,33),(342599,10,312565182169997639,1,1,2),(342607,10,622431966760310527,1,1,1),(342647,10,484670637592725527,1,1,1),(342653,10,533846206428028229,1,1,2),(342659,10,499881253600819643,1,1,5),(342673,10,81757359830284321,1,2,34),(342697,10,640272304976221897,1,1,1),(342733,10,423469708823894389,1,1,1),(342757,10,160220497274989021,1,2,34),(342799,10,205234686314401855,1,2,35),(342803,10,503932255486824875,1,1,1),(342863,10,442420462188523007,1,1,2),(342869,10,465969831445217261,1,1,1),(342899,10,646173763206835787,1,1,1),(342929,10,344283847998928673,1,1,3),(342949,10,490682255580085021,1,1,2),(342989,10,367938999559605365,1,1,1),(343019,10,695563292646599891,1,1,1),(343037,10,29914876197590981,1,2,65),(343073,10,345607799676155537,1,1,1),(343087,10,272145633938862367,1,1,1),(343153,10,303234296803269697,1,1,1),(343163,10,677030062598192579,1,1,1),(343177,10,276690412699520233,1,1,1),(343193,10,695693086223341529,1,1,1),(343199,10,261411751532062895,1,1,3),(343219,10,13661785655654155,1,2,65),(343237,10,496628218771054333,1,1,2),(343243,10,531604343801359603,1,1,1),(343289,10,656398204023225209,1,1,2),(343303,10,95130788096330887,1,2,98),(343307,10,236223403761048755,1,1,3),(343313,10,677394059393187233,1,1,1),(343327,10,279646518390236719,1,1,1),(343333,10,702442964220778909,1,1,2),(343373,10,675371589343612661,1,1,1),(343423,10,286369418241637327,1,1,1),(343433,10,574364236523963369,1,1,1),(343489,10,537777594915955441,1,1,2),(343517,10,413564465222080229,1,1,1),(343529,10,634664396078691209,1,1,2),(343543,10,198529516538643607,1,1,2),(343559,10,502237015082182535,1,1,1),(343579,10,116702364433515811,1,2,34),(343627,10,140770938372682099,1,2,66),(343639,10,416145660539023927,1,1,2),(343649,10,446157294695057489,1,1,1),(343667,10,722649460251922763,1,1,2),(343709,10,360363541984046117,1,1,1),(343727,10,675264055774283423,1,1,1),(343769,9,400617090440258969,1,1,2),(343787,9,586364675994186707,1,1,1),(343817,9,439474565604846185,1,1,1),(343823,9,612827044938352703,1,1,1),(343829,9,697901059535770157,1,1,1),(343913,9,578947596933569033,1,1,1),(343933,9,18514346045802565,1,2,68),(343943,9,414753497633516039,1,1,2),(343963,9,131516982528346531,1,2,65),(343997,9,531890200492460549,1,1,1),(344017,9,607137282083192545,1,1,3),(344039,9,575120426919136679,1,1,2),(344053,9,79722969262868557,1,2,98),(344083,9,519674472473067691,1,1,1),(344117,9,384687881621443085,1,1,1),(344153,9,645121274316098585,1,1,1),(344167,9,547269782536716583,1,1,1),(344173,9,414394975213221589,1,1,2),(344189,9,470506833316484933,1,1,1),(344207,9,37529908384143551,1,2,34),(344209,9,160115926761316897,1,2,65),(344213,9,507366096081128621,1,1,2),(344237,9,292270538310706325,1,1,1),(344243,9,297562536097547531,1,1,2),(344257,9,342772042615754737,1,1,1),(344263,9,217186163629900999,1,2,129),(344269,9,218612877292156789,1,1,2),(344273,9,318778765594676705,1,1,1),(344293,9,253490484525570013,1,1,3),(344327,9,367191262538739335,1,1,3),(344347,9,154566946421307427,1,2,34),(344353,9,402419241995755921,1,1,1),(344363,9,222616773747171731,1,2,65),(344417,9,499792229483730257,1,1,1),(344423,9,227861609715319847,1,1,2),(344453,9,191986121729284157,1,2,97),(344479,9,657646948668221359,1,1,1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block9Good : pmScan2PackedBench311603Block9.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(344483,9,697769929862027675,1,1,1),(344497,9,69002825291268865,1,2,35),(344543,9,280020575897923439,1,1,1),(344567,9,265368613079606423,1,1,1),(344587,9,175429799011384243,1,2,66),(344599,9,207621359984659063,1,1,5),(344629,9,322749453440366605,1,1,1),(344683,9,596644844783717971,1,1,1),(344719,9,414701925593993407,1,1,2),(344749,9,419843974860844693,1,1,3),(344753,9,579812332066759169,1,1,1),(344759,9,165181295359522775,1,2,35),(344797,9,382164993435389413,1,1,1),(344819,9,453787880110746827,1,1,1),(344843,9,396757488346859699,1,1,2),(344857,9,5729397465082201,1,2,34),(344873,9,677853460896190025,1,1,1),(344887,9,498727794726092119,1,1,2),(344893,9,725286132253159045,1,1,4),(344909,9,661496112810909941,1,1,1),(344917,9,107021246940268525,1,2,35),(344957,9,364285089785633861,1,1,2),(344959,9,340015563546578383,1,1,1),(344963,9,27878352592482491,1,2,34),(344969,9,311302659349050857,1,1,1),(344987,9,52441468439177123,1,2,65),(345019,9,399169387323545731,1,1,2),(345047,9,434140243573981367,1,1,2),(345067,9,246266370173694163,1,1,2),(345089,9,145077309847126193,1,2,33),(345109,9,539133574766721325,1,1,1),(345133,9,724424195904006421,1,1,1),(345139,9,43980251000009611,1,2,34),(345193,9,45699799547870473,1,2,67),(345229,9,386913351127436725,1,1,8),(345259,9,94782149908641811,1,2,161),(345263,9,458832536642485919,1,1,2),(345307,9,167753414083969123,1,1,2),(345329,9,132821092997872577,1,1,1),(345379,9,87234834837119515,1,2,65),(345413,9,118712018964420221,1,2,65),(345463,9,403148810034291991,1,1,2),(345473,9,171096674477373233,1,1,1),(345487,9,300502250470849471,1,1,1),(345517,9,306893246190431125,1,1,3),(345533,9,511262268804105221,1,1,2),(345547,9,107170533073140211,1,1,2),(345599,9,127635016139870543,1,1,1),(345607,9,24113410964444551,1,2,34),(345637,9,46394523798890653,1,1,2),(345643,9,556293512233865875,1,1,3),(345659,9,642759430401147395,1,1,8),(345673,9,223689720923200297,1,1,2),(345679,9,576131390067211519,1,1,1),(345707,9,445319380914667091,1,1,2),(345727,9,148419938842605775,1,1,4),(345733,9,465659572464519997,1,1,2),(345739,9,289222222047963955,1,1,5),(345749,9,6309006223615661,1,2,97),(345757,9,121624142151220261,1,1,2),(345769,9,304865490299857609,1,1,1),(345817,9,215226950772802969,1,1,1),(345823,9,96425392289089135,1,1,1),(345853,9,387004076721560773,1,1,5),(345869,9,404117817454805813,1,1,1),(345887,9,650464777736213039,1,1,1),(345889,9,136952529082276753,1,1,4),(345907,9,120551992369645195,1,1,1),(345923,9,522206769682607867,1,1,1),(345937,9,502689104086392673,1,1,2),(345953,9,483704738520624977,1,1,2),(345979,9,489989179435385539,1,1,2),(346013,9,170188195242367781,1,1,1),(346043,9,622032923337191555,1,1,1),(346079,9,489672417412782959,1,1,1),(346097,9,393030515390519489,1,1,1),(346117,9,215038881147510205,1,1,1),(346133,9,140477631015236909,1,1,1),(346139,9,14052476941450019,1,2,34),(346147,9,127466147012014363,1,1,2),(346169,9,538550763577094201,1,1,2),(346187,9,360936570352328051,1,1,2),(346217,9,721847990099912969,1,1,1),(346223,9,116703533802130655,1,1,1),(346259,9,700245046617197099,1,1,2),(346303,9,699481028339356303,1,0,0),(346309,9,441669071192213245,1,1,1),(346337,9,24241145745106385,1,1,4),(346349,9,13594281230305877,1,1,1),(346369,9,544201162747464625,1,1,3),(346373,9,636725232213364925,1,1,1),(346393,9,120658574447545177,1,1,2),(346397,9,139533863031630245,1,1,3),(346399,9,705505718574175279,1,1,2),(346429,9,160778030646282373,1,1,3),(346433,9,427374284702740337,1,1,2),(346439,9,179875911411769415,1,1,1),(346447,9,411688387403932159,1,1,2),(346453,9,535924273252909549,1,1,2),(346547,9,343761788140571147,1,1,1),(346553,9,58861222004412089,1,1,1),(346559,9,437230430426553743,1,1,5),(346589,9,639969225986684645,1,1,1),(346607,9,305584772812582751,1,1,1),(346639,9,178051954539205951,1,1,1),(346649,9,232044990516798041,1,1,2),(346657,9,258682439735789713,1,1,2),(346667,9,133186578831600275,1,1,3),(346699,9,181109343309936499,1,1,2),(346763,9,291578565277511987,1,1,2),(346793,9,714019912268332745,1,1,1),(346849,9,47884413294412753,1,1,3),(346867,9,203375279965594315,1,1,3),(346873,9,166918974097864057,1,1,2),(346877,9,343999951559405765,1,1,1),(346903,8,429600573041381239,1,1,1),(346933,8,386609933068760845,1,1,3),(346939,8,494403072869737219,1,1,2),(346943,8,357047304125378063,1,1,4),(347003,8,393195863291087555,1,1,1),(347057,8,206875207770618113,1,1,1),(347059,8,514409389597947403,1,1,1),(347063,8,537916794917588183,1,1,1),(347069,8,650975208838986245,1,1,3),(347099,8,90200648188428131,1,2,34),(347129,8,81037056189973625,1,1,1),(347143,8,55405498366226311,1,1,1),(347167,8,586988441647311151,1,1,1),(347177,8,32298730045148489,1,2,65),(347183,8,285786753651436319,1,1,1),(347197,8,623158717854516613,1,1,2),(347227,8,119828537108166883,1,1,2),(347233,8,7294622981470801,1,2,66),(347239,8,468936147839564071,1,1,2),(347287,8,295014226267368439,1,1,2),(347297,8,727531553508994577,1,1,1),(347317,8,293230693207806349,1,1,1),(347329,8,58943729428071409,1,2,34),(347359,8,275859801016600687,1,1,2),(347437,8,367412748742620181,1,1,1),(347443,8,37801019008337035,1,1,3),(347489,8,334534026279774545,1,1,1),(347513,8,645422206464781049,1,1,1),(347519,8,70922042178448847,1,1,1),(347533,8,492847432592508085,1,1,3),(347539,8,207447169767982891,1,1,2),(347563,8,435731663771212051,1,1,2),(347587,8,524840577427465339,1,1,1),(347609,8,610613675644315289,1,1,1),(347629,8,373176813416699221,1,1,2),(347707,8,671815749295338499,1,1,1),(347717,8,404633384565875069,1,1,1),(347729,8,471435094491326561,1,1,1),(347759,8,576207992790908639,1,1,2),(347773,8,385205096345183557,1,1,1),(347779,8,682620356920026043,1,1,1),(347813,8,385927474446652445,1,1,1),(347849,8,335932631491728041,1,1,2),(347899,8,523878640760370499,1,1,2),(347933,8,660904357051096997,1,1,1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block10Good : pmScan2PackedBench311603Block10.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(347959,8,172690690881388375,1,1,3),(347969,8,47428952958962033,1,1,1),(347983,8,691981624235052031,1,1,1),(347987,8,462627172271318891,1,1,1),(347989,8,402541503661067245,1,1,1),(347993,8,449471042384741657,1,1,1),(348017,8,92752132479273281,1,1,1),(348043,8,247087447304960563,1,1,5),(348053,8,588592208878933421,1,1,1),(348077,8,266010551207905685,1,1,1),(348149,8,622828027731345485,1,1,1),(348163,8,512647435216388155,1,1,3),(348217,8,184084390452035641,1,1,2),(348239,8,555990180557717759,1,1,2),(348247,8,207079729936837687,1,1,2),(348253,8,480763236544965733,1,1,5),(348259,8,412104550140396763,1,1,3),(348269,8,151136216226402005,1,1,5),(348287,8,2196445381792463,1,2,34),(348323,8,11362061000535707,1,1,1),(348353,8,117582136367857649,1,1,1),(348367,8,54847368619925119,1,1,2),(348389,8,639468040066164701,1,1,1),(348407,8,315671097128271767,1,1,2),(348437,8,313321583624096813,1,1,1),(348443,8,533636841334966307,1,1,1),(348457,8,378233264854155337,1,1,2),(348463,8,472230492741265951,1,1,2),(348487,8,64468475406864967,1,1,2),(348527,8,232699315278960095,1,1,4),(348547,8,369438753104713915,1,1,1),(348553,8,480136118454048745,1,1,3),(348563,8,114233648024990507,1,1,1),(348583,8,124224634153941991,1,1,2),(348617,8,731536160058951593,1,0,0),(348637,8,402913353922982629,1,1,2),(348709,8,541228847317367965,1,1,3),(348739,8,514208569592908795,1,1,1),(348757,8,593114339606505709,1,1,2),(348779,8,427045824216675923,1,1,3),(348827,8,425822497664827043,1,1,1),(348833,8,398886904060790801,1,1,2),(348883,8,43231933419868651,1,1,2),(348889,8,565202741732585881,1,1,1),(348917,8,395093986641763661,1,1,2),(348919,8,280600987795862935,1,1,1),(348949,8,412089859874275885,1,1,1),(348989,8,263979114747432581,1,1,2),(349039,8,244466473584868831,1,1,2),(349043,8,666741003491700299,1,1,2),(349079,8,405521593764568823,1,1,1),(349093,8,230520216489618205,1,1,3),(349099,8,228192864594007315,1,1,4),(349109,8,167882220571469453,1,1,5),(349177,8,710788922349339769,1,0,0),(349183,8,133798170387682639,1,1,1),(349187,8,366318827357973563,1,1,2),(349199,8,573090635713151807,1,1,1),(349303,8,451324118007160855,1,1,4),(349313,8,227693152295655473,1,1,1),(349337,8,703377588716177369,1,0,0),(349369,8,395357133359281081,1,1,2),(349373,8,131345362335377669,1,1,1),(349379,8,286183986196945787,1,1,2),(349387,8,36592520435092723,1,1,2),(349397,8,53360049321249389,1,1,2),(349403,8,659685057443411555,1,0,0),(349409,8,261643556509669841,1,1,1),(349423,8,544997602641480799,1,1,1),(349477,8,288933545308679581,1,1,1),(349493,8,712198919114960141,1,0,0),(349499,8,317029161243286787,1,1,1),(349507,8,641694392373845755,1,1,3),(349519,8,234382614205501951,1,1,2),(349529,8,519639870382788377,1,1,1),(349579,8,412614720774008371,1,1,2),(349589,8,331243331781750701,1,1,1),(349603,8,229874762987925403,1,1,3),(349663,8,737561965815862639,1,0,0),(349667,8,625971845014012763,1,0,0),(349697,8,87654707091459761,1,1,2),(349709,8,688291134914104373,1,0,0),(349717,8,204627308919126829,1,1,1),(349729,8,549674800285523089,1,1,2),(349753,8,274128407250502201,1,1,2),(349759,8,630904022144861455,1,0,0),(349787,8,701384677411621091,1,0,0),(349793,8,153693977763811409,1,1,1),(349813,8,327632163362450893,1,1,4),(349829,8,373975238443596605,1,1,3),(349837,8,621403949162503093,1,0,0),(349849,8,80506505322522073,1,1,4),(349907,8,322081926907006955,1,1,3),(349913,8,678492826492589465,1,0,0),(349919,8,224599314731039855,1,1,1),(349927,8,453830735062983847,1,1,1),(349933,8,286027607028679765,1,1,5),(349939,8,23351925667942603,1,1,1),(349949,8,442234835069982917,1,1,2),(349963,8,89573387661174451,1,1,2),(349967,8,126975612824416319,1,1,1),(350003,8,209830783179114635,1,1,1),(350033,8,200198153745649505,1,1,1),(350039,8,206219347637129015,1,1,1),(350087,8,688011758128431623,1,0,0),(350089,8,77028462915512809,1,1,2),(350093,8,210940569173434037,1,1,2),(350107,8,44935009005584803,1,1,2),(350137,8,674774912098531513,1,0,0),(350159,8,179499996774560639,1,1,1),(350179,8,131029707326474587,1,1,2),(350213,8,599240161629150653,1,0,0),(350219,8,427824782525292467,1,1,2),(350237,8,711270409943314085,1,0,0),(350249,8,107389608153520457,1,1,1),(350257,8,79155534059963521,1,1,2),(350293,8,621762133021989613,1,0,0),(350347,8,344615304869956915,1,1,3),(350377,8,562695701320880329,1,0,0),(350423,8,737720722621642679,1,0,0),(350429,8,163298401195870181,1,1,2),(350437,8,713634331677361117,1,0,0),(350443,8,270316331163122131,1,1,1),(350447,8,248964745104351839,1,1,2),(350453,8,528137811343593293,1,1,1),(350459,8,111692958737481539,1,1,1),(350503,8,548524075392350311,1,0,0),(350549,8,567270771868380653,1,0,0),(350563,8,9531708175766491,1,1,2),(350587,8,565640055950840515,1,0,0),(350593,8,627475283595240241,1,0,0),(350629,8,647574415938516253,1,0,0),(350657,8,310603873816184561,1,1,1),(350663,8,206209347266273735,1,1,1),(350677,8,99040664938865005,1,1,1),(350699,8,352468100559136979,1,1,2),(350719,8,70442852662576975,1,1,5),(350737,8,221134469321044129,1,1,1),(350747,8,359748501107215139,1,1,2),(350767,7,735391135991927071,1,0,0),(350783,7,325558937667784463,1,1,3),(350789,7,30752663523541373,1,1,1),(350803,7,520172111822910571,1,1,2),(350809,7,345348595009946137,1,1,2),(350843,7,211438991016433091,1,1,2),(350887,7,457568687412780775,1,1,4),(350899,7,112728536730778891,1,1,2),(350947,7,11000590638391387,1,1,2),(350963,7,738961126768275659,1,0,0),(350989,7,46905224628501301,1,1,1),(351047,7,694833093309884999,1,0,0),(351053,7,114909885648586997,1,1,2),(351059,7,529241943448356203,1,1,1),(351077,7,20262383499302237,1,1,2),(351097,7,336356519777152249,1,1,2),(351133,7,145063356911880997,1,1,2),(351157,7,147954017723276941,1,1,1),(351179,7,465901666761787379,1,1,1),(351217,7,245570348147979457,1,1,1),(351223,7,34007483642486935,1,1,1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block11Good : pmScan2PackedBench311603Block11.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(351229,7,127358119439929285,1,1,3),(351257,7,711710425903706201,1,0,0),(351259,7,643218855625105699,1,0,0),(351269,7,265935074786125469,1,1,1),(351287,7,165613889209991255,1,1,3),(351293,7,187373957179069829,1,1,1),(351343,7,676800435022920415,1,0,0),(351347,7,365684902799199563,1,1,1),(351383,7,111160428564901367,1,1,1),(351397,7,265111183051601437,1,1,1),(351413,7,13676155859562893,1,1,1),(351437,7,631913735173677941,1,0,0),(351469,7,561263405439939157,1,1,2),(351479,7,13200319129871255,1,1,1),(351497,7,355550700431651945,1,1,3),(351503,7,338037314990810687,1,1,2),(351517,7,630550686947749,1,1,2),(351529,7,614572425689982025,1,0,0),(351563,7,143195551847716979,1,1,2),(351587,7,580791128621111771,1,1,1),(351599,7,336529271597433311,1,1,1),(351643,7,547709675298319267,1,1,2),(351707,7,521324830029175139,1,1,1),(351727,7,738393708202604383,1,0,0),(351733,7,623428414575938125,1,0,0),(351749,7,454607170426386365,1,1,3),(351763,7,610441564218534571,1,1,1),(351773,7,496087904447587493,1,1,1),(351803,7,633767241380943875,1,1,1),(351829,7,316459910358513901,1,1,2),(351847,7,84824227580768551,1,1,2),(351859,7,628398050461719883,1,0,0),(351887,7,3502727146087103,1,1,1),(351913,7,158749657493615305,1,1,1),(351929,7,660698236483672505,1,0,0),(351959,7,727680226206507959,1,0,0),(352007,7,499813570182210695,1,1,3),(352043,7,282884663612556179,1,1,1),(352049,7,477798978580077953,1,1,1),(352057,7,171023759827808569,1,1,2),(352069,7,181739191804768381,1,1,1),(352097,7,407903274549884753,1,1,2),(352109,7,525480968008095701,1,1,2),(352123,7,335391513549913795,1,1,1),(352133,7,561906519722145341,1,1,2),(352193,7,9054957849567473,1,1,3),(352217,7,738366542595175577,1,0,0),(352229,7,192413169689671901,1,1,2),(352237,7,51200447024720725,1,1,3),(352249,7,250709464313450617,1,1,1),(352267,7,348216478342000051,1,1,2),(352273,7,570094971017177761,1,1,2),(352309,7,332576648655527437,1,1,2),(352327,7,262316604437709127,1,1,1),(352333,7,562390035002029045,1,0,0),(352349,7,30702549947578469,1,1,1),(352357,7,162971907155467357,1,1,1),(352369,7,65048207260682305,1,1,5),(352399,7,538749547746603199,1,0,0),(352403,7,535541986910402603,1,1,1),(352459,7,290713188883566835,1,1,6),(352483,7,206366292117908059,1,1,2),(352489,7,52831818452904073,1,1,1),(352523,7,147997560930925235,1,1,3),(352543,7,310428981803775535,1,1,1),(352579,7,589634463584951035,1,0,0),(352589,7,629624711011650293,1,0,0),(352607,7,583513082408369135,1,0,0),(352637,7,601259706415866437,1,0,0),(352739,7,686829253660494683,1,0,0),(352753,7,559573022714863297,1,0,0),(352757,7,154199060682398285,1,1,1),(352813,7,330742409938832149,1,1,1),(352817,7,7127293792524929,1,1,2),(352819,7,52988627478905227,1,1,2),(352837,7,616067021342316925,1,0,0),(352853,7,217037644441447661,1,1,2),(352867,7,477668921792277211,1,0,0),(352883,7,316429694838541643,1,1,1),(352909,7,228809349310452661,1,1,1),(352939,7,662808966101905939,1,0,0),(352949,7,683631918557475725,1,0,0),(352973,7,731677317627262325,1,0,0),(353047,7,699582467396311927,1,0,0),(353057,7,174267791211241361,1,1,1),(353069,7,102706586268666389,1,1,2),(353099,7,338190278131161203,1,1,4),(353117,7,102261466507415909,1,1,1),(353147,7,608188462505494211,1,0,0),(353149,7,24938394652082245,1,1,3),(353173,7,566522184834906541,1,0,0),(353237,7,124254244821622637,1,1,1),(353293,7,630505960318068277,1,0,0),(353317,7,88626191688602269,1,1,1),(353329,7,42333091885361281,1,1,2),(353359,7,431108204492225791,1,1,2),(353429,7,551032620144774317,1,0,0),(353443,7,641654004671836315,1,0,0),(353453,7,699084611891275925,1,0,0),(353489,7,638533747851200993,1,0,0),(353527,7,116443236627527575,1,1,1),(353567,7,544269555239978543,1,0,0),(353603,7,110193748399703291,1,1,1),(353629,7,530860353400528741,1,0,0),(353653,7,246574178873645773,1,1,1),(353657,7,550455394201381625,1,0,0),(353677,7,322074438715622581,1,1,2),(353687,7,214391548854910199,1,1,1),(353699,7,33737231286710171,1,1,1),(353737,7,523320608973681577,1,0,0),(353747,7,515445308257451243,1,0,0),(353777,7,563714536618945217,1,0,0),(353783,7,340844626575241367,1,1,1),(353797,7,734757205921215421,1,0,0),(353807,7,87933596566540607,1,1,2),(353813,7,377424135293816621,1,1,1),(353819,7,703656980712916259,1,0,0),(353833,7,678802522871882569,1,0,0),(353867,7,590314858736601971,1,0,0),(353897,7,450938414291598089,1,1,1),(353917,7,39642009847244101,1,1,2),(353929,7,278207026983770857,1,1,2),(353939,7,252263642228308523,1,1,1),(354007,7,218220281909419447,1,1,1),(354023,7,157292421178870439,1,1,2),(354037,7,23474303306442061,1,1,1),(354043,7,285623180095941955,1,1,3),(354073,7,233562110076876121,1,1,2),(354097,7,526774075752539521,1,0,0),(354139,7,544999161244369891,1,0,0),(354143,7,615228501444146159,1,0,0),(354149,7,367401491553581405,1,1,1),(354163,7,346162639045430347,1,1,2),(354169,7,576009309048383737,1,0,0),(354209,7,661794157093184273,1,0,0),(354247,7,453608743175328199,1,1,2),(354253,7,162594187032481909,1,1,2),(354259,7,624267345639753451,1,0,0),(354307,7,2621682151427131,1,1,2),(354317,7,346915611869228597,1,1,1),(354323,7,733131092100084395,1,0,0),(354329,7,259537881896893529,1,1,2),(354337,7,359692723777940113,1,1,2),(354353,7,425390154794685569,1,0,0),(354373,7,362169206028039037,1,1,2),(354377,7,585749465894727977,1,0,0),(354443,7,354225122591597363,1,1,3),(354463,7,263417019871541935,1,1,3),(354469,7,555749806127217181,1,0,0),(354479,7,176863791815624351,1,1,1),(354533,7,157310919971439581,1,1,2),(354539,7,137224729075034579,1,1,2),(354553,7,50646812374939513,1,1,3),(354587,7,575657934979892771,1,0,0),(354619,7,617140128937622275,1,0,0),(354643,7,170844117181415275,1,1,3),(354647,7,129484628388021047,1,1,1),(354667,7,397597901748161875,1,0,0),(354689,7,67044270041731889,1,1,1),(354703,7,714048278404976575,1,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block12Good : pmScan2PackedBench311603Block12.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(354727,7,73080625467350503,1,1,2),(354737,7,491030740125670145,1,0,0),(354743,7,724044763030703831,1,0,0),(354763,7,148053908001288691,1,1,2),(354779,7,741558112811456867,1,0,0),(354799,7,16272023963249503,1,1,3),(354829,7,373017771555402805,1,1,3),(354833,7,85023243940331681,1,1,1),(354839,7,96819835939513463,1,1,1),(354847,7,133647329376009007,1,1,2),(354869,7,31913738025336845,1,1,4),(354877,7,648006999734195077,1,0,0),(354883,7,150753511926027259,1,1,2),(354953,7,220470372813756137,1,1,1),(354973,7,476249257839888421,1,0,0),(354983,7,246824088028409063,1,1,1),(354997,7,515970099196918669,1,0,0),(355007,7,611500481892944015,1,0,0),(355009,7,638107742145938929,1,0,0),(355037,7,227871329136919013,1,1,2),(355039,7,226531177365385327,1,1,2),(355049,7,175954755469899401,1,1,2),(355057,7,623110616593987009,1,0,0),(355063,7,503166344416476055,1,0,0),(355073,7,565027736612129201,1,0,0),(355087,7,378686909123725375,1,0,0),(355093,7,237043001256305197,1,1,2),(355099,7,406473603233831971,1,0,0),(355109,7,431075610457158557,1,0,0),(355193,7,82431514329679097,1,1,1),(355297,7,486125370087936721,1,0,0),(355339,7,323847968181734323,1,1,3),(355343,7,402809576069036351,1,0,0),(355379,7,48429753363315083,1,1,4),(355417,7,307180104465057817,1,1,1),(355427,7,135546324679851227,1,1,2),(355457,7,237817869613760561,1,1,2),(355463,7,544514182041634055,1,0,0),(355483,7,170720552844366499,1,1,1),(355499,7,282229686302557715,1,1,3),(355507,7,574810998832854283,1,0,0),(355513,7,128820611451134905,1,1,3),(355519,7,284800308468750991,1,1,1),(355529,7,172520311555216553,1,1,3),(355549,7,427267446069640165,1,0,0),(355609,6,738799824715063129,1,0,0),(355633,6,508996047976116097,1,0,0),(355669,6,142292426920747501,1,1,2),(355679,6,380059679246244335,1,1,4),(355697,6,327986552009644865,1,1,4),(355717,6,66038892789531709,1,1,2),(355723,6,567685186863889459,1,0,0),(355753,6,137083438826476489,1,1,1),(355763,6,329289712562901515,1,1,3),(355777,6,347550587126002417,1,1,2),(355799,6,625233859773953207,1,0,0),(355819,6,518638310382240979,1,0,0),(355847,6,738354088792236935,1,0,0),(355913,6,63359402628760361,1,1,1),(355933,6,482830322020034149,1,1,2),(355939,6,525186968103944923,1,0,0),(355967,6,552328164343361231,1,0,0),(355969,6,649104843244052017,1,0,0),(356023,6,230807497940662231,1,1,2),(356039,6,5790322862743751,1,1,1),(356093,6,466962193980020933,1,1,1),(356113,6,620280678816660385,1,0,0),(356123,6,2659613812495907,1,1,2),(356129,6,147248586606900113,1,1,4),(356137,6,505377746105700937,1,0,0),(356143,6,114228744946070047,1,1,2),(356173,6,47099785133969653,1,1,6),(356197,6,698746480161472861,1,0,0),(356219,6,668175812243724995,1,0,0),(356243,6,643869310418201387,1,0,0),(356263,6,500944091474989543,1,0,0),(356299,6,549157962064772083,1,0,0),(356327,6,399472781549696423,1,1,2),(356333,6,35775815477556053,1,1,1),(356387,6,118276321924294427,1,1,1),(356443,6,469787205643162339,1,0,0),(356449,6,714906321266300497,1,0,0),(356453,6,278610166367264861,1,1,2),(356467,6,14789800552283467,1,1,2),(356479,6,681404589746779855,1,0,0),(356509,6,575405979966494245,1,0,0),(356549,6,712197239407220477,1,0,0),(356563,6,85054361050071019,1,1,2),(356579,6,556516431376557659,1,0,0),(356647,6,152645827624043623,1,1,1),(356663,6,280244567485111127,1,1,2),(356737,6,376968755757976369,1,1,2),(356803,6,64555617000514171,1,1,2),(356869,6,154740616250989501,1,1,2),(356887,6,217881163194274423,1,1,1),(356893,6,630425458383883429,1,0,0),(356927,6,58473301815995663,1,1,1),(356929,6,365266007258306161,1,1,2),(356933,6,300865551960332669,1,1,1),(356947,6,233145529543970923,1,1,1),(356969,6,162852209660086025,1,1,1),(356989,6,340871503221657925,1,1,3),(356999,6,593668431053646599,1,0,0),(357047,6,57837386287284695,1,1,1),(357073,6,519631697234373601,1,0,0),(357079,6,681449674088724919,1,0,0),(357083,6,643078338147155555,1,0,0),(357103,6,561857370468896863,1,0,0),(357107,6,686623936897384139,1,0,0),(357109,6,577237893899828557,1,0,0),(357139,6,22334483582011819,1,1,2),(357179,6,54779169045379331,1,1,1),(357229,6,725168726599620565,1,0,0),(357263,6,51924553620391871,1,1,1),(357283,6,680454167471929243,1,0,0),(357293,6,161706896490288533,1,1,1),(357319,6,320279940819613639,1,1,1),(357349,6,258283114818609373,1,1,1),(357353,6,570930775509067145,1,0,0),(357359,6,346516534679564639,1,1,1),(357377,6,340901720380608689,1,0,0),(357389,6,232140701040920117,1,1,2),(357437,6,421086657134355845,1,0,0),(357473,6,201760747651166801,1,1,2),(357503,6,243567686729382095,1,1,1),(357509,6,16086011157000509,1,1,2),(357517,6,228179590960751029,1,1,1),(357559,6,600054709397437399,1,0,0),(357563,6,697304309066687363,1,0,0),(357583,6,132358968449078911,1,1,2),(357587,6,420333438710706155,1,0,0),(357593,6,280818357414918041,1,1,2),(357613,6,444487554576253525,1,0,0),(357619,6,686281676834837707,1,0,0),(357649,6,45788548173239713,1,1,3),(357653,6,444735621386018861,1,0,0),(357667,6,600128352627510811,1,0,0),(357677,6,208095119751188501,1,1,1),(357683,6,165109397192714891,1,1,1),(357689,6,743681944822115129,1,0,0),(357703,6,697953472346960455,1,0,0),(357727,6,537402647372904943,1,0,0),(357733,6,559339631161591645,1,0,0),(357737,6,749721096017970185,1,0,0),(357739,6,576061407370231123,1,0,0),(357767,6,628216083778152455,1,0,0),(357779,6,517924715646190379,1,0,0),(357787,6,99017216811212707,1,1,2),(357793,6,208126450000811281,1,1,1),(357809,6,569645782035537665,1,0,0),(357817,6,209908986341302969,1,1,2),(357823,6,142083865383769999,1,1,1),(357829,6,332846865005853181,1,0,0),(357839,6,343301758158619007,1,1,1),(357859,6,290694342677988187,1,1,2),(357913,6,284541378443959897,1,1,2),(357977,6,231718235210612249,1,1,1),(357983,6,383793150832057583,1,0,0),(357989,6,93609161563567709,1,1,1),(357997,6,463499778833164501,1,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block13Good : pmScan2PackedBench311603Block13.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(358069,6,255288677492240269,1,1,1),(358073,6,22102686315174329,1,1,1),(358103,6,420921510124692407,1,0,0),(358109,6,293226954406115813,1,1,1),(358153,6,434732252163043945,1,0,0),(358157,6,641010786770962229,1,0,0),(358159,6,239490492820698175,1,1,1),(358213,6,717465171816304765,1,0,0),(358223,6,719385511783646207,1,0,0),(358229,6,442019807952433133,1,0,0),(358243,6,703588128127185883,1,0,0),(358273,6,450654676811605297,1,0,0),(358277,6,647004482843427389,1,0,0),(358279,6,19648626843439111,1,1,2),(358297,6,608208840877016281,1,0,0),(358313,6,185298505573218761,1,1,2),(358327,6,278591161112786647,1,1,2),(358349,6,117484703302412405,1,1,3),(358417,6,369728985976873633,1,0,0),(358427,6,139066613693746979,1,1,1),(358447,6,42300425987957023,1,1,2),(358459,6,171670148577925123,1,1,7),(358483,6,1683413518409323,1,1,5),(358487,6,597250847817355319,1,0,0),(358573,6,751595801140582549,1,0,0),(358607,6,212873807605817471,1,1,2),(358613,6,663765026447090285,1,0,0),(358637,6,54847370192252501,1,1,1),(358669,6,506195009584203061,1,0,0),(358697,6,82340403043993673,1,1,1),(358703,6,385303126926115871,1,0,0),(358727,6,538198941313321031,1,0,0),(358733,6,747894553259266805,1,0,0),(358747,6,359788883077040611,1,0,0),(358769,6,16559461533110081,1,1,2),(358783,6,62715762090939343,1,1,3),(358829,6,237929600921012117,1,1,1),(358847,6,365190448331835791,1,0,0),(358859,6,488502843056990195,1,0,0),(358867,6,173336189646025963,1,1,2),(358879,6,745272428871822703,1,0,0),(358903,6,397410325873185943,1,0,0),(358907,6,325789759151549507,1,0,0),(358909,6,178830675560148421,1,1,1),(358973,6,692624313848956805,1,0,0),(358979,6,86328133682983931,1,1,2),(358987,6,73919858056084339,1,1,2),(358993,6,158673842107272289,1,1,2),(358999,6,59928753745910839,1,1,1),(359027,6,459993264489699659,1,0,0),(359063,6,287439328779868151,1,0,0),(359069,6,192731107351536677,1,1,1),(359137,6,664740874903360465,1,0,0),(359147,6,5697410653299155,1,1,1),(359153,6,423645115746125249,1,0,0),(359167,6,583756680245819983,1,0,0),(359207,6,444272813893779047,1,0,0),(359209,6,727352480331689545,1,0,0),(359243,6,195723450755978867,1,1,1),(359263,6,686439266955641839,1,0,0),(359267,6,563747864947087835,1,0,0),(359279,6,241864166843460575,1,1,1),(359299,6,729733768231733947,1,0,0),(359323,6,104200280011838371,1,1,2),(359327,6,518346385546237871,1,0,0),(359357,6,125870640568889861,1,1,1),(359377,6,717708670578508513,1,0,0),(359389,6,425711330543044837,1,0,0),(359407,6,448868208397234015,1,0,0),(359417,6,520579383373223033,1,0,0),(359449,6,450218025887608921,1,0,0),(359477,6,155526596293434893,1,1,2),(359483,6,201162512382907907,1,1,2),(359509,6,705937960189903597,1,0,0),(359539,6,348842912155607371,1,0,0),(359587,6,352271811935555227,1,0,0),(359599,6,389801719242694303,1,0,0),(359657,6,243023028955837577,1,1,1),(359663,6,655536368563040351,1,0,0),(359713,6,408248596164937105,1,0,0),(359719,6,697405118930837095,1,0,0),(359747,6,662842269998351099,1,0,0),(359753,6,182838158446562345,1,1,3),(359767,6,258564236517980983,1,0,0),(359783,6,691219824902481959,1,0,0),(359837,6,450677065978131749,1,0,0),(359869,6,234926746371937285,1,0,0),(359897,6,407299979431401113,1,0,0),(359929,6,263874172423414393,1,1,3),(359987,6,487962803523653003,1,0,0),(360007,6,304891549089264967,1,0,0),(360023,6,748765402821093431,1,0,0),(360037,6,47791744912674397,1,1,2),(360049,6,329294072110111297,1,0,0),(360089,6,285550341563846105,1,0,0),(360163,6,294397129223525467,1,0,0),(360167,6,739234754374391975,1,0,0),(360169,6,105357614947185289,1,1,2),(360187,6,258677217378720067,1,0,0),(360197,6,539678735657506493,1,0,0),(360223,6,421866573269570095,1,0,0),(360229,6,108626738403945373,1,1,3),(360257,6,222391180070820209,1,1,2),(360287,6,23746726366024175,1,1,1),(360289,6,126188039425390417,1,1,1),(360293,6,632061282257241437,1,0,0),(360317,6,257103130529567813,1,0,0),(360323,6,14126683536266939,1,1,1),(360337,6,570248357480452897,1,0,0),(360407,6,374434197610502327,1,0,0),(360439,6,442059879822462103,1,0,0),(360457,6,614634352582195561,1,0,0),(360497,6,356323074311281793,1,0,0),(360509,6,585037140702631301,1,0,0),(360589,6,490299723668809141,1,0,0),(360593,6,259936535269724705,1,0,0),(360637,6,17006257642759429,1,1,1),(360649,6,718380947708848297,1,0,0),(360653,6,743911797479847797,1,0,0),(360749,6,329966071882296341,1,0,0),(360769,6,437029576692430705,1,0,0),(360779,6,132053672616692339,1,1,1),(360803,6,714331256601205211,1,0,0),(360817,6,681294132290365249,1,0,0),(360827,6,574814425421633219,1,0,0),(360853,6,159858213509501869,1,1,1),(360863,6,111624294820594607,1,1,1),(360869,6,568208675925985565,1,0,0),(360947,6,591974455689407435,1,0,0),(360953,6,175984617552844409,1,1,1),(360959,6,589699960304979791,1,0,0),(360979,6,63512976599841451,1,1,2),(360989,6,556569084384647333,1,0,0),(361003,6,672791664878123155,1,0,0),(361013,6,227929185123794957,1,0,0),(361069,6,711873837182648533,1,0,0),(361093,6,481532887723021117,1,0,0),(361183,6,535757933254991983,1,0,0),(361213,6,432587354390021317,1,0,0),(361217,6,307873898008785329,1,0,0),(361219,6,582293582294617915,1,0,0),(361223,6,633599678813267591,1,0,0),(361237,6,207771667141124653,1,0,0),(361279,6,504660226454823439,1,0,0),(361337,6,401063224921226489,1,0,0),(361349,6,240594700259588669,1,0,0),(361357,6,303589346432567989,1,0,0),(361363,6,538579819683115,1,1,4),(361373,6,5001409251700517,1,1,1),(361409,6,287469168596073713,1,0,0),(361433,6,378341286130337945,1,0,0),(361447,6,388831069962416551,1,0,0),(361463,6,23844318292696727,1,1,1),(361469,6,167234743601025989,1,0,0),(361499,6,449621125740938531,1,0,0),(361507,6,332686851875512603,1,0,0),(361549,6,373710531164316661,1,0,0),(361577,6,523199543575389449,1,0,0),(361637,6,553536056877163037,1,0,0),(361643,6,198734969714166803,1,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block14Good : pmScan2PackedBench311603Block14.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(361679,6,347866804570240127,1,0,0),(361687,6,585832876230279607,1,0,0),(361723,6,523223255683640131,1,0,0),(361727,6,509968088898821711,1,0,0),(361763,6,81246654563462171,1,1,2),(361769,6,266396268587299913,1,0,0),(361793,6,171372406984029041,1,0,0),(361799,6,108322842478841927,1,1,1),(361807,6,36705852638242303,1,1,2),(361843,5,447540584582328907,1,0,0),(361877,5,609868102748034989,1,0,0),(361903,5,507396234827535775,1,0,0),(361909,5,672850102394795149,1,0,0),(361919,5,625206856141181327,1,0,0),(361927,5,517049922554272711,1,0,0),(361967,5,533069796498784607,1,0,0),(361973,5,276410440420194893,1,1,1),(361979,5,575101770799530563,1,0,0),(361993,5,300030728657810281,1,1,2),(362003,5,305573023728943787,1,0,0),(362053,5,70964397783707005,1,1,3),(362059,5,585862010815190899,1,0,0),(362093,5,7711876678093013,1,1,1),(362099,5,637690192859862347,1,0,0),(362107,5,13713654857467843,1,1,2),(362137,5,67469564417328601,1,1,2),(362143,5,2738827413828271,1,1,2),(362147,5,653767135858971803,1,0,0),(362177,5,726797593299020273,1,0,0),(362203,5,678429850780434019,1,0,0),(362213,5,333832613286220253,1,1,3),(362233,5,162884304567990649,1,1,2),(362303,5,410216981102386703,1,0,0),(362309,5,723478257896107133,1,0,0),(362333,5,333826989295690085,1,0,0),(362339,5,490525879283619803,1,0,0),(362347,5,491235466589938003,1,0,0),(362353,5,718754658574016833,1,0,0),(362357,5,712541792420162765,1,0,0),(362393,5,357124803070133465,1,0,0),(362407,5,709502786493066727,1,0,0),(362429,5,104954451018539525,1,1,3),(362443,5,654033748857591283,1,0,0),(362449,5,31666130109572833,1,1,6),(362459,5,371451175850073443,1,0,0),(362473,5,376271288289931657,1,0,0),(362569,5,37450225627593001,1,1,2),(362599,5,485910364963541287,1,0,0),(362633,5,196301357879900393,1,1,3),(362693,5,275155874332271357,1,0,0),(362707,5,447554059661727211,1,0,0),(362717,5,547172319133804517,1,0,0),(362723,5,549127687418633819,1,0,0),(362743,5,442050275403168151,1,0,0),(362753,5,35118877043493809,1,1,2),(362759,5,306203788094385287,1,0,0),(362863,5,625202291275205599,1,0,0),(362903,5,398009850962712311,1,0,0),(362927,5,126102224495741855,1,1,1),(362953,5,608230899510452137,1,0,0),(362969,5,189956304488227481,1,1,1),(362977,5,681364969843635409,1,0,0),(362983,5,700205433982748071,1,0,0),(362987,5,312546990011819219,1,0,0),(363017,5,275000112182378345,1,0,0),(363019,5,611668146295515571,1,0,0),(363037,5,326744983070611621,1,0,0),(363043,5,148997962343731483,1,1,3),(363047,5,597498077640479591,1,0,0),(363059,5,409786205043350411,1,0,0),(363067,5,670502031888171523,1,0,0),(363149,5,503975809891490741,1,0,0),(363157,5,427163806650962605,1,0,0),(363173,5,145987359765147677,1,1,1),(363179,5,238368157641296915,1,0,0),(363199,5,250809402048704143,1,0,0),(363257,5,171407110281403769,1,1,1),(363269,5,50935394865832637,1,1,1),(363277,5,609457742745381685,1,0,0),(363313,5,128111392182227329,1,1,1),(363317,5,525939011803587341,1,0,0),(363359,5,415854204866387951,1,0,0),(363367,5,240697392323370535,1,1,3),(363373,5,379794112857740245,1,0,0),(363379,5,360896892167280715,1,0,0),(363397,5,103535523392813629,1,1,2),(363403,5,509299195591759411,1,0,0),(363437,5,208076989253719445,1,0,0),(363439,5,68752597016185759,1,1,2),(363463,5,612763917098638279,1,0,0),(363523,5,549378843526811707,1,0,0),(363529,5,228754534412989801,1,1,2),(363533,5,552005139390666293,1,0,0),(363557,5,517536398268969629,1,0,0),(363569,5,128128102009229441,1,1,1),(363577,5,644047857993174073,1,0,0),(363589,5,247494924124664701,1,0,0),(363619,5,68580522729286363,1,1,3),(363659,5,537162625853139251,1,0,0),(363677,5,671035313661667877,1,0,0),(363683,5,337298013614899355,1,0,0),(363719,5,314018861494632647,1,0,0),(363757,5,452863418333873749,1,0,0),(363767,5,309064124819147159,1,0,0),(363773,5,382691144171853509,1,0,0),(363799,5,200972379893537143,1,0,0),(363809,5,261456562517235089,1,0,0),(363829,5,568767137460955405,1,0,0),(363887,5,485270678283362783,1,0,0),(363947,5,37355965328210195,1,1,4),(363949,5,639369841318947733,1,0,0),(363967,5,569203603254941071,1,0,0),(363977,5,417152412333482921,1,0,0),(363989,5,221701794675665261,1,0,0),(364027,5,23173765803056707,1,1,2),(364069,5,21281825807969437,1,1,1),(364073,5,126405011308725065,1,1,1),(364079,5,343443805315478303,1,0,0),(364103,5,726786756751557959,1,0,0),(364129,5,477802082859833425,1,0,0),(364187,5,733556991919530659,1,0,0),(364193,5,217002722218748945,1,0,0),(364213,5,5821564931763085,1,1,1),(364223,5,121933763580987023,1,1,4),(364289,5,23407496787617201,1,1,1),(364313,5,667362551112658265,1,0,0),(364333,5,577694057681214997,1,0,0),(364349,5,620250313148528261,1,0,0),(364373,5,574129128096036845,1,0,0),(364417,5,77376513908526385,1,1,1),(364423,5,749089828991526919,1,0,0),(364433,5,446241787139220257,1,0,0),(364447,5,180353307705043375,1,1,1),(364459,5,391225074483565843,1,0,0),(364499,5,244305216833832683,1,0,0),(364513,5,544204695272894161,1,0,0),(364523,5,540293630824863443,1,0,0),(364537,5,292913290972151929,1,0,0),(364543,5,87381421234107727,1,1,2),(364583,5,69256645171229543,1,1,1),(364607,5,597577069895585039,1,0,0),(364627,5,132321876677613163,1,1,1),(364643,5,736562590363627739,1,0,0),(364657,5,535406955575318593,1,0,0),(364669,5,595142184114605893,1,0,0),(364699,5,320294027400072355,1,0,0),(364717,5,483323261884132501,1,0,0),(364739,5,748687303465707899,1,0,0),(364753,5,286554710882799073,1,0,0),(364759,5,364307689576103863,1,0,0),(364829,5,659121311896241573,1,0,0),(364853,5,61601515128573197,1,1,2),(364873,5,204117710210048041,1,1,1),(364879,5,86672687174276095,1,1,1),(364909,5,247407539988646357,1,0,0),(364919,5,454543208230481687,1,0,0),(364937,5,114195156012464105,1,1,1),(364943,5,741278410925088191,1,0,0),(364979,5,135997440720983051,1,1,1),(364993,5,215536029503000305,1,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block15Good : pmScan2PackedBench311603Block15.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(364997,5,310587380075916797,1,0,0),(365003,5,453380570501988851,1,0,0),(365017,5,106883296014492313,1,1,1),(365039,5,430611635360001887,1,0,0),(365063,5,180448703511581063,1,0,0),(365069,5,479475030566307893,1,0,0),(365089,5,751468039181795473,1,0,0),(365119,5,569974416083461903,1,0,0),(365129,5,358911945663594281,1,0,0),(365137,5,650955519867577441,1,0,0),(365147,5,50436105325196003,1,1,1),(365159,5,252925739597879591,1,0,0),(365173,5,509605205502375373,1,0,0),(365179,5,733117500995187139,1,0,0),(365213,5,736286344946369573,1,0,0),(365249,5,126360984141733361,1,0,0),(365257,5,751080964565706409,1,0,0),(365293,5,317762157158043733,1,0,0),(365297,5,524293862284877249,1,0,0),(365327,5,740493336691833407,1,0,0),(365333,5,505119323243505197,1,0,0),(365357,5,603579089062936085,1,0,0),(365369,5,358317260038147385,1,0,0),(365377,5,36483160530568561,1,1,2),(365419,5,437139703511284051,1,0,0),(365423,5,764194258833035231,1,0,0),(365467,5,239596763791154083,1,0,0),(365473,5,594229814144268049,1,0,0),(365479,5,717748666509776359,1,0,0),(365489,5,346166119225528577,1,0,0),(365507,5,144883142959923323,1,1,1),(365509,5,367409199274691581,1,0,0),(365537,5,507720986628082385,1,0,0),(365557,5,718648904355498061,1,0,0),(365567,5,564278038602693455,1,0,0),(365587,5,704279601855445675,1,0,0),(365627,5,290830776062610947,1,0,0),(365669,5,359247724599391325,1,0,0),(365683,5,528257579977281355,1,0,0),(365689,5,240011244310049785,1,0,0),(365699,5,90390672682623419,1,0,0),(365747,5,723292593835256075,1,0,0),(365749,5,561237633837733261,1,0,0),(365759,5,204824072952354959,1,0,0),(365773,5,536618674469540725,1,0,0),(365797,5,726236245527478237,1,0,0),(365809,5,581258724154952641,1,0,0),(365837,5,746263833582879029,1,0,0),(365839,5,635264461716971071,1,0,0),(365903,5,442492898352256511,1,0,0),(365929,5,429649428464389129,1,0,0),(365969,5,54690540432452897,1,1,1),(365983,5,750283342630744495,1,0,0),(366013,5,61727417246594053,1,1,3),(366019,5,280633435757301883,1,0,0),(366029,5,394954682076666485,1,0,0),(366053,5,648227969492578013,1,0,0),(366077,5,680144076821900741,1,0,0),(366097,5,322726945503675553,1,0,0),(366103,5,87966314731050103,1,1,3),(366127,5,335456801345237791,1,0,0),(366133,5,121466165016004621,1,1,1),(366139,5,115259826770391043,1,0,0),(366167,5,223531664557582391,1,0,0),(366169,5,321017863940199961,1,0,0),(366173,5,90977107562940005,1,1,3),(366193,5,337218069037179457,1,0,0),(366217,5,233619625151011561,1,0,0),(366239,5,423161484514273967,1,0,0),(366259,5,602261303269335307,1,0,0),(366277,5,596166610934031613,1,0,0),(366287,5,400262744919987839,1,0,0),(366293,5,304315968880067693,1,0,0),(366307,5,629787658152714331,1,0,0),(366313,5,131997763193469577,1,0,0),(366329,5,230761851150336377,1,0,0),(366343,5,346731194877578887,1,0,0),(366347,5,411610378578091187,1,0,0),(366383,5,641718626872992287,1,0,0),(366397,5,592624176483476101,1,0,0),(366419,5,459751958218348907,1,0,0),(366433,5,625286587026562897,1,0,0),(366439,5,738539864256953383,1,0,0),(366463,5,360864074780589007,1,0,0),(366467,5,502589170857510587,1,0,0),(366497,5,534113652389573393,1,0,0),(366517,5,83450142985017997,1,0,0),(366547,5,596007340043371243,1,0,0),(366593,5,506552790878661809,1,0,0),(366599,5,553353625793857415,1,0,0),(366607,5,702433815046481215,1,0,0),(366677,5,18561272092561133,1,1,2),(366683,5,83598481980472547,1,1,1),(366697,5,138437144868673801,1,0,0),(366713,5,182650494422648825,1,0,0),(366727,5,256391079572839687,1,0,0),(366733,5,675066621015201205,1,0,0),(366853,5,441710515709790397,1,0,0),(366859,5,241559012272959667,1,0,0),(366869,5,379028797755634733,1,0,0),(366889,5,14422661273352265,1,1,3),(366907,5,586181289098507011,1,0,0),(366917,5,652148084753767037,1,0,0),(366923,5,325410153055959155,1,0,0),(366953,5,711242605309159433,1,0,0),(366973,5,303083926959823429,1,0,0),(367007,5,24058938521215919,1,0,0),(367019,5,721152015759865619,1,0,0),(367027,5,53443161653574667,1,0,0),(367033,5,372245935225525945,1,0,0),(367049,5,277087941313937321,1,0,0),(367069,5,249721571090404069,1,0,0),(367097,5,638329186134527609,1,0,0),(367127,5,164410729487416439,1,0,0),(367139,5,234929652456392987,1,0,0),(367163,5,490021574469403139,1,0,0),(367219,5,461651332842320203,1,0,0),(367229,5,461330074731541829,1,0,0),(367243,5,587668888817873203,1,0,0),(367259,5,249245593321664675,1,0,0),(367273,5,292207777578184393,1,0,0),(367307,5,498425254416383219,1,0,0),(367309,5,601437702146749813,1,0,0),(367313,5,422114063049839585,1,0,0),(367357,5,538363154863877317,1,0,0),(367369,5,164569030902435433,1,0,0),(367397,5,544335557737960349,1,0,0),(367427,5,774162025530086651,1,0,0),(367453,5,80027512410874213,1,0,0),(367457,5,544920052350483281,1,0,0),(367469,5,264380445747566549,1,0,0),(367519,5,14197831096966063,1,1,3),(367547,5,316275362529294467,1,0,0),(367573,5,750569928418542445,1,0,0),(367597,5,30176360764475221,1,1,1),(367603,5,650441369688393163,1,0,0),(367637,5,38461536183759149,1,1,2),(367649,5,291577179718219409,1,0,0),(367663,5,42556215857127199,1,1,2),(367673,5,346103795931278393,1,0,0),(367687,5,86430632070294343,1,0,0),(367699,5,187500671711475307,1,0,0),(367733,5,34818811568491469,1,0,0),(367777,5,288719624917024273,1,0,0),(367789,5,372280329150510229,1,0,0),(367819,5,649400078571589363,1,0,0),(367849,5,331855642919490697,1,0,0),(367853,5,569340503547426389,1,0,0),(367867,5,328270802040473923,1,0,0),(367883,5,636025668492865715,1,0,0),(367889,5,568032557715307937,1,0,0),(367909,5,0,0,0,0),(367957,5,629279250635219437,1,0,0),(368029,5,105875346126903589,1,0,0),(368059,5,504120956961529987,1,0,0),(368083,5,666088169459466475,1,0,0),(368099,5,0,0,0,0),(368107,5,649910524526563027,1,0,0),(368129,5,334761301115274929,1,0,0),(368149,5,324096460155075373,1,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block16Good : pmScan2PackedBench311603Block16.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(368153,5,608860019750303321,1,0,0),(368189,5,754992846880793477,1,0,0),(368197,5,663180257714710909,1,0,0),(368227,5,334537868708408539,1,0,0),(368233,5,390771735556336393,1,0,0),(368273,5,569764503828030497,1,0,0),(368279,5,185268675851339255,1,0,0),(368287,5,0,0,0,0),(368293,5,0,0,0,0),(368323,5,618427346119178107,1,0,0),(368359,5,483287652704052391,1,0,0),(368363,5,602970114916931027,1,0,0),(368399,5,173848723931190335,1,0,0),(368443,5,473009777761958659,1,0,0),(368507,5,225726195419394755,1,0,0),(368513,5,163465820983803185,1,0,0),(368539,5,103107201821287843,1,0,0),(368597,5,567778574173552493,1,0,0),(368609,5,0,0,0,0),(368633,5,755084934890076281,1,0,0),(368647,5,0,0,0,0),(368653,5,530708738572173877,1,0,0),(368689,5,15220707477560449,1,1,1),(368717,5,54534469160123381,1,0,0),(368729,5,219600740605809689,1,0,0),(368737,5,67589908593419857,1,0,0),(368773,5,0,0,0,0),(368783,5,0,0,0,0),(368833,5,0,0,0,0),(368857,5,0,0,0,0),(368899,5,168603706796169019,1,0,0),(368939,5,139177830820715411,1,0,0),(368947,5,3920296026794635,1,1,3),(369007,5,326413820949299167,1,0,0),(369023,5,0,0,0,0),(369029,5,0,0,0,0),(369067,5,629935405685908243,1,0,0),(369077,5,249754926665339021,1,0,0),(369079,5,0,0,0,0),(369119,5,183873549251848559,1,0,0),(369133,5,0,0,0,0),(369137,5,0,0,0,0),(369143,5,387253766078000279,1,0,0),(369169,5,0,0,0,0),(369197,5,259103787639035669,1,0,0),(369247,5,61508716859675887,1,0,0),(369253,5,682485878720043613,1,0,0),(369263,5,593134748014534367,1,0,0),(369269,5,490104649999316429,1,0,0),(369283,5,0,0,0,0),(369319,5,91056996572483815,1,0,0),(369353,5,760196858869118633,1,0,0),(369407,5,0,0,0,0),(369469,5,688898786450981509,1,0,0),(369487,5,155221328919254527,1,0,0),(369539,5,0,0,0,0),(369553,5,519474576867122977,1,0,0),(369637,5,0,0,0,0),(369647,5,359214126751020383,1,0,0),(369659,5,488821004921912387,1,0,0),(369673,5,0,0,0,0),(369703,5,0,0,0,0),(369709,5,226012661543344405,1,0,0),(369739,5,477403427290476403,1,0,0),(369793,5,0,0,0,0),(369827,5,0,0,0,0),(369829,5,308539729349886493,1,0,0),(369833,5,0,0,0,0),(369877,5,233183702236135021,1,0,0),(369893,5,0,0,0,0),(369913,5,0,0,0,0),(369917,5,0,0,0,0),(369947,5,0,0,0,0),(369959,5,0,0,0,0),(369983,5,0,0,0,0),(369997,5,611132229915129589,1,0,0),(370003,5,0,0,0,0),(370009,5,0,0,0,0),(370033,5,0,0,0,0),(370057,5,0,0,0,0),(370067,5,0,0,0,0),(370103,5,0,0,0,0),(370159,5,0,0,0,0),(370169,5,0,0,0,0),(370193,5,0,0,0,0),(370199,5,0,0,0,0),(370207,5,0,0,0,0),(370213,5,0,0,0,0),(370247,5,0,0,0,0),(370373,4,49923241369569533,1,1,4),(370387,4,448510429352040427,1,0,0),(370423,4,294311863605326743,1,0,0),(370439,4,31249287135305351,1,1,1),(370463,4,420593795001308207,1,0,0),(370477,4,737036636880804373,1,0,0),(370493,4,779180832933589637,1,0,0),(370529,4,463146271356260177,1,0,0),(370537,4,514464382231679497,1,0,0),(370547,4,714067813802808395,1,0,0),(370597,4,82988808985276189,1,1,1),(370603,4,578163342565534483,1,0,0),(370613,4,177412873910253197,1,0,0),(370619,4,714809128160667779,1,0,0),(370663,4,396426565458531751,1,0,0),(370673,4,59801748774947009,1,0,0),(370687,4,565419124401221455,1,0,0),(370723,4,583846047037816603,1,0,0),(370759,4,296971404616795975,1,0,0),(370793,4,556478877188860169,1,0,0),(370813,4,127302339433247557,1,0,0),(370837,4,774690320264542381,1,0,0),(370873,4,657924579366027193,1,0,0),(370879,4,397244558960130703,1,0,0),(370883,4,15660281219220347,1,1,2),(370897,4,325234361005471201,1,0,0),(370919,4,176846677616438951,1,0,0),(370949,4,540712176947342525,1,0,0),(371027,4,239243885850313067,1,0,0),(371069,4,287814019422462533,1,0,0),(371083,4,377922262099566643,1,0,0),(371087,4,300882742281671615,1,0,0),(371143,4,658365398505789895,1,0,0),(371153,4,22578441946465505,1,1,1),(371177,4,91177976755117961,1,0,0),(371179,4,652367951849241811,1,0,0),(371213,4,209260762205561909,1,0,0),(371227,4,449035467338509603,1,0,0),(371233,4,532905467465558161,1,0,0),(371237,4,79424799575971997,1,1,1),(371249,4,227530815544246913,1,0,0),(371257,4,763448434288662073,1,0,0),(371299,4,297111602719515355,1,0,0),(371303,4,119414289098386727,1,0,0),(371339,4,612895516159215923,1,0,0),(371353,4,160774346414010841,1,0,0),(371359,4,572431372746685615,1,0,0),(371383,4,350567119032648151,1,0,0),(371387,4,470961577289832323,1,0,0),(371389,4,398044150356406021,1,0,0),(371417,4,676599851060316569,1,0,0),(371447,4,375095799530663831,1,0,0),(371453,4,605075044580908229,1,0,0),(371479,4,483954290026048375,1,0,0),(371509,4,448737372223467277,1,0,0),(371513,4,60861477123644729,1,0,0),(371549,4,716295140012607845,1,0,0),(371573,4,0,0,0,0),(371587,4,0,0,0,0),(371627,4,0,0,0,0),(371633,4,523639453025679617,1,0,0),(371639,4,545506819175325911,1,0,0),(371663,4,664339474984254335,1,0,0),(371669,4,312170811501148013,1,0,0),(371699,4,82817278542467531,1,0,0),(371719,4,205693050453278599,1,0,0),(371737,4,0,0,0,0),(371779,4,14846241080305147,1,1,2),(371797,4,417605843831058157,1,0,0),(371837,4,405931963156736837,1,0,0),(371843,4,244786971295201211,1,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block17Good : pmScan2PackedBench311603Block17.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(371857,4,297921989720180257,1,0,0),(371873,4,75803853713026577,1,1,1),(371927,4,218218671796144055,1,0,0),(371929,4,26416362963021721,1,1,2),(371957,4,533631740640716621,1,0,0),(372013,4,556480763818209301,1,0,0),(372049,4,117834720319465825,1,0,0),(372059,4,137309934084792803,1,0,0),(372067,4,0,0,0,0),(372137,4,44094331626728393,1,1,1),(372167,4,233085770236084679,1,0,0),(372173,4,0,0,0,0),(372179,4,175622657639969003,1,0,0),(372223,4,752512211300013391,1,0,0),(372263,4,495750555358519655,1,0,0),(372269,4,429478571231010581,1,0,0),(372277,4,0,0,0,0),(372293,4,44666911234255229,1,0,0),(372299,4,530192921450172275,1,0,0),(372313,4,210008693067548185,1,0,0),(372353,4,308012236648930865,1,0,0),(372367,4,0,0,0,0),(372377,4,761729861908823513,1,0,0),(372397,4,505401986773356181,1,0,0),(372409,4,603558813421705657,1,0,0),(372413,4,0,0,0,0),(372473,4,253141761940402553,1,0,0),(372497,4,0,0,0,0),(372523,4,417213363843358099,1,0,0),(372539,4,0,0,0,0),(372607,4,0,0,0,0),(372613,4,197019560499881533,1,0,0),(372629,4,483537165275221421,1,0,0),(372637,4,727229603176204069,1,0,0),(372677,4,779111889650207741,1,0,0),(372689,4,259577050099535585,1,0,0),(372707,4,523956260791354715,1,0,0),(372719,4,398697367077409631,1,0,0),(372733,4,0,0,0,0),(372763,4,0,0,0,0),(372769,4,662203457634058897,1,0,0),(372773,4,125589243068162717,1,0,0),(372797,4,404094508643448197,1,0,0),(372803,4,320279749350512123,1,0,0),(372809,4,347176352900194601,1,0,0),(372817,4,470809305853072993,1,0,0),(372829,4,637043558605740133,1,0,0),(372833,4,5625480216573521,1,1,2),(372839,4,498762827066454311,1,0,0),(372847,4,271513186454205151,1,0,0),(372859,4,0,0,0,0),(372917,4,611068250867870093,1,0,0),(372943,4,398870018484065407,1,0,0),(372973,4,0,0,0,0),(372979,4,570556982246176459,1,0,0),(373007,4,704578432897135679,1,0,0),(373019,4,249161614314963491,1,0,0),(373049,4,30736425664327481,1,1,2),(373063,4,71327449623753799,1,0,0),(373127,4,505519830351357959,1,0,0),(373187,4,278690320913905787,1,0,0),(373193,4,284601583493777321,1,0,0),(373207,4,0,0,0,0),(373229,4,0,0,0,0),(373273,4,0,0,0,0),(373327,4,383620202843857663,1,0,0),(373343,4,24173036680750319,1,0,0),(373349,4,0,0,0,0),(373357,4,215060792267296981,1,0,0),(373363,4,517208989747615051,1,0,0),(373379,4,507599133430634939,1,0,0),(373393,4,0,0,0,0),(373447,4,526255315319038663,1,0,0),(373453,4,576571469816614261,1,0,0),(373459,4,0,0,0,0),(373463,4,98598287563430327,1,0,0),(373487,4,0,0,0,0),(373489,4,0,0,0,0),(373517,4,0,0,0,0),(373567,4,0,0,0,0),(373613,4,0,0,0,0),(373649,4,370799451471200033,1,0,0),(373657,4,770066478146918617,1,0,0),(373669,4,0,0,0,0),(373693,4,0,0,0,0),(373753,4,0,0,0,0),(373757,4,575629735540304837,1,0,0),(373777,4,0,0,0,0),(373783,4,0,0,0,0),(373823,4,0,0,0,0),(373837,4,0,0,0,0),(373859,4,0,0,0,0),(373903,4,0,0,0,0),(373909,4,637269377563111597,1,0,0),(373937,4,0,0,0,0),(373943,4,649337532036391895,1,0,0),(373963,4,0,0,0,0),(373987,4,47981295211894363,1,1,1),(373999,4,136173175564408927,1,0,0),(374009,4,0,0,0,0),(374029,4,72351280503737653,1,0,0),(374047,4,455882912684876335,1,0,0),(374063,4,46752934826212895,1,1,1),(374069,4,0,0,0,0),(374083,4,337685362819423483,1,0,0),(374089,4,0,0,0,0),(374093,4,572047112074265333,1,0,0),(374117,4,0,0,0,0),(374149,4,0,0,0,0),(374159,4,118672520557700543,1,0,0),(374173,4,0,0,0,0),(374177,4,0,0,0,0),(374189,4,0,0,0,0),(374203,4,0,0,0,0),(374239,4,669895616663846767,1,0,0),(374287,4,0,0,0,0),(374299,4,0,0,0,0),(374317,4,358136590457974549,1,0,0),(374359,4,0,0,0,0),(374399,4,0,0,0,0),(374443,4,0,0,0,0),(374447,4,700737402461894303,1,0,0),(374483,4,0,0,0,0),(374537,4,0,0,0,0),(374587,4,0,0,0,0),(374603,4,0,0,0,0),(374639,4,0,0,0,0),(374653,4,0,0,0,0),(374677,4,100096472691939757,1,0,0),(374687,4,0,0,0,0),(374713,4,217415214537980089,1,0,0),(374719,4,0,0,0,0),(374729,4,0,0,0,0),(374783,4,0,0,0,0),(374789,4,0,0,0,0),(374797,4,0,0,0,0),(374807,4,0,0,0,0),(374819,4,0,0,0,0),(374839,4,0,0,0,0),(374849,4,0,0,0,0),(374887,4,125881889150019367,1,0,0),(374903,4,504167513022571031,1,0,0),(374909,4,386217647631921989,1,0,0),(374929,4,0,0,0,0),(374939,4,0,0,0,0),(374953,4,0,0,0,0),(374987,4,0,0,0,0),(374989,4,0,0,0,0),(374993,4,0,0,0,0),(375017,4,0,0,0,0),(375029,4,0,0,0,0),(375043,4,198637678042123579,1,0,0),(375049,4,0,0,0,0),(375059,4,0,0,0,0),(375083,4,0,0,0,0),(375097,4,0,0,0,0),(375113,4,0,0,0,0),(375119,4,0,0,0,0),(375127,4,0,0,0,0),(375149,4,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block18Good : pmScan2PackedBench311603Block18.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(375157,4,0,0,0,0),(375163,4,0,0,0,0),(375169,4,615051807023776561,1,0,0),(375203,4,0,0,0,0),(375209,4,0,0,0,0),(375223,4,0,0,0,0),(375227,4,0,0,0,0),(375233,4,0,0,0,0),(375247,4,0,0,0,0),(375253,4,0,0,0,0),(375259,4,0,0,0,0),(375283,4,0,0,0,0),(375359,4,0,0,0,0),(375367,4,0,0,0,0),(375373,4,661070571711601141,1,0,0),(375407,4,0,0,0,0),(375413,4,0,0,0,0),(375443,4,0,0,0,0),(375449,4,626249051708541401,1,0,0),(375457,4,0,0,0,0),(375527,4,0,0,0,0),(375533,4,0,0,0,0),(375553,4,0,0,0,0),(375559,4,0,0,0,0),(375563,4,0,0,0,0),(375569,4,0,0,0,0),(375623,4,0,0,0,0),(375643,4,0,0,0,0),(375647,4,0,0,0,0),(375667,4,0,0,0,0),(375673,4,0,0,0,0),(375703,4,0,0,0,0),(375707,4,0,0,0,0),(375709,4,0,0,0,0),(375743,4,0,0,0,0),(375757,4,0,0,0,0),(375779,4,284067958755069275,1,0,0),(375787,4,0,0,0,0),(375799,4,0,0,0,0),(375833,4,0,0,0,0),(375857,4,0,0,0,0),(375899,4,0,0,0,0),(375923,4,0,0,0,0),(375967,4,0,0,0,0),(375979,4,0,0,0,0),(375983,4,0,0,0,0),(375997,4,0,0,0,0),(376003,4,0,0,0,0),(376009,4,0,0,0,0),(376039,4,0,0,0,0),(376049,4,0,0,0,0),(376063,4,0,0,0,0),(376099,4,0,0,0,0),(376127,4,0,0,0,0),(376133,4,0,0,0,0),(376147,4,0,0,0,0),(376183,4,0,0,0,0),(376199,4,0,0,0,0),(376283,4,0,0,0,0),(376297,4,0,0,0,0),(376373,4,0,0,0,0),(376393,4,0,0,0,0),(376399,4,0,0,0,0),(376463,4,0,0,0,0),(376469,4,0,0,0,0),(376477,4,0,0,0,0),(376483,4,0,0,0,0),(376529,4,0,0,0,0),(376547,4,0,0,0,0),(376577,4,0,0,0,0),(376583,4,0,0,0,0),(376589,4,0,0,0,0),(376603,4,0,0,0,0),(376609,4,0,0,0,0),(376627,4,0,0,0,0),(376633,4,0,0,0,0),(376639,4,0,0,0,0),(376679,4,0,0,0,0),(376687,4,0,0,0,0),(376709,4,0,0,0,0),(376729,4,0,0,0,0),(376757,4,0,0,0,0),(376759,4,0,0,0,0),(376787,4,0,0,0,0),(376793,4,0,0,0,0),(376807,4,0,0,0,0),(376819,4,0,0,0,0),(376823,4,0,0,0,0),(376837,4,0,0,0,0),(376847,4,0,0,0,0),(376889,4,0,0,0,0),(376897,4,0,0,0,0),(376927,4,0,0,0,0),(376933,4,0,0,0,0),(376949,4,0,0,0,0),(376963,4,0,0,0,0),(376969,4,0,0,0,0),(377059,4,0,0,0,0),(377099,4,0,0,0,0),(377123,4,0,0,0,0),(377129,4,0,0,0,0),(377137,4,0,0,0,0),(377173,4,0,0,0,0),(377183,4,0,0,0,0),(377197,4,0,0,0,0),(377219,4,0,0,0,0),(377257,4,0,0,0,0),(377263,4,0,0,0,0),(377297,4,0,0,0,0),(377339,4,0,0,0,0),(377347,4,0,0,0,0),(377353,4,0,0,0,0),(377369,4,0,0,0,0),(377387,4,0,0,0,0),(377393,4,0,0,0,0),(377459,4,0,0,0,0),(377477,4,0,0,0,0),(377513,4,0,0,0,0),(377527,4,0,0,0,0),(377537,4,0,0,0,0),(377543,4,0,0,0,0),(377557,4,0,0,0,0),(377563,4,0,0,0,0),(377593,4,0,0,0,0),(377599,4,0,0,0,0),(377617,4,0,0,0,0),(377633,4,0,0,0,0),(377653,4,0,0,0,0),(377687,4,0,0,0,0),(377717,4,0,0,0,0),(377737,4,0,0,0,0),(377779,4,0,0,0,0),(377789,4,0,0,0,0),(377809,4,0,0,0,0),(377827,4,0,0,0,0),(377843,4,0,0,0,0),(377873,4,0,0,0,0),(377887,4,0,0,0,0),(377963,4,0,0,0,0),(377999,4,0,0,0,0),(378019,4,0,0,0,0),(378023,4,0,0,0,0),(378083,4,0,0,0,0),(378089,4,0,0,0,0),(378137,4,0,0,0,0),(378149,4,0,0,0,0),(378163,4,0,0,0,0),(378167,4,0,0,0,0),(378179,4,0,0,0,0),(378193,4,0,0,0,0),(378223,4,0,0,0,0),(378229,4,0,0,0,0),(378269,4,0,0,0,0),(378277,4,0,0,0,0),(378283,4,0,0,0,0),(378317,4,0,0,0,0),(378353,4,0,0,0,0),(378439,4,0,0,0,0),(378467,4,0,0,0,0),(378493,4,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block19Good : pmScan2PackedBench311603Block19.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(378503,4,0,0,0,0),(378509,4,0,0,0,0),(378523,4,0,0,0,0),(378559,4,0,0,0,0),(378569,4,0,0,0,0),(378583,4,0,0,0,0),(378593,4,0,0,0,0),(378619,4,0,0,0,0),(378629,4,0,0,0,0),(378667,4,0,0,0,0),(378683,4,0,0,0,0),(378713,4,0,0,0,0),(378739,4,0,0,0,0),(378779,4,0,0,0,0),(378793,4,0,0,0,0),(378809,4,0,0,0,0),(378817,4,0,0,0,0),(378823,4,0,0,0,0),(378893,4,0,0,0,0),(378919,4,0,0,0,0),(378929,4,0,0,0,0),(378949,4,0,0,0,0),(378977,4,0,0,0,0),(378997,4,0,0,0,0),(379007,4,0,0,0,0),(379013,4,0,0,0,0),(379033,4,0,0,0,0),(379039,4,0,0,0,0),(379073,4,0,0,0,0),(379087,4,0,0,0,0),(379097,4,0,0,0,0),(379123,4,0,0,0,0),(379133,4,0,0,0,0),(379147,4,0,0,0,0),(379157,4,0,0,0,0),(379187,4,0,0,0,0),(379189,4,0,0,0,0),(379199,4,0,0,0,0),(379207,4,0,0,0,0),(379273,4,0,0,0,0),(379277,4,0,0,0,0),(379283,4,0,0,0,0),(379307,4,0,0,0,0),(379319,4,0,0,0,0),(379333,4,0,0,0,0),(379343,4,0,0,0,0),(379369,4,0,0,0,0),(379397,4,0,0,0,0),(379417,4,0,0,0,0),(379433,4,0,0,0,0),(379439,4,0,0,0,0),(379459,4,0,0,0,0),(379549,4,0,0,0,0),(379573,4,0,0,0,0),(379579,4,0,0,0,0),(379607,4,0,0,0,0),(379633,4,0,0,0,0),(379649,4,0,0,0,0),(379663,4,0,0,0,0),(379679,4,0,0,0,0),(379693,4,0,0,0,0),(379699,4,0,0,0,0),(379703,4,0,0,0,0),(379727,4,0,0,0,0),(379777,4,0,0,0,0),(379787,4,0,0,0,0),(379817,4,0,0,0,0),(379837,4,0,0,0,0),(379853,4,0,0,0,0),(379859,4,0,0,0,0),(379889,4,0,0,0,0),(379903,4,0,0,0,0),(379909,4,0,0,0,0),(379913,4,0,0,0,0),(379927,4,0,0,0,0),(379963,4,0,0,0,0),(379979,4,0,0,0,0),(379993,4,0,0,0,0),(379997,4,0,0,0,0),(379999,4,0,0,0,0),(380047,4,0,0,0,0),(380117,4,0,0,0,0),(380147,4,0,0,0,0),(380179,4,0,0,0,0),(380189,4,0,0,0,0),(380197,4,0,0,0,0),(380203,4,0,0,0,0),(380207,4,0,0,0,0),(380267,4,0,0,0,0),(380299,4,0,0,0,0),(380309,4,0,0,0,0),(380327,4,0,0,0,0),(380329,4,0,0,0,0),(380333,4,0,0,0,0),(380363,4,0,0,0,0),(380377,4,0,0,0,0),(380383,4,0,0,0,0),(380417,4,0,0,0,0),(380447,4,0,0,0,0),(380453,4,0,0,0,0),(380459,4,0,0,0,0),(380483,4,0,0,0,0),(380503,4,0,0,0,0),(380533,4,0,0,0,0),(380557,4,0,0,0,0),(380623,4,0,0,0,0),(380629,4,0,0,0,0),(380707,4,0,0,0,0),(380713,4,0,0,0,0),(380729,4,0,0,0,0),(380753,4,0,0,0,0),(380777,4,0,0,0,0),(380797,4,0,0,0,0),(380803,4,0,0,0,0),(380819,4,0,0,0,0),(380837,4,0,0,0,0),(380839,4,0,0,0,0),(380867,4,0,0,0,0),(380869,4,0,0,0,0),(380909,4,0,0,0,0),(380917,4,0,0,0,0),(380929,4,0,0,0,0),(380957,4,0,0,0,0),(380977,4,0,0,0,0),(381019,4,0,0,0,0),(381037,4,0,0,0,0),(381047,4,0,0,0,0),(381077,4,0,0,0,0),(381097,4,0,0,0,0),(381103,4,0,0,0,0),(381167,4,0,0,0,0),(381169,4,0,0,0,0),(381209,4,0,0,0,0),(381223,4,0,0,0,0),(381233,4,0,0,0,0),(381239,4,0,0,0,0),(381253,4,0,0,0,0),(381287,4,0,0,0,0),(381289,4,0,0,0,0),(381343,4,0,0,0,0),(381373,4,0,0,0,0),(381377,4,0,0,0,0),(381383,4,0,0,0,0),(381413,4,0,0,0,0),(381419,4,0,0,0,0),(381439,4,0,0,0,0),(381443,4,0,0,0,0),(381467,4,0,0,0,0),(381509,4,0,0,0,0),(381523,4,0,0,0,0),(381527,4,0,0,0,0),(381533,4,0,0,0,0),(381559,4,0,0,0,0),(381569,4,0,0,0,0),(381607,4,0,0,0,0),(381629,4,0,0,0,0),(381637,4,0,0,0,0),(381659,4,0,0,0,0),(381673,4,0,0,0,0),(381707,4,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block20Good : pmScan2PackedBench311603Block20.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(381713,4,0,0,0,0),(381737,4,0,0,0,0),(381749,4,0,0,0,0),(381757,4,0,0,0,0),(381793,4,0,0,0,0),(381817,4,0,0,0,0),(381853,4,0,0,0,0),(381859,4,0,0,0,0),(381917,4,0,0,0,0),(381937,4,0,0,0,0),(381943,4,0,0,0,0),(382003,4,0,0,0,0),(382037,4,0,0,0,0),(382069,4,0,0,0,0),(382073,4,0,0,0,0),(382087,4,0,0,0,0),(382163,4,0,0,0,0),(382189,4,0,0,0,0),(382253,4,0,0,0,0),(382267,4,0,0,0,0),(382303,4,0,0,0,0),(382357,4,0,0,0,0),(382363,4,0,0,0,0),(382373,4,0,0,0,0),(382427,4,0,0,0,0),(382429,4,0,0,0,0),(382457,4,0,0,0,0),(382463,4,0,0,0,0),(382493,4,0,0,0,0),(382519,4,0,0,0,0),(382549,4,0,0,0,0),(382553,4,0,0,0,0),(382567,4,0,0,0,0),(382583,4,0,0,0,0),(382589,4,0,0,0,0),(382643,4,0,0,0,0),(382693,3,0,0,0,0),(382703,3,0,0,0,0),(382709,3,0,0,0,0),(382727,3,0,0,0,0),(382763,3,0,0,0,0),(382769,3,0,0,0,0),(382777,3,0,0,0,0),(382807,3,0,0,0,0),(382813,3,0,0,0,0),(382843,3,0,0,0,0),(382847,3,0,0,0,0),(382867,3,0,0,0,0),(382883,3,0,0,0,0),(382919,3,0,0,0,0),(382933,3,0,0,0,0),(382939,3,0,0,0,0),(382979,3,0,0,0,0),(383023,3,0,0,0,0),(383029,3,0,0,0,0),(383077,3,0,0,0,0),(383107,3,0,0,0,0),(383113,3,0,0,0,0),(383143,3,0,0,0,0),(383147,3,0,0,0,0),(383179,3,0,0,0,0),(383219,3,0,0,0,0),(383267,3,0,0,0,0),(383297,3,0,0,0,0),(383303,3,0,0,0,0),(383347,3,0,0,0,0),(383393,3,0,0,0,0),(383399,3,0,0,0,0),(383417,3,0,0,0,0),(383429,3,0,0,0,0),(383459,3,0,0,0,0),(383483,3,0,0,0,0),(383519,3,0,0,0,0),(383527,3,0,0,0,0),(383533,3,0,0,0,0),(383549,3,0,0,0,0),(383557,3,0,0,0,0),(383609,3,0,0,0,0),(383623,3,0,0,0,0),(383627,3,0,0,0,0),(383633,3,0,0,0,0),(383659,3,0,0,0,0),(383683,3,0,0,0,0),(383693,3,0,0,0,0),(383723,3,0,0,0,0),(383729,3,0,0,0,0),(383753,3,0,0,0,0),(383759,3,0,0,0,0),(383767,3,0,0,0,0),(383777,3,0,0,0,0),(383807,3,0,0,0,0),(383813,3,0,0,0,0),(383833,3,0,0,0,0),(383837,3,0,0,0,0),(383869,3,0,0,0,0),(383917,3,0,0,0,0),(383963,3,0,0,0,0),(383969,3,0,0,0,0),(383983,3,0,0,0,0),(384017,3,0,0,0,0),(384029,3,0,0,0,0),(384067,3,0,0,0,0),(384079,3,0,0,0,0),(384089,3,0,0,0,0),(384107,3,0,0,0,0),(384113,3,0,0,0,0),(384143,3,0,0,0,0),(384157,3,0,0,0,0),(384173,3,0,0,0,0),(384187,3,0,0,0,0),(384193,3,0,0,0,0),(384227,3,0,0,0,0),(384247,3,0,0,0,0),(384253,3,0,0,0,0),(384257,3,0,0,0,0),(384277,3,0,0,0,0),(384289,3,0,0,0,0),(384299,3,0,0,0,0),(384317,3,0,0,0,0),(384359,3,0,0,0,0),(384367,3,0,0,0,0),(384383,3,0,0,0,0),(384403,3,0,0,0,0),(384407,3,0,0,0,0),(384437,3,0,0,0,0),(384473,3,0,0,0,0),(384479,3,0,0,0,0),(384487,3,0,0,0,0),(384509,3,0,0,0,0),(384533,3,0,0,0,0),(384547,3,0,0,0,0),(384577,3,0,0,0,0),(384589,3,0,0,0,0),(384599,3,0,0,0,0),(384619,3,0,0,0,0),(384673,3,0,0,0,0),(384697,3,0,0,0,0),(384719,3,0,0,0,0),(384733,3,0,0,0,0),(384737,3,0,0,0,0),(384757,3,0,0,0,0),(384773,3,0,0,0,0),(384779,3,0,0,0,0),(384817,3,0,0,0,0),(384827,3,0,0,0,0),(384907,3,0,0,0,0),(384913,3,0,0,0,0),(384919,3,0,0,0,0),(385013,3,0,0,0,0),(385027,3,0,0,0,0),(385039,3,0,0,0,0),(385069,3,0,0,0,0),(385079,3,0,0,0,0),(385087,3,0,0,0,0),(385109,3,0,0,0,0),(385129,3,0,0,0,0),(385139,3,0,0,0,0),(385153,3,0,0,0,0),(385159,3,0,0,0,0),(385193,3,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block21Good : pmScan2PackedBench311603Block21.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(385199,3,0,0,0,0),(385223,3,0,0,0,0),(385249,3,0,0,0,0),(385279,3,0,0,0,0),(385289,3,0,0,0,0),(385327,3,0,0,0,0),(385397,3,0,0,0,0),(385403,3,0,0,0,0),(385417,3,0,0,0,0),(385433,3,0,0,0,0),(385493,3,0,0,0,0),(385537,3,0,0,0,0),(385559,3,0,0,0,0),(385573,3,0,0,0,0),(385579,3,0,0,0,0),(385597,3,0,0,0,0),(385607,3,0,0,0,0),(385639,3,0,0,0,0),(385657,3,0,0,0,0),(385663,3,0,0,0,0),(385709,3,0,0,0,0),(385739,3,0,0,0,0),(385783,3,0,0,0,0),(385793,3,0,0,0,0),(385817,3,0,0,0,0),(385843,3,0,0,0,0),(385859,3,0,0,0,0),(385877,3,0,0,0,0),(385907,3,0,0,0,0),(385927,3,0,0,0,0),(385943,3,0,0,0,0),(385997,3,0,0,0,0),(386017,3,0,0,0,0),(386039,3,0,0,0,0),(386047,3,0,0,0,0),(386083,3,0,0,0,0),(386117,3,0,0,0,0),(386119,3,0,0,0,0),(386129,3,0,0,0,0),(386143,3,0,0,0,0),(386153,3,0,0,0,0),(386159,3,0,0,0,0),(386173,3,0,0,0,0),(386227,3,0,0,0,0),(386237,3,0,0,0,0),(386249,3,0,0,0,0),(386263,3,0,0,0,0),(386279,3,0,0,0,0),(386297,3,0,0,0,0),(386299,3,0,0,0,0),(386329,3,0,0,0,0),(386333,3,0,0,0,0),(386339,3,0,0,0,0),(386363,3,0,0,0,0),(386369,3,0,0,0,0),(386383,3,0,0,0,0),(386413,3,0,0,0,0),(386437,3,0,0,0,0),(386489,3,0,0,0,0),(386537,3,0,0,0,0),(386543,3,0,0,0,0),(386549,3,0,0,0,0),(386587,3,0,0,0,0),(386609,3,0,0,0,0),(386629,3,0,0,0,0),(386647,3,0,0,0,0),(386677,3,0,0,0,0),(386689,3,0,0,0,0),(386693,3,0,0,0,0),(386713,3,0,0,0,0),(386719,3,0,0,0,0),(386747,3,0,0,0,0),(386777,3,0,0,0,0),(386809,3,0,0,0,0),(386839,3,0,0,0,0),(386887,3,0,0,0,0),(386927,3,0,0,0,0),(386963,3,0,0,0,0),(386977,3,0,0,0,0),(386987,3,0,0,0,0),(386993,3,0,0,0,0),(387007,3,0,0,0,0),(387047,3,0,0,0,0),(387077,3,0,0,0,0),(387083,3,0,0,0,0),(387089,3,0,0,0,0),(387109,3,0,0,0,0),(387137,3,0,0,0,0),(387173,3,0,0,0,0),(387187,3,0,0,0,0),(387197,3,0,0,0,0),(387203,3,0,0,0,0),(387253,3,0,0,0,0),(387263,3,0,0,0,0),(387307,3,0,0,0,0),(387313,3,0,0,0,0),(387329,3,0,0,0,0),(387397,3,0,0,0,0),(387403,3,0,0,0,0),(387433,3,0,0,0,0),(387449,3,0,0,0,0),(387463,3,0,0,0,0),(387503,3,0,0,0,0),(387509,3,0,0,0,0),(387529,3,0,0,0,0),(387587,3,0,0,0,0),(387623,3,0,0,0,0),(387659,3,0,0,0,0),(387677,3,0,0,0,0),(387679,3,0,0,0,0),(387683,3,0,0,0,0),(387707,3,0,0,0,0),(387727,3,0,0,0,0),(387743,3,0,0,0,0),(387749,3,0,0,0,0),(387763,3,0,0,0,0),(387799,3,0,0,0,0),(387839,3,0,0,0,0),(387853,3,0,0,0,0),(387917,3,0,0,0,0),(387953,3,0,0,0,0),(387967,3,0,0,0,0),(387973,3,0,0,0,0),(387977,3,0,0,0,0),(388009,3,0,0,0,0),(388099,3,0,0,0,0),(388117,3,0,0,0,0),(388133,3,0,0,0,0),(388159,3,0,0,0,0),(388163,3,0,0,0,0),(388169,3,0,0,0,0),(388177,3,0,0,0,0),(388183,3,0,0,0,0),(388187,3,0,0,0,0),(388237,3,0,0,0,0),(388253,3,0,0,0,0),(388259,3,0,0,0,0),(388273,3,0,0,0,0),(388313,3,0,0,0,0),(388363,3,0,0,0,0),(388369,3,0,0,0,0),(388373,3,0,0,0,0),(388477,3,0,0,0,0),(388483,3,0,0,0,0),(388489,3,0,0,0,0),(388499,3,0,0,0,0),(388519,3,0,0,0,0),(388567,3,0,0,0,0),(388573,3,0,0,0,0),(388657,3,0,0,0,0),(388673,3,0,0,0,0),(388693,3,0,0,0,0),(388699,3,0,0,0,0),(388727,3,0,0,0,0),(388757,3,0,0,0,0),(388777,3,0,0,0,0),(388789,3,0,0,0,0),(388793,3,0,0,0,0),(388813,3,0,0,0,0),(388859,3,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block22Good : pmScan2PackedBench311603Block22.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(388897,3,0,0,0,0),(388903,3,0,0,0,0),(388933,3,0,0,0,0),(388937,3,0,0,0,0),(389003,3,0,0,0,0),(389023,3,0,0,0,0),(389027,3,0,0,0,0),(389029,3,0,0,0,0),(389057,3,0,0,0,0),(389083,3,0,0,0,0),(389099,3,0,0,0,0),(389149,3,0,0,0,0),(389189,3,0,0,0,0),(389219,3,0,0,0,0),(389227,3,0,0,0,0),(389269,3,0,0,0,0),(389273,3,0,0,0,0),(389287,3,0,0,0,0),(389297,3,0,0,0,0),(389303,3,0,0,0,0),(389357,3,0,0,0,0),(389399,3,0,0,0,0),(389437,3,0,0,0,0),(389447,3,0,0,0,0),(389479,3,0,0,0,0),(389483,3,0,0,0,0),(389507,3,0,0,0,0),(389513,3,0,0,0,0),(389527,3,0,0,0,0),(389533,3,0,0,0,0),(389539,3,0,0,0,0),(389563,3,0,0,0,0),(389567,3,0,0,0,0),(389569,3,0,0,0,0),(389629,3,0,0,0,0),(389659,3,0,0,0,0),(389687,3,0,0,0,0),(389699,3,0,0,0,0),(389713,3,0,0,0,0),(389723,3,0,0,0,0),(389743,3,0,0,0,0),(389749,3,0,0,0,0),(389773,3,0,0,0,0),(389783,3,0,0,0,0),(389797,3,0,0,0,0),(389819,3,0,0,0,0),(389839,3,0,0,0,0),(389849,3,0,0,0,0),(389867,3,0,0,0,0),(389897,3,0,0,0,0),(389903,3,0,0,0,0),(389923,3,0,0,0,0),(389927,3,0,0,0,0),(389947,3,0,0,0,0),(389953,3,0,0,0,0),(389989,3,0,0,0,0),(390043,3,0,0,0,0),(390067,3,0,0,0,0),(390077,3,0,0,0,0),(390107,3,0,0,0,0),(390109,3,0,0,0,0),(390113,3,0,0,0,0),(390119,3,0,0,0,0),(390157,3,0,0,0,0),(390193,3,0,0,0,0),(390199,3,0,0,0,0),(390263,3,0,0,0,0),(390289,3,0,0,0,0),(390323,3,0,0,0,0),(390343,3,0,0,0,0),(390347,3,0,0,0,0),(390353,3,0,0,0,0),(390359,3,0,0,0,0),(390367,3,0,0,0,0),(390373,3,0,0,0,0),(390389,3,0,0,0,0),(390407,3,0,0,0,0),(390413,3,0,0,0,0),(390437,3,0,0,0,0),(390449,3,0,0,0,0),(390463,3,0,0,0,0),(390479,3,0,0,0,0),(390487,3,0,0,0,0),(390493,3,0,0,0,0),(390527,3,0,0,0,0),(390539,3,0,0,0,0),(390553,3,0,0,0,0),(390653,3,0,0,0,0),(390673,3,0,0,0,0),(390703,3,0,0,0,0),(390707,3,0,0,0,0),(390737,3,0,0,0,0),(390739,3,0,0,0,0),(390743,3,0,0,0,0),(390763,3,0,0,0,0),(390809,3,0,0,0,0),(390829,3,0,0,0,0),(390877,3,0,0,0,0),(390883,3,0,0,0,0),(390889,3,0,0,0,0),(390893,3,0,0,0,0),(390953,3,0,0,0,0),(390959,3,0,0,0,0),(390967,3,0,0,0,0),(390989,3,0,0,0,0),(391009,3,0,0,0,0),(391019,3,0,0,0,0),(391057,3,0,0,0,0),(391067,3,0,0,0,0),(391073,3,0,0,0,0),(391103,3,0,0,0,0),(391117,3,0,0,0,0),(391159,3,0,0,0,0),(391163,3,0,0,0,0),(391177,3,0,0,0,0),(391199,3,0,0,0,0),(391219,3,0,0,0,0),(391247,3,0,0,0,0),(391249,3,0,0,0,0),(391283,3,0,0,0,0),(391337,3,0,0,0,0),(391367,3,0,0,0,0),(391373,3,0,0,0,0),(391379,3,0,0,0,0),(391393,3,0,0,0,0),(391397,3,0,0,0,0),(391403,3,0,0,0,0),(391453,3,0,0,0,0),(391487,3,0,0,0,0),(391519,3,0,0,0,0),(391537,3,0,0,0,0),(391579,3,0,0,0,0),(391613,3,0,0,0,0),(391619,3,0,0,0,0),(391627,3,0,0,0,0),(391639,3,0,0,0,0),(391717,3,0,0,0,0),(391733,3,0,0,0,0),(391739,3,0,0,0,0),(391753,3,0,0,0,0),(391789,3,0,0,0,0),(391817,3,0,0,0,0),(391823,3,0,0,0,0),(391873,3,0,0,0,0),(391879,3,0,0,0,0),(391907,3,0,0,0,0),(391939,3,0,0,0,0),(391967,3,0,0,0,0),(391999,3,0,0,0,0),(392033,3,0,0,0,0),(392059,3,0,0,0,0),(392069,3,0,0,0,0),(392087,3,0,0,0,0),(392143,3,0,0,0,0),(392149,3,0,0,0,0),(392153,3,0,0,0,0),(392159,3,0,0,0,0),(392177,3,0,0,0,0),(392209,3,0,0,0,0),(392213,3,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block23Good : pmScan2PackedBench311603Block23.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(392233,3,0,0,0,0),(392263,3,0,0,0,0),(392269,3,0,0,0,0),(392279,3,0,0,0,0),(392297,3,0,0,0,0),(392299,3,0,0,0,0),(392333,3,0,0,0,0),(392339,3,0,0,0,0),(392347,3,0,0,0,0),(392363,3,0,0,0,0),(392383,3,0,0,0,0),(392389,3,0,0,0,0),(392437,3,0,0,0,0),(392443,3,0,0,0,0),(392467,3,0,0,0,0),(392473,3,0,0,0,0),(392489,3,0,0,0,0),(392503,3,0,0,0,0),(392543,3,0,0,0,0),(392549,3,0,0,0,0),(392569,3,0,0,0,0),(392593,3,0,0,0,0),(392599,3,0,0,0,0),(392629,3,0,0,0,0),(392647,3,0,0,0,0),(392663,3,0,0,0,0),(392669,3,0,0,0,0),(392699,3,0,0,0,0),(392723,3,0,0,0,0),(392737,3,0,0,0,0),(392759,3,0,0,0,0),(392767,3,0,0,0,0),(392803,3,0,0,0,0),(392807,3,0,0,0,0),(392809,3,0,0,0,0),(392837,3,0,0,0,0),(392849,3,0,0,0,0),(392857,3,0,0,0,0),(392879,3,0,0,0,0),(392893,3,0,0,0,0),(392923,3,0,0,0,0),(392927,3,0,0,0,0),(392929,3,0,0,0,0),(392957,3,0,0,0,0),(392963,3,0,0,0,0),(392969,3,0,0,0,0),(392983,3,0,0,0,0),(393007,3,0,0,0,0),(393013,3,0,0,0,0),(393017,3,0,0,0,0),(393059,3,0,0,0,0),(393073,3,0,0,0,0),(393077,3,0,0,0,0),(393083,3,0,0,0,0),(393097,3,0,0,0,0),(393103,3,0,0,0,0),(393109,3,0,0,0,0),(393137,3,0,0,0,0),(393143,3,0,0,0,0),(393157,3,0,0,0,0),(393187,3,0,0,0,0),(393203,3,0,0,0,0),(393209,3,0,0,0,0),(393257,3,0,0,0,0),(393287,3,0,0,0,0),(393299,3,0,0,0,0),(393377,3,0,0,0,0),(393383,3,0,0,0,0),(393403,3,0,0,0,0),(393413,3,0,0,0,0),(393473,3,0,0,0,0),(393479,3,0,0,0,0),(393487,3,0,0,0,0),(393517,3,0,0,0,0),(393539,3,0,0,0,0),(393557,3,0,0,0,0),(393577,3,0,0,0,0),(393587,3,0,0,0,0),(393593,3,0,0,0,0),(393629,3,0,0,0,0),(393637,3,0,0,0,0),(393649,3,0,0,0,0),(393677,3,0,0,0,0),(393683,3,0,0,0,0),(393697,3,0,0,0,0),(393713,3,0,0,0,0),(393727,3,0,0,0,0),(393739,3,0,0,0,0),(393749,3,0,0,0,0),(393797,3,0,0,0,0),(393847,3,0,0,0,0),(393853,3,0,0,0,0),(393857,3,0,0,0,0),(393859,3,0,0,0,0),(393929,3,0,0,0,0),(393997,3,0,0,0,0),(394007,3,0,0,0,0),(394019,3,0,0,0,0),(394039,3,0,0,0,0),(394049,3,0,0,0,0),(394063,3,0,0,0,0),(394099,3,0,0,0,0),(394123,3,0,0,0,0),(394153,3,0,0,0,0),(394169,3,0,0,0,0),(394187,3,0,0,0,0),(394223,3,0,0,0,0),(394249,3,0,0,0,0),(394259,3,0,0,0,0),(394319,3,0,0,0,0),(394327,3,0,0,0,0),(394357,3,0,0,0,0),(394363,3,0,0,0,0),(394369,3,0,0,0,0),(394393,3,0,0,0,0),(394453,3,0,0,0,0),(394489,3,0,0,0,0),(394523,3,0,0,0,0),(394529,3,0,0,0,0),(394579,3,0,0,0,0),(394637,3,0,0,0,0),(394673,3,0,0,0,0),(394699,3,0,0,0,0),(394727,3,0,0,0,0),(394729,3,0,0,0,0),(394733,3,0,0,0,0),(394739,3,0,0,0,0),(394747,3,0,0,0,0),(394813,3,0,0,0,0),(394817,3,0,0,0,0),(394819,3,0,0,0,0),(394837,3,0,0,0,0),(394879,3,0,0,0,0),(394897,3,0,0,0,0),(394943,3,0,0,0,0),(394963,3,0,0,0,0),(394967,3,0,0,0,0),(394987,3,0,0,0,0),(394993,3,0,0,0,0),(395023,3,0,0,0,0),(395027,3,0,0,0,0),(395047,3,0,0,0,0),(395069,3,0,0,0,0),(395089,3,0,0,0,0),(395093,3,0,0,0,0),(395107,3,0,0,0,0),(395113,3,0,0,0,0),(395119,3,0,0,0,0),(395147,3,0,0,0,0),(395159,3,0,0,0,0),(395173,3,0,0,0,0),(395189,3,0,0,0,0),(395243,3,0,0,0,0),(395273,3,0,0,0,0),(395287,3,0,0,0,0),(395293,3,0,0,0,0),(395303,3,0,0,0,0),(395323,3,0,0,0,0),(395377,3,0,0,0,0),(395407,3,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block24Good : pmScan2PackedBench311603Block24.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(395429,3,0,0,0,0),(395443,3,0,0,0,0),(395449,3,0,0,0,0),(395453,3,0,0,0,0),(395509,3,0,0,0,0),(395513,3,0,0,0,0),(395533,3,0,0,0,0),(395537,3,0,0,0,0),(395597,3,0,0,0,0),(395657,3,0,0,0,0),(395677,3,0,0,0,0),(395687,3,0,0,0,0),(395719,3,0,0,0,0),(395737,3,0,0,0,0),(395749,3,0,0,0,0),(395803,3,0,0,0,0),(395849,3,0,0,0,0),(395873,3,0,0,0,0),(395887,3,0,0,0,0),(395897,3,0,0,0,0),(395909,3,0,0,0,0),(395953,3,0,0,0,0),(395959,3,0,0,0,0),(396029,3,0,0,0,0),(396043,3,0,0,0,0),(396079,3,0,0,0,0),(396107,3,0,0,0,0),(396119,3,0,0,0,0),(396157,3,0,0,0,0),(396199,3,0,0,0,0),(396203,3,0,0,0,0),(396217,3,0,0,0,0),(396239,3,0,0,0,0),(396247,3,0,0,0,0),(396259,3,0,0,0,0),(396269,3,0,0,0,0),(396293,3,0,0,0,0),(396323,3,0,0,0,0),(396349,3,0,0,0,0),(396353,3,0,0,0,0),(396373,3,0,0,0,0),(396377,3,0,0,0,0),(396379,3,0,0,0,0),(396413,3,0,0,0,0),(396427,3,0,0,0,0),(396437,3,0,0,0,0),(396443,3,0,0,0,0),(396449,3,0,0,0,0),(396479,3,0,0,0,0),(396527,3,0,0,0,0),(396533,3,0,0,0,0),(396547,3,0,0,0,0),(396563,3,0,0,0,0),(396577,3,0,0,0,0),(396619,3,0,0,0,0),(396623,3,0,0,0,0),(396629,3,0,0,0,0),(396637,3,0,0,0,0),(396647,3,0,0,0,0),(396667,3,0,0,0,0),(396679,3,0,0,0,0),(396703,3,0,0,0,0),(396709,3,0,0,0,0),(396713,3,0,0,0,0),(396833,3,0,0,0,0),(396883,3,0,0,0,0),(396919,3,0,0,0,0),(396947,3,0,0,0,0),(396953,3,0,0,0,0),(396983,3,0,0,0,0),(396997,3,0,0,0,0),(397037,3,0,0,0,0),(397057,3,0,0,0,0),(397063,3,0,0,0,0),(397073,3,0,0,0,0),(397093,3,0,0,0,0),(397099,3,0,0,0,0),(397127,3,0,0,0,0),(397183,3,0,0,0,0),(397217,3,0,0,0,0),(397253,3,0,0,0,0),(397259,3,0,0,0,0),(397283,3,0,0,0,0),(397289,3,0,0,0,0),(397297,3,0,0,0,0),(397303,3,0,0,0,0),(397337,3,0,0,0,0),(397357,3,0,0,0,0),(397373,3,0,0,0,0),(397379,3,0,0,0,0),(397427,3,0,0,0,0),(397429,3,0,0,0,0),(397459,3,0,0,0,0),(397469,3,0,0,0,0),(397493,3,0,0,0,0),(397519,3,0,0,0,0),(397543,3,0,0,0,0),(397547,3,0,0,0,0),(397549,3,0,0,0,0),(397567,3,0,0,0,0),(397589,3,0,0,0,0),(397597,3,0,0,0,0),(397633,3,0,0,0,0),(397673,3,0,0,0,0),(397687,3,0,0,0,0),(397697,3,0,0,0,0),(397723,3,0,0,0,0),(397729,3,0,0,0,0),(397753,3,0,0,0,0),(397757,3,0,0,0,0),(397759,3,0,0,0,0),(397763,3,0,0,0,0),(397799,3,0,0,0,0),(397807,3,0,0,0,0),(397829,3,0,0,0,0),(397849,3,0,0,0,0),(397897,3,0,0,0,0),(397907,3,0,0,0,0),(397939,3,0,0,0,0),(397963,3,0,0,0,0),(398023,3,0,0,0,0),(398029,3,0,0,0,0),(398033,3,0,0,0,0),(398039,3,0,0,0,0),(398053,3,0,0,0,0),(398059,3,0,0,0,0),(398087,3,0,0,0,0),(398113,3,0,0,0,0),(398117,3,0,0,0,0),(398129,3,0,0,0,0),(398143,3,0,0,0,0),(398149,3,0,0,0,0),(398207,3,0,0,0,0),(398213,3,0,0,0,0),(398219,3,0,0,0,0),(398227,3,0,0,0,0),(398249,3,0,0,0,0),(398267,3,0,0,0,0),(398303,3,0,0,0,0),(398323,3,0,0,0,0),(398339,3,0,0,0,0),(398347,3,0,0,0,0),(398353,3,0,0,0,0),(398369,3,0,0,0,0),(398393,3,0,0,0,0),(398407,3,0,0,0,0),(398423,3,0,0,0,0),(398459,3,0,0,0,0),(398467,3,0,0,0,0),(398473,3,0,0,0,0),(398477,3,0,0,0,0),(398509,3,0,0,0,0),(398543,3,0,0,0,0),(398549,3,0,0,0,0),(398557,3,0,0,0,0),(398569,3,0,0,0,0),(398627,3,0,0,0,0),(398669,3,0,0,0,0),(398683,3,0,0,0,0),(398729,3,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block25Good : pmScan2PackedBench311603Block25.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block26 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(398759,3,0,0,0,0),(398813,3,0,0,0,0),(398857,3,0,0,0,0),(398863,3,0,0,0,0),(398887,3,0,0,0,0),(398933,3,0,0,0,0),(398969,3,0,0,0,0),(398977,3,0,0,0,0),(398989,3,0,0,0,0),(399023,3,0,0,0,0),(399059,3,0,0,0,0),(399067,3,0,0,0,0),(399079,3,0,0,0,0),(399097,3,0,0,0,0),(399107,3,0,0,0,0),(399137,3,0,0,0,0),(399149,3,0,0,0,0),(399163,3,0,0,0,0),(399173,3,0,0,0,0),(399227,3,0,0,0,0),(399263,3,0,0,0,0),(399277,3,0,0,0,0),(399283,3,0,0,0,0),(399353,3,0,0,0,0),(399389,3,0,0,0,0),(399403,3,0,0,0,0),(399409,3,0,0,0,0),(399433,3,0,0,0,0),(399439,3,0,0,0,0),(399473,3,0,0,0,0),(399493,3,0,0,0,0),(399499,3,0,0,0,0),(399523,3,0,0,0,0),(399557,3,0,0,0,0),(399577,3,0,0,0,0),(399583,3,0,0,0,0),(399587,3,0,0,0,0),(399613,3,0,0,0,0),(399643,3,0,0,0,0),(399647,3,0,0,0,0),(399667,3,0,0,0,0),(399677,3,0,0,0,0),(399689,3,0,0,0,0),(399719,3,0,0,0,0),(399727,3,0,0,0,0),(399739,3,0,0,0,0),(399769,3,0,0,0,0),(399787,3,0,0,0,0),(399793,3,0,0,0,0),(399853,3,0,0,0,0),(399887,3,0,0,0,0),(399899,3,0,0,0,0),(399913,3,0,0,0,0),(399937,3,0,0,0,0),(399979,3,0,0,0,0),(399983,3,0,0,0,0),(399989,3,0,0,0,0),(400033,3,0,0,0,0),(400067,3,0,0,0,0),(400069,3,0,0,0,0),(400087,3,0,0,0,0),(400109,3,0,0,0,0),(400123,3,0,0,0,0),(400157,3,0,0,0,0),(400187,3,0,0,0,0),(400199,3,0,0,0,0),(400207,3,0,0,0,0),(400217,3,0,0,0,0),(400237,3,0,0,0,0),(400243,3,0,0,0,0),(400249,3,0,0,0,0),(400277,3,0,0,0,0),(400297,3,0,0,0,0),(400307,3,0,0,0,0),(400313,3,0,0,0,0),(400339,3,0,0,0,0),(400409,3,0,0,0,0),(400417,3,0,0,0,0),(400523,3,0,0,0,0),(400559,3,0,0,0,0),(400579,3,0,0,0,0),(400607,3,0,0,0,0),(400619,3,0,0,0,0),(400643,3,0,0,0,0),(400657,3,0,0,0,0),(400679,3,0,0,0,0),(400703,3,0,0,0,0),(400739,3,0,0,0,0),(400753,3,0,0,0,0),(400759,3,0,0,0,0),(400823,3,0,0,0,0),(400837,3,0,0,0,0),(400853,3,0,0,0,0),(400903,3,0,0,0,0),(400927,3,0,0,0,0),(400943,3,0,0,0,0),(400949,3,0,0,0,0),(400963,3,0,0,0,0),(400997,3,0,0,0,0),(401029,3,0,0,0,0),(401039,3,0,0,0,0),(401053,3,0,0,0,0),(401057,3,0,0,0,0),(401069,3,0,0,0,0),(401077,3,0,0,0,0),(401113,3,0,0,0,0),(401119,3,0,0,0,0),(401173,3,0,0,0,0),(401179,3,0,0,0,0),(401209,3,0,0,0,0),(401237,3,0,0,0,0),(401243,3,0,0,0,0),(401279,3,0,0,0,0),(401287,3,0,0,0,0),(401309,3,0,0,0,0),(401329,3,0,0,0,0),(401347,3,0,0,0,0),(401393,3,0,0,0,0),(401407,3,0,0,0,0),(401417,3,0,0,0,0),(401473,3,0,0,0,0),(401477,3,0,0,0,0),(401519,3,0,0,0,0),(401537,3,0,0,0,0),(401539,3,0,0,0,0),(401567,3,0,0,0,0),(401587,3,0,0,0,0),(401593,3,0,0,0,0),(401627,3,0,0,0,0),(401629,3,0,0,0,0),(401669,3,0,0,0,0),(401707,3,0,0,0,0),(401743,3,0,0,0,0),(401809,3,0,0,0,0),(401813,3,0,0,0,0),(401827,3,0,0,0,0),(401839,3,0,0,0,0),(401867,3,0,0,0,0),(401887,3,0,0,0,0),(401903,3,0,0,0,0),(401909,3,0,0,0,0),(401917,3,0,0,0,0),(401939,3,0,0,0,0),(401953,3,0,0,0,0),(401957,3,0,0,0,0),(401959,3,0,0,0,0),(401987,3,0,0,0,0),(401993,3,0,0,0,0),(402023,3,0,0,0,0),(402029,3,0,0,0,0),(402037,3,0,0,0,0),(402049,3,0,0,0,0),(402089,3,0,0,0,0),(402107,3,0,0,0,0),(402133,3,0,0,0,0),(402139,3,0,0,0,0),(402197,3,0,0,0,0),(402223,3,0,0,0,0),(402239,3,0,0,0,0),(402253,3,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block26Good : pmScan2PackedBench311603Block26.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603Block27 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(402299,3,0,0,0,0),(402307,3,0,0,0,0),(402313,3,0,0,0,0),(402329,3,0,0,0,0),(402343,3,0,0,0,0),(402359,3,0,0,0,0),(402379,3,0,0,0,0),(402383,3,0,0,0,0),(402419,3,0,0,0,0),(402443,3,0,0,0,0),(402503,3,0,0,0,0),(402517,3,0,0,0,0),(402527,3,0,0,0,0),(402559,3,0,0,0,0),(402583,3,0,0,0,0),(402587,3,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench311603Block27Good : pmScan2PackedBench311603Block27.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench311603 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := pmScan2PackedBench311603Block0 ++ pmScan2PackedBench311603Block1 ++ pmScan2PackedBench311603Block2 ++ pmScan2PackedBench311603Block3 ++ pmScan2PackedBench311603Block4 ++ pmScan2PackedBench311603Block5 ++ pmScan2PackedBench311603Block6 ++ pmScan2PackedBench311603Block7 ++ pmScan2PackedBench311603Block8 ++ pmScan2PackedBench311603Block9 ++ pmScan2PackedBench311603Block10 ++ pmScan2PackedBench311603Block11 ++ pmScan2PackedBench311603Block12 ++ pmScan2PackedBench311603Block13 ++ pmScan2PackedBench311603Block14 ++ pmScan2PackedBench311603Block15 ++ pmScan2PackedBench311603Block16 ++ pmScan2PackedBench311603Block17 ++ pmScan2PackedBench311603Block18 ++ pmScan2PackedBench311603Block19 ++ pmScan2PackedBench311603Block20 ++ pmScan2PackedBench311603Block21 ++ pmScan2PackedBench311603Block22 ++ pmScan2PackedBench311603Block23 ++ pmScan2PackedBench311603Block24 ++ pmScan2PackedBench311603Block25 ++ pmScan2PackedBench311603Block26 ++ pmScan2PackedBench311603Block27

theorem pmScan2PackedBench311603Good : pmScan2PackedBench311603.all (fun c => pmScanPackedCell (1692576*(311603-1)*(c.1-1)) (1692565*311603*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by

  simp only [pmScan2PackedBench311603,List.all_append,Bool.true_and,Bool.and_true,pmScan2PackedBench311603Block0Good,pmScan2PackedBench311603Block1Good,pmScan2PackedBench311603Block2Good,pmScan2PackedBench311603Block3Good,pmScan2PackedBench311603Block4Good,pmScan2PackedBench311603Block5Good,pmScan2PackedBench311603Block6Good,pmScan2PackedBench311603Block7Good,pmScan2PackedBench311603Block8Good,pmScan2PackedBench311603Block9Good,pmScan2PackedBench311603Block10Good,pmScan2PackedBench311603Block11Good,pmScan2PackedBench311603Block12Good,pmScan2PackedBench311603Block13Good,pmScan2PackedBench311603Block14Good,pmScan2PackedBench311603Block15Good,pmScan2PackedBench311603Block16Good,pmScan2PackedBench311603Block17Good,pmScan2PackedBench311603Block18Good,pmScan2PackedBench311603Block19Good,pmScan2PackedBench311603Block20Good,pmScan2PackedBench311603Block21Good,pmScan2PackedBench311603Block22Good,pmScan2PackedBench311603Block23Good,pmScan2PackedBench311603Block24Good,pmScan2PackedBench311603Block25Good,pmScan2PackedBench311603Block26Good,pmScan2PackedBench311603Block27Good]

def pmScan2PackedBench313163Block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(313207,64,435765687675860383,1,15,4797380727516200732737),(313219,64,249009251041995043,1,15,1293617406204780315715),(313249,64,605929821069060937,1,14,78437049667991700546),(313267,64,346371889217395699,1,15,2401608750194349902882),(313273,64,550352614538533297,1,14,149918147737028789346),(313289,63,309409319023195937,1,15,1222134056269353387042),(313297,63,655506077568179353,1,14,76131206624416171074),(313333,63,474581981607464869,1,14,39308721606129420322),(313343,63,290107536447638039,1,15,3579930521514120611873),(313373,63,192580554145517885,1,15,1219828178075767637028),(313387,63,245158245034406971,1,14,148801222040904304705),(313399,62,480776464391921887,1,14,78437190405477958722),(313409,62,261183642515924393,1,15,2399302875298258782241),(313477,62,199443772405481749,1,14,75014244680914211905),(313507,62,290407119854712835,1,14,76132297339949876293),(313543,61,235616480895389647,1,14,39308617153598556194),(313549,61,203761981226513293,1,15,1293617406204780315715),(313553,61,400494640624309145,1,14,38119631664412919841),(313567,61,150372147096950839,1,15,2401608750194349903906),(313583,61,359951230577773223,1,14,74979340718616642625),(313589,61,411798233739599525,1,14,38119630564901293089),(313597,61,497953060593209437,1,14,75050273443573434465),(313603,61,48378977629078435,1,14,39272589454010845219),(313619,61,375110205599616659,1,14,39236592543802131490),(313637,61,198946314688795253,1,14,39236592542728389666),(313639,60,267119529825860719,1,14,75050273443574483137),(313669,60,223225572867093589,1,14,75050273443574483137),(313679,60,402209254196454215,1,14,41542400367569994787),(313717,60,49858209136157221,1,14,39272588354432108578),(313739,60,600449240540661467,1,13,1191238626951857217),(313763,60,263583601966512899,1,14,38155659361886701601),(313777,59,224972749152565177,1,14,76131171447559226466),(313829,59,583825986445059509,1,13,2343104396383028258),(313849,59,351847029160671601,1,14,185838825376399263841),(313879,59,425459209956455935,1,13,4684942116782148643),(313883,59,413055680927868491,1,13,1226142417448635425),(313889,59,610860874457302217,1,13,1226142417448636449),(313897,58,97560762649182145,1,14,75015370546494867521),(313933,58,513893559227389453,1,13,8143706630602689573),(313949,58,177094934553608957,1,14,74978214853070586945),(313969,58,413115178072097017,1,13,1227268454796528705),(313987,58,653781991856697379,1,13,1227268386076005441),(313997,58,227993754496838093,1,13,1226142417448634401),(314003,58,368204721046310675,1,13,2343069210937328675),(314059,57,452402968698623899,1,13,2451262255729281058),(314107,57,607817965169266027,1,13,2344195146278569058),(314113,57,66718882484802793,1,14,78438140383523308611),(314117,57,510315782622349973,1,13,2343139579681375266),(314129,57,450984154274049881,1,13,2343069212011070498),(314137,57,620224421319300433,1,13,2379134291873433634),(314159,57,652558812352771175,1,12,73220912875343905),(314173,56,259737172041234973,1,13,4654541788405630019),(314213,56,422282165798780981,1,13,1226142417448635425),(314219,56,160347937574480123,1,13,1226143516993816609),(314227,56,116624245358993971,1,13,2379100207013005346),(314233,56,125880578444968945,1,13,1228398649736726593),(314239,56,601715717509440151,1,12,182434337677936737),(314243,56,83363282813154083,1,13,3495990715544044579),(314257,56,426507850537929433,1,13,2379204660617611298),(314263,56,486705843750545023,1,13,3532020612141752355),(314267,56,189578001579847883,1,13,1191238455154213953),(314299,56,415365104947196587,1,12,74346881471253569),(314339,55,226124736004453571,1,13,1191238455152116833),(314359,55,451168592654707999,1,12,146404441151539297),(314407,55,201865407236602735,1,13,1228394251690215489),(314423,55,460780015047659231,1,12,37261386095592482),(314453,55,331319486402274629,1,12,109249709860751393),(314467,54,35130920624214595,1,13,1229520151563503681),(314513,54,73235528846881241,1,13,1226142417448635425),(314527,54,240380322003538039,1,13,1227268592234433601),(314543,54,41494133040590567,1,13,1298201110998190113),(314549,54,326496454070574821,1,12,37226202797278242),(314569,54,436035196830519841,1,12,145315892422608930),(314597,54,600497122476192437,1,12,109249709860751393),(314599,54,315309765880066735,1,12,75472781443107905),(314603,54,253401795141325691,1,12,73220912841789473),(314627,53,226555508337563555,1,12,39442850452112449),(314719,53,231915039608231863,1,12,75477145096325185),(314747,53,364909717978092779,1,12,37226201723503650),(314779,52,278253293023984843,1,12,73257197832865827),(314807,52,622438794056232287,1,11,2288153526305889),(314813,52,207133830760300445,1,12,40568750358955073),(314827,52,526844548354072219,1,12,74346984548371521),(314879,52,240760045755319319,1,12,38316950546318433),(314927,51,71904265279683431,1,12,37226201723536418),(314933,51,238080408732047717,1,12,38316950545269889),(314953,51,603014228259366049,1,11,1444795928086562),(314957,51,315035705154231821,1,12,37226201723536418),(314983,51,656222668175786287,1,11,2292551606372481),(314989,51,520023170552583661,1,12,38352138138649698),(315013,51,168408241175760661,1,12,73326467031830562),(315037,51,235984109819648701,1,12,38352135991166018),(315047,51,640134331844955887,1,11,1197408999506978),(315059,51,611553369234996467,1,11,1232589076628514),(315067,51,273429025464298411,1,12,73257197799376930),(315083,51,94433773509653915,1,12,42820550172640321),(315097,50,600520691282397073,1,11,2289253073586241),(315103,50,517058376272653879,1,11,1233689695553570),(315109,50,77578322093174965,1,12,40604073243771974),(315179,50,150116137896782651,1,12,109250809372379169),(315193,50,310777677857508913,1,11,5666987185310785),(315199,50,491240358226642135,1,11,1198504283278371),(315223,50,498783291502572223,1,11,3415256091104321),(315247,50,615186174545921575,1,11,3449238879011910),(315257,50,34133742215610353,1,12,38316950547366977),(315269,49,156348918279405077,1,12,38316984907105345),(315313,49,640929023043592633,1,11,5666987185311809),(315349,49,84577123519080901,1,12,109287096477386786),(315373,49,521006219365487725,1,11,1199603794937892),(315377,49,420067154068053881,1,11,1164418315487265),(315409,49,508676921679913561,1,11,1199604835125282),(315437,49,632948291744095277,1,10,37418897016865),(315467,48,580956718610591771,1,11,2288153526305857),(315493,48,302091535123774261,1,11,2428926449222722),(315517,48,55944838977668317,1,11,2289253071489185),(315527,48,27677804896391183,1,11,2288153528403009),(315529,48,664631695944612961,1,10,73704928282658),(315559,48,564428341046270191,1,10,73704928315426),(315569,48,233149095921445049,1,11,1232590150370338),(315593,48,75755034615076385,1,11,1164418349041697),(315599,48,544486027639904711,1,10,36353712620641),(315613,48,462349851406813309,1,10,106724611654818),(315643,47,339866261412407659,1,11,1233690769295394),(315677,47,109001534569894973,1,11,2288153527354433),(315697,47,436557037687235641,1,11,2290352583116865),(315703,47,462850214107128799,1,10,37453258852449),(315739,47,151104899274464011,1,11,1202903370041378),(315779,47,218620498474292003,1,11,4539953339991105),(315803,47,396529417302660299,1,10,36353713669217),(315829,46,596241690593967589,1,10,106724605363394),(315857,46,146761665583448729,1,11,2288187886044225),(315893,46,209239612876908965,1,11,5665853246833729),(315899,46,489383351860167275,1,10,36456791835713),(315937,46,595475480188140745,1,10,37453358467137),(315949,46,320616730078377517,1,10,107788714970146),(315977,46,509194265182285985,1,10,36353712620609),(316003,46,652771590562945603,1,10,37487651097665),(316033,45,263414098643435881,1,10,107788714970146),(316067,45,612718407214149635,1,10,36353712620609),(316073,45,139991015676310337,1,11,1197405778314274),(316087,45,85333869755494495,1,11,1198504283277348),(316097,45,427772168862471977,1,10,71509092664354),(316109,45,652333644723285389,1,10,36353713669217),(316133,45,499926689195321525,1,10,71504797729828),(316139,45,589515126732796283,1,10,36353712620609),(316153,45,604254838927339633,1,10,72604443544611),(316189,45,556922315592411709,1,10,142974160799778),(316193,45,293817301259498441,1,10,37418897018913),(316213,45,658781039724182629,1,9,2268888860769),(316223,44,430623789098947799,1,10,106693464753186),(316243,44,592087004359224403,1,10,37487785315393),(316259,44,68728429282938179,1,10,37418897016865),(316297,44,426719283207625057,1,10,37453257803905),(316339,44,77994756866657779,1,10,107795157420066),(316343,44,204151376250514271,1,10,37418897018913),(316363,44,220714699532014747,1,10,74804439910434),(316403,44,394629471887398835,1,10,36353712620609),(316423,44,560271417991296655,1,9,3368531560513),(316439,43,155407548118258175,1,10,71504797697059),(316453,43,378279816985352053,1,10,72604376435747)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block0Good : pmScan2PackedBench313163Block0.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(316469,43,38000487035416421,1,10,36353712620673),(316493,43,96478075110937613,1,10,37418930572321),(316507,43,309986061651118603,1,10,37453260949569),(316567,43,367239889716674431,1,10,71539158516802),(316577,43,119016602848548425,1,10,36353712620609),(316633,43,524611256739252625,1,9,1170414502980),(316637,43,61513058817798269,1,10,37418897018913),(316649,43,88399830868579073,1,10,71504797729829),(316663,42,619224107361890335,1,9,1170414339142),(316697,42,14110159001355089,1,10,37418897017889),(316699,42,254159912022723403,1,10,71539158615107),(316703,42,249669795120545783,1,10,37418930573345),(316717,42,430873392220009261,1,9,3368397342785),(316753,42,542272087667798809,1,9,2237746186274),(316759,42,527230117789664959,1,9,2236672444450),(316769,42,88339435614742409,1,10,106690243527714),(316777,42,466195643296788097,1,9,2236672444450),(316783,42,50107459951263271,1,10,37487620688961),(316817,42,280269343156412633,1,9,2234524928033),(316819,42,360168839431140883,1,9,1170414371907),(316847,42,497792470869259751,1,9,1169340531777),(316853,42,276649086404687333,1,9,1203700270145),(316859,42,84102952212122795,1,10,71504797697060),(316879,42,361700094004164295,1,9,1204774044739),(316903,41,218274580791096751,1,9,2235598704674),(316907,41,501164923363186811,1,9,3334036555809),(316937,41,115882704490986209,1,9,1136053519394),(316957,41,197293839331397437,1,9,1171488048226),(317029,41,641272189648408885,1,9,2371998487617),(317047,41,177735440678066335,1,9,2235632257060),(317063,41,360711133900293647,1,9,3334036555809),(317077,41,278340652324091653,1,9,2235598702626),(317089,41,224394480225592393,1,9,1170414339139),(317123,40,136805490606800867,1,9,1137127326754),(317159,40,377963361222271151,1,9,3334036555809),(317179,40,519650614326762859,1,9,2236672444450),(317189,40,95375055959619221,1,9,1169340531809),(317197,40,220859778062479693,1,9,2268886763585),(317209,40,97647832374006097,1,9,1204775093314),(317257,40,396574559321078689,1,9,1204774044738),(317263,40,529085373395997511,1,9,1273496667202),(317267,40,401685034327901267,1,9,2234524928033),(317279,40,327747691961845175,1,9,1238060008513),(317323,40,428887545282814171,1,9,2303247551553),(317327,40,357865256732227847,1,9,1169340531809),(317333,40,501605479843984901,1,8,35501676577),(317363,40,90103186501800947,1,9,1169340531809),(317399,39,371893615880090687,1,9,2234524929057),(317419,39,168446622242008699,1,9,2268886763617),(317453,39,322280765096208461,1,9,2234524932129),(317459,39,464941839099905939,1,9,1137127261218),(317483,39,609619097991615035,1,8,35535226913),(317489,39,229888094602765625,1,9,1136053519395),(317503,39,235245418592601559,1,9,2236672444450),(317539,39,373828022704774723,1,9,3368464451649),(317557,39,268944736068357925,1,9,2268919269441),(317587,39,443652556799114515,1,8,69896013889),(317593,39,380873393895883729,1,8,71980614754),(317599,39,280167549589939831,1,9,3368397342817),(317617,39,627142207616860345,1,8,36676110374),(317663,38,504408272829062711,1,8,36541891618),(317693,38,242044518722481245,1,9,1136053552163),(317729,38,668455508864073161,1,8,69828904065),(317743,38,436056036890672743,1,8,105262416963),(317777,38,563448660051513113,1,8,36541891618),(317783,38,636216321886940351,1,8,35501673505),(317789,38,659157727775851517,1,8,36541891618),(317797,38,142972664041857589,1,9,1204774044738),(317827,38,494473803628013347,1,8,71976420514),(317839,38,508409625036290311,1,8,37649221666),(317887,38,664537479090545239,1,8,104222199873),(317903,38,198829265300975303,1,8,36541891619),(317923,37,568188808662624451,1,8,104223247425),(317957,37,512062278121046933,1,8,69829952577),(317959,37,326996668667133583,1,8,36609034277),(317963,37,27122823420373595,1,9,3334070110241),(317987,37,113173329555952259,1,9,1136053519394),(318007,37,189751481206204639,1,8,105262416962),(318023,37,618887625439837775,1,8,35535226913),(318077,37,421107615317214941,1,8,36541924386),(318103,37,366460851175754623,1,8,104255753281),(318107,37,129322658800009163,1,8,69833098305),(318173,37,51571416521396861,1,8,35501673505),(318203,36,595821430718013803,1,8,36541891619),(318209,36,906769438590185,1,9,2234558483489),(318229,36,26989510192105093,1,9,1170414339139),(318233,36,430965673926950225,1,8,36541924389),(318247,36,650230090633025647,1,8,69862459489),(318259,36,248196575691156595,1,8,173981893700),(318287,36,152500688370156359,1,8,35501673505),(318289,36,192456588402253081,1,8,75197678690),(318299,36,393781275918534923,1,8,35535226913),(318313,36,113061499412377729,1,8,71977469090),(318323,36,396384218683718195,1,8,69828904001),(318337,36,226520029172961385,1,8,36642555939),(318377,36,272260044879616577,1,8,35501672481),(318407,36,117290451734383823,1,8,69829952577),(318419,36,160665280123241939,1,8,69829952705),(318443,36,452684962451560571,1,8,35501674529),(318457,36,546150344055564145,1,7,1176537153),(318467,36,218705365825928867,1,8,35501672481),(318503,35,201674847650557295,1,8,69828904001),(318523,35,668946645455430187,1,7,1142982881),(318559,35,53485272411302071,1,8,71976453218),(318569,35,386820537612889985,1,8,36541891619),(318589,35,648607855527299293,1,7,2249295907),(318629,35,448548589454298869,1,8,35501672481),(318653,35,662559711355344029,1,7,1141934113),(318677,35,511449108247922885,1,7,1109427265),(318679,35,214793277937504063,1,8,70902711364),(318713,35,569949409160928881,1,7,1110475841),(318737,35,492973509511421273,1,7,1111524417),(318743,35,653634596075092223,1,7,1109427265),(318749,35,593132816773983293,1,7,2182186019),(318817,34,359519991843323785,1,8,70902678596),(318833,34,51726123885762041,1,8,36541891618),(318863,34,185470515033495815,1,8,35568781345),(318883,34,61744174369554691,1,8,36575449122),(318889,34,650202339163271233,1,7,2249295907),(318917,34,473493173568767957,1,7,1109427329),(318919,34,344088024264893647,1,7,2184250434),(318979,34,469818200157353635,1,7,2249264164),(319027,34,97908068787564403,1,8,69863508033),(319037,34,31873452717030173,1,8,36541891618),(319049,34,529754251151164577,1,7,2182153250),(319057,34,507476269186306585,1,7,2183201861),(319069,34,32836033349810941,1,8,71976518754),(319093,34,505845588129610021,1,7,1144032321),(319097,34,219989203146766577,1,7,1141934113),(319127,34,28125160766082431,1,8,35501672481),(319129,34,95383500964222417,1,7,1144032321),(319133,34,309682187629898429,1,7,3255895074),(319147,33,326139284023849915,1,7,1210091585),(319169,33,498293175044057897,1,7,2182153250),(319183,33,500719737056246215,1,7,2249295913),(319223,33,218275967874194975,1,7,1109427265),(319259,33,619653557864782667,1,7,1141935137),(319279,33,54261990681893479,1,8,69869799521),(319289,33,376521306027847217,1,7,1110475841),(319339,33,212542167050281723,1,7,2183234628),(319343,33,360655273269238823,1,7,1175489569),(319357,33,341654348071524829,1,7,1142989889),(319387,33,247018098258503371,1,7,2183234626),(319399,33,360103501839939055,1,7,2183201859),(319427,33,212324187436843235,1,7,1109427265),(319433,33,400017716247201569,1,7,1141934113),(319469,33,571399275628699757,1,6,38831169),(319477,33,602973664435573669,1,6,35718210),(319483,32,383821085850547819,1,7,6479217762),(319489,32,161062817316354025,1,7,2183201860),(319499,32,282987023442188891,1,7,1141934113),(319519,32,534549763530372343,1,7,2183234627),(319547,32,325344564238885931,1,7,1141934113),(319567,32,472813158901122631,1,7,1142982721),(319577,32,268200707352039953,1,7,2182153250),(319589,32,538338776506992437,1,7,1113621569),(319639,32,231128972246916991,1,7,5436966946),(319673,32,675050917689338033,1,6,101747745),(319679,32,399817281704715095,1,7,1109427265),(319687,32,577633107659737039,1,7,1142983745)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block1Good : pmScan2PackedBench313163Block1.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(319699,32,258651878376679123,1,7,2383513635),(319727,32,233974955963024039,1,7,1141935137),(319729,32,331883385634604665,1,7,2282818595),(319757,32,575062797869320013,1,7,1141934113),(319763,32,604263317292413075,1,6,34702371),(319819,32,318602856979512091,1,7,3289548834),(319849,31,262455297592488577,1,7,2215710754),(319883,31,260346507783522011,1,7,2182153250),(319897,31,117981040202361553,1,7,2184250434),(319919,31,222223838771461607,1,7,2182153250),(319927,31,14913469639171423,1,7,2215708706),(319937,31,97095657122770985,1,7,1209042977),(319967,31,434631052517101367,1,7,1141934113),(319973,31,118699820061008309,1,7,1110475873),(319993,31,416838142845141361,1,7,1144032321),(320009,31,207987153027702497,1,7,1141935137),(320039,31,442096968773123951,1,6,35685537),(320053,31,602709436826180965,1,6,404785217),(320057,31,631656810877236017,1,6,35685473),(320063,31,330323814059298263,1,7,1109427265),(320107,31,366193657886756347,1,6,68225058),(320113,31,291920124249069817,1,7,1142982753),(320119,31,355215584102957215,1,6,101780515),(320143,31,394493846169815047,1,6,35751010),(320149,31,306000715653451525,1,6,136350785),(320179,31,674021887849907443,1,6,35750983),(320213,31,677794790826813125,1,6,35685441),(320219,31,268320390106283915,1,7,1209044001),(320239,30,365154951627275431,1,7,7584548898),(320267,30,670943387849469275,1,6,34669603),(320269,30,211123098154658125,1,7,2183201861),(320303,30,204667818410028647,1,7,1141934113),(320317,30,377935957761018397,1,7,3256943714),(320329,30,595611984099354529,1,6,71338145),(320339,30,395683719664937555,1,6,35685441),(320387,30,201291793600308515,1,7,2182153256),(320389,30,248274025892962837,1,6,36766786),(320417,30,25278588963049289,1,7,1109427265),(320449,30,24947645670399529,1,7,3257992290),(320477,30,465479358523105661,1,6,34735138),(320483,30,593905909976448707,1,6,34833442),(320513,30,455890136058729449,1,6,36734113),(320533,30,647904744611917189,1,6,70289505),(320539,30,572400875029590091,1,6,69240929),(320563,30,338236827351320947,1,6,35816546),(320609,30,312433752937808009,1,6,34669602),(320627,30,181811438618701619,1,6,35685441),(320647,29,34530476318123023,1,7,2215708706),(320659,29,616979708517619987,1,6,68226082),(320669,29,673824266933623997,1,6,68193313),(320687,29,645759072480163559,1,6,35685441),(320693,29,464680373137904357,1,6,68192289),(320759,29,324918603514998815,1,6,34669603),(320767,29,359056074949660951,1,6,35750978),(320833,29,224122537902833833,1,6,102801473),(320843,29,449195823445452059,1,6,34669602),(320899,29,213297566866395427,1,6,70292545),(320927,29,431125717331924855,1,6,35685441),(320953,29,630834831926494129,1,6,70289505),(321017,29,472667677441344881,1,6,68192289),(321037,29,370966923879905869,1,6,69244993),(321047,29,227192040784209407,1,6,68192289),(321053,29,200014843175997245,1,6,35685441),(321073,28,325940454656276281,1,6,70291521),(321109,28,506850966966059845,1,6,101782563),(321143,28,17895848786499743,1,7,1175493665),(321163,28,496993356102016987,1,6,69240993),(321169,28,652782733747898329,1,6,71338081),(321187,28,7123500449262595,1,7,2282817571),(321193,28,438550583630714689,1,6,40961122),(321199,28,85147372102021351,1,6,35751074),(321227,28,475607178834841499,1,6,34669602),(321239,28,141503692391512895,1,6,135302177),(321247,28,240230091782208055,1,6,135333923),(321289,28,643814068890040801,1,5,2132065),(321313,28,119835527008747465,1,6,269584419),(321319,28,520041160868050543,1,6,202475555),(321323,28,356620601451263291,1,6,34669602),(321359,28,102879592753754951,1,6,68192289),(321367,28,670631612248927423,1,5,1116194),(321397,28,445148289938171941,1,6,69240897),(321403,28,555399419089909483,1,5,1117219),(321443,28,678717409916631299,1,5,1115170),(321449,28,642513118317116993,1,5,1083425),(321467,28,185448193002815147,1,6,35685473),(321509,28,354487366276975541,1,6,68192289),(321547,27,130504467873286747,1,6,35718242),(321569,27,611842284465043145,1,6,135302177),(321577,27,217867848269447617,1,6,69240993),(321593,27,395399302501358897,1,6,68192289),(321617,27,198397696134350873,1,6,39879745),(321619,27,642494183203858771,1,5,2262178),(321647,27,560637617947462439,1,5,1086497),(321709,27,385022720407148461,1,6,68257826),(321733,27,529921858533231829,1,5,3180673),(321743,27,392437963461940679,1,6,36734081),(321757,27,561585984479129725,1,5,2163779),(321779,27,100571981596668083,1,6,35685441),(321799,27,494483302670009743,1,5,2196547),(321817,27,159505916597399377,1,6,68225058),(321823,27,19878315234529783,1,6,35718211),(321829,27,279463672730240629,1,6,70289505),(321947,27,658632365407867595,1,5,2131009),(321949,27,209836938177022909,1,6,68225058),(321983,27,585068407959044183,1,5,2131009),(322009,27,286986615572290705,1,6,102796353),(322013,27,252580695828821885,1,5,1083425),(322037,26,632020434195107237,1,5,1115170),(322039,26,127314825501927199,1,6,70289537),(322067,26,208756085190334355,1,6,101746721),(322073,26,326300812203660881,1,6,34669602),(322079,26,290570003614221047,1,6,36734017),(322093,26,419256557638560301,1,6,68226082),(322097,26,482184042230485817,1,5,1083425),(322109,26,247743471874563869,1,6,36734049),(322139,26,447817827798738443,1,5,1147942),(322193,26,231450501073261529,1,6,34669602),(322213,26,589897372571141365,1,5,1148963),(322229,26,236443223045321957,1,6,34669602),(322237,26,436758152181991069,1,5,1119266),(322243,26,603492388039572451,1,5,3183681),(322247,26,563102410256881103,1,5,1083425),(322249,26,165489435636929569,1,6,68225058),(322319,26,105205840520391047,1,6,36734017),(322327,26,646641089873814271,1,5,1148962),(322339,26,222753000529091971,1,5,2196578),(322349,26,413561845431888173,1,5,1083425),(322397,26,408838533807735293,1,5,1083425),(322403,26,238437045326398787,1,5,2131041),(322409,26,666016971559184513,1,5,1083425),(322417,26,559969717206222841,1,5,1148962),(322429,26,148344797934844381,1,5,2132097),(322433,26,333778996877262953,1,5,1084449),(322459,26,254920475137498315,1,5,2163779),(322513,26,184416571490154649,1,5,5309538),(322523,26,12978962145376907,1,6,68192289),(322537,25,346463485762120705,1,5,2132033),(322549,25,16301507780575141,1,6,68257826),(322559,25,167897775755386391,1,6,35685473),(322573,25,597783371984798797,1,5,2132225),(322583,25,257247081407692799,1,5,3179713),(322607,25,267757166394744167,1,5,1115170),(322613,25,95756863290025829,1,6,36734113),(322627,25,239839940257901155,1,6,101779499),(322633,25,66278265324758689,1,6,36766818),(322649,25,429026170140317201,1,5,1246242),(322669,25,273697782598280173,1,5,2196549),(322709,25,183115445917414661,1,6,34702370),(322727,25,235553456336259311,1,5,1083425),(322747,25,273439251056677291,1,5,2132033),(322769,25,315705948356087705,1,5,1115171),(322783,25,120568115854123063,1,5,2163780),(322807,25,293186795454154783,1,5,1116194),(322849,25,75138860594522569,1,5,3212386),(322859,25,392078281133559611,1,5,1147938),(322877,25,644609402040904733,1,5,1115170),(322919,25,536423965526728751,1,5,2131105),(322963,25,607311726240109075,1,5,2132033),(322969,25,666997604179394257,1,4,35905),(322997,25,440196126638939621,1,5,1083425)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block2Good : pmScan2PackedBench313163Block2.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(322999,25,352835226157249375,1,5,2133057),(323003,25,678260117176666283,1,5,2131009),(323027,25,68969754057786323,1,5,1115170),(323053,25,513180874614031981,1,5,3212354),(323077,25,405326689672107925,1,5,2132033),(323083,25,482404680999100507,1,5,2229346),(323087,25,382308705191135879,1,5,1115170),(323123,24,398236441728726899,1,5,3179617),(323137,24,100332071835701161,1,6,68257826),(323207,24,160000745581108751,1,5,1147938),(323243,24,304003587438774203,1,5,1084449),(323249,24,623876319403866809,1,5,1115170),(323273,24,88729412813625377,1,5,1083425),(323333,24,289227526955749013,1,5,1084449),(323339,24,672045636162446171,1,4,99362),(323369,24,89825905727013569,1,5,1083425),(323377,24,485224427151537721,1,5,1247266),(323383,24,602156477368024543,1,4,36929),(323413,24,359374057243231813,1,5,2163779),(323419,24,262318445301319435,1,5,2163779),(323467,24,472864787661517531,1,5,1148962),(323473,24,142839261751002841,1,5,3212354),(323507,24,142262407197468659,1,5,1115170),(323509,24,635912607236543461,1,4,34913),(323537,24,558941043188741273,1,4,66594),(323549,24,407886546731083133,1,5,1083425),(323567,24,316610944697426855,1,5,1083425),(323579,24,210325208050417259,1,5,1083425),(323599,24,10249328797843591,1,5,1148962),(323623,24,370659557606830447,1,5,2132065),(323647,24,318550326693611479,1,5,2133057),(323699,23,529805059108288307,1,5,4228161),(323707,23,400868735718807019,1,5,1117218),(323717,23,308730611600202005,1,5,1083425),(323759,23,558591862755568871,1,4,33889),(323767,23,259209215115550303,1,5,4260930),(323789,23,219255821000088461,1,5,1180706),(323797,23,644076399053481157,1,4,34913),(323803,23,301897441233135499,1,5,3212482),(323819,23,199586872468775291,1,5,2131041),(323837,23,480683630102647901,1,5,1083425),(323879,23,81928177252012655,1,5,1087521),(323903,23,251309160003238103,1,5,1084449),(323923,23,611576692335111763,1,4,68643),(323927,23,278366948704427711,1,5,2131009),(323957,23,600885990009685541,1,4,99362),(323987,23,310488557088776723,1,5,8422465),(324053,23,407913885021011909,1,4,33889),(324067,23,368113827347488963,1,5,1116194),(324089,23,660308184719845745,1,4,66595),(324097,23,85358935771829737,1,5,2132129),(324113,23,235465757312753753,1,5,1084449),(324119,23,52197215058333695,1,5,1115171),(324179,23,666567157728707411,1,4,164898),(324209,23,11919154207889657,1,5,3179585),(324217,23,21636244175963377,1,5,1116194),(324223,23,112788318250246039,1,5,5277857),(324239,23,381205379975481863,1,4,99364),(324293,23,667094130241509077,1,4,33921),(324299,23,615040078985715611,1,4,99362),(324319,23,106936252137151543,1,5,2132033),(324329,22,592859058558477569,1,4,34849),(324397,22,296032798231345453,1,5,3180609),(324403,22,237616257675041395,1,5,2132033),(324419,22,503081369299393379,1,4,34849),(324427,22,141662992849239835,1,5,2163779),(324439,22,94663426765254847,1,5,1117218),(324449,22,35245259613034889,1,5,3179809),(324469,22,644646529126566949,1,4,66786),(324473,22,340293742593539057,1,5,2131041),(324497,22,143806680963891929,1,5,2131009),(324503,22,582776510477868671,1,4,66594),(324517,22,449893357401520117,1,4,34913),(324523,22,440673642193021627,1,4,99426),(324529,22,525731884172053945,1,4,66627),(324557,22,586539294665486477,1,4,33889),(324587,22,42729365594757755,1,5,1083425),(324589,22,160514935658007661,1,5,2132065),(324593,22,310168502766095225,1,4,34849),(324617,22,122549455471625441,1,5,2131009),(324637,22,607700124815894845,1,4,34881),(324673,22,515819469930469801,1,4,66626),(324697,22,499779535493877265,1,4,67619),(324707,22,133977729822338627,1,5,2131041),(324733,22,212282935221401821,1,4,68642),(324743,22,61440312358949903,1,5,2131009),(324757,22,83243220575844613,1,5,1116194),(324763,22,55550414226338251,1,5,3182657),(324799,22,506878141952523607,1,4,69666),(324809,22,148533175753261601,1,5,1083425),(324839,22,492875758625265839,1,4,66594),(324847,22,382153509394505383,1,4,34881),(324869,22,594918005718687893,1,4,34849),(324889,22,61834109827220305,1,5,1117219),(324893,22,371050811287969853,1,4,66600),(324949,22,278937708910634053,1,4,99395),(324953,22,497737693064576273,1,4,66595),(324977,22,455638752578047481,1,4,99362),(324979,22,417898475438196787,1,4,66626),(325019,21,637044261291981515,1,4,66595),(325027,21,391298989038683395,1,4,67619),(325043,21,451035265422786035,1,4,99363),(325063,21,269016682470435535,1,4,132164),(325079,21,243561021417655871,1,4,99362),(325093,21,94102365486120373,1,5,2163782),(325133,21,208891360409624141,1,5,1084449),(325153,21,423212967472421065,1,4,100387),(325163,21,543999131636296763,1,4,33857),(325187,21,69970030088677475,1,5,1083425),(325189,21,547009350915490645,1,4,66630),(325217,21,432755903961497225,1,4,34849),(325219,21,69150530945227843,1,5,1148963),(325229,21,453353779283074541,1,4,34849),(325307,21,126772336445632427,1,4,66594),(325309,21,84931399040147101,1,5,2132065),(325343,21,461154086311550519,1,4,66594),(325349,21,97162116517405877,1,4,33857),(325439,21,103871433060063959,1,4,33921),(325447,21,529822225609572175,1,4,67621),(325463,21,557587997142747839,1,4,34849),(325477,21,270567061923670069,1,4,66626),(325513,21,642663902753758561,1,4,35905),(325517,21,226338192495594701,1,4,99362),(325537,21,644630730791910217,1,4,66658),(325597,21,578846835854882173,1,4,67618),(325607,21,401858937264126383,1,4,66594),(325643,21,680769682199655515,1,3,1059),(325667,21,386868876763190915,1,4,33857),(325673,21,588053100807758273,1,4,35873),(325693,21,642457084594536733,1,3,3110),(325709,21,186881350323478541,1,4,33889),(325723,21,360194619046464523,1,4,35905),(325729,21,446930863628487817,1,4,68642),(325747,21,192725784433113907,1,4,67618),(325769,20,299146536018205793,1,4,99364),(325777,20,228297677785982425,1,4,34881),(325783,20,462726238647952255,1,4,99395),(325807,20,638009627357827303,1,4,34881),(325813,20,667687851514305253,1,4,68644),(325849,20,212441915928944017,1,4,66626),(325877,20,522406552783267493,1,4,66594),(325883,20,672244068206984555,1,4,99366),(325889,20,447128714497980137,1,4,33857),(325939,20,324382764931723891,1,4,34913),(325943,20,477250428265739231,1,4,33857),(325957,20,551569031217558613,1,4,66626),(325987,20,485537958192730435,1,4,34881),(325993,20,266102809120250497,1,4,100386),(325999,20,365135118324378151,1,4,132194),(326023,20,604062634783267087,1,4,34913),(326057,20,77790069836362817,1,4,34849),(326063,20,108254196584925671,1,4,33857),(326083,20,623081146252240099,1,3,1122),(326087,20,143424819556303055,1,4,33857),(326099,20,423549467242259411,1,4,99362),(326113,20,598577284193521417,1,3,1122),(326143,20,13134549724149271,1,4,37953),(326147,20,499967060914825379,1,4,66594),(326149,20,262347450909904789,1,4,67618),(326153,20,585534431402979041,1,3,1089)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block3Good : pmScan2PackedBench313163Block3.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(326189,20,622053468786423341,1,3,2081),(326203,20,53914798382971435,1,4,231460),(326219,20,21691207238529563,1,4,33857),(326309,20,445312856917690613,1,4,34849),(326323,20,133483607246908147,1,4,100386),(326353,20,12712925700944281,1,4,68642),(326437,20,381034316110557301,1,4,34881),(326449,20,351083822333598265,1,4,68643),(326479,20,547063790365717831,1,3,2145),(326497,20,486284769546760585,1,3,2113),(326503,20,226026570624849967,1,4,34913),(326539,20,466518381846515419,1,3,1122),(326549,20,189844357609711109,1,4,33889),(326567,19,248859462977726447,1,4,33889),(326597,19,156148606927062485,1,4,66595),(326609,19,287526729047484569,1,4,34849),(326617,19,332805813407605393,1,4,34881),(326633,19,34420643938769921,1,4,40993),(326657,19,561971202920332265,1,4,34849),(326659,19,233333735592748195,1,4,70692),(326687,19,636303111379926263,1,3,1089),(326693,19,14591428558642037,1,4,34849),(326707,19,18075619433136499,1,4,66626),(326737,19,472605675956560921,1,4,100386),(326773,19,224151926800537381,1,4,35905),(326779,19,486661725421387243,1,4,133155),(326863,19,341468558536606663,1,4,66627),(326867,19,357240790230569171,1,4,99362),(326869,19,209713898674746565,1,4,35905),(326903,19,537111044705325599,1,3,1121),(326923,19,284054932161187675,1,4,164935),(326939,19,168808136009398091,1,4,33953),(326947,19,599723431222675843,1,3,1090),(326983,19,55466644970397007,1,4,100386),(326993,19,197999487260293913,1,4,33857),(327017,19,134076564119928449,1,4,66594),(327023,19,185789641180026407,1,4,132130),(327059,19,173925805140825107,1,4,33857),(327079,19,397124053401077743,1,4,263237),(327127,19,281396762251333183,1,4,67618),(327133,19,154439459397116797,1,4,34913),(327163,19,670683646794695275,1,3,2084),(327179,19,311422179641185883,1,4,34849),(327193,19,647479743091767889,1,3,2082),(327203,19,266352324887305859,1,4,34849),(327247,19,558530837432677447,1,3,2305),(327263,19,539834266804416695,1,3,1089),(327277,19,20268675354016237,1,4,34913),(327289,19,141651971529369841,1,4,34913),(327317,19,658684247153458949,1,3,1089),(327319,19,504312976718880127,1,3,3106),(327337,19,630238429030735681,1,3,1090),(327343,19,515634997425535207,1,3,2177),(327347,19,83131482771148019,1,4,33857),(327407,19,200778371525849255,1,4,66595),(327409,19,70298445990733945,1,4,68643),(327443,18,280609969896698003,1,4,33857),(327463,18,634686208807498351,1,3,1090),(327469,18,446429779136959789,1,4,66690),(327473,18,461143673979369017,1,3,1185),(327479,18,198934643527881695,1,4,66595),(327493,18,337960169145930325,1,4,100387),(327499,18,205392260668067611,1,4,99426),(327529,18,457429067584814209,1,3,2145),(327553,18,289725759294229609,1,4,34913),(327557,18,331107674508058133,1,4,66594),(327583,18,147808082755405687,1,4,133154),(327619,18,276566859327019747,1,4,66626),(327647,18,493260912787103543,1,3,1058),(327667,18,388715754481893811,1,3,2113),(327689,18,653598615638221025,1,3,1059),(327707,18,315011631283586123,1,3,1058),(327737,18,509385529094882609,1,3,1058),(327739,18,364870730220054571,1,3,2082),(327757,18,361796072693268493,1,3,2082),(327779,18,403393517188235843,1,3,1089),(327799,18,448852519223305375,1,3,3137),(327809,18,131536685058057065,1,4,66595),(327823,18,211203911404528135,1,4,34881),(327827,18,510285706071825683,1,3,1089),(327829,18,5570856499972357,1,4,66626),(327869,18,155669651022481565,1,4,33857),(327889,18,118304571223706521,1,4,34945),(327917,18,323211049713130349,1,4,35873),(327953,18,543841997679982937,1,3,1121),(327967,18,498301925822324215,1,3,1091),(327983,18,435939739854103655,1,3,1061),(328037,18,392776706765385269,1,3,1058),(328067,18,56751206248202531,1,4,34849),(328093,18,594253798129169341,1,3,3106),(328103,18,250211476661983727,1,3,1185),(328109,18,347613905393641133,1,3,2081),(328127,18,93355699480495703,1,4,66594),(328129,18,372270311082315817,1,3,1090),(328177,18,177237691838606713,1,4,66626),(328213,18,306363912192243589,1,3,1122),(328243,18,74795193668939635,1,4,198691),(328249,18,415989114528842545,1,3,1091),(328277,18,569967383641153349,1,3,3105),(328283,18,601811789829012491,1,3,1058),(328303,18,3559052326281511,1,4,66626),(328327,18,102556877052537871,1,3,1090),(328333,18,293051838448572877,1,3,1122),(328373,18,187524770220504293,1,3,1089),(328379,18,18034148316513707,1,4,66594),(328397,18,26743878419449229,1,4,33857),(328429,17,87401744095173997,1,4,66626),(328439,17,347237337416833055,1,3,1059),(328513,17,675899158676796073,1,3,5155),(328519,17,89996290711620943,1,4,100387),(328543,17,128525747593688503,1,4,35905),(328579,17,214418098004219683,1,4,34881),(328589,17,593565798411437261,1,3,1121),(328619,17,389191485741749435,1,3,4129),(328633,17,258585177463066033,1,3,5185),(328639,17,16088804172207703,1,4,132163),(328667,17,248892343000296587,1,3,1058),(328687,17,267191955114897319,1,3,3106),(328753,17,529888143921396025,1,3,2083),(328787,17,594115036080082259,1,3,3105),(328789,17,495452354153226565,1,3,3109),(328813,17,357619217639948269,1,3,1122),(328829,17,85908454172719325,1,4,33857),(328837,17,634905436237649173,1,3,2082),(328849,17,419818335398341081,1,3,2145),(328883,17,522989785884963059,1,3,1058),(328897,17,579669944790111529,1,3,6178),(328919,17,122215914988828991,1,3,1058),(329009,17,208044492302188601,1,3,2081),(329027,17,239880567519358307,1,3,1121),(329053,17,298181409637679101,1,3,3137),(329059,17,93330565274274115,1,3,4131),(329083,17,326971718109229291,1,3,5185),(329089,17,473422932877596265,1,3,3137),(329123,17,164943090907820291,1,3,1089),(329143,17,298513477496927071,1,3,1090),(329167,17,156338683788131527,1,3,2145),(329177,17,143535755597934737,1,3,2081),(329207,17,13176893084728607,1,4,34849),(329209,17,155606701498197361,1,3,1122),(329233,17,110677187727137881,1,3,1090),(329243,17,590151122340297803,1,3,1089),(329257,17,330636450444694465,1,3,2113),(329269,17,176447432433022309,1,3,1122),(329293,17,82963511181808141,1,3,4130),(329297,17,11704119568505369,1,4,66594),(329299,17,49669572082051411,1,3,2145),(329317,17,25352349418108213,1,3,2082),(329333,17,179360934882447653,1,3,1089),(329347,17,348574499015807011,1,3,1090),(329387,17,79280106045780923,1,3,1058),(329419,17,66584580940543387,1,3,3137),(329473,16,550426584210520297,1,3,2082),(329489,16,73384995044352857,1,4,66594),(329503,16,619447058095891447,1,3,1154),(329557,16,427879191979268677,1,3,1122),(329587,16,180528894524523571,1,3,2113),(329627,16,461633758086589643,1,3,1058),(329629,16,142311674371080637,1,3,6178),(329639,16,149242849779198959,1,3,2081)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block4Good : pmScan2PackedBench313163Block4.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(329657,16,606773868646027697,1,3,2081),(329663,16,669508586219158103,1,3,1059),(329677,16,395511791724365965,1,3,2083),(329683,16,658375952449553875,1,3,2113),(329717,16,271274196146147237,1,3,1121),(329723,16,388016358765554795,1,3,1089),(329773,16,464981203381666861,1,3,3137),(329779,16,22814314387498867,1,3,3137),(329789,16,284090661419648285,1,3,1060),(329803,16,479562434956667419,1,3,1122),(329863,16,560179756176056335,1,3,2113),(329867,16,633042772119923675,1,3,1059),(329873,16,502790026128319961,1,3,4129),(329899,16,391251064060211131,1,3,2145),(329947,16,33172553908759435,1,3,2084),(329957,16,509298268801096373,1,3,1058),(329969,16,241133215429643897,1,3,1058),(329977,16,653287496717759089,1,3,3137),(329993,16,344843349296818145,1,3,1060),(329999,16,529033831844588423,1,3,1089),(330017,16,355657594619727305,1,3,1089),(330019,16,411061845316263811,1,3,2082),(330047,16,504160015354856663,1,3,1058),(330053,16,191133741493838933,1,3,1059),(330067,16,655016094465282643,1,3,2113),(330097,16,209902084414102009,1,3,3106),(330103,16,244477445769887647,1,3,1154),(330133,16,565752328710508549,1,2,98),(330139,16,585649793297637067,1,2,34),(330167,16,581727154208034143,1,3,2081),(330199,16,129323953083936319,1,3,1122),(330203,16,598326664940611211,1,3,1058),(330217,16,265308425094336001,1,3,1090),(330227,16,398330365174787507,1,3,1121),(330229,16,392336285987577253,1,3,2085),(330287,16,302138366686355303,1,3,2081),(330313,16,341340442886033569,1,3,2082),(330329,16,507436077801639953,1,2,33),(330347,16,288172757706823163,1,3,1089),(330383,16,380956472140421639,1,3,1058),(330389,16,418419612137002757,1,3,1058),(330409,16,524966757104716609,1,3,2082),(330413,16,397671269041741229,1,3,1121),(330427,16,640464148991578027,1,2,34),(330433,16,58025530462838569,1,3,2082),(330439,16,675594194336494543,1,2,35),(330469,16,199069356489870517,1,3,4161),(330509,16,139417818196072781,1,3,1058),(330557,16,423585860253845021,1,3,2081),(330563,16,264121616851952483,1,3,1089),(330587,16,115840512274997003,1,3,2081),(330607,16,174726140506734631,1,3,2113),(330623,16,459628376302988951,1,2,33),(330643,16,581357667744473107,1,2,34),(330679,15,124450063413330271,1,3,1122),(330683,15,591793807933362347,1,3,1058),(330689,15,4262942642320937,1,3,1089),(330697,15,619503946951420705,1,2,35),(330703,15,658907544265414855,1,2,36),(330719,15,690065883495570743,1,2,41),(330749,15,92469212943751517,1,3,1089),(330767,15,434402211176241287,1,3,1121),(330787,15,557554896758053507,1,3,2082),(330823,15,467689665153702991,1,3,1090),(330839,15,53781938743676351,1,3,2081),(330853,15,351567540065301301,1,3,4161),(330857,15,392385568717252481,1,3,1058),(330859,15,539033631467042299,1,3,1186),(330887,15,415032326418430991,1,3,1089),(330899,15,562649627305777427,1,2,65),(330907,15,601907419452054475,1,2,65),(330917,15,592322908895411957,1,2,33),(330943,15,484625081746723159,1,3,2145),(330983,15,511729243056451247,1,3,1121),(330997,15,659812158006152869,1,2,65),(331013,15,436937177813913749,1,3,1153),(331027,15,86556879677539987,1,3,2082),(331043,15,204860539773730691,1,3,1058),(331063,15,62512235705426911,1,3,3137),(331099,15,18829926782221579,1,3,1122),(331127,15,577376064851151263,1,2,65),(331147,15,387112934639987419,1,3,5154),(331153,15,597521245277092057,1,2,98),(331159,15,663107238828080767,1,2,34),(331183,15,607143974040054247,1,2,97),(331207,15,604526599595889871,1,2,65),(331217,15,634448137090127513,1,2,65),(331249,15,368789291005067641,1,3,1122),(331259,15,58623668238689387,1,3,1089),(331277,15,359016871541638733,1,3,1058),(331307,15,186671011309982267,1,3,2081),(331319,15,406993108304188127,1,3,1089),(331333,15,283494937959144277,1,3,2145),(331337,15,443546183540978849,1,2,65),(331349,15,97155143660350277,1,3,1089),(331369,15,428678883057116545,1,3,3108),(331399,15,600343246091668495,1,2,67),(331489,15,684208461840282121,1,2,98),(331519,15,308037901149886231,1,3,2082),(331523,15,687261621709016483,1,2,33),(331537,15,517161084313647961,1,2,65),(331543,15,290766272608677631,1,3,3137),(331547,15,35755748724837707,1,3,1121),(331553,15,532603857965684681,1,2,34),(331579,15,334104340178261803,1,3,1091),(331589,15,263789105594338901,1,3,2081),(331603,15,92329191159807571,1,3,3137),(331609,15,332875351309839121,1,3,1122),(331613,15,655345366199535101,1,2,33),(331663,15,97606944280752391,1,3,3106),(331693,15,557193331581578413,1,2,65),(331697,15,112618997194207673,1,3,1058),(331739,15,89045344322624651,1,3,1058),(331753,15,107069474749353985,1,3,2083),(331769,15,414090817982755697,1,2,33),(331777,15,690619207864190953,1,2,65),(331819,15,385319325285738043,1,2,67),(331883,15,671122716759548411,1,2,33),(331889,15,138773638126258937,1,3,1089),(331897,15,229713933399615217,1,3,2241),(331907,15,148166073391523363,1,3,2081),(331909,15,189929077592528149,1,3,2145),(331937,15,299499774011562569,1,3,1089),(331943,15,482096709505284335,1,2,33),(331957,15,656702833282767589,1,2,65),(331967,14,525948965192281943,1,2,65),(331973,14,418178622048312533,1,3,1089),(331999,14,498899697657022519,1,2,98),(332009,14,505025024686751489,1,2,97),(332069,14,530292992106581621,1,2,97),(332099,14,141073454157488483,1,3,1059),(332117,14,354750097227324485,1,3,1089),(332147,14,239019595787987507,1,3,1058),(332159,14,447402241886570135,1,2,65),(332183,14,200875516447467647,1,3,2081),(332203,14,109212754449598651,1,3,8257),(332219,14,593404030797685931,1,2,33),(332273,14,672013019085634937,1,2,97),(332287,14,202218326787210775,1,3,2085),(332303,14,327498498504300167,1,3,2081),(332309,14,493822557998876549,1,2,33),(332317,14,363484352599708477,1,3,2082),(332393,14,6272547301532033,1,3,1089),(332399,14,630582796290491687,1,2,33),(332447,14,397302432429935735,1,2,35),(332467,14,330767032416783091,1,2,65),(332477,14,141920048819837597,1,3,1121),(332489,14,261424545191453729,1,3,1121),(332509,14,660024286843847293,1,2,35),(332513,14,456056436002049545,1,2,65),(332567,14,114867998675365631,1,3,1089),(332569,14,42955844202501457,1,3,1090),(332573,14,204207076638037565,1,3,1060),(332617,14,686117673741060001,1,2,65),(332623,14,323052140136443719,1,2,98),(332687,14,202966187563436807,1,3,1153),(332699,14,306564228854943947,1,2,65),(332729,14,234645483972896177,1,3,1089),(332743,14,527637212539674319,1,2,34),(332749,14,326941644299462797,1,2,34)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block5Good : pmScan2PackedBench313163Block5.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(332803,14,598429219701287587,1,2,34),(332873,14,370085801439211169,1,2,34),(332887,14,428202115480339903,1,2,66),(332903,14,698522618767401263,1,2,33),(332933,14,50487822310362389,1,3,1058),(332947,14,137013762971368723,1,3,1090),(332987,14,468424453491941291,1,2,34),(332989,14,505164382099746973,1,2,68),(332993,14,603257244319696169,1,2,97),(333023,14,59078505696999479,1,3,1058),(333029,14,294697913117626037,1,2,33),(333049,14,580195135205901937,1,2,66),(333097,14,372896124259040449,1,2,66),(333107,14,563184168157800563,1,2,34),(333139,14,442556746891891795,1,2,65),(333197,14,191774551072782029,1,3,1058),(333209,14,93387916317021905,1,3,1063),(333227,14,597610958279397563,1,2,65),(333233,14,406631773798693817,1,2,34),(333253,14,365110375326067669,1,2,98),(333269,14,66174035945476037,1,3,1058),(333283,14,126879144175275715,1,2,65),(333287,14,325052342534810543,1,2,34),(333323,14,201803506401409115,1,2,39),(333337,14,45572268842504785,1,3,1091),(333349,14,340785896473842037,1,2,65),(333367,14,480110276070213343,1,2,65),(333419,14,100213956631330811,1,2,34),(333427,14,68766024273715,1,3,1091),(333433,14,567713554777651441,1,2,66),(333449,13,47537091274020449,1,3,1153),(333457,13,358697219963557849,1,2,34),(333479,13,599006921426963183,1,2,33),(333493,13,681054306978137317,1,2,98),(333497,13,280869067839511217,1,2,33),(333503,13,223651985794673495,1,3,1059),(333517,13,100160245653673357,1,3,1122),(333533,13,526559123508331133,1,2,35),(333539,13,390018515163465155,1,2,35),(333563,13,104797999523757419,1,3,1153),(333589,13,265513965509706373,1,3,2083),(333623,13,167268651261613535,1,3,1059),(333647,13,464068061677941575,1,2,33),(333673,13,269363182843374721,1,3,5154),(333679,13,353901901957259815,1,2,35),(333713,13,629726738251714265,1,2,33),(333737,13,454447410790319681,1,2,65),(333757,13,80901507760683421,1,3,1090),(333769,13,685352697178001185,1,2,65),(333779,13,39901911894890963,1,3,1059),(333787,13,130474363467526795,1,2,65),(333793,13,384744385053278473,1,2,65),(333857,13,231808087520659145,1,2,33),(333923,13,275627765824992323,1,2,65),(333959,13,63520734037362191,1,3,2081),(333973,13,533879668546042117,1,2,97),(333989,13,335985348362663669,1,2,33),(333997,13,527320595481467821,1,2,66),(334043,13,479095741705256843,1,2,65),(334049,13,603489199965894665,1,2,65),(334057,13,187959021659207425,1,2,65),(334093,13,131995649276749,1,3,2145),(334099,13,136582606892366995,1,2,65),(334127,13,426031519834212455,1,2,65),(334133,13,420830089252290149,1,2,34),(334157,13,636823473553378061,1,2,33),(334177,13,278526170890699657,1,2,34),(334183,13,71560434293992495,1,3,1091),(334189,13,572751176049948397,1,2,65),(334199,13,554666855551732127,1,2,33),(334247,13,362864874454010351,1,2,34),(334289,13,139431601879984793,1,3,2081),(334297,13,206985465674425489,1,2,34),(334319,13,565614921089360807,1,2,65),(334379,13,173657060024105531,1,2,33),(334387,13,678450013188866419,1,2,34),(334393,13,690204332514908977,1,2,194),(334403,13,540433817562965603,1,2,36),(334423,13,327000971394829759,1,2,34),(334427,13,463063841065591307,1,2,193),(334429,13,136103507649093373,1,2,74),(334487,13,474774225869244287,1,2,225),(334493,13,7154595117838013,1,3,1089),(334507,13,111551993904937915,1,2,35),(334513,13,1567935240404665,1,3,1095),(334547,13,35568003134762195,1,2,35),(334549,13,2413842974343877,1,2,34),(334603,13,156940798153283419,1,2,129),(334619,13,635866286075358539,1,2,33),(334637,13,573072421160139053,1,2,65),(334667,13,264377344745186075,1,2,65),(334693,13,274652312132535349,1,2,34),(334717,13,379280250999919069,1,2,65),(334753,13,242412637393598281,1,2,65),(334759,13,468505025196484591,1,2,34),(334787,13,691442826588833507,1,1,2),(334793,13,86336048185574177,1,2,97),(334843,13,440487432479315563,1,2,36),(334877,13,16365055472121149,1,2,33),(334889,13,670654875212473793,1,1,1),(334897,13,618810617342472505,1,2,67),(334963,13,478415657537840947,1,2,97),(334973,13,269707809709695197,1,2,33),(334987,13,52905333134551003,1,2,65),(335009,13,1017919946354249,1,2,34),(335029,13,357680493030704869,1,2,98),(335033,13,695882116794733745,1,2,65),(335047,13,6537766840088527,1,2,97),(335057,13,7823617124523929,1,3,3105),(335089,13,304252017549654649,1,2,97),(335107,13,614191576473742243,1,2,65),(335113,13,196246870151619553,1,2,65),(335117,13,698631575697888077,1,1,1),(335123,12,253470206481992339,1,2,97),(335149,12,265740220269101869,1,2,98),(335173,12,694901809204933717,1,2,162),(335207,12,60499228378088495,1,3,1089),(335213,12,687962326285268717,1,2,97),(335249,12,27996887995009241,1,3,1121),(335299,12,527462203051543267,1,2,34),(335323,12,62301360574481035,1,2,67),(335347,12,565659308761867699,1,2,65),(335383,12,193760644579094527,1,2,97),(335417,12,31212838089561905,1,2,35),(335429,12,211889554114528085,1,2,65),(335449,12,336579830580356113,1,2,65),(335453,12,428419230126655229,1,2,34),(335459,12,28101641309665859,1,2,97),(335473,12,142117125909290233,1,2,65),(335477,12,343986760371803429,1,2,65),(335507,12,288108364201457939,1,2,34),(335519,12,653466513732616823,1,2,33),(335527,12,520210871063298799,1,2,65),(335557,12,289756339334467285,1,2,67),(335579,12,671757566346275723,1,2,35),(335633,12,685006493073820505,1,1,5),(335653,12,420831750584974453,1,2,65),(335663,12,29266555858882151,1,2,33),(335669,12,174219308807921765,1,2,65),(335689,12,253073320996574113,1,2,38),(335719,12,474650493704652847,1,2,34),(335729,12,325901742258594809,1,2,34),(335743,12,79685583573975703,1,2,69),(335747,12,383121374058994979,1,2,33),(335807,12,512162881846217303,1,2,33),(335809,12,617755858511708713,1,2,65),(335843,12,352455528110921411,1,2,34),(335857,12,83885895110102905,1,2,65),(335879,12,289606684842839183,1,2,35),(335893,12,558091152854780293,1,2,35),(335897,12,292055286675531857,1,2,34),(335953,12,310988046646837273,1,2,35),(335957,12,337596212021825861,1,2,65),(335999,12,381764487984395159,1,2,289),(336059,12,78646638660599723,1,2,65),(336079,12,182726139090139591,1,2,98),(336103,12,250905919082009263,1,2,65),(336143,12,8773713301429127,1,2,33),(336157,12,591424904235774013,1,2,65),(336163,12,322165208838080899,1,2,98)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block6Good : pmScan2PackedBench313163Block6.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(336199,12,675095098404820303,1,1,7),(336223,12,323366435988389815,1,2,68),(336227,12,130580844133331267,1,2,97),(336247,12,70688698115011999,1,2,65),(336263,12,450062797542540047,1,2,34),(336307,12,221574809394429427,1,2,97),(336317,12,409424117971152797,1,2,34),(336353,12,208903131794712329,1,2,34),(336373,12,145162389987192229,1,2,98),(336397,12,559924947693542989,1,2,65),(336403,12,245738297023102867,1,2,34),(336419,12,383952892821709955,1,2,33),(336437,12,159069736415937893,1,2,65),(336499,12,314989259960477491,1,2,98),(336503,12,364590506212215455,1,2,65),(336527,12,611145514056702983,1,1,1),(336529,12,704763527666854873,1,1,5),(336563,12,213061240776188147,1,2,34),(336577,12,643935691928880937,1,1,2),(336587,12,489815144825522075,1,2,65),(336593,12,183723051954743705,1,2,33),(336599,12,283423505860472639,1,2,97),(336613,12,115185642334350517,1,2,98),(336643,12,451038184340700067,1,2,34),(336649,12,23975194642290145,1,2,65),(336653,12,311938120388830541,1,2,33),(336667,12,497688020091439435,1,1,1),(336683,12,643874989617289019,1,1,1),(336689,12,534242764529799737,1,1,2),(336703,12,133037145446924503,1,2,65),(336727,12,483186930838096063,1,2,66),(336767,12,341486091679214231,1,2,34),(336769,12,300435416631249001,1,2,97),(336773,12,217812262774376981,1,2,65),(336793,12,89097369558622417,1,2,34),(336803,12,126441806783325443,1,2,65),(336823,12,75447374277350239,1,2,193),(336829,12,610691725402333597,1,1,2),(336857,12,173348076566233745,1,2,36),(336863,12,679963869193579319,1,1,2),(336887,12,250871099682541343,1,2,34),(336899,12,263375194581738659,1,2,97),(336929,12,662338165050637001,1,1,1),(336977,12,379794964826623001,1,2,34),(336983,12,152184359560448447,1,2,33),(336989,12,420782233650126077,1,2,33),(337013,12,334327259781545765,1,2,35),(337039,12,64525121490106375,1,2,36),(337049,11,325977515328090065,1,2,33),(337069,11,693779230255183789,1,2,193),(337097,11,312768201100388897,1,2,33),(337153,11,77974401348102889,1,2,98),(337189,11,87884281501156981,1,2,34),(337213,11,378641448849834013,1,2,67),(337217,11,702300041049751721,1,1,2),(337223,11,261716531732343119,1,2,34),(337277,11,231532538661130205,1,2,35),(337279,11,126439698279074455,1,2,68),(337283,11,182803871935511843,1,2,65),(337313,11,550979349101067593,1,2,38),(337327,11,352789718750827495,1,2,65),(337339,11,613715720410209451,1,2,194),(337343,11,176500535492988503,1,2,35),(337349,11,478028399492293589,1,2,33),(337369,11,59697568356176017,1,2,65),(337397,11,45665185127892389,1,2,34),(337427,11,454087601776868243,1,2,33),(337453,11,644808819021259309,1,1,1),(337487,11,418472040928891463,1,2,65),(337489,11,604242050374679065,1,1,4),(337517,11,184981031513322989,1,2,33),(337529,11,190520410252988657,1,2,65),(337537,11,671813891873983849,1,1,2),(337543,11,550558493233518607,1,2,97),(337607,11,229544194044575183,1,2,65),(337609,11,226872002392760353,1,2,67),(337627,11,682236869620960651,1,1,1),(337633,11,273230051612826121,1,2,34),(337669,11,461297948319981205,1,1,3),(337697,11,474265175756955593,1,2,34),(337759,11,506139719103268279,1,1,1),(337817,11,404361758908597457,1,2,33),(337837,11,237527226102560941,1,2,66),(337853,11,280125048574986653,1,2,65),(337859,11,260350112124788963,1,2,36),(337867,11,210975993888079003,1,2,65),(337873,11,201408910739836057,1,2,97),(337903,11,648623907355195303,1,1,1),(337907,11,649659151376544179,1,1,2),(337949,11,25224790004705597,1,2,33),(337957,11,497123721837295477,1,1,2),(337969,11,377273171867661625,1,2,67),(337973,11,319531870442782565,1,2,65),(337999,11,389017723095391303,1,2,68),(338027,11,152858923143056891,1,2,33),(338119,11,157487378988689359,1,2,34),(338137,11,590479759060936081,1,1,1),(338153,11,34067758681026305,1,2,36),(338159,11,689812648035920039,1,1,2),(338167,11,9677387453137951,1,2,34),(338183,11,585929346083752847,1,1,2),(338197,11,322646725724086405,1,2,65),(338203,11,587834524813678411,1,1,2),(338207,11,278142227995346423,1,2,34),(338237,11,298415399008171037,1,2,33),(338263,11,251931211991536831,1,2,34),(338267,11,468559049263822091,1,1,1),(338279,11,364299194604797999,1,2,97),(338287,11,461120630354031655,1,1,1),(338293,11,81422997111197221,1,2,65),(338309,11,314063442245052437,1,2,34),(338323,11,349046987206887955,1,2,35),(338347,11,130125666780474043,1,2,34),(338369,11,98163389955090473,1,2,65),(338383,11,425200965400542919,1,2,97),(338389,11,412160227641228229,1,1,2),(338407,11,581708235745305007,1,1,1),(338413,11,427406820788058733,1,2,65),(338449,11,227576451224189017,1,2,66),(338473,11,98301277743001537,1,2,34),(338497,11,394893145528333225,1,1,3),(338543,11,206356249360020263,1,2,33),(338567,11,682419632037736463,1,1,2),(338573,11,332049540331902413,1,2,39),(338579,11,281980090903823123,1,2,36),(338609,11,618356836480925369,1,1,2),(338659,11,330123852541511107,1,2,66),(338669,11,25297449722911085,1,2,65),(338683,11,155477965124221291,1,2,66),(338687,11,311957058486839063,1,2,65),(338707,11,356664789975941779,1,2,34),(338747,11,480679912013706539,1,1,1),(338753,11,709048697113905833,1,1,1),(338777,11,11676787931662097,1,2,33),(338803,11,47881009552554547,1,2,97),(338839,11,312278333514091135,1,2,67),(338867,11,249854237451592691,1,2,33),(338893,11,541719075458169997,1,1,2),(338909,11,329838314419457405,1,2,65),(338959,11,546769416418101895,1,1,3),(338993,11,444121469837357369,1,1,1),(338999,11,109002576847546079,1,2,97),(339023,11,685809587524016711,1,1,1),(339049,11,516549070905294721,1,1,2),(339103,11,554274643409477239,1,1,2),(339107,11,133919355143552003,1,2,34),(339127,11,238140671301576799,1,2,34),(339139,11,409994818794553315,1,1,4),(339173,11,310852890795076277,1,1,1),(339187,11,354378545965978291,1,2,66),(339223,11,62773023061994239,1,2,34),(339239,11,127599108769300079,1,2,34),(339247,11,170076119870615143,1,2,65),(339257,11,271074091107622961,1,1,1),(339289,10,148920996273599761,1,2,98),(339307,10,43699289772792571,1,2,65),(339323,10,716556184884759275,1,1,1),(339373,10,111697024368120493,1,2,35),(339413,10,33824693583284165,1,2,65),(339433,10,248178261846372865,1,2,38)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block7Good : pmScan2PackedBench313163Block7.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(339467,10,288860825266676315,1,2,65),(339517,10,157148513115749149,1,2,66),(339527,10,192555740148584015,1,2,33),(339539,10,103067048931456851,1,2,129),(339583,10,236344205317769623,1,2,38),(339589,10,282140771914876693,1,2,67),(339617,10,289934355513060425,1,2,65),(339637,10,49227341384721637,1,2,97),(339649,10,439110629050997545,1,1,4),(339653,10,326203213006390997,1,2,97),(339659,10,417442150010120603,1,1,1),(339673,10,593055120882804625,1,1,3),(339679,10,710234151803378743,1,1,3),(339707,10,38627595620670827,1,2,33),(339727,10,487883633107545991,1,1,2),(339749,10,324229435722964085,1,2,65),(339769,10,99655794804082225,1,2,35),(339799,10,706542268726186687,1,1,1),(339817,10,697060695419432065,1,1,1),(339827,10,700181570766877235,1,1,1),(339839,10,533166077042667671,1,1,1),(339863,10,288635585581819007,1,2,193),(339887,10,141405282027597287,1,2,33),(339943,10,64899521665900975,1,2,65),(339959,10,680324476507489055,1,1,4),(340007,10,66327279072284015,1,2,33),(340027,10,696911586919506475,1,1,3),(340037,10,375639297631310165,1,1,3),(340049,10,250131124689240089,1,2,97),(340057,10,52989990176864785,1,2,67),(340063,10,326912987110950583,1,2,68),(340073,10,336280537306198913,1,1,3),(340079,10,473491836843508007,1,1,2),(340127,10,507617886024616055,1,1,1),(340129,10,129365158398638665,1,2,65),(340169,10,184320562977869345,1,2,37),(340183,10,120032379145696063,1,2,36),(340237,10,459972481015400269,1,1,1),(340267,10,696946769666205499,1,1,2),(340283,10,349917936590712107,1,1,2),(340297,10,580313452574452129,1,1,2),(340337,10,95074367838036473,1,2,65),(340339,10,677622131869798963,1,1,3),(340387,10,299649680950768387,1,2,97),(340393,10,287286366212873281,1,1,2),(340409,10,272671736031369137,1,2,65),(340429,10,584223866499532429,1,1,1),(340447,10,711994045937543479,1,1,2),(340477,10,365186971239409501,1,1,2),(340519,10,134178427517823343,1,2,36),(340559,10,715706928386967623,1,1,1),(340573,10,702854081800441597,1,1,2),(340577,10,64447811533669001,1,2,65),(340583,10,629390982506304815,1,1,4),(340619,10,311093344775102939,1,1,2),(340633,10,188162643183770065,1,2,35),(340643,10,115703070852257795,1,2,65),(340657,10,99929134396647097,1,2,34),(340687,10,225128695255664071,1,1,2),(340693,10,92944098136379077,1,2,98),(340709,10,353132500877541557,1,1,1),(340723,10,481035734779822771,1,1,1),(340757,10,135136155715168901,1,2,65),(340777,10,146437956081520321,1,2,65),(340787,10,316204549334136947,1,1,1),(340793,10,341426100327330353,1,1,1),(340819,10,353486882731808851,1,1,1),(340849,10,661627125585551353,1,1,3),(340877,10,118216746807375053,1,2,65),(340889,10,279949796754303185,1,1,1),(340897,10,390488075448254281,1,1,1),(340903,10,496181750911371247,1,1,2),(340909,10,682457882745519277,1,1,1),(340913,10,585698298841017785,1,1,1),(340927,10,483169910553178711,1,1,1),(340933,10,448839787062758869,1,1,2),(340937,10,629135035645154081,1,1,2),(340939,10,176166190647755419,1,1,2),(340979,10,576931764697913267,1,1,1),(341017,10,153741499102680145,1,2,65),(341057,10,564001646477433257,1,1,1),(341059,10,161163146655967843,1,2,37),(341063,10,489272892850737743,1,1,3),(341087,10,47861359007618231,1,2,34),(341123,10,19361707261650467,1,2,33),(341179,10,356079348734274475,1,1,4),(341203,10,625163742623035603,1,1,3),(341219,10,646376873887678403,1,1,1),(341227,10,103472331897718651,1,2,65),(341233,10,64679382136349305,1,2,65),(341269,10,643623098012246149,1,1,2),(341273,10,353927671572157265,1,1,4),(341287,10,622667906716960879,1,1,1),(341303,10,560116300302611423,1,1,5),(341323,10,234636706663956763,1,1,3),(341333,10,88874408911800389,1,2,33),(341339,10,77454217651377419,1,2,34),(341347,10,230227842821201731,1,1,1),(341357,10,451981634906545901,1,1,1),(341423,10,51838397178170855,1,2,33),(341443,10,133672974220836067,1,1,2),(341459,10,426642903717734867,1,1,2),(341477,10,443382285544031669,1,1,1),(341507,10,102188245766685347,1,2,34),(341543,10,235378891496824175,1,1,1),(341557,10,5159987850410341,1,2,66),(341569,10,110052561026566057,1,2,34),(341597,10,567172256023959293,1,1,1),(341603,10,115195596253428803,1,2,65),(341617,10,521567038933685497,1,1,1),(341623,10,682031659737370783,1,1,1),(341647,10,352644354472637959,1,1,2),(341687,10,322238283897965663,1,1,1),(341729,10,313053605049109001,1,1,1),(341743,10,388812173407236775,1,1,1),(341749,10,407446403759442085,1,1,3),(341773,10,610664969107585357,1,1,1),(341777,10,268794686944236377,1,1,1),(341813,10,127600841312170085,1,2,33),(341827,10,249205078211354467,1,1,1),(341863,10,320381234245580335,1,1,3),(341879,9,513569448794213279,1,1,2),(341927,9,290459035234619375,1,1,3),(341947,9,27992733479878315,1,2,65),(341953,9,645730493010291241,1,1,2),(341959,9,520796480196367567,1,1,1),(341963,9,451188286962659483,1,1,1),(341983,9,562555726990673719,1,1,1),(342037,9,269734195503875461,1,1,1),(342047,9,628361863573438199,1,1,2),(342059,9,568446206422333499,1,1,2),(342073,9,52776091328599345,1,2,65),(342107,9,558452685740030987,1,1,1),(342143,9,362628103915066775,1,1,1),(342179,9,467205552810781187,1,1,1),(342187,9,76058430742925755,1,2,67),(342197,9,722023453848618725,1,1,3),(342233,9,1867902402364817,1,2,34),(342239,9,147749794935631415,1,2,38),(342257,9,80510127900450425,1,2,65),(342283,9,543057465825734491,1,1,2),(342299,9,625211004199208267,1,1,1),(342319,9,142120756530212455,1,2,38),(342337,9,595458189536038057,1,1,2),(342347,9,306099404196888347,1,1,2),(342359,9,637223302298717375,1,1,1),(342373,9,136127905225707061,1,2,34),(342379,9,133338326855968507,1,2,66),(342389,9,424888470698646053,1,1,3),(342449,9,363754582251059129,1,1,1),(342467,9,336569586594254051,1,1,2),(342527,9,188001149255592983,1,2,65),(342569,9,162438653008805825,1,2,33),(342593,9,174718535734977449,1,1,1),(342599,9,265502448123922511,1,1,2),(342607,9,678631564123622983,1,1,1),(342647,9,254566729539376799,1,1,1),(342653,9,606115809470959325,1,1,1),(342659,9,14774127368056355,1,2,33),(342673,9,248699339948680153,1,1,3)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block8Good : pmScan2PackedBench313163Block8.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(342697,9,369978791178758977,1,1,1),(342733,9,256271884126922125,1,1,4),(342757,9,372667775012677813,1,1,1),(342799,9,281419264777673095,1,1,1),(342803,9,650085365794628243,1,1,1),(342863,9,108846208206189383,1,2,65),(342869,9,244288708392502853,1,1,1),(342899,9,499783959063402035,1,1,3),(342929,9,482624933164710617,1,1,1),(342949,9,294094008783427573,1,1,3),(342989,9,560949100431552653,1,1,3),(343019,9,26564784620891771,1,2,97),(343037,9,645084757098250589,1,1,1),(343073,9,421721593802957513,1,1,1),(343087,9,370220659982213479,1,1,2),(343153,9,688593780125748985,1,1,3),(343163,9,367374687817413611,1,1,1),(343177,9,193209407765139553,1,1,2),(343193,9,655046498030454737,1,1,1),(343199,9,668929087995038327,1,1,1),(343219,9,657988802867911411,1,1,2),(343237,9,558301986376637653,1,1,2),(343243,9,193111817305565083,1,1,5),(343289,9,380045157882127985,1,1,1),(343303,9,379278802912557967,1,1,1),(343307,9,429187885677247835,1,1,1),(343313,9,679278401520610649,1,1,1),(343327,9,610039397003438071,1,1,2),(343333,9,513596148017202805,1,1,3),(343373,9,213204994569469709,1,1,1),(343423,9,422118737701744279,1,1,2),(343433,9,450741741789648737,1,1,2),(343489,9,300633419393954857,1,1,1),(343517,9,422180371391724413,1,1,1),(343529,9,477620685020568065,1,1,1),(343543,9,43905865948078879,1,2,129),(343559,9,500132283672147599,1,1,1),(343579,9,439922971519585867,1,1,2),(343627,9,562161136126372891,1,1,1),(343639,9,352737330473886655,1,1,3),(343649,9,682722311358518921,1,1,1),(343667,9,380572127921202995,1,1,3),(343709,9,335464992909119165,1,1,3),(343727,9,614704656892516583,1,1,1),(343769,9,106816132515934097,1,1,2),(343787,9,303485994618975611,1,1,1),(343817,9,262865532008913377,1,1,2),(343823,9,429314505125818247,1,1,2),(343829,9,172252998401976965,1,1,3),(343913,9,352948374278454401,1,1,1),(343933,9,295161805551266269,1,1,1),(343943,9,619806233104863503,1,1,7),(343963,9,402664638481109707,1,1,1),(343997,9,44782005567298973,1,2,34),(344017,9,9359278939374745,1,2,35),(344039,9,21191143800559535,1,1,1),(344053,9,466220542567368613,1,1,1),(344083,9,266971949544488851,1,1,2),(344117,9,371764893778327397,1,1,1),(344153,9,7679743977884177,1,1,2),(344167,9,405721990994448175,1,1,3),(344173,9,330699254041173997,1,1,2),(344189,9,311134863397199069,1,1,2),(344207,9,151307936034151943,1,1,1),(344209,9,109882286256819673,1,1,1),(344213,9,492481109232794885,1,1,1),(344237,9,117131323013963693,1,1,1),(344243,9,34411381364739827,1,2,193),(344257,9,298300678016579881,1,1,1),(344263,9,231974814416889295,1,1,1),(344269,9,331204266596043661,1,1,1),(344273,9,532401014681324441,1,1,2),(344293,9,309778896683549365,1,1,4),(344327,9,169505132227211663,1,1,2),(344347,9,303598250125789003,1,1,2),(344353,9,151356912210564553,1,1,3),(344363,9,406273124538156347,1,1,1),(344417,9,721759678299569033,1,1,1),(344423,9,422443672264982063,1,1,3),(344453,9,609014621089080341,1,1,2),(344479,9,526287836177679223,1,1,3),(344483,9,581176619602266371,1,1,1),(344497,9,510007849868500921,1,1,2),(344543,9,462607973073260855,1,1,1),(344567,9,378032781715857695,1,1,4),(344587,9,85450596306467419,1,1,2),(344599,9,697315209084104191,1,1,2),(344629,9,74148649606998373,1,1,1),(344683,9,535786266136292347,1,1,1),(344719,9,300142606835065351,1,1,1),(344749,9,161156234281916845,1,1,3),(344753,9,145238904750196409,1,1,1),(344759,9,441261519058573919,1,1,1),(344797,9,446008863582204541,1,1,2),(344819,9,113591607111524531,1,1,2),(344843,9,350755906473151835,1,1,1),(344857,9,593354849960850769,1,1,2),(344873,9,554035262355676865,1,1,1),(344887,9,353277297855643615,1,1,6),(344893,9,348115728689437213,1,1,4),(344909,9,67506354175245581,1,1,1),(344917,9,451523141578355269,1,1,1),(344957,9,39024006962122205,1,1,3),(344959,9,297521873733284503,1,1,1),(344963,9,470071323630614819,1,1,2),(344969,9,254012598701875553,1,1,1),(344987,9,551687040053632715,1,1,3),(345019,8,404303824429470379,1,1,2),(345047,8,690191659885142591,1,1,2),(345067,8,173349606202776187,1,1,2),(345089,8,221991420144071657,1,1,1),(345109,8,621395378554637701,1,1,2),(345133,8,205631491953869869,1,1,1),(345139,8,177777802086697843,1,1,3),(345193,8,404684471201232769,1,1,2),(345229,8,313053896721584077,1,1,2),(345259,8,617194916414778811,1,1,2),(345263,8,501533208643142375,1,1,3),(345307,8,125763491702692747,1,1,2),(345329,8,65837841230066297,1,1,1),(345379,8,399383127056019331,1,1,2),(345413,8,144313957927628885,1,1,1),(345463,8,532209853891608991,1,1,1),(345473,8,75001200369473129,1,2,161),(345487,8,413639659532921095,1,1,3),(345517,8,156657744786721453,1,1,2),(345533,8,316899468004944797,1,1,1),(345547,8,723235368055066267,1,1,2),(345599,8,730168192776420887,1,1,2),(345607,8,73954753895274127,1,2,34),(345637,8,680371981861635445,1,1,1),(345643,8,412289696040218683,1,1,3),(345659,8,398169362101975595,1,1,1),(345673,8,312755749017783457,1,1,1),(345679,8,452613348902205511,1,1,2),(345707,8,322000709777883131,1,1,2),(345727,8,17258458066762135,1,2,65),(345733,8,89416805646555925,1,1,3),(345739,8,178181516072986075,1,1,3),(345749,8,127810384862515973,1,1,1),(345757,8,208073390341855933,1,1,2),(345769,8,613510167175907137,1,1,1),(345817,8,291423634601445265,1,1,3),(345823,8,542677690135472695,1,1,3),(345853,8,371735876428747357,1,1,2),(345869,8,49593179702857037,1,2,65),(345887,8,51771790039046135,1,1,3),(345889,8,566064543419137993,1,1,5),(345907,8,14620972532964979,1,1,1),(345923,8,679213387496530787,1,1,1),(345937,8,621578827079106841,1,1,1),(345953,8,326842339332752777,1,1,1),(345979,8,118904343132914923,1,1,3),(346013,8,700207901520062909,1,1,1),(346043,8,22943493866846891,1,1,1),(346079,8,58631143999409975,1,2,33),(346097,8,464760941058099065,1,1,3),(346117,8,627418170415185301,1,1,2),(346133,8,467804461562920325,1,1,1),(346139,8,431236752480962123,1,1,1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block9Good : pmScan2PackedBench313163Block9.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(346147,8,45464635072248451,1,1,2),(346169,8,430962163654831409,1,1,1),(346187,8,254883520110416411,1,1,2),(346217,8,227413060017564545,1,1,3),(346223,8,96463098375342887,1,1,1),(346259,8,210913187546715923,1,1,1),(346303,8,337090085039401303,1,1,3),(346309,8,220202640513068245,1,1,3),(346337,8,296406711923615753,1,1,2),(346349,8,147456088663912301,1,1,1),(346369,8,378858171514857193,1,1,1),(346373,8,238731953375057045,1,1,1),(346393,8,53478801743796049,1,1,1),(346397,8,572317766904346685,1,1,1),(346399,8,684420018685803511,1,1,2),(346429,8,27691553238911005,1,1,1),(346433,8,730659455863045289,1,0,0),(346439,8,331835492572757327,1,1,1),(346447,8,553757007106676551,1,1,1),(346453,8,258224926865093701,1,1,2),(346547,8,469947809761345523,1,1,1),(346553,8,390162723107690417,1,1,1),(346559,8,37473557998117463,1,1,1),(346589,8,162401987357664125,1,1,1),(346607,8,391989364583858087,1,1,1),(346639,8,123755773936729735,1,1,1),(346649,8,166406986647309905,1,1,1),(346657,8,668311644009997513,1,1,1),(346667,8,391684835876786747,1,1,1),(346699,8,4856101148259355,1,1,4),(346763,8,268140160148164571,1,1,1),(346793,8,657369703235887937,1,1,1),(346849,8,681558557930354185,1,1,1),(346867,8,242659700609219251,1,1,1),(346873,8,22944910443505777,1,1,2),(346877,8,652942629609950813,1,1,1),(346903,8,446938828771620607,1,1,2),(346933,8,152997048468439141,1,1,1),(346939,8,596376133832196907,1,1,1),(346943,8,559041261937153751,1,1,2),(347003,8,664639501739114219,1,1,1),(347057,8,70407445050955193,1,1,1),(347059,8,257110229423541235,1,1,5),(347063,8,438218739552025439,1,1,1),(347069,8,497615489622248861,1,1,2),(347099,8,547967532523251851,1,1,2),(347129,8,360195044369446769,1,1,1),(347143,8,443749469636684431,1,1,2),(347167,8,334930411548076279,1,1,2),(347177,8,651182780388689345,1,1,1),(347183,8,109119221005226855,1,1,1),(347197,8,585887335162074397,1,0,0),(347227,8,54583731551911435,1,1,3),(347233,8,16271564215482505,1,1,13),(347239,8,226207627588110127,1,1,2),(347287,8,37991361470273407,1,1,2),(347297,8,513970280824454729,1,1,2),(347317,8,588930489519647461,1,1,1),(347329,8,438104888449273129,1,1,2),(347359,8,289663220992757815,1,1,1),(347437,8,526009961312893741,1,1,2),(347443,8,645226036282769011,1,0,0),(347489,8,671833749066403721,1,0,0),(347513,8,485024340113553905,1,1,1),(347519,8,665527378948713623,1,1,1),(347533,8,30930008606747341,1,1,2),(347539,8,638150486473778707,1,0,0),(347563,8,375460949841165499,1,1,1),(347587,8,509524261382465251,1,1,2),(347609,8,239865626764288145,1,1,3),(347629,8,235144125399255661,1,1,2),(347707,8,708819000889196587,1,0,0),(347717,8,237656152247683925,1,1,1),(347729,8,1020597812093465,1,1,1),(347759,8,608666681667821351,1,1,2),(347773,8,614921952180047581,1,0,0),(347779,8,559107043747543075,1,1,1),(347813,8,460986606350515445,1,1,1),(347849,8,478735911178809377,1,1,2),(347899,8,514226548049998699,1,1,2),(347933,8,25534688840306237,1,1,1),(347959,8,395796870256144351,1,1,2),(347969,8,629988363924915881,1,0,0),(347983,8,41709102220987207,1,1,2),(347987,8,167777871314328659,1,1,1),(347989,8,622602499995512389,1,0,0),(347993,8,729017867080373009,1,0,0),(348017,8,596761468204102649,1,0,0),(348043,8,562545418497395419,1,0,0),(348053,8,238701232763125253,1,1,1),(348077,8,73918059598706861,1,1,1),(348149,8,637801689281110949,1,0,0),(348163,8,297234994009334947,1,1,1),(348217,8,495528023335851313,1,1,2),(348239,8,221127576051740231,1,1,2),(348247,8,349745113910086591,1,1,2),(348253,8,440459316476574973,1,1,1),(348259,8,359351156349768259,1,1,2),(348269,8,409614942016871405,1,1,1),(348287,8,195561760864280471,1,1,2),(348323,8,115524936913141763,1,1,1),(348353,8,435319198032275753,1,1,1),(348367,8,515296477550534599,1,1,2),(348389,8,261828378631188149,1,1,1),(348407,8,174455774122184735,1,1,1),(348437,8,176596078429161605,1,1,1),(348443,8,281045609770158923,1,1,1),(348457,8,372057136404357313,1,1,2),(348463,8,697066105246046311,1,0,0),(348487,8,260006358945123151,1,1,2),(348527,8,318227135379541031,1,1,1),(348547,8,204781686286009123,1,1,1),(348553,8,513499236844358497,1,1,1),(348563,8,55952187526664723,1,1,3),(348583,8,608524819400268271,1,0,0),(348617,8,124818837070910753,1,1,1),(348637,8,647345210605955965,1,0,0),(348709,8,568208927335363957,1,0,0),(348739,8,288804050071982179,1,1,2),(348757,8,573061886327588677,1,0,0),(348779,8,706911688725512699,1,0,0),(348827,7,283741871612973515,1,1,4),(348833,7,281456558309361737,1,1,1),(348883,7,396357729732093139,1,1,2),(348889,7,688537138420396945,1,1,3),(348917,7,333126036925860005,1,1,1),(348919,7,338764725567883807,1,1,1),(348949,7,196258459658316421,1,1,2),(348989,7,126417624781309469,1,1,1),(349039,7,668377949235507751,1,0,0),(349043,7,671321910059227187,1,0,0),(349079,7,355540097721250943,1,1,1),(349093,7,275345841561123829,1,1,2),(349099,7,83083048156588219,1,1,2),(349109,7,387980984545710053,1,1,3),(349177,7,91673154697734001,1,1,1),(349183,7,5532512093531671,1,1,2),(349187,7,563111313900232355,1,1,1),(349199,7,227043679326481031,1,1,1),(349303,7,346303951813926559,1,1,2),(349313,7,405817046834933609,1,1,2),(349337,7,200698780236279761,1,1,1),(349369,7,142266341818031281,1,1,2),(349373,7,496254683248414877,1,1,1),(349379,7,425361888730576355,1,1,1),(349387,7,208088817338640283,1,1,1),(349397,7,638368969461522629,1,0,0),(349403,7,675204211993964939,1,0,0),(349409,7,264194319842868233,1,1,6),(349423,7,696714689619900583,1,0,0),(349477,7,721916137386331765,1,0,0),(349493,7,698783380437410405,1,0,0),(349499,7,720293321969354027,1,0,0),(349507,7,45398001339528547,1,1,2),(349519,7,371747385251561287,1,1,1),(349529,7,43599722236427537,1,1,2),(349579,7,329659426170620635,1,1,3),(349589,7,205093095371335685,1,1,1),(349603,7,136997784110960899,1,1,1),(349663,7,416419916064452407,1,1,1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block10Good : pmScan2PackedBench313163Block10.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(349667,7,396375329041335491,1,1,1),(349697,7,265981878594621929,1,1,1),(349709,7,520999103376533069,1,1,1),(349717,7,557438046630608773,1,1,1),(349729,7,577197427865516233,1,1,3),(349753,7,502869218701422385,1,1,1),(349759,7,711358933319820247,1,0,0),(349787,7,215945373033598475,1,1,3),(349793,7,193995529563790985,1,1,1),(349813,7,446907749934602533,1,1,1),(349829,7,508792402577448725,1,1,1),(349837,7,656192742264947149,1,0,0),(349849,7,226075933873853905,1,1,1),(349907,7,170160063703440083,1,1,2),(349913,7,724095604059035537,1,0,0),(349919,7,166784232155772983,1,1,1),(349927,7,69328099289376943,1,1,1),(349933,7,564905334667523437,1,1,2),(349939,7,89870434190320819,1,1,2),(349949,7,29483406805423709,1,1,2),(349963,7,103856091640233307,1,1,1),(349967,7,128030572511688071,1,1,1),(350003,7,330473256992891507,1,1,2),(350033,7,26392404054515993,1,1,1),(350039,7,575405743832723135,1,0,0),(350087,7,724298090053332239,1,0,0),(350089,7,446591279073017185,1,1,5),(350093,7,139855564573763789,1,1,2),(350107,7,299443133803446475,1,1,3),(350137,7,353785976773810609,1,1,2),(350159,7,618387763913880263,1,0,0),(350179,7,96229486237989571,1,1,2),(350213,7,250132748131054997,1,1,2),(350219,7,594974966795536475,1,0,0),(350237,7,450317140517422397,1,1,2),(350249,7,42707229149915585,1,1,1),(350257,7,189219905500431673,1,1,1),(350293,7,179749250014943557,1,1,2),(350347,7,430068158467668955,1,1,3),(350377,7,452268389975293249,1,1,2),(350423,7,115786666181150015,1,1,3),(350429,7,602550476023311485,1,0,0),(350437,7,360539980754167477,1,1,2),(350443,7,579863262263306107,1,0,0),(350447,7,727108285745399975,1,0,0),(350453,7,531521893965026981,1,0,0),(350459,7,325769977847752043,1,1,1),(350503,7,97377994579390063,1,1,6),(350549,7,430952567243863109,1,1,1),(350563,7,214193947387879747,1,1,1),(350587,7,497806151835422443,1,1,1),(350593,7,148033423846498921,1,1,1),(350629,7,111954789045333493,1,1,4),(350657,7,404832296539109417,1,1,2),(350663,7,248566862190339791,1,1,1),(350677,7,636539458554215365,1,0,0),(350699,7,314842920952236155,1,1,1),(350719,7,41668252284924439,1,1,2),(350737,7,123894490341607513,1,1,2),(350747,7,98327532492706379,1,1,1),(350767,7,266885909907358567,1,1,1),(350783,7,723466301623671767,1,0,0),(350789,7,155574468485384021,1,1,2),(350803,7,109355355908127571,1,1,2),(350809,7,533624660544923665,1,1,1),(350843,7,246439591272985067,1,1,1),(350887,7,348589164704884975,1,1,1),(350899,7,224829619693660915,1,1,3),(350947,7,580753623406338499,1,0,0),(350963,7,29727791047666355,1,1,6),(350989,7,272727514774417741,1,1,2),(351047,7,16194902899244879,1,1,1),(351053,7,39181468090850573,1,1,3),(351059,7,379397363487143507,1,1,2),(351077,7,586202319487438901,1,0,0),(351097,7,162393816330886129,1,1,2),(351133,7,663992944447780285,1,0,0),(351157,7,660138243483602917,1,0,0),(351179,7,298418732381452955,1,1,3),(351217,7,391639803959501689,1,1,2),(351223,7,321075023417101087,1,1,2),(351229,7,722527115656286557,1,0,0),(351257,7,314019900276116561,1,1,1),(351259,7,597338778918751819,1,0,0),(351269,7,235118316286254965,1,1,3),(351287,7,328147338001693919,1,1,1),(351293,7,74810895322732829,1,1,2),(351343,7,354186298854132007,1,1,2),(351347,7,606395003922281267,1,0,0),(351383,7,194921460952034687,1,1,2),(351397,7,43087247611051765,1,1,3),(351413,7,350332897316649701,1,1,1),(351437,7,321132704162933645,1,1,1),(351469,7,534895188619236205,1,0,0),(351479,7,412703919779043359,1,1,1),(351497,7,654126401973709793,1,0,0),(351503,7,717518276435409287,1,0,0),(351517,7,670830001611082813,1,0,0),(351529,7,14812259037902017,1,1,2),(351563,7,48133700671936283,1,1,5),(351587,7,317295584888416067,1,1,2),(351599,7,367418669375349287,1,1,2),(351643,7,59130511278577867,1,1,2),(351707,7,250439617834889867,1,1,2),(351727,7,7040023830228391,1,1,2),(351733,7,310129165174066597,1,1,2),(351749,7,316477146055720853,1,1,1),(351763,7,688959166768160659,1,0,0),(351773,7,56033791380927293,1,1,1),(351803,7,426008977374295595,1,0,0),(351829,7,153280803019022149,1,1,2),(351847,7,456644968785724207,1,0,0),(351859,7,360187750862613811,1,1,2),(351887,7,613463484123965447,1,0,0),(351913,7,682388062504550209,1,0,0),(351929,7,175805167758822065,1,1,3),(351959,7,699408688723539263,1,0,0),(352007,7,276299244827545487,1,1,1),(352043,7,676042859768064827,1,0,0),(352049,7,595358543169881657,1,0,0),(352057,7,231385148435977777,1,1,2),(352069,7,150812599506018901,1,1,2),(352097,7,135532055495085449,1,1,2),(352109,7,322711243671947501,1,1,1),(352123,7,650037778343213803,1,0,0),(352133,7,644458987137073685,1,0,0),(352193,7,657680377221677609,1,0,0),(352217,7,163120002118170257,1,1,1),(352229,7,721300506291365813,1,0,0),(352237,7,47397613025691757,1,1,1),(352249,7,217284739830168433,1,1,1),(352267,7,569261322858564187,1,0,0),(352273,7,450315786262757977,1,0,0),(352309,7,462243476248153957,1,0,0),(352327,7,623091230440757839,1,0,0),(352333,7,542490349454705677,1,0,0),(352349,7,89769380676846845,1,1,1),(352357,7,421560015315594037,1,0,0),(352369,7,507326440985299705,1,0,0),(352399,7,216872328060811783,1,1,3),(352403,7,478479301372519187,1,0,0),(352459,7,744382681360138651,1,0,0),(352483,7,445678525303623619,1,0,0),(352489,7,356470122767816449,1,0,0),(352523,7,51527267820838235,1,1,1),(352543,7,305052414782837239,1,1,2),(352579,7,525358426081901923,1,0,0),(352589,7,298737371900376845,1,1,6),(352607,7,494371984170267575,1,0,0),(352637,7,708005295311733725,1,0,0),(352739,7,409356934673902787,1,1,1),(352753,7,453814264833883513,1,0,0),(352757,7,63592483192471973,1,1,1),(352813,7,476601477096710701,1,0,0),(352817,7,457927744661855033,1,0,0),(352819,7,39917781437238643,1,1,3),(352837,7,535441104405695317,1,0,0),(352853,7,649744115788286789,1,0,0),(352867,7,20345269858838083,1,1,1),(352883,7,242639141815258931,1,1,2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block11Good : pmScan2PackedBench313163Block11.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(352909,7,497131806832348621,1,0,0),(352939,7,560475657137319355,1,0,0),(352949,7,578337033803634917,1,0,0),(352973,7,331142545180011917,1,1,1),(353047,7,453690819019207423,1,0,0),(353057,7,729322201794880457,1,0,0),(353069,7,651209014264628525,1,0,0),(353099,7,627944158891612955,1,0,0),(353117,7,90437969325014525,1,1,1),(353147,7,89213158353297131,1,1,1),(353149,7,650331806757047773,1,0,0),(353173,7,509239583458492933,1,0,0),(353237,7,668002257708348869,1,0,0),(353293,7,244399189391529037,1,1,1),(353317,7,494208831948781429,1,0,0),(353329,7,441765405792921913,1,0,0),(353359,7,692315854767085639,1,0,0),(353429,7,697195517591755013,1,0,0),(353443,7,385955491447025155,1,1,3),(353453,7,153013866170125229,1,1,1),(353489,7,577611488004188057,1,0,0),(353527,7,22717726470524959,1,1,1),(353567,7,285204603521598455,1,1,1),(353603,6,609546567767654243,1,0,0),(353629,6,615657219853161469,1,0,0),(353653,6,522951993662249509,1,0,0),(353657,6,252656129948000753,1,1,1),(353677,6,223170030732338893,1,1,2),(353687,6,452204865232368767,1,1,2),(353699,6,617634887484659459,1,0,0),(353737,6,335239199941583137,1,1,1),(353747,6,649882633351190483,1,0,0),(353777,6,624712647310166393,1,0,0),(353783,6,613892191358728991,1,0,0),(353797,6,247610824750611349,1,1,1),(353807,6,595995461855380103,1,0,0),(353813,6,444787675201080197,1,0,0),(353819,6,99099299389778507,1,1,1),(353833,6,255921336283356097,1,1,1),(353867,6,268549651970279963,1,1,2),(353897,6,566118171700514177,1,0,0),(353917,6,359740313921148637,1,1,2),(353929,6,663356311058763361,1,0,0),(353939,6,533366350272551699,1,0,0),(354007,6,434323241952924991,1,1,2),(354023,6,1452743723745455,1,1,1),(354037,6,592105270401959077,1,0,0),(354043,6,701001847742376811,1,0,0),(354073,6,80130406706000209,1,1,2),(354097,6,147575489161936441,1,1,2),(354139,6,597372535512492811,1,0,0),(354143,6,257398764146153399,1,1,1),(354149,6,447748383145629749,1,1,1),(354163,6,496421776734513715,1,0,0),(354169,6,501169029312784369,1,0,0),(354209,6,258584145561021257,1,1,1),(354247,6,57019787568203983,1,1,2),(354253,6,340456788139592845,1,1,4),(354259,6,326847841344716755,1,1,1),(354307,6,279260223807587491,1,1,2),(354317,6,608362979878493261,1,0,0),(354323,6,535352023845156755,1,0,0),(354329,6,720279409729740881,1,0,0),(354337,6,712835495301715657,1,0,0),(354353,6,422622166932776249,1,1,2),(354373,6,730124482480161109,1,0,0),(354377,6,447016839456060065,1,0,0),(354443,6,633380797156386779,1,0,0),(354463,6,548371091590960759,1,0,0),(354469,6,596830401237962485,1,0,0),(354479,6,211884675707989223,1,1,1),(354533,6,188443929445822133,1,1,1),(354539,6,28114008731080571,1,1,1),(354553,6,82623535243917937,1,1,2),(354587,6,2344254681245003,1,1,2),(354619,6,58157009843511595,1,1,1),(354643,6,741552933014048851,1,0,0),(354647,6,281160593034803903,1,1,1),(354667,6,271018310567845627,1,1,2),(354689,6,696560441373315689,1,0,0),(354703,6,444834718704931591,1,0,0),(354727,6,521119996407358447,1,0,0),(354737,6,665330306555754425,1,0,0),(354743,6,21135270540932447,1,1,2),(354763,6,2163621680040091,1,1,1),(354779,6,549495408248312459,1,0,0),(354799,6,27182117796510631,1,1,1),(354829,6,317485319094676045,1,1,3),(354833,6,21448461230573657,1,1,1),(354839,6,542075294892331007,1,0,0),(354847,6,370876697310253303,1,1,1),(354869,6,297155421296599397,1,1,1),(354877,6,544945427988525853,1,0,0),(354883,6,273309126967641187,1,1,2),(354953,6,298859352362093153,1,1,1),(354973,6,685667777713753789,1,0,0),(354983,6,102970107927377135,1,1,4),(354997,6,451284483133901029,1,0,0),(355007,6,9801623024404823,1,1,1),(355009,6,11039444969619241,1,1,2),(355037,6,45752827518853757,1,1,1),(355039,6,91556139287989303,1,1,5),(355049,6,82810770675158273,1,1,1),(355057,6,34525635132251257,1,1,2),(355063,6,271155277697063455,1,1,3),(355073,6,510462973384307945,1,0,0),(355087,6,449596472585343367,1,0,0),(355093,6,28169591883582085,1,1,5),(355099,6,642071338823115595,1,0,0),(355109,6,100525684894364789,1,1,2),(355193,6,43921258195119089,1,1,1),(355297,6,325421346424188169,1,1,2),(355339,6,598647606976694875,1,0,0),(355343,6,698882982380412551,1,0,0),(355379,6,570116427991757171,1,0,0),(355417,6,466346355579381265,1,0,0),(355427,6,678632961429457475,1,0,0),(355457,6,678308421122463593,1,0,0),(355463,6,27199246066228751,1,1,1),(355483,6,536462060854692811,1,0,0),(355499,6,49906393150453691,1,1,2),(355507,6,427443830132264179,1,0,0),(355513,6,553949034356577457,1,0,0),(355519,6,29354175403843927,1,1,2),(355529,6,649441898166811169,1,0,0),(355549,6,555670250548815997,1,0,0),(355609,6,724693576266478417,1,0,0),(355633,6,178771987733739577,1,1,1),(355669,6,692201698759410757,1,0,0),(355679,6,654540888042069431,1,0,0),(355697,6,341144109500818937,1,0,0),(355717,6,268986068614669333,1,1,2),(355723,6,337648813680423643,1,1,1),(355753,6,261969945737406529,1,1,2),(355763,6,610888510236231155,1,0,0),(355777,6,753546589491086377,1,0,0),(355799,6,264909849823179839,1,1,1),(355819,6,7300984276235899,1,1,2),(355847,6,568432553910045839,1,0,0),(355913,6,274672658071385249,1,1,1),(355933,6,531327471672230653,1,0,0),(355939,6,427770803445966403,1,0,0),(355967,6,4634376639472535,1,1,3),(355969,6,214104084744226153,1,1,1),(356023,6,38710115800865887,1,1,2),(356039,6,73801309162337231,1,1,1),(356093,6,486310656532574813,1,0,0),(356113,6,167237277719841625,1,1,4),(356123,6,463352542138301771,1,0,0),(356129,6,496857003019376585,1,0,0),(356137,6,345517081292296897,1,1,1),(356143,6,543155067009747559,1,0,0),(356173,6,137096379394786573,1,1,3),(356197,6,273758657467824181,1,1,2),(356219,6,512950712698485995,1,0,0),(356243,6,25192839252903443,1,1,4),(356263,6,501574068221259247,1,0,0),(356299,6,119416855623411355,1,1,6),(356327,6,94191945794497967,1,1,2),(356333,6,450628702341065837,1,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block12Good : pmScan2PackedBench313163Block12.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(356387,6,642665367330240131,1,0,0),(356443,6,564838738885621771,1,0,0),(356449,6,82487271447213193,1,1,1),(356453,6,589871811275333429,1,0,0),(356467,6,382938582516752179,1,0,0),(356479,6,259419359124861847,1,1,2),(356509,6,175912880380331197,1,1,2),(356549,6,69170423191703765,1,1,3),(356563,6,340030960844696275,1,0,0),(356579,6,184662924657102275,1,1,1),(356647,6,366647049588654703,1,0,0),(356663,6,382770598868334047,1,0,0),(356737,6,727332216586373737,1,0,0),(356803,6,60129493003295971,1,1,2),(356869,6,305661070087606165,1,1,10),(356887,6,331385599999920127,1,0,0),(356893,6,119563580811034429,1,1,2),(356927,6,385969131911796695,1,0,0),(356929,6,107701207456672681,1,1,2),(356933,6,580942978833382229,1,0,0),(356947,6,588588396095992147,1,0,0),(356969,6,712871913935387009,1,0,0),(356989,6,386139053852510941,1,0,0),(356999,6,527622681390901775,1,0,0),(357047,6,393660293828470367,1,0,0),(357073,6,177732002572474777,1,1,2),(357079,6,396775292840121151,1,0,0),(357083,6,38251965490377611,1,1,1),(357103,6,628325034138976423,1,0,0),(357107,6,299752912235437235,1,0,0),(357109,6,47990356570734757,1,1,2),(357139,6,192118873708094611,1,1,2),(357179,6,69038656458247979,1,1,1),(357229,6,369515581087523053,1,0,0),(357263,6,660491023122822407,1,0,0),(357283,6,40152368483916547,1,1,2),(357293,6,692199029463045293,1,0,0),(357319,6,640475974219201231,1,0,0),(357349,6,340982693264266165,1,0,0),(357353,6,422233064270832641,1,0,0),(357359,6,651967526069052839,1,0,0),(357377,6,105139584162300905,1,1,1),(357389,6,103510406862821453,1,1,1),(357437,6,342732430686359837,1,0,0),(357473,6,655371941467041929,1,0,0),(357503,6,332765207161640855,1,0,0),(357509,6,294645934797159701,1,0,0),(357517,6,328846462289274829,1,0,0),(357559,6,636937494895101535,1,0,0),(357563,6,85844491593612203,1,1,3),(357583,6,60475531828357063,1,1,4),(357587,6,43042802123312339,1,1,1),(357593,6,756675368782289297,1,0,0),(357613,6,225989269211164525,1,1,3),(357619,6,544083799582185139,1,0,0),(357649,6,376153330403587417,1,0,0),(357653,6,220247173229688965,1,1,3),(357667,6,65469323076624259,1,1,1),(357677,6,697096028921471789,1,0,0),(357683,6,625905444184500851,1,0,0),(357689,6,637174171515111473,1,0,0),(357703,6,331753584186932047,1,0,0),(357727,6,259607812542869431,1,1,2),(357733,6,365007468104826421,1,0,0),(357737,6,220751152150576769,1,1,2),(357739,6,391019420544340219,1,0,0),(357767,6,346984205339034383,1,0,0),(357779,6,62644642661988371,1,1,1),(357787,6,575119409404576459,1,0,0),(357793,6,715308999050906953,1,0,0),(357809,6,478903673053514681,1,0,0),(357817,6,574963220665281457,1,0,0),(357823,6,673719167810116183,1,0,0),(357829,6,486304865208541141,1,0,0),(357839,6,119360110259006663,1,1,4),(357859,6,332141729235385027,1,0,0),(357913,6,401940329115048529,1,0,0),(357977,6,540160072356670481,1,0,0),(357983,6,537556403279000759,1,0,0),(357989,6,45138712351392053,1,1,1),(357997,6,508971594485259757,1,0,0),(358069,6,184701968335002853,1,1,3),(358073,6,53280635017734833,1,1,1),(358103,6,6131003554401599,1,1,2),(358109,6,326127750179228285,1,0,0),(358153,6,100541156526225889,1,1,1),(358157,6,26311216409274701,1,1,2),(358159,6,533282580765791623,1,0,0),(358213,6,673013749328402005,1,0,0),(358223,6,374395105728338759,1,0,0),(358229,6,551518284827526725,1,0,0),(358243,6,643661666940198211,1,0,0),(358273,6,192341310523970665,1,1,3),(358277,6,195499542405867029,1,1,1),(358279,6,292060479822351631,1,0,0),(358297,6,132749544807800017,1,1,1),(358313,6,603709433033584193,1,0,0),(358327,6,7203433298414431,1,1,1),(358349,6,221802344104752269,1,0,0),(358417,6,419960173679131225,1,0,0),(358427,6,456467832980481611,1,0,0),(358447,6,57820386480472423,1,1,2),(358459,6,302578922189753899,1,0,0),(358483,6,10332611243295571,1,1,2),(358487,6,520223997919127999,1,0,0),(358573,6,343683530848385965,1,0,0),(358607,6,9443544519073223,1,1,2),(358613,6,215047812995460293,1,0,0),(358637,6,223763372497141613,1,1,2),(358669,6,359122396313560909,1,0,0),(358697,6,203528923067429057,1,0,0),(358703,6,179037943469304935,1,1,3),(358727,6,466988133281096015,1,0,0),(358733,6,176676538972049165,1,1,1),(358747,6,609283022598973195,1,0,0),(358769,6,462799968322005497,1,0,0),(358783,6,207168420723798679,1,1,1),(358829,6,720160435645644461,1,0,0),(358847,6,747058236310900823,1,0,0),(358859,6,536052452312650907,1,0,0),(358867,6,29201458417991635,1,1,1),(358879,6,639649561493922103,1,0,0),(358903,6,212992772769029407,1,0,0),(358907,6,298194415534531691,1,0,0),(358909,6,395874772841802589,1,0,0),(358973,6,65227827412934429,1,1,1),(358979,6,74919092624248931,1,1,1),(358987,6,92663125737743899,1,1,2),(358993,6,583709105497708057,1,0,0),(358999,6,469152578444691391,1,0,0),(359027,6,349041950666743091,1,0,0),(359063,6,76833738827537279,1,1,1),(359069,6,411551120963940029,1,0,0),(359137,6,175734889212610057,1,1,2),(359147,6,446227524336439163,1,0,0),(359153,6,168071384866364537,1,1,1),(359167,6,377722636001735959,1,0,0),(359207,6,266000033286332015,1,0,0),(359209,6,264616329872494273,1,0,0),(359243,6,60712028911913243,1,1,1),(359263,6,472762759803238327,1,0,0),(359267,6,573550841282969411,1,0,0),(359279,6,115664057997699623,1,1,4),(359299,6,179643116083861795,1,0,0),(359323,6,499969869288440011,1,0,0),(359327,6,262452339545723255,1,0,0),(359357,6,640785839531701661,1,0,0),(359377,6,334452138030094489,1,0,0),(359389,6,290895325435887997,1,0,0),(359407,6,224780670392954791,1,0,0),(359417,6,460051954778496881,1,0,0),(359449,6,130388577932889169,1,1,1),(359477,6,695317831447607141,1,0,0),(359483,6,471792936218968619,1,0,0),(359509,6,82378609541407045,1,1,3),(359539,6,381781194495434035,1,0,0),(359587,6,529508129204371459,1,0,0),(359599,6,179281892298357991,1,1,2),(359657,6,328870327908819713,1,0,0),(359663,6,216519433834580135,1,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block13Good : pmScan2PackedBench313163Block13.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(359713,6,541870942238841289,1,0,0),(359719,6,326544003515084911,1,0,0),(359747,6,11756936777665379,1,1,1),(359753,6,358933674342696353,1,0,0),(359767,5,68794582528225471,1,1,2),(359783,5,613372955790088751,1,0,0),(359837,5,571387746513788861,1,0,0),(359869,5,545536102007922589,1,0,0),(359897,5,37883187385501841,1,1,1),(359929,5,74671644823610737,1,1,1),(359987,5,681349970201570675,1,0,0),(360007,5,619978125537976399,1,0,0),(360023,5,415383208372882367,1,0,0),(360037,5,749328342345008437,1,0,0),(360049,5,299684136604417273,1,1,3),(360089,5,547563389958831569,1,0,0),(360163,5,469741828607828419,1,0,0),(360167,5,178814227499276975,1,1,1),(360169,5,413198196470829313,1,0,0),(360187,5,135437167116396907,1,1,1),(360197,5,118116225905730197,1,1,1),(360223,5,756619312351054327,1,0,0),(360229,5,566023821404944501,1,0,0),(360257,5,634807093235816105,1,0,0),(360287,5,661341424775589815,1,0,0),(360289,5,103183895810084233,1,1,9),(360293,5,214815382841770037,1,0,0),(360317,5,513481368456197597,1,0,0),(360323,5,3285336507889955,1,1,1),(360337,5,737532285286971097,1,0,0),(360407,5,450817740731155007,1,0,0),(360439,5,63363703354570015,1,1,4),(360457,5,949141514844385,1,1,5),(360497,5,422422331552103737,1,0,0),(360509,5,33780949230716189,1,1,1),(360589,5,703201221319727053,1,0,0),(360593,5,406276474177723865,1,0,0),(360637,5,135785152016634013,1,1,2),(360649,5,390641106485777953,1,0,0),(360653,5,403299165455913869,1,0,0),(360749,5,263427669515286317,1,0,0),(360769,5,401149684142294185,1,0,0),(360779,5,464594394463324955,1,0,0),(360803,5,695341860786730307,1,0,0),(360817,5,147326565410857465,1,1,3),(360827,5,755483291989284587,1,0,0),(360853,5,235986498989336581,1,0,0),(360863,5,480293490433914743,1,0,0),(360869,5,553180737503166965,1,0,0),(360947,5,707285736225023411,1,0,0),(360953,5,631271940814082417,1,0,0),(360959,5,363469229758709783,1,0,0),(360979,5,260941665667622803,1,0,0),(360989,5,545735062644598589,1,0,0),(361003,5,430180205784115771,1,0,0),(361013,5,31345867659192677,1,1,1),(361069,5,516686266714208749,1,0,0),(361093,5,491056074100176661,1,0,0),(361183,5,492298084887266359,1,0,0),(361213,5,168346595719353949,1,1,2),(361217,5,202581427039952105,1,0,0),(361219,5,195556532085667747,1,1,2),(361223,5,170534164454161295,1,1,1),(361237,5,385776625405398661,1,0,0),(361279,5,683770602771424471,1,0,0),(361337,5,624844778180596721,1,0,0),(361349,5,585199426946590229,1,0,0),(361357,5,629139543254148301,1,0,0),(361363,5,53083022570472979,1,1,1),(361373,5,239730168036942269,1,0,0),(361409,5,668334529388527145,1,0,0),(361433,5,265592642714735249,1,0,0),(361447,5,369128189497223599,1,0,0),(361463,5,516245874985502495,1,0,0),(361469,5,592816912599627101,1,0,0),(361499,5,737158944098651723,1,0,0),(361507,5,226361859858471043,1,0,0),(361549,5,23894116572837901,1,1,1),(361577,5,552870283465942913,1,0,0),(361637,5,328496424222632693,1,0,0),(361643,5,113475252182093243,1,1,1),(361679,5,19172142978742727,1,1,1),(361687,5,320521522190558527,1,0,0),(361723,5,474654388134621547,1,0,0),(361727,5,387916862038269719,1,0,0),(361763,5,353906337251411843,1,0,0),(361769,5,1062495316821185,1,1,1),(361793,5,251442397543456937,1,0,0),(361799,5,55613436195358031,1,1,1),(361807,5,299945849638416199,1,0,0),(361843,5,622293462405987379,1,0,0),(361877,5,533795739065084933,1,0,0),(361903,5,344010868360745959,1,0,0),(361909,5,331356609789772261,1,0,0),(361919,5,112701458923814999,1,1,1),(361927,5,465193457526765775,1,0,0),(361967,5,238715634116884391,1,1,1),(361973,5,24491053863160229,1,1,1),(361979,5,107898054307339883,1,1,1),(361993,5,54245220130501345,1,1,3),(362003,5,320064780950871443,1,0,0),(362053,5,19485354163375957,1,1,1),(362059,5,459154293447192091,1,0,0),(362093,5,330775042989012461,1,0,0),(362099,5,337703874429228851,1,0,0),(362107,5,218505396193321963,1,0,0),(362137,5,294259681300256209,1,0,0),(362143,5,369158048532485239,1,0,0),(362147,5,625572292436501507,1,0,0),(362177,5,491100217193693993,1,0,0),(362203,5,150775594733717899,1,1,1),(362213,5,492534230914306229,1,0,0),(362233,5,458152457459858545,1,0,0),(362303,5,40860421899791063,1,1,1),(362309,5,112984034989015637,1,1,1),(362333,5,757790456692347389,1,0,0),(362339,5,572753875429663043,1,0,0),(362347,5,520459056102680827,1,0,0),(362353,5,289887332591688697,1,0,0),(362357,5,85137294668164133,1,1,1),(362393,5,661130830951247057,1,0,0),(362407,5,461410505203811311,1,0,0),(362429,5,391238111757272477,1,0,0),(362443,5,542394110371074715,1,0,0),(362449,5,314105308930702489,1,0,0),(362459,5,117008564152924811,1,1,2),(362473,5,245232665383409665,1,0,0),(362569,5,103980615980962465,1,1,1),(362599,5,493468419112648495,1,0,0),(362633,5,424254865234207841,1,0,0),(362693,5,399017132011701461,1,0,0),(362707,5,369662182330368211,1,0,0),(362717,5,27042985665088637,1,1,2),(362723,5,236341880648724419,1,0,0),(362743,5,326181923776699423,1,0,0),(362753,5,747550444581644009,1,0,0),(362759,5,201552551532239759,1,0,0),(362863,5,451436942268213799,1,0,0),(362903,5,102008695137077375,1,1,1),(362927,5,116130429840996839,1,1,2),(362953,5,713867181422269729,1,0,0),(362969,5,396832018419328145,1,0,0),(362977,5,749622690410331913,1,0,0),(362983,5,234181012671737263,1,0,0),(362987,5,238976259227454587,1,0,0),(363017,5,52994600747665121,1,1,1),(363019,5,214985937791798875,1,0,0),(363037,5,647722076179415869,1,0,0),(363043,5,279100902059344003,1,0,0),(363047,5,631376339336630639,1,0,0),(363059,5,492358571688691571,1,0,0),(363067,5,696444177515857963,1,0,0),(363149,5,614907584606798285,1,0,0),(363157,5,743258760359644933,1,0,0),(363173,5,147382619734496501,1,0,0),(363179,5,456465178627366331,1,0,0),(363199,5,632210201536255831,1,0,0),(363257,5,104666841199042673,1,0,0),(363269,5,763802631252073109,1,0,0),(363277,5,746592981565158733,1,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block14Good : pmScan2PackedBench313163Block14.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(363313,5,330008475023649337,1,0,0),(363317,5,9170439509999717,1,1,1),(363359,5,501575459258606519,1,0,0),(363367,5,601515379196116015,1,0,0),(363373,5,19652158008039661,1,1,2),(363379,5,258610461749109811,1,0,0),(363397,5,472679900849531413,1,0,0),(363403,5,504914928948448987,1,0,0),(363437,5,508799157765445805,1,0,0),(363439,5,567846072918345703,1,0,0),(363463,5,96723792145397455,1,0,0),(363523,5,277163241815209123,1,0,0),(363529,5,133729885924197601,1,1,2),(363533,5,148998773205461069,1,0,0),(363557,5,238136491518028661,1,0,0),(363569,5,763318018065019193,1,0,0),(363577,5,709751488757676337,1,0,0),(363589,5,305970505094426965,1,0,0),(363619,5,618142426449822787,1,0,0),(363659,5,546317080876952027,1,0,0),(363677,5,378941935360412861,1,0,0),(363683,5,391092370879408643,1,0,0),(363719,5,546328740285510095,1,0,0),(363757,5,237175351713550189,1,0,0),(363767,5,45422395079687711,1,1,1),(363773,5,132189840033726557,1,0,0),(363799,5,532735042735802623,1,0,0),(363809,5,135257881628379593,1,0,0),(363829,5,77275074902170213,1,1,1),(363887,5,741042961533687335,1,0,0),(363947,5,76820403899086523,1,1,2),(363949,5,29680833268129453,1,1,1),(363967,5,644161015634779735,1,0,0),(363977,5,610695572066720033,1,0,0),(363989,5,47367014652298181,1,1,1),(364027,5,649936726374084715,1,0,0),(364069,5,705487403522580853,1,0,0),(364073,5,626322070664686529,1,0,0),(364079,5,663072479556234599,1,0,0),(364103,5,204862032598363727,1,0,0),(364129,5,716499452166964873,1,0,0),(364187,5,316543144588608971,1,0,0),(364193,5,482311634698882121,1,0,0),(364213,5,157372191933742309,1,0,0),(364223,5,647384534845373783,1,0,0),(364289,5,422109404395794665,1,0,0),(364313,5,351366298678307153,1,0,0),(364333,5,560007261100529965,1,0,0),(364349,5,10572244280464925,1,1,1),(364373,5,5713670581392965,1,1,1),(364417,5,761983117705722985,1,0,0),(364423,5,679213920753156367,1,0,0),(364433,5,246418318620026585,1,0,0),(364447,5,173197918208716663,1,0,0),(364459,5,274694458528542907,1,0,0),(364499,5,737006163584566739,1,0,0),(364513,5,658785588432414985,1,0,0),(364523,5,210238695367583867,1,0,0),(364537,5,672631731514721137,1,0,0),(364543,5,416230020882149911,1,0,0),(364583,5,167621686254699887,1,0,0),(364607,5,651866189271809495,1,0,0),(364627,5,728625219838688083,1,0,0),(364643,5,492528901241193539,1,0,0),(364657,5,114313793738418937,1,0,0),(364669,5,133472018332071133,1,0,0),(364699,5,58863773019030475,1,1,3),(364717,5,324508102299414445,1,0,0),(364739,5,579079103767128035,1,0,0),(364753,5,391025275907001241,1,0,0),(364759,5,755712704647870783,1,0,0),(364829,5,347787156917260349,1,0,0),(364853,5,541463145917492837,1,0,0),(364873,5,296115461954769313,1,0,0),(364879,5,393357519030891847,1,0,0),(364909,5,752772565468824301,1,0,0),(364919,5,353796505294101407,1,0,0),(364937,5,487189414930537313,1,0,0),(364943,5,682931425651384583,1,0,0),(364979,5,524700740693773811,1,0,0),(364993,5,335671220214382633,1,0,0),(364997,5,169958160126028757,1,0,0),(365003,5,397303063703173787,1,0,0),(365017,5,355129562938991761,1,0,0),(365039,5,743233852195884455,1,0,0),(365063,5,253365664197201551,1,0,0),(365069,5,672217410976820813,1,0,0),(365089,5,363334750274895049,1,0,0),(365119,5,61757185516552663,1,1,6),(365129,5,433721980588609697,1,0,0),(365137,5,742272706821754393,1,0,0),(365147,5,623218379833380875,1,0,0),(365159,5,323950560565771055,1,0,0),(365173,5,274721976332696869,1,0,0),(365179,5,563103941779927531,1,0,0),(365213,5,725396355964075709,1,0,0),(365249,5,89822403961329449,1,1,2),(365257,5,709569613494357025,1,0,0),(365293,5,97591776462476653,1,0,0),(365297,5,118446203702023289,1,0,0),(365327,5,748970542581179783,1,0,0),(365333,5,531406318103912069,1,0,0),(365357,5,94351809743448365,1,0,0),(365369,5,173976719944645169,1,0,0),(365377,5,165259232488284841,1,0,0),(365419,5,33934945826241787,1,1,1),(365423,5,291209386697835047,1,0,0),(365467,5,219403938210630859,1,0,0),(365473,5,79478012446277449,1,0,0),(365479,5,229542401110147567,1,0,0),(365489,5,290882282022469049,1,0,0),(365507,5,0,0,0,0),(365509,5,153238709609721301,1,0,0),(365537,5,377304242686231817,1,0,0),(365557,5,443790174584069029,1,0,0),(365567,5,330489417266245655,1,0,0),(365587,5,118873787276091283,1,0,0),(365627,5,147887025075157547,1,0,0),(365669,5,641062401404547893,1,0,0),(365683,5,0,0,0,0),(365689,5,133474163385205489,1,0,0),(365699,5,681143931859132451,1,0,0),(365747,5,630430660247096051,1,0,0),(365749,5,443166904129331941,1,0,0),(365759,5,523351831610108759,1,0,0),(365773,5,742462755288713101,1,0,0),(365797,5,531610882544764597,1,0,0),(365809,5,691561240581640825,1,0,0),(365837,5,392663275436253005,1,0,0),(365839,5,290579110280588167,1,0,0),(365903,5,45130672862202695,1,0,0),(365929,5,97356998840696449,1,0,0),(365969,5,335526717865148633,1,0,0),(365983,5,185706231861030775,1,0,0),(366013,5,731150757652624285,1,0,0),(366019,5,402135545890010851,1,0,0),(366029,5,623308185039505037,1,0,0),(366053,5,116373988304569781,1,0,0),(366077,5,66581341930592093,1,1,2),(366097,5,693720674850704473,1,0,0),(366103,5,539692443202919935,1,0,0),(366127,5,458349616004397415,1,0,0),(366133,5,0,0,0,0),(366139,5,736385780019093547,1,0,0),(366167,5,0,0,0,0),(366169,5,172982068933993489,1,0,0),(366173,5,267982774625159933,1,0,0),(366193,5,124701916173116665,1,0,0),(366217,5,0,0,0,0),(366239,5,393702170313761399,1,0,0),(366259,5,0,0,0,0),(366277,5,517887577294030549,1,0,0),(366287,5,611381151807320519,1,0,0),(366293,5,0,0,0,0),(366307,5,0,0,0,0),(366313,5,58022838813323521,1,0,0),(366329,5,24979557530010737,1,1,1),(366343,5,376631320194573199,1,0,0),(366347,5,506854843707679067,1,0,0),(366383,5,397605270195027047,1,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block15Good : pmScan2PackedBench313163Block15.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(366397,5,0,0,0,0),(366419,5,0,0,0,0),(366433,5,585717329753372041,1,0,0),(366439,5,0,0,0,0),(366463,5,0,0,0,0),(366467,5,312753782135096099,1,0,0),(366497,5,0,0,0,0),(366517,5,701760224893010917,1,0,0),(366547,5,259708817701176787,1,0,0),(366593,5,0,0,0,0),(366599,5,20242022367161999,1,1,1),(366607,5,391695512451792007,1,0,0),(366677,5,0,0,0,0),(366683,5,0,0,0,0),(366697,5,0,0,0,0),(366713,5,322620096901115633,1,0,0),(366727,5,0,0,0,0),(366733,5,0,0,0,0),(366853,5,0,0,0,0),(366859,5,220517882491134811,1,0,0),(366869,5,720039230938836101,1,0,0),(366889,5,0,0,0,0),(366907,5,0,0,0,0),(366917,5,209118422510657621,1,0,0),(366923,5,0,0,0,0),(366953,5,232477044424839809,1,0,0),(366973,5,9770514254610397,1,1,1),(367007,5,0,0,0,0),(367019,5,743931253977303227,1,0,0),(367027,5,38320572518667763,1,0,0),(367033,5,750603312097777585,1,0,0),(367049,5,0,0,0,0),(367069,5,0,0,0,0),(367097,5,543324927823991153,1,0,0),(367127,5,0,0,0,0),(367139,5,0,0,0,0),(367163,5,523636237143374891,1,0,0),(367219,5,0,0,0,0),(367229,5,559611929694810845,1,0,0),(367243,5,85604541503575003,1,0,0),(367259,5,142228170094552523,1,0,0),(367273,5,0,0,0,0),(367307,5,0,0,0,0),(367309,5,0,0,0,0),(367313,5,0,0,0,0),(367357,5,0,0,0,0),(367369,5,0,0,0,0),(367397,5,46015385739607157,1,0,0),(367427,5,0,0,0,0),(367453,5,450901642966277629,1,0,0),(367457,5,0,0,0,0),(367469,5,291406751360390381,1,0,0),(367519,5,105049770521917303,1,0,0),(367547,5,414621491380149419,1,0,0),(367573,5,365790928536042949,1,0,0),(367597,5,0,0,0,0),(367603,5,518815521412391347,1,0,0),(367637,5,294570259862461829,1,0,0),(367649,5,0,0,0,0),(367663,5,0,0,0,0),(367673,5,193777844280717617,1,0,0),(367687,5,0,0,0,0),(367699,5,207512635180357459,1,0,0),(367733,5,0,0,0,0),(367777,5,631703545692335689,1,0,0),(367789,5,427837057938112429,1,0,0),(367819,5,0,0,0,0),(367849,5,0,0,0,0),(367853,5,0,0,0,0),(367867,5,0,0,0,0),(367883,5,287196480415139675,1,0,0),(367889,5,0,0,0,0),(367909,5,0,0,0,0),(367957,5,0,0,0,0),(368029,5,0,0,0,0),(368059,5,0,0,0,0),(368083,5,0,0,0,0),(368099,5,0,0,0,0),(368107,5,154718402733462139,1,0,0),(368129,5,0,0,0,0),(368149,5,0,0,0,0),(368153,5,0,0,0,0),(368189,4,620081763139123997,1,0,0),(368197,4,369145288218572629,1,0,0),(368227,4,774506860540632643,1,0,0),(368233,4,629801376814181761,1,0,0),(368273,4,718467027889786841,1,0,0),(368279,4,586638389067992447,1,0,0),(368287,4,711738911206197367,1,0,0),(368293,4,460850745061477621,1,0,0),(368323,4,621413738016159715,1,0,0),(368359,4,292850713971052207,1,0,0),(368363,4,143430170036576123,1,0,0),(368399,4,562166181161004935,1,0,0),(368443,4,642175016124574507,1,0,0),(368507,4,440112776344390379,1,0,0),(368513,4,5956032852012137,1,1,2),(368539,4,719487111554822347,1,0,0),(368597,4,533382895591194053,1,0,0),(368609,4,540647325386291465,1,0,0),(368633,4,166579477689613169,1,0,0),(368647,4,495085849100495503,1,0,0),(368653,4,315165502549400653,1,0,0),(368689,4,277002679660576057,1,0,0),(368717,4,401694957294840845,1,0,0),(368729,4,510015466566044177,1,0,0),(368737,4,510484656460448905,1,0,0),(368773,4,64071149235573013,1,0,0),(368783,4,127440263859785735,1,0,0),(368833,4,250088449061656873,1,0,0),(368857,4,12904765068705169,1,1,2),(368899,4,648164475650736547,1,0,0),(368939,4,700340264765083451,1,0,0),(368947,4,475871379193098355,1,0,0),(369007,4,534844330740903463,1,0,0),(369023,4,433865043139930775,1,0,0),(369029,4,292053637387252757,1,0,0),(369067,4,156935609464742587,1,0,0),(369077,4,79842755608824293,1,1,1),(369079,4,507921990737371999,1,0,0),(369119,4,749393476600884023,1,0,0),(369133,4,701635811733155437,1,0,0),(369137,4,471296315113135481,1,0,0),(369143,4,478836219546281759,1,0,0),(369169,4,456205200586772569,1,0,0),(369197,4,393101764596308525,1,0,0),(369247,4,185882309636595895,1,0,0),(369253,4,381676494188302645,1,0,0),(369263,4,653219055718016807,1,0,0),(369269,4,277339717467712805,1,0,0),(369283,4,526970759960760355,1,0,0),(369319,4,288914903426909935,1,0,0),(369353,4,706197531716805665,1,0,0),(369407,4,349599930132970775,1,0,0),(369469,4,757665453721046557,1,0,0),(369487,4,99018644850086215,1,0,0),(369539,4,284621173231038755,1,0,0),(369553,4,542553780627141337,1,0,0),(369637,4,6981865104258997,1,1,2),(369647,4,131847207942461351,1,0,0),(369659,4,721385499229225067,1,0,0),(369673,4,696263925509850337,1,0,0),(369703,4,103441443762550639,1,0,0),(369709,4,409777851182267437,1,0,0),(369739,4,63611834384671771,1,0,0),(369793,4,503969711355895657,1,0,0),(369827,4,353048758522448387,1,0,0),(369829,4,0,0,0,0),(369833,4,466400812542261569,1,0,0),(369877,4,284019473696365765,1,0,0),(369893,4,439178171154784949,1,0,0),(369913,4,58961221655424625,1,0,0),(369917,4,611444932651458653,1,0,0),(369947,4,0,0,0,0),(369959,4,218182993055039087,1,0,0),(369983,4,523377554946129623,1,0,0),(369997,4,465058649409187597,1,0,0),(370003,4,576839107826063443,1,0,0),(370009,4,132373757679330577,1,0,0),(370033,4,435712637463125497,1,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block16Good : pmScan2PackedBench313163Block16.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(370057,4,85925066828683105,1,1,1),(370067,4,671719925870139923,1,0,0),(370103,4,0,0,0,0),(370159,4,411931131633563047,1,0,0),(370169,4,725832288662992241,1,0,0),(370193,4,743768359168416857,1,0,0),(370199,4,648230316782582783,1,0,0),(370207,4,303245076767026423,1,0,0),(370213,4,410231386159961461,1,0,0),(370247,4,585117719844106319,1,0,0),(370373,4,320613794013076181,1,0,0),(370387,4,625684098074199763,1,0,0),(370423,4,96041282851759135,1,0,0),(370439,4,0,0,0,0),(370463,4,504219703310028791,1,0,0),(370477,4,0,0,0,0),(370493,4,146540639892140573,1,0,0),(370529,4,0,0,0,0),(370537,4,376542165625941121,1,0,0),(370547,4,0,0,0,0),(370597,4,82018515363787765,1,0,0),(370603,4,167133872836668091,1,0,0),(370613,4,0,0,0,0),(370619,4,435687174659439275,1,0,0),(370663,4,278857709145516463,1,0,0),(370673,4,7305452447405945,1,1,1),(370687,4,484576003241171479,1,0,0),(370723,4,260226352980313219,1,0,0),(370759,4,0,0,0,0),(370793,4,207597121985510273,1,0,0),(370813,4,4157691152451805,1,1,3),(370837,4,308675923917850885,1,0,0),(370873,4,494367155456450737,1,0,0),(370879,4,779687183428901719,1,0,0),(370883,4,0,0,0,0),(370897,4,0,0,0,0),(370919,4,142212755212758191,1,0,0),(370949,4,637263348760888469,1,0,0),(371027,4,470966068090377299,1,0,0),(371069,4,133549070284890077,1,0,0),(371083,4,11384976593149147,1,0,0),(371087,4,439709655283129607,1,0,0),(371143,4,0,0,0,0),(371153,4,603274515950549657,1,0,0),(371177,4,0,0,0,0),(371179,4,0,0,0,0),(371213,4,766463114485218893,1,0,0),(371227,4,527831872228966987,1,0,0),(371233,4,0,0,0,0),(371237,4,280722613780719989,1,0,0),(371249,4,428691770865300281,1,0,0),(371257,4,729541876351611697,1,0,0),(371299,4,0,0,0,0),(371303,4,164034304058493743,1,0,0),(371339,4,0,0,0,0),(371353,4,585747531536005585,1,0,0),(371359,4,0,0,0,0),(371383,4,0,0,0,0),(371387,4,211309163866397099,1,0,0),(371389,4,0,0,0,0),(371417,4,456541857545360273,1,0,0),(371447,4,485892734751709727,1,0,0),(371453,4,0,0,0,0),(371479,4,0,0,0,0),(371509,4,0,0,0,0),(371513,4,0,0,0,0),(371549,4,0,0,0,0),(371573,4,8890568514724901,1,0,0),(371587,4,0,0,0,0),(371627,4,323599703373076667,1,0,0),(371633,4,682140871450133945,1,0,0),(371639,4,117355401213511007,1,0,0),(371663,4,0,0,0,0),(371669,4,512628428143837637,1,0,0),(371699,4,0,0,0,0),(371719,4,0,0,0,0),(371737,4,0,0,0,0),(371779,4,532902339625919587,1,0,0),(371797,4,655864392883808581,1,0,0),(371837,4,0,0,0,0),(371843,4,384487440260393507,1,0,0),(371857,4,0,0,0,0),(371873,4,0,0,0,0),(371927,4,0,0,0,0),(371929,4,0,0,0,0),(371957,4,397509472190423717,1,0,0),(372013,4,0,0,0,0),(372049,4,755010820323613465,1,0,0),(372059,4,336192735555837707,1,0,0),(372067,4,0,0,0,0),(372137,4,103202773678215233,1,0,0),(372167,4,0,0,0,0),(372173,4,106730772885682829,1,0,0),(372179,4,205905909305824211,1,0,0),(372223,4,0,0,0,0),(372263,4,0,0,0,0),(372269,4,0,0,0,0),(372277,4,0,0,0,0),(372293,4,0,0,0,0),(372299,4,484121605244770331,1,0,0),(372313,4,623411865582844945,1,0,0),(372353,4,0,0,0,0),(372367,4,548628003089313799,1,0,0),(372377,4,0,0,0,0),(372397,4,0,0,0,0),(372409,4,52440024213531313,1,0,0),(372413,4,314971400430569117,1,0,0),(372473,4,0,0,0,0),(372497,4,0,0,0,0),(372523,4,0,0,0,0),(372539,4,0,0,0,0),(372607,4,22711299646712983,1,0,0),(372613,4,0,0,0,0),(372629,4,0,0,0,0),(372637,4,0,0,0,0),(372677,4,0,0,0,0),(372689,4,0,0,0,0),(372707,4,0,0,0,0),(372719,4,0,0,0,0),(372733,4,625576141198863709,1,0,0),(372763,4,0,0,0,0),(372769,4,0,0,0,0),(372773,4,0,0,0,0),(372797,4,0,0,0,0),(372803,4,0,0,0,0),(372809,4,0,0,0,0),(372817,4,0,0,0,0),(372829,4,0,0,0,0),(372833,4,0,0,0,0),(372839,4,0,0,0,0),(372847,4,0,0,0,0),(372859,4,0,0,0,0),(372917,4,0,0,0,0),(372943,4,0,0,0,0),(372973,4,0,0,0,0),(372979,4,506013169439667379,1,0,0),(373007,4,0,0,0,0),(373019,4,0,0,0,0),(373049,4,0,0,0,0),(373063,4,0,0,0,0),(373127,4,650735688209169167,1,0,0),(373187,4,0,0,0,0),(373193,4,0,0,0,0),(373207,4,0,0,0,0),(373229,4,0,0,0,0),(373273,4,0,0,0,0),(373327,4,656336213503207495,1,0,0),(373343,4,0,0,0,0),(373349,4,0,0,0,0),(373357,4,438621294242485741,1,0,0),(373363,4,0,0,0,0),(373379,4,0,0,0,0),(373393,4,0,0,0,0),(373447,4,0,0,0,0),(373453,4,0,0,0,0),(373459,4,0,0,0,0),(373463,4,0,0,0,0),(373487,4,0,0,0,0),(373489,4,0,0,0,0),(373517,4,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block17Good : pmScan2PackedBench313163Block17.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(373567,4,0,0,0,0),(373613,4,0,0,0,0),(373649,4,0,0,0,0),(373657,4,0,0,0,0),(373669,4,0,0,0,0),(373693,4,0,0,0,0),(373753,4,545126031475433329,1,0,0),(373757,4,0,0,0,0),(373777,4,0,0,0,0),(373783,4,0,0,0,0),(373823,4,0,0,0,0),(373837,4,0,0,0,0),(373859,4,0,0,0,0),(373903,4,0,0,0,0),(373909,4,0,0,0,0),(373937,4,0,0,0,0),(373943,4,0,0,0,0),(373963,4,0,0,0,0),(373987,4,0,0,0,0),(373999,4,0,0,0,0),(374009,4,0,0,0,0),(374029,4,0,0,0,0),(374047,4,0,0,0,0),(374063,4,0,0,0,0),(374069,4,0,0,0,0),(374083,4,0,0,0,0),(374089,4,0,0,0,0),(374093,4,0,0,0,0),(374117,4,0,0,0,0),(374149,4,0,0,0,0),(374159,4,0,0,0,0),(374173,4,0,0,0,0),(374177,4,0,0,0,0),(374189,4,0,0,0,0),(374203,4,0,0,0,0),(374239,4,0,0,0,0),(374287,4,0,0,0,0),(374299,4,0,0,0,0),(374317,4,0,0,0,0),(374359,4,0,0,0,0),(374399,4,0,0,0,0),(374443,4,0,0,0,0),(374447,4,0,0,0,0),(374483,4,0,0,0,0),(374537,4,0,0,0,0),(374587,4,0,0,0,0),(374603,4,0,0,0,0),(374639,4,0,0,0,0),(374653,4,0,0,0,0),(374677,4,0,0,0,0),(374687,4,0,0,0,0),(374713,4,0,0,0,0),(374719,4,0,0,0,0),(374729,4,0,0,0,0),(374783,4,0,0,0,0),(374789,4,0,0,0,0),(374797,4,0,0,0,0),(374807,4,0,0,0,0),(374819,4,0,0,0,0),(374839,4,0,0,0,0),(374849,4,0,0,0,0),(374887,4,0,0,0,0),(374903,4,0,0,0,0),(374909,4,0,0,0,0),(374929,4,0,0,0,0),(374939,4,0,0,0,0),(374953,4,0,0,0,0),(374987,4,0,0,0,0),(374989,4,0,0,0,0),(374993,4,0,0,0,0),(375017,4,0,0,0,0),(375029,4,0,0,0,0),(375043,4,0,0,0,0),(375049,4,0,0,0,0),(375059,4,0,0,0,0),(375083,4,0,0,0,0),(375097,4,0,0,0,0),(375113,4,0,0,0,0),(375119,4,0,0,0,0),(375127,4,0,0,0,0),(375149,4,0,0,0,0),(375157,4,0,0,0,0),(375163,4,0,0,0,0),(375169,4,0,0,0,0),(375203,4,0,0,0,0),(375209,4,0,0,0,0),(375223,4,0,0,0,0),(375227,4,0,0,0,0),(375233,4,0,0,0,0),(375247,4,0,0,0,0),(375253,4,0,0,0,0),(375259,4,0,0,0,0),(375283,4,0,0,0,0),(375359,4,0,0,0,0),(375367,4,0,0,0,0),(375373,4,0,0,0,0),(375407,4,0,0,0,0),(375413,4,0,0,0,0),(375443,4,0,0,0,0),(375449,4,0,0,0,0),(375457,4,0,0,0,0),(375527,4,0,0,0,0),(375533,4,0,0,0,0),(375553,4,0,0,0,0),(375559,4,0,0,0,0),(375563,4,0,0,0,0),(375569,4,0,0,0,0),(375623,4,0,0,0,0),(375643,4,0,0,0,0),(375647,4,0,0,0,0),(375667,4,0,0,0,0),(375673,4,0,0,0,0),(375703,4,0,0,0,0),(375707,4,0,0,0,0),(375709,4,0,0,0,0),(375743,4,0,0,0,0),(375757,4,0,0,0,0),(375779,4,0,0,0,0),(375787,4,0,0,0,0),(375799,4,0,0,0,0),(375833,4,0,0,0,0),(375857,4,0,0,0,0),(375899,4,0,0,0,0),(375923,4,0,0,0,0),(375967,4,0,0,0,0),(375979,4,0,0,0,0),(375983,4,0,0,0,0),(375997,4,0,0,0,0),(376003,4,0,0,0,0),(376009,4,0,0,0,0),(376039,4,0,0,0,0),(376049,4,0,0,0,0),(376063,4,0,0,0,0),(376099,4,0,0,0,0),(376127,4,0,0,0,0),(376133,4,0,0,0,0),(376147,4,0,0,0,0),(376183,4,0,0,0,0),(376199,4,0,0,0,0),(376283,4,0,0,0,0),(376297,4,0,0,0,0),(376373,4,0,0,0,0),(376393,4,0,0,0,0),(376399,4,0,0,0,0),(376463,4,0,0,0,0),(376469,4,0,0,0,0),(376477,4,0,0,0,0),(376483,4,0,0,0,0),(376529,4,0,0,0,0),(376547,4,0,0,0,0),(376577,4,0,0,0,0),(376583,4,0,0,0,0),(376589,4,0,0,0,0),(376603,4,0,0,0,0),(376609,4,0,0,0,0),(376627,4,0,0,0,0),(376633,4,0,0,0,0),(376639,4,0,0,0,0),(376679,4,0,0,0,0),(376687,4,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block18Good : pmScan2PackedBench313163Block18.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(376709,4,0,0,0,0),(376729,4,0,0,0,0),(376757,4,0,0,0,0),(376759,4,0,0,0,0),(376787,4,0,0,0,0),(376793,4,0,0,0,0),(376807,4,0,0,0,0),(376819,4,0,0,0,0),(376823,4,0,0,0,0),(376837,4,0,0,0,0),(376847,4,0,0,0,0),(376889,4,0,0,0,0),(376897,4,0,0,0,0),(376927,4,0,0,0,0),(376933,4,0,0,0,0),(376949,4,0,0,0,0),(376963,4,0,0,0,0),(376969,4,0,0,0,0),(377059,4,0,0,0,0),(377099,4,0,0,0,0),(377123,4,0,0,0,0),(377129,4,0,0,0,0),(377137,4,0,0,0,0),(377173,4,0,0,0,0),(377183,4,0,0,0,0),(377197,4,0,0,0,0),(377219,4,0,0,0,0),(377257,4,0,0,0,0),(377263,4,0,0,0,0),(377297,4,0,0,0,0),(377339,4,0,0,0,0),(377347,4,0,0,0,0),(377353,4,0,0,0,0),(377369,4,0,0,0,0),(377387,4,0,0,0,0),(377393,4,0,0,0,0),(377459,4,0,0,0,0),(377477,4,0,0,0,0),(377513,4,0,0,0,0),(377527,4,0,0,0,0),(377537,4,0,0,0,0),(377543,4,0,0,0,0),(377557,4,0,0,0,0),(377563,4,0,0,0,0),(377593,4,0,0,0,0),(377599,4,0,0,0,0),(377617,4,0,0,0,0),(377633,4,0,0,0,0),(377653,4,0,0,0,0),(377687,4,0,0,0,0),(377717,4,0,0,0,0),(377737,4,0,0,0,0),(377779,4,0,0,0,0),(377789,4,0,0,0,0),(377809,4,0,0,0,0),(377827,4,0,0,0,0),(377843,4,0,0,0,0),(377873,4,0,0,0,0),(377887,4,0,0,0,0),(377963,4,0,0,0,0),(377999,4,0,0,0,0),(378019,4,0,0,0,0),(378023,4,0,0,0,0),(378083,4,0,0,0,0),(378089,4,0,0,0,0),(378137,4,0,0,0,0),(378149,4,0,0,0,0),(378163,4,0,0,0,0),(378167,4,0,0,0,0),(378179,4,0,0,0,0),(378193,4,0,0,0,0),(378223,4,0,0,0,0),(378229,4,0,0,0,0),(378269,4,0,0,0,0),(378277,4,0,0,0,0),(378283,4,0,0,0,0),(378317,4,0,0,0,0),(378353,4,0,0,0,0),(378439,4,0,0,0,0),(378467,4,0,0,0,0),(378493,4,0,0,0,0),(378503,4,0,0,0,0),(378509,4,0,0,0,0),(378523,4,0,0,0,0),(378559,4,0,0,0,0),(378569,4,0,0,0,0),(378583,4,0,0,0,0),(378593,4,0,0,0,0),(378619,4,0,0,0,0),(378629,4,0,0,0,0),(378667,4,0,0,0,0),(378683,4,0,0,0,0),(378713,4,0,0,0,0),(378739,4,0,0,0,0),(378779,4,0,0,0,0),(378793,4,0,0,0,0),(378809,4,0,0,0,0),(378817,4,0,0,0,0),(378823,4,0,0,0,0),(378893,4,0,0,0,0),(378919,4,0,0,0,0),(378929,4,0,0,0,0),(378949,4,0,0,0,0),(378977,4,0,0,0,0),(378997,4,0,0,0,0),(379007,4,0,0,0,0),(379013,4,0,0,0,0),(379033,4,0,0,0,0),(379039,4,0,0,0,0),(379073,4,0,0,0,0),(379087,4,0,0,0,0),(379097,4,0,0,0,0),(379123,4,0,0,0,0),(379133,4,0,0,0,0),(379147,4,0,0,0,0),(379157,4,0,0,0,0),(379187,4,0,0,0,0),(379189,4,0,0,0,0),(379199,4,0,0,0,0),(379207,4,0,0,0,0),(379273,4,0,0,0,0),(379277,4,0,0,0,0),(379283,4,0,0,0,0),(379307,4,0,0,0,0),(379319,4,0,0,0,0),(379333,4,0,0,0,0),(379343,4,0,0,0,0),(379369,4,0,0,0,0),(379397,4,0,0,0,0),(379417,4,0,0,0,0),(379433,4,0,0,0,0),(379439,4,0,0,0,0),(379459,4,0,0,0,0),(379549,4,0,0,0,0),(379573,4,0,0,0,0),(379579,4,0,0,0,0),(379607,4,0,0,0,0),(379633,4,0,0,0,0),(379649,4,0,0,0,0),(379663,4,0,0,0,0),(379679,4,0,0,0,0),(379693,4,0,0,0,0),(379699,4,0,0,0,0),(379703,4,0,0,0,0),(379727,4,0,0,0,0),(379777,4,0,0,0,0),(379787,4,0,0,0,0),(379817,4,0,0,0,0),(379837,4,0,0,0,0),(379853,4,0,0,0,0),(379859,4,0,0,0,0),(379889,4,0,0,0,0),(379903,4,0,0,0,0),(379909,4,0,0,0,0),(379913,4,0,0,0,0),(379927,4,0,0,0,0),(379963,4,0,0,0,0),(379979,4,0,0,0,0),(379993,4,0,0,0,0),(379997,4,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block19Good : pmScan2PackedBench313163Block19.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(379999,4,0,0,0,0),(380047,4,0,0,0,0),(380117,4,0,0,0,0),(380147,4,0,0,0,0),(380179,4,0,0,0,0),(380189,4,0,0,0,0),(380197,4,0,0,0,0),(380203,4,0,0,0,0),(380207,4,0,0,0,0),(380267,4,0,0,0,0),(380299,4,0,0,0,0),(380309,4,0,0,0,0),(380327,4,0,0,0,0),(380329,4,0,0,0,0),(380333,4,0,0,0,0),(380363,4,0,0,0,0),(380377,3,0,0,0,0),(380383,3,0,0,0,0),(380417,3,0,0,0,0),(380447,3,0,0,0,0),(380453,3,0,0,0,0),(380459,3,0,0,0,0),(380483,3,0,0,0,0),(380503,3,0,0,0,0),(380533,3,0,0,0,0),(380557,3,0,0,0,0),(380623,3,0,0,0,0),(380629,3,0,0,0,0),(380707,3,0,0,0,0),(380713,3,0,0,0,0),(380729,3,0,0,0,0),(380753,3,0,0,0,0),(380777,3,0,0,0,0),(380797,3,0,0,0,0),(380803,3,0,0,0,0),(380819,3,0,0,0,0),(380837,3,0,0,0,0),(380839,3,0,0,0,0),(380867,3,0,0,0,0),(380869,3,0,0,0,0),(380909,3,0,0,0,0),(380917,3,0,0,0,0),(380929,3,0,0,0,0),(380957,3,0,0,0,0),(380977,3,0,0,0,0),(381019,3,0,0,0,0),(381037,3,0,0,0,0),(381047,3,0,0,0,0),(381077,3,0,0,0,0),(381097,3,0,0,0,0),(381103,3,0,0,0,0),(381167,3,0,0,0,0),(381169,3,0,0,0,0),(381209,3,0,0,0,0),(381223,3,0,0,0,0),(381233,3,0,0,0,0),(381239,3,0,0,0,0),(381253,3,0,0,0,0),(381287,3,0,0,0,0),(381289,3,0,0,0,0),(381343,3,0,0,0,0),(381373,3,0,0,0,0),(381377,3,0,0,0,0),(381383,3,0,0,0,0),(381413,3,0,0,0,0),(381419,3,0,0,0,0),(381439,3,0,0,0,0),(381443,3,0,0,0,0),(381467,3,0,0,0,0),(381509,3,0,0,0,0),(381523,3,0,0,0,0),(381527,3,0,0,0,0),(381533,3,0,0,0,0),(381559,3,0,0,0,0),(381569,3,0,0,0,0),(381607,3,0,0,0,0),(381629,3,0,0,0,0),(381637,3,0,0,0,0),(381659,3,0,0,0,0),(381673,3,0,0,0,0),(381707,3,0,0,0,0),(381713,3,0,0,0,0),(381737,3,0,0,0,0),(381749,3,0,0,0,0),(381757,3,0,0,0,0),(381793,3,0,0,0,0),(381817,3,0,0,0,0),(381853,3,0,0,0,0),(381859,3,0,0,0,0),(381917,3,0,0,0,0),(381937,3,0,0,0,0),(381943,3,0,0,0,0),(382003,3,0,0,0,0),(382037,3,0,0,0,0),(382069,3,0,0,0,0),(382073,3,0,0,0,0),(382087,3,0,0,0,0),(382163,3,0,0,0,0),(382189,3,0,0,0,0),(382253,3,0,0,0,0),(382267,3,0,0,0,0),(382303,3,0,0,0,0),(382357,3,0,0,0,0),(382363,3,0,0,0,0),(382373,3,0,0,0,0),(382427,3,0,0,0,0),(382429,3,0,0,0,0),(382457,3,0,0,0,0),(382463,3,0,0,0,0),(382493,3,0,0,0,0),(382519,3,0,0,0,0),(382549,3,0,0,0,0),(382553,3,0,0,0,0),(382567,3,0,0,0,0),(382583,3,0,0,0,0),(382589,3,0,0,0,0),(382643,3,0,0,0,0),(382693,3,0,0,0,0),(382703,3,0,0,0,0),(382709,3,0,0,0,0),(382727,3,0,0,0,0),(382763,3,0,0,0,0),(382769,3,0,0,0,0),(382777,3,0,0,0,0),(382807,3,0,0,0,0),(382813,3,0,0,0,0),(382843,3,0,0,0,0),(382847,3,0,0,0,0),(382867,3,0,0,0,0),(382883,3,0,0,0,0),(382919,3,0,0,0,0),(382933,3,0,0,0,0),(382939,3,0,0,0,0),(382979,3,0,0,0,0),(383023,3,0,0,0,0),(383029,3,0,0,0,0),(383077,3,0,0,0,0),(383107,3,0,0,0,0),(383113,3,0,0,0,0),(383143,3,0,0,0,0),(383147,3,0,0,0,0),(383179,3,0,0,0,0),(383219,3,0,0,0,0),(383267,3,0,0,0,0),(383297,3,0,0,0,0),(383303,3,0,0,0,0),(383347,3,0,0,0,0),(383393,3,0,0,0,0),(383399,3,0,0,0,0),(383417,3,0,0,0,0),(383429,3,0,0,0,0),(383459,3,0,0,0,0),(383483,3,0,0,0,0),(383519,3,0,0,0,0),(383527,3,0,0,0,0),(383533,3,0,0,0,0),(383549,3,0,0,0,0),(383557,3,0,0,0,0),(383609,3,0,0,0,0),(383623,3,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block20Good : pmScan2PackedBench313163Block20.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(383627,3,0,0,0,0),(383633,3,0,0,0,0),(383659,3,0,0,0,0),(383683,3,0,0,0,0),(383693,3,0,0,0,0),(383723,3,0,0,0,0),(383729,3,0,0,0,0),(383753,3,0,0,0,0),(383759,3,0,0,0,0),(383767,3,0,0,0,0),(383777,3,0,0,0,0),(383807,3,0,0,0,0),(383813,3,0,0,0,0),(383833,3,0,0,0,0),(383837,3,0,0,0,0),(383869,3,0,0,0,0),(383917,3,0,0,0,0),(383963,3,0,0,0,0),(383969,3,0,0,0,0),(383983,3,0,0,0,0),(384017,3,0,0,0,0),(384029,3,0,0,0,0),(384067,3,0,0,0,0),(384079,3,0,0,0,0),(384089,3,0,0,0,0),(384107,3,0,0,0,0),(384113,3,0,0,0,0),(384143,3,0,0,0,0),(384157,3,0,0,0,0),(384173,3,0,0,0,0),(384187,3,0,0,0,0),(384193,3,0,0,0,0),(384227,3,0,0,0,0),(384247,3,0,0,0,0),(384253,3,0,0,0,0),(384257,3,0,0,0,0),(384277,3,0,0,0,0),(384289,3,0,0,0,0),(384299,3,0,0,0,0),(384317,3,0,0,0,0),(384359,3,0,0,0,0),(384367,3,0,0,0,0),(384383,3,0,0,0,0),(384403,3,0,0,0,0),(384407,3,0,0,0,0),(384437,3,0,0,0,0),(384473,3,0,0,0,0),(384479,3,0,0,0,0),(384487,3,0,0,0,0),(384509,3,0,0,0,0),(384533,3,0,0,0,0),(384547,3,0,0,0,0),(384577,3,0,0,0,0),(384589,3,0,0,0,0),(384599,3,0,0,0,0),(384619,3,0,0,0,0),(384673,3,0,0,0,0),(384697,3,0,0,0,0),(384719,3,0,0,0,0),(384733,3,0,0,0,0),(384737,3,0,0,0,0),(384757,3,0,0,0,0),(384773,3,0,0,0,0),(384779,3,0,0,0,0),(384817,3,0,0,0,0),(384827,3,0,0,0,0),(384907,3,0,0,0,0),(384913,3,0,0,0,0),(384919,3,0,0,0,0),(385013,3,0,0,0,0),(385027,3,0,0,0,0),(385039,3,0,0,0,0),(385069,3,0,0,0,0),(385079,3,0,0,0,0),(385087,3,0,0,0,0),(385109,3,0,0,0,0),(385129,3,0,0,0,0),(385139,3,0,0,0,0),(385153,3,0,0,0,0),(385159,3,0,0,0,0),(385193,3,0,0,0,0),(385199,3,0,0,0,0),(385223,3,0,0,0,0),(385249,3,0,0,0,0),(385279,3,0,0,0,0),(385289,3,0,0,0,0),(385327,3,0,0,0,0),(385397,3,0,0,0,0),(385403,3,0,0,0,0),(385417,3,0,0,0,0),(385433,3,0,0,0,0),(385493,3,0,0,0,0),(385537,3,0,0,0,0),(385559,3,0,0,0,0),(385573,3,0,0,0,0),(385579,3,0,0,0,0),(385597,3,0,0,0,0),(385607,3,0,0,0,0),(385639,3,0,0,0,0),(385657,3,0,0,0,0),(385663,3,0,0,0,0),(385709,3,0,0,0,0),(385739,3,0,0,0,0),(385783,3,0,0,0,0),(385793,3,0,0,0,0),(385817,3,0,0,0,0),(385843,3,0,0,0,0),(385859,3,0,0,0,0),(385877,3,0,0,0,0),(385907,3,0,0,0,0),(385927,3,0,0,0,0),(385943,3,0,0,0,0),(385997,3,0,0,0,0),(386017,3,0,0,0,0),(386039,3,0,0,0,0),(386047,3,0,0,0,0),(386083,3,0,0,0,0),(386117,3,0,0,0,0),(386119,3,0,0,0,0),(386129,3,0,0,0,0),(386143,3,0,0,0,0),(386153,3,0,0,0,0),(386159,3,0,0,0,0),(386173,3,0,0,0,0),(386227,3,0,0,0,0),(386237,3,0,0,0,0),(386249,3,0,0,0,0),(386263,3,0,0,0,0),(386279,3,0,0,0,0),(386297,3,0,0,0,0),(386299,3,0,0,0,0),(386329,3,0,0,0,0),(386333,3,0,0,0,0),(386339,3,0,0,0,0),(386363,3,0,0,0,0),(386369,3,0,0,0,0),(386383,3,0,0,0,0),(386413,3,0,0,0,0),(386437,3,0,0,0,0),(386489,3,0,0,0,0),(386537,3,0,0,0,0),(386543,3,0,0,0,0),(386549,3,0,0,0,0),(386587,3,0,0,0,0),(386609,3,0,0,0,0),(386629,3,0,0,0,0),(386647,3,0,0,0,0),(386677,3,0,0,0,0),(386689,3,0,0,0,0),(386693,3,0,0,0,0),(386713,3,0,0,0,0),(386719,3,0,0,0,0),(386747,3,0,0,0,0),(386777,3,0,0,0,0),(386809,3,0,0,0,0),(386839,3,0,0,0,0),(386887,3,0,0,0,0),(386927,3,0,0,0,0),(386963,3,0,0,0,0),(386977,3,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block21Good : pmScan2PackedBench313163Block21.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(386987,3,0,0,0,0),(386993,3,0,0,0,0),(387007,3,0,0,0,0),(387047,3,0,0,0,0),(387077,3,0,0,0,0),(387083,3,0,0,0,0),(387089,3,0,0,0,0),(387109,3,0,0,0,0),(387137,3,0,0,0,0),(387173,3,0,0,0,0),(387187,3,0,0,0,0),(387197,3,0,0,0,0),(387203,3,0,0,0,0),(387253,3,0,0,0,0),(387263,3,0,0,0,0),(387307,3,0,0,0,0),(387313,3,0,0,0,0),(387329,3,0,0,0,0),(387397,3,0,0,0,0),(387403,3,0,0,0,0),(387433,3,0,0,0,0),(387449,3,0,0,0,0),(387463,3,0,0,0,0),(387503,3,0,0,0,0),(387509,3,0,0,0,0),(387529,3,0,0,0,0),(387587,3,0,0,0,0),(387623,3,0,0,0,0),(387659,3,0,0,0,0),(387677,3,0,0,0,0),(387679,3,0,0,0,0),(387683,3,0,0,0,0),(387707,3,0,0,0,0),(387727,3,0,0,0,0),(387743,3,0,0,0,0),(387749,3,0,0,0,0),(387763,3,0,0,0,0),(387799,3,0,0,0,0),(387839,3,0,0,0,0),(387853,3,0,0,0,0),(387917,3,0,0,0,0),(387953,3,0,0,0,0),(387967,3,0,0,0,0),(387973,3,0,0,0,0),(387977,3,0,0,0,0),(388009,3,0,0,0,0),(388099,3,0,0,0,0),(388117,3,0,0,0,0),(388133,3,0,0,0,0),(388159,3,0,0,0,0),(388163,3,0,0,0,0),(388169,3,0,0,0,0),(388177,3,0,0,0,0),(388183,3,0,0,0,0),(388187,3,0,0,0,0),(388237,3,0,0,0,0),(388253,3,0,0,0,0),(388259,3,0,0,0,0),(388273,3,0,0,0,0),(388313,3,0,0,0,0),(388363,3,0,0,0,0),(388369,3,0,0,0,0),(388373,3,0,0,0,0),(388477,3,0,0,0,0),(388483,3,0,0,0,0),(388489,3,0,0,0,0),(388499,3,0,0,0,0),(388519,3,0,0,0,0),(388567,3,0,0,0,0),(388573,3,0,0,0,0),(388657,3,0,0,0,0),(388673,3,0,0,0,0),(388693,3,0,0,0,0),(388699,3,0,0,0,0),(388727,3,0,0,0,0),(388757,3,0,0,0,0),(388777,3,0,0,0,0),(388789,3,0,0,0,0),(388793,3,0,0,0,0),(388813,3,0,0,0,0),(388859,3,0,0,0,0),(388897,3,0,0,0,0),(388903,3,0,0,0,0),(388933,3,0,0,0,0),(388937,3,0,0,0,0),(389003,3,0,0,0,0),(389023,3,0,0,0,0),(389027,3,0,0,0,0),(389029,3,0,0,0,0),(389057,3,0,0,0,0),(389083,3,0,0,0,0),(389099,3,0,0,0,0),(389149,3,0,0,0,0),(389189,3,0,0,0,0),(389219,3,0,0,0,0),(389227,3,0,0,0,0),(389269,3,0,0,0,0),(389273,3,0,0,0,0),(389287,3,0,0,0,0),(389297,3,0,0,0,0),(389303,3,0,0,0,0),(389357,3,0,0,0,0),(389399,3,0,0,0,0),(389437,3,0,0,0,0),(389447,3,0,0,0,0),(389479,3,0,0,0,0),(389483,3,0,0,0,0),(389507,3,0,0,0,0),(389513,3,0,0,0,0),(389527,3,0,0,0,0),(389533,3,0,0,0,0),(389539,3,0,0,0,0),(389563,3,0,0,0,0),(389567,3,0,0,0,0),(389569,3,0,0,0,0),(389629,3,0,0,0,0),(389659,3,0,0,0,0),(389687,3,0,0,0,0),(389699,3,0,0,0,0),(389713,3,0,0,0,0),(389723,3,0,0,0,0),(389743,3,0,0,0,0),(389749,3,0,0,0,0),(389773,3,0,0,0,0),(389783,3,0,0,0,0),(389797,3,0,0,0,0),(389819,3,0,0,0,0),(389839,3,0,0,0,0),(389849,3,0,0,0,0),(389867,3,0,0,0,0),(389897,3,0,0,0,0),(389903,3,0,0,0,0),(389923,3,0,0,0,0),(389927,3,0,0,0,0),(389947,3,0,0,0,0),(389953,3,0,0,0,0),(389989,3,0,0,0,0),(390043,3,0,0,0,0),(390067,3,0,0,0,0),(390077,3,0,0,0,0),(390107,3,0,0,0,0),(390109,3,0,0,0,0),(390113,3,0,0,0,0),(390119,3,0,0,0,0),(390157,3,0,0,0,0),(390193,3,0,0,0,0),(390199,3,0,0,0,0),(390263,3,0,0,0,0),(390289,3,0,0,0,0),(390323,3,0,0,0,0),(390343,3,0,0,0,0),(390347,3,0,0,0,0),(390353,3,0,0,0,0),(390359,3,0,0,0,0),(390367,3,0,0,0,0),(390373,3,0,0,0,0),(390389,3,0,0,0,0),(390407,3,0,0,0,0),(390413,3,0,0,0,0),(390437,3,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block22Good : pmScan2PackedBench313163Block22.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(390449,3,0,0,0,0),(390463,3,0,0,0,0),(390479,3,0,0,0,0),(390487,3,0,0,0,0),(390493,3,0,0,0,0),(390527,3,0,0,0,0),(390539,3,0,0,0,0),(390553,3,0,0,0,0),(390653,3,0,0,0,0),(390673,3,0,0,0,0),(390703,3,0,0,0,0),(390707,3,0,0,0,0),(390737,3,0,0,0,0),(390739,3,0,0,0,0),(390743,3,0,0,0,0),(390763,3,0,0,0,0),(390809,3,0,0,0,0),(390829,3,0,0,0,0),(390877,3,0,0,0,0),(390883,3,0,0,0,0),(390889,3,0,0,0,0),(390893,3,0,0,0,0),(390953,3,0,0,0,0),(390959,3,0,0,0,0),(390967,3,0,0,0,0),(390989,3,0,0,0,0),(391009,3,0,0,0,0),(391019,3,0,0,0,0),(391057,3,0,0,0,0),(391067,3,0,0,0,0),(391073,3,0,0,0,0),(391103,3,0,0,0,0),(391117,3,0,0,0,0),(391159,3,0,0,0,0),(391163,3,0,0,0,0),(391177,3,0,0,0,0),(391199,3,0,0,0,0),(391219,3,0,0,0,0),(391247,3,0,0,0,0),(391249,3,0,0,0,0),(391283,3,0,0,0,0),(391337,3,0,0,0,0),(391367,3,0,0,0,0),(391373,3,0,0,0,0),(391379,3,0,0,0,0),(391393,3,0,0,0,0),(391397,3,0,0,0,0),(391403,3,0,0,0,0),(391453,3,0,0,0,0),(391487,3,0,0,0,0),(391519,3,0,0,0,0),(391537,3,0,0,0,0),(391579,3,0,0,0,0),(391613,3,0,0,0,0),(391619,3,0,0,0,0),(391627,3,0,0,0,0),(391639,3,0,0,0,0),(391717,3,0,0,0,0),(391733,3,0,0,0,0),(391739,3,0,0,0,0),(391753,3,0,0,0,0),(391789,3,0,0,0,0),(391817,3,0,0,0,0),(391823,3,0,0,0,0),(391873,3,0,0,0,0),(391879,3,0,0,0,0),(391907,3,0,0,0,0),(391939,3,0,0,0,0),(391967,3,0,0,0,0),(391999,3,0,0,0,0),(392033,3,0,0,0,0),(392059,3,0,0,0,0),(392069,3,0,0,0,0),(392087,3,0,0,0,0),(392143,3,0,0,0,0),(392149,3,0,0,0,0),(392153,3,0,0,0,0),(392159,3,0,0,0,0),(392177,3,0,0,0,0),(392209,3,0,0,0,0),(392213,3,0,0,0,0),(392233,3,0,0,0,0),(392263,3,0,0,0,0),(392269,3,0,0,0,0),(392279,3,0,0,0,0),(392297,3,0,0,0,0),(392299,3,0,0,0,0),(392333,3,0,0,0,0),(392339,3,0,0,0,0),(392347,3,0,0,0,0),(392363,3,0,0,0,0),(392383,3,0,0,0,0),(392389,3,0,0,0,0),(392437,3,0,0,0,0),(392443,3,0,0,0,0),(392467,3,0,0,0,0),(392473,3,0,0,0,0),(392489,3,0,0,0,0),(392503,3,0,0,0,0),(392543,3,0,0,0,0),(392549,3,0,0,0,0),(392569,3,0,0,0,0),(392593,3,0,0,0,0),(392599,3,0,0,0,0),(392629,3,0,0,0,0),(392647,3,0,0,0,0),(392663,3,0,0,0,0),(392669,3,0,0,0,0),(392699,3,0,0,0,0),(392723,3,0,0,0,0),(392737,3,0,0,0,0),(392759,3,0,0,0,0),(392767,3,0,0,0,0),(392803,3,0,0,0,0),(392807,3,0,0,0,0),(392809,3,0,0,0,0),(392837,3,0,0,0,0),(392849,3,0,0,0,0),(392857,3,0,0,0,0),(392879,3,0,0,0,0),(392893,3,0,0,0,0),(392923,3,0,0,0,0),(392927,3,0,0,0,0),(392929,3,0,0,0,0),(392957,3,0,0,0,0),(392963,3,0,0,0,0),(392969,3,0,0,0,0),(392983,3,0,0,0,0),(393007,3,0,0,0,0),(393013,3,0,0,0,0),(393017,3,0,0,0,0),(393059,3,0,0,0,0),(393073,3,0,0,0,0),(393077,3,0,0,0,0),(393083,3,0,0,0,0),(393097,3,0,0,0,0),(393103,3,0,0,0,0),(393109,3,0,0,0,0),(393137,3,0,0,0,0),(393143,3,0,0,0,0),(393157,3,0,0,0,0),(393187,3,0,0,0,0),(393203,3,0,0,0,0),(393209,3,0,0,0,0),(393257,3,0,0,0,0),(393287,3,0,0,0,0),(393299,3,0,0,0,0),(393377,3,0,0,0,0),(393383,3,0,0,0,0),(393403,3,0,0,0,0),(393413,3,0,0,0,0),(393473,3,0,0,0,0),(393479,3,0,0,0,0),(393487,3,0,0,0,0),(393517,3,0,0,0,0),(393539,3,0,0,0,0),(393557,3,0,0,0,0),(393577,3,0,0,0,0),(393587,3,0,0,0,0),(393593,3,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block23Good : pmScan2PackedBench313163Block23.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(393629,3,0,0,0,0),(393637,3,0,0,0,0),(393649,3,0,0,0,0),(393677,3,0,0,0,0),(393683,3,0,0,0,0),(393697,3,0,0,0,0),(393713,3,0,0,0,0),(393727,3,0,0,0,0),(393739,3,0,0,0,0),(393749,3,0,0,0,0),(393797,3,0,0,0,0),(393847,3,0,0,0,0),(393853,3,0,0,0,0),(393857,3,0,0,0,0),(393859,3,0,0,0,0),(393929,3,0,0,0,0),(393997,3,0,0,0,0),(394007,3,0,0,0,0),(394019,3,0,0,0,0),(394039,3,0,0,0,0),(394049,3,0,0,0,0),(394063,3,0,0,0,0),(394099,3,0,0,0,0),(394123,3,0,0,0,0),(394153,3,0,0,0,0),(394169,3,0,0,0,0),(394187,3,0,0,0,0),(394223,3,0,0,0,0),(394249,3,0,0,0,0),(394259,3,0,0,0,0),(394319,3,0,0,0,0),(394327,3,0,0,0,0),(394357,3,0,0,0,0),(394363,3,0,0,0,0),(394369,3,0,0,0,0),(394393,3,0,0,0,0),(394453,3,0,0,0,0),(394489,3,0,0,0,0),(394523,3,0,0,0,0),(394529,3,0,0,0,0),(394579,3,0,0,0,0),(394637,3,0,0,0,0),(394673,3,0,0,0,0),(394699,3,0,0,0,0),(394727,3,0,0,0,0),(394729,3,0,0,0,0),(394733,3,0,0,0,0),(394739,3,0,0,0,0),(394747,3,0,0,0,0),(394813,3,0,0,0,0),(394817,3,0,0,0,0),(394819,3,0,0,0,0),(394837,3,0,0,0,0),(394879,3,0,0,0,0),(394897,3,0,0,0,0),(394943,3,0,0,0,0),(394963,3,0,0,0,0),(394967,3,0,0,0,0),(394987,3,0,0,0,0),(394993,3,0,0,0,0),(395023,3,0,0,0,0),(395027,3,0,0,0,0),(395047,3,0,0,0,0),(395069,3,0,0,0,0),(395089,3,0,0,0,0),(395093,3,0,0,0,0),(395107,3,0,0,0,0),(395113,3,0,0,0,0),(395119,3,0,0,0,0),(395147,3,0,0,0,0),(395159,3,0,0,0,0),(395173,3,0,0,0,0),(395189,3,0,0,0,0),(395243,3,0,0,0,0),(395273,3,0,0,0,0),(395287,3,0,0,0,0),(395293,3,0,0,0,0),(395303,3,0,0,0,0),(395323,3,0,0,0,0),(395377,3,0,0,0,0),(395407,3,0,0,0,0),(395429,3,0,0,0,0),(395443,3,0,0,0,0),(395449,3,0,0,0,0),(395453,3,0,0,0,0),(395509,3,0,0,0,0),(395513,3,0,0,0,0),(395533,3,0,0,0,0),(395537,3,0,0,0,0),(395597,3,0,0,0,0),(395657,3,0,0,0,0),(395677,3,0,0,0,0),(395687,3,0,0,0,0),(395719,3,0,0,0,0),(395737,3,0,0,0,0),(395749,3,0,0,0,0),(395803,3,0,0,0,0),(395849,3,0,0,0,0),(395873,3,0,0,0,0),(395887,3,0,0,0,0),(395897,3,0,0,0,0),(395909,3,0,0,0,0),(395953,3,0,0,0,0),(395959,3,0,0,0,0),(396029,3,0,0,0,0),(396043,3,0,0,0,0),(396079,3,0,0,0,0),(396107,3,0,0,0,0),(396119,3,0,0,0,0),(396157,3,0,0,0,0),(396199,3,0,0,0,0),(396203,3,0,0,0,0),(396217,3,0,0,0,0),(396239,3,0,0,0,0),(396247,3,0,0,0,0),(396259,3,0,0,0,0),(396269,3,0,0,0,0),(396293,3,0,0,0,0),(396323,3,0,0,0,0),(396349,3,0,0,0,0),(396353,3,0,0,0,0),(396373,3,0,0,0,0),(396377,3,0,0,0,0),(396379,3,0,0,0,0),(396413,3,0,0,0,0),(396427,3,0,0,0,0),(396437,3,0,0,0,0),(396443,3,0,0,0,0),(396449,3,0,0,0,0),(396479,3,0,0,0,0),(396527,3,0,0,0,0),(396533,3,0,0,0,0),(396547,3,0,0,0,0),(396563,3,0,0,0,0),(396577,3,0,0,0,0),(396619,3,0,0,0,0),(396623,3,0,0,0,0),(396629,3,0,0,0,0),(396637,3,0,0,0,0),(396647,3,0,0,0,0),(396667,3,0,0,0,0),(396679,3,0,0,0,0),(396703,3,0,0,0,0),(396709,3,0,0,0,0),(396713,3,0,0,0,0),(396833,3,0,0,0,0),(396883,3,0,0,0,0),(396919,3,0,0,0,0),(396947,3,0,0,0,0),(396953,3,0,0,0,0),(396983,3,0,0,0,0),(396997,3,0,0,0,0),(397037,3,0,0,0,0),(397057,3,0,0,0,0),(397063,3,0,0,0,0),(397073,3,0,0,0,0),(397093,3,0,0,0,0),(397099,3,0,0,0,0),(397127,3,0,0,0,0),(397183,3,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block24Good : pmScan2PackedBench313163Block24.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163Block25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(397217,3,0,0,0,0),(397253,3,0,0,0,0),(397259,3,0,0,0,0),(397283,3,0,0,0,0),(397289,3,0,0,0,0),(397297,3,0,0,0,0),(397303,3,0,0,0,0),(397337,3,0,0,0,0),(397357,3,0,0,0,0),(397373,3,0,0,0,0),(397379,3,0,0,0,0),(397427,3,0,0,0,0),(397429,3,0,0,0,0),(397459,3,0,0,0,0),(397469,3,0,0,0,0),(397493,3,0,0,0,0),(397519,3,0,0,0,0),(397543,3,0,0,0,0),(397547,3,0,0,0,0),(397549,3,0,0,0,0),(397567,3,0,0,0,0),(397589,3,0,0,0,0),(397597,3,0,0,0,0),(397633,3,0,0,0,0),(397673,3,0,0,0,0),(397687,3,0,0,0,0),(397697,3,0,0,0,0),(397723,3,0,0,0,0),(397729,3,0,0,0,0),(397753,3,0,0,0,0),(397757,3,0,0,0,0),(397759,3,0,0,0,0),(397763,3,0,0,0,0),(397799,3,0,0,0,0),(397807,3,0,0,0,0),(397829,3,0,0,0,0),(397849,3,0,0,0,0),(397897,3,0,0,0,0),(397907,3,0,0,0,0),(397939,3,0,0,0,0),(397963,3,0,0,0,0),(398023,3,0,0,0,0),(398029,3,0,0,0,0),(398033,3,0,0,0,0),(398039,3,0,0,0,0),(398053,3,0,0,0,0),(398059,3,0,0,0,0),(398087,3,0,0,0,0),(398113,3,0,0,0,0),(398117,3,0,0,0,0),(398129,3,0,0,0,0),(398143,3,0,0,0,0),(398149,3,0,0,0,0),(398207,3,0,0,0,0),(398213,3,0,0,0,0),(398219,3,0,0,0,0),(398227,3,0,0,0,0),(398249,3,0,0,0,0),(398267,3,0,0,0,0),(398303,3,0,0,0,0),(398323,3,0,0,0,0),(398339,3,0,0,0,0),(398347,3,0,0,0,0),(398353,3,0,0,0,0),(398369,3,0,0,0,0),(398393,3,0,0,0,0),(398407,3,0,0,0,0),(398423,3,0,0,0,0),(398459,3,0,0,0,0),(398467,3,0,0,0,0),(398473,3,0,0,0,0),(398477,3,0,0,0,0),(398509,3,0,0,0,0),(398543,3,0,0,0,0),(398549,3,0,0,0,0),(398557,3,0,0,0,0),(398569,3,0,0,0,0),(398627,3,0,0,0,0),(398669,3,0,0,0,0),(398683,3,0,0,0,0),(398729,3,0,0,0,0),(398759,3,0,0,0,0),(398813,3,0,0,0,0),(398857,3,0,0,0,0),(398863,3,0,0,0,0),(398887,3,0,0,0,0),(398933,3,0,0,0,0),(398969,3,0,0,0,0),(398977,3,0,0,0,0),(398989,3,0,0,0,0),(399023,3,0,0,0,0),(399059,3,0,0,0,0),(399067,3,0,0,0,0),(399079,3,0,0,0,0),(399097,3,0,0,0,0),(399107,3,0,0,0,0),(399137,3,0,0,0,0),(399149,3,0,0,0,0),(399163,3,0,0,0,0),(399173,3,0,0,0,0),(399227,3,0,0,0,0),(399263,3,0,0,0,0),(399277,3,0,0,0,0),(399283,3,0,0,0,0),(399353,3,0,0,0,0),(399389,3,0,0,0,0),(399403,3,0,0,0,0),(399409,3,0,0,0,0),(399433,3,0,0,0,0),(399439,3,0,0,0,0),(399473,3,0,0,0,0),(399493,3,0,0,0,0),(399499,3,0,0,0,0),(399523,3,0,0,0,0),(399557,3,0,0,0,0),(399577,3,0,0,0,0),(399583,3,0,0,0,0),(399587,3,0,0,0,0),(399613,3,0,0,0,0),(399643,3,0,0,0,0),(399647,3,0,0,0,0),(399667,3,0,0,0,0),(399677,3,0,0,0,0),(399689,3,0,0,0,0),(399719,3,0,0,0,0),(399727,3,0,0,0,0),(399739,3,0,0,0,0),(399769,3,0,0,0,0),(399787,3,0,0,0,0),(399793,3,0,0,0,0),(399853,3,0,0,0,0),(399887,3,0,0,0,0),(399899,3,0,0,0,0),(399913,3,0,0,0,0),(399937,3,0,0,0,0),(399979,3,0,0,0,0),(399983,3,0,0,0,0),(399989,3,0,0,0,0),(400033,3,0,0,0,0),(400067,3,0,0,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in


theorem pmScan2PackedBench313163Block25Good : pmScan2PackedBench313163Block25.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by decide +kernel

def pmScan2PackedBench313163 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := pmScan2PackedBench313163Block0 ++ pmScan2PackedBench313163Block1 ++ pmScan2PackedBench313163Block2 ++ pmScan2PackedBench313163Block3 ++ pmScan2PackedBench313163Block4 ++ pmScan2PackedBench313163Block5 ++ pmScan2PackedBench313163Block6 ++ pmScan2PackedBench313163Block7 ++ pmScan2PackedBench313163Block8 ++ pmScan2PackedBench313163Block9 ++ pmScan2PackedBench313163Block10 ++ pmScan2PackedBench313163Block11 ++ pmScan2PackedBench313163Block12 ++ pmScan2PackedBench313163Block13 ++ pmScan2PackedBench313163Block14 ++ pmScan2PackedBench313163Block15 ++ pmScan2PackedBench313163Block16 ++ pmScan2PackedBench313163Block17 ++ pmScan2PackedBench313163Block18 ++ pmScan2PackedBench313163Block19 ++ pmScan2PackedBench313163Block20 ++ pmScan2PackedBench313163Block21 ++ pmScan2PackedBench313163Block22 ++ pmScan2PackedBench313163Block23 ++ pmScan2PackedBench313163Block24 ++ pmScan2PackedBench313163Block25

theorem pmScan2PackedBench313163Good : pmScan2PackedBench313163.all (fun c => pmScanPackedCell (1692576*(313163-1)*(c.1-1)) (1692565*313163*c.1) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) = true := by

  simp only [pmScan2PackedBench313163,List.all_append,Bool.true_and,Bool.and_true,pmScan2PackedBench313163Block0Good,pmScan2PackedBench313163Block1Good,pmScan2PackedBench313163Block2Good,pmScan2PackedBench313163Block3Good,pmScan2PackedBench313163Block4Good,pmScan2PackedBench313163Block5Good,pmScan2PackedBench313163Block6Good,pmScan2PackedBench313163Block7Good,pmScan2PackedBench313163Block8Good,pmScan2PackedBench313163Block9Good,pmScan2PackedBench313163Block10Good,pmScan2PackedBench313163Block11Good,pmScan2PackedBench313163Block12Good,pmScan2PackedBench313163Block13Good,pmScan2PackedBench313163Block14Good,pmScan2PackedBench313163Block15Good,pmScan2PackedBench313163Block16Good,pmScan2PackedBench313163Block17Good,pmScan2PackedBench313163Block18Good,pmScan2PackedBench313163Block19Good,pmScan2PackedBench313163Block20Good,pmScan2PackedBench313163Block21Good,pmScan2PackedBench313163Block22Good,pmScan2PackedBench313163Block23Good,pmScan2PackedBench313163Block24Good,pmScan2PackedBench313163Block25Good]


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


theorem pmScan2Endpoint311603RawTop : pmScan2Top 311603=402588 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan2Endpoint311603Coverage :
    (pmScan2PackedBench311603.map Prod.fst) =
      (pmScanUKeys.filter fun u => decide (311603<u ∧ u≤402588)) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan2Endpoint311603Exact (u : ℕ) (hu : u ∈ List.range' (311603+1) (pmScan2Top 311603-311603))
    (hp : pmScanPrimeGate u) :
    pmScanInner (1692576*(311603-1)*(u-1)) (1692565*311603*u) u = true := by
  have hr : 311603 < u ∧ u ≤ 402588 := by
    rw [pmScan2Endpoint311603RawTop] at hu
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hu
    simp only [Nat.one_mul] at he
    omega
  have hu0 : u∈pmScanUKeys := pmScanUKeysComplete u (by omega) (by omega) hp
  have hum : u∈pmScanUKeys.filter (fun u => decide (311603<u ∧ u≤402588)) :=
    List.mem_filter.mpr ⟨hu0,decide_eq_true hr⟩
  rw [←pmScan2Endpoint311603Coverage] at hum
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hum
  exact pmScanPackedCellSound _ _ _ _ _ _ _ _ (List.all_eq_true.mp pmScan2PackedBench311603Good c hc)


theorem pmScan2Endpoint313163RawTop : pmScan2Top 313163=400068 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan2Endpoint313163Coverage :
    (pmScan2PackedBench313163.map Prod.fst) =
      (pmScanUKeys.filter fun u => decide (313163<u ∧ u≤400068)) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem pmScan2Endpoint313163Exact (u : ℕ) (hu : u ∈ List.range' (313163+1) (pmScan2Top 313163-313163))
    (hp : pmScanPrimeGate u) :
    pmScanInner (1692576*(313163-1)*(u-1)) (1692565*313163*u) u = true := by
  have hr : 313163 < u ∧ u ≤ 400068 := by
    rw [pmScan2Endpoint313163RawTop] at hu
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hu
    simp only [Nat.one_mul] at he
    omega
  have hu0 : u∈pmScanUKeys := pmScanUKeysComplete u (by omega) (by omega) hp
  have hum : u∈pmScanUKeys.filter (fun u => decide (313163<u ∧ u≤400068)) :=
    List.mem_filter.mpr ⟨hu0,decide_eq_true hr⟩
  rw [←pmScan2Endpoint313163Coverage] at hum
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hum
  exact pmScanPackedCellSound _ _ _ _ _ _ _ _ (List.all_eq_true.mp pmScan2PackedBench313163Good c hc)

theorem goal : (
  (let test (s v : ℕ) : Bool :=
    let f := 1692576*(s-1)*(v-1)
    let e := f-1692565*s*v
    let h := 2*f/e
    decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
  let cut (w : ℕ → Bool) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) 26 0
  let t : ℕ := 311603
  let A := 1692576*(t-1)
  let B := 1692565*t
  let top := min 653999 (min (17*A/(8*(A-B))) (cut (test t)))
  ∀ u ∈ List.range' (t+1) (top-t), (¬5 ∣ u-1 ∧ ¬7 ∣ u-1 ∧ ¬37 ∣ u-1 ∧ ¬1307 ∣ u-1 ∧ u.Prime) →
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
  else true) = true) ∧
  (let test (s v : ℕ) : Bool :=
    let f := 1692576*(s-1)*(v-1)
    let e := f-1692565*s*v
    let h := 2*f/e
    decide (36*e ≤ h*(h+1) ∧ 8*e*e*e ≤ f*f)
  let cut (w : ℕ → Bool) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun j recL z => if w (z+2^j) then recL (z+2^j) else recL z) 26 0
  let t : ℕ := 313163
  let A := 1692576*(t-1)
  let B := 1692565*t
  let top := min 653999 (min (17*A/(8*(A-B))) (cut (test t)))
  ∀ u ∈ List.range' (t+1) (top-t), (¬5 ∣ u-1 ∧ ¬7 ∣ u-1 ∧ ¬37 ∣ u-1 ∧ ¬1307 ∣ u-1 ∧ u.Prime) →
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
  else true) = true)
) :=
  by
    exact ⟨pmScan2Endpoint311603Exact,pmScan2Endpoint313163Exact⟩
end ProofMeshHelpers
example : proofMeshFrozenType := @goal
end ProofMesh.Node_blue_p411_comparison_two_rows_old
end

#print axioms ProofMesh.Node_blue_p411_comparison_two_rows_old.goal
