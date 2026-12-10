import PetrowYoungBlueCorrCRT
import PetrowYoungBlueHigherPower
open Finset Polynomial PetrowYoungMoment PetrowYoungWeights PetrowYoungGeneral
open scoped Classical
namespace PetrowYoungCRT
noncomputable section
set_option maxHeartbeats 900000
lemma wt_le {m n B:ℕ} (hd:m∣n) (hn:0<n) (a b:Fin B):w m a b≤w n a b:=by
  unfold w;split
  · rfl
  · exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans hd) (Nat.gcd_dvd_right ..))
lemma transport {x y r:ℕ} [NeZero x] [NeZero y] {K:ℝ} (e:x=y) (h:Good x r K):Good y r K:=by subst y;exact h
theorem good_prime_power {p a:ℕ} [hp:Fact p.Prime] (ha:2≤a) [NeZero (p^a)] :
    Good (p^a) 2 48:=by
  have pp:=hp.out
  by_cases even:a%2=0
  · let k:=a/2
    let m:=p^k
    have hk:0<k:=by dsimp [k];omega
    have hm:1<m:=Nat.one_lt_pow hk.ne' pp.one_lt
    have he:p^a=m^2:=by dsimp [m];rw [←pow_mul];congr 1;dsimp [k];omega
    have hbase [NeZero m] [NeZero (m^2)]:Good (m^2) 2 48:=by
      intro B χ hc v i hi
      have h:=PetrowYoungAllSquare.marked_all hm χ hc v i hi
      have hfc:m.primeFactors.card=1:=by dsimp [m];rw [Nat.primeFactors_prime_pow hk.ne' pp];simp
      have hcost:(m:ℝ)*(8*3^m.primeFactors.card)≤48*Real.sqrt ((m^2:ℕ):ℝ):=by
        rw [hfc,show ((m^2:ℕ):ℝ)=(m:ℝ)^2 by exact Nat.cast_pow m 2,Real.sqrt_sq (Nat.cast_nonneg _)];nlinarith [show (0:ℝ)≤m from Nat.cast_nonneg m]
      let J (q:ℕ):=∏ j∈univ.erase i,w q (v i) (v j)
      have hJ:J m≤J (m^2):=by apply prod_le_prod';intro j _;exact wt_le (dvd_pow_self m (by decide)) (by positivity) _ _
      exact h.trans (mul_le_mul hcost (by exact_mod_cast hJ) (Nat.cast_nonneg _) (by positivity))
    exact transport he.symm hbase
  · let k:=a/2
    have hk:0<k:=by dsimp [k];omega
    have e:p^a=(p^k)^2*p:=by rw [←pow_mul,←pow_succ];congr 1;dsimp [k];omega
    have hbase:Good ((p^k)^2*p) 2 48:=by
      intro B χ hc v i hi
      exact PetrowYoungCoalesced.marked_odd hk χ hc v i hi
    exact transport e.symm hbase

/-- A positive powerful modulus has no singly occurring prime in its factorization. -/
def powerful (q:ℕ):Prop:=∀ p∈q.primeFactors,2≤q.factorization p

theorem good_powerful (q:ℕ) [NeZero q] (hq:1<q) (hw:powerful q) :
    Good q 2 (48^(q.primeFactors.card):ℝ):=by
  have aux (t:ℕ):∀ [NeZero t],1<t→powerful t→Good t 2 (48^t.primeFactors.card:ℝ):=by
    induction t using Nat.recOnPrimeCoprime with
    | zero => intro _ ht;omega
    | prime_pow p a pp =>
      intro _ ht h
      have ha:a≠0:=by intro e;simp [e] at ht
      have hpf:=Nat.primeFactors_prime_pow ha pp
      have h2:=h p (by rw [hpf];simp)
      rw [Nat.factorization_pow_self pp] at h2
      letI :Fact p.Prime:=⟨pp⟩
      simpa only [hpf,card_singleton,pow_one] using good_prime_power (p:=p) (a:=a) h2
    | coprime a b ha hb ab ia ib =>
      intro _ _ hw
      letI :NeZero a:=⟨by omega⟩
      letI :NeZero b:=⟨by omega⟩
      have hset:(a*b).primeFactors=a.primeFactors∪b.primeFactors:=Nat.primeFactors_mul (NeZero.ne _) (NeZero.ne _)
      have hd:Disjoint a.primeFactors b.primeFactors:=by
        refine disjoint_left.mpr ?_;intro p hp hq
        exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one (by
          rw [←ab];exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq))
      have H (p:ℕ): (a*b).factorization p=a.factorization p+b.factorization p:=Nat.factorization_mul_apply_of_coprime ab
      have hx:powerful a:=by
        intro p hp
        have hn:p∉b.primeFactors:=fun hb=>disjoint_left.mp hd hp hb
        have z:b.factorization p=0:=by simpa only [←Finsupp.notMem_support_iff,Nat.support_factorization] using hn
        have h:=hw p (hset ▸ mem_union_left _ hp);simpa [H,z] using h
      have hy:powerful b:=by
        intro p hp
        have hn:p∉a.primeFactors:=fun ha=>disjoint_left.mp hd ha hp
        have z:a.factorization p=0:=by simpa only [←Finsupp.notMem_support_iff,Nat.support_factorization] using hn
        have h:=hw p (hset ▸ mem_union_right _ hp);simpa [H,z] using h
      rw [hset,card_union_of_disjoint hd,pow_add]
      exact good_mul ab (by positivity) (by positivity) (ia ha hx) (ib hb hy)
  exact aux q hq hw
end
end PetrowYoungCRT
#print axioms PetrowYoungCRT.good_powerful