import BlueHalfBand
open Finset
open BlueCenteredPhysical (z0 layers)
namespace BlueDiscreteHalf
noncomputable section
set_option maxHeartbeats 1000000

def plus (r : ℝ) (M n : ℕ) :=
  ∑ i ∈ range (n+1), ((wave r M i + wave r M (n-i))/2)^2
def minus (r : ℝ) (M n : ℕ) :=
  ∑ i ∈ range (n+1), ((wave r M i - wave r M (n-i))/2)^2
lemma diff (r : ℝ) (M n : ℕ) : plus r M n - minus r M n = pair r M n := by
  unfold plus minus pair
  rw [←sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

def legal (n a : ℕ) (r : ℝ) : Prop :=
  let k := Nat.clog 2 n
  a ≤ k ∧ (2:ℝ)^a ≤ ((k:ℝ)+1)^2 ∧ 0 ≤ r ∧ r ≤ 1 ∧ (1-r)*(2:ℝ)^k ≤ ((k:ℝ)+1)^2

lemma baseline (n : ℕ) : legal n 0 1 := by
  have h := Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)
  unfold legal
  simp only [Nat.zero_le,pow_zero,sub_self,zero_mul]
  constructor
  · trivial
  exact ⟨by nlinarith,by norm_num,le_rfl,sq_nonneg _⟩

theorem uniform_band (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n → ∀ a r, legal n a r →
    |tri n z0 - (plus r (2^a) n - minus r (2^a) n)| ≤ A*n*(Real.log n)^2 := by
  obtain ⟨C,hc,h⟩ := band rh
  refine ⟨72*C,by positivity,?_⟩
  intro n hn a r hleg
  let k := Nat.clog 2 n
  have hk' : n ≤ 2^k := Nat.le_pow_clog (by decide) n
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at hk'
    omega
  have hl : 2^k < 2*n := by
    have hh : 2^(k-1) < n := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by change k-1 < k;omega)
    have h := Nat.mul_lt_mul_of_pos_left hh (by decide : 0 < 2)
    rwa [←pow_succ', Nat.sub_add_cancel hk] at h
  obtain ⟨ha,h2,h0,h1,hr⟩ := hleg
  rw [diff]
  refine (h k n a hk' ha h2 r h0 h1 hr).trans ?_
  have hpow : (2:ℝ)^k ≤ 2*(n:ℝ) := by exact_mod_cast hl.le
  have hlog : (k:ℝ)+1 ≤ 6*Real.log n := layers n hn
  calc
    _ ≤ C*(2*(n:ℝ))*(6*Real.log n)^2 := by gcongr
    _ = _ := by ring

def SignedTest : Prop := ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n → ∃ a r, legal n a r ∧
    |plus r (2^a) n - minus r (2^a) n| ≤ B*n*(Real.log n)^2

theorem equivalent (rh : RiemannHypothesis) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 (n-i),
        (ArithmeticFunction.vonMangoldt i - 1) * (ArithmeticFunction.vonMangoldt j - 1)| ≤
        C*n*(Real.log n)^2) ↔ SignedTest := by
  obtain ⟨A,ha,h⟩ := uniform_band rh
  constructor
  · rintro ⟨C,hc,hc'⟩
    refine ⟨A+C,by positivity,?_⟩
    intro n hn
    refine ⟨0,1,baseline n,?_⟩
    have p : |tri n z0| ≤ C*n*(Real.log n)^2 := hc' n hn
    rw [abs_le]
    have q := abs_le.mp (h n hn _ _ (baseline n))
    constructor <;> linarith only [q.1,q.2,(abs_le.mp p).1,(abs_le.mp p).2]
  · rintro ⟨B,hb,hb'⟩
    refine ⟨A+B,by positivity,?_⟩
    intro n hn
    obtain ⟨a,r,hl,hp⟩ := hb' n hn
    change |tri n z0| ≤ _
    rw [abs_le]
    have q := abs_le.mp (h n hn a r hl)
    constructor <;> linarith only [q.1,q.2,(abs_le.mp hp).1,(abs_le.mp hp).2]
end
end BlueDiscreteHalf
#print axioms BlueDiscreteHalf.uniform_band
#print axioms BlueDiscreteHalf.equivalent
