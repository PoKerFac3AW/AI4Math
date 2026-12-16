import BlueTotalHaar
open Finset ArithmeticFunction BlueCenteredPhysical
namespace TriangleSharp.BluePrimeGap
noncomputable section

def centers (N H : ℕ) := Icc (N/2-2*H) (N/2+2*H)
def primeBox (N G i : ℕ) := (Ioc (i-2*G) i).filter fun p => p.Prime ∧ N ≤ p^2
def near (N H G m : ℕ) := (Ioc 0 (m-1)).filter fun p =>
    N ≤ m+3*H ∧ p ≤ m-p+G ∧ m-p ≤ p+G ∧ p.Prime ∧ (m-p).Prime

lemma count_box (N H G : ℕ) (hn : 16 ≤ N) (hh : 8*H ≤ N) (hg : G ≤ H) :
    (∑ m ∈ range (N+1), (near N H G m).card)*G ≤
      ∑ i ∈ centers N H, (primeBox N G i).card^2 := by
  let A := (range (N+1)).sigma (near N H G)
  let B := (centers N H).sigma (fun i => primeBox N G i ×ˢ primeBox N G i)
  have inj : (A ×ˢ range G).card ≤ B.card := by
    let f : ((Σ _ : ℕ, ℕ) × ℕ) → (Σ _ : ℕ, ℕ × ℕ) :=
      fun x => ⟨max x.1.2 (x.1.1-x.1.2) + x.2, x.1.2, x.1.1-x.1.2⟩
    apply card_le_card_of_injOn f
    · rintro ⟨⟨m,p⟩,j⟩ hx
      simp only [A,mem_coe,mem_product,mem_sigma,mem_range,near,mem_filter,mem_Ioc] at hx
      obtain ⟨⟨hm,⟨⟨a,b⟩,c,d,e,hp,hq⟩⟩,hj⟩ := hx
      have high (v : ℕ) (h : N ≤ 4*v) : N ≤ v^2 := by
        have : 4 ≤ v := by omega
        nlinarith
      simp only [B,mem_coe,f,mem_sigma,mem_product,centers,mem_Icc,primeBox,mem_filter,mem_Ioc]
      exact ⟨⟨by omega,by omega⟩,⟨⟨by omega,by omega⟩,hp,high p (by omega)⟩,
        ⟨by omega,by omega⟩,hq,high (m-p) (by omega)⟩
    · rintro ⟨⟨m,p⟩,j⟩ hx ⟨⟨n,q⟩,k⟩ hy e
      simp only [A,mem_coe,mem_product,mem_sigma,mem_range,near,mem_filter,mem_Ioc] at hx hy
      have a := congrArg (fun z : (Σ _ : ℕ, ℕ × ℕ) => z.1) e
      have b := congrArg (fun z : (Σ _ : ℕ, ℕ × ℕ) => z.2.1) e
      have c := congrArg (fun z : (Σ _ : ℕ, ℕ × ℕ) => z.2.2) e
      change p=q at b
      change m-p=n-q at c
      change max p (m-p)+j=max q (n-q)+k at a
      have h : m=n := by omega
      have u : j=k := by omega
      subst n q k
      rfl
  simpa only [A,B,card_product,card_range,card_sigma,sq] using inj

lemma box_mass (N G i : ℕ) (hn : 16 ≤ N) (hi : i ≤ N) :
    ((primeBox N G i).card:ℝ)^2*(Real.log N)^2 ≤
      8*(win raw N (2*G) i)^2 + 32*(G:ℝ)^2 := by
  have lo : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have a : ((primeBox N G i).card:ℝ)*Real.log N ≤
      2*∑ p ∈ Ioc (i-2*G) i, vonMangoldt p := by
    calc
      _ = ∑ _p ∈ primeBox N G i, Real.log N := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ primeBox N G i, 2*vonMangoldt p := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨_,hp1,hp2⟩ := mem_filter.mp hp
        rw [vonMangoldt_apply_prime hp1]
        have q := Real.log_le_log (by positivity : (0:ℝ) < N) (show (N:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast hp2)
        rw [Real.log_pow] at q
        simpa using q
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg))
          (by norm_num)
  have e : win raw N (2*G) i = (∑ p ∈ Ioc (i-2*G) i, vonMangoldt p) -
      ((i-(i-2*G):ℕ):ℝ) := by
    have t : (Icc 1 N).filter (fun p => p ≤ i ∧ i < p+2*G) = Ioc (i-2*G) i := by
      ext p; simp only [mem_filter,mem_Icc,mem_Ioc]; omega
    unfold win
    rw [← sum_filter,t]
    simp [raw,sum_sub_distrib,Nat.card_Ioc]
  have c : ((i-(i-2*G):ℕ):ℝ) ≤ 2*G := by exact_mod_cast (show i-(i-2*G) ≤ 2*G by omega)
  have h : ((primeBox N G i).card:ℝ)*Real.log N ≤ 2*win raw N (2*G) i+4*G := by linarith
  have q := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow] at q
  linarith [sq_nonneg (2*win raw N (2*G) i-4*G)]

theorem charge (N H G : ℕ) (hn : 16 ≤ N) (hh : 8*H ≤ N) (hg : G ≤ H) (gp : 0 < G)
    (C : ℝ) (hc : 0 ≤ C) (s : SelbergInput C) :
    (∑ m ∈ range (N+1), ((near N H G m).card:ℝ))*(Real.log N)^2 ≤
      512*C*N*(1+Real.log N)^2 + 160*H*G := by
  have f : (∑ m ∈ range (N+1), ((near N H G m).card:ℝ))*(G:ℝ) ≤
      ∑ i ∈ centers N H, ((primeBox N G i).card:ℝ)^2 := by
    exact_mod_cast count_box N H G hn hh hg
  have cn (i : ℕ) (hi : i ∈ centers N H) : i ≤ N := by
    simp only [centers,mem_Icc] at hi
    omega
  have l : ((centers N H).card:ℝ) ≤ 5*H := by
    have z : (centers N H).card ≤ 5*H := by
      rw [centers,Nat.card_Icc]; omega
    exact_mod_cast z
  have u : (∑ i ∈ centers N H, (win raw N (2*G) i)^2) ≤ energy raw N (2*G) :=
    sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (cn i hi))) (fun _ _ _ => sq_nonneg _)
  have t := (J_window N N (by omega) le_rfl C hc (from_integral C s)) (2*G)
  rw [min_eq_left (by omega : 2*G ≤ N)] at t
  push_cast at t
  apply le_of_mul_le_mul_right _ (show 0 < (G:ℝ) by positivity)
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right f (sq_nonneg _)).trans
  rw [sum_mul]
  apply (sum_le_sum (fun i hi => box_mass N G i hn (cn i hi))).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ 32*(G:ℝ)^2 by positivity)]

theorem prime_removal (N X J G : ℕ) (hn : 16 ≤ N) (hh : 8*2^J ≤ N)
    (hg : G ≤ 2^J) (gp : 0 < G) (cut : ∀ k < J, 2*2^k ≤ X)
    (C : ℝ) (hc : 0 ≤ C) (s : SelbergInput C)
    (budget : (2:ℝ)^J*G ≤ N*(Real.log N)^2) :
    (∑ k ∈ range J,
      |primeHBand N X (2^k) - farHB N X (2^k) (near N (2^J) G)|) ≤
    (96768*C + 3360)*N*(Real.log N)^2 := by
  apply (BlueTotal.adaptive N X J _ cut).trans
  have a := charge N _ _ hn hh hg gp C hc s
  push_cast at a
  have l := log_lower N (by omega)
  have h : 1+Real.log N ≤ 3*Real.log N := by linarith
  have t := pow_le_pow_left₀ (by linarith) h 2
  linarith [mul_le_mul_of_nonneg_left t (show 0 ≤ C*N by positivity)]

lemma precise (N J G X M k d e i : ℕ) (hd : d < 2*2^k) (he : e < 2*2^k)
    (hk : k < J) (cut : 2*2^k ≤ X) (hm : N ≤ M + 2*2^k) (hi : i ∈ active X M)
    (hp : (i-d).Prime) (hq : (M-i-e).Prime) :
    i ∈ active X M \ strip X M d e (near N (2^J) G) ↔
      i-d + G < M-i-e ∨ M-i-e + G < i-d := by
  have v : 2*2^k ≤ (2:ℕ)^J := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hk
  have a := (mem_filter.mp hi).2
  have q : M-d-e-(i-d)=M-i-e := by omega
  simp only [mem_sdiff,strip,mem_filter,hi,true_and,near,mem_Ioc,q,hp,hq]
  omega

end
end TriangleSharp.BluePrimeGap
#print axioms TriangleSharp.BluePrimeGap.count_box
#print axioms TriangleSharp.BluePrimeGap.box_mass
#print axioms TriangleSharp.BluePrimeGap.charge
#print axioms TriangleSharp.BluePrimeGap.prime_removal
#print axioms TriangleSharp.BluePrimeGap.precise
