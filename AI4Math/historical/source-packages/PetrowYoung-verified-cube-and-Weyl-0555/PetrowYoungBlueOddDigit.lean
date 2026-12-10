import PetrowYoungBlueCurvature
import PetrowYoungBlueDepth
open Finset Complex PetrowYoungMixed PetrowYoungCurvature
open scoped Classical ComplexConjugate
namespace PetrowYoungOddDepth
noncomputable section
set_option maxHeartbeats 900000
variable {R:Type*} [CommRing R]
lemma jet_eq {δ a b x y:R} (h:δ*x=δ*y) : jet δ a b x=jet δ a b y:=by
  have f (t:R):jet δ a b t=1+a*(δ*t)+b*(δ*t)^2:=by unfold jet;ring
  rw [f,f,h]
lemma jet_quot (δ a b c d x:R) (hn:δ^3=0):
    jet δ a b x=jet δ (a-c) (b-d-(a-c)*c) x*jet δ c d x :=by
  have h₄:δ^4=0:=by rw [show 4=3+1 by decide,pow_succ,hn,zero_mul]
  unfold jet;ring_nf;simp [hn,h₄]

lemma lift_eq {s p A B:ℕ} (h:A≡B [MOD s*p]) :
    (s:ZMod (s^2*p))*(A:ZMod (s^2*p))=(s:ZMod (s^2*p))*(B:ZMod (s^2*p)):=by
  rw [←Nat.cast_mul,←Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  simpa only [sq,mul_assoc] using h.mul_left' s

theorem jet_digit_bound {p s:ℕ} (hp:p.Prime) (hs:0<s) (hps:p∣s)
    [NeZero (s*p)] [NeZero (s^2*p)] (χ:DirichletCharacter ℂ (s^2*p)) (hc:χ.IsPrimitive)
    (a b:ZMod (s^2*p))
    (hcur:ZMod.castHom (dvd_mul_left p (s^2)) (ZMod p) (2*b-a^2)≠0) :
    ‖∑ x:ZMod (s*p),χ (jet (s:ZMod (s^2*p)) a b (x.val:ZMod (s^2*p)))‖^2≤((s^2*p:ℕ):ℝ) :=by
  letI : NeZero p:=⟨hp.ne_zero⟩
  let Q:=s^2*p
  let R:=ZMod Q
  let M:=s*p
  let δ:R:=s
  let C:=2*b-a^2
  let π: R→+*ZMod p:=ZMod.castHom (dvd_mul_left p (s^2)) _
  let σ:ZMod M→+*ZMod p:=ZMod.castHom (dvd_mul_left p s) _
  have hnil:δ^3=0:=by
    change (s:ZMod (s^2*p))^3=0
    rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    rw [show s^3=s^2*s by ring];exact Nat.mul_dvd_mul_left (s^2) hps
  let F (x:ZMod M):=χ (jet δ a b (x.val:R))
  have hFu (x:ZMod M):‖F x‖=1:=by
    obtain ⟨u,hu⟩:=jet_unit δ a b (x.val:R) hnil
    change ‖χ _‖=1;rw [←hu];exact χ.unit_norm_eq_one u
  have feq (x:ZMod M) (l:ℕ) (e:(l:ZMod M)=x): F x=χ (jet δ a b (l:R)):=by
    apply congrArg χ;apply jet_eq
    exact lift_eq ((ZMod.natCast_eq_natCast_iff ..).mp ((ZMod.natCast_zmod_val x).trans e.symm))
  let H:=univ.filter (fun x:ZMod M=>σ x=0)
  have hcard:H.card≤s:=by
    exact PetrowYoungDepth.fiber (n:=p) (M:=M) (c:=s) (Nat.mul_comm ..) σ 0
  have killh (h:ZMod M) (he:h∉H):auto F h=0:=by
    letI :Fact p.Prime:=⟨hp⟩
    have hh:σ h≠0:=by simpa only [H,mem_filter,mem_univ,true_and] using he
    have hy:(h.val:ZMod p)≠0:=by rw [←ZMod.natCast_zmod_val h,map_natCast] at hh;exact hh
    let t:R:=(h.val:R)*C
    let z:=χ (1+δ^2*t)
    have hz:z≠1:=by
      intro hx
      have htmp:= (mixed_kernel (m:=s^2) (n:=p) (by positivity) hp.pos (hps.trans (dvd_pow_self s (by decide:2≠0))) χ hc t).mp (by simpa only [z,δ,Nat.cast_pow] using hx)
      have hx0:π t=0:=by rw [←ZMod.natCast_zmod_val t,map_natCast];exact (ZMod.natCast_eq_zero_iff ..).mpr htmp
      change π ((h.val:R)*C)=0 at hx0;rw [map_mul,map_natCast] at hx0
      exact (mul_ne_zero hy hcur) hx0
    apply kill F h 1 z hz
    intro x
    have e₁:=feq (x+1+h) (x.val+1+h.val) (by simp)
    have e₂:=feq (x+1) (x.val+1) (by simp)
    have e₃:=feq (x+h) (x.val+h.val) (by simp)
    have e0:=congrArg χ (jet_cocycle δ a b (x.val:R) (h.val:R) hnil)
    simp only [map_mul] at e0
    have ec:F (x+1+h)*F x=z*F (x+h)*F (x+1):=by
      rw [e₁,e₂,e₃];simp only [Nat.cast_add,Nat.cast_one]
      change χ (jet δ a b ((x.val:R)+1+h.val))*χ (jet δ a b (x.val:R))=χ (1+δ^2*((h.val:R)*C))*_ * _
      rw [show (x.val:R)+1+h.val=(x.val:R)+h.val+1 by ring,←mul_assoc (δ^2)]
      exact e0
    rw [←Complex.inv_eq_conj (hFu _),←Complex.inv_eq_conj (hFu _)]
    have h₁ : F (x+1)≠0:=by intro ht;have en:=hFu (x+1);simp [ht] at en
    have h₂ : F x≠0:=by intro ht;have en:=hFu x;simp [ht] at en
    field_simp;linear_combination ec
  have h:=digit_bound F (fun x=>(hFu x).le) H killh
  rw [ZMod.card] at h
  apply h.trans
  exact_mod_cast (show H.card*M ≤ s^2*p from (Nat.mul_le_mul_right _ hcard).trans_eq (by dsimp [M];ring))
end
end PetrowYoungOddDepth
#print axioms PetrowYoungOddDepth.jet_digit_bound