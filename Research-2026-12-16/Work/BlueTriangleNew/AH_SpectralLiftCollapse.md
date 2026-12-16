# Exact two-arm collapse of all p-divisible lifts

This is a finite arithmetic identity. Use AH_SemiprimeAudit_GateConductor §1 and AH_SemiprimeAudit_LiftTail (2), keeping the original units (d,H)=1. C can be either C_hi or C_mid. No GRH or RH is needed for the identity. The lower bound p>T^.69 and h≤T^.30 ensure p∤h; m≤2T^(.30+ε/2)<p. Thus p is never a divisor of m. We keep all primitive conductors containing p, INCLUDING q=p. Do not separately truncate the conductor or a lift divisor.

## 1. The two branches

Write q=ps, H=qct, h=sct squarefree, m=tn, and let A|q denote the character inclusion-exclusion variable of LiftTail (2). For a fixed primitive conductor the A term after summing its primitive characters is

 μ(s)μ(t)μ²(c) / [T p s c φ(c)φ(t)φ(A)]
       · e(nd inverse(Ac mod q/A)/(q/A)),                         (1)

times the common factor
 L^−3 log p G_ε(u_p) Λ(d) log d C(u_d)
       · f(u_h) w(nd/(Tpsc)).
Here e(y)=exp(2πiy) and the phase for modulus one is 1. The condition (n,ps)=1 is retained: no coprimality between n and c or t is inserted. For completeness (1) follows by evaluating
 φ(q)^−1 ∑_{z mod q,unit} e(z/q) ∑_{χ primitive mod q} χ(nd) barχ(cz).
Inclusion-exclusion on the conductor gives μ(A)φ(q/A) on z≡nd/c mod q/A. CRT contributes μ(A) from the independent unit sum modulo A and the phase in (1); the two signs cancel.

Split A=p^j a with j=0,1, put s=ab, r=ac. Then b,r,t are pairwise coprime squarefree, h=brt, H=pbrt and each a|r gives exactly one choice c=r/a, s=ab, A=p^j a. The only a-dependent restriction is (n,a)=1: indeed (n,pb)=1 is common, (t,ac)=(t,r)=1, (b,r)=1, (d,H)=1, and there is no condition (n,c)=1. Neither support nor weight depends on a: f sees brt, w sees nd/(Tpbr), C sees d, G sees p. The condition p>h is automatic. The two phases and coefficient multipliers are respectively

 j=0: e(nd inverse(r mod pb)/(pb)),
 j=1: e(nd inverse(pr mod b)/b)/(p−1).

In both branches the remaining coefficient is μ(b)μ(t)μ(a)/(T p b r φ(r)φ(t)), since φ(a)φ(c)=φ(r). Thus each branch separately contains

 ∑_{a|r,(n,a)=1} μ(a)=1_{r|n},                                  (2)

by squarefreeness of r. In particular K=ac/(ac,n)>1 disappears exactly before estimating any character. This result still holds with any multiplier on p,b,r,t,n,d,j alone, with no smoothness required. It need not hold on a single q=ps, with an a-dependent gate such as HighLift (1), or with q=p alone.

## 2. Collapse r and t

Write n=rv. Then (v,pb)=1 and the phases reduce to

 e(dv/(pb))  +  e(dv inverse(p mod b)/b)/(p−1).                  (3)

Put u=rt. Now h=bu, m=vu, (u,b)=1, (d,pbu)=1 and no condition on (u,v) is present. The support is f(u_{bu}) w(vd/(Tpb)), independent of how u splits. Each r|u gives one pair r,t with t=u/r; squarefreeness gives the exact coefficient

 ∑_{r|u} μ(u/r)/(r φ(u)) = μ(u)/u.                               (4)

Thus the full sum over p-divisible conductors on units is the real part of

 1/(TL³) ∑_{p,b,u,v,d; (u,b)=1, (v,pb)=1, (d,pbu)=1}
     μ(b) μ(u)/(p b u) · log p G_ε(u_p) Λ(d) log d C(u_d)
       · f(u_{bu}) w(vd/(Tpb)) · [the two terms in (3)].           (5)

Here p is prime and u=gcd(h,m) is the physical gcd. Formula (4) still applies to any multiplier depending only on p,b,u,v,d and the branch, including a physical gcd test. With independent weights W(r,t), replace (4) by the exact weighted divisor sum and do not assume it equals μ(u)/u. For example a factor J(u_t) in the original lift leaves μ(u)/φ(u) times ∑_{r|u}μ(r)J(u_{u/r})/r. The second arm in (3) is not an error from the first arm; it is the negative of the projection onto all characters whose conductor omits p. Indeed for fixed h,m on the units the first arm is e(dm/(ph)), and averaging this over the p-component of d gives −e(dv inverse(p mod b)/b)/(p−1) by CRT. This independently checks both signs.

## 3. Relation to the remaining obstacle

Deleting d nonunits before using (5) costs o(1) by GateConductor §1 for the first arm, and no more for the second because of its denominator. Under ordinary RH the first arm with any fixed smooth multiplier W(u_u) vanishing on [0,δ] is negligible to every log power by AH_SpectralPhysicalGCD. The whole second arm without further cuts equals minus the principal term of GateConductor (1) up to o(1) by that note §2, so tends to zero on C_mid only in the successive limits. Formula (5) itself is a regrouping, not cancellation of the remaining short-u first arm. In particular it is not valid to remove HighLift (1) on only one side of (2): the lift gate depends on a, and the cancellation in (2) must retain all its complementary terms.
