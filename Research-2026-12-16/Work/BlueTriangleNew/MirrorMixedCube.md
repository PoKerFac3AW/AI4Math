# All reflected mixed numerators for g above the cube-root line

This is a paper estimate on the actual masked integral of
BlueMirrorAssembly, refining MirrorBeyondProduct and MirrorBeyondTaper.
No assumption on cancellation of Mobius coefficients is needed for
the power-saving part. For each fixed delta>0 the mixed part q<=Q<q'
with g=gcd(q,q')>=X^(1/3+delta) and lcm(q,q')>X contributes
O_{delta,H}(X/L^H) for every fixed H. The portion with lcm>8X
can be included in a union of dyadic boxes all having a power saving.
No assertion is made here for small g.

As there, q=gu, q'=gv, (u,v)=1, g,u,v,a have dyadic sizes G,U,V,Y.
Here Y is the size of the first numerator. Put P=GUV/X. Terms
in a given box are restricted to q<=sqrt(XL)<q'<=3X. On boxes
P>=1 one need not impose the extra joint cutoff lcm>X: equality
can occur only if g=G,u=U,v=V and GUV=X. In particular all three
are powers of two, and gv then fails to be squarefree for X large.
The sole additional lower cutoff g>=X^(1/3+delta) is an interval.

We claim each such box contributes O_delta(X^(1-eta)) for some
eta>0, **without any lower bound on Y except Y>=1**. This does not
follow just by substituting a small Y into (6) of MirrorBeyondProduct.

## 1. Reuse the opened kernel, not the positive-energy majorant

Follow MirrorBeyondProduct sections 1-2 and MirrorBeyondTaper.
All the changes are explicit here. The integration variable is
t=X(alpha-a/q), |t|<<L^3, the mirror phase e(Xa/(scu)) with
g=sc, and the taper in the other kernel is chi(n) exp(-n/X).
We now have gv>Q as a genuine lower cutoff; since
  V >= X/(G U) >> sqrt(X/L),   G >> X^(1/3+delta),
it is automatic on P>=1 boxes for large X. The upper cutoff
gv<=3X again follows from log_+. The cutoff on gu is c-only.
The truncation f<<P L^3 used k=av-a'u nonzero, which also holds
here even for u=1 at the original primitive level. When u=1
the intermediate nonprimitive terms with k=0 need special care:
they are treated separately in section 3. For now assume u>1,
so k cannot vanish even after opening the second primitive test.
The first frequency is at least a/q>=1/sqrt(XL), safely away
from the lower edge of W on the relevant scale.

In (5) of MirrorBeyondProduct the four individual contributions
to the normalized cost, before summing f,d,h, are
  sqrt(P/Y)/(sqrt(s) f^(3/2) d^(3/2) h),
  1/(sqrt(s) f d h),
  sqrt(P/Y) U/(sqrt(V) f d^2 h^2),
  U/(sqrt(V f) d^(3/2) h^2).
Logarithmic and divisor factors are X^{o(1)}. After sums over
f<=C P L^3,d,h this is
  X^{o(1)} [ (1+sqrt(P/Y))/sqrt(s) + U sqrt(P/V) ].          (1)
For c~C=G/s the first phase has scale F=X Y/(G U). We will
replace (1) after c averaging by
  X^{o(1)} [ (1+sqrt(P/Y)) (F^(1/6)/sqrt(G)+F^(-1/6))
                           + U sqrt(P/V) ].                (2)

## 2. An effective squarefree reciprocal estimate

For each e in the joint test in MirrorBeyondProduct section 3
we have e squarefree. If e shares a prime with the excluded integer
D0=s u f m_1 m_2 a the c sum is zero. Otherwise c=e n and
mu(c)^2 1_{(c,D0)=1} = mu(n)^2 1_{(n,e D0)=1}.
The c interval maximum for this e is at most
  X^{o(1)} [ (C/e)^(1/2) F^(1/6) + (C/e) F^(-1/6) ].         (3)
To verify it expand the squarefree test by l^2|n and the
coprimality by p|n,p|e D0. For each pair put m=lcm(l^2,p),
H=C/(em). On a nonempty interval H is bounded below by a fixed
positive constant. For n=m z the third derivative of the phase
in z~H has absolute size comparable to F/H^3. The classical
van der Corput third derivative bound on an arbitrary subinterval is
  O(H (F/H^3)^(1/6) + H^(1/2) (F/H^3)^(-1/6))
    = O(H^(1/2) F^(1/6) + H F^(-1/6)).
For H bounded the trivial estimate also suffices; the derivative
bound with the actual interval length has those lengths only as
positive powers in the first display. Sum over l using m>=l^2
and over the X^{o(1)} possible p. This proves (3).

Divide (3) by C, apply also the trivial 1/e, and recall the w
energy gain sqrt(gcd(e,d)/e) in (4) of the earlier note.
Summation over e<=2C loses only X^{o(1)}, since
 sum_{e<=2C} sqrt(gcd(e,d))/e
   <= sum_{b|d} sqrt(b) sum_{b|e,e<=2C} 1/e << X^{o(1)}.
There is no loss from c,w joint partial summation by the mixed
variation argument in that note. Thus for fixed s the multiplier
on the first term of (1) can be taken to be
  X^{o(1)} (sqrt(s/G) F^(1/6) + F^(-1/6)),
while the last term uses the trivial estimate. To return to the
unrestricted normalized cost multiply by C/G=1/s and sum over s
(the new ordering is over all s<=2G, not just divisors of a
fixed integer). This proves (2).

The first term of (2) without sqrt(P/Y) saves a power since
F>>sqrt(X/L), F<<X and G>>X^(1/3+delta). For the other terms,
P<=3U, Y>=1, and U<=sqrt(XL)/G. Consequently
 (P/Y) F^(1/3)/G << (X U^2/G^4)^(1/3) << L^(1/3) X^(-2 delta),
 (P/Y) F^(-1/3) << U (X/L)^(-1/6) << L^(2/3) X^(-delta),
 U^2 P/V = G U^3/X <= X^(1/2) L^(3/2)/G^2.
All save fixed powers. This establishes the polynomial assertion
for P>=1,u>1.

## 3. Bounded P, crossing boxes, and u=1

If u=1 then D=gv<=3X, hence P<=3. More generally for boxes
1/8<=P<=8 we use SignedLcmBV directly on the *primitive*
coefficient before the Ramanujan opening. Its proof needs only
the progression conditions, the narrow support, and the denominator
size cutoffs as intervals in v; it does not require the smaller
q to exceed Q. Here V>>sqrt(X/L), U<<X^(1/6-delta) sqrt L,
so U<=sqrt(V)/L^B for any prescribed B at sufficiently large X.
All choices X<D<=8X and D> X within a crossing box are intervals
in v. The factor e(X alpha) does not depend on v at fixed alpha.
As in BlueMirrorAssembly, the band expansion to L^3/X simply
enlarges fixed powers of L in variation, k count and integration
length. Thus this portion costs O_{delta,H}(X/L^H).
This treats u=1 without incorrectly truncating k=0 in an expanded
nonprimitive sum.

All dyadic boxes with P>8 enjoy the power saving; the same proof
applies to boxes with 1<=P<=8,u>1. There are only polynomially
many boxes in L. The selected mixed region is therefore bounded
as stated, including every numerator. The argument is specific
to reflection and does not imply Central.
