# Additive rational portrait of two actual shallow-sieve slots

Paper estimate in the notation of VaughanJointSieve, after fixing
the correction vector and removing the common normalized log cost.
No RH, GRH, or model of random phases is used. This is a single-point
bound and expansion, not yet a signed multi-slot average.

Let 0<e0<1/100 be fixed, A large, X,Y in [A^(.5-e0),A^(.5+e0)],
R=XY. Use e(x)=exp(2 pi i x). In this note write
 G(alpha)=R^(-1/2) sum_{m,n>=1} b_1(m)b_2(n)
                     W(m/X,n/Y)e(alpha m n),
 b_i(r)=sum_{d|r,d<=A^e0} a_i(d),        |a_i(d)|<=1.
Here W is smooth on a fixed compact subrectangle of (0,infinity)^2,
each fixed derivative bounded by A^o(1). This includes the original
m^(-1/2+it) n^(-1/2+it) factors after constant phases and the
displayed normalization, for |t| bounded by a fixed log power.
One may use arbitrary unit twists INSIDE the divisor weights.
All claims hold for (R^(-1) partial_alpha)^j for fixed j>=0 by
replacing W(x,y) with (2 pi i x y)^j W(x,y). Dyadic pieces of
smooth exponent bands cost only logarithmically many such estimates;
for a sum over such pieces the R of each piece is to be used.

Write alpha=a/q+beta, (a,q)=1, 1<=q<=A^.5,
|beta|<=2/(q A^.5), always possible by the Dirichlet principle.
Put P=q(1+R|beta|). Define
 c(q)=sum_{d,f<=A^e0} a_1(d)a_2(f) gcd(q,df)/(q d f),
 I(s)=integral W(x,y)e(sxy) dx dy.
Then
 |G(alpha)| << A^(6 e0+o(1)) + A^o(1) sqrt(R)/P.                  (1)
In fact for P<=A^(.5-3 e0), for every fixed B,
 G(alpha)=sqrt(R) c(q) I(R beta) + O_B(A^(-B)),                 (2)
 |c(q)|<=A^o(1)/q,       |I(s)|<<_B A^o(1) (1+|s|)^(-B).
The main term is independent of the reduced numerator a.
For P>=A^(.5-C e0) with fixed C>=0, (1) costs at most
A^(max(6,C+1)e0+o(1)). On major arcs the statement on derivatives
means differentiating the RHS of (2) at fixed a/q, also at its endpoints.

## Proof

Open d,f, set m=d u, n=f v, U=X/d, V=Y/f, D=df, g=gcd(q,D).
Apply Poisson to v on the full integer line, extending by zero.
Before multiplying by a_1(d)a_2(f) its contribution is
 V/sqrt(R) sum_{u,k} integral W(u/U,y)
                e( V ((aDu-kq)/q+beta D u) y ) dy.                (3)
For this count restrict
             V |h/q+beta D u|<=A^eta,      h=aDu-kq
where 0<eta<e0/4 can be arbitrarily small. The discarded tail is
O_B(A^(-B)) even summed over d,f,u by repeated integration and
spacing V of the frequencies for fixed u. For P<=A^(.5-3e0)
this forces |h|<<A^eta P/V=o(1), hence h=0. For h=0 exactly the
multiples of q/g occur for u, each once. A second Poisson step
in u at spacing q/g gives the zero-frequency integral in (2)
with prefactor U V g/(q sqrt(R))=sqrt(R)g/(qD).
Every nonzero frequency l has magnitude |l|Ug/q; since
       (1+R|beta|) q/(Ug) <= P/U <= A^(-e0),
repeated integration in x gives total error O_B(A^(-B)).
The I bound follows by integrating in y, since x stays away
from zero. For c use gcd(q,D)=sum_{r|q,r|D} phi(r).
Over r|df allocate r=r1 r2 with r1|d and r2|f. Thus
 sum_{d,f<=A^e0,r|df} 1/(df) << tau(r) log^2(2A)/r.
Summing over r|q gives the claimed A^o(1)/q.

In the full Dirichlet range P<<A^(.5+2e0), the retained h in
(3) are multiples of g with |h|<<A^eta P/V. Each such h fixes u
modulo q/g, including q/g=1. The same frequency restriction
places u in an interval of length O(A^eta U/(1+R|beta|)),
by intersecting the original support with the linear inequality
and using DUV=R (also valid at beta=0). The absolute contribution
for this pair of divisors is therefore at most
 A^(2eta+o(1)) V/sqrt(R) (1+P/(gV))(1+gU/P)
 =A^(2eta+o(1)) [ (U+V+P/g)/sqrt(R) + sqrt(R)g/(D P) ].
For the second term use the same divisor sum as for c. The first
costs at most A^(5e0+2eta+o(1)) after summing the pairs, proving
(1), with room. No Hilbert-space estimate of arbitrary coefficients
was used: the smooth long free variables are essential.
