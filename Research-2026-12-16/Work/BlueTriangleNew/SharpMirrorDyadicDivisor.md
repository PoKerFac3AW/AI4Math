# A simultaneous divisor sieve on a whole coprime dyadic square

Paper theorem under ordinary RH. This uses the ORIGINAL b_q, X, taper,
frequency shell and signs of BlueMirrorAssembly. No regularizer change,
no ratio mask, no subtraction of estimates for incompatible windows.
Use X^.91<=T<=X, L=ceil(log(2X)), Q=sqrt(X L). On each side choose
one interval I in (Q,T^theta] contained in [R,2R] for arbitrary R.
The two intervals can be different; theta is a common upper bound.

(i) If 1/2<theta<4/7 take EVERY q in I, with no restriction on
large prime factors or on the complementary factors.

(ii) For 4/7<=theta<3/5 fix eta>0 sufficiently small in terms of
3-5theta. Set b=2theta-1+eta, c=2-3theta-eta. Use the explicit
single mask G of VaughanMirrorAllCofactors section 1 inside I, as
specified below. It contains every squarefree q in I possessing
ANY divisor v, not necessarily prime or rough, with
         b+eta <= log_T v <= c-eta.                               (1)
It is contained in the same test with endpoints b-eta/2,c+eta/2.
There is no restriction on a second carrier or on other primes.
These are containments, not a signed estimate on arbitrary submasks.

In either case, with these masks on both sides, the actual integral
  int W(alpha)e(X alpha) sum_{(q,q')=1} Zq(alpha)Zq'(alpha) d alpha
costs O(X L) per shell, and O(X L^2) across shells. The shell cutoff
is included in W. The lcm is automatically >X L. The assertion is
for one chosen interval per side per shell, not the absolute sum
over all such choices. It also holds with a prescribed exact gcd
in place of 1 if the lcm condition is automatic on the chosen sets.

For example theta=.58 and eta=.001 give the middle factor interval
[.162,.258]. For q comparable with T^.58 this includes x p r with
prime exponents .22 and .24 and x at .12: BOTH primes are below
theta/2. Also a cofactor made only of tiny primes can supply (1).
These are illustrations of the same aggregate mask, not additional
subtractions from it.

## 1. The d-vector before dispersion

Use the notation C_d, P_d and A_{h,d} of SharpMirrorCoprimeTwins
sections 1-3, with b'_q the selected coefficients. We prove
   sum_d int phi(m/T) |P_d(m/X)|^2 dm/T << X L                    (2)
for the same smooth majorant. Inserting the Mobius identity in the
signed integral and applying Cauchy proves the claim. For exact gcd
r the coefficients are mu(d/r) on multiples of r, otherwise zero.

Uniformly in our dyadic interval the two elementary bounds are
 sum_{q in I} tau(q)/phi_E(q) << L,
 sum_{q in I} tau(q) sigma_1(q)/phi_E(q)^2 << L,                    (3)
where only squarefree terms are needed. Indeed the second dominates
the first and is at most
  R^-1 sum_{q<=2R} tau(q) prod_{p|q}(1+O(1/p)).
Expand the positive upper product over squarefree l|q, and use
tau(l m)<=tau(l)tau(m), sum_{m<=2R/l}tau(m)<< (R/l)L. The remaining
Euler product converges. This is where we use one dyadic interval,
not a union spanning a fixed range of exponents.

Expand Hermitian energy by VaughanMirrorSquare (4), also as in
SharpMirrorCoprimeTwins. The freezing, interpolation, numerator
cutoff, and rapid tail errors survive the O(T^.6) components,
since H=X/T<=X^.09. All D=0 terms including their intersection
with l=0 are O(X L) after summing d by the inversion in that
proof and (3). We next prove the same on the entire l=0 line.

## 2. Physical diagonal with all simultaneous projections

First take the whole interval I. For l=0,D nonzero, put
h=g i, h'=g j with (i,j)=1, i~A,j~B. Open the two A-coefficients
using q=g i m and q'=g j m'. At fixed g,m,m' the original d tests
force d|g m m' by coprimality. This implication must be used
BEFORE dropping or inverting (i,j)=1. Thus at most X^o(1) choices.
Retain the two one-variable tests. Now as in VaughanMirrorSquare
(6) open the two b weights by the inner n,n' harmonic sums. On i
one has mu(i) on an interval with coprimality to g m n, a bounded
variation logarithm of size O(L), and the required divisibility
 d/(d,g m) | i.
The analogous assertion holds for j. After inversion of (i,j)=1
by r|i,j the i sum is over multiples of s=lcm(r,d/(d,g m)).
It vanishes for nonsquarefree s; otherwise write i=s i0 to obtain
an ordinary coprime Mertens estimate O(X^o(1)sqrt(A/s)) under RH,
uniform in interval endpoints. Thus the double sum on i,j, after
smooth separation of the Fourier weight, costs
 X^o(1) sum_{r<=2 min(A,B)} sqrt(AB)/r << X^o(1) sqrt(AB).
Sum m,m',n,n' harmonically. The D count is O(X^epsilon g A B/X)
when nonempty; against the prefactor X/(g A B) this costs at most
X^(epsilon+o(1)) T^theta/g. Summing g and the dyadic bins saves
a fixed power. Consequently the physical diagonal for I, summed
over d, is O(X L). This is stronger than an individual estimate
followed by counting all d.

For case (ii) put delta=eta/10 and partition the large prime
exponents [delta,1] in intervals of width <=delta^2. For each q
write q=P x where x is its entire small-prime part, all primes of
P at least T^delta. Include q in G exactly when a subhistogram of
the primes of P has sum R0 of lower exponent endpoints satisfying
  R0<=c,  R0+log_T x>=b.
Use a fixed first witness. This is precisely the disjoint rule in
VaughanMirrorAllCofactors; rounding loses at most delta and greedy
accumulation of small primes overshoots by at most delta, proving
both containments. On the complement the empty witness fails, so
 x<T^b,   P>T^(.5-b)>T^(2theta-1+eta).
Now the physical diagonal argument of VaughanMirrorAllCofactors
section 2 applies separately to each mask d|q in this complement.
Precisely, expand c_P(n) on s|P,s|n. Only O_delta(1) such s occur
at each n<=3X, and sum 1/(P/s) over possible large-prime products
is O_delta(1). At n=s j, c_x(s j)=c_x(j), so for fixed P the
additive large sieve for x<=T^theta/P costs
   X/s+(T^theta/P)^2 << X/s
by the lower bound on P. Restoring s^2(P/s) costs X P per s;
tau(P) and P/phi_E(P) are bounded. Sum d last via (3). This proves
the physical diagonal bound for the complement, hence for G by
the squared triangle inequality with I. The two estimates used
the same original taper, d coordinates and coefficients.

## 3. Off both axes

As in SharpMirrorCoprimeTwins section 3, truncate and separate the
smooth weights with exponent epsilon much smaller than the fixed
margins. The lengths after opening both m,m' are
 i~A, j~B,   1<=|lD|<=U=C X^(2epsilon) A B/T.
Use the same restriction d|g m m' before dispersion. At each fixed
g,m,m',d and harmonic n,n' in b, the j weight is arbitrary at
subpower cost. The first i weight is mu(i) with the earlier tests
and, in case (ii), the mask. We explain why the simultaneous d
restriction causes no loss in the factor selection.

In case (i) impose d/(d,g m)=s dividing i. For squarefree s
split the test over the original unrestricted Heath-Brown slots as follows. Keep the original expansion of mu(i), in which the
post-expansion tuples need not be squarefree. For every prime of s
choose the FIRST slot it divides and forbid it on all earlier
slots. These disjoint tests cost at most 121^omega(s)=X^o(1).
Use this latter construction; the original length dichotomy is
unchanged. A selected v,w pair has separate coefficients exactly
as in section 2 of that note. If the long free slot must be a
multiple of z|s, the incomplete inverse sum after reciprocity
simply runs on its progression: impose the other coprimalities by
divisor inversion, replacing the resulting multiples by their lcm.
A nonunit step modulo j gives an empty sum; otherwise the complete
period estimate only improves and the incomplete Weil bound is
unchanged. Hence the same power savings apply. For theta well
below 4/7 one may always use a larger fixed theta'<4/7 sufficiently
close to 4/7 in that proof.

In case (ii) follow sections 3-4 of VaughanMirrorAllCofactors.
For the selected subhistogram remove as many primes from g m as
possible bin by bin. Write f=log_T(g m). Select the remaining
required primes from i and then a shortest increasing prefix of
the small primes of i to reach b after crediting the selected
lower endpoints and f. This gives i=v w,
       T^(b-f) <= V << T^(c+2delta),    V W0 ~ A,
with v~V,w~W0 (up to fixed factors). On nonempty U one has
f<=2theta-1+O(epsilon)<b. The ordered small primes split by a
single comparison of last and first primes; the large primes
are separated by the bounded color expansion and multiplicity
normalization of that note. Since the resulting v,w are coprime,
assigning the primes of s=d/(d,g m) to either side now gives
at most tau(s) separate tests and is exact. Interval conditions,
including those on x and the first witness, cost only log powers
by the same half-integer Perron separation. The bound from
Deshouillers-Iwaniec as in Bettin, Chandee, Radziwill, Prop.2,
https://arxiv.org/pdf/1411.7764 , relative to A B, is
 X^(epsilon+o(1)) T^(-1/2) times
 [(B W0)^(1/2)+
 ((U+V)^2 B W0 (B+V^2)+(U+V) U V^2 W0^2)^(1/4)].
Here U<<V, V^2<<T^theta, B W0<<T^(1-eta);
the two quartic terms are bounded by O(T^(2-eta+2delta))
and O(X^(2epsilon) T^(1+theta)), respectively. This proves a
power saving. Sum over d at divisor cost, over g,m,m',n,n'
harmonically, and over all dyadic cuts and Fourier modes as in
the cited proofs. This completes (2) and the stated signed result.

