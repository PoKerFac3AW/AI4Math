# A factored large–large mirror square up to exponent 3/5

Paper extension under ordinary RH of VaughanMirrorSquare, on the same
sharp taper and smooth shell partition T~X alpha. Fix 0<eta<.02.
On each shell form the actual set
  E(T)={q>Q : q=x p,  x<=T^(.2-eta), p prime,
                              T^.2<p<=T^(.4-eta)},  Q=sqrt(X L).
Thus p is unique. For each shell one can take this set on its own,
or its UNION with Q<q<=T^(207/389-eta). There is no double counting.
As before the total contribution of the off-diagonal square of this
set, restricted to lcm>X or to lcm>X L^.05, is O_eta(X L^2).
In particular, for T=X^.91, x~T^.185, p~T^.39 and eta=.005 one
reaches q~X^.52325, even though T^(207/389)<sqrt(X). The argument
can use 17/33 instead of 207/389 if avoiding the Pascadi preprint.
Numbers with a larger prime or a larger cofactor are not covered
by this factorization.

## 1. Physical estimates

Use the notation of VaughanMirrorSquare sections 1–3. It suffices
to majorize the Hermitian energy of E(T) itself, allowing any
additional interval cutoff in q (so intersections can be removed).
Indeed Cauchy bounds the union once the two disjoint parts are
bounded. Now B=T^(.6-2eta), P=T^(.4-eta), R=T^(.2-eta).
Nonemptiness forces T>X^(5/6), H<X^(1/6), so the taper error
O(X^o(1) H^2) is still negligible. The D=0 calculation is unchanged
since (2) there gives exactly b_v 1_{v in E(T)} with its interval
cut; it costs O(X L).

All terms of A_d have d|x p. If p does not divide d then d<=R;
they disappear from all D!=0 terms since [d,e]<=R B<=X^.8 and
the Poisson tails are negligible. Otherwise write d=z p,x=z m.
Their coefficient is exactly
 sum_{m,r>=1} mu(m) mu(z m p) mu(r)/(m r)
    1_{(r,zmp)=1} 1_{zm<=R} 1_{zmp in the indicated interval}
                                  log_+(3X/(z m p r)).            (1)
Here p is in the specified prime interval, r<=3X, and
mu(z m p)=-mu(z)mu(m) 1_{(z,m)=1} since p>R. All cuts are
retained before estimates. A suffix z may be 1.

For l=0, D!=0 we have in place of (6) in VaughanMirrorSquare
   |sum_{i in I} A_(g i) [terms with p|g i]| << X^o(1) sqrt(A P)
for any I in [A,2A]. Indeed for p not dividing g set i=p v,
z=g v. For each p the RH bound on the v sum in (1) is
X^o(1) sqrt(A/p), since m,r,p,g impose only interval and
coprimality tests after expanding the Mobius factors. For p|g
we have z=(g/p)i and each such p gives X^o(1) sqrt(A); there
are X^o(1) choices. This bound applies likewise when g is
replaced by any g r0 in the inversion of the mutual gcd.
The l=0,D!=0 calculation thus costs O(X^(s+o(1)) B P) instead
of O(X^(s+o(1)) B). This saves a power as B P=T^(1-3eta).

For l D!=0 use the exact trilinear phase in (4) there, keeping
the first index g i=z p split. If p|g then i<=R, so no product
survives, as above. Otherwise z=g v, i=v p. For fixed g,m,r in
(1), the variables v and p separate apart from the product cutoff
and logarithm. The conditions (v,m)=1, (r,v)=1 and (r,p)=1
are individual (fixed conditions may also occur); (v p,j)=1
is exactly the inverse-phase restriction. The sharp product
cutoff can be separated at O(log X) cost: for integers n<=X^C,
1_{n<=Z} is an interval mask on log n with endpoints at half
integers in the original variable, smoothed at width X^(-C-2)
in log coordinates. Its Fourier transform is bounded by
O(min(log X,1/|t|,X^(C+2)/t^2)) by two integrations by parts.
An interval is a difference of these masks. Integrating these
cutoffs also separates the positive log at an additional log cost.
Thus one loses only X^o(1); the sums over m,r are harmonic.
The second A_(g j) need not be split at all, and is X^o(1).

On doubled lengths j~L1,p~J1,v~V1 the product variable |lD| is
of length U1 << X^(2s) L1 J1 V1/T. Apply Deshouillers–Iwaniec
in Bettin, Chandee & Radziwill, https://arxiv.org/pdf/1411.7764
Proposition 2 p.6 with rho=1, the inverse of v p modulo j.
After separating the scaled smooth weights, the inner coefficient
of |lD|,v is independent of j,p precisely as required. As in
VaughanFactoredEnergy section 3, the cost after the prefactor is at
most X^(1+s+o(1))/g times T^(-1/2) times
 [ (L1 J1)^(1/2) +
    ((U1+V1)^2 L1 J1 (L1+V1^2)+(U1+V1) U1 V1^2 J1^2)^(1/4) ].
Here L1<=B,J1<=P,V1<=R and U1<<X^(2s) T^(.2-4eta).
The respective exponents inside the square and fourth roots are
at most 1-3eta, 2-7eta, and 1.6-6eta for sufficiently small s.
This proves the required power saving. The same argument with the
second coefficient from the shorter unfactored interval gives the
Hermitian cross asymptotic of VaughanMirrorSquare section 4 by
orienting the factored side first; the l=0 calculation only improves.
For clarity this last statement is NOT for the signed square.

## 2. Compatibility of the lcm subtraction

Unlike an interval, the factorization test in q cannot simply be
inserted in a proof of cancellation in g. Here a spacing constraint makes this difficulty disappear.
In the indicated E(T) case, fix u,v in q=g u,q'=g v as in
BlueMirrorG. For each denominator, a distinguished p>T^.2
must divide u (or v), or divide g. If p divides u, it is fixed
by u: otherwise the cutoff x<=R is impossible. The remaining test
on g is an interval. In fact p dividing g is impossible: on nonempty off-diagonal
overlaps the distinct fractions have separation >=1/D where
D=lcm(q,q'), forcing D>>X/L^3. Both q,q'<=X^.6, so
       u=D/q' >> X^.4/L^3,    v=D/q >> X^.4/L^3.
But p|g would force u<=x<=R<=X^.2 (or v<=R), a contradiction.

Consequently for every fixed u,v the g tests are bounded unions
of intervals. When G>=L^C with C sufficiently large use the proof
of (D),(E) of BlueMirrorG directly for all boxes: the above lower
bounds give V<=U^2 and V>=U up to fixed factors when oriented, so
the reciprocal derivative estimate has its full range. The average
divisor bounds can alternatively be bypassed: retain the divisor
condition d|u v a a' in the outer variables until after treating
large d, using the following elementary polylogarithmic bound.
At fixed k,u,a, (u,a)=1 gives O(V/U) choices of v. Conversely
fixing v and a' gives O(1) choices of u since (v,a')=1 and U<=V.
The latter count, summed over a'<<a V/U, proves the required
moments of tau(v),tau(a') directly only if V/U is bounded.
For the general range proceed as follows instead.

At fixed a,v, the choices of u divide a v-k, and a'=(a v-k)/u.
Every fixed moment of tau(v), tau(a'), tau(u), tau(a) thus has
polylogarithmic mean over the triples, using Cauchy on v and
 the elementary divisor moments on v~V and a in a doubled bin.
For tau(a v-k) use the small-divisor device in BlueMirrorG:
here a may exceed U, but a<=g u<=X^.6 while V>>X^.4/L^3.
Consequently 0<a v-k<=V^3 for large X. Split its prime factors
into O(1) groups of product <=V plus at most two individual
larger primes, by greedily filling groups (two consecutive closed
groups have product >V). Thus any fixed power of tau(a v-k)
is bounded by a constant times sum_{l|a v-k,l<=V} tau(l)^C1
for some fixed C1. Each l costs O(|k|(1+V/l)) admissible v
since gcd(l,a)|k and k!=0, |k|<<L^3.05. This gives the required
bound O(V L^C2) for every fixed a. This argument covers all
a bins including later cells. Use the split a=i u+a0 there,
as in (E), after removing coprimality. One has O(1+Y/U) choices
of i on a~Y, with a0<2U; O(V/U) choices of v per u,a suffice.
The additional g interval is absorbed in the existing interval
maximum. Thus arbitrary log savings apply on all G>=L^C, even
after fixing a dyadic shell. For G<L^C take the old absolute
bound of BlueMirrorTransition, dropping shell-dependent tests
after taking absolute values and using bounded overlap first.
The identical-q diagonal costs O(X L^2) by BlueMirrorAssembly.
This proves the asserted compatibility, including the union.
