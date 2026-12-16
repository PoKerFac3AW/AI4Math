# Two complementary sieves for distinct Fourier aliases

Paper continuation of SharpVaughanBridge sections 1-5. Set L=log(2N),
J=log(2L). For distinct auxiliary primes p,q in that reduction, the
ENTIRE contribution with pq<=N/J is O(N L^2). This holds at a fixed
N after summing all surviving smooth frequency shells, including the
ones outside a fixed power interval. The same proof permits arbitrary
coefficients c(p,q) bounded by 1 in this range and arbitrary additional
restrictions on p,q in each shell. It does not estimate pq>N/J.

## 1. A single determinant with two different sieves

Work in a positive frequency shell, writing H=N/M. The negative shell
is treated by sign reversal. Sort p in [A,2A), q in [B,2B) with A<=B;
A,B are powers of 2. Both primes exceed H/4, H>L^2. The possible
positive integral aliases satisfy k comparable to A/H and l comparable
to B/H, with 0<k<p and 0<l<q (justified in section 2). For a fixed
nonzero integer D define the count with prime weights log p log q
over all these k,l and p,q with kq-lp=D. We claim an upper bound
 C A B/H * F(|D|)^C * min{L/(1+log(B/A)), L^2/(log H)^2},       (1)
where F(d)=prod_{v prime dividing d}(1+C_0/v) and constants are fixed.

First fix p,k. The prime q lies in a single residue class modulo p
since 0<k<p. If it is the zero class no solution survives, since p,q
are distinct. The Brun-Titchmarsh upper bound on [B,2B) gives at most
C (B/A)/(1+log(B/A)) solutions (use the trivial count if B/A<=4).
Equivalently use the one-form Selberg argument below on this class,
with progression length comparable to B/A and one omitted prime p.
For each q the value of l is forced. Summing log p by Chebyshev,
counting k and charging log q<=L yields the first alternative.

For the second, put h=gcd(k,l), k=h x, l=h y; necessarily h divides D.
The solutions of xq-yp=D/h have (p,q)=(p0,q0)+t(x,y) with t in an
interval of length O(H h) because p~A, x~A/(H h). For fixed k,l,
the upper sieve gives total log p log q weight
 << H h * L^2/(log H)^2 * F(x) F(y) F(|D|).
Indeed choose sieve level H^.05 and use all odd primes up to that
level except those dividing xyD, also omitting 3. Each remaining prime
forbids exactly two different residues of t. The Selberg argument in
lane1/PrimeSlopeCluster section 1 with r=2 applies: its quadratic
density is O(F(x) F(y) F(|D|)/log^2 H) and its counting error is
O(H^(.1+o(1))), absorbed before charging the logarithms. This choice
of level does not require h small, and p,q>H/4 exceed the sieve primes.
The same proof for a single progression gives the first alternative:
omit its slope prime and use level (B/A)^.05 when B/A is large.
For any fixed c, sum_{n<=Z}F(n)^c <<_c Z by expansion over squarefree
divisors and convergence of prod_v(1+C_c/v^2). Thus at fixed h the
sum over x,y costs O(A B/(H^2 h^2)), even when one length is small.
Sum h|D with weight 1/h, absorbed by another fixed power of F(|D|).
This proves (1) with no unrecorded log-log losses.

## 2. Signed Fourier weights and uniform physical endpoints

Let w0(x)=sum_{X_j>=N/L^2} b(Nx/X_j) be the physical mask in
SharpVaughanBridge, extended by zero on the negative axis. By telescoping
it is theta(x)-theta(2^(j_max+1)x) on x>=0. Hence
 ||w0||_infinity<=1, ||w0'||_1<<1, ||w0'||_infinity+||w0''||_1<<L^2.
Since p,q<=4N/(H J)<N/(2L^2) for large N, the excluded multipliers
i=1 and j=1 have zero weight here. In the variable m=N alpha, an
individual prime contributes, apart from its log and sign,
 (N/p) sum_k w0-hat(Nk/p-m),
with negative Fourier convention. The transform of the dyadic mask
is a sum of transforms bounded by C (X/N) exp(-c sqrt(X|xi|/N)).
Thus outside M/4<=Nk/p<=4M the tails summed in k are rapidly small
in N: the distance from m in [M/2,2M] is at least a constant times
M+N|k|/p, and sqrt(M)/L^2 tends to infinity. The same holds for q.
This justifies the aliases in (1); D=0 is impossible by primality.

For fixed p,q,k,l put a=Nk/p, b'=Nl/q. The normalized signed
integral for these aliases, excluding logarithms, has absolute value
at most
 C N H/(A B) * min{1,1/|Delta|,L^2/|Delta|^2},
 Delta=a-b'=ND/(pq).                                           (2)
To see the uniform bound, write the positive shell's multiplier as
M^(-1) psi(m/M)e(-m), with psi(v)=-b(v)/(2 pi i v) on v>0,
zero elsewhere. After extracting N^2/(pq M), expand the two Fourier
transforms in physical variables x,y. The m integral with psi(m/M)
is M psi-hat(M(1-x-y)). At fixed z=x+y the inner integral, apart
from the phase e(-b'z), is the transform of w0(x)w0(z-x) at Delta.
Its L1 norm and the L1 norms of its first and second derivatives
are O(1), O(1), O(L^2), respectively, uniformly in z. Integrating
by parts gives (2), since integral M|psi-hat(M(1-z))| dz is bounded.
In particular the two physical endpoints have cost just ONE harmonic
sum, rather than two separate losses from absolute Fourier transforms.

## 3. All scales

Set P=AB/N<=1/J. By (1),(2), summing D in dyadic ranges and using
the bounded mean of F^C gives the box bound
 C N * min{L/(1+log(B/A)), L^2/(log H)^2}
       * sum_{D>=1} F(D)^C min{P/D,L^2 P^2/D^2}
 << A B J * min{L/(1+log(B/A)), L^2/(log H)^2}.               (3)
Indeed up to L^2 P the harmonic sum costs O(P log(2L)), and the
remaining dyadic tail costs O(P), including when L^2 P<1.

Group A,B by their fixed product and let d=log_2(B/A), a nonnegative
integer. There is at most one pair of scales for each d; d=O(L).
As H=N/M runs over its geometric sequence, t=log H is spaced by
log 2 and lies between 1 and L. At fixed d, summing the smaller
of L/(1+d) and L^2/t^2 over t costs O(L^(3/2)/sqrt(1+d)), by splitting
at t=sqrt(L(1+d)). Summing this over d=O(L) costs O(L^2); in
particular there is NO extra harmonic loss from nearly balanced boxes.
Finally sum the dyadic products AB<=N/J geometrically, giving
O(N L^2) as claimed.

The residual after this paper argument in the sharp reduction has
p!=q and pq>N/log(2 log(2N)). The preceding estimates bound a
subrange by absolute values of the integrated aliases, not the
entire residual. No assertion about the remaining signed bound or
Lean verification of this analytic argument is made.

## 4. An extension beyond N in the unbalanced range

There is an absolute C>0 such that the following further region costs
O(N L^2):
 N/J < p q <= N L/J^2,   min(p,q)<=sqrt(max(p,q))/L^C.          (4)
In this extension no arbitrary coefficients inside the p,q rectangle
are allowed. The product and ratio restrictions in (4) are retained
exactly. Take p<q. For p~A,q~B, this forces B comparable in logarithm
to N, A<=sqrt(2B)/L^C, and N/(4J)<AB<=N L/J^2.

First suppose A<L^4. The prime q can now reach the physical edge where
the multiple 1 must be excluded. In section 2 replace w0(z) on the
q-side by w0(z) rho(Nz/q), where rho is Gevrey-2, zero through 1
and one from 2. This gives the exact proper-multiple restriction.
On every scaled physical block the new profile retains uniform Gevrey
constants: the argument multiplier X/q is bounded whenever a derivative
of rho is nonzero. The first derivative L1 and second derivative L1
bounds used in (2) are unchanged in order, since the new transition,
if active, is of width at least a constant times L^(-2). Thus (1)-(3)
still apply with the following minor adjustment: for P=AB/N>1, in
the determinant sum split at D=P and D=L^2 P, or simply retain
P/D as an upper bound up to L^2 P. Here log(2+L^2 P)=O(J).
In this range log(B/A) is comparable to L, so the first sieve alone
gives O(AB J) per shell and box. Since H<=8A with A<L^4, there are
only O(J) choices each for A and H at fixed product AB. The dyadic
sum is O((N L/J^2) J^3)=O(N L^2).

For A>=L^4 the physical mask already excludes both multipliers 1.
The determinant tail |D|>L^10 is negligible by (1)-(2): since
log(B/A) is comparable to L, its cost per shell and box is at most
 C N L^2 P^2 L^(-10) << N L^(-6).
Over all dyadic triples this is sufficient. Consider 0<|D|<=L^10.
Insert a smooth cutoff chi(kH/p), supported in (1/4,4), equal to 1
on a neighborhood of [1/2,2]. The discarded tails are rapid by the
same Gevrey estimate; the l sum need not be truncated. If p divides D
there are no terms, since k is nonzero mod p and q != p. Otherwise
each prime q in the single class q=D/k mod p yields one l. Write
Delta=ND/(pq) and z=kH/p. The amplitude after extracting the factor
N H/(pq) and the phase e(-Nk/p) is
 F(z,Delta)=chi(z) integral psi(z+v/M) e(-v)
                      w0-hat(-v) w0-hat(-v-Delta) dv.
Here the sign in the second transform follows from b'-a=-Delta.
All fixed z derivatives obey
 |partial_z^j F| <<_j min(1,1/|Delta|,L^2/|Delta|^2)=: O_j(W_D)
by the section 2 argument, replacing psi by its derivatives.
The Delta derivative is bounded by a constant by Cauchy and
Plancherel on the two transforms (multiplication by the bounded
physical coordinate). Thus the q variation of (B/q)F over its
permitted interval is O(1+|D|/P)=O(L^12), including endpoint jumps.

Use the classical maximal Bombieri-Vinogradov theorem, e.g. the
statement on page 4 of https://arxiv.org/pdf/1511.01671. For C large
enough the sum over p~A of the maximum, over coprime classes and
endpoints y<=2B, of the absolute error in the prime log-weighted
count relative to y/(p-1) is O(B L^(-60)). To pass from Lambda to
primes subtract the trivial O(sqrt B) per modulus for higher powers,
enlarging C as needed. The restrictions in (4) are a single interval
in q for every fixed p. Partial summation, followed by the sum over
k (O(A/H) choices), p with log p<=L, and O(L^10) determinants,
therefore incurs error at most
 C (N H/(A B)) (A/H) L^23 B L^(-60) << N L^(-37)
per box and shell. This is where the maximal endpoint version matters.

In the continuous main term q has density 1/(p-1), now independent
of k. At fixed p,q,D apply Poisson in k, retaining the signed phase:
 |sum_k e(-Nk/p) F(kH/p,Delta)|
      << (p/H) W_D (1+dist(N,p Z)/H)^(-2).
Indeed the transform of F in its first variable is bounded by
C W_D(1+|xi|)^(-4), and the sample spacing p/H is bounded below.
The sum over p~A of log p times the last decay factor is
 O(min(A,H L)). The first bound is Chebyshev. For the second,
choose a nearest multiple of p and write it as N+t, |t|<=p/2.
Here p=o(N), so N+t is a positive integer of size O(N).
Sum over all integers |t|<=A using sum_{p|N+t} log p <= log(N+t)
and then sum the decaying weight. This proves the claimed estimate.

Multiplying by N H/(pq), integrating q over length at most B with
density 1/(p-1), and summing D as in (3) now gives per box and shell
 C A B J * min(1,H L/A).
For fixed A,B the last factor sums to O(J) over all dyadic H<=8A:
below A/L it is geometric and above there are O(log(2L)) terms.
There are O(L) choices of A for each AB; sum the products geometrically.
The total is O((N L/J^2) J^2 L)=O(N L^2), proving (4).

This improvement is not a uniform extension for A and B of comparable
sizes. The endpoint q and determinant changes in the main term were made
only after replacing the prime progression by its continuous density.

## 5. Beyond the short modulus region: an elementary additive large sieve

In the unsummed shell expression, sort p<q into p~A, q~B as above,
and write P=AB/N. Fix a constant C0>=100. Still for
 N/J < p q <= N L/J^3,
the following union of shell/box regions costs O_{C0}(N L^2):
 H <= (B/A) L^C0    OR    H >= A/L^C0.                           (5)
This includes medium imbalances not covered by the prime progression
theorem of section 4. The subset in (5) is specified before summing
the frequency shells; we allow omission of any whole shell/box triples
from it. Only the interval and ordering restrictions in p,q are used.
No extra hypothesis on the primes is needed. This covers the
same unbalanced scale ratios as section 4 up to the endpoint here.

The case A<L^4 is already disposed of by section 4. For the remaining
scales use (1)-(3), with P allowed up to L/J^2 as in section 4.
The minimum in (1) is always at most O(L). Thus the determinant
tail |D|>L^10 costs at most O(N L^(-5)) per box and shell, as above.
For the other D use F(z,Delta) of section 4, including the signed
phase, and the same O(L^12) variation bound.

### 5a. Nontrivial large-sieve region
First take
 H <= L^(-100) min(A,B/A).                                      (6)
Write c_n=log n on primes n in [B,2B), zero otherwise. For p~A prime
and an arbitrary residue a modulo p define
 E_p(a)=max_I |sum_{n in I} c_n (1_{n=a mod p}-1/p)|,
where I ranges over intervals in [B,2B). The centering includes the
zero residue: this does not insert a progression assumption.
We claim
 sum_{p~A prime} sum_{a mod p} E_p(a)^2 << (B+A^2) B L^3/A.      (7)
For fixed I the sum of squares over a equals
 (1/p) sum_{j=1}^{p-1}|sum_{n in I} c_n e(jn/p)|^2
by discrete Parseval. The points j/p are separated on the circle by
at least 1/(4A^2). To see the additive large sieve directly, use
disjoint arcs of length 1/(8A^2) centered at these points. For the
trigonometric polynomial R on a fixed interval of coefficients, the
value |R|^2 at a center is at most its arc average plus the arc
integral of 2|R R'|. Cauchy and Parseval give the bound
 C(A^2+B) sum_{n in I}|c_n|^2
for the sum over all sample points since all frequencies are <=2B.
For the maximal version each integer interval in [B,2B) is a disjoint
union of at most two aligned dyadic subintervals per level. Use
Cauchy over the O(L) selected pieces, then dominate their sum of
squares by that over all subintervals in the dyadic tree. At each
level the coefficient energies add, and there are O(L) levels.
Since sum |c_n|^2 << B L by Chebyshev, (7) follows.

For p not dividing D, the residues D/k modulo p are distinct as
k varies over the support. If p divides D no original terms occur.
At each p,k replace the q progression by 1/p times the actual
log-weighted prime sum over the same allowed interval, including
p<q and the product restrictions. It is harmless to impose further
interval restrictions in q depending on p alone. The variation bound
and Cauchy imply that the replacement error for one D is at most
 C (N H/(A B)) L^13 (A^2/H)^(1/2) ((B+A^2) B L^3/A)^(1/2)
 <= C N L^15 sqrt(H/A + A H/B).
The factor L^13 includes log p. Summing the O(L^10) determinants
still gives O(N L^(-25)) per shell and box in (6).
The new main term has an actual q sum independent of k, of log mass
O(B) by Chebyshev. Therefore exactly the k-Poisson estimate of
section 4 applies, now with density 1/p and this finite measure in
place of 1/(p-1) and Lebesgue measure. Its total cost is O(N L^2).

### 5b. Boundary layers by complementary upper sieves
Outside (6), a shell/box in (5) lies in at least one of
 A/L^C0 <= H <= 8A,   or
 (B/A)/L^100 <= H <= (B/A)L^C0.
At each fixed product AB and d=log_2(B/A) there are O_{C0}(J) such
H in total. The first alternative of (1), with (2) and (3), gives
 O(AB J L/(1+d))
per shell and box. Summing over d=O(L) costs O(AB L J^3) including
the shell count. This crude total is O(N L^2 J) at the upper product
endpoint, so one more detail is needed. The first boundary layer,
H>=A/L^C0, has min in (1) bounded by O_{C0}(1): either d is a
fixed fraction of L or else log A is comparable to L and so is log H.
Thus this layer sums to O(AB L J^2) at fixed product AB.

For the second boundary layer alone the asserted larger-endpoint
bound requires a sharper estimate than the crude sum in the preceding
paragraph. We therefore limit the product endpoint for this second
layer to N L/J^3, which gives O(N L^2) after summing the products.
For a uniform statement of (5), use N/J<pq<=N L/J^3 there. The
expanded endpoint N L/J^2 remains valid in (6), in the first layer,
and in section 4. With this adjustment the remaining shell wedge at
products up to N L/J^3 has B/A times L^C0 < H < A/L^C0.

## 6. Removing the boundary loss and a uniform high-frequency conclusion

Combine section 5 with SharpCenterKloosterman.md sections 1-3, using
its full signed weight (both signs of the shell). The following claims
are for the actual prime sum of SharpVaughanBridge.md, so no half-shell
or arbitrary coupled coefficient is assumed. Put d=log(B/A)/log N and
h=log H/log N. Throughout this section consider
 N/J < p q <= N L/J^2,  p<q,  A<=B.
Thus a=log A/log N=(1-d)/2+o(1), b=log B/log N=(1+d)/2+o(1)
uniformly, and rho=max(0,a+b-1)=o(1).

We first record how to use the rectangular estimate there with
the *exact* restrictions p<q and N/J<pq<=N L/J^2. For fixed p
these conditions select one interval of integer q in [B,2B).
Rank the B possible integers as 1,...,B, and let u(p) in [0,B]
be a prefix endpoint. For ranks r the indicator of r<=u(p) is the
indicator of u(p)-r mod 2B lying in [0,B-1]. The Fourier series on
Z/(2B)Z of this last indicator has coefficient sizes bounded by
C/(1+min(k,2B-k)), by the geometric progression formula. Each
character factors into one unit-modulus p weight and one unit-modulus
q weight. Take two prefix differences, defining both endpoints to be
zero for an empty interval. Hence coupling adds only O(log(2B))
to the l1 multiplier norm, absorbed by any fixed power margin in
SharpCenterKloosterman. This device introduces no smoothing errors.

For d<=1/10 the condition B<=N/(8L^2) holds for large N.
The two right-hand sides in the exponent test (2) there after
subtracting the rho costs are
 1/40-d/8+o(1),   (1-d)/16+o(1),
with the second larger. Thus for every fixed eta>0 the subfamily
 h <= 1/40-d/8-eta, d<=1/10                                  (8)
saves a fixed power even after all boxes and shells are summed.

Now return to the second boundary layer of section 5b. For d>=1/100
the first sieve costs O(1) in the minimum of (1); as in the first
boundary layer this sums to O(AB L J^2) for fixed AB. For d<1/100
that layer has h<=1/100+o(1), so (8) applies, e.g. with eta=1/200.
The extra J loss in section 5b is removed. Both boundary layers and
(6) are therefore all valid up to the SAME endpoint N L/J^2 in (5).

In particular for ANY fixed epsilon>0 all terms with
 p q <= N L/J^2,     L^2 < H <= N^(1/45-epsilon)              (9)
cost O_epsilon(N L^2) in aggregate. Indeed pq<=N/J was already
disposed of in sections 1-3. For larger products, if d>=1/45 use
H<=B/A and (5). If d<1/45 use (8), since
1/40-(1/45)/8=1/45. This covers the whole high-frequency end of
the surviving band in (9) without any fixed positive lower bound
on h. It does not assume that the H-dependent cutoff is constant.

In the transition N/J<pq<=N L/J^2, outside the pieces estimated by
(5) and (8), one necessarily has
 (B/A)L^C0 < H < A/L^C0,    h>1/45-epsilon,
and, for d<=1/10, h>1/40-d/8-eta. These are necessary support
restrictions only. No control is asserted here on the remaining
wedge or on the full larger-product region. All uses of the
Kloosterman estimate in this section retain the actual signs.

## 7. Supercritical products by a collision sieve for signed ratios

Let P=AB/N>=1. For any fixed eta>0, in the same shells and dyadic
prime boxes, the region
 P(H+P) <= N^(-eta) min(A,B/A)                                 (10)
has a fixed power saving O_eta(N^(1-c)) after summing all boxes and
shells, with c=c(eta)>0. Ordering p<q is automatic for large N.
Any restriction on q to one interval depending on p alone (at fixed
box and shell) is permitted. In particular (10) can be used on the
complement of an earlier product cutoff without duplicating terms.

Condition (10) ensures P H/A=B H/N<=N^(-eta), so B<=N^(1-eta)
and neither multiplier 1 can occur. Use the notation of sections 2
and 4. The range |D|>P N^u, u=eta/20, is negligible: using the
uniform Gevrey bound, one factor in the product of transforms has
argument at least |Delta|/2 >> |D|/P, giving exponential decay
exp(-c sqrt(|D|/P)/L). To integrate in the translated frequency
variable v use the integrable bound on the other transform, whose
L1 norm is at most polynomial (even O(L) by the dyadic construction).
This exponential still beats all polynomial losses after summing
the infinite tail over D, and all other parameters have polynomial
size. The case D=0 does not occur. Keep the k cutoff as before.

Write K0=A/H, D0=P N^u. At fixed p and nonzero residue a modulo p
let r_p(a) count signed pairs 0<|D|<=D0, 1<=k<=C K0 with k<p,
D/k=a mod p. Multiples of p in D are excluded since q>p. Uniformly
in p~A we have
 sum_a r_p(a)^2 <<_epsilon N^epsilon
                 (D0 K0 + (D0 K0)^2/A).                         (11)
Indeed each collision gives nonzero x=D k', y=D' k comparable
in absolute upper bound to D0 K0, satisfying x=y mod p. There are
O(D0 K0+(D0 K0)^2/A) possible signed pairs of such integers.
Each has at most tau(|x|)tau(|y|) decompositions. The standard
fixed-epsilon divisor bound proves (11). Neither primality of k
nor a no-wrap assumption on D k' is needed.

As in section 5 center the q sums by the empirical mass divided by p,
with individual maximal interval errors E_p(a) satisfying (7). For
each D,k, the variation in q of (B/q)F(kH/p,ND/(pq)) is O(N^u).
Thus partial summation and then the collision count handle the
*weighted* sums without needing a common amplitude for each
residue. The error over all D in the current box and shell is bounded by
 C (N H/(AB)) L N^u sum_{p~A} sum_a r_p(a) E_p(a)
 <<_epsilon N^(1+2u+epsilon)
       sqrt(P(H+P)(1/A+A/B)).                                   (12)
Indeed use (7), (11), and at most O(A) choices of p. In detail the
two squared factors for Cauchy are
 O_epsilon(N^epsilon [A D0 K0 + (D0 K0)^2]) and
 O((B+A^2)B L^3/A).
The square root of the former costs at most N^u times the same
expression with D0=P, up to arbitrary epsilon. Inserting K0=A/H
gives (12). By (10) this saves a fixed power.

For the continuous-in-k main term, the q sum is the actual prime
measure divided by p as in section 5, independent of k. The
condition p not dividing D is also independent of k. For each
D,p,q, Poisson in k and the divisor argument at the integer center
N from section 4 cost O(N min(1,H L/A)) after summing p,q.
There are at most 2P N^u choices of D, hence this costs at most
 C N^(1+u) L P H/A << N^(1+u-eta) L.
The proof does not conflate arithmetic block estimates with a
bound on a conjugated energy. We used the actual phase for this
main term, and its replacement error was estimated after grouping
by D/k mod p. All polylogarithmic counts of boxes and shells are
absorbed by the strict margins.

For instance A=N^.40, B=N^.65, H=N^.15 (up to fixed factors)
give P=N^.05, min(A,B/A)=N^.25, and P(H+P)<<N^.20. This example
is beyond the small-H Bettin-Chandee range of section 6. Products
of comparable prime sizes at large H are not covered by (10).

## 8. Complementary physical collisions remove the P^2 constraint

Uniform strengthening of section 7, with only polylogarithmic margins:
for P=AB/N>=1 and
   P H <= min(A,B/A) / L^100,                                   (13)
the total contribution of all such boxes and shells is O(N L^(-10)).
Intervals in q depending on p alone are still admitted, even varying
with the shell. In particular (13) requires no fixed power margin,
and when P>H the P^2 cost of (10) is absent. For example a=.40,
b=.76, h=.05 gives P=N^.16 and d=b-a=.36: this example is valid,
and one can take b=.84 instead, when P=N^.24, P^2=N^.48>A,
and (10) no longer applies. Condition (13) implies B<=N/(H L^100)
and A>=PH L^100. Hence throughout i=1, j=1 are killed by w0,
and B>A.

### 8a. P<=H: short frequency products with controlled multiplicity

Use the proof of section 7 with D0=P L^6. This gives arbitrary
power savings in the tail since w0-hat has decay exp(-c sqrt(|xi|)/L)
and the retained threshold gives exp(-c L^2). The maximum variation in q including the factor B/q
is O(L^6). Write K0=A/H. In (11), for X0=C D0 K0 we now have
X0<=C A L^6. For each integer class modulo p there are O(L^6)
nonzero signed x of size <=X0. Therefore by Cauchy inside each class
 sum_a r_p(a)^2 << L^6 sum_{1<=x<=X0} tau(x)^2
                << L^9 X0 << L^15 P K0.
Here sum_{n<=x} tau(n)^2 << x log^3(2x): count multiples of the
lcm of two divisors, bound by x times the sum of gcd(d,e)/(de),
then write d=g u,e=g v and drop coprimality. This handles the
possible wrap directly. Insert this count and (7) as in (12).
The resulting error per box/shell is at most
 C (N H/(AB)) L^7 sqrt(A L^15 P K0) sqrt((B+A^2)B L^3/A)
 <= C N L^16 sqrt(P H (1/A + A/B)).
The independent-in-k empirical main term has cost at most
 C N P L^7 H/A
by the Poisson argument of section 7, including all D<=D0.

### 8b. P>H: use the original multiplier j, not a completed zero mode

Return to the physical W of SharpVaughanBridge section 4. It obeys
|W(y)|<<exp(-c sqrt(|y|)), since the profile b(|v|)/v is Gevrey-2
and supported away from zero. Set m0=N/B=A/P. At fixed p,q,
the contribution before log weights equals exactly
 sum_{2<=j<=2m0} sum_{t in Z; qj=N+t mod p}
     W(-t/H) w0(jq/N) w0((N+t-jq)/N).                            (14)
Indeed i=(N+t-jq)/p; negative i, zero and one have weight zero.
There is no j=0 or j=1. Moreover j<=2A/P<p since P>H>L^2.
The terms with |t|>H L^4 are negligible even after any fixed
polynomial losses by the decay above.

For each p and residue a modulo p let s_p(a) count the retained
(j,t) with aj=N+t mod p. All classes, including zero, are allowed.
The critical joint count is
 sum_{p~A prime} sum_a s_p(a)^2 << L^9 A m0 H.                    (15)
For the identical pairs the cost is O(A m0 H L^4).
Any collision requires
    p divides N(j'-j)+t j'-t' j.
If the integer on the right is zero then j=j' since
|t j'-t' j|<=4 H L^4 m0<=4 A L^4<N; and j>=2 forces t=t'.
For each other ordered pair, this nonzero integer has only O(L)
prime divisors, and each p determines at most one residue a since
j<p. Thus the remaining count is O(L^9(m0 H)^2), which proves
(15) because m0 H=A H/P<A. This step averages over the prime
modulus rather than asserting a pointwise bound on a single fiber.

Apply (7) to replace the q progression for each (p,j,t) in (14)
by the actual q mass divided by p. The weight as a function of q
has bounded variation uniformly: q enters only as the argument of
two bounded monotone-difference masks w0, each of total variation
at most two, composed with affine functions. The allowed interval
depends on p, not on the residue. The arithmetic factor log p costs
O(L). The total error is therefore
 << L sqrt(L^9 A m0 H) sqrt((B+A^2) B L^3/A)
 << N L^7 sqrt(P H (1/A+A/B)).
This is the physical complement of the short frequency product bound.

In the empirical main term restore all t with negligible error.
At fixed p,q,j the sum over t is rapidly small, NOT estimated by
absolute values. Insert the compact Fourier representation of W.
Poisson summation on the translated function w0((N+t-jq)/N)
gives the absolute upper bound
 N integral |psi(v)| sum_{k in Z} |w0-hat(N(k-v/H))| dv,
where psi(v)=-b(|v|)/(2 pi i v); the factors due to the translation
have modulus one. The zero mode has argument of size at least M/2,
the others at least N|k|/2. Gevrey decay and M>exp(L^(2/3))
make this smaller than every power of N^(-1). The discarded t tails
remain harmless after multiplication by the empirical density 1/p.
This is where retaining the entire signed physical weight matters.

Combining the two cases, (13) yields at least a factor L^(-34)
per box and shell relative to N; summing O(L^3) choices proves
the displayed claim. The large-product balanced region and the
remaining wedge where PH is too large are still open.


## 9. Character completion at the long-prime edge; all strong imbalances

For A<=B^(1/3)/L^100, the total distinct-prime contribution is
O(N L^2) with **no further restriction on H or AB**. This is a
paper estimate for the signed reduction, not a full solution.
Here and below natural restrictions p,q>H/4 are retained. We
can also intersect the retained range with any choice of whole
dyadic boxes/shells. A q interval depending on p is harmless.

For P<4 use sections 3-4: pq<16N is below NL/J^2 for sufficiently
large N, and A<sqrt(B)/L^C for any required fixed C if P>=1/(4J).
In the latter assertion B is at least a fixed power of N by AB>=N/(4J).
For smaller P section 3 suffices. Hence assume P>=4, put R=N/B,
and use (14) with 2<=j<=2R<p, p<q. No restriction BH<=N is needed.
The term i=1 vanishes since p<=2A<<N/L^2 and j=1 is not inserted.
A congruence jq=N+t mod p selects exactly one integer i=(N+t-jq)/p;
those i<=0 vanish by support. Write its indicator as
 (p-1)^(-1) sum_{chi mod p} chi(q) chi(j) conjugate(chi(N+t)).
This is exact even for p dividing N+t, since jq is a unit.

Principal term. The contribution without the coprimality restriction
on N+t is rapidly small by Poisson as at the end of section 8b.
To subtract p|N+t, first sum over the allowed dyadic H for each
p,q,j. Since H<4p, W(0)=0 and W is Schwartz, one has
 sum_{H<4p} |W(-t/H)| << (1+|t|/p)^(-2).
Indeed on H>=|t| sum |t|/H, and below |t| sum (H/|t|)^2.
The sum of the right side on any one residue class mod p is O(1).
Using Chebyshev twice yields a bound per pair of dyadic boxes
 << R sum_{p~A} (log p)/(p-1) sum_{q~B} log q << N.
There are O(L^2) pairs of boxes. No absolute-value sum over an
additional L shells is lost here.

Nonprincipal term. Let Y(chi) be the largest absolute log-weighted
prime character sum over any subinterval of [B,2B). Then
 sum_{p~A} sum_{chi mod p, chi nonprincipal} Y(chi)
 << (B + A B^(5/6) + A^2 sqrt(B)) L^3.                           (15)
Use R.C. Vaughan, Math 571, Chapter 6, Theorem 4 (Basic Mean Value
Theorem), PDF p.49, https://personal.science.psu.edu/rcv4/571s25/Class571-06.pdf
with x=2B,Q=2A. All these characters are primitive, an interval is a
difference of prefixes and removing prime powers costs at most
O(A^2 sqrt(B) L^2) in total.

For each chi the triple sum before the outer (log p)/(p-1) costs
 << L^10 Y(chi) min(R,sqrt(A)) min(H,sqrt(A)).                   (16)
To see this without a hidden dependence of an endpoint on a second
variable, use coordinates x=q/B, y=j/R, z=t/H on [1,2] x [0,2]
x [k,k+1], k integer, and weight
 w0(xy) w0(1+(H/N)z-xy) W(-z).
All mixed derivatives of order at most one in each coordinate are
O(L^6 (1+|k|)^(-3)) since derivatives of w0 of order r cost O(L^(2r)).
Iterate one-dimensional partial summation on the product rectangle,
including endpoint faces. Prefix sums in q cost Y(chi); those in j
and t cost respectively O(L min(R,sqrt(A))) and O(L min(H,sqrt(A)))
by trivial bounds and Polya-Vinogradov (an interval, arbitrary shift).
For the latter, Fourier expansion of a primitive character modulo
p gives nonzero modes of modulus 1/sqrt(p), zero constant term;
the interval geometric sums add up to O(p log p). Sum over k.
Any q interval depending on p, not j or t, causes no difficulty.

Consequently the relative nonprincipal cost per box and shell is
 << L^14 min(1,sqrt(A)/R) min(H,sqrt(A))
              (1/A + B^(-1/6) + A/sqrt(B)).                     (17)
For A>=L^100 and A<=B^(1/3)/L^100 this is O(L^(-36)).
For A<L^100 use Siegel-Walfisz on each nonprincipal character
(Y(chi)<<B L^(-400), since B>=4N/L^100), or the prime progression
version summed over the at most 2A classes with an increased log
saving. In (16) there are O(A^2) characters, so this is also enough.
The estimate uses no Dirichlet GRH. Example: A=N^.20, B=N^.95 and
H=N^.19 are now covered, despite BH>N and P=N^.15.

## 10. Uniform seam with SharpJointProducts

Write a=log_N A, b=log_N B, h=log_N H, d=b-a,
rho=max(0,a+b-1). In particular, with any fixed positive margin
   33h + 32rho < 1,
all ratios are covered by these paper estimates, including BH>N.
Indeed products AB<N/(4J) are already disposed of. Otherwise
a+b=1+rho+o(1). Whenever d<=h+rho+epsilon use SharpJointProducts
(eq.6, 28h+27rho+5d<1), taking epsilon much smaller than the fixed
margin. In the opposite case A^2 H/N <= N^(-epsilon+o(1)).
If b+h>=1-epsilon, then a<=rho+h+epsilon+o(1)<.04 and b>.96;
section 9 suffices. If b+h<1-epsilon, apply section 8 for P>=1.
For 1/(4J)<=P<1 the same proof of section 8a works verbatim:
D0=P L^6>1, K0=A/H is bounded below, and PH<=min(A,B/A)/L^100.
This covers all alternatives. In particular the uniform balanced
product seam reaches h<1/33; the balanced ratio itself reaches
h<1/28 for rho=0. No claim is made for the complementary region.


## 11. Mobius transfer removes the upper restriction on the long prime

For fixed epsilon>0 the total of the actual distinct ordered prime
terms over whole boxes (p<q) with
 H^7 <= N^(1-epsilon),    A^2 H^3 <= N^(1-epsilon)                (18)
is O_epsilon(N L^2), without a condition on B>=A or P. One may
thin the selection in (A,H) but NOT in B. For example a=.39,
b=.99, h=.05 belongs to the new tail of the aggregate, outside
the ranges of (13) and section 9. This is a paper result.

First discard B<=N/(H L^100) by sections 3 and 8, since (18) implies
A^2 H<=N/L^100. Section 8a extends to 1/(4J)<=P<1 as in section 10.
If A<=H^2 L^150 in the remaining tail, A^3 L^300<=B for large N
by (18), and section 9 applies. Thus take A>H^2 L^150.
Set U=floor(H L^110). We have U<A, AU L^10<<N and HU L^10<<A.
Every j in the remaining tail satisfies j<=2H L^100<U.
Estimate instead all 2<=j<=U with unrestricted prime q and subtract
the extra terms with B<=N/(H L^100), j<=U. Indeed qj>=N/(2L^2) on
support, so q>=N/(2U L^2)>2A, q>H/4. The extra terms have
 H L^100<=R=N/B<=4U L^2,
so 2R<p and R*H L^4<<A. Section 8b applies with j restricted to
j<=U since this restriction is independent of q,t and P=A/R>H.

For j<=U we can include all higher prime powers q with weight Lambda(q).
At fixed q,j,t the nonzero integer N+t-jq, positive by the p-side
support, has sum of log p over its prime divisors at most O(L).
Keep |t|<=HL^4, discarding the rest by rapid decay. The cost is
 O(L^8 H sum_{j<=U} sqrt(N/j)) << L^8 H sqrt(NU),
by elementary prime power counting. This saves a fixed power by (18).

Let c(d)=-mu(d) for 2<=d<=U, zero otherwise, C(m)=sum_{d|m}c(d).
The exact identity on the q-side is
 sum_{j|n, 2<=j<=U} Lambda(n/j)
    = sum_{d|n} c(d) log(n/d)
       - sum_{rm=n, m>U} Lambda(r) C(m).                           (19)
Indeed log=Lambda*1, C(1)=0 and C(m)=1 for 2<=m<=U. The j=1
term must not be included. Use the same signed kernel as (14).

### 11a. Low products and the p-primary correction

In the first term all free progressions have modulus d<=U, and
pd<<N/L^6. In the second take first r<=X=N/(8AU L^6).
Here m>U is automatic by support, so expand C(m), giving free
progressions of modulus dr with pdr<=N/(4L^6).
If p does not divide dr the terms are rapidly negligible; likewise
all the first terms. Indeed after Poisson on both free multiples
frequencies k/p and l/(dr) cannot agree near the support: a common
frequency is integral and the band avoids integers by >=1/(2H).
Unequal frequencies are separated by >=4L^6/N. Thus a transformed
argument has size >=2L^6 (or >=M/2); Gevrey decay absorbs every
polynomial loss. For log use log(n/d)=log(N/d)+log(n/N) and the
dyadic profiles of section 3 of SharpVaughanBridge. Infinite alias
tails are summable by exponential decay. The p-side i>=2 is automatic.

Only r=p^v, v>=1, can give p|dr. At fixed such r and integer t
with p|N+t, put F_t(x)=w0(x)w0(1+t/N-x), uniformly bounded in norm
and variation. The signed sum over d and free multiples is
 sum_{2<=d<=U} c(d) sum_{k>=1} F_t(d r k/N)
    = (N/r) integral_0^infty F_t(x) dx sum_{2<=d<=U} c(d)/d + O(U)
    << N/r,
since U<=N/r and |sum_{d<=U} mu(d)/d|<=2 by summing mu(d) floor(U/d)
to 1. Sum |W(-t/H)| over the allowed H<4p first, then over t=-N
mod p as in section 9. Including weights this costs
 O(N sum_{p<=2N} (log p)^2 sum_{v>=1} p^(-v)) = O(N L^2).
This handles all H-dependent cuts by upper bounds before the geometric
summation; a divisor bound in place of the signed d sum would lose a log.

### 11b. Arbitrary large r including prime powers

Dyadically split r~D, r>X, set R=N/D. Thus U/2<R<=16 AU L^6,
U<m<=2R. The Lambda(r) weight has squared mass O(D L), so (7)
applies with B replaced by D and the interval r>X. Discard
|t|>H L^4. For p|m, necessarily p|N+t. Since |C(m)|<=tau(m),
 sum_{m<=2R, p|m} |C(m)| << (R/A)L
by tau(pu)<=2tau(u). Summing log p over p|N+t and bounding r
mass by O(D) gives O(N L^6 H/A), negligible here.

For p not dividing m use (14) with q,j replaced by r,m and weight
C(m). The empirical term (r mass divided by p) is rapidly negligible
by Poisson in t as in section 8b. Let s_p(a) be the sum of |C(m)|
over retained (m,t) with p not dividing m and am=N+t mod p. Then
 sum_{p~A} sum_a s_p(a)^2 << L^11 (A R H + (R H)^2).               (20)
Each pair forces p to divide N(m'-m)+tm'-t'm. This integer vanishes
only for identical pairs, since 4R H L^4<N by (18). These pairs cost
O(A R H L^7) by the second moment of tau. Each other pair has O(L)
prime divisors, and the total weight per copy of (m,t) is O(R H L^5).

Interval partial summation in r, Cauchy, (7) and (20) now cost at most
 C L^8 sqrt((H/R+H^2/A)(1+A^2/D))
relative to N. The four products inside the square root are bounded by
 O(H/U), H^2/A, H A^2/N, O(A^2 H^2 U L^6/N),
respectively. By (18), U=floor(H L^110), and A>H^2 L^150 this
gives O(L^(-40)) including the displayed logs. All summations fit.
This does not assert separate savings for arbitrary q-subintervals
of the transferred tail.


## 12. Short products and dual long cofactors: remove two powers of H

An extension, still on WHOLE B aggregates for fixed A,H:
 H^9 <= N^(1-epsilon),    A^2 H <= N^(1-epsilon)                 (21)
suffice for total O_epsilon(N L^2). In particular a=.435, h=.10
is now admissible with all B, whereas (18) failed. If A<=H^3 L^400
then (18) holds with epsilon/2 for large N; use that section whole.
Otherwise take A>H^3 L^400. All of section 11 through 11a still
works since AU L^10<<N, HU L^10<<A, A^2 H<=N/L^100 and
H sqrt(NU) saves a fixed power. Replace only section 11b as follows.

Again write r~D, r>X, R=N/D, U/2<R<=16AU L^6. Restrict
|t|<=H L^4. The p|m cost from 11b is unchanged. If p|r then r
is a power of p and necessarily p|N+t; for each p there is O(L)
total Lambda mass of such r. Summing log p over factors of N+t
and tau(m) over m<=2R thus costs O(L^7 H R)=o(N/L^20), since
D>=X/2>>A by (21). For units r,m use character orthogonality
as in section 9. The principal term, before excluding p|N+t, is
negligible by the same Poisson in t (restore the rapidly small
tails). Excluding p|N+t costs O(N L^6 H/A) by the divisor argument
and the 1/(p-1) normalization.

Use measure sum* = sum_{p~A} (p-1)^(-1) sum_{chi nonprincipal mod p}.
For r in any fixed subinterval of its range, (7) or the multiplicative
large sieve gives
 sum* |sum_r Lambda(r) chi(r)|^2 << D (D+A^2) L^3 / A.           (22)
In fact expanding a function on nonzero residues in multiplicative
characters, the nonprincipal contribution is no larger than the
squared distance to any constant on the classes, so (7) suffices.
In the next estimates each summation interval may be cut to any
fixed subinterval, independent of p,chi.

Write T_chi=sum_{|t|<=H L^4} conjugate(chi(N+t)). For s=2,3,
 sum* |T_chi|^(2s) << A H^s L^(4s).                              (23)
Indeed include principal characters for an upper bound. Equal products
of s shifts force equal multisets: evaluate the difference of the two
monic polynomials prod(X+t) at X=N; every coefficient difference is
<N in magnitude since (H L^4)^3<<N. Reduce modulo N successively.
Thus at most s! (3H L^4)^s tuples are exact equalities. Any other
pair costs O(L) primes dividing the nonzero integer difference.
This costs O(L(H L^4)^(2s)), absorbed as A>H^3 L^400.

For R<=A write J_chi=sum_{U<m<=2R} C(m) chi(m). Then
 sum* |J_chi|^4 << A R^2 L^15.
The multiplicative large sieve for the square has length <=4R^2
and coefficients bounded by tau_4. The bound follows from
tau_4(n)^2<=tau_16(n) and sum_{n<=x}tau_16(n)<<x log^15(2x).
For the first inequality compare on each prime power: pairs of
ordered four-part weak compositions of its exponent inject into
4-by-4 nonnegative integer matrices with those row and column sums
(use any deterministic greedy filling). For the second sum the
first 15 factors harmonically. The large sieve here follows also
by Gauss expansion and additive large sieve at reduced a/p.

For R>A the support m>=R/(4L^2)>U removes the sloping cutoff.
Expand C(m), d~F, d<=U, m=dk. Set K=R/F, so K>=A/U>A^(2/3).
Use the full rectangle d~F, 1<=k<=2K, letting the masks enforce
support. For D_chi=sum_{d~F} c(d) chi(d), the same large sieve
on the cube gives
 sum* |D_chi|^6 << A F^3 L^8,
since F^3<=U^3<A and tau_3^2<=tau_9. For the free interval
K_chi=sum_{k<=2K} chi(k), including any subinterval, we have
 sum* |K_chi|^6 << A K^3 L^14.                                   (24)
Here is a direct proof without a short-interval fourth moment input.
For fixed p remove whole periods, then expand by the primitive Gauss
sum. The nonzero Fourier coefficients on a signed dyadic block
|l|~Y<=p/2 have size O(min(K,p/Y)/sqrt(p)), up to a common unit
phase depending on chi. After removing that phase, the coefficients
are independent of chi. Orthogonality on including all characters
bounds the normalized sixth root of the frequency sum by
 C min(K,p/Y)/sqrt(p) * ((Y^3+Y^6/p) L^8)^(1/6).
Indeed the products of three frequencies are O(Y^3) with multiplicity
bounded by 8 tau_3, and each residue contains O(1+Y^3/p) such
integers; apply Cauchy to each class. The two terms above cost
O(L^(4/3) sqrt(K)) and O(L^(4/3) p^(1/3)), respectively.
Since K>>p^(2/3), summing O(L) blocks proves (24).

For R<=A use Cauchy with the two fourth moments; for R>A use
Holder on the three sixth moments for D_chi, K_chi, T_chi.
Either way the second moment with respect to sum* of the product
on the m,t side is O(A R H L^12) per rectangle. Pair with (22)
by Cauchy; the factor log p costs L. To restore the smooth masks
apply iterated partial summation on product rectangles in coordinates
r/D, m/R, t/(H L^4), or r/D,d/F,k/K,t/(H L^4). Their mixed first
derivatives including faces are O(L^12): up to four derivatives
on w0 cost L^8, and the t derivative on W costs L^4. The masks
are independent of p,chi, so the prefix moment estimates apply
at each integration point, without any maximal moment claim.
Including the O(L) choices of F, this costs at most
 C N L^24 sqrt(H/R + H A^2/N)
per A,H,D. Since R>U/2 and (21) holds, all summations fit.
This estimates the full extreme end, not its arbitrary pieces.


## 13. Keep the excess terms in the three sixth moments

The previous result (21) extends to
 H^7 <= N^(1-epsilon),   A^2 H <= N^(1-epsilon).                  (25)
As before we work with whole B aggregates. The new case is
 H^2 L^600 < A <= H^3 L^400;
for A<=H^2 L^600 use (18) with half the margin, and above the
upper limit use (21)'s proof for A>H^3 L^400, which uses no H^9
condition there. In particular the initial reductions in section
11 and the case R<=A of section 12 still apply, as H^2 L^8<A.
Put Z=1+U^3/A, where U=floor(H L^110).

For R>A each sixth moment incurs at most a factor Z, up to a fixed
absolute constant. In (23), the off-diagonal integer divisor cost
O(L(H L^4)^6) is O(A H^3 L^12 Z); the equal-product argument
remains valid. For D_chi the large sieve length may now be F^3>A,
at cost 1+F^3/A<=Z. For K_chi the extra p^(1/3) term in the
normalized sixth root contributes at most a factor
 C(1+p^2/K^3) << Z
to the sixth moment since K>=A/U. Thus Holder costs Z, not Z^3,
in the second moment of the product. The resulting bound relative
to N is
 C L^24 sqrt((H/R+H A^2/N)(1+U^3/A)).
Since R>A, the additional terms under the root are at most
 C L^330 (H^4/A^2 + H^4 A/N)
 << L^(-870) + L^730 H^7/N.
This proves (25), for example h=.14,a=.42 for every B collectively.


## 14. Average the completed cofactor over p: the H^5 region

For whole B sums the larger region
 H^5 <= N^(1-epsilon),    A^2 H <= N^(1-epsilon)                 (26)
also costs O_epsilon(N L^2). Example h=.19, a=.4, uniformly for the
aggregate over B. The two important changes are to retain the common
dual frequency interval when averaging over p and to apply the
multiplicative large sieve up to length A^2, not A.

For A<=H L^600 use section 8 and then section 9, since in the tail
B>N/(H L^100) we have B>=A^3 L^300. This includes the case
P<1 as in section 11. Take A>H L^600. Use U, X and (19) exactly
as in section 11. The extra subtracted terms with R=N/B<=4UL^2
now need not have R*H<A; use the following character
estimate instead of section 8, avoiding a sharp j cutoff in a
Poisson step on j. For these extra terms
H L^100<=R<=4UL^2<A, q>2A and j<p. Use section 12's principal
term argument with the prime weight in q (thus q is always a
unit) at cost O(N L^6 H/A); use the R<=A fourth moment below
with coefficients 1 on the restricted j interval. Its relative
bound is O(L^30 sqrt(H/R + H A^2/N)), which suffices.

The higher-power replacement, low products and p-primary correction
are unchanged: U<A, AU L^10<<N and H sqrt(NU) saves a fixed power.
For r>X use the unit decomposition of section 12. In particular
D>X/2>>A, so the deleted p|r terms are harmless. For the fourth moment
of T_chi on any fixed subinterval of |t|<=H L^4 distinguish two cases:
if H L^4<sqrt(A), use only the p-AVERAGED fourth moment (23),
which is sufficient, since H^2 L^8<A and the divisor cost is at
most O(A H^2 L^9). No individual shifted-interval assertion is
needed in that case. If H L^4>=sqrt(A), complete the shifted
interval by Gauss sums as in (24). Its normalized fourth root on
a signed frequency block Y is at most
 C min(H L^4,p/Y)/sqrt(p) * ((Y^2+Y^4/p)L^3)^(1/4).
This is O(L^(3/4)(sqrt(H L^4)+p^(1/4))) by splitting at p/(H L^4).
Sum over O(L) blocks. Thus uniformly
 sum* |T_chi|^4 << A H^2 L^15.                                    (27)
Here and below sum* is as defined in section 12.

The direct fourth moment for J_chi in section 12, without R<=A,
is bounded by C A R^2 L^15 (1+R^2/A^2). Thus (22), (27), the two
Cauchy steps and mask partial summation cost at most
 C N L^30 sqrt((H/R+H A^2/N)(1+R/A)).                            (28)
This works if R<=A, and also for every R<=16AU L^6 when
A<=H^(3/2)L^600: the extra terms under the root are H/A and
H A R/N << L^1316 H^5/N. The earlier subtraction uses the
same fourth moment since restricting j preserves the divisor bound.

It remains that R>A and A>H^(3/2)L^600. As in section 12 remove
m>U by support, expand d~F<=U and K=R/F. In contrast to (24)
apply Poisson in the free k variable BEFORE partial summation.
Write x=r/D, y=d/F, z=t/(H L^4), and
 g(u)=w0(xyu) w0(1+t/N-xyu).
For x,y in [1,2] this is supported in [0,2] and has Fourier
decay O(exp(-c sqrt(|xi|)/L)) uniformly, by the same Gevrey
derivative bound as in section 3 of SharpVaughanBridge. We get
 sum_k chi(k) g(k/K)
    = (K/sqrt(p)) phase(chi) sum_{l nonzero} conjugate(chi(l))
                                         g-hat(l K/p),
where the phase has absolute value one. The k sum may run over Z
by support. Retain 1<=|l|<=Y=4 A L^6/K: outside this COMMON
interval the total cost is negligible by the exponential decay.
If Y<1 the entire block is negligible.

Take partial summation in x,y,z and l/Y, retaining W(-t/H).
All mixed derivatives of order at most one per coordinate are
O(L^16), uniformly on the rectangle: three mask derivatives cost
L^6, the derivative on W costs at most L^4, and differentiating
the Fourier factor in l/Y costs O(YK/p)=O(L^6). Integrate in u
on [0,2]. These bounds hold pointwise in p, so no p derivative
is needed: for each face and integration point, take the uniform
amplitude bound, leaving the character sums over common prefixes
independent of p. Sum both frequency signs separately.

For prefixes of d and of l, respectively, the normalized eighth
moments sum* are bounded by
 C A F^4 L^15 (1+F^4/A^2),   C A Y^4 L^15 (1+Y^4/A^2).
Indeed apply the multiplicative large sieve to fourth powers,
using tau_4^2<=tau_16 as in section 12. Here F<=U and
Y<=4U L^6 because R>A. Holder with exponents 8,8,4,2 for d,l,t,r,
using (27) and (22), and reinstating K/sqrt(A), costs relative to N
 C L^36 sqrt((H/R+H A^2/N)(1+U^2/A)).                           (29)
For details, the length factor sqrt(FY) K/sqrt(A) is 2 L^3 sqrt(R).
The two eighth-moment excess factors have product bounded by
 C L^3 (1+U^2/A)^(1/2).
The logs in the four moment roots contribute 15/8+15/8+15/4+3/2=9,
and the variation, log p and F sum add 16+1+1 more. This leaves
room in L^36. As R>A, the extra terms under the root in (29) are
 O(L^220 (H^3/A^2 + H^3 A/N)).
The first is O(L^(-980)). For A<=H^2 the second is O(L^220 H^5/N);
for A>H^2 it is O(L^220 H A^2/N). Thus (26) suffices throughout.
The admissible A,H choices are disjoint from any whole-B subtractions
to which earlier estimates are also applied.

