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


## 15. Heath-Brown splitting on BOTH sides and a packing argument

The next enlargement is
 H^4 <= N^(1-epsilon),    A^2 H <= N^(1-epsilon).                (30)
For this region the sum over all B>=A for the distinct ordered prime
terms p<q is O_epsilon(N L^2). In particular h=.24,a=.37 is covered.
All restrictions as to whole B sums remain. This proof is analytic,
not a Lean compilation. No Dirichlet GRH or pair correlation is used.

### 15a. Smooth the two cuts before expanding the arithmetic factors

Use section 14 where H<=N^.19. Else A<=H L^600 is handled by
sections 8 and 9 exactly as there, now using H^4<=N^(1-epsilon).
Assume A>H L^600 and set U=H L^110. Average the exact identity (19)
over the integer cutoff floor(vU), with v distributed by a smooth
nonnegative Gevrey-2 density on (1,2) of integral one. The LHS has
the extra smooth multiplier beta(j/U), beta(x)=Pr(v>=x); it still
equals the full original contribution for B>N/(H L^100). For the
subtracted boxes below that boundary use (28) with this extra bounded
coefficient on j, as R<=4UL^2<A there. All higher-power corrections
and the first term of (19) are unchanged in order. Likewise split
r by a smooth mask at X=N/(32AU L^6), supported up to 2X for the low
part, one through X. Section 11a applies uniformly to that part
(d<=2U, r<=2X), including the signed p-primary estimate before taking
the average. Use smooth dyadic partitions on r>X; factors of two in
endpoints throughout are immaterial. The cases R=N/D<=A are as in
(28): at fixed m the averaged coefficient
 E(m)=average[1_{m>floor(vU)} C_{floor(vU)}(m)]
is bounded by tau(m). All principal and nonunit terms are handled as
in sections 12 and 14; the smooth dyadic and r cutoffs have uniformly
bounded variation and do not depend on t.

For R>A the mask forces m>=R/(4L^2)>2U. Its coefficient is now
 E(m)=-sum_{d|m, d>=2} mu(d) beta(d/U).
In this regime the only remaining sum is the nonprincipal character
sum in section 12 with m=dk, weighted by this smooth cutoff and by
Lambda(r). The next steps apply to THIS sum, not to the omitted
unit or principal corrections.

### 15b. Factorization with smooth long factors

Write Z=N^.01, M(s)=sum_{d<=Z} mu(d)/d^s. On coefficients n<=4N,
  1/zeta = M sum_{j=0}^{109} (1-zeta M)^j.
Indeed the omitted term is (1-zeta M)^110/zeta with no support in
this range. Multiplying by the Dirichlet series of log n gives the
corresponding identity for Lambda. This proves the needed finite
Heath-Brown type formula directly. Expand both mu(d) and Lambda(r).
We obtain a bounded number of products of factors either supported
up to Z with coefficients mu, or free, with coefficient 1 or log.
The free k is also present. The restriction d>=2 is smooth on integers
by inserting a fixed Gevrey transition from 1 to 2. All original
masks of d,r,n=rdk are retained. Partition each individual variable
by smooth dyadic cutoffs so each block length X_i is comparable
to the integers it represents, X_i>=1. There are O(L^C) choices
with fixed C. Products of the X_i are comparable to N up to factors
O(L^2) in either direction by the w0 support. Discard empty blocks.

Every variable with X_i>sqrt(A) is free. Complete ALL such variables
by Gauss-Poisson, replacing their character by its conjugate, at
cost X_i/sqrt(p) and a common unit phase per variable. Retain a
common frequency interval 1<=|l_i|<=4 A L^6/X_i. If empty the block
is negligible. For f=log_A H>=1/2 also complete the t sum with the
translated character as in (27), at cost H/sqrt(p), frequency
1<=|l|<=4 A L^6/H, and an extra phase e(plus or minus Nl/p)
inside this one frequency sum. For f<1/2 keep the original shifted
window and (27). In all cases discard |t|>H L^4 smoothly before
any transformation: insert a fixed cutoff through that threshold,
zero beyond twice it. The resulting error is rapidly small.

Here are details ensuring these operations do not impose variable
prefixes on the later large sieve. Normalize original variables by
X_i and t by H. On the support the normalized real variables are in
fixed compact intervals, and normalized t has size O(L^4). The product
cutoffs have uniform Gevrey derivative bounds in each completed
variable of order n bounded by L^C (C L^2)^n (n!)^2: if a product
cutoff is being differentiated on its transition, its normalized
slope is bounded there, except the allowed L^2 for w0. The arguments
of w0 are products divided by N (or one plus t/N minus that product);
the product of normalized scales is O(N) before this division. The
same estimate holds for mixed derivatives with total order n, by
Leibniz and the chain rule for fixed-degree multilinear arguments.
W itself has bounded derivatives of size C^(n+1) by compact Fourier
support. Hence integrating by parts in the largest normalized Fourier
coordinate gives L^C exp(-c sqrt(max |xi_i|)/L), enough for all
discarded tails since the dimension is fixed. On the retained
rectangle each transformed coordinate has size O(L^6), so partial
summation in all variables (including normalized frequencies) costs
only L^C. In detail use the fundamental theorem of calculus on each
coordinate up to the face of the common box, then exchange integrals
and sums. Take uniform bounds on the mixed derivatives at fixed p.
The resulting arithmetic sums are products over COMMON prefixes,
with the one p-dependent linear phase attached to the completed t
sum, not to any other factor. This uses no maximal character moment.

### 15c. Length accounting and moment budgets

Write x_i=log_A min(X_i,A/X_i), rounded up to zero if negative.
Then 0<=x_i<=1/2. All resulting arithmetic lengths are at most
A^(x_i+o(1)); each factor has coefficients bounded by N^o(1).
The logarithmic changes for indices just above A cost only N^o(1)
because nonempty dual intervals force X_i<=4AL^6. Set
 f=log_A H, g=log_A(N/(A^2 H)), S=sum_i x_i.
Then 0<f<1, g>=epsilon, and S<=2+f+g+o(1). In applying Holder,
normalize each sum by the square root of its length (use A^x_i,
and H or A/H for the t sum). Together with all Gauss factors this
restores at most sqrt(NH) N^o(1). Use the measure sum* of section 12
divided by A, which has bounded mass. The remaining prefactor
relative to N is thus
 A sqrt(H/N) N^o(1) = A^(-g/2+o(1)).                              (31)

For any group of arithmetic factors of total length exponent v,
its normalized L^2 norm is <= A^(max(0,v-2)/2+o(1)). Indeed replace
any conjugated sum by its complex conjugate inside absolute values
so the product is an ordinary character polynomial, with coefficients
bounded by a fixed divisor function times N^o(1); then apply the
multiplicative large sieve on sum*. Repeated factors are allowed.
In particular a single factor of exponent x has bounded normalized
2s moment up to N^o(1) whenever sx<=2 for fixed integer s.
The normalized t factor has fourth norm <=N^o(1) for all f by
(27), or directly for f>=1/2 by orthogonality on the dual interval.
On the dual interval the normalized 2s norm is at most
 A^(max(0,s(1-f)-1)/(2s)+o(1)),                                  (32)
since at each p the products of s frequencies have multiplicity
N^o(1) and each class contains O(1+(A/H)^s L^(6s)/p) such integers.
The p-dependent phase does not affect that count.

### 15d. Packing with slack

Fix delta=min(epsilon/100,10^(-5)). The following estimates have
strict margin compared with the available g/2 in (31).

First, if f<=2/3-delta, shorten the length exponents, if necessary,
to numbers y_i<=x_i with total S'=min(S,2+f+delta). This shortening
is bookkeeping only: all large sieve bounds are on the unshortened
sums. Put v=S'-2. If v<=0 one group suffices. If 0<v<=2/3,
order the y_i decreasingly and form the first two groups by stopping
each as soon as its sum reaches v. Each weighs at most 1: one or two
items suffice for this upper bound, and if three or more are used,
the last weighs at most v/2. The remaining third group weighs at
least v. Hence every pair has weight <=2. Empty groups may be used
when v<=0. Write the absolute product as the square root of the
product of the three pair products. Holder uses 1/4 for each pair
(using its second moment) and 1/4 for t. Restoring the x_i costs at
most A^((S-S')/2+o(1)) since each added length occurs twice. This
saves at least delta/2 in the exponent relative to the budget g/2.

Now take 2/3-delta<f<3/4-4delta. Shorten instead to total
S'=min(S,2+f+3delta)<2.75. Use (32) with s=3 at cost at most
A^(delta/2+o(1)). If at least four y_i exceed .4, group the first
four in pairs; each group is between .8 and 1, and the third has
weight >=v=S'-2. This gives the three-pair argument as above.
If two or three exceed .4 and the first two sum to <=.875, use
these two as first group. The next group reaching v has weight
<=1.125 by the same last-item argument; their total is <=2.
These constructions are needed only when v>0. In each case
(S-S')/2+delta/2<g/2 with fixed margin.

For the remaining configurations take individual 2s_i moments,
s_i=floor(2/y_i) capped by a sufficiently large fixed integer
(depending only on the fixed number of factors); at y_i=0 use the
cap. Capping increases the sum of Holder costs by at most .0001
in total. Without the cap, a weight y<=.4 costs at most .3 y,
and larger weights cost 1/8. With at most one larger weight the
total is <=.3*2.75+.005=.830. With two or three and the first
two summing to >.875, it is <=.3*2.75+3*.005-.3*.075<.818.
Both fit together with the t cost 1/6. Restoring x_i costs at most
A^((S-S')/2+o(1)) by the repeated-factor estimate. This finishes
the middle range.

Finally let f>=.75-4delta. For each arithmetic y_i use the same
individual moment prescription, costing at most 5 y_i/16 before
capping. Choose a still larger cap so its TOTAL extra cost is
<delta/100. Shorten to S'=min(S,2+f+lambda), using the table:
 f range                     lambda       s for t
 [.75-4delta,.77)            6delta          4
 [.77,.8-delta)              delta/2         4
 [.8-delta,.875)             3delta          5
 [.875,.9)                   delta           8
 [.9,1)                      delta          10
In each row 5(2+f+lambda)/16 + delta/100 + 1/(2s) <=1.
The extra exponent in (32) is at most 2delta in the first row,
delta/2 in the third, zero elsewhere. Together with (S-S')/2
this is strictly below g/2 by at least delta/4. Restoring x_i
uses the same repeated-factor estimate. This proves a fixed power
saving for every expanded nonprincipal block. All factors N^o(1)
and the polylogarithmic block counts are absorbed for fixed epsilon.
The principal and common-base terms still have their stated total
O(N L^2) cost. The region (30) follows, with no assertion that
its individual extreme B subintervals can be separated.


## 16. Collapse the entire opposite side: no auxiliary restriction on H

For every fixed epsilon>0, all distinct ordered prime contributions
in the signed reduction with the SMALLER dyadic prime scale A satisfying
    A^2 H <= N^(1-epsilon)                                       (33)
have combined size O_epsilon(N L^2), on ALL retained shells. In other
words after removing this region, BOTH primes must exceed
sqrt(N/H) N^(-epsilon/2), up to dyadic factors. There is no H^4
condition and no upper restriction on the other prime. This remains
a statement for the union over B, not its arbitrary subintervals.
Example: h=.30 and a=.34 are included. This endpoint simplification
uses the packing argument of section 15 but not the Mobius transfer.

By section 14 it suffices to handle H>N^.19. If the small side exists,
A>=H/8, hence H^3<=64 N^(1-epsilon). On each such shell let P denote
the positive log-weight sum of proper multiples of all the primes
in (33) with p>H/4, including the physical mask w0. Let Q denote
the corresponding sum for all primes p>H/4, and E that for all
higher prime powers exceeding H/4. Use the signed bilinear form of
SharpVaughanBridge (3). The union with at least one small index
(including its diagonal for now) contributes
 2 B(P,Q) - B(P,P).
The P,P term costs O(N L^2) in total since all products are <=N/J
by (33), sections 1-3 apply to distinct primes, and common bases are
paid by SharpVaughanBridge section 4. That same bound removes the
diagonal in the union. It is enough to bound B(P,Q) in aggregate.

We claim ||P||_M << sqrt(N) L in the notation of (5) there.
Indeed i=1 vanishes by support as p<<N/L^2. After Poisson each
packet is (N/p) log p times w0-hat at N(alpha-k/p), up to sign.
Only 0<|k|<=4p/H can matter: all other tails are rapidly small by
Gevrey decay, as in section 2. For the retained aliases k/p the
separation is >=1/(4 max(A)^2), since p is prime and 0<|k|<p.
Truncating to distance L^6/N therefore leaves disjoint packets by
(33), again at negligible total cost. Plancherel and bounded
integral of |w0|^2 yield
  ||P||_M^2 << H sum_p (p/H) (N/p)^2 (log p)^2 / N << N L^2.
By (5) the replacement B(P,Q) by B(P,Q+E) costs a power saving:
H>N^.19 and M=N/H>>N^(2/3) make both terms of that estimate
power small, uniformly over retained physical scales. No common
base is removed twice in this substitution.

Write S for the exponential sum of w0(n/N)(Lambda(n)-1).
SharpVaughanBridge (2) gives Q+E=-S up to rapidly small error.
The constant sequence also vanishes to rapid order on this shell
by Poisson. It remains, up to sign, to bound the actual expression
 sum_p log p sum_{n>=1} Lambda(n) sum_{t: n=N+t mod p}
   W(-t/H) w0(n/N) w0((N+t-n)/N).                                (34)
Here p runs over the small side. Indeed i=(N+t-n)/p is integral
and its forbidden values i<=1 have zero weight. Work in one A box.

Terms p|n force n=p^v, p|N+t. For each n=p^v the sum over this
progression of |W| is O(1) since H<4p. They cost O(A L^2) per box
and shell. For p not dividing n apply character orthogonality on
the units as in section 9 with j=1. In the principal term the whole
t sum is rapidly small by section 8b. Subtracting p|N+t costs at
most C N sum_{p~A} (log p)/(p-1) << N per box and shell, using the
same progression bound. Thus the entire principal term fits.

For the nonprincipal term simply apply sections 15b-d with the sole
arithmetic coefficient Lambda(n), n on the w0 support; no d,k,m
or cutoffs on the other factor are now present. To spell out the
hypotheses: A>=H/8>N^.19/8, Z=N^.01<sqrt(A); the normalized
arithmetic scales have product between N/L^O(1) and O(N);
w0(n/N)w0((N+t-n)/N) has exactly the regularity used there.
The sign of the t character is conjugate as before. We have
g>=epsilon by (33) and f<=1+log_A 8. If f>=1 use the last row of
section 15d with f replaced by 1 in the packing, absorbing log_A 8
into o(1); the dual t length is at most polylogarithmic, or its
interval is empty. All other cases are verbatim. Thus (31) saves
a fixed power, completing (33) after summation over O(L^2) choices.
The appeal to ordinary RH is in the preceding signed reduction;
the character estimate for (34) has no GRH input.


## 17. A polylogarithmic margin, all shells, shorter dependency chain

For some absolute constant C0, uniformly on
       A^2 H <= N / L^C0,                                        (35)
the aggregate with at least one selected smaller scale is O(N L^2).
There is no H lower bound besides the original H>L^2. C0 here is
not asserted to be numerically small. This version uses sections
1-4 and 9 for very small primes, section 15b-d's packing, the
signed bridge, and section 16's return to Lambda, but does not
require sections 11-14 or the moving Mobius cut. We give details
because an arbitrary N^o(1) loss would not suffice in (35).

Handle the union with smaller scale A<N^.05 satisfying (35) by
sections 1-3 if AB<N/(4J), and otherwise by section 9 since
B>=N^.95/(4J). For the rest take P as in section 16 but with
N^.05<=A and (35). Its extra intersections with opposite scales
below N^.05 are covered by sections 1-3 as their products are
O(N^.55). The rest of the P,P and diagonal arguments are unchanged.
The disjoint packet proof works if C0>=20. In bounding B(P,E)
take the WHOLE P for each H as in section 16, not individual A:
M>>N^(2/3) whenever P is nonempty, since p>H/4, and
 sum_{H>L^2 dyadic} (log(2H))^(1/4) H^(-1/8) << L^(-1/4) J^(1/4).
Thus (5) in SharpVaughanBridge still pays the entire replacement.
Equation (34), including its principal and nonunit terms, follows
unchanged for all such A. The remaining bound uses A>=N^.05,
Z=N^.01<sqrt(A), f=min(1,log_A H), g=log_A(N/(A^2 H)).
Clamping f at 1 changes length estimates only by a constant factor.

For clarity the shifted t factor in section 15 when f<1/2 needs
only (27) and the divisor argument immediately above it. It costs
a fixed power of L, including when H L^4 is close to sqrt(A).
When f>=1/2, (32) costs only extra fixed log powers: for products
of s same-sign frequency indices (split signs first), group by the
integer product; the square sum of its multiplicities is at most
 sum_{n<=Y^s} tau_s(n)^2 <<_s Y^s log^(s^2-1)(2Y^s).
Apply Cauchy within each residue class, which contains O(1+Y^s/p)
such integers. This tolerates the linear phase depending on p.
The divisor estimate follows by the same matrix injection as in
section 12 with s rows and columns. For mixed arithmetic products
of j factors with individual lengths X'_i, their coefficient square
sum is likewise bounded by C_j (prod X'_i) L^(j^2+C j), because
the individual coefficients are at most O(L) after partial
summation. Thus the group or repeated-factor large sieve estimates
in 15c cost only fixed log powers provided the repetition cap is
fixed. All logarithmic changes in lengths, e.g. Y=4AL^6/X_i,
and all dyadic choices, partial summations and Gauss factors cost
fixed log powers: the finite identity has fewer than 230 factors.
In particular S<=2+f+g+O(log L/log A), with an absolute constant.

Use delta=min(g/100,10^(-5)) throughout 15d. The stated savings
from the packing still hold up to fixed log powers, with ONE
point to address: the moment caps must not grow as delta tends to
zero. Choose one fixed cap so large that total overhead is below
10^(-5) (e.g. 10^8). The middle configurations of 15d already have
this much room. For the final table, rows 1,3,4,5 have at least
.001 of room even after including this overhead, by their endpoints.
In row 2 the shortened total is at most 2.8, so at most six y_i
can exceed .4. The smaller weights cost <=.3 y_i before capping;
each larger one costs 1/8<=.3 y_i+.005. The arithmetic cost is
therefore at most .3*2.8+6*.005+.00001=.87001, leaving room for
the t cost 1/8. All repetition counts are now absolutely bounded.
Errors in S of size O(log L/log A) cost only fixed powers of L
on restoring exponents. No change to the signed sum is involved.

The resulting relative nonprincipal bound after all choices is
 L^C A^(-delta/4)
for an absolute C independent of C0. For delta=10^(-5) this is
rapidly small in logarithmic terms; otherwise A^(-delta/4)
=(A^2 H/N)^(1/400). Take C0>400(C+10)+20. This proves (35).
The deficit left is at and above the square-root threshold in
M=N/H, including the narrow transition; the estimate does not
yield a saving for A=sqrt(M).


## 18. Across the threshold for actual long free factors

Here is a signed estimate WITH the real center phase for part of
the previously uncovered region. This concerns a subfamily of the
arithmetic expansion in (34), not the entire sum for the box.
Let A=N^a, H=N^h, S=N^s, s<=a, and write u=a-s. Suppose with
fixed positive margins that
 20 h + 14 u < 3 - 5 max(a,1-s),    8(h+u) < min(a,1-s).         (36)
Then the terms of (34) with a free smooth factor of size S on the
Lambda side have a fixed power saving. For instance a=.50, h=.01,
s=.49 works, and A^2 H=N^1.01. At s=a=.5 the upper limit is
h<.025. A factor S>A by a fixed power is easier by Poisson.
As usual a fixed power margin tolerates o(1) changes of exponents.

More precisely expand Lambda as in 15b, select any one free factor
on each qualifying whole dyadic block (choose the first to avoid
overcounting), and denote it by j. Write n=mj, m~X with
X=N^(1-s+o(1)), j~S. Grouping the other variables gives arbitrary
coefficients b_m<<N^o(1); the coefficient log j if present belongs
in the smooth j profile. The dyadic partition is made BEFORE
any constraint on n beyond its smooth masks. The t sum can be
truncated at |t|<=H L^4. Where p|m, one must have p|N+t, hence
at fixed t the cost is O(N^(1+o(1))/A), by summing the log p
of these divisors and counting multiples of p up to 2X. Summing
t is harmless by (36).

For (m,p)=1 use Poisson in j on j=(N+t) inverse(m) mod p.
The exact zero mode is S/p times an integral with respect to j/S
of the original smooth weights, independent of the residue.
Sum over all t with W(-t/H) BEFORE taking absolute values.
For fixed real j this is rapidly small by section 8b, since the
only t-dependent mask besides W is w0((N+t-mj)/N). The missing
t tails are negligible. For the other modes the arithmetic phase is
 e(k(N+t) inverse(m)/p).
There is no absolute value or average on N. Keep 0<|k|<=4AL^6/S,
by Gevrey decay, and fix one sign and a dyadic |k|~K. For fixed t
the smooth transform times A/p has variation O(L^C) in the three
normalized coordinates k/K, m/X, p/A, including all mixed faces:
the transform argument kS/p is O(L^6), and the scales multiply
to O(N) up to logarithms. Thus ordinary iterated partial summation
reduces to independent prefixes. No derivative falls on the phase.

Use Bettin and Chandee, Trilinear forms with Kloosterman fractions,
Theorem 1, (1.2), https://arxiv.org/pdf/1502.00769 , with parameter
plus or minus (N+t), lengths K,X,A and weights 1,b_m,log p
on the respective supports (primality included). The extra factor
(1+|N+t|K/(XA))^(1/2) is N^o(1), since XS=N^(1+o(1)).
With the three l2 norms inserted, the sum before S/A is at most
 N^o(1) K X A [
   (K X A)^(-3/20) max(X,A)^(1/4) + min(X,A)^(-1/8)].
Both terms increase with K. Insert the upper limit K=N^(u+o(1)),
the factor S/A and the absolute t sum O(H). The cost relative to N
is at most
 N^(h+u+o(1)) [
   N^(-3(1+2u)/20+max(a,1-s)/4) + N^(-min(a,1-s)/8)].
Both exponents are strictly negative precisely by (36). This does
not treat blocks in which all free factors are too short. It shows
that using the actual phase, rather than an absolute character
moment, can cross A=sqrt(N/H) in the stated subfamily.


## 19. Signed dispersion past (33): an arbitrary short factor

Here we work in (34), i.e. one prime-multiple packet paired with
Lambda, not an isolated positive contribution of the original
prime pairs. The sign in section 16 when translating B(P,Q+E) is
MINUS this term. Sections 18-19 do not by themselves remove a full
prime box, and cannot be inserted without the other HB terms.
For A<=N^(.5-epsilon) the packet disjointness, P times higher powers
and P times P estimates of section 16 still apply, since they need
only (max A)^2<=N^(1-fixed margin), not (33).

The construction is inspired by Fouvry-Radziwill, Level of distribution
of unbalanced convolutions, https://arxiv.org/abs/1811.08672 ,
but we prove the needed shifted, signed estimate directly: the bound
there for one small residue should not be multiplied by H blindly.

Write A=N^a, H=N^h and eta=2a+h-1>=0. Suppose N^b=D is a short
factor in the convolution, b>max(h,eta) by a fixed margin, and
 23 h + 36 b + 17 eta < a,     8 h + 15 b + 8 eta < a              (37)
with fixed margins. In particular this implies D<A/10, DH=o(N)
and b<.1. Replace the coefficient Lambda(r) in (34) by any
 sum_{mn=r, m~X, n~D} alpha_m beta_n,   X=N^(1-b+o(1)),
with independently bounded N^o(1) coefficients. Then the result
is O(N^(1-c)) for some c>0. In particular a=.498, h=.005, b=.007
works (eta=.001). The short factor does not have to be free.
In the limit h,eta tending to zero this recovers b<1/72.

### 19a. Signed centering before dispersion

Put c=N+t. For fixed p,n, since n<p the indicator is
 1_{m=c inverse(n) mod p}.
Subtract 1/p. The removed term is rapidly small after summing all
t with W(-t/H) as in section 8b. Restrict |t|<=H L^4 and use
partial summation on m/X, n/D, t/(H L^4) in the two masks only.
All mixed first derivatives cost at most L^C. It thus suffices to
bound the centered sum for independent intervals in these variables,
with coefficients w_t=W(-t/H) on a t interval. Cauchy on m costs
O(X N^o(1)) for its squared coefficient norm. Extend the remaining
nonnegative square to all m with a fixed nonnegative smooth majorant
g(m/X) of the m interval. Expand. Write c'=N+t' for the second
copy. We must bound this second factor by o(N^2/X) with a power
saving; here N^2/X=X D^2 N^o(1).

When p=p', the complete-period mean of the product is
 1_{cn'=c'n mod p}/p - 1/p^2,
and the smooth nonzero aliases modulo p are negligible since X/A
is large by a fixed power. The equation cn'=c'n over the integers
forces n=n', t=t', since DH L^4=o(N). Other pairs cost O(L) primes
dividing the nonzero difference. Thus the contribution divided by
X D^2 is at most
 N^o(1) (H/D + H^2/A).
This is power small by (37).

For p not equal to p' the zero mode vanishes by CRT and centering.
The terms with only one progression have rapidly small nonzero
aliases as before. For the double progression Poisson gives
 X/(pp') sum_{k nonzero} g-hat(kX/(pp')) e(k Phi),
 Phi= c inverse(np')/p + c' inverse(n'p)/p'   mod 1.
Put K=A^2/X=N^(b-h+eta+o(1)), large by a fixed power. The transform
decays faster than any power of k/K. Retain |k|<=K N^tau with tau
arbitrarily small fixed, using sufficiently many derivatives.

### 19b. Equal quotient: do not pay K

Let theta=c n'-c' n. If zero, n=n', t=t', and
 Phi=c/(n pp') - c inverse(pp')/n  mod 1.
For each fixed p,p' the k sum is
 << min(K,1/||c inverse(pp')/n||)
with value K allowed at integral phase. This follows by partial
summation after restoring the rapidly small tails: the variation
of g-hat(kX/(pp')) e(k c/(n pp')) is O(N^o(1)), since
K N/(D A^2)=N^o(1). An N^o(1) factor is understood in the bound.
At fixed p, each invertible class of p' modulo n occurs O(A/n)
times. Summing the minimum over those classes costs
 O(n log(2n)+K gcd(c,n)).
Moreover sum_{n~D} gcd(c,n)/n << tau(c)=N^o(1).
Consequently the normalized cost here is
 N^o(1) (H/D)(1+K/D),
which saves a power by (37) since b>max(h,eta).

### 19c. Unequal quotient: two-sided CRT balances the BC variables

For theta nonzero factor n'=d s where d contains exactly the full
prime powers in n' whose primes divide n, so (s,dn)=1. Direct CRT
and additive reciprocity give
 Phi = theta inverse(d n p')/(s p) + c'/(n' p p')
                  - c' inverse(s p p')/d   mod 1.                (38)
Fractions with denominator 1 in the modular terms mean zero.
Indeed reciprocate c' inverse(n'p)/p' to obtain the real correction
c'/(n'pp') and the two terms -c' inverse(n'p')/p and
-c' inverse(pp')/n'. Combining modulo p gives theta inverse(nn'p')/p.
Now extend that modulus to sp, subtracting
theta inverse(d n p'p)/s. This cancels the s-component of
-c' inverse(pp')/n' because theta=-c'n modulo s.
For coprime n,n' the final modular correction in (38) disappears.

Split |k|~Y<=K N^tau and signs. Partial summation in k/Y,p/A,p'/A
handles the real correction and g-hat along with A^2/(pp'):
their variation is N^(O(tau)+o(1)). For each k expand the last
modular phase on the unit group modulo d as a function of pp'.
Parseval gives sum_chi |gamma_chi(k)|^2=1, whence
 sum_chi ||gamma_chi||_{2,k} <= sqrt(d Y) times an absolute constant.
The two character factors on p,p' are independent bounded weights.

Apply Bettin-Chandee (1.2) with frequency k, coefficient theta,
inverse variable d n p', modulus s p. Coprimality is exactly
p not equal to p' since p,p' exceed n,n'. The lengths are
comparable to Y, A D d, A D/d, but the latter two l2 norms are
only N^o(1) sqrt(A) each. The real-parameter factor satisfies
 1+|theta|Y/(A^2 D^2) << N^(O(tau)+o(1))
by |theta|<<N D. After the character sum the bound is
 N^(O(tau)+o(1)) A^2 Y [
   A^(-1/20) D^(19/20) d^(3/4) Y^(-3/20)
   + A^(-1/8) D^(7/8) d^(5/8)].
The apparent d losses disappear on average: at fixed n,
 sum_{n'~D} d^(3/4) << D prod_{l prime dividing n}(1-l^(-1/4))^(-1)
                     << D N^o(1).
For the last inequality each sufficiently large prime factor
contributes at most l^epsilon, and the rest cost a fixed constant.

Both Y powers are positive after multiplication, so use Y=K
with a loss N^O(tau). Restoring X/A^2 and summing n,n',t,t',
the cost relative to X D^2 is bounded by
 N^(O(tau)+o(1)) H^2 K [
    A^(-1/20) D^(19/20) K^(-3/20) + A^(-1/8) D^(7/8)].
The two exponents are exactly the differences in (37) divided
by 20 and 8 respectively. Taking tau sufficiently small proves
the asserted saving. Neither replacing theta by independent phases
nor ignoring the equal-quotient term would justify this result.


## 20. Three free factors via the true translated Kl_3 trace

Another subfamily of (34) is accessible when there is no short
divisor in the range of section 19. Suppose a whole expanded block
has three smooth free factors with scales X_i=N^(s_i), 0<s_i<a
(strict fixed margins), S=X_1 X_2 X_3=N^s. Assume 1-s<a and, after
permuting their labels, the following strict inequalities hold:
 s > 7a/4+h,    s > 3a/2+h+s_3/2,    s > 5a/2+2h-s_3.            (39)
For example a=.498, h=.005 and three equal s_i=1/3 apply.
All remaining factors may have arbitrary product coefficients
bounded by N^o(1) on their natural range m<=N^(1-s+o(1)).
The total cost is O(N^(1-c)) for some c>0. The third variable
in (39) need not be the largest.

Use Fouvry, Kowalski and Michel, On the exponent of distribution
of the ternary divisor function, https://arxiv.org/pdf/1304.3199 ,
Theorem 3.2 and (3.2), as in their section 5.2. We apply their
trace sum, NOT a final asymptotic for an entire divisor function.
All four variables are units modulo p by the lengths. Therefore
p|N+t contributes zero. The principal character, with the unit
restriction on N+t removed, gives negligible total by Poisson on t.
The resulting correction costs at most N^(1+o(1)) H/A by summing
log p over factors of N+t for |t|<=H L^4. Here h<a follows from
the inequalities when a is near .5; impose explicitly h<a.

For fixed m,t with p not dividing N+t, write c=(N+t)/m in F_p.
The nonprincipal character expansion of x1 x2 x3=c has coefficient
conjugate(chi(c))/(p-1). Apply Poisson in all three x_i. Their
product mask can be coupled: in normalized coordinates its smooth
Fourier transform and fixed-order mixed derivatives are O(L^C),
with tails as in section 15b. Keep nonzero |l_i|<=Y_i=4pL^6/X_i
only, all units. Expanding the three Gauss sums gives exactly
 1/(p-1) sum_{chi nonprincipal} tau(chi)^3
                            conjugate(chi(c l1 l2 l3))
    = p Kl_3(c l1 l2 l3;p) + 1/(p-1),
where tau uses the positive additive phase and Kl_3 is normalized
by 1/p. Indeed including the principal character gives the sum
of e((u+v+w)/p) over uvw=c l1 l2 l3, and tau(1)=-1.
The constant correction costs O(L^C/p) per m,p,t including the
Poisson factor S/p^3; it is admissible by (39).

By prefix partial summation on l_i/Y_i and Theorem 3.2 the remaining
cost per m,p,t is at most
 N^o(1) (S/p^2) sqrt(Y_1 Y_2 Y_3)
    sqrt(Y_1 Y_2 Y_3/sqrt(p) + Y_1 Y_2 + sqrt(p) Y_3)
 << N^o(1) [p^(3/4) + sqrt(p X_3) + p^(1/4) sqrt(S/X_3)].
The twist c is a nonzero dilation of the fixed rank-three trace
in (3.2), so the conductor is uniform. Summing over (m,p,t) costs
N^(1-s+a+h+o(1)); the three terms give (39) respectively.

Thus for instance the completely balanced three-factor case is
not an obstruction at the crossing a=.498,h=.005, even though
neither (36) nor the short-factor selection of section 19 fits it.
This argument does not cover four balanced factors, nor does it
supply a bound for the entire HB expansion.


## 21. Four free factors: exact twist after completing two variables

This is a diagnostic of a remaining block, not a claimed power saving.
Write X_i=N^(1/4+o(1)), i=1,...,4, a just below 1/2 and c=N+t.
For p~A, retain p not dividing c, and first take smooth independent
weights f_i(x_i/X_i). General product masks reduce to this case
by smooth Fourier expansion on a fixed box with L^C derivative
costs. All variables are units. Put u=x1 x2, v=l3 l4, e_p(x)=e(x/p),
and Kl_2(a;p)=p^(-1/2) sum_{z unit} e_p(z+a/z).
For the nonprincipal part of the congruence x1 x2 x3 x4=c mod p,
the exact expression is
 (X3 X4/p^2) sum_{x1,x2} f1(x1/X1) f2(x2/X2)
   sum_{l3,l4; p not dividing l3 l4}
       f3-hat(l3 X3/p) f4-hat(l4 X4/p)
       [sqrt(p) Kl_2(c v inverse(u);p) - 1/(p-1)].
This uses two Gauss-Poisson formulas with positive Gauss convention:
orthogonality over ALL characters gives the unnormalized Kloosterman
sum, then the omitted principal character has Gauss square +1.
In particular the twist is v/u, not v*u. There is no arbitrary
fourth-moment phase replacement. The correction alone is harmless
by absolute values. The trace coefficients have the common u length
N^(1/2+o(1)) and v length N^(2a-1/2+o(1)). Their product length
is N^(2a+o(1)), exactly the critical p^2 scale.

Equivalently before completing, Holder with the four separate
character polynomials costs N^(1/2+o(1)) per translated residue
using each fourth norm. For X_i>sqrt(p) this follows by Gauss
completion to length p/X_i and the divisor-square estimate.
Averaging the *actual* t-polynomial in the same Holder application
requires further care; an absolute sum here loses H. In particular
this route does not show a gain for a=.498,h=.005.
The d4 result https://arxiv.org/abs/2404.04749, Theorem 1, concerns
a complete average of additive residues. It does not supply a saving
for a fixed short translate near N or for these individual factors.
Also a Kuznetsov sum over smooth unrestricted moduli cannot replace
the prime-modulus support without controlling the weight log p.
Any extension by those routes has to address the inverse argument
and the actual modulus weights simultaneously.

Lean interface for section 19: BlueSignedCRT.lean (Lean 4.36.0)
proves phase, lift_phase and coincident. In (38) take q=p', b=c',
n'=d*s. The choice d=n', s=1 works even without (n,n')=1 and is
the unsplit formula used in SharpJointDispersion. These finite
identities do not claim Lean proofs of the analytic estimates.

