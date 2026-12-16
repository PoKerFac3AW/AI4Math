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

