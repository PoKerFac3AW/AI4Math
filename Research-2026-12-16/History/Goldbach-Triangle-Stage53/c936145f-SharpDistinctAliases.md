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

