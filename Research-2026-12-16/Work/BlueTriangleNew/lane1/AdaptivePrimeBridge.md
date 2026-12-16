# Adaptive long-prime bridge at fixed K (paper theorem)

Ordinary RH only for the transfer to actual prime pairs. The estimate on
the local prediction is unconditional. No pointwise Hardy-Littlewood
approximation is postulated. This is for smooth interior packets, not the
full sharp triangle; the final signed discrepancy is not yet bounded.

## 1. Statement and dictionary

Let e(v)=exp(2 pi i v), b fixed smooth compactly supported in (0,1),
S_m(X)=sum_{n>=1}(Lambda(n)-1)b(n/X)e(mn/X). For 0<delta<1/18 let
 K^delta <= M <= K^(1/9-delta),    h(m)=H0(m/M)/M,
with H0 smooth, uniformly bounded seminorms, supported on 1<=|v|<=2.
Write W(u)=integral h(m)e(m(u-1))dm, and for fixed C>=16 put
 D=C M, P=K/D, H=K/(4M), b_d(u)=b(u)1_{u>d/D}, F_de=b_d*b_e
(continuous convolution). Then, for fixed large integer K,
 B(K,K) = integral h(m)e(-m) S_m(K)^2 dm
 = sum_{2<=d,e<D} sum_{r>=1} W(r/K)
     [ T_de(r;P) - K/(de) F_de(r/K) S_de(r) ] + O(K^(1-delta/2)),    (1)
where
 T_de(r;P)=sum_{p,p' primes>P: dp+ep'=r} log p log p' b(dp/K)b(ep'/K),
 S_de(r)=sum_{q>=1} c_q(r)c_q(d)c_q(e)/phi(q)^2,
c_q are Ramanujan sums. Ordered pairs, including all common divisors of
d,e and possible p=p', are retained. In fact the entire subtracted local
prediction is within the error, after summing d,e. Constants can depend
on delta,C and the smooth profiles.

In LongPairLocal notation N=K, shift r-K, kernel on the positive band
H0-hat(-(r-K)/(4H)), with transform using e(-x xi); reflect the negative
band. The old short-shift range H<=K^(1/6) is inapplicable. Here H/d
is at least K/(4 C M^2), and P is sharp, not a smoothed surrogate.
One may truncate |r-K|<=K^(1-delta/2) at arbitrary power savings by
Schwartz decay and polynomial bounds below. For delta=.001, M<=K^.02,
(1) and SeparatedPrimeResidual (1) connect the actual separated weighted
discrepancy to this unweighted one, through the same B(K,K), with error
O(K^.9995) per shell satisfying both support restrictions. This does not
identify their individual summands.

## 2. Uniform sharp prime cutoff and prime-power deletion

The exact convolution Lambda*1=log implies
 sum_{d,n>=1} Lambda(n) b(dn/K)e(mdn/K) = O_A(K^-A)
by Poisson on the log-weighted smooth profile. The unweighted part of
S_m(K) is equally negligible. For each n<=P let Y=K/n>=D. Poisson on d
gives O_J(Y(M^-J+Y^-J)), since |m|<=Y/8. Hence we may remove the
entire n<=P range, including any chosen subset of it, at arbitrary
savings after summation. The d=1 contribution for n<=P vanishes by
support. Thus S_m(K) equals minus the sum over d>=2,n>P up to rapid errors.

To remove higher prime powers without an incomplete stationary phase
bound, insert a smooth nonincreasing theta(d/D), one up to 1, zero from
2 on. It changes nothing for n>P. Now restore n<=P just in the prime
powers p^j, j>=2. The preceding Poisson estimate is still uniform:
theta(Yv/D)b(v) has bounded derivatives of all fixed orders since v
stays away from zero and theta is compact on the positive half-line.
For 2<=d<=2D, X=K/d, the unrestricted higher-power sum is
 O(X^(1/4) sqrt(M) log K).
Indeed for j=2,3 use the RH explicit formula with Y=X^(1/j) on
sum_n Lambda(n)b((n/Y)^j)e(m(n/Y)^j). The pole integral is rapidly
small. In log(n/Y) coordinates the zero integral for |gamma|<=C_j M
is O(sqrt(Y/M)) by the second derivative test; larger ordinates decay
to arbitrary order by parts. Together with the unit zero count and
trivial-zero terms this costs O(sqrt(Y M) log K). Replacing Lambda by
primes there loses O(sqrt Y log K), and j>=4 contributes trivially
O(X^(1/4) log K). The same explicit formula at j=1 gives
|S_m(K)| << sqrt(K M) log K. The total higher-power error is
O(K^(1/4) M^(5/4) log K); squaring the negative prime sum therefore
costs O(K^(3/4) M^(7/4) log^2 K), within (1) since ||h||_1=O(1).
This proves (1) before subtraction of the local term.

## 3. Full local density, including common factors

Write g=(d,e), A=(d/g)(e/g), P0=2A, b0=1 if 2|A and 2 otherwise,
 C_A=(A/phi(A)) b0 product_{p not dividing 2A}(1-1/(p-1)^2),
 f(l)=1_{(l,P0)=1} mu(l)^2 product_{p|l} p/(p-2).
The local identity (LongPairLocal §2) is S_de(r)=0 unless g|r and
 S_de(gt)=g C_A 1_{(t,A)=1} 1_{b0|t} sum_{l|t} f(l)/l.
Indeed at a prime with p^a exactly dividing g the Ramanujan terms up
to level a sum to p^a 1_{p^a|r}, the next term reduces to the
primitive local factor times p^a on this support, and later terms
vanish. The primitive factor is p/(p-1) times 1_{p not dividing t}
if p|A, and 1+c_p(t)/(p-1)^2 otherwise. This also shows convergence
at fixed r>0; restricting q to squarefree before factoring g would
be incorrect.

For G=F_de W, bounded in sup and total variation uniformly, with
||G||_1 << 1/M and support in a fixed compact subset of (0,2), obtain
 sum_r S_de(r)G(r/K) - K integral G
 = g C_A sum_{j|A} mu(j) sum_l f(l)/l
    [sum_{k>=1} G(l k/Q) - (Q/l) integral G],    Q=K/(g b0 j).        (2)
This follows by inclusion-exclusion, since (l,2A)=1 and
 C_A sum_{j|A} mu(j)/(b0 j) sum_l f(l)/l^2 = 1
by Euler products. Here and below K^o(1) costs can absorb divisor
bounds and all fixed logarithms.

## 4. Nonconstant local error

Split l smoothly by theta(l/Z), psi=1-theta, Z=K^(2/3+delta).
On l<=2Z, Y=Q/l >> K/(M^2 Z) >> M since M^3 Z<=K^(1-2delta).
The transform of G is integral h(m)e(-m) b_d-hat(v-m)b_e-hat(v-m) dm,
hence O(1/v^2) for |v|>=4M by bounded variation on both factors.
Poisson is justified by continuity and absolute convergence of the
periodized Fourier series. Thus the bracket costs O(1/Y). Including
g C_A and summing j gives O(K^o(1) de Z/K), using g^2 A=de.
After weighting by K/(de) and summing d,e this is O(K^o(1) M^2 Z).

For l>=Z we have
 sum_{l<=x} f(l) = c x + O_eps(P0^eps x^(.5+eps)), c << K^o(1),
by factoring zeta(s) from its series: the remaining Euler factors
are 1+2p^(-s)/(p-2)-p p^(-2s)/(p-2) off P0 and 1-p^(-s) on P0.
Their absolute series at .5+eps is O_eps(P0^eps); convolution with
1 and floor truncation give the displayed estimate. For fixed k the
summand psi(l/Z)G(l k/Q)/l has variation O(k/Q), l comparable to Q/k,
k<=2Q/Z. Substituting c dl for the f-weighted counting measure costs
 K^o(1) sum_{k<=2Q/Z}(Q/k)^(-1/2) << K^o(1) Q/Z^(3/2).
The integral comparison term weighted by psi(l/Z) Q/l^2 has the same
error by partial summation on the infinite tail. The two continuous
main terms differ by
 c integral G(u)/u [sum_{k>=1} psi(Qu/(kZ))
             - (Qu/Z) integral_0^infty psi(v)dv/v^2] du.
The bracket is O(1) by monotone integral comparison, so the cost is
K^o(1)/M. Restoring weights and summing d,e yields in all
 K^o(1) (M^2 Z + K^2/Z^(3/2) + K/M)
since sum_{d,e<D} gcd(d,e)/(de) << log^3(2D), by expanding the gcd
as a sum of Euler totients. This fits the error in (1).

## 5. Constant density: sum the sharp boundaries before estimating

The term K integral G in (2), after weighting, totals
 K^2 integral h(m)e(-m)
  [sum_{2<=d<D} (1/d) integral_{u>d/D} b(u)e(mu)du]^2 dm.
Integrating by parts B times leaves O_B(M^-B log(2D)) inside the
bracket plus endpoint terms of constant multiples of
 m^(-j-1) sum_{2<=d<D} b^(j)(d/D)e(md/D)/d,   0<=j<B.
These are rapidly small by Poisson in d applied to b^(j)(v)/v:
d=1 and d>=D vanish by support, and M<=|m|<=D/8. The complete
constant term is therefore negligible. This last step cannot simply
be asserted for arbitrary submasks in d,e, or after taking absolute
values term by term. The remaining question in (1) concerns the
actual signed prime-pair discrepancy, not a local-density error.
