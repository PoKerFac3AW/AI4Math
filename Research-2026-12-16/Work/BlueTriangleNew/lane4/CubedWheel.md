# A cubed-log roughness cutoff at the same prime threshold

Paper proof, not Lean. Use the notation and analytic hypotheses of
TwoRough.md, but work in the smaller window 0<eps<1/32,
N^eps<=H<=N^(1/32), and keep P=N^(3/10). Assume ordinary RH.
Here log is natural. In this note y=(log N)^3, R=N^(11/100).
The product of all primes <=y is NOT bounded by R.

## 1. The statement

Let Delta(m,n) have the meaning of TwoRough.md. Then
 [X,X] = sum_{m,n>=2, (m,n)=1, P^-(mn)>y} Delta(m,n) + O(N log N).      (1)
Here P^-(u) is the smallest prime factor of u. In fact the discrepancy
removed from the full coprime sum over m,n>=2 in this step is
O_A(N/log^A N) for every fixed A>0, for each N, not almost all N.
Thus this applies beyond the old logarithmic wheel in that same
prime tail, including products with small factors just above that wheel.
It does not estimate the surviving pairs of primes or composite rough
cofactors. It does not extend to all H in TwoRough.md.

The bridge to [X,X] need not be repeated at a new P: the beginning of
Section 6 of TwoRough.md is at exactly this P. More directly, its full
cofactor identity, subtracting two mixed singletons and adding back
Delta(1,1), also follows from Sections 2 and 3 below. We use
LongPairLocal.md (7),(8) for the O(N log N) double-singleton model.
All noncoprime discrepancies are removed by AllNoncoprime.md.
The argument for the present window does not need the RH block
energy estimate: ordinary RH enters via the ordinary PNT remainder
in Section 2, and the growth of H allows all higher powers above P
to be removed by direct counting.

## 2. Enlarging the two-divisor budget

We first prove, now including a cofactor 1 when permitted,
 sum_{d,e>=1, (d,e)=1, de<=R}
   |sum_{m,n>=1, (m,n)=1, d|m,e|n} Delta(m,n)| << N^(1-1/200).         (2)
Use CoprimeWheel.md Sections 1-3, with the following explicit changes.
Take S0=N^(16/100), Q=P, Y=N^(1/5). At the Mobius divisor s,
set D=d/(d,s), E=e/(e,s), Xs=N/s, r=N+h and t=r/s if s|r.
Absolute estimates are uniform in s|r. The range s>S0 costs over
all boxes at most N^(1+1/32+.11-.16+o(1)), by the divisor tail
in AllNoncoprime.md (4) and at most R(1+log R) boxes. No
coprimality is required in the majorant after inversion.

For s<=S0, Xs>=N^.84, DE Q^2/Xs<=N^(-.13);
hence the smooth Fourier projection has arbitrary power precision.
The label approximation above Q costs O(Xs L^2/sqrt(Q)) per box,
where L=log N. On the harmonic side the smallest cutoff exceeds
N^(.84-.11-.30-o(1))>Y. As in CoprimeWheel.md, for denominator k
the two folded indices are j_D=k/(k,D), j_E=k/(k,E). Including
the 1/D and 1/E factors, all actual and approximate coefficients
are bounded respectively by O(L^2 tau(k)/phi(k)) on either side.
This uses 1/phi(j_D)<=D/phi(k) and similarly for E. Thus the
k>Y tail costs Xs N^o(1)/Y by LongPairLocal.md (7).
For k<=Y the actual truncated coefficients differ from the
infinite -Lambda(j_D)/phi(j_D) before 1/D by O(L/Q) when j_D>1;
the harmonic errors are as in CoprimeWheel.md Section 3.
For j_D=1 the difference of constants C-C0 is
O(L^2/sqrt(P)) by ordinary RH as in AllNoncoprime.md Section 4;
after dividing by D this is at most O(L^2/(sqrt(P) phi(k)))
since then k|D. Likewise on the E side. Consequently the constant
mismatch in the product also costs at most Xs N^o(1)/sqrt(P)
by the absolute divisor estimate, without requiring a mean-zero
projection. The total per box is O(Xs N^(-.15+o(1))).
Summing s|r, all shifts and boxes costs
  N^(1+1/32+.11-.15+o(1)) = N^(.99125+o(1)),
which proves (2). The same proof at s=1 alone with d=e=1 gives
the unrestricted sum over all positive cofactors before inversion.

## 3. One isolated prime when d can exceed H

We need
 sum_{d<=R} |sum_{a>=1} Delta(da,1)| <<_A N/L^A.                       (3)
Use the proof of TwoRough.md with arbitrary |lambda_d|<=1.
The true coefficient on the second side may again be replaced by
Lambda(v), and the first by the low-divisor approximation A_0(u/d)
with Q=P. Errors are respectively O(H sqrt(N) N^o(1)) and
O(N H N^o(1)/sqrt(P)), using the harmonic sum of 1/d.
There are NO higher frequencies with denominator >T=RP=N^.41.
There is, however, an important new logarithmic term: d may be
larger than H. It cannot be discarded by support.

Write j_d(k)=k/(k,d). Using (5) of CoprimeWheel.md, the true
first coefficient from the low-divisor approximation is exactly
 sum_{k<=T} c_k(u) [a_k log u+b_k],
 a_k=sum_{d<=R,k|d} lambda_d/d,
 b_k=-sum_{d<=R,k|d} lambda_d(log d+C)/d
     -sum_{d<=R,j_d(k)>1} lambda_d B_{j_d(k)}/d.
The bounds |a_k|<<L/k, |b_k|<<L^2/k follow as in TwoRough.md (4).
In the true signed convolution freeze the factor
 F(u/N)(a_k log u+b_k)
at u=N-v, extended smoothly by zero, retaining c_k(N+h-v).
As in TwoRough.md (4), the total translation cost is
O(H^2 N^o(1)), since the derivative is O(L^C/(Nk)) for a fixed
constant exponent C and sum_{u<=2N}|c_k(u)|<=2N tau(k).
Poisson in h gives the expression
 4H sum_{2H<k<=T} sum_{l mod k}* V(4Hl/k)e(-Nl/k)
      sum_v Lambda(v) G(v/N)[a_k log(N-v)+b_k]e(lv/k).                 (4)
Here G vanishes outside (0,1); logs are used only on its support.

The mixed model gives this same expression with the innermost
sum replaced by
 (mu(k)/phi(k)) integral G(x/N)[a_k log(N-x)+b_k] dx.
To verify this, the second harmonic factor is mu(k)/phi(k)
since the second cofactor is 1. On the first side repeat the
folding argument of Section 2 at s=1,E=1: its k>Y tail costs
O(N H R N^o(1)/Y), and the harmonic replacement and C-C0 errors
are at most N H R N^(-.15+o(1)) for k<=Y. For j_d(k)=1 retain
log(x/d)-C instead of dropping it. Extend the resulting series
to T using the absolute tail bound with coefficients (a_k,b_k);
freeze the first variable at N-x with O(H^2 N^o(1)) error by
the indicated derivative and the absolute divisor estimate.
Poisson now gives the stated principal expression including the
nonconstant log weight.

For completeness the nonprincipal estimate of TwoRough.md Section 5
applies separately to G(v/N) and G(v/N)log(N-v). The latter has
sup plus variation O(L) on the support, offset by the smaller a_k.
Removing nonunits and replacing induced characters by primitive
costs O(T^(3/2)L^4+T L^4). The principal discrepancy is controlled
to any log order by ordinary PNT and partial summation. For small
conductors <=L^(2A+30), use Siegel-Walfisz at a sufficiently large
fixed exponent (e.g. 6A+200). For larger dyadic conductors M,
Akbary-Hambrook Theorem 1.2 (1.1), https://arxiv.org/pdf/1309.2730,
and numerator completion give
  L^(13/2) [N/sqrt(M)+H(sqrt(N)M+N^(2/3)sqrt(M)+N^(5/6))].
All terms except the first save fixed powers, since M<=T and
  1/32+1/2+.41<1,  1/32+2/3+.205<1,  1/32+5/6<1.
The first still saves the required A logs after summing blocks.
This proves (3). No estimate on pairs of primes in a specific
progression has been used.

By (2),(3) and symmetry the sum of absolute divisor tests in (2)
with m,n>=2 and (d,e)!=(1,1) is <<_A N/L^A: if d=1 or e=1
only the corresponding isolated-prime term has to be subtracted.
If both divisors exceed 1 no correction is needed.

## 4. Deduplication beyond the divisor budget

Write W=product of primes <=y. For coprime m,n the indicator of
gcd(mn,W)=1 is exactly
  sum_{d|m,e|n,de|W} mu(d)mu(e).
The summands with 1<de<=R cost <<_A N/L^A in discrepancy by
Sections 2 and 3. We do NOT replace the remaining signed sum by
a set indicator. Its absolute value is at most tau(m)tau(n) times
the indicator that some de|W with d|m,e|n and de>R exists.
In that event multiply the prime factors of this de in increasing
order up to and including the first crossing of R, retaining their
side labels. This produces d'|m,e'|n with R<d'e'<=Ry and d'e'|W.
Thus the pointwise remainder is bounded by N^o(1) times the sum of
these crossing indicators, using m,n<=2N on the support. This works
also when prime powers divide either cofactor.

For each fixed crossing d',e', put D'=d'e'. On the actual side for
fixed r=N+h, u=mp and r-u=nq require u=0 mod d', u=r mod e'.
Since (d',e')=1 there are <=2N/D'+1 such u. The prime weights at
each u sum to at most L^2 up to an absolute constant. Since
D'<=Ry<N, the cost is O(N L^2/D'). On the model side keep
(m,n)=1: formula (3) of LongPairLocal.md gives
 0<=S_mn(r)<=product_{p|mnr} p/(p-1)<=N^o(1).
The integral is O(N/(mn)), so summing the two harmonic series
on multiples of d',e' costs N^(1+o(1))/D'. Hence after the
sum over h the remainder is at most
 N^(1+o(1)) H sum_{D'|W,D'>R} 2^omega(D')/D'.
With z=8/25=.32, Rankin's inequality bounds the last sum by
 R^(-z) product_{p<=y}(1+2p^(z-1)) <= N^(-.0352+o(1)).
Indeed sum_{p<=y} p^(z-1) <= O(y^z)=O(L^.96)=o(L).
As .0352>1/32 the remainder saves a fixed power. This completes
(1) and the stronger discrepancy assertion for the additional
wheel exclusion. The result is still a reduction: it does not
bound the signed error when both cofactors avoid the cubed-log wheel.

