# Removing the prime collision by switching the order of the dilation sum
Paper proof under RH. This is a companion to SwitchedPrimeCollision.md.
We use all its hypotheses, in particular J=lambda^{300}, V=N^{3/4}.
Apply this argument separately for ell=1,2 with their original signs.

## 1. Exact additional claim
The part of the exceptional sequence (2) in SwitchedPrimeCollision with
  p>=J^{6/5},   e<=p^{1/13}                               (R)
has clipped Haar norm O(sqrt(Nh)). Therefore the joint deletion of
that note can retain only those collision terms for which
  p<J^{6/5} or e>p^{1/13}.                                 (S)
In particular, throughout
  J^2<=j<N^{1/4},  e<=j^{1/20},  t>j^{6/5},  etv>V,        (A)
the new remaining sequence has **no terms** of the second centered
branch for any v. Indeed p>j^{7/10} implies p>=J^{6/5} and
p>=e^{13} here. This is simultaneous deletion with the companion
terms in the surrounding region, not an absolute or isolated estimate
on an arbitrary subrectangle of (A). Small j and larger e still matter.

## 2. Completing j, not p
Write B=j e p t. Then
  jN/(B p)=N/(e p^2 t),   B/j=e p t.
Both right sides are independent of j. First complete the j sum,
keeping precisely (R), e p t>V, e t>=2, p not dividing ell e,
(e,ell)=1 and (j,p)=1, with no other restriction on j,t beyond
positivity and the physical use B<=N. The condition et>=2 prevents
a zero logarithm and was automatic in the original region.
Use the actual coefficient
  -mu(e) phi(e)/e * (Lambda(t)-1) * (1-1/p) log(p)/p
    * E_ell(N/(e p^2 t); ell e p j) / [log(e t) log(e p t)]. (1)
We prove the completed sequence small, and pay back the added tails
in section 4.

At fixed e,p analyze the sequence in b=j t before dilation by k=e p.
Its Dirichlet series, omitting the scalar -mu(e)phi(e)/e times
(1-1/p)log(p)/p, is
  F(z)=zeta(z)(1-p^{-z}) sum_{t<=N, et>=2, ept>V}
   (Lambda(t)-1)t^{-z} / [log(et) log(ept)]
   * [sum_{a<=N,(a,ell e p)=1} mu(a)^2 chi_z(a) w_ell(a e p^2 t/N)/a
                       - I_ell rho_z(ell e p)],             (2)
where chi_z(a)=prod_{r|a,r prime}(1-r^{-z}) and
rho_z(K)=rho(K) prod_{r prime,r not dividing K}(1-r^{-z}/(r+1)).
This is exact on all required coefficients. Indeed for Re z>1 the
sum over (j,ap)=1 gives zeta(z)(1-p^{-z})chi_z(a) because p does
not divide a. For the density, p is already included in ell e p,
so excluding p from j also produces precisely (1-p^{-z}).
The prime product defining rho_z is absolutely convergent in Re z>0.
The cut t<=N only removes terms with B>N. Thus (2) is meromorphic
on Re z>0 with at most the single pole of zeta at 1.

## 3. Uniform second moment and Haar transfer
On sigma=1/2+1/lambda, every centered height interval |Im z|<=T,
1<=T<=N^8, gives
  ||F||_{normalized L2} << lambda^8.                       (3)
Indeed the normalized L4 norm of zeta is O(lambda^2) on this line,
as in SecondConvolution §2. That of each partial polynomial in t
of Lambda(t)-1 is O(lambda^4) by its (C). The restrictions on t
form an interval and the logarithmic denominators and w_ell cut
have bounded size and variation, uniformly in a,e,p. Summation by
parts and Minkowski therefore cost O(lambda^4) in each t sum.
Finally |rho_z| is bounded uniformly, |chi_z(a)|<=tau(a) and
sum_{a<=N} tau(a)/a << lambda^2. Holder proves (3). No pointwise
logarithmic estimate on the critical strip has been assumed.

As in AllScaleSmallDivisors, apply Mellin inversion to k^{-z}F(z)/z
on this line, after subtracting the linear residue from the prefix.
The latter cancels in the Haar difference for i>=2h. Testing by
compact smooth functions justifies the shift because the polynomial
and absolutely convergent factors in (2) have bounded growth on
this closed vertical strip and zeta has polynomial growth.
For |Im z|>N^8 use the absolute estimate O(sqrt(N) lambda^3)
for the multiplier of zeta in (2). The zeta fourth-moment bound
on higher dyadic intervals has fourth root
O(lambda log(3+T)) by the same Gaussian argument as in
SecondConvolution. Thus the integral of |F|^2/|Im z|^2 on this
tail is O(N^{-7} lambda^{10}), negligible. The low derivative and
high prefix estimates with split (N+1)/h now give
  ||H_h of the dilated sequence||_2 << sqrt(Nh/(ep)) lambda^8.
In fact on the low range the squared derivative costs
O(lambda^{16}(N+1)/(h k)); the high prefix squared norm costs
O(lambda^{16}(N+1)h/k). Multiply the former by 4h^2, the latter
by 16 and use the summatory step function on the unit intervals.
There is no cut-dependent loss here. Summing with the omitted
scalars gives a total at most
  const * sqrt(Nh) lambda^8
     sum_{p>=J^{6/5}} (log p) p^{-3/2} sum_{e<=p^{1/13}} e^{-1/2}
    << sqrt(Nh) lambda^8 (J^{6/5})^{-1/2+1/26}.
This is smaller than required. All sums over p in this note are
prime sums, estimated by Chebyshev and partial summation.

## 4. The artificial boundaries
Any actual completed input with B<=N has j<N^{1/4} since ept>V.
First remove all j<J or j<e^{10}. For fixed j,e,p with j e p<=N,
use the finite t polynomial for Lambda(t)-1 with the stated t cuts
and logarithm weights. In physical B the weight
E_ell(jN/(B p);ell j e p) on B>2H has size and variation O(lambda)
by summing w_ell(a B p/(jN))/a for a<=N (on the present domain
j<N^{1/4}, jN/(2Hp)<=N for large N). Apply SecondConvolution (5)
in the notation of SwitchedPrimeCollision, i.e. (E) with its
bounded-variation version, with dilation j e p. The cost is
  O(sqrt(Nh/(j e p)) lambda^6)
before the external factor O(log(p)/p). By (R) the omitted j are
<=p^{5/6}, since J<=p^{5/6} and e^{10}<=p^{10/13}. Thus these terms
in all cost
  << sqrt(Nh) lambda^6
     sum_{p>=J^{6/5}} (log p) p^{-3/2+1/26+5/12}
  << sqrt(Nh) lambda^6 (J^{6/5})^{-7/156},
using 1/2-1/26-5/12=7/156. This is sufficient.

We are left with j>=J and e<=j^{1/10}. For p<=j^{7/10} or
p>j^{6/5} the two absolute prime-tail estimates in section 4 of
SwitchedPrimeCollision apply unchanged: they were proved for each
fixed j,e,p separately, and the t polynomial estimate is uniform
over partial intervals. In particular those estimates do not need
t>j^{6/5} if et>=2 is kept. They also survive (R) by positivity
of the majorants. For the remaining primes, ept>V and p<=j^{6/5}
imply
  t>N^{3/4}/j^{13/10} > N^{17/40} > j^{6/5}.
Thus the last terms are exactly (1) with all original cuts and
(R), proving the additional claim. Multiplication by the full Haar
norm O(sqrt(Nh) lambda) in a reflection therefore stays within
O(N h lambda), hence O(N lambda^2) in the merged triangle.

The conclusion is a simultaneous elimination at the stated accuracy,
not a proof of the untouched complement. In particular no estimate
on the small-j branch or on the full frozen target is asserted.
