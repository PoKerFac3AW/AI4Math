# Exact drift cancellation and a genuine signed subblock for all reduced numerators
Paper proof under RH, for the large-n residual of ReducedCofactor.md.
The argument uses the unweighted short-interval prime variance under RH
as in BlueCount.core_energy and the endpoint idea in PrimeCofactorDrift.md.

## 1. What is retained, and what is proved
Let lambda=1+log N and let H be the maximum Haar scale,
N/(8 lambda^2)<=H<=N/(4 lambda^2), X=4H and Y>=X.
Let U=N-D_top with 0<=D_top<=N^{3/4}. Fix 0<delta<1 and
V=N^{1-delta}. The exact sequence to be analyzed, only on
1<=B<=N, is
  T(B)=sum_{j n=B,n>V} mu(n) phi(n)/n E(N/n;B).
The proof below first cancels a drift in the **whole** sequence,
before cutting any convolution variables. Then it takes the part
with j<=J0 and d<=D0, for any fixed positive integers J0,D0.
Here d is the Moebius-side divisor in n=d v after logarithmic
differentiation, not an offset of the Haar packet. NO further bound
is placed on the numerator a in the reduced fraction q/B=a/j.
Call this part R(B), with the exact definition in section 2 below.
For any 1<=h<=H and M=N,N-h,N-2h we prove
  sum_{Y<i<M-Y}|H_h R(i) H_h R(M-i)| <<_{J0,D0,delta} N h lambda. (1)
Thus **both** sides of this subblock together cost O(N lambda^2)
on the actual merged triangle, uniformly over the common endpoint
average. Absolute values in (1) come only after a signed convolution
and the Haar differences. Pairings with the complementary d or j
range are not bounded by (1).

## 2. A convolution with no uncontrolled deterministic drift
For every j write the L-part as a sum over squarefree a coprime to j.
On j n=B its terms are
  mu(n) g_a(n) /a * 1_{N/2<a n<=U} log(N/(a n)),
where g_a is defined **completely multiplicatively** by
  g_a(p)=(1-1/p) 1_{p not dividing a}.
The density term, with its minus sign, is
  -I rho(j) mu(n) g'_j(n),
where g'_j is completely multiplicative, equal at p to
(1-1/p) times (1 if p|j, p/(p+1) otherwise).
These equalities hold because mu restricts n to squarefree integers.
For either g, with ordinary Dirichlet convolution *,
  mu(n)g(n) log n = -[(mu g)*(Lambda g - 1)](n) - [(mu g)*1](n),
  [(mu g)*1](n)=prod_{p|n}(1-g(p)).                         (2)
Here 1 is the constant-one sequence, and Lambda g is pointwise.
Indeed logarithmic differentiation of 1/zeta, or the elementary
identity mu log = -mu * Lambda, proves the first equation on
multiplication by g(n). The second is finite inclusion-exclusion.
In particular the drift is nonnegative and, for every eta>0,
  sum_{n<=N} [(mu g)*1](n) <<_eta N^eta
uniformly for all a,j<=N, after adjusting eta at intermediate steps.
For g'_j use 1-g'_j(p)<=2/(p+1). For g_a use 1/p except at p|a,
where the Euler product made by inserting (N/n)^r incurs the extra
prod_{p|a}(1-p^{-r})^{-1} <<_{r,s} a^s for each fixed s>0; choose
r,s small. These estimates require no hypothesis on prime gaps.

Divide by log n, legitimate since n>V. Sum (2) over the exact
branches above. The resulting deterministic drift W(B) on **all**
j with n>V has l1 norm O_eta(N^{delta+eta}): j<N^delta, a<N^delta,
the 1/a sum is harmonic and log(N/(a n)) is bounded by log 2.
Hence its Haar norm is O_eta(sqrt(h) N^{delta+eta}) by the atom
bound. For 0<delta<1/2 this drift can be removed even against the
full T on both sides, since the latter has norm O_eta(sqrt(Nh) N^eta)
from ReducedCofactor. Its cost per shift is
  O_eta(h N^{1/2+delta+eta}),                               (3)
a power saving for sufficiently small eta. One can always take
delta<1/2 in the original reduction. For arbitrary fixed delta<1
the bound (1) concerns only R, without an assertion that (3) saves.

Now define R exactly by taking the first convolution on the right
of (2) with j<=J0, d<=D0:
  R(B)=sum_{j d v=B, j<=J0,d<=D0, dv>V}
    { - sum_{a squarefree,(a,j)=1,N/2<a d v<=U}
       [mu(d) g_a(d)/a] [Lambda(v)g_a(v)-1] log(N/(a d v))/log(d v)
      + I rho(j) mu(d) g'_j(d) [Lambda(v)g'_j(v)-1]/log(d v) }.
The subtraction of 1 is here justified by (2) for the full family;
it is not an assertion that the original noncentered small-d branch
alone is small.

## 3. Reduction to compact weighted prime sequences
For a fixed j,d write k=j d. The d and j factors outside the windows
are bounded. Every queried B=i-offset is >2H since i>Y>=4H and
0<=offset<2h. Thus impose the additional cutoff B>2H and omit
dv>V for these fixed j,d once N is large enough that J0 V<2H.
The a branch lives on (l,e] with
  l=max(2H,floor(jN/(2a))), e=min(N,floor(jU/a));
the density branch uses l=2H, e=N. Ignore empty intervals.
In particular a<jN/(2H)=O_{J0}(lambda^2) for relevant terms.
For a genuine branch e is comparable to jN/a, constants allowed
to depend on J0: nonemptiness implies j/(2a)<1. The weights are
  w(B)=log(jN/(a B))/log(B/j)   or   w(B)=1/log(B/j).
On these intervals |w|<=C/lambda and the total variation is at
most C/lambda. For the genuine branch |w'(B)|<=C/(B lambda)
on the open interval; for the density it is O(1/(B lambda^2)).
Every upper jump at e<N has size O(N^{-1/4}/lambda), because
B=e is within 1 of jU/a and e>2H; hence log(jN/(a e)) is
O(N^{-1/4}+1/H). At e=N the upper jump does not contribute.

Write z(v)=1_{v prime} log v-1. Replacing Lambda(v)g(v)-1 by z(v)
on v<=e/k makes an l1 error O_{J0,D0}(sqrt(e)) before weighting:
higher prime powers contribute O(sqrt(e)) by Chebyshev's bound,
and at primes the cost is O(log^2(2e)+log(2a)) by summing
2 log p/p and the primes dividing a (no a term for the density).
After multiplying by w, the Haar norm of the error is at most
O(sqrt(e h)/lambda) by the atom bound. All such errors can be
summed because sum_a sqrt(e)/a <<_{J0} sqrt(N).
It remains to control
  1_{l<B<=e} w(B) f(B),  f(B)=1_{k|B} z(B/k).
Below, constants may depend on the two fixed cutoffs.

## 4. The endpoint pulses with the exact local horizon
For fixed k, horizon Z=2e and 1<=s<=Z, the prime variance input gives
  sum_{1<=i<=Z} |sum_{i-s<B<=i} f(B)|^2 << Z s lambda^2,    (4)
where f is zero at nonpositive integers. Indeed the quotient window
has endpoint floor(i/k), of multiplicity at most k, and length either
floor(s/k) or ceil(s/k). Use the prime variance at horizon Z, enlarged
to Z+1 if needed; length zero contributes nothing. This estimate
applies without any restriction s^2<=Z.
For each cut 0<=v<=e set
  gamma_v=h^{-1} sum_{r=1}^h sum_{v<B<=v+r} f(B),
  R_v(i)=1_{v<i<=v+h}-1_{v+h<i<=v+2h}.
Here e>2H>=2h guarantees v+h<=Z. Then
  ||H_h(f 1_{B>v}) - gamma_v R_v||_{l2(1..Z)}
        << sqrt(e h) lambda.                               (5)
To check this, first take the length-h box. On v<i<=v+h the error
is a length-h list minus its mean. Its squared norm equals 1/h
times the sum of pairwise squared differences over unordered pairs.
Grouping by spacing s and applying (4) gives O(e h lambda^2).
Above v+h the original variance bound applies and below the cut
the box vanishes. Taking the difference with the translate by h
proves (5). The RH prime number theorem also gives
  |gamma_v| << sqrt(v+h) lambda^2,                          (6)
by applying the usual O(sqrt(x) log^2(2x)) estimate for theta(x)-x
at both endpoints, with a bounded floor correction.

Express the compact weight exactly as sum_v c_v 1_{B>v} by its
successive jumps: c_l=w(l+1), c_e=-w(e), c_v=w(v+1)-w(v)
for l<v<e. The sum of |c_v| is O(1/lambda). By (5), after subtracting
sum_v c_v gamma_v R_v, the norm is O(sqrt(e h)). This assertion
extends to every i<=N: above 2e both the pulses and the original
compact sequence's Haar output vanish as e+2h<=2e. After summing
over all a with weights 1/a, j,d, and density terms, the remainder
has norm O(sqrt(Nh)). The pulses have total norm O(sqrt(Nh) lambda)
by (6) and the same sum of sqrt(e)/a. Thus every pairing involving
a remainder costs O(N h lambda).

## 5. Signed reflection controls all the remaining pulses
For clarity measure the size of each pulse by its absolute amplitude
divided by sqrt(N) lambda, including the external 1/a and all bounded
factors. The total mass is O(1) by (6). It suffices to show that the
mass of pairs whose starts v,v' can overlap under reflection i->M-i
is O(1/lambda), since the support intersection has size at most 2h.
Such a pair has N-6h<=v+v'<=N-2.

Upper jumps cost O(N^{-1/4} log(2 lambda)) in mass by section 3,
so they can be discarded, as can starts v=2H at cost
O(log(2 lambda)/lambda) by a crude sum; more sharply this latter
cost is O(1/lambda), since l=2H requires jN/(2a)<2H+1 and
e>2H requires jU/a>=2H+1. Thus the a's for this lower start lie
within a factor two of each other and sum 1/a=O(1), and (6) gives
sqrt((2H+h)/N)=O(1/lambda). The density lower start obeys the
same bound.

The other lower starts are floors of alpha N with
alpha=j/(2a)<1, j<=J0, a>=1. The set of all these alpha has
only one possible accumulation point, 0, and is bounded away from 1.
If alpha+alpha'=1 the two floors sum to at least N-1, contradicting
overlap. If the sum is not 1 there is a fixed positive separation
from 1: any sequence of distinct pairs converging to 1 would have
one summand tending to 0 and the other to 1. Hence lower-lower
pairings vanish for large N.

Finally the interior increments of either weight on any interval
[cN,N] for fixed c>0 have mass O_c(1/lambda^2) in a strip of
length 6h+2. Indeed only boundedly many a can be present there,
each increment is O_c(1/(N lambda)), (6) contributes at most a
factor O(lambda) in normalized units, and h/N=O(1/lambda^2).
For a lower start paired with an interior increment, the latter is
in such a macroscopic interval because all lower fractions have a
fixed gap to 1. For two interior increments at least one is >=N/3.
Fix the other start, use this strip estimate, and sum the total
mass O(1), counting both orientations. This proves the needed
overlap bound and (1).

This argument handles every true reduced numerator at fixed short
j and fixed short d, and cancels the deterministic convolution drift
before taking this branch. It has not bounded products involving
the remaining large j or d; an Estimate O(N^{1+eps}h) for the
complement is not sufficient to discard its cross with R.
