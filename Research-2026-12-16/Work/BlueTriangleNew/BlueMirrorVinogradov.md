# Quantitative reciprocal phases via a classical moment iteration

This is a self-contained quantitative replacement for section 2 of
BlueMirrorSubpower. Motivation for the Taylor-to-derivative-grid step:
D. R. Heath-Brown, A New k-th Derivative Estimate for Exponential
Sums via Vinogradov's Mean Value, section 2,
https://arxiv.org/pdf/1601.04493 . We prove the bounds used below
rather than assume uniformity in the degree of an epsilon-dependent
mean value theorem. All logarithms are natural.

Let L=ceil(log(2X)), l=log L. Suppose on any fixed-factor
dyadic range n~N one has
  exp(L^.91)<=N<=X^B,   exp(L^.91)<=Q=max(|a|/N,|beta|)<=X^B
with B fixed. Put k=ceil(log Q/log N)+3. For every subinterval,
the sum of exp(i(a/n+beta log n)) has modulus
   << N exp(-c min(log N,log Q)/(k^2 log(2k)))                  (1)
for some absolute c>0 (fixed dyadic enlargements allowed) and
all sufficiently large X depending only on B and the enlargement.
There is no monotonicity or diophantine condition on beta.

## 1. A classical moment bound with explicit degree overhead

For degree d>=2 let K=d(d+1)/2 and J_s(H) count equal sums of
like powers 1,...,d on two sides of s variables in [1,H].
For r<=20 d log(2d), s=r d, we have
  J_s(H) <= exp(O(d^9)) H^(2s-K+K(1-1/d)^(r-1)).                (2)
The constants implicit here are absolute. Start at r=1 with the
trivial estimate. For H<=exp(d^4) the trivial estimate loses
at most exp(O(d^6)), so the recurrence below may stop there.
At larger H choose 2d^3 distinct primes in
[H^(1/d),2 H^(1/d)], possible for all sufficiently large d by
the elementary Chebyshev lower bound for a doubled interval;
for the finitely many small d enlarge the absolute small-H
threshold as needed. Equivalently the prime number theorem at
a single absolute threshold suffices.

Write S=s+d and use the Fourier integral of the 2S-th power of
the modulus of the Weyl sum f over [1,H]. Solutions with an
integer equality in the first d positions of either side cost
at most 2 d^2 H J_{S-1}(H), since the two identical variables
supply one sum of modulus at most H. By Holder this is at most
2 d^2 H J_S(H)^(1-1/S). If these are at least half the solutions
then J_S<=(4 d^2 H)^S, sufficient for (2), since
K(1-(1-1/d)^r)<=Kr/d<=r d<=S.

Otherwise for every remaining tuple some chosen prime p avoids
all nonzero differences among the first d entries of EACH side:
each difference has at most d prime divisors in the indicated
range. Bound by summing the good congruence counts over p.
For fixed p put F equal to the sum of products of d Weyl terms
with their indices distinct modulo p. The integral in question is
 integral |F|^2 |f|^(2s).
Holder on the p residue classes of f bounds this by p^(2s-1)
times the sum of these integrals with f restricted to one class
xi. Translate all coordinates by -xi, preserving the system
by binomial expansion. For every choice of the first d indices
on the left (at most H^d), the first d on the right must have
the same translated power sums modulo p^j in degrees 1<=j<=d.
There are at most p^(d(d-1)/2) lifts of this vector to common
modulus p^d. Each lift has at most d! possible ordered tuples
modulo p^d: modulo p the first d power sums determine the roots
by Newton identities (p>d), and the derivative matrix is an
invertible Vandermonde times diag(1,...,d). Lifting one digit
at a time solves a unique linear system over the residue field.
Since p^d>=H, the same count holds for integer tuples.
The remaining s variables on each side, after division by p,
lie in a common interval of length at most ceil(H/p) and have
prescribed differences of power sums. Their count is at most
J_s(ceil(H/p)) by Fourier orthogonality and the triangle
inequality (translation of the interval only changes the
prescribed differences). Thus
 J_S(H) << d^3 d! max_p p^(2s+d(d-1)/2) H^d J_s(ceil(H/p)).
Substitute the induction bound with excess E_s=K(1-1/d)^(r-1);
the remaining p power is d^2-E_s, leaving exponent
2S-K+(1-1/d) E_s on H. Replacing p by at most 2 H^(1/d)
and the ceiling by 2H/p costs exp(O(s+d^2)) per stage.
After the stated number of stages the total overhead is within
exp(O(d^9)), including the small-H and equality cases. This proves (2).

## 2. Grid sampling and the reciprocal phase

Put f(x)=(a/x+beta log x)/(2 pi). As in BlueMirrorSubpower
split into a bounded number of intervals on which p=k or k+1
satisfies
 |f^(p)(x)| = exp(+-O(p log p)) Q/N^p
with constant sign. In fact the linear factor p a/x-beta or
(p+1) a/x-beta has modulus at least c Q/p. The partition
requires only the crossings of these two thresholds.
Let d=p-1 and
 H=floor(N Q^(-1/p) p^(-C0))
for a sufficiently large fixed absolute C0 (enlarge for any
fixed dyadic constants). Then H>>1, H/N<=Q^(-1/p),
and H^p sup |f^(p)|<=1. This follows from
3<=p-log_N Q<5, p<<_B L^.09. Restrict to n in the interval
for which [n,n+H] lies in it; shift by each of 1,...,H and
average, at endpoint cost O(H). If the interval is shorter
the trivial bound suffices. Taylor expansion to degree d,
then partial summation of the remainder, costs at most a
constant times
  H^(-1) max_{H'<=H} sum_n |sum_{h<=H'} e(sum_{j=1}^d alpha_j(n) h^j)|,
  alpha_j(n)=f^(j)(n)/j!,     e(t)=exp(2 pi i t).
Here the maximum may be taken OUTSIDE the n sum because
the remainder's derivative is bounded by 1/H throughout,
so one may sum the weighted prefix bounds at each common h
and then take a maximum. The constant Taylor term has modulus one.

Every box of side lengths H^(-j) in the coefficient torus
contains at most
                       K0=exp(O(p log p)) H
of these samples. Indeed the last coordinate is monotone and
its total variation is at most exp(O(p log p)) Q/N^(p-1)<<1
since p-log_N Q>=3. Its step is at least
exp(-O(p log p)) Q/N^p. Counting in that last interval alone
gives 1+exp(O(p log p)) H^(-d) N^p/Q, as required.
The weaker threshold p-log_N Q>=3 is intentional: there is
no modular wrap loss, and H grows fast enough for the moments.

For s=r d, r=ceil(12 d log(2d)), write P for the inner
polynomial in h at a fixed prefix. Then
 sum_n |P(alpha(n))|^(2s)
       <= exp(O(d log(2s))) K0 H^K J_s(H).                     (3)
To see this, reproduce |P|^(2s) by convolution on the torus with
the product of the kernels 2 Fejer_(2M_j)-Fejer_(M_j), where
Fejer_M has Fourier coefficients (1-|b|/M)_+ and M_j=2s H^j.
These reproduce all the frequencies in question and are bounded
in absolute value by C M_j/(1+M_j||t||)^2. For each translate
partition the torus into boxes of widths 1/M_j; at most K0
samples lie in each. Summing the product envelopes costs at
most K0 C^d product M_j. The integral of |P|^(2s) is J_s(H')
<=J_s(H). This proves (3) with all degree dependence displayed.

Now Holder and (2)-(3) bound the normalized exponential sum by
 O(H/N) + O( ( exp(O(p^9)) (H/N) H^E_s )^(1/(2s)) ).
In this choice of moments E_s<=1/(100p) for d>=3 (use
(1-1/d)^(r-1)<=exp(-(r-1)/d)). Also log(N/H)>=log Q/p.
When Q<N this fixed excess need not fit: here p=4 or 5 and
log Q/log N can approach zero. In this case INSTEAD use the
ordinary second derivative estimate on intervals where
|f''| is comparable to Q/N^2, and the third derivative estimate
on the rest as detailed below. When Q>=N the excess fits:
 E_s log H <= log Q/(100p), and log Q/p >= c log N.
Thus p^9=O_B(L^.81)=o(log N), proving (1) for Q>=N.

For Q<N split at the thresholds for derivatives 2,3 as above.
The second derivative test costs O(sqrt(Q)/N+1/sqrt(Q))
after normalization, and on the third derivative range use
one shift of length floor(N Q^(-1/2)). The mixed second
derivative on a shift h is comparable to Q h/N^3.
The normalized shifted sums average to
 O(Q^(.25)/N+Q^(-.25)), with endpoint shift term O(sqrt(Q)/N)
in the square of the original normalized bound. Both give (1).
This also explains why no varying-order uniformity for the small
Q case is needed.

## 3. Application to the mirror

In BlueMirrorSubpower replace H0 by exp(L/l^.30), the strip
width e0 by l^(-.97), and the final E by exp(L/l^.94).
All conclusions there remain true with these replacements.
Indeed the three-circle estimate now costs exp(O_B(L/l^.97))
since exp(-c l^.03) beats any fixed power of 1/l. The fixed
divisor losses exp(O_B(L/l)) still fit. In the small-step range
of section 3 there N>=H0^.4 and Q>=H0^.4 for large X,
so k<<_B l^.30 and (1) yields an exponential saving
       exp(-c_B L/(l^.90 log(2l))).
This dominates all arithmetic losses and E. The other cases
use trivial savings by fixed powers of H0, which also suffice.
The same three-line and low-edge arguments apply. This is an
asymptotic statement, not a practical numerical threshold.

Independently of that application, (1) applies at N,Q>=exp(c L^.94)
and N,Q<=X^B, giving a saving exp(-c_B' L^.82/log L) for each
fixed c>0. To use that last bound in a full mirror estimate one
must lower the separate zeta and arithmetic costs; a phase
estimate alone does not suffice.
