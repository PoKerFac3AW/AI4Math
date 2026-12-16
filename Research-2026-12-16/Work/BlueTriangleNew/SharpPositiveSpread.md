# The five-slot transition: positive free side across all spread scales

A partial paper estimate, used with VaughanJointSieve, SharpThreeBin,
VaughanThinEnergy and SharpFourEdge. No additional zero assumption.
Let A be the prime scale, L=log A, J=log(2L).
Use the nonprincipal calculation, after inserting the joint sieve
and fixing its correction vector m, before taking any absolute value
over the little squarefree divisors in the slots. Let r_i be the
remaining variables in the five exceptional free slots (so the
original inputs were m_i r_i), and write l(r)=log_A r.
Each direct slot has the divisor weight
       sum_{d|r} mu(d) d^(it/log N) theta(log_N d)
and a smooth profile in l(r); all other factors and the common
Mellin twist are as in that note. A normalized log is harmless.
Assume the five r_i exponents lie in [.49,.51], and the spectator
slots have total exponent <=.22. These conditions include the
exceptional blocks if the fixed sieve and bin widths are small
enough and epsilon in SharpThreeBin is small. Fixed smooth
additional cutoffs in this neighborhood are allowed.

## 1. Exact scope

Use a smooth dyadic partition of the spread max l(r_i)-min l(r_i)
away from zero, at scales
     C_0 J/L <= delta <= .025.
For precision one can use the Euclidean norm of all ten differences
instead, adjusting the following fixed constants, with no derivatives
of a maximum needed. At one scale cover the five-dimensional annulus
by smooth boxes of side <delta/100 with bounded overlap. Use scales
where the spread is between delta and 3 delta, which is possible
with a smooth partition by the maximum replaced by a sufficiently
high fixed even norm. For each box pick indices i,b so that
 l(r_i)>=z+.9 delta,   l(r_b)<=z+.02 delta,
and all exponents lie between z-.02 delta and z+3.1 delta.
There are O(1/delta) boxes per scale: choose a common center
and then boundedly many relative positions. Separating each smooth
partition weight costs bounded l1 after rescaling a box; retain
independent smooth support masks enlarged by <delta/100. Thus bound
z+.03 delta suffices for b. Other physical support restrictions
on the spectator product can be imposed before separating F.

Write r_i=d u. Insert a smooth positive-side mask in the FREE u
which vanishes at l(u)<=z+.35 delta and equals one at
l(u)>=z+.45 delta. The entire contribution of this mask summed
over the boxes and scales above fits
                 O(A sqrt(NH) L J)
with the same fourth-moment transition convention as VaughanJointSieve.
In particular there is no extra cost proportional to the number of
scales. The complement has genuine restriction l(u)<=z+.45 delta
and hence l(d)>=.44 delta (up to choosing slightly smaller constants
in the support enlargements). This last restriction is a lower
bound, not an assertion that d is rough. The complement and the
unresolved narrower spread are not claimed here.

## 2. Peeling a short Mobius factor

On the positive side l(d)<=4 delta. Put beta=delta/100 and
M_beta(n)=mu(n) g(l(n)/beta), g smooth, one through 1 and
zero beyond 2; Z_beta=M_beta*1 and epsilon is the convolution unit.
Exactly for l(d)<=4 delta,
      mu(d)=(M_beta*Q)(d),
      Q=sum_{j=0}^{400} (epsilon-Z_beta)^{*j}.
This follows since Z_beta=epsilon through A^beta. Retain
l(q)<=4 delta for the index q of Q. In particular d=q v, v<=A^(2 beta).
For every fixed C the Q coefficients satisfy
 sum_{q<=A^(4 delta)} tau(q)^C |Q(q)|^2/q <<_C 1,                 (1)
The same proof allows an additional 1.1^Omega(q) since higher
powers remain summable. It gives the same bound multiplied by O_C(1/(J delta)^2) if a prime
<=A^(g0/J) divides q, g0 fixed, delta>=1/J.
To check this expand g by Fourier inversion retaining the prime
cutoff as in VaughanThinEnergy section 3. At each prime through
A^beta there is at least one small-angle factor
min(2,V l(p)/beta) if that prime appears, and higher powers cost
a fixed divisor weight. Above it the prime harmonic mass up to
A^(4 delta) is O(1). The marked-prime argument uses
sum_{p<=A^(g0/J)} l(p)^2/p << 1/J^2; when g0/J>beta
the constant may absorb the bounded J delta. The fixed number
of Fourier transforms absorbs any polynomial in V. The j=0 term
is just epsilon. These facts do not require an estimate uniform
in a growing number of convolution factors.

Fourier-separate the smooth theta weight on d and the r_i profile.
For the latter use the scaled variable (l(r_i)-z)/delta. For each
mode retain a compact cutoff on l(u) between z+.34 delta and
z+3.3 delta, with the positive-side mask, which is redundant on
the original support. The Q sum is a separate polynomial, with
at most unit twists. Its upper length and (1) remain valid.

## 3. Dual transformation and three buckets

Apply VaughanJointSieve section 2 to u alone, conjugate the whole
dual polynomial inside its modulus, and pair it with the v sum.
In addition to the ordinary Mellin frequencies one now has log
twists of size O(V/(delta L)). The scaled profile Fourier transforms
are uniformly Schwartz. The following order of operations avoids
a power loss in the high-frequency Poisson tail.

First fix q,v and perform Poisson on the ORIGINAL u profile,
retaining its dependence on qv. Uniformly the high-frequency tail
beyond l(k)=1-z-.30 delta decays faster than every fixed power of N:
use the Gevrey-2 cutoffs of SharpRoughBands and
delta L>=C_0 J, so k u/p exceeds L^C with C arbitrarily large
by increasing C_0, and the common Mellin variable is restricted to
a fixed power of L using the same Gevrey bounds for F. The original
u profile has bounded scaled logarithmic derivatives per order
up to the usual Gevrey factors and fixed log powers. At the low
end l(k)<1-z-3.5 delta use the Taylor expansion and ordinary
large-sieve estimate of VaughanThinEnergy section 3, with arbitrary
log saving by increasing C_0. Its separated scalar bounds are
uniform in q,v: one may Fourier-separate the physical r_i profile
before the Taylor expansion, since that argument uses no profile
derivatives and no high-frequency tail estimate. This produces
the original Q and v polynomials times the Taylor factors, which
in the u integral depend only on u,k,p. The k-polynomial has
the same upper length and at most crude divisor-square log loss.
Take a redundant smooth k cutoff on the intermediate range,
with slightly enlarged interval
         1-z-3.6 delta <= l(k) <= 1-z-.29 delta.
Only now Fourier-separate the physical weights in q,v,u.
The gamma multiplier of the u profile is bounded uniformly for
every real mode, so all Fourier transforms can be integrated
without a further frequency truncation. The short v times k
polynomial D has upper exponent 1-z-.27 delta, interval width
O(delta), and the weak majorant of VaughanThinEnergy with
strength comparable to delta. This follows by retaining the
prime restriction on v before expanding g and the k mask.
As in that note each small-angle cost is polynomial in the
scaled Fourier frequencies.

Write B for the direct b slot, G for the other three strong
narrow slots times all spectators. Use Holder with the three
buckets
                   D^2 B^2,    Q G,    Q G,
each to exponent 1/2 and with the fourth norm of the true T.
The first length exponent is <=2-.48 delta. Its squared mass
is O(delta) by VaughanThinEnergy (2) with r=2,s=2.
Each Q G has fixed length margin below 2:
      4 delta+3(.51)+.22 < 2.
Its squared mass is O(delta^3): the three strong narrow rows
give delta each, and the small Q slot requires no narrow-row
saving, by (1). Equivalently use Cauchy over factorizations,
the uniform fixed-divisor-weight version of (1), and the
three direct local bounds of SharpFourEdge (2).
All bounds leave room for fixed polynomial factors in the
Fourier variables.

## 4. Sieve constants and summation

Use the probability-scale measure dmu/A. For the hot bucket the
arbitrary-input sieve constant for squared norms is O(J/delta)
by SharpFourEdge (4). For delta>=J^(-20), the improved bound
on Omega(n)<=.01 J is O(1/delta) by SharpSparsePrimeSieve (S).
Here Omega counts prime factors with multiplicity.
For clarity, O(1) pieces of exponent width c_1 delta suffice
because the hot bucket has width O(delta). On the excluded part
the squared mass is O(exp(-cJ) delta^(-C)) for an absolute c>0 by an
additional 1.1^Omega weight: all weak variables cost at most polynomial in
1/delta by their Euler upper bounds, and all strong variables
cost constants. This error is negligible for delta>=J^(-20).
For delta<J^(-20) use the arbitrary-input estimate.

Both cold buckets have squared norm O(delta^3) uniformly. Indeed
their squared masses with one additional 1.1^Omega-weight are O(delta^3)
by Cauchy over factorizations and (1), retaining all three narrow
strong savings. Higher powers remain summable since 1.1<2.
Thus Omega(n)>.01 J has negligible cost even after
the arbitrary-input O(J) operator loss, and the remaining part
uses the fixed-margin sparse sieve with O(1) cost. This
last application only needs the fixed-margin version.

After Holder the relative cost per box is therefore
 O(delta^(3/2) (1 + J^(1/4) 1_{delta<J^(-20)})).
Summing the O(1/delta) centers and then the dyadic scales gives
O(1). Restoring the Mellin factor, the one logarithm and the
normalization proves the estimate of section 1. This is not a bound for the remaining low free side.


The only height input is the fourth moment in SharpTranslateFourth and its low-H transition convention in VaughanJointSieve. In particular h arbitrarily close to 1/4 is allowed even if h/a slightly exceeds 2/3, provided the displayed slot and spectator bounds hold; there is no use of a sixth moment here.
