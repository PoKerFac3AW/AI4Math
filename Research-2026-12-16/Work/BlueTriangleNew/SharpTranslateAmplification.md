# Amplifying the entire short translate at the sharp endpoint

This paper proof continues SharpCenterKloosterman.md sections 1-3,
including its Fourier convention and exact prime boxes. It adapts the
amplification and complementary divisor idea of Bettin--Chandee,
https://arxiv.org/pdf/1502.00769, sections 2-4. Their theorem
does not itself assert the short-translate estimate below. We need
primality of the smaller variable, and a short translate
of controlled absolute location. No Lean verification of this argument is claimed.

## Statement

Write A=N^a <= B=N^b, H=N^h, P=AB/N=N^o(1) (positive or negative
subpower in the exponent convention), and assume a is bounded below
by a fixed positive constant. Assume a-h has fixed positive lower bound.
Then the sharp signed prime box S of SharpCenterKloosterman is
O(N^(1-c)) for some c>0 whenever
 (7/2) h + (b-a)/2 < a/4                                                   (1)
with fixed positive margin. In particular for a+b=1+o(1), a<=b,
writing t=b-a, this says 28h+5t<1 with a fixed margin.
Together with the large-sieve region h<=t up to logarithmic factors
this gives the uniform exponent h<1/33 with fixed power margin in
its overlap product range. All constants
may depend on the fixed margins. A logarithmic number of boxes
and shells is harmless.

## Reduction to one translated bilinear sum

Use equation (3) of SharpCenterKloosterman. Its D=0 estimate applies.
Fix arbitrarily small eta>0 depending on the margins; by Schwartz
decay we may take 0<|D|<=N^eta, |r-N|<=H N^eta with negligible tails:
the powers in the decay may depend on eta and P=N^o(1).
Apply reciprocity as in section 4. Expand only in p/A,q/B;
the smooth amplitude including e(rD/(pq)) has separated Fourier
coefficients bounded uniformly in r by
 C L^C (1+|j|+|k|)^(-4)
for frequency indices j,k by rapid decay at |D|/P. The coefficients
can thus be attached to the r sequence after dividing out the
displayed summable majorant. In particular no choice of a different
prime sequence for each r is required. Up to logarithms and the
factor N/(AB) it suffices to save a fixed power over AB in
 T=sum_{q,p: (p,q)=1} beta_q alpha_p sum_{r in I} v_r e(D r inv(q)/p),
where p,q are primes in [A,2A), [B,2B), respectively, I consists of
integers in [N-H N^eta,N+H N^eta], and all three sequences are
bounded by 1. Either sign of D is allowed. Write Y=1+2H N^eta.
The loss N^eta from summing D will be absorbed by choosing eta last.

## First Cauchy and amplification

Take Z=N^z with h+b-a<z<a with fixed margins; choose eta much smaller
than both margins. Use primes l in [Z,2Z) not dividing D or any r in I.
At most O((1+Y) log N) primes have been removed, leaving
U >> Z/log N by the prime number theorem. For q prime, all l are
units mod q. By Cauchy first over q and then over the q residue
classes of lp, we have
 |T|^2 << B^2 U^(-2) sum_{B<=q<2B, q integer} sum_{u mod q}
    |sum_{l,p: lp=u mod q, (lp,q)=1} alpha_p
            sum_r v_r e(D r inv(q)/p)|^2.                        (2)
Indeed summing over u for a prime q gives U times the original
inner sum. Only after class Cauchy do we extend q to all integers.

If l1=l2 then p1=p2 since |p1-p2|<A<=q. If p1=p2 the congruence forces l1=l2. The diagonal p1=p2 costs
 << U A [B Y + Y^2(B/A+sqrt(A) log N)].
For r1=r2 use the length B, and otherwise p does not divide
D(r1-r2), giving a Ramanujan sum per period and Weil completion
on the remainder. The constraint (q,l)=1 is handled by subtracting
multiples of l, with the same estimate since (l,p)=1.
In (2) normalized by (AB)^2 this contributes at most
 N^o(1) [ B Y/(A Z) + B Y^2/(A^2 Z) + Y^2/(Z sqrt A) ].                          (3)

## The unequal amplifiers

Suppose l1 != l2. Write x=p1, y=p2. Then x!=y. Put
 d q=l1 x-l2 y,  0<|d|<=X=4 Z A/B.
We take z=h+b-a+small fixed margin, so 2h+1.5z+a-b<a/4, and X=o(A).
Then (d,l1 l2 x y)=1. Conversely for our original primes x!=y
the divisibility and interval condition q=(l1 x-l2 y)/d in [B,2B)
force the unit conditions: each prime dividing l1 l2 x y divides
exactly one of l1 x and l2 y. Modulo 1 the phase divided by D is
 -d r1 inv(l2 y)/x - d r2 inv(l1 x)/y
 = d r1 inv(x)/(l2 y) - d r2 inv(l1) inv(x)/y - d r1/(l2 x y).
Here inverses are taken relative to the displayed denominator.
Thus the y-component is the inverse of x times the reduction of
 g=d (r1 l1-r2 l2)/(l1 l2) modulo y, and the only other modular
component has prime modulus l2. The real last term after multiplication
by D has bounded variation O(1+|D| N X/(Z A^2))=O(1+|D|/P)
over x in [A,2A), so partial summation costs O(N^(2 eta)).
Define a tuple by (l1,l2,d,r1,r2); there are O(Z^2 X Y^2) of them.

Apply Cauchy over pairs of primes x,y to remove alpha_x and alpha_y.
Extend x to all integers after this step, keeping y prime. In the
extended inner sum keep, per tuple, x coprime to y l1 l2, d coprime
to l1 l2, the congruence l1 x=l2 y mod |d| and the interval for q;
this agrees exactly at the original primes, setting x=y to zero.
For a pair of tuples the two congruences give one progression
modulo m=lcm(|d|,|d'|) or none. The two intervals intersect in
one interval. The phase difference in x is an inverse phase modulo
the product of y and at most two distinct primes l2,l2', besides
the bounded variation factors. Primes dividing m are fixed in the
progression and may be removed from the modulus. Unit conditions
at l1,l1' not yet included can be enforced by inclusion-exclusion
of their multiples, again changing the progression but never
introducing a factor y into its step since X< A.

If g != g', except for O(1) possible y dividing the nonzero
numerator of D(g-g') (polynomial size in N, y>=A), the y-component
is nonzero. Completing the progression gives a bound
 << N^(3 eta) sqrt(A) Z                                         (4)
per y, by CRT and Weil at each nonzero prime component. To be
precise, when a prime component l of the inverse phase vanishes,
remove l from the modulus and impose its unit restriction by
inclusion-exclusion instead; no square-root cancellation at a
zero component has been assumed. The remaining progression step
is invertible modulo the surviving modulus Q, which is squarefree
with A<=Q<=8 A Z^2. The length is O(A); normalized interval Fourier
l1 norm is O(log N), and each completed sum factors into at most
three prime Kloosterman sums. This proves (4), including the real
phase by partial summation. Exceptional y cost O(A) each trivially.

If g=g', its reduced denominator is exactly l1 l2 by the amplifier
exclusions and coprimality of d. Thus the unordered amplifier pair
is recovered, d divides its nonzero numerator and has N^o(1)
choices, and for each such choice the difference equation for
r1,r2 has at most one solution because Y<Z. The number of these
pairs is at most N^o(1) Z^2 X Y^2. Each contributes at most
 O(A^2/|d|) summed over y and x. Summing 1/|d| rather than taking
its maximum gives O(N^o(1) A^2 Z^2 Y^2) in total.

After the Cauchy square root and the outer factor O(A) for pairs x,y,
dividing by A^2 U^2 as prescribed by (2), we obtain
 << N^(3 eta+o(1)) [Y/Z + X Y^2 sqrt(Z) A^(-1/4)].                     (5)
Indeed the nonexceptional unequal pairs before the square root
cost at most O(N^(3 eta) (Z^2 X Y^2)^2 A^(3/2) Z). 


Combining (3) and (5) yields a power saving. Indeed choose
 z=h+b-a+tau
with tau fixed and sufficiently small depending on (1);
(1) implies h+b-a<a with fixed margin. Next take eta sufficiently
small compared to tau. The exponents before eta losses in (3)
are -tau, h-a-tau and h-(b-a)-a/2-tau, all negative. In (5)
they are h-z and 2h+1.5z+a-b-a/4, again strictly negative.
This leaves room for the at most O(N^eta) choices of D even
after the square root. The inequalities are uniform for all
whole prime boxes in the stated region, including unequal scales.

This establishes a saving over the fixed-r treatment without
assuming a shifted third-variable version of an external theorem.
It does not address the entire wedge at larger H.

