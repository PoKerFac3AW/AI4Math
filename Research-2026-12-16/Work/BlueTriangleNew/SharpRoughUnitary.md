# Short sieve on two free variables: a unitary local Euler bound

In SharpRoughBands consider .20<=h<=1/3-rho, with fixed rho>0.
Suppose two unrestricted variables after the rough restriction have
original lower exponents x_1,x_2 satisfying, for fixed small d>0,
 x_1+x_2 > 2a-h+8d,     x_i>d.
Write Y=N^gamma, gamma positive fixed and smaller than d.
On these two variables ONLY, replace the rough indicator by its
short Mobius term
   sum_{b|r, b|prod_{p<Y}p} mu(b) g(log_N b),
where g is fixed smooth compactly supported in (-1,d), equal to 1
near 0. We estimate THIS COMPONENT of the exact expansion (the
remainder is not estimated here). The other variables retain their
rough restriction. For example four variables near N^(1/4) fit the
size test when h>1/4+5d, outside the earlier three-way packing.
The nonprincipal cost per block is
                O(A sqrt(NH) L J).
No Dirichlet GRH or probabilistic prime assumption is made.

## 1. Two norms and lengths

Separate the frozen F by Mellin inversion as in SharpRoughBands,
with total cost O(J) and negligible tails for |t|>L^10. Use
s=1/2+it for the normalized polynomials. Include the one logarithm
divided by L in a smooth exponent mask if necessary, restoring L
just once. For the two chosen inputs write
 P_i(chi)=sum_{b|prod_{p<Y}p} mu(b) g(log_N b) chi(b) b^(-s)
              sum_{v>=1} f_i(log_N(bv)) chi(v) v^(-s),
where f_i is fixed smooth, with lower support bound x_i. All
remaining inputs form G(chi). Its length has exponent at most
1-x_1-x_2+o(1) <= 2h-8d+o(1)<2a by fixed margin, imposing
the redundant bound on their product before separating F.
The rough harmonic square mass is O(1), so the rough large sieve
gives integral |G|^2 dmu << A. It suffices by Cauchy to show
    integral |T P_1 P_2|^2 dmu << A H.                        (1)
Here T is the true signed translate of SharpTranslateFourth;
its frequency variable will be called j, not t.

Poisson on v for a nonprincipal character gives P_i, up to a unit
tau(chi)/sqrt(p) times p^(-it), as a sum over signs sigma of
 chi(sigma) sum_{b,k>=1} mu(b) 1_{b|prod_{q<Y}q} g(log_N b)
   chi(b) b^(-s) conj(chi(k)) k^(-conj(s))
   D_{sigma,t,i}(log_N(p b/k)),
where
 D(z)=integral_{y>0} y^(-s) f_i(z+log_N y) e(-sigma y) dy.
This follows by y=k v/p with k positive. The k=0 mode vanishes.
For k>N^(a+d-x_i+d/2) the integrals are negligible to arbitrary
order after summing all tails: y>=k N^(x_i-d)/p on support,
and repeated parts give O_B((1+|t|)^B (k N^(x_i-d)/p)^(1/2-B)).
Insert a fixed smooth mask in log_N k equal to 1 through exponent
a+d-x_i+d/2 and supported through a+2d-x_i (also through a fixed
lower neighborhood of zero). If the first endpoint is negative,
the entire variable is negligible. All masks can use translates of
fixed profiles. There is no dyadic partition cost.

## 2. An exact random multiplicative norm

Use independent unit circle variables Z_q indexed by primes, with
Z(n) completely multiplicative. Replace chi by Z in the expressions
after Poisson, omitting the outside unit. For both signs and
uniformly in p~A, the resulting P_i and its derivative in p/A have
bounded fourth norms, in fact every fixed even norm is O(1).

To see this, Fourier-invert f_i in D. Its transform is multiplied
by the oscillatory Mellin integral
    integral_0^infty y^(-1/2-iu) e(-sigma y) dy
for real u=t-2 pi frequency/log N. This factor is bounded absolutely
as a complex number, by the gamma integral and Stirling (equivalently
use |Gamma(1/2+iu)|^2=pi/cosh(pi u)). The inversion follows first
with damping exp(-epsilon y), whose multiplier remains uniformly
bounded, then by dominated convergence. Differentiate the p-power
in the resulting identity; this costs at most a constant times
1+|frequency|. Also Fourier-invert g and the k mask. All three
transforms decay faster than every fixed power of their frequencies.

In each mode the small-prime portion is a finite Euler product
   prod_{q<Y} (1-Z_q q^(-1/2-iu_1))
                /(1-conj(Z_q) q^(-1/2+iu_2)),
where |u_1-u_2|<=C V/log N for V one plus the sum of the absolute
Fourier frequencies. Crucially the common t cancels in this
difference. For fixed positive integer l the expectation of the
2l-th absolute power of one factor is at most
  1+C_l min(1,V log q/log N)/q.
Indeed expand numerator and reciprocal denominator to first order
in q^(-1/2). The angular average of the linear term vanishes;
the remaining O_l(1/q) and its phase derivative are uniform by
q^(-1/2)<=1/sqrt(2). At coincident phases the modulus is exactly 1.
Splitting at exp(log N/V), Mertens and the elementary weighted
prime bound sum (log q)/q << log x show that the full expectation
is at most (2+V)^C_l. This also covers V>log N.

In this manipulation restrict the part of k supported on primes
>=Y to <=N^2 before Fourier inversion, redundant on the mask.
The small-prime geometric series are then absolutely convergent for
fixed N. The large-prime component has bounded 2l-th norm by bounded
rough factorizations and sum_{n<=N^2, n rough} 1/n=O_gamma(1).
Independence, Minkowski and rapid Fourier decay give the asserted
norm bounds. In particular the squared norm of the product of the
two dual inputs and the derivative of that product are O(1).

## 3. Recover the actual prime average

By the Poisson formula of SharpTranslateFourth, T/sqrt(H) is up to
a unit a sum over signed j with |j|~K=A/H, amplitude O(K^(-1/2))
with bounded normalized derivatives, times chi(j)e(plus or minus
N j/p). Separate the finitely many signs of both dual inputs by
Cauchy. Extend the character square to all characters on its dual
side before taking orthogonality. For each fixed sign choice the
two index triples contributing to a coincidence obey
    j b_1 b_2 k_1' k_2' = j' b_1' b_2' k_1 k_2.                (2)
This is an INTEGER identity: the absolute values on both sides are
at most a constant times
    N^(a-h+2d+2a+4d-x_1-x_2) < N^(a-2d).
In particular all index factors are units. For j=j' the remaining
orthogonality is precisely the random multiplicative squared norm
of section 2 and costs O(1) per p after summing j.

For j unequal to j', use the prime estimate (2) of
SharpTranslateFourth on N(j-j')/p with partial summation.
Indeed N/A>=A and N K/A=N/H=A^(2+o(1)), so its derivative range
is respected. The positive majorant of all coefficients of (2),
including first normalized p derivatives, costs only L^O(1):
for each of the two sides group the five factors by their absolute
product n. Their total absolute weight is <=C tau_5(n)/sqrt(n)
since j is comparable to K and D and its derivative are bounded.
Summing tau_5(n)^2/n through N^2 proves the claim. Thus the
nonconstant prime phases contribute o(A), proving (1).

This is a paper argument for a genuine short-sieve term. It cannot
replace the original rough restriction until the complementary
sieve terms have also been controlled.

