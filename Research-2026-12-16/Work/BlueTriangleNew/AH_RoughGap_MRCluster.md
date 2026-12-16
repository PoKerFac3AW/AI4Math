# What ordinary short-window estimates miss in the two-denominator cross

This is a counterexample to a *method*, not a counterexample to the
arithmetic statement. It preserves a bounded numerator coefficient
independent of the particular denominator, coprimality, the 1/L prefactor
on each arm, the moving kernel and the height window, and disjoint
denominator bands in MicroCross. It does NOT preserve multiplicativity
or actual prime support.

## Scale check for averaged Chowla

In the actual mixed mean write x=p₁D₁, y=p₂D₂. With x/N₁≈R,
the relevant y-window has centre xN₂/N₁ and length ≍RN₂/T.
Here R is allowed across T^{1±δ}, not just R=T. Stepping x by one
moves the centre by ≤1; a unit cell is visited O(N₁/N₂) times, so a
mean over bad cells can indeed be transferred. However even at R≈T
there are ≍TN₁N₂ pairs per fixed denominator pair against size
1/(L² TN₁N₂) apart from arithmetic weights. The number of denominator
pairs is polynomial in T. The direct bound of Matomäki–Radziwiłł–Tao,
An averaged form of Chowla's conjecture, Thm 1.6 (arXiv:1503.05121v3,
https://arxiv.org/pdf/1503.05121), has an affine-coefficient loss and
logarithmic terms; it cannot pay this by absolute summation. The simpler
moving-window route avoids that affine loss, but its isolated short means
still do not establish incoherence between different denominators.

## A coherent example with much smaller short means

Take A₁=floor(T^.010), A₂=floor(T^.00125), L=log T,
H_i=floor(A_i/L^{b_i}) with b₁=4,b₂=2, and J_i the H_i consecutive
integers starting at A_i. Use smooth V supported inside (1,2), one on
a neighbourhood of supp w. For each arm put e(z)=exp(2πiz),

   c_i(n)= L/H_i Σ_{m∈J_i} e(n/m),     a_i(n)=c_i(n) 1_{|c_i(n)|≤1},
   Z_i(t)= L^−1 Σ_{N∈J_i,(n,N)=1} a_i(n) V(n/(TN))
                D_δ(u_n−u_N−1) (n/N)^(-it)/√(nN).                 (1)

Here n ranges over positive integers. For every fixed δ>0, as T→∞,

   E_w |Z_i|² ≪ 1,                  E_w Z₁ conjugate(Z₂) → 1/ζ(2)².   (2)

All mixed hits are unequal since n/N is reduced and the denominator
bands are disjoint. Nevertheless the coefficients satisfy, X=TA_i,
for all 1≤K≤X, all N,α, and integers z averaged on [X,4X],

   average_z | K^−1 Σ_{z<n≤z+K,(n,N)=1} a_i(n)e(αn) |²
                           ≪ L²/H_i.                              (3)

The same bound holds without coprimality or if the phase depends on
the starting point. This is stronger than a logarithmic short-mean
saving at the relevant window lengths. Indeed Cauchy reduces (3) to
the second moment of c_i over [X,5X], which is O(L²/H_i) by summing
the diagonal and using spacing ≫1/A_i² for distinct 1/m.

## Clipping, Poisson, and the two levels of coincidence

Suppress i temporarily. On [X,5X] the mean of |c|⁶ is ≤ A^{−3+o(1)}.
For the exponential expansion the nonzero frequencies modulo one have
distance ≫A^−6 from zero and contribute O(L⁶ A⁶/X). For zero frequency
the two triples have equal reciprocal sums. At any prime dividing the
six denominators the largest valuation must occur at least twice, by
multiplying through by their least common multiple. The product of the
six denominators is therefore powerful (all nonzero exponents ≥2).
There are O(A³) powerful integers up to (2A)⁶, by the representation
a²b³ with b squarefree, and each has A^{o(1)} ordered factorizations.
This proves the stated sixth moment. Thus the mean square of a−c is at
most A^{−3+o(1)}. For each N the ordinary mean value estimate for a
Dirichlet polynomial of length O(TA) on a T-window loses O(A) in
squared norm. The 1/√N factor cancels that loss. Even triangle over
the H denominators costs ≤A^{−1/2+o(1)} in norm for the change in Z.
The same argument uses [X,5X] since V is supported in (1,2).

Now insert c in (1) and expand 1_{(n,N)=1}=Σ_{j|N,j|n} μ(j).
Poisson in n gives integrals with phase
2π(1/m−k/j)n−t log n, multiplier 1/j, k∈ℤ. Write τ=t/(2πT).
On n=TNv, v∈supp V, stationarity requires

      N/m−kN/j=τ/v.

The right side lies in a fixed compact subinterval of (1/2,2), while
N/m=1+o(1), and N/j is a positive integer. Thus only k=0 remains.
Repeated integration by parts gives arbitrary power decay, summable
also over k, since the derivative in v for k≠0 is ≫T(1+|k|).
The k=0 stationary point is v=τm/N; there V=1. The leading stationary
factor from n^−1/2 dn is √m: the second derivative at n=t m/(2π)
equals t/n². Including N^{it} and summing j leaves

 Z_i(t)= Ψ(t) Σ_{m,N∈J_i} [φ(N)/(H_i N)] √(m/N)
           D₀(log(τm/N)/(δL)) (m/N)^(-it) + o_{L²}(1),             (4)
 Ψ(t)=exp(i(t−t log(t/(2π))+π/4)).

The smooth fixed-δ stationary expansion has O_δ(T^−1) relative-scale
error per pair before summation, harmless even with the divisor count
and H_i. All multipliers of m/N have uniformly bounded scaled derivatives
on the chosen height window.

For the mixed or individual square in (4), only equal reduced ratios
m/N survive, since distinct ones have log spacing ≫1/A₁². This is a
*different* coincidence after Poisson, not an exact hit in (1).
At ratio 1 the coefficient tends uniformly to 1/ζ(2), by
Σ_{n≤x} φ(n)/n=x/ζ(2)+O(log(2x)). For a reduced ratio r/s≠1 the
coefficient is O(1/s+1/H_i) by counting N multiples of s. With
w_i=H_i/A_i, at fixed s≤2A_i at most O(sw_i) numerators r≠s occur,
since |r−s|≪sw_i and the centre s is integral. Hence the contribution
in the individual square away from 1 is

     ≪ Σ_{s≤2A_i} sw_i (1/s+1/H_i)^2.

This crude bound alone loses 1/w_i in its last term. Instead for
s>H_i use the pointwise coefficient bound O(1/H_i) and the actual
total count ≤H_i² of represented ratios, giving O(1); for s≤H_i
the displayed sum is O(w_i log A_i)=o(1). For the mixed mean s≤2A₂
is always <H₁, and common numerators number O(sw₁). Their contribution
away from 1 is therefore

     ≪ Σ_{s≤2A₂} sw₁ s^−1(1/s+1/H₂) ≪ w₁ log A₂ + w₁/w₂ = o(1).

This proves (2). In particular, even after jointly summing over actual
denominators, a small ordinary short-window mean on each arm and the
absence of exact hits do not preclude a common phase. Any successful use
of multiplicative Fourier interpolation must exploit its interaction with
the moving reciprocal frequencies, not merely deduce (3)-type estimates.

