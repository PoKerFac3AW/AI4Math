# A real artificial peak created by a hard uncentered endpoint

This diagnoses one obstruction in a specific Vaughan decomposition.
It is NOT a lower bound for the Goldbach triangle, for a signed
correlation, or for any spectral peak of the original f=Lambda-1.

Keep the parameters of VaughanCenteredHard, one fixed s, U1=exp(s),
V=H exp(J)/U1, V'=V exp(tau), -1<=tau<=0. Assume
 V>=M^2, J0<=J<=L^(1/3),
where J0 is sufficiently large. Let I_h be the first term at the plain
hard cutoff Lambda(r) 1_{r<=V'}, I_c at the centered hard choice
 (Lambda(r)-1)1_{r<=V'} + w(r/V').
For a nonzero smooth interior profile b put
                  P=K V J/(M^2 L^2).
Then the following estimate is unconditional and uniform in tau:
                         E(I_h-I_c) asymp P.                            (1)
If V>=M^2 K^epsilon0 for a fixed epsilon0>0 then under RH
 E(I_h) asymp P for all but a power-saving measure of tau in [-1,0].
The individual constants in the latter assertion do not depend on tau.
Thus energy control for the centered endpoint cannot simply be
reported as the same control for its uncentered version.

## 1. Exact edge profile and quadrature

The difference up to a global sign is the transform
 sum_y z(y) sum_r [1_{r<=V'}-w(r/V')] b(yr/K) e(myr/K).
Replace the inner sum by its integral, at pointwise cost O(K^epsilon K/V)
as in VaughanCenteredHard. Its squared error is o(P) since
 (K/V)^2/K=K/V^2<=M^(-xi),  P/K>=J/L^2.
Put Z=K/V'=M U1 exp(-J-tau). After changing x=yr/K the integral is
 K sum_y z(y)/y integral [1_{x<=y/Z}-w(xZ/y)] b(x)e(mx) dx.
Only y comparable to Z occur. Integrate by parts twice on the two
smooth pieces. The jump gives
  K/(2 pi i m) sum_y z(y)/y b(y/Z) e(my/Z).
The remainder costs O(K^(1+epsilon)/M^2) pointwise by bounded
variation and the divisor bound, whose square divided by P is
 O(K^(2 epsilon) L^2 K/(V M^2))=o(1)
because K/(V M^2)=U1 exp(-J)/M<=M^(-xi).

## 2. Resolved aliases of the jump

Let B(x)=b(x)/x extended smoothly by zero. Expand z=lambda*1,
apply Poisson and group equal reduced fractions:
 sum_y z(y)/y b(y/Z)e(my/Z)
   = sum_{l<=U1} F_l sum_{(a,l)=1} Bhat(Za/l-m).
Centers have spacing at least Z/U1^2>=M^xi exp(-J), a fixed
positive power of K. The coefficient for the zero fraction follows
the usual convention (0,1)=1. Off-shell centers with absolute value
outside [M/2,3M] are negligible by rapid decay.

For an upper bound only l>=Z/(3M) can occur in that interval;
there are O(l M/Z) admissible numerators. The Gram estimate from
VaughanPhysicalEnergy, now with prefactor K/m, bounds the squared
normalized energy by
  O(K^2/(M^2 Z) sum_{l>=Z/(3M)} l |F_l|^2) << K V J/(M^2 L^2).
Indeed |F_l|<<1/(phi(l)L), and there are O(1+J) doubled blocks.

For the lower bound use the good l of VaughanVisibleLower section 1
in [U1 exp(-J/3),U1 exp(-J/6)], with total reciprocal mass >>J,
|F_l|>>1/(l L), and small sum of reciprocals of prime divisors.
That proof concerns only U0,U1,J and applies here since J<=log(U1/U0)
for large K. Each such l has >>l M/Z coprime integers in
[5l M/(4Z),7l M/(4Z)] by the same deletion argument: l M/Z
is at least exp(2J/3-1). The separated peaks have positive L2
mass on fixed-radius neighborhoods in the shell; other centers
contribute a rapidly small error. This gives the matching lower
bound in (1), including after the preceding error estimates.

## 3. Effect on the first term

As proved in VaughanCenteredHard and (2) in VaughanShiftedHard
for the nonpole part, average_tau E(I_c)<<K(1+J)^2 for each fixed s.
For V>=M^2 K^epsilon0 this is smaller than P by a fixed power.
Apply Markov with a sufficiently small constant multiple of P and
the reverse triangle inequality. This proves the assertion for I_h.
Both Vaughan decompositions are exact on the physical support,
so the large jump has an opposite correction in the tail.
No analytic estimate in this note has been verified in Lean.
