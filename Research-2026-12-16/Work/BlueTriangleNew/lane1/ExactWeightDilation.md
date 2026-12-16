# Exact-weight dilation constraint on a whole balanced forward packet

Paper theorem, unconditional. Let b be a fixed smooth function supported
inside (0,1), e(v)=exp(2 pi i v), and write
 S_m(X)=sum_{n>=1} (Lambda(n)-1) b(n/X) e(m n/X).
Below m is a real **cyclic** frequency and may have either sign.
Let K be large, delta>0 fixed, K^delta<=|m|<=V, R>=1,
  R V^2 <= K^(1-delta),       D=8 R V.
Take a fixed smooth chi on the nonnegative axis, equal to 1 through
1/2 and zero from 1. For every integer 1<=r<=R and every A>0,
  sum_{r|d} chi(d/D) S_m(K/d) = O_{A,b,chi,delta}(K^(-A)).                  (1)
The error is uniform. With V=|m| and R=1 one may equivalently take
chi(d/(8|m|)), equal to one through 4|m|; the constants in the cutoff
are not sharp. The lower restriction on |m| can be weakened by keeping
the rapid errors in |m| below.

## Proof

Put X=K/r, J=D/r>=8V and f(v)=b(v)e(mv). First use von Mangoldt,
not its centered version:
 sum_{j,n>=1} Lambda(n) f(jn/X)=sum_{k>=1} (log k) f(k/X).
The latter is O_B(X log(2K)(1+|m|)^(-B)+X^(1-B) log(2K)) for each
B>=2. Apply Poisson to b(v)log(Xv) at spacing 1/X; the zero harmonic
has oscillation m, and all other harmonics have distance >=|l|X/2
from m. Here |m|/X=o(1) uniformly.

We can insert chi(j/J) on the left for a negligible cost. For each n
in the removed part, write Y=X/n, so Y>=J/2>=4V whenever it is nonempty.
Apply Poisson in j with profile b(v)(1-chi(Yv/J)). Its derivatives
of every fixed order are uniformly bounded: cutoff derivatives occur
only when Y/J is in a fixed compact interval because b is supported
away from zero. Thus the removed j sum is
  O_B(Y (1+|m|)^(-B) + Y^(1-B)).
Sum against Lambda(n), using n<=X and Y>=4|m|, for a negligible
O_B(K log^2(2K) (1+|m|)^(-B)) after adjusting constants.
Finally, to subtract the unweighted input for each j<=J apply Poisson
in n with spacing j/X. Now X/j>=K/D>=K^delta V/8, so the same decay
holds, and the sum over j is negligible. Taking B sufficiently large
proves (1). This uses the genuine identity Lambda*1=log; unlike a
generic amplitude estimate, it is not stable under arbitrary small
reweightings of the primes.

## Two sides, and what the cancellation actually says

For any coefficients lambda_r, lambda_1=1, supported r<=R and polynomially
bounded in K, define a_d=chi(d/D) sum_{r|d} lambda_r. Equation (1) gives
  S_m(K) = -sum_{2<=d<=D} a_d S_m(K/d) + O_A(K^(-A)).                       (2)
For example lambda_r=mu(r) 1_{r|P} for any integer P<=R enforces
(d,P)=1. For a smooth radial band profile h supported on
K^delta<=|m|<=V with integral of its absolute value polynomially
bounded, put
  B(X,Y)=integral h(m) e(-m) S_m(X) S_m(Y) dm.
This includes sums of the odd additive bands after the cyclic change
m=angular frequency/(2 pi), with the signed 1/m weights retained.
The same fixed coefficients work across all such bands. Multiplying (2)
twice gives
  B(K,K) = sum_{d,e>=2} a_d a_e B(K/d,K/e) + O_A(K^(-A)).                  (3)
The positive sign and absence of conjugation matter. The error follows
from trivial polynomial bounds and arbitrary A. The common physical
cut in a summand is at d n+e n'=K, not n+n'=K unless d=e=1.
No absolute estimate of the right side is implicit in the identity.

## Separation from the small-weight countermodel

Take b real, nonzero, supported in (.4,.6), symmetric about 1/2, and the
same b and modes as PrimeSupportOddBarrier with 0<alpha<=1/5. Replace
Lambda(p) by Lambda(p)(1+u_phi(p)) as there, keeping all other inputs.
At dyadic m in [K^alpha/2,K^alpha] any d>=2 term of (1) with r=1
is unchanged: p<=.6K/d<.4K. The d=1 change is
  (K/2) exp(-i phi) a_m integral b(v)^2 dv + o(K a_m),
where a_m=(log m)sqrt(m/K). Indeed the equal negative frequency in
the cosine is the only constant contribution, and all others are
separated by at least m/2. Smooth Fourier decay proves the assertion
for the continuous integral. For actual primes, partial summation
using RH for theta(x)-x as in PrimeSupportOddBarrier (2), including
the extra modulation of frequency m, costs O(K^(3alpha/2) log^3 K)
which is o(K a_m). Thus this specific adverse direction violates (1)
quantitatively. This does not show that other coherent directions
satisfying all the dilation constraints are small.
