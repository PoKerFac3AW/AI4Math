# An RH upper bound for the twisted second moment in the actual gcd norm

Paper proof for independent review. Fixed 0<δ<1. Let T be
sufficiently large depending on δ, s=1/2+it, and let
       C(s)=sum_{n<=T^(1-δ)} c_n n^(-s)
have arbitrary complex coefficients. Define
       F_v(C)=sum_{v|n} c_n/n,
       ||C||_G²=sum_v φ(v)|F_v(C)|².
Under RH the claim is
       int_T^(2T) |ζ(s) C(s)|² dt
                <<_δ T log T ||C||_G².                           (1)
This is an upper bound, not an asymptotic with a power error.
In particular G is NOT the unweighted coefficient norm. The
constant is not uniform as δ tends to zero. The method uses
the multiscale principle of A. Harper, arXiv:1305.4618,
https://arxiv.org/pdf/1305.4618, but retains the signed
coefficients of C in a blockwise Hilbert space comparison.

## 1. The exact reference measure and a degree estimate

For every prime p<=T give Z_p independent Haar measure on the
unit circle; Z_n denotes the completely multiplicative extension
on these primes. Under the substitution n^(-s) -> Z_n/sqrt(n)
denote the resulting polynomial by the same letter. Set
  E=prod_{p<=T} (1-Z_p/sqrt(p))^(-1),
  dν=|E|² dH / D,        D=prod_{p<=T} (1-1/p)^(-1) << log T,
where dH is Haar probability. This is a PRODUCT probability.
For every polynomial using these primes, of any length,
  int |C|² dν = sum_{m,n} c_m conj(c_n) gcd(m,n)/(m n)
               = ||C||_G².                                      (2)
Indeed the local expectation of Z_p^j is p^(-|j|/2), and
gcd(m,n)=sum_{v|m,n} φ(v). There is only one Euler density D.
No comparison between the t integral and this measure has been
made at this step.

Use dyadic r=1,2,4,... and prime blocks
       B_r={p:T^(1/(2r))<p<=T^(1/r)}.
Only finitely many are nonempty. Each has sum 1/p<=C0, uniformly
by Mertens (use a constant if its upper endpoint is <=4). The
total degree in block r of each monomial of the original C is
<=2r. This is the sum of its exponents on primes in that block,
NOT the global number of prime factors.

For any polynomial B of degree <=N in that block, multiplication
by P=sum_{p in B_r} a_p Z_p/sqrt(p), |a_p|<=A, satisfies
                  ||P B||_G <= C1 A sqrt(N+1) ||B||_G.            (3)
In coordinates F_v the new value is
   sum_{p not dividing v} (a_p/p) F_v(B)
      + sum_{p|v} (a_p/p) F_(v/p)(B)
with both sums restricted to the block. The first multiplier
is bounded by C0 A. In the second sum at most N+1 primes
can contribute since F_(v/p) vanishes if v/p has block degree
>N. Cauchy and φ(p w)<=p φ(w) give a squared cost at most
    (N+1) A² sum_w φ(w)|F_w|² sum_{p in B_r} 1/p.
This proves (3). A polynomial Q supported on the prime squares
with coefficients bounded by A multiplying Z_p²/p has operator
norm <=C0 A by the pointwise bound. Both P+Q and products of
such operators preserve all other block degrees.

These bounds hold also just in the block with other coordinates
frozen: use (2) on its prime alphabet alone. Hence estimates
proved on inputs of degree <=2r in one block multiply across
different blocks by Fubini. This avoids ever imposing a false
global degree bound after taking a long exponential series.

## 2. Local exponential comparison

Write E_r for the block Euler factor. In its logarithm the
degree-one and degree-two terms are
      L_r=sum_{p in B_r} (Z_p/sqrt(p)+Z_p²/(2p)).
All higher terms have sup norm at most
       e_r=C2 sum_{p in B_r} p^(-3/2),    sum_r e_r=O(1).
For an operator U of the form P+Q above with coefficients
bounded by A, repeated use of (3) gives on input degree <=2r
       ||U^k B||_G <= (C3 A sqrt(r+k))^k ||B||_G.                 (4)
The same holds for a product of k such operators with the
corresponding coefficient bounds multiplied. Norms here are
in the single block. In particular for 0<=A<=3,
       ||exp(U) B||_G <= exp(C4 A sqrt(r)) ||B||_G.               (5)
Indeed sum (4) divided by k!. For k<=r use sqrt(2r);
for k>r the sum is bounded by
sum_{k>=1}(C5 A/sqrt(k))^k=O(A) on 0<=A<=3, with a possibly
large absolute constant. The same argument works starting at
degree <=C r for fixed C.

For a dyadic cutoff R define x=T^(1/R), and put
 f_R(n)=exp(-R log_T n) max(0,1-R log_T n).
For r>=R set
   U_(r,R)=sum_{p in B_r} [ f_R(p) Z_p/sqrt(p)
                                  + f_R(p²) Z_p²/(2p) ].
The coefficients in U_(r,R)-L_r are O(R/r), by the elementary
Lipschitz bound for the weight. For r<R no primes enter.
Put n_r=ceil(20 r^(3/4)), P_n(z)=sum_{k=0}^n z^k/k!.
The following are single-block bounds on inputs of degree <=2r:
   ||E_r^(-1) B||_G <= exp(e_r+C6 sqrt(r)) ||B||_G,               (6)
   ||E_r^(-1) P_(n_r)(U_(r,R)) B||_G
       <= exp(e_r+C6 R/sqrt(r)+exp(-c r^(3/4) log r)) ||B||_G    (7)
for r>=R sufficiently large. For (6) use (5) on -L_r.
For (7) first replace the Taylor polynomial by the full exponential
and use (5) on U_(r,R)-L_r, paying exp(e_r) for higher terms.
The discarded portion after multiplication by exp(-L_r) has
operator norm at most
   sum_{j+k>n_r} (C7 sqrt(r+j+k))^(j+k)/(j! k!)
        <= exp(-c r^(3/4) log r).
Here use (4) on the product of j factors -L_r and k factors U;
the binomial sum at l=j+k contributes 2^l/l!, and for l>n_r
we have sqrt(r+l)/l << r^(-1/4). This truncation estimate
does not assume that C has nonnegative coefficients.

Let D_R be the product of P_(n_r)(U_(r,R)) over nonempty
blocks r>=R. Equations (2), (6), (7) give
  int |C D_R|² dH
     = D int |C E^(-1) D_R|² dν
     << (log T) exp(C8 sqrt(R)) ||C||_G².                        (8)
Use sum_{r<R} sqrt(r)<<sqrt R and
sum_{r>=R} R/sqrt r<<sqrt R for dyadic r.
If r0<R is a single exceptional block and U is any P+Q on it
with coefficients <=1, inserting U^k in the left product for
0<=k<=r0 gives the additional squared factor
              (C9 sqrt(r0))^(2k)                                 (9)
with a possible increase in C8. Indeed apply (4) first on r0,
then use (6) on degree <=4r0. The result can be applied to
the entire t axis only AFTER the length check below.

## 3. Actual t transfer and the bad-block decomposition

Use Soundararajan, 'Moments of the Riemann zeta function',
https://arxiv.org/pdf/math/0612106, main Proposition p.3
with λ=1. Under RH for 2<=x=T^(1/R)<=T it gives
    log |ζ(s)| <= Re sum_{r>=R} U_(r,R)(t) + R + O(1).           (10)
Prime powers of degree >=3 cost O(1) absolutely. Crucially
the square coefficients retain the weighted f_R(p²), so the
difference with the block Euler logarithm on the earlier
blocks really is O(R/r).

Take a sufficiently large dyadic R0 depending on δ alone,
so sum_{r>=R0} 2 n_r/r<δ/4. Then D_R for R>=R0 has length
<=T^(δ/4), because each monomial in U_(r,R) has index
at most T^(2/r), including the squares. Also take R0 large for (7)
and the estimates below. Consequently C D_R has length
<=T^(1-3δ/4). Inserting an extra U^k of a block r0>=R0,
k=floor(δ r0/16), costs at most T^(δ/8).
Every one of these products therefore obeys
       T^(-1) int_T^(2T) |B(s)|² dt <= 2 int |B|² dH              (11)
for large T: the diagonal is the Haar integral, and the
off-diagonal costs O(N log(2N)/T) times that integral at
length N by |log(m/n)|^(-1)<=N/|m-n| and 2|ab|<=|a|²+|b|².
This is the only passage from a t mean to a torus mean.

Call a block r>=R0 bad at t if for some dyadic R0<=R<=r,
        |U_(r,R)(t)|>r^(3/4).
If none is bad, take R=R0 in (10). For |z|<=r^(3/4),
   |exp(z)| <= (1+O(exp(-c r^(3/4)))) |P_(n_r)(z)|
by the ordinary Taylor remainder relative to exp(-|z|).
The product of the constants converges. Apply (11),(8)
to get (1) on this set at fixed cost exp(O(R0)).

If there are bad blocks choose the LARGEST r0, that is,
the first failure starting at the smallest primes. Choose
R=2 r0 in (10). This is legal: if T^(1/(2r0))<2, then
T^(1/r0)<4 and the block is bounded absolutely, so cannot
be bad. All r>=R are good at this choice of cutoff. For a
witness R'<=r0 of failure, bound the indicator by
          |U_(r0,R')(t)/r0^(3/4)|^(2k),
where k=floor(δ r0/16). Remove the set restriction after
this insertion into the nonnegative integral. Equations
(10),(11),(8),(9) bound its contribution, in units of
T log T ||C||_G², by
          O(exp(4 r0+C8 sqrt(2r0))
                       (C9 r0^(-1/4))^(2k)).
There are O(log(2r0)) possible witnesses. The sum over dyadic
r0>=R0 converges with a constant depending only on δ, since
k>=δ r0/32 for sufficiently large R0. This proves (1).
Complex conjugation gives the corresponding negative height
bound, and the proof allows coefficients depending on T.

## 4. Checks of normalization

If C=prod_{p<=Y}(1-p^(-s)) with primorial<=T^(1-δ),
(2) gives ||C||_G²=prod_{p<=Y}(1-1/p), not its reciprocal.
For C=prod_{p<=Y}(1+p^(-s)) the local factor is 1+3/p.
Both computations follow by integrating the local factor
against ν; a resonating small-prime choice is already charged
to G. For arbitrary correlated coefficients (3) uses the
occupied degree of the OUTPUT coordinate, and no coefficient
norm is separately substituted for G. Finally (11) is never
applied to the full Euler product or to a nonpolynomial ratio.
This proof does not bound the integral by a scalar T log T
times sum |c_n|²/n, nor does it produce power savings or
remove the length slack in (1).
