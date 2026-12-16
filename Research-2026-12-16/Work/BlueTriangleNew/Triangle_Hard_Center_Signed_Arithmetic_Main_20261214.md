# Signed Toeplitz remainder for hard reflected composite centers (2026-12-14)

Exact hard support throughout. The positive result uses standard fixed-modulus PNT in progressions at hard endpoints. It treats a structured subspace and does not close the Goldbach triangle. No Lean verification.

Let J0=[X,2X] intersect the integers, 2<=M<=X^(1/3), with the same true composite weight C as in the hard-center Gram note (n=mp, m in [M,2M], p prime, weight log p, 0 outside J0). Write U_eta f(n)=sum_S eta_S f(S-n). Its Gram matrix G is Toeplitz and has finite-band kernel G(h)=sum_n C(n)C(n+h). Denote e(t)=exp(2*pi*i*t).

## 1. Explicit hard arithmetic main on exact periodic signed input

Fix an integer q>=1. Define a deterministic arithmetic main
B_q(n)=1_(n in J0) sum_(M<=m<=2M, m|n) [q/phi(q)] 1_((n/m,q)=1),
and let G_q be its Toeplitz Gram matrix. This model uses no prime labels or fitted parameters. Take any hard interval I of L consecutive centers where q|L and choose eta_S=1_(S in I) alpha_(S mod q) with sum_(j mod q) alpha_j=0. Then, uniformly in I and for any fixed D>0,
|eta*(G-G_q)eta| <<_(q,D) X^2 log^(-D) X sqrt(1+X/L) ||eta||_2^2.
In particular this is independent of L once L>=X, with arbitrary logarithmic saving over X^2. It is not an O(X log X) estimate.

Proof. For fixed n and m, as S=n+mp ranges over I, p is restricted to the exact integer intersection J0/m with (I-n)/m. Group by p residue a modulo q. The multiplier alpha_(n+ma mod q) is constant on that class. For large X every prime in those intervals is >q, so only reduced classes occur. Fixed-modulus PNT in AP at the two hard interval endpoints, and comparison with the exact integer count in an arithmetic progression, gives
sum_(p in interval,p=a mod q) log p - [q/phi(q)] # {k in interval:k=a mod q}
= O_(q,D)((X/m) log^(-D) X).
This bound also holds for empty intervals; the endpoint inclusions cost at most O(log X), absorbed since X/m>=X^(2/3). Fixed q allows arbitrary logarithmic savings in the standard PNT/AP; nothing is assumed uniformly for growing q. Summing the bounded number of classes and then m yields
|U_eta(C-B_q)(n)| <<_(q,D) ||alpha||_infty X log^(-D) X,
since sum_(m in dyadic band)1/m is bounded. Only O(X+L) values of n are supported. Moreover ||alpha||_infty<=sqrt(q/L)||eta||_2. By either the preceding PNT or Chebyshev and counting multiples, ||C||_1+||B_q||_1<<_q X. Thus ||U_eta C||_2+||U_eta B_q||_2<<_q X||eta||_2 by Young's inequality. Using the difference of the two squared norms proves the signed quadratic residual. In fact this endpoint argument works for any alpha, but the zero-sum version is the intended application. All cuts are hard and the reference G_q is translation invariant.

## 2. Why an all-zero-sum improvement is a spectral theorem, not a density identity

For any bounded real symbol m(theta) of a Hermitian translation-invariant reference, subtracting its quadratic form from the Gram gives exactly the Fourier symbol |C_hat(theta)|^2-m(theta) on the one-dimensional torus. The supremum of absolute Rayleigh quotients over all finite zero-sum eta, with no bound on the supporting span, equals the essential supremum of the absolute residual symbol. Indeed zero-sum trigonometric polynomials are dense in L^2: given a polynomial P, subtract P(0) times L^(-1) sum_(j=1)^L e(j theta), which equals 1 at 0 and has norm L^(-1/2). Continuity of a bounded quadratic form then proves the equivalence. Thus a zero-sum restriction does not in itself remove any neighborhood of zero, nor any nonzero rational frequency.

For an explicit obstruction take fixed M=2. Choose a fixed prime r not dividing q and larger than 4. At theta=1/r, the actual hard prime transform is
C_hat(1/r)=−[X/(r−1)] sum_(M<=m<=2M) 1/m + o_r(X),
by PNT in the r−1 reduced classes modulo r; each m is nonzero mod r and the nontrivial root-of-unity sum over those classes is −1. In contrast B_q is a bounded-periodic profile on J0 with period dividing lcm_(m in band)(mq), coprime to r. Consequently its hard Fourier sum there is O_(q,r)(1), by grouping into whole periods modulo the product and at most one leftover period. The residual symbol for G−G_q is therefore positive of order X^2 at this rational. Any reference which is a finite sum of Gram matrices of bounded-period hard profiles misses some fixed r in the same way (with all profile coefficients uniformly bounded). A model that subtracts only the common constant is even less capable.

This obstruction has exact zero-sum hard test vectors: for r|L let eta_S=e(S/r) 1_(1<=S<=L). Then sum eta_S=0 and the normalized residual form equals
sum_(|h|<=X) (1−|h|/L)_+ [G(h)−G_q(h)] e(±h/r),
where the sign depends only on Fourier convention. The triangular factor is the exact number of pairs in the hard interval, not a smoothed center cutoff. Its difference from the residual symbol is O_q(X^3/L) since sum_h(|G(h)|+|G_q(h)|)<<_q X^2. Thus for L>=C_(q,r) X these hard zero-sum vectors give a Rayleigh quotient of order X^2.

## 3. Precise remaining input

To obtain O(X log X)-scale residual norm independent of L on **all** zero-sum center vectors, one needs a model capturing all relevant arithmetic frequencies, and a uniform O(X log X) bound for the signed spectral error after subtraction. Equivalently one needs uniform signed Fourier control in the shift h of the true composite-pair covariance remainder. A pointwise pair main with a power-saving error O(X^(1-delta)) is not enough by absolute Schur, which at L comparable to X yields O(X^(2-delta)); the signs across shifts need to be controlled. Nothing in the fixed-modulus proof of section 1 supplies that genuinely binary estimate. The positive restricted result is consistent with, and substantially narrower than, this exact spectral requirement.
