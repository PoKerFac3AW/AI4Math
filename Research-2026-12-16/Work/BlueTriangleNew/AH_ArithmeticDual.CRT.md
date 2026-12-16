# Arithmetic dual X — exact conductor CRT and the incomplete Möbius weight

No stationary approximation is used here. This is a finite-conductor identity with the original smooth integral still attached. The conclusion is an inversion, **not** a size bound.

Fix the outer arithmetic labels and the first two Poisson frequencies of Axes. Put M=kB/g, N=lA/g, (M,N)=1. Let P(y,y′) be the same smooth compact two-variable weight (with the external real integral included), and write

    F(y,w)=∫ P(y,t)e(−wt)dt,       e(v)=exp(2πiv).

The letter F is local to this note. All unit-group characters are classified by primitive conductor q|M, including q=1. Use an arbitrary scalar mask b₀(q) with |b₀|≤1. Absolute convergence of the mixed sums at fixed parameters follows from compact y support and rapid w decay. Negative heights use reversed phase signs.

## 1. First route: complete the units before the sublattice split

The exact conductor-weighted projection of the progression equals

    Σ_{y,w∈ℤ} F(y,w) K_b(y,w),                                     (1)
    K_b(y,w)=φ(M)^−1 Σ_{u∈(ℤ/M)×} e((N−u)yw/M)
                       Σ_{χ mod M} b₀(cond χ) χ(N) conjugate χ(u).

Indeed for unit u the phase e(−hvu⁻¹/M) in Axes, after v Poisson, imposes y≡−hu⁻¹ mod M. Thus h=−uy+Mb and y′=(Ny+h)/M=(N−u)y/M+b. Poisson on integer b gives exactly (1), including the zero modes. For b₀≡1 finite orthogonality retains only u=N and K_b=1. For b₀=1_{q>Q} the exact kernel is

    1 − φ(M)^−1 Σ_{q|M,q≤Q} Σ_{d|q} μ(q/d)φ(d)
                       Σ_{u unit mod M, u≡N mod d} e((N−u)yw/M).    (2)

This follows by Möbius inversion from characters induced from modulus d. A completely elementary version of the innermost sum is

    Σ_{c|M,(c,d)=1} μ(c) [M/(dc)] 1_{M/(dc)|yw} e((N−u₀)yw/M),

where u₀≡0 mod c and u₀≡N mod d. In (2) the congruence on u is kept before removing coprimality. Equations (1)–(2) already show why simply taking the full inverse transform cannot give a second oscillatory gain.

## 2. Second route: fixed K=qE in the twisted double comb

Use Rebalanced §1 **before** the t integral is approximated: M=qJRSE. For a primitive χ mod q and integers y=JR n, w=JS m, the coefficient multiplying F(y,w) is

    μ(J)μ(E) [M/(qK φ(M))] · G(χ)G(conjugate χ)^2
       · χ(JNmn) conjugate χ(E) · e(JNmn/K),                       (3)

where K=qE and G is the primitive Gauss sum. The prefactor follows from (RSE) J/(qE)=JRS/q=M/(qK). Formula (3) holds also at q=1 using the trivial modulus-one character, value 1 even on zero. Here m,w are signed integers; they have not been restricted to stationary ranges.

Put W=JNmn. If (q,WE)>1 the term is zero. Otherwise the identity G(χ)G(conjugate χ)=χ(−1)q reduces the sum over primitive χ in (3), excluding the final exponential, to

    q Σ_{d b=q,(d,b)=1} μ(b)² φ(d) e(−W·inverse(E b mod d)/d).      (4)

To verify (4), expand G(conjugate χ) and use primitive orthogonality at the residue −W/E. For q=db the inner lifted additive sum over units u≡−W/E mod d is zero if (b,d)>1, and otherwise equals μ(b)e(−W·inverse(E b mod d)/d). This is seen by imposing coprimality with divisors c|b: since (u,d)=1, only (c,d)=1 occur; the sum of e(u/q) along a full progression modulo cd vanishes unless c=b. The other μ(b) comes from primitive orthogonality. Modulus one phases are taken to be 1.

**Important normalization.** The extra q in (4) cancels the 1/q already in (3): (RSE) J/(qE) multiplied by q is JRS=M/K. No additional b or q weight remains.

Fix J,R,S,K with JRSK=M (i.e. J·R·S·K=M), and fix n,m. Write K=d e, e=b E. The nonzero terms in (4) are in bijection with the following choices:

* e is squarefree, (d,e)=1, (d,W)=1;
* b|e and (b,W)=1, with E=e/b and q=db.

Indeed μ(E) and μ(b)² enforce squarefreeness, and (q,E)=1 enforces the disjointness. The restriction (b,W)=1 cannot be omitted when n or m absorbs a prime. Conversely these conditions give exactly the original allowed labels. The combined coefficient for fixed J,R,S,K,n,m is

    μ(J) M/(Kφ(M)) Σ_{de=K, μ²(e)=1,(d,eW)=1}
       φ(d) · B_b(d,e;W) · e_phase(W·inverse(d mod e)/e),          (5)

where e_phase(x)=exp(2πix) and

    B_b(d,e;W)=Σ_{b|e,(b,W)=1} μ(e/b) b₀(db).                      (6)

The phase is exact since 1/(de)−inverse(e mod d)/d ≡ inverse(d mod e)/e mod 1. In particular the saddle phase was not independently imposed.

For all conductors, the explicit residual weight is

    B_all(d,e;W)= μ(e) 1_{e|W}.

For the high part q>Q it is

    B_high=B_all−Σ_{b|e,(b,W)=1,b≤Q/d} μ(e/b).

Thus for d>Q one gets the full weight and e|W is necessary. For d≤Q partial divisors can break this cancellation: if e is a prime coprime to W and d≤Q<de, then only b=e survives and B_high=1 although B_all=0. In the all-conductor case e|W forces the phase in (5) to equal 1, and e is necessarily gcd(K,W) since (d,W)=1. This is not merely a condition on J: the dual indices n,m can supply factors. For q≤Q alone retain just the subtracted finite sum. These identities are independent of any previously established analytic bound on those sectors.

## 3. Returning to integer labels and accounting

For fixed y,w each tuple J,R,S,K with JRSK=M, JR|y, JS|w yields exactly n=y/(JR), m=w/(JS). Conversely these give all the terms of the twisted comb and no others. Sum (5) over those tuples. Its value is precisely K_b(y,w) in (1). This follows either by the two derivations or by testing against arbitrary P: a compact smooth bump can isolate any integer y, and a compact smooth function of the second variable with Fourier samples supported at a single integer w is obtained by modulating a convolution of 1_[0,1] with a smooth probability bump. In particular the sum equals **one** for all q combined. It restores the initial progression by ordinary Poisson, not a separate arithmetic main term. The reduced-modulus phase in (5) is paired with the original integral F; it is not an independent fresh phase to multiply a bound by.

The two axes and their intersection are present here. At hv=0 only the principal projection is nonzero. If Q≥1 the high part contains none of those modes. Never subtract the axes again after using (2) or (6). If one uses an analytic estimate for the omitted low and principal sectors, it controls their *summed* effect; it does not justify dropping the incomplete weight for individual CRT tuples.

Scope: the identity is exact for the common full lattice prior to stationary approximation. Large conductors still need cancellation in the genuine remaining integral. This argument supplies neither a nonzero lower bound nor a disproof of AH.

