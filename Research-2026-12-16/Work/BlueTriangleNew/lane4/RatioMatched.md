# The ratio-matched beta estimate and removing the large low-prime signal

Paper proof, ordinary RH. Continue EulerNonlinear and EulerModulus. In
particular b, Y=sqrt K, L=1+log K and T=K/L^2 are unchanged. Put Z=K/L^2.
Fix smooth 0<=rho<=1 on the positive line, supported on [1,infinity),
equal to 1 on [2,infinity). Choose a smooth 0<=eta<=1 equal to one
through 1 and zero from 2 on. Define
  b_near(t)=integral rho(x/Z) eta(x/K) cos(t log x) dM(x)/(x log x).
This is a finite sum and a finite integral. Uniformly for |t|<=T,
  |b_near(t)| << 1/sqrt Z = L/sqrt K,
  J(b)-J(b_near) << K L^2.                                                (1)
Hence the size of the actually needed input is smaller by K^(1/4)
than the global RH majorant in EulerModulus (5). The notation J is
the full signed form, not its pointwise absolute majorant. In b_near,
the original measure M includes powers with p>Y up to 2K. They are
unneeded if one instead takes eta=1 up through 1 and then truncates
sharply at K, but the smooth bound just stated is for the smooth
version. Formula (1) does not prove the bound for J(b_near).

## A. Ratio matching

Keep the localized simplex D0 and transform conventions of EulerNonlinear
§2. Write U<=V by symmetry. The localizing cutoff is a product; thus
  D0(u,v)=a(u)c(v) 1_{e^u+e^v<=K}
where a and c are smooth supported on intervals of fixed length about
log U and log V, and their derivatives through any fixed order cost
O_j(U L) and O_j(V L), for |log U|+|log V|=O(L). Suppose f(t),g(s)
are supported on [-T,T] with sup norms A,B. Then
  |integral D0(u,v) fcheck(u) gcheck(v) du dv| << UV L^3 A B.              (2)
In particular (2) loses no square root of a ratio. To prove it take
dyadic absolute frequencies M,R as there, with 1 denoting the low
block |frequency|<=1. Set h=U/V<=1.

If M/R<h then R>1, so integrate in v using a primitive of the g
block. The volume is O(UV L^2 A B sqrt(M/R)); the edge is bounded by
the same amount times 1/sqrt h by |du/dv|=e^v/e^u=O(1/h) on the
curve. This costs O(UV L^2 A B sqrt(M/(h R))).

If M/R>=h, first subtract the rectangle a(u)c(v)1_{e^v<=K}.
Its cost on this block is O(UV L^2 A B /M), by two integrations in u
and one in v in the Fourier transform (using bounded variation in v);
take trivial bounds for low blocks. These rectangle costs sum to
O(UV L^3 A B). The remaining region has v length O(h), since
K-e^u<e^v<=K on the fixed log supports and e^v is comparable to V.
If M=1 use Cauchy on the rectangle enclosing that region, gaining
sqrt(h R) from its v width and the g block norm. If M>1 take the
primitive in u. Its norm is O(A/sqrt M), so the ordinary volume
derivative costs O(UV L^2 A B sqrt(h R/M)); the only moving edge
has the same cost since |dv/du|=O(h). There is no u derivative of
the horizontal edge. Thus all nonrectangle costs have summable
factor min(sqrt(h R/M),sqrt(M/(h R))). Their sum over R at fixed M
is bounded, proving (2).

## B. The actual smooth arithmetic input

On a smooth dyadic block x~X, X>=4Y and X<=4K, with uniformly bounded
scaled derivatives, one has
  |integral g(x/X) x^(+-it) dM(x)/(x log x)| << 1/sqrt X.                   (3)
Indeed first use all prime powers minus dx. The smooth explicit formula
in lane5/Zeta23FiniteArc.md (2) has polar term exactly canceled. Each
zero contributes O(X^(-1/2) (log X)^(-1) (1+|gamma+-t|)^(-2))
by two integrations by parts in log x. Summing with multiplicity costs
O(log(2+|t|))=O(log X); the rational correction is negligible.
The omitted powers with p<=Y have total weight O(sqrt X) by Chebyshev,
since on the support x>Y there are only exponents >=2. Thus (3) holds.
Use blocks supported e.g. in [X/2,2X]. A smooth partition in x
therefore gives the first bound of (1) by geometric summation.

To see the second bound, expand b=b_near+(b-b_near), using EulerNonlinear
§1 up to K^20. The component above K weighted by 1-eta can first be
discarded for the linear-linear terms with both spatial signs positive:
x>=K and y>=Y force x+y>=K+Y, giving the same negligible Schwartz tail
as in EulerNonlinear §2. Terms with a negative sign are O(sqrt K L^C)
by its §3, also with the added multipliers, which by partial summation
preserve (2) of that note (uniformly bounded total variation). It remains
to consider both signs positive with at least one lower variable x<=2Z.
Use a smooth dyadic partition, except for the hard Y cutoff. The
localization proof in EulerNonlinear §2 applies unchanged, enlarging
the fixed logarithmic supports if needed. For the O(1) blocks at the
hard lower cutoff use O(L/sqrt X) from EulerNonlinear (2) instead of
(3). In (2) of the present note this costs at most
  O(L^5 sqrt(Y K))=o(K)
after geometric summation, even allowing both lower-cutoff losses.
For all other blocks the individual bound is O(L^3 sqrt(UV)), which
sums to O(L^3 sqrt(Z K))=O(K L^2). This proves (1).

The residual spatial pairs with both sizes of order K still cost
O(K L^3) by (2). More precisely the remaining loss is the sum over
the O(L) matched dyadic frequency pairs, not an uncontrolled integration
in the ratio. No cancellation in that final sum is asserted.

