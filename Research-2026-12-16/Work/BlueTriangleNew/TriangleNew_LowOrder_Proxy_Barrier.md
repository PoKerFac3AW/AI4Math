# Low-degree prime proxies cannot meet the divisor-energy stability threshold

This is a paper-level barrier for a particular proxy class, not a converse to stability and not a result about arbitrary proxy constructions. Assume ordinary RH. Allow a proxy v to know every true prime and retain all true prime powers. On p in [N/2,N], suppose its coefficients are P_N(p/N), an arbitrary real polynomial of degree d<=0.1 log N. Coefficients outside this interval are unrestricted provided v−Lambda is supported on prime powers <=N. Then
V = sum_{p^k<=N} |v(p^k)−Lambda(p^k)|²/p^k
  >> (3/32)^(2d+2) / ((d+1)² log N)
  >> log N/N.
As the divisor-energy theorem gives E_M comparable from below to V for M>=36W, this rules out meeting its sufficient error requirement E_M=O(N/W), W comparable to N²/log N. It does not rule out a proxy with a sharper proof of triangle stability whose error criterion differs.

## Uniform prime quadrature
Put x=p/N and mu_N=sum_{N/2<p<=N}(log p/N) delta_x. RH for theta gives cumulative discrepancy O(N^-1/2 log²N) from Lebesgue measure on [1/2,1], including the total mass at the endpoint. For a real polynomial R of degree k=O(log N), Stieltjes integration by parts bounds the difference of integrals of R² by
O(N^-1/2 log²N)(||R||_infty² + integral |2RR'|).
Endpoint values are bounded by ||R||_infty. The normalized shifted Legendre basis and Cauchy give ||R||_infty<=O(k+1)||R||_2; Markov gives ||R'||_infty<=O(k²)||R||_infty. Thus squared L² norms under mu_N and Lebesgue are within a multiplicative 1+O(N^-1/2 log²N (k+1)^4), uniformly in R. Since 1/p>=c (log p/N)/log N on this interval, a prime-quadrature lower bound implies the desired V lower bound.

## Obstruction in the continuum and transfer
Absorb log N in the constant term of P_N. Set t=4x−3. For m=d+1, the standard Legendre polynomial L_m is orthogonal to all polynomials of degree d. Rodrigues' formula and m integrations by parts (all boundary terms vanish) give
|integral_{−1}^1 log((3+t)/4) L_m(t) dt|
  = (m 2^m)^−1 integral_{−1}^1 [(1−t²)/(3+t)]^m dt
  >= (3/32)^m/m.
Indeed on |t|<=1/2 the ratio is at least 3/14, and the displayed lower base is conservative. Since ||L_m||_2<=sqrt(2), Cauchy gives the residual continuum lower bound in L²; the affine change contributes only a fixed factor. Let T be the degree-ceil(4log N) Taylor approximation to log x about x=.75. The expansion variable has magnitude <=1/3, so ||T−log x||_infty=O(N^-2). Apply prime quadrature to T−(P_N−log N), then the triangle inequality in both spaces. The Taylor error is negligible compared with (3/32)^m/m for every m<=0.1log N+1. Squaring and using the weight comparison proves the claimed result.

## Why the two proxy conditions are not formally inconsistent
A Taylor proxy of degree O(log N), with exact Lambda retained below N/2 and at higher powers, has uniform error O(N^-2) and hence V and E_M far below the stability threshold. But its independent triangle bound is still missing; by stability it is equivalent up to the permitted O(N log²N) error to bounding the original triangle. In the other direction, periodic mean-zero weight proxies allow direct triangle and Fourier-series bounds, but they generally alter composite support and do not qualify for the prime-power divisor-energy stability theorem. A successful approach must supply genuine extra information, not just an arbitrarily accurate approximation to log over known prime locations.

