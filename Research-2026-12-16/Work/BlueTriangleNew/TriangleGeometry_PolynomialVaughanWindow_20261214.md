# Moving cofactor interior: a polynomial-scale signed Vaughan mixed-defect bound

Paper proof under ordinary RH; not Lean checked. This is only the mixed sampling-minus-integration term in the b-by-b Vaughan block identified in TriangleGeometry_VaughanMixedInsertion_20261214.md. It does not estimate the other three measure components or the whole Goldbach triangle.

## Theorem and geometric reduction

Let X be large, X^.29<=M<=X^.31, let 2M<=min(U,V), and let I,J=(E_-,E_+] be integer-ended cofactor bands with positive coordinates and L=length(I)<=X/M. Take true physical a(n)=(μ_(<=U)*Λ_(<=V))(n)=−μ(n)log n on [M,2M]. Then the mixed defect weighted by a(n)a(m), summed over n,m∈[M,2M], is O(X^(1−10^-5)) under RH.

Set ℓ(n,m)=length{d∈I:E_-<=(X−nd)/m<=E_+}. By clipped complete-orbit calculation, the mixed coefficient is ℓ(n,m) h_X(gcd(n,m))/m+O(M), h_X(g)=g(1/2−{X/g}). Exactly, the clipped interior contains complete length-m/g orbits of contribution 1/2−{X/g}, plus two signed endpoint discrepancies; replacing the orbit count by length/(m/g) changes O(1). Summing endpoints trivially costs O(M³ log²X), which has power saving on this band. Work on the main signed sum below.

## Small actual gcd: staircase and Mertens

Put D=M X^(-.0001). For f(g)=h_X(g)1_(g<=D) write f(g)=Σ_(k|g)β(k), |β(k)|<=Σ_(j|k,j<=D) j. For fixed d∈I the domain of ℓ is a region between two monotone affine bounds in the n,m rectangle, possibly clipped; it is the intersection of nd+mE_-<=X and nd+mE_+>=X. On a k-divisibility grid set Y=M/k (or replace Y by 1 if Y<1). Choose α=.6 and K≈Y^(1−α) intervals per axis. At most O(K) cells intersect the two boundaries; the remaining region can be expressed as O(K) disjoint rectangles (each n-strip has at most one run of interior m-cells). Boundary contribution is bounded by O(K(Y/K+1)^2) point pairs, both closed-boundary and exact equality cases included.

On each rectangle the sum over multiples of k factors. Under RH, Mertens bound and convolution with the indicator of k-smooth integers give
|Σ_(j<=z,(j,k)=1) μ(j)| ≪ z^α C(k), C(k)=∏_(p|k)(1−p^(-α))^−1.
If k is squarefree, μ(kj)=μ(k)μ(j)1_(j,k)=1; otherwise it is zero. Partial summation gives rectangle bound O(M^(-1)log²X Y^(2α) C(k)^2) with the 1/m factor included. Balancing K yields O(M^(-1)log²X Y^r C(k)^2), r=1+α, for the entire staircase including boundary. This bound is uniform in d, so integrate over I. The mean Σ_(k<=x) C(k)^2≪x follows by expanding C(k)^2=Σ_(j|k) v(j) with v supported on squarefree j, v(p)=C(p)^2−1=O(p^-α) and Σ v(j)/j finite. Further C(kj)<=C(k)C(j). Therefore
Σ_k |β(k)| C(k)^2/k^r
<=Σ_(j<=D) j^(1−r)C(j)^2 Σ_(t>=1) C(t)^2/t^r
≪D^(2−r).
The small-gcd main bound is L M log²X (D/M)^(2−r)≪X^(1−.00004)log²X.

## Large actual gcd: reciprocal discrepancy, preserving true signs

Write n=gr,m=gs with gcd(r,s)=1, g>D and r,s<=2X^.0001. The identity μ(gr)μ(gs)=μ(g)^2 μ(r)μ(s)1_(g,rs)=1 is exact. For each r,s, all relevant g lie in a single interval in [G,2G], with G≈M/max(r,s) and G≳X^.2899. The weight against ψ(X/g)=1/2−{X/g} is
ℓ(gr,gs)log(gr)log(gs)/s.
The interval defining ℓ translates monotonically with g (its endpoints are X/(gr)−sE_+/r and X/(gr)−sE_-/r); hence the intersection length with I is unimodal, bounded by L, and has total variation ≤2L. The full weight has sup plus total variation O(L log²X/s).

Uniformly for any subinterval in [G,2G], prove
Σ_g μ(g)^2 1_(g,rs)=1 ψ(X/g) ≪ G X^(-.0007).
Expand μ²(g)=Σ_(k²|g) μ(k), cut k≤K=X^.001; the tail costs O(G/K) even without the coprimality indicator, from Σ_(k>K) floor(2G/k²). Expand the coprimality via e|rs. Each progression has step l=lcm(k²,e)≪X^.0022. For 1<=h<=H=X^.001 and g=lj, the third derivative of hX/(lj) has magnitude λ≈hXl³/G⁴ between constants times X^(-.24) and X^(-.152), and N=G/l ≳ X^.2877. The third-derivative bound (uniform on subintervals; use this N as an upper scale) gives |Σ_j exp(2πi hX/(lj))| ≪ N[λ^(1/6)+N^(-1/2)λ^(-1/6)] ≪ N X^(-.024). Erdős–Turán bounds interval discrepancy by N/H+Σ_(h<=H)|S_h|/h, and the integral identity ψ(x)=∫_0^1 1_({x}<=t)dt−1/2 treats even integer x without a midpoint convention. Therefore each progression has signed sawtooth sum ≪ (G/l)(X^(-.001)+X^(-.024)log X). When multiplying out k,e the 1/l is essential: Σ_(k<=K,e|rs)1/l≤τ(rs)Σ_k 1/k²≪X^.0002. This proves the displayed uniform subinterval bound (absorbing constants/logs conservatively).

Partial summation in g using the unimodal weight gives total over r,s ≪ L log²X X^(-.0007) Σ G/s. Because G≲M/max(r,s), the last sum is O(M log²X): for r<=s use Σ_r 1/s², and for r>s use Σ 1/(rs). Thus large gcd is O(X^(1−.0007)log⁴X). Together with endpoint and small gcd costs this proves the stated conservative power saving.

For the standard analytic inputs, see the third-derivative sum test https://openmaths.org/courses/NT-ZETA/NT-ZETA-07.html and the Erdős–Turán discrepancy discussion https://projecteuclid.org/journals/proceedings-of-the-japan-academy-series-a-mathematical-sciences/volume-64/issue-1/On-the-Erd%C3%B6s-Tur%C3%A1n-inequality-on-uniform-distribution-I/10.3792/pjaa.64.27.pdf . The former also follows from the second derivative bound and one van der Corput differencing with H'=λ^(-1/3); the relevant Nλ^(1/3)>1.

## Independent small-box aggregation (monitor bound)

For n≈M,m≈L' not necessarily comparable and integer-ended cofactor bands, first-coordinate period m/g and cofactor length <=X/M give bulk O(Xg/(ML')) plus residual O(L'); exchange the variables for residual O(M). Hence |K|≪Xg/(ML')+min(M,L'). The gcd sum over the box is O(ML' log(2min(M,L'))) by gcd divisor expansion. Multiply exact |a(n)|<=log n and |a(m)|<=log m to get
O(X log(2M)log(2L')log(2min(M,L'))+ML'min(M,L')log(2M)log(2L')).
For all dyadic M,L' up to exp((log X)^(1/3)), trivial summation over at most O((log X)^(2/3)) pairs gives O(X(log X)^(5/3)), plus a subpolynomial remainder. More generally exponent 2/5 on the upper box cut gives O(Xlog²X). This appendix needs no RH and no untruncated hypothesis; it controls only the mixed component.

