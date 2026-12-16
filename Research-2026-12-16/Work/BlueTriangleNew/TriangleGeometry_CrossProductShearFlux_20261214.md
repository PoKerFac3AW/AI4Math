# Cross-product additive shear, colored prime transfers and exact bucket flux

Paper identities, no approximation or Lean verification. In the original centered triangle use f=Λ−1=(A−δ₁)*1 with A(n)=−μ(n)log n, keeping the δ₁ axes separate. A term with physical labels n,m and cofactors d,e has true products r=nd,s=me. Any weight that depends on actual r,s is retained, including the hard quotient masks in a divisor-square expansion.

## Cross-product shear and compatibility with prime transfers

Let g=gcd(n,m), choose u,v∈Z with nu+mv=g, and put
d=u t+(m/g)j, e=v t−(n/g)j.
This is an integer unimodular parametrization, and nd+me=g t. Holding t fixed and sending j→j+1 changes (r,s) to (r+h,s−h), h=lcm(n,m); it is not a product-preserving relabeling. Along this additive shear the physical labels and their true A-weights are constant. Restrict to d,e positive via the actual domain mask, not by changing the map.

On the same orbit, transferring p from d to n (only when p|d) selects solutions of d₀+(m/g)j≡0 mod p. It selects no j, all j, or a single j mod p. In a nonempty phase the transfer U_p conjugates the parent shear to the child shear for (pn,m): U_p τ^c=τ' U_p, where c=lcm(pn,m)/lcm(n,m)∈{1,p}. The same applies on the other axis; simultaneous transfers select the exact intersecting congruences (CRT or incompatibility). This is compatibility of local covering maps, not free equality of two unsliced sums.

For true quotient buckets k=⌊N/r⌋, l=⌊N/s⌋ at fixed T=gt and k,l>=1, the allowable integers r form exactly one interval [L,U], possibly empty, where
L=max(⌊N/(k+1)⌋+1,T−⌊N/l⌋),
U=min(⌊N/k⌋,T−⌊N/(l+1)⌋−1).
Since r=r₀+h j, this is exactly an interval of j; if a prime transfer is imposed, only the selected residue is counted. Therefore hard bucket indicators and any sum on them compose with the shear and its covering maps without relaxing the cutoff.

## CRT diagonal of actual weighted prime sectors

Fix a squarefree set P of selected primes with gcd(P,nm)=1, and allow all transfers of these labels into each physical divisor. As a function of the base d,e, their exact summed weights are
F_n(d)=Σ_(a|P) A(na)1_(a|d), F_m(e)=Σ_(b|P) A(mb)1_(b|e).
One may canonically restrict to base labels not containing the selected primes; each represented state has a unique base label obtained by removing the selected primes. This identity can be conditioned on true products (r,s) and any common mask of them, including the original additive cutoff.

Put H_p(z)=p 1_(p|z)−1. Expand
F_n(d)=Σ_(V⊆primes(P)) c_n(V)∏_(p∈V)H_p(d),
c_n(V)=Σ_(a|P, ∏_(p∈V)p|a) A(na)/a,
and similarly for m. Over a complete j-period of length P at fixed t, single H_p means vanish and
E_j[H_p(d)H_p(e)]=p 1_(p|gt)−1:
the p-divisibility phases of d,e coincide iff p|gt because both slopes are invertible mod p. Independence across different p is exact CRT. Consequently the mean G₀(t) of G(t,j)=F_n(d)F_m(e) over j modulo P is
G₀(t)=Σ_V c_n(V)c_m(V)∏_(p∈V)(p1_(p|gt)−1).
All mismatched sectors vanish exactly. As gcd(P,g)=1, a complete t-period averages this to c_n(∅)c_m(∅). This is a two-coordinate orthogonality statement for orbits that change true products; it is not augmentation on a product-preserving divisor fiber.

## Exact flux through the actual cumulative masks

Choose periodic Q_j(t,j) with Q_j(t,j+1)−Q_j(t,j)=G(t,j)−G₀(t), setting Q_j(t,0)=0, and periodic Q_t(t) with Q_t(t+1)−Q_t(t)=G₀(t)−c_n(∅)c_m(∅), Q_t(0)=0. These primitives exist because the right sides have zero period sum in the corresponding directions. For any finitely supported mask W(t,j), the exact identity is
Σ W(t,j)G(t,j)
= c_n(∅)c_m(∅) Σ W
+ Σ Q_j(t,j)[W(t,j−1)−W(t,j)]
+ Σ Q_t(t)[W(t−1,j)−W(t,j)].
This is finite reindexing, not asymptotic or discrepancy bounding. In particular W=1_(d,e>0,gt<=X) makes its j-flux occur only where the cofactor axes are crossed, while t-flux includes the actual top cutoff. For a hard square denominator test, W includes 1_(D|⌊N/(nd)⌋)1_(D|⌊N/(me)⌋); its shear transitions occur only at exact reciprocal bucket endpoints above. If adjacent buckets carry the same mask, their common endpoint cancels identically. When t changes, the actual j-interval can move; no claim is made that this t-flux is zero, or that the remaining weighted sum over physical labels has a fixed sign.

Thus the class of legitimate moves and masks is closed under prime transfers, additive shears, complete CRT cells, and finite summation-by-parts; the resulting coefficients and boundary fluxes are explicit. It gives a live reduction of the positive hard endpoint, not a bound or cancellation of that positive endpoint on its own. In centered finite prime tests the baseline term may vanish, but for the genuine A sum its mean c_n(∅)c_m(∅) cannot be declared zero.

