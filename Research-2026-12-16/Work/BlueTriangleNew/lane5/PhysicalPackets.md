# An averaged complementary-position test in actual prime increments

This is an analytic consequence of the MellinPairs and IntegerPackets method under RH, not a proof of the whole triangle. It replaces tests on each separate zero tile by a summed physical test on all frequencies in one location box. Its extra feature is that a high variance on one side can be charged only against variance at the **complementary** location. No appeal to a pointwise Landau error at a non-prime-power argument is made.

## 1. Smooth convention and statement

Use the notation and exact compact Mellin formula of MellinPairs, with L=log N. Before applying any rectangle deletions, replace the sharp dyadic blocks by a nonnegative smooth dyadic partition of unity η(t/T) supported in 1/2<t/T<2 on positive ordinates. For example, difference a smooth nonincreasing cutoff equal to 1 up to 1 and 0 beyond 2 at consecutive arguments. The finitely many bottom values can be handled separately. Symmetrize as before using multiplicity two for T>U. The proof of MellinPairs (4) is unchanged, with the cutoff in the inverse gamma multiplier enlarged from [1,4] to [1/2,4]. Thus we need only
 exp(L^(2/3))<T≤2N/L²,     T/L²<U≤T.
This is a fresh smooth decomposition, NOT a claim that after an arbitrary hard truncation of individual cells the identity below still holds.

Write
 M=ceil(sqrt U),  a=T/M,  b=U/M,  W=NM/T,  Y₀=NU/T,  h=floor(N/(16T)).
In particular h≥1, h≍N/T, W=N/a=Y₀/b, and ab≍T. Subdivide the two smooth dyadic factors by a smooth partition of unity at spacing a and b respectively. Concretely take a fixed smooth function supported in (−1,1) with integer translates summing to one, and use translates centered at c=ia, d=jb. For nonempty supports c≍T,d≍U, with O(M) choices per side. Set
 x=Nc/(c+d),     y=Nd/(c+d),     λ=(c+d)/N,     z=floor(y/W).
Throughout this note x,y need not be rounded. Let B_z be the sum of the exact gamma terms on all these cells with this value of z, including both partition factors as just defined. The m(T,U) symmetry factor is not yet included. There are O(M) possible z.

For E(t)=ψ(t)−t set
 f_h(t)=E(t)−(1/h)∫_0^h E(t+s)ds,   Δ_h E(t)=E(t+h)−E(t),
 V_h(t)=(|f_h(t)|²+|Δ_h E(t)|²)/h.
Use the two genuine, positive local energies
 A_z=∫_{N/100}^{10N} (1+((t−(N−zW))/W)²)^(-2) V_h(t)dt,
 C_z=∫_{Y₀/100}^{10Y₀} (1+((t−zW)/W)²)^(-2) V_h(t)dt.

The conclusion is
 |B_z| ≪ (1/N) sqrt(A_z C_z) + O(T^(−4)).                                (1)

In particular all position boxes satisfying
 sqrt(A_z C_z) ≤ W L sqrt(T/U)                                             (2)
may be removed in one operation from the signed residual, at cost O(N L²) in the original triangle. The average in this rule ranges over all the tile frequencies at that position, not one frequency at a time. Indeed the number of positions is O(M), so the cost before multiplying by N is O((MW/N)L sqrt(T/U))=O(L sqrt(U/T)) per rectangle. Summing geometrically in U then over O(L) choices of T proves the assertion.

## 2. An exact short zero sum as a true prime-window transform

Take smooth w supported in (−1/10,1/10), integral 1, nonnegative and even. Its transform g(q)=∫ w(r)exp(iqr)dr is nonzero on |q|≤2. For c,a,x as above put
 Z_c(x,v)=sum_{γ all} g((γ−c)/a) exp(iγ(log x+v/a)),
including both signs with multiplicities. Define Z_d(y,v') with d,b,y. For |v|≤M/200 the support of the following test lies inside [N/100,10N]; analogously for y it lies in [Y₀/100,10Y₀]. Let
 φ(t)=sqrt(x/t) w(a log(t/x)−v) exp(−ic log(t/x)).
The explicit formula for E used in MellinPairs gives the exact identity
 Z_c(x,v)= −(a/sqrt x) exp(icv/a)
          [∫ φ(t)dE(t) + ∫ φ(t)dt/(t(t²−1))].                            (3)
Indeed on t>1 the derivative of the smooth correction −log(2π)−(1/2)log(1−t^(−2)) is −1/(t(t²−1)). Differentiate the L² expansion against the compact test, not pointwise. The substitution r=a log(t/x)−v in the zero integrals gives precisely (3); the transformed zero sum is absolutely convergent by the Schwartz decay of g. The first integral is a weighted sum over prime powers minus a continuous integral. The reflected formula holds on y as well. The smooth correction inside brackets is O(W/N³) or O(W/Y₀³).

To use these tests for the exact cell sum, divide the demodulated coefficient A of IntegerPackets §1 (using x,y instead of rounded X,Y) times the smooth partitions by g((t−c)/a) g((u−d)/b) on its support and extend by zero. In normalized variables the result is uniformly smooth with compact support. In fact the derivative proof there has *zero* linear errors at these unrounded centers. Its two-dimensional Fourier inversion writes each tile as T^(−3/2) times an integral of Z_c(x,v) Z_d(y,v') with coefficients bounded, for every fixed k, by
 C_k (1+|v|)^(-k) (1+|v'|)^(-k).
The translations by c,d produce only unit scalars. Inversion extends to all zero ordinates because the multiplier vanishes outside the cell; g supplies absolute summability before interchanging sum and integral. For either |v| or |v'|>M/200 the integral is negligible to arbitrary inverse powers of T, even after summing cells: trivially |Z_c|≪a log(2T), |Z_d|≪b log(2U) from unit zero counts, and M≥sqrt(T)/L≥T^.4 for large N in the retained range. These bounds do NOT require g to have compact support in frequency.

## 3. Summing all oscillations at a fixed box

There is an exact identity for each compactly supported smooth φ in the indicated positive range:
 ∫ φ dE = −∫ φ' f_h dt + (1/h)∫ φ Δ_h E dt.                            (4)
Indeed the derivative of the moving average of E is Δ_h E/h in distributions. This avoids the loss of M oscillations that would result from bounding a window of length W by the supremum of a primitive.

Here is the sampling fact used with (4). Fix z and v. The real numbers λ W corresponding to the cell pairs of box z have bounded multiplicity in every interval of length one. If two are that close, |δy|≤W and |δλ|≤1/W. Since c=xλ,d=yλ, we have
 |δc|≪ N/W + W T/N ≪ a,     |δd|≪ Y₀/W + W T/N ≪ b,
using M²≍U and T≥U. There are only boundedly many such points in the lattice of spacings a,b. This count handles both sides simultaneously.

For the x tests write Ω(t)=(1+((t−(N−zW))/W)²)^(-2). Both φ and h φ' have the form exp(−iλt) times a smooth amplitude. After dividing this amplitude by sqrt Ω, its derivatives of orders l=0,1,2 are O((1+|v|)^C W^(−l)) for some fixed C; its support has length O(W). Indeed |t−x|≪W(1+|v|), c/x=λ, c W²/x²≪M²/T≪1 and hλ≪1. Higher derivatives of the logarithm give no larger cost; these statements include the derivatives needed for h φ'. The identical calculation on the y side uses d W²/y²≪M²/U≪1. Centers of each box differ from the nominal positions by at most W. The guard |v|≤M/200 and the dyadic supports keep t comparable to x or y.

For either test family, the Gram matrix of the tests divided by sqrt Ω has entries
 O((1+|v|)^(2C) W (1+W|λ−λ'|)^(-2))
by two integrations by parts, or the trivial bound for close frequencies. Thus every row and column has sum O((1+|v|)^(2C) W) by the multiplicity fact. The elementary Schur bound, or expanding a linear combination and using 2|rs|≤|r|²+|s|², proves the corresponding Bessel inequality. Apply it to sqrt Ω times f_h and Δ_h E, restricted to the x support interval. From (3),(4), ignoring the explicit smooth correction momentarily, we get
 sum_{cells of z} |Z_c(x,v)|² ≪ (1+|v|)^(2C) a² W A_z/(N h)
                              = (1+|v|)^(2C) a A_z/h.
For the y side the same estimate holds with b,C_z,v'. Each omitted correction after normalization is O(N^(−5/2)) or O(Y₀^(−5/2)), since a W=N,b W=Y₀. The resulting products with the trivial zero sum bound in §2, summed over all O(U) cells and multiplied by T^(−3/2), cost at most O(N^(−2)) per rectangle since Y₀≥N/L² and U≤T. In particular the same O(N^(−2)) bound holds per position; it is retained separately below.

Cauchy in the cells, followed by integration against the rapidly decreasing Fourier weights of §2, yields the main term in (1), since T^(−3/2)sqrt(ab)/h≍1/N. To be precise about its remainder: the preceding crude estimate gives O(T^(−4)+N^(−2)); the N^(−2) term can either be retained harmlessly or sharpened to arbitrary order by integrating the correction in (3) by parts in r=a log(t/x)−v. Its oscillation exp(−icr/a) has frequency c/a≍M and all derivatives of the smooth remaining factor are bounded by the original scale. Similarly d/b≍M for the other side. Taking eight integrations by parts gives the stated O(T^(−4)) for large N.

## 4. What the proved Selberg input does and does not give

The sum of the position weights over z is bounded at every t. Stage 2 gives
 sum_z A_z ≪ N(1+log T)²,       sum_z C_z ≪ Y₀(1+log U)².                 (5)
For completeness, f_h²≤(1/h)∫_0^h |E(t+s)−E(t)|²ds. If s∈[k,k+1) the two floor indices differ by k or k+1. Thus the squared difference is bounded by twice the sum of the squared discrete increments at these two lengths, plus 2. Integration over t≤10N or 10Y₀ is bounded by the corresponding discrete sums at M₀=ceil(10N)+1 or ceil(10Y₀)+1. Apply RH_all_D for every 1≤j≤h, using the zero increment at j=0. The average over j does not cost a logarithm because j(1+log(M₀/j))²≪ h(1+log(M₀/h))² uniformly for j≤h (use u log²(1/u)≪1 on (0,1]). This proves (5) also for the noninteger shifts inside f_h. The term Δ_h is immediate from the same input. Here M₀/h≍T or U respectively.

In (1), summing (5) by ordinary Cauchy yields ≪sqrt(U/T) log(2T)log(2U), still O(L³) after full summation. Thus (2) is an actual location-averaged deletion rule, not a proof that enough boxes are light. It leaves the signed overlap of high-energy complementary boxes. This calculation explicitly checks why RH Selberg by itself does not supply the missing logarithm by a row/column Cauchy estimate. The references for the explicit formula, approximation and zero count are as in MellinPairs; no further prime-distribution assumption was used.

