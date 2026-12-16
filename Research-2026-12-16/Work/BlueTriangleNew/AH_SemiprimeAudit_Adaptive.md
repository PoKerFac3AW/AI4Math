# Adaptive additive classes on the actual p-only lift: an ℓ² estimate after the physical cut

Assume Dirichlet GRH. Use ArcJoint's real arithmetic weights, complex centred quantities Z(p,c,n;a), and smooth dyadic boxes p≈P,c≈C,n≈N,d≈D, DN≍TPC, in the p-only conductor q=p. In particular the class is nd≡ac mod p and the subtraction 1/(p−1) is performed **before** testing any residues. Keep either ε-fixed C_mid or C_hi. No half-grid assumption.

For g=(c,n) and parity π∈{odd,even} of the physical denominator c/g define
   Z_{p,g,π}(a)=Σ_{(c,n)=g, c/g of parity π} Z(p,c,n;a).
On this sum c is squarefree, so one may also impose either parity of c (already determined by g and π). Then

   Σ_{p,g,π} ( Σ_{1≤a<p} |Z_{p,g,π}(a)|² )^(1/2)
                ≪ T^o(1) √(P/(TC²)).                                   (1)

In particular **each p,g,π separately** may select any R unit classes, even after seeing the values. The absolute total of the selected bins is
                ≪ T^o(1) √(PR/(TC²)).                                   (2)
These bounds retain cancellation over c,n inside each gcd and parity bin; ArcJoint instead permitted absolute values over c,n individually but required a short rational-arc description. Neither result estimates all unit bins in absolute value when P≥√T C.

## 1. One class transform and three actual leaves

Fix p,g and π. Set c=g b, n=g v. Then g is squarefree, (b,g)=1, (b,v)=1, and there is no condition (g,v)=1. The congruence is vd≡ab mod p. Both b,v are units since c,n<p. After removing the unit-modulus factor e(a/p) the bracket has the exact expansion
   (p−1)^−1 Σ_{χ≠χ₀ mod p} χ(vd) barχ(b) barχ(a).
The d sum is on units; d nonunit against the original ct may be discarded as in ArcJoint, since the total absolute error summed over all a costs at most twice the uncentred deletion bound. In (1)–(2) the reference quantity is already the p-unit-only version of ArcJoint.

Separate w(nd/(Tpc)) in the three smooth scaled coordinates by Fourier inversion on a fixed enlarged box; the derivative constants are uniform because DN≍TPC. Keep the smooth dyadic cutoffs on all three leaves. At any mode, up to fixed polynomial costs of that mode, the d sum of χ(d)Λ(d) including log d and the d gate is ≪ T^o(1) √D. This is the usual smooth Mellin shift of −L′/L for a nonprincipal character under GRH. All remaining log powers and harmless scaled derivatives are absorbed in T^o(1).

The smoothed integer v sum and the signed arithmetic b sum, still subject to (b,v)=1, cost together
                   ≪ T^o(1) √(CN)/g                                      (3)
after extracting C^−2 from 1/(cφ(c)); the estimate includes μ²(c)D_c(u_c), not its absolute value or a surrogate taper. We give details because the signed sum over c, unlike an arbitrary mask on c, matters here.

## 2. Squarefree reciprocal leaf

Open
   D_c(u_c)=Σ_{(t,c)=1} μ(t) f(u_c+u_t)/φ(t)
with the fixed compact C⁴ spline, so t≤T^.30. Fix t coprime to g, taking absolute values only in the t sum; Σ_{t≤T^.30} 1/φ(t)≪L^C₁. The test f(u_c+u_t) has four uniformly bounded derivatives in the scaled b coordinate. Write
  C²/(c φ(c))=(C/c)² · g/φ(g) · b/φ(b).
Apart from bounded smooth weights and g/φ(g)=T^o(1), the b coefficients are μ²(b)b/φ(b) barχ(b) restricted to (b,gt)=1. Enforce odd π by additionally excluding 2; even π follows by subtraction. Since (b,v)=1, expand that condition with k|b,v, weighted by μ(k). For a nonzero term (k,g t)=1. Put b=k b′, v=k v′; then (b′,k)=1 by squarefreeness. All remaining restrictions are individual to b′. The extracted coefficient k/φ(k) costs T^o(1).

For any W of polynomial size, the series of μ²(j) j/φ(j) barχ(j) 1_{(j,W)=1} equals L(s,barχ) times an Euler correction. At primes l∤W its correction is
    (1+ [l/(l−1)] barχ(l) l^−s)(1−barχ(l) l^−s)
         =1+O(l^−1−σ + l^−2σ);
at deleted primes it is just 1−barχ(l) l^−s. Thus on σ≥1/2+κ for fixed κ>0 it costs T^o(1), since the number of primes dividing W is o(log T). The same half-plane GRH bounds for L as in LiftTail §4, now with W dividing 2gtk, imply by smooth Mellin inversion the b′ sum is ≪T^o(1)√(C/(gk)); a nonempty scale below one may be replaced by one at absolute constant cost. The v′ sum is similarly ≪T^o(1)√(N/(gk)), since χ is nonprincipal. Four bounded derivatives suffice for these contours, taking the arbitrary L-function growth exponent small; the separated modes only cost fixed polynomial factors. Summing k harmonically proves (3). No independence of the two congruence leaves has been assumed.

## 3. Parseval and what remains

For each nonprincipal χ the three-leaf coefficient before the factor 1/(p−1) is therefore
   ≪ T^o(1) √(D C N)/(g T P C²).
The Fourier-mode costs sum absolutely. Parseval over a contributes no further factor: the squared norm is 1/(p−1) times the sum of squared coefficients. The common e(a/p) does not affect the norm. Summing g harmonically, both parities, and O(P) choices p gives (1) by DN≍TPC. Cauchy on R coordinates gives (2).

For log scales P=.95,C=.25,N=.20,D=2 one can now delete T^.54 adaptively chosen classes for **each** p,g and physical parity at power cost, irrespective of their locations. All rational peaks of ArcJoint with R₀Q classes up to a constant factor per p (where |ba−hp|≤R₀ and b≤Q) are included when R₀Q is within this budget, since each b and nonzero offset determine at most one a. Conversely a nonvanishing residual in a box with P≥√T C must spread over at least T^{1−o(1)} C²/P classes in this summed sense. This is not a lower bound on the number needed for every individual p, and does not control the signed first harmonic of the remaining dense class array.

