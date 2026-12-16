# A uniform moving microscopic ratio moment, without a loglog floor

Paper argument assuming RH. This sharpens the zero count input
to SharpMirrorMovingRatio for use with short smooth mollifiers.
Use L=log T, t in [T/L^5,100T], expectation in dt/T, and
s=1/2+it. For a sufficiently small fixed b>0 let a=1-b and set
  h=(1+|v|)^a,    z=(h+i v)/L,    |v|<=L^(1+b/2).
Then
          || ζ(s)/ζ(s+z) ||_6 << exp(C (1+|v|)^a).              (1)
The constant is independent of T,v. The argument also works
for any fixed moment by taking b sufficiently small. This
is not a polynomial claim in the shift v. In particular a
height difference of order 1 does not have a constant cost.

## 1. Microscopic zero-count increments

Use N,M,S0 of SharpMirrorMovingRatio, so S0=N-M for the signed
counting function and smooth asymptotic main term. For |y|<=L^5,
D_y(t)=S0(t+y)-S0(t), k>=1 an integer, we claim
       ||D_y||_k << log²(2+L|y|)+ k/log(2+k).                     (2)
It suffices to work with uniform probability on the stated t
interval, whose length is comparable to T. Zero endpoints do
not matter almost everywhere.

Here are details to avoid using a zero-count theorem outside its
threshold. Write R=log(2+L|y|). For V>=C R² and up to C0 L
(the deterministic limit by the usual S0=O(log T)), use the
Selberg tests and explicit formula in K. Soundararajan,
https://arxiv.org/pdf/0705.0723, Lemmas 6 and 7. The interval
is centered at t+y/2 with half length |y|/2 and bandwidth
Δ=C1 L/V, C1 a sufficiently large fixed absolute constant.
Take C large so Δ<=L/100; take C1 large so Δ>=1. The case
y=0 is immediate. The archimedean contribution differs from
the main increment by O(L/Δ+1): in distance <=T^.1 from
the center use Stirling and the L1 error <=1/Δ against a
weight O(L), using the exact interval main term; beyond this
distance the quadratic tail from Lemma 6(iv) is negligible
also against log(2+|t+u|). The poles cost O(1) by that lemma
at t+y/2±i/2. Choose C1 so the main error is <V/4 after
increasing C. The prime-power sums have length Z=exp(2πΔ)
and coefficients, with n^(-1/2-it) removed, bounded by
       C2 Λ(n) [min(|y|,1/log n)+1/Δ].
The square-prime terms have absolute sum O(R): for the part
with log p<=1/|y| sum |y| log p/p, above that sum 1/p up to
sqrt Z by Mertens, and the 1/Δ term costs O(1) by Chebyshev.
Higher powers cost O(1). The prime coefficients have sum of
squares weighted by 1/p of size O(R), by the same split using
sum_{p<=x} (log p)^2/p << log²(2x). This bound uses the
interval Fourier transform in Lemma 6(iii), not a global
loglog T variance estimate.

For n0=floor(c V), c>0 sufficiently small in terms of C1,
Z^n0<=T^.4. The ordinary Dirichlet polynomial mean square
applied to the n0-th power gives the normalized 2 n0 moment
<=C3 n0! (C4 R)^n0. Indeed grouping prime products gives the
factor n0! by unique factorization. The mean-square inequality
at length <=T^.4 follows directly from integrating unequal
frequencies and the harmonic sum, without a sampling log.
Markov, for both majorant and minorant, yields
          Pr(|D_y|>=V) << (C5 R/V)^n0 << exp(-c' V log V)
for V>=C R² (increase C). This proves (2) by tail integration:
above max(C R²,C6 k/log(2+k)) divide into doubled ranges;
the exponential then dominates the kth powers geometrically.
All constants here are absolute; no bound at a prescribed
threshold below the Selberg bandwidth constraints was used.

## 2. Integrate the moment, not its exponential

Put η=v/L, σ=1/2+h/L. As in SharpMirrorMovingRatio (5),
 J(y)=1/2 log(((h/L)^2+y²)/((h/L)^2+(y-η)²))
gives
 log |ζ(σ+it)/ζ(σ+i(t+η))| =
         -int_{|y|<=L^5} J'(y) D_y(t) dy + O(1).
Indeed the completed ξ product gives the kernel against dN,
its smooth dM increment cancels the archimedean factors, and
the integration by parts tail is O(1) since |η|<=L^(b/2).
These estimates are uniform for t>=T/L^5, h/L=o(1).
The derivative has total mass in absolute value
        O(1+log(1+|v|/h)) <= C7(1+b log(2+|v|)).
Also
   int |J'(y)| log²(2+L|y|) dy << log³(2+|v|):
up to scaled distance L|y|<=4(1+|v|) use total variation;
beyond, |J'(y)|<=C |η|/y² by the mean value theorem.
Use Minkowski with (2) before taking any exponential. For
Z0 the logarithm of the equal-real-part ratio this gives
  ||Z0||_k <= D + A k/log(2+k),
  D=C8 log³(2+|v|),    A=C8(1+b log(2+|v|)).
The constant C8 is absolute, independent of sufficiently small b.
In the series for E exp(6|Z0|), use (x+y)^k<=2^k(x^k+y^k)
and k! >=(k/e)^k. The D part costs exp(12D), the other
terms are bounded by (12 e A/log(2+k))^k. For k>exp(24 e A)
they sum to O(1); below this cutoff their sum is at most
exp(exp(C9 A)) with an absolute C9. Choose b so small that
C9 C8 b<1/3. Thus the sixth moment is
             << exp(O(1+(1+|v|)^(1/3))).
Finally |ξ(1/2+it)|<=|ξ(σ+it)| by the paired zero product
under RH. Undoing the gamma and polynomial factors by Stirling
costs exp(O(h)) in modulus. This proves (1); reflection gives
the same result for negative t with either sign of v.
