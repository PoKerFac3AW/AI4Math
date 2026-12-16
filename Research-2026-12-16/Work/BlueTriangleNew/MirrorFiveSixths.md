# The smooth common-factor cutoff at 5/6 plus epsilon

Paper consequence of MirrorFordCutoff (MFC), not an unrestricted proof.
Assume ordinary RH. Fix any 0<eta<1/12. In the exact same globally
averaged smooth set-up as MFC with NO hard interior denominator cuts,
the combined contribution of
                 G>=exp(L^(5/6+eta))
is O_eta(X exp(-L^(.5+eta))), where L=ceil(log(2X)).
The estimate is for the ENTIRE corresponding common-factor piece of the
middle square, before a separate q,q' or lcm cut. In particular it does
not bound the small common factors. These are the quantitative changes
needed to justify the smaller threshold.

## 1. Adaptive shift and the smooth positive moment

Keep all MFC smooth frequency and denominator cutoffs, and its notation.
For T<exp(L^.80) use the original three-line argument of MFC section 2,
with its original epsilon=L^(-.21). It costs, relative to X, at most
 exp(O(L^.80 log L+L^.79))/sqrt G,
sufficient. The residue conditions are unchanged. For larger T put
 H=log T,    epsilon=H^(-1/2+eta),    sigma=1/2+epsilon,
 k=1/(1-eta),   p=1/eta,     1/k+1/p=1.
The shifts may depend on the dyadic T since the G,U,V,Y1,Y2 boxes
have already been fixed. In particular all heights obey
 L^.80<=H<=O(L). The crude polynomial-height contour and Gevrey
tail estimates MFC (5) are unchanged since log(1/epsilon)=O(log L).
The goal is exactly MFC (7) with this new sigma.

Write Z=T L^C4, W0=exp(H/(log L)^2). At |w|<=L^(C3+3) retain the
trivial O(B) sum bound, using B<<T as in MFC. Its integral costs
at most T B exp(O((log L)^2)). On the remainder, Mellin inversion
and shifting to real part 1/2 give
 ||sum_n f(n/B) (n/B)^(i(w+b))||_(2p)
     <<_eta sqrt B (Z L^C_eta)^(1/(2p)) + O(X^-10)
for the outer region up to Z. Indeed Harper,
https://arxiv.org/abs/1305.4618 , gives the RH bound
 int_{-V}^V |zeta(1/2+it)|^(2p) dt <<_p V log(2V)^(p²)
for fixed p, V>=2, by dyadic summation. Apply Minkowski on the
shifted contour as in MFC, expanding the height to Z+|b|+|v|+2.
The Mellin decay is uniform for the fixed smooth Gevrey profiles
and absorbs any fixed p-dependent logarithms. The pole contributes
O(X^-10) by the same Gevrey tail as there (choose C3 sufficiently
large). For each part of this outer region with |w|<=W0 the crude
reciprocal (5) is exp(O(H/log L)), so
   int_{|w|<=W0} |1/zeta(sigma+iw)|^(2k) dw <<_eta T.
For W0<=|w|<=Z use Bui--Florea,
https://arxiv.org/pdf/2302.07226 Theorem 1.2 (1.3) with this k.
Its shift lower bound on each dyadic height W holds: for every
fixed C,
 (log log W)^C (log W)^(-1/(2k))
  <<_C (log L)^(C+2) H^(-1/2+eta/2) = o(epsilon).
The auxiliary ratio log(1/epsilon)/log log W is bounded. Thus the
negative 2k moment is O_eta(Z L^C_eta). Holder applied to the square
of the numerator and the reciprocal square proves MFC (7), with an
eta-dependent constant. No estimate of a small translated subinterval
of a much larger height was used.

## 2. Tracking the reciprocal-phase gain at the actual height

For the finite g kernel use Suzuki,
https://arxiv.org/pdf/1811.02556 Lemma 3, unshifted reciprocal phase.
On n~N with reciprocal scale Q comparable to T, the parameter in
that lemma is Q N, not Q. By differencing prefixes its bound is
  << N [ exp(-c (log N)^3/(H+log N)^2) + 1/T ].
There is no logarithmic twist in MFC section 3. For the small
progressions there, log N>=.4 log G. Put B0=L^(5/6+eta).
The saving exponent in this bound is at least a fixed constant times
             S=min(H, B0, B0^3/H²).
The large divisor and long progression losses in MFC (8) also permit
this saving. Absorb tau(m1 m2) by the harmonic m1,m2 averages as in
MFC; do not replace it by a pointwise X^o(1). Likewise the exceptional
Euler products in MFC (6) cost at most exp(O(sqrt L+log L)) with the
new epsilon. The remaining scale loss from the two shifted lines
is exp(O(L epsilon)). For clarity the decisive comparisons are
   H/(L epsilon) >= L^(.20-.80 eta),
   B0/(L epsilon) >= L^(5/6+eta-.60-.80 eta),
   (B0³/H²)/(L epsilon) >> L^(2 eta).
The last uses H<=O(L). Also S>>L^(.5+3 eta) in this eta range.
Consequently all losses, including the log powers from variations,
the numerator estimates and all dyadic boxes, are absorbed with the
advertised margin. This proves the result. The argument does not
pass to eta=0 or to high translations arising from unsmoothed
monomial jumps; those would require additional estimates.

