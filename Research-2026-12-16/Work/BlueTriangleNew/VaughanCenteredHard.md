# Centered hard cutoff for the large-V end

Continue VaughanShiftedHard with no assumption V_s<=M^2. Keep the
same s grid, tau in [-1,0], V'=V_s exp(tau), and choose the following
Vaughan coefficient at each grid point:
 if V_s<=M^2, v(r)=Lambda(r) 1_{r<=V'};
 if V_s> M^2, v(r)=(Lambda(r)-1) 1_{r<=V'} + w(r/V').
This is an exact choice of v in the Vaughan identity on the interior,
not a statement that the two cutoffs are interchangeable in norm.
In the second case the hard cutoff is applied to the centered input
and only its unit background is smoothed. It removes the pole term
which obstructed extension of the first proof. Under ordinary RH,
estimate (1) of VaughanShiftedHard holds with this definition on ALL
fixed-power interior shells. As before the remaining signed square
has not been bounded.

## 1. Why centering is inexpensive here

Treat the s points with V=V_s>M^2. The convolution with the new v
differs from the fully smooth Lambda-weighted choice by
 sum_y z(y) sum_r (Lambda(r)-1) rho(log(r/V)-tau)
                                  b(yr/K) e(myr/K),
in the notation of VaughanShiftedHard. Restrict y to a fixed doubled
range y comparable with K/V, depending on the mask; more precisely
one may insert a fixed smooth compact positive-axis mask on yV/K,
equal to one for all terms with chi(r/V) nonzero and yr/K in supp b.
Here rho is zero outside a fixed interval, and chi of that paper
can be inserted without changing the displayed sum.

For the unit background replace sum_r by the integral in r at
a total pointwise cost O(K^epsilon K/V). Indeed the phase frequency
alpha=my/K is O(M/V)=o(1). On any interval of the real line
 sum_{r integer in interval} e(alpha r)-integral_interval e(alpha u) du
is O(1) uniformly in the endpoints and |alpha|<=1/2, by the geometric
sum and the bounded difference between (exp(2 pi i alpha)-1)^(-1)
and (2 pi i alpha)^(-1), with the usual limit at zero. Partial summation
costs only a fixed constant because the remaining weight in r has
bounded variation, including the jump. Use |z(y)|<<K^epsilon.
Moreover
 (K/V)^2/K=(K/V)/V=M U1 exp(-J)/V <= M^(-xi)
by U1<=M^(1-xi). Thus the error has squared shell norm O(K^(1-c))
for small epsilon. This remains true under normalized s averaging,
even with any weights of normalized squared mass at most one.

## 2. Pole removal

With the inserted chi, take the Mellin-Plancherel transform in tau
of the edge term exactly as in VaughanShiftedHard. The continuum
unit integral just introduced is precisely the residue at s=1
of the twisted explicit formula for the Lambda sum, including its
scalar phase. They cancel identically at each u. For the extension
of the tau integral to the whole line use the difference between
the Lambda sum and that continuum integral, always with chi in both;
one does not need a quadrature estimate outside [-1,0].
The nontrivial zeros have the same bounds as before. The finitely
many trivial zeros now carry V^(2 sigma-1) in the squared norm in
place of the crude V used for the pole. With sigma<=-2 this is
at most 1, so all the earlier budgets hold unconditionally on V.
The remainder after shifting the explicit formula is power saving.
The auxiliary mask in y above can equivalently be absorbed into
the smooth factor in x=yr/K and v=r/V, since yV/K=x/v,
which has bounded derivatives on this compact positive support.

Use the preceding L2 duality argument on the boundary and the
uniform smooth estimate on the smoothed part. For either subset of
the s grid one can insert its indicator in the weights while keeping
the original normalization. Combining the two estimates gives
 average_{s,tau} |B(f,f)-B(T_{s,tau},T_{s,tau})|
      << K sqrt(L) (1+J)^(3/2) << K L.
This is a paper bound at fixed K for a specified family of exact
decompositions, not an unconditional assertion for all hard cutoffs.
No Lean verification of the analytic estimates is claimed.
