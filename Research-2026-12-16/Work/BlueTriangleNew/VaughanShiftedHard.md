# Restoring a hard Lambda endpoint by a common logarithmic shift

Under ordinary RH, keep the assumptions of VaughanSupercriticalMixed
with V_s=H exp(J-s), and additionally V_s<=M^2 for all s.
For a single shared real tau in [-1,0], use the ORIGINAL HARD cutoff
 v_{s,tau}(r)=Lambda(r) 1_{r<=V_s exp(tau)}
instead of a smooth weight. Keep the same linearly averaged Mobius
cutoff at each s. With normalized averages over the grid and tau:
 average_{s,tau} |B(f,f)-B(T_{s,tau},T_{s,tau})|
       << K sqrt(L) (1+J)^(3/2) << K L.                                (1)
In fact each mixed term has this RMS bound, and the first square is
controlled in L1. The choices with total signed error O(K L) have
measure at least 1/2 for a suitable constant. This permits
h=log_K H up to 3/4 minus a fixed margin: for h>=1/2 choose s
strictly between max(0,log(H/M^2)) and min(log(H)/2,log M) with
fixed power gaps and choose U0 smaller. It is not a bound for every
individual hard endpoint. The proof always fixes K.

## 1. Mellin in the boundary shift only

Use w of VaughanSupercriticalMixed and set
 rho(v)=1_{v<=0}-w(exp v).
This function is compactly supported with bounded variation. With a
fixed smooth compact positive-axis chi equal to one on [1/(2e),1],
the hard weight is the sum of
 w(exp(-tau) r/V_s) and chi(r/V_s) rho(log(r/V_s)-tau).
The smooth weights have the preceding bounds uniformly. For the
second summand we can enlarge the squared integral to all real tau.
By Plancherel in tau it suffices to estimate the corresponding
shell transform for
  chi(r/V_s) (r/V_s)^(iu)
against du/(1+u^2), as the modulus of the Fourier transform of rho is
O(1/(1+|u|)). Reversal of u has no effect. The jump conventions are
immaterial for this averaging result. For |u|>K^100 the trivial
polynomial coefficient bound makes the integral negligible.

Denote this new shell transform of the convolution with z_s=lambda_s*1
by G_s(u). We will prove
 int E[G_s(u)] du/(1+u^2) << K (1+J)^2,                                 (2)
 int E[average_s h_s G_s(u)] du/(1+u^2) << K (1+J)^3/L,                 (3)
for arbitrary average_s |h_s|^2<=1, where E[ ] takes the squared
normalized shell norm of the displayed transform. By duality at each
u (one may choose h_s separately at each u using the bounds below),
the squared mixed products averaged over s and integrated in u cost
O(K^2 L (1+J)^3). This last assertion will also be verified separately
for the pole terms, where the integrated estimates must not be used
to interchange a supremum and integral.

## 2. Shifted ordinates and their sample bound

For n=yr in the interior support, y is comparable to K/V_s and
K/y is bounded below by a fixed power of K. In the smooth explicit
formula for r carry its twist into the Mellin exponent, leaving chi
untwisted. A zero 1/2+i gamma then contributes at t=gamma+u instead
of gamma and supplies the extra scalar V_s^(-iu).
Exactly as before only c0 M<=|t|<=C0 M is stationary. Uniform rapid
errors for |u|<=K^100 follow by shifting to a fixed sufficiently
negative half-integer: on that line the log derivative is O(log(2+
|Im s|)) by the functional equation, while the Mellin transform
decays rapidly outside the translated stationary window. The number
of shifted zeros per unit interval on that window is O(L).
Real poles, including trivial zeros crossed in this shift, are treated
separately below.

For completeness, the rational sampling upper bound is still
 O(M L sum |c_x|^2)
on c0 M<=|gamma+u|<=C0 M for Q(t)=sum_{x=a/b} c_x x^(it),
a<=A,b<=B, AB<=M^(1-epsilon). Use Guinand-Weil as in
VaughanSignedSampling with weight sinc(f(t+u)/M)^8 at the original
ordinate t and polynomial Q(t+u), choosing fixed small f. The
archimedean majorant translated by -u has cost O(M L sum |c_x|^2)
by separation, since log(2+|t|) is bounded by O(L+log(2+|t+u|/M)).
On exact prime ratios the extra phases have modulus one, so the
same Schur estimate applies. The two pole evaluations, not killed
by this weight, are O(AB L sum |c_x|^2) by Cauchy:
  (sum_{a,b} a/b sum_{a,b} b/a)^(1/2) << AB log(2AB).
This suffices. The unweighted continuous integral over the same t
window (with Lebesgue measure instead of the zero count) costs
O(M sum |c_x|^2) by the identical sinc majorant and separation.

The proof of VaughanSupercriticalMixed now works verbatim on the
zero contributions, including x derivatives and the common Fourier
modes, with chi replacing w. The h_s V_s^(-iu) still have normalized
squared mass one. This gives (2),(3) for this part even pointwise
in u in the allowed range. In particular duality can be used at
each u before integrating.

## 3. The pole and trivial zeros

For a real residue at sigma=1,-2,-4,... the height is t=u. If not
in the stationary window its transform is rapidly small. Otherwise
it has the same expression as one ordinate in section 1 of
VaughanSupercriticalMixed, with the extra factor V_s^(sigma-1/2)
in modulus and smooth weight chi(v) v^(sigma-1/2); indeed
(Kx/y)^(sigma-1/2)=V_s^(sigma-1/2)(Kx/(yV_s))^(sigma-1/2).
For each s, Plancherel in m therefore costs at most
  O(K V_s/M) integral_{supp b} |P_{s,sigma}(x,u)|^2 dx
for the squared shell norm, using V_s>=1. Here P is the previous
short rational representation with the modified smooth weight.
There are only a fixed number of residues. On |u| comparable to M,
the continuous sampling estimate above and equation (5) of the
preceding paper give
 int_{|u| comparable to M} |P_{s,sigma}(x,u)|^2 du
       << M (1+J)^2/L^2
uniformly in x, including the power-saving stationary-phase error.
Hence these residues cost O(K (V_s/M^2) (1+J)^2/L^2) after integrating
with du/(1+u^2). This is within BOTH budgets by V_s<=M^2, even for
the average weighted by arbitrary u-dependent h_s: use Cauchy on s
before integration to dominate by the unweighted average of squared
norms. This handles the pole issue without a hidden uniformity
assumption. It proves (2),(3) and their stated dual consequence.

## 4. Assembly

Returning by Plancherel in tau, the mixed products with f thus have
RMS O(K sqrt(L)(1+J)^(3/2)), including the smooth parts. The first
square costs O(K(1+J)^2) on average by (2) and Cauchy, using the
same estimates for each profile. Now expand T=f-I. This proves (1).
For a collection of O(L) admissible shells with a common s grid, one
may sum (1) in absolute error and select the same s,tau across them,
with V_s varying by shell. No Lean verification of these analytic
estimates or bound on the remaining signed squares is claimed.
