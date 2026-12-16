# The upper bands at sparse centers: actual sharp input, not GCD pieces

Paper consequence of ActualConductorAmplification (ACA) and
BlueMirrorAssembly (BMA), under ordinary RH only. Fix
  77/107 < r < 1,     L=ceil(log(2X)),    A=X^(r-1),
where X is a large integer. Use BMA's exact tapered centered
Mangoldt P, t=exp(-1/X), e(x)=exp(2 pi i x). Put
  V(N)=int_{|alpha|<A} P(alpha)^2 e(N alpha)/(1-t e(-alpha)) d alpha.
For reciprocal centers N_u=floor(XU/u), U<u<=2U, U>=X^r,
  S(N_u) = exp(N_u/X) V(N_u) + O_r(X L^2)                         (1)
outside at most O_r(U X^(-c)) exceptions, with c=c(r)>0. In fact
the RMS of the difference on the left of (1) is O_r(X L^2), so
every signed average with coefficients bounded by one also has
this bound. The same statement holds over all integers in [X/2,X]
with O_r(X^(1-c)) exceptions. No bound for V itself is asserted:
the upper bands alone are removed and this is NOT pointwise
control of the removed part at X. We retain the full square,
not the coprime model or any individual signed regularization.

## Uniform discarded terms

For every 1<=N<=X the weighted coefficient extraction in BMA
section 1 gives S(N) after multiplication by exp(N/X), with the
same O(X L^2) error for replacing the original taper by P: the
upper ramp still begins above N and the lower-ramp error uses
only |e(N alpha)|=1. Likewise the region 1/L^2<=|alpha|<=1/2
costs O(X L^2) by BMA section 1: on the two endpoint tapers
the shifted-prime upper sieve bounds each dyadic box of length
m<<L^2 by O(X m(L+m)) in squared norm. Dividing by m and
summing dyadically yields O(X(L log L+L^2)).

Choose 1-r<theta<30/107. The part of A<=|alpha|<1/L^2 on the
noncentral major arcs of ACA and their reflections also costs
O_r(X L^2) deterministically, by that paper's simultaneous
energy bound. Write E for the remaining region. Its real-space
signal is
  F(y)=int_E P(alpha)^2 e(y alpha)/(1-t e(-alpha)) d alpha.
On E, ACA gives |P| <<_r X^(1-theta/2) L^4; its central
exception |alpha|<=2 X^(theta-1) lies below A for large X.

## Bessel sampling without a spacing hypothesis on the rounded centers

On a doubled shell h<=|alpha|<2h inside E write F_h for the
corresponding integral (cut the last shell if necessary). By real
line Plancherel and J_X(P)<<X L^3, with J_X denoting BMA's
weighted spectral integral,
  int_R |F_h(y)|^2 dy
     << h^(-1) X^(2-theta) L^8 int_E |P|^2/|alpha| d alpha
     << h^(-1) X^(3-theta) L^11.
For a family of real points y_i separated by D, elementary
sampling gives
  sum_i |F_h(y_i)|^2 << (h+1/D) int_R |F_h|^2.
Indeed average |F_h|^2 on the disjoint intervals of radius
D/3 about the points, adding the integral of the absolute
derivative on them. Cauchy and Plancherel give the latter
at most 2 ||F_h||_2 ||F_h'||_2 << h ||F_h||_2^2.

Apply this first at y_u=XU/u with D=X/(4U); for the full
integer family take D=1, replacing U in the next display by X.
This yields
  Avg |F_h(y_u)|^2 << X^(3-theta) L^11 [1/U+1/(Xh)]
                  << X^(2-(r+theta-1)) L^11.
Sum over O(L) shells by Minkowski. Rounding the *whole* E signal
changes it pointwise by O(int |P|^2)=O(X L), since the multiplier
difference costs O(|alpha|) and cancels the denominator. This also
handles repeated rounded centers when U>X. Markov applied before
rounding proves (1), for example with c=(r+theta-1)/2. The bounded
factor exp(N/X) does not affect the conclusions.

