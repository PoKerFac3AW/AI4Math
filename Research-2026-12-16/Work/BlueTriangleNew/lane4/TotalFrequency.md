# Exact total-frequency test in the forward branch

Paper identity. Complements RatioMatched.md. Assume x,y>0. For real r,
the EulerModulus kernel satisfies
 integral_R W(t,r-t) x^(-it) y^(-i(r-t)) dt
   = 2 pi x y integral_0^{K/(x+y)} z^(1+ir) log(zx) log(zy) dz.              (1)
In fact, Fourier-transform the simplex expression for W at fixed r
in the difference coordinate d=u-v. Its inverse at d=log(x/y) sets
v=log(zy), u=log(zx); the original hard boundary becomes z(x+y)<=K.
The sliced integral is continuous as a function of d by dominated
convergence locally (the negative tail is exponential), integrable by
the L1 norm of the simplex kernel. The Fourier transform in t is also
integrable by Stirling since t and r-t have opposite signs in both
far tails at fixed r. Thus ordinary Fourier inversion is sufficient.
With a multiplier h(t)h(r-t), h smooth compactly supported, write
h(t)=integral hcheck(a) exp(ita) da using angular normalization
hcheck(a)=(2 pi)^(-1)integral h(t) exp(-ita) dt. The exact expression
is the average of (1) with x,y replaced by x exp(-a), y exp(-b)
against hcheck(a)hcheck(b) da db. This includes h=p w(./T). Fubini
holds by absolute integrability in t and the two Schwartz weights.
No replacement by a diagonal or by a conjugate square is justified.

For the sharp version set Z=K/(x+y), A=log(Zx), C=log(Zy), d=2+ir.
The right side of (1) is
  2 pi x y Z^d [ A C/d - (A+C)/d^2 + 2/d^3 ].
Hence the remaining oscillation is precisely exp(ir log(K/(x+y))).
There is no angular oscillation left for equal x+y.

To quantify the issue, fix two smooth arithmetic blocks of sizes
comparable to K, and write f(t),g(s) for their forward transforms
as in RatioMatched (3) times bounded cutoffs h. Under RH these are
O(K^(-1/2)) for |t|,|s|<=T. For 2<=r<=2T,
 |integral_R W(t,r-t) f(t) g(r-t) dt| << K L^2 / sqrt r.
On 0<=t<=r the gamma bound is
O(K^2 L^2 sqrt((1+t)(1+r-t))/(1+r)^(5/2)); outside, the exponential
decay in distance from [0,r] gives the same integral estimate.
Integrating this majorant over r~R costs K L^2 sqrt R. It is the
cost of the bound, not a lower bound for the true integral. RatioMatched
(2) avoids this power by estimating on frequency boxes before taking
absolute values. For M,R comparable this still costs K L^2 per dyadic
pair and O(K L^3) over matched scales. Formula (1) does not cure the
remaining logarithm. It identifies the radial prime correlation that
a stronger use of the total-frequency method would have to control.

