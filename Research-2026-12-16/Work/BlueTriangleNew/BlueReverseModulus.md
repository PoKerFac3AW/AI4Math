# Log-free remainder in the inverse bridge

Supplement to BlueReverseCoprime section 3. Ordinary RH.
The error in its (1) can be replaced by O(X).

Indeed write J(R)=int_0^R F(t)F(R-t) dt and let 0<h<=R, R>=1.
The uniform modulus
  |J(R+h)-J(R)| << R^2 (h/R)^(1/3)                               (1)
follows by applying Cauchy on [0,R+h] using the zero extension.
The first factor has L2 norm O(R) by Cramer. For the second,
when h>=1, the L2 norm of F(x+h)-F(x) over [-h,R] is
  << sqrt(R h) (1+log(R/h)).
For x>=0 use the two possible integer window lengths floor(h)
and ceil(h), and the RH window estimate of BlueMirrorAssembly
section 1 (with the indicated zero-start prefix convention).
The crossing-zero part costs O(h) by Cramer. If h<1, each jump
of F appears on an interval of length h, disjoint up to endpoints.
The norm is O(sqrt(h R log(2R))) by the second moment of Lambda,
again giving (1). The displayed integer window estimate also
applies with an upper cutoff 4R and taper identically one on the
needed positive indices.

Because J is the exact primitive of S, integration by parts gives
  |I(R+h)-I(R)| << (h/R)^(1/3).
Here use (1) on the endpoint difference and J(y)<<y^2 for
the weight derivative and change of denominator. In section 3,
after subtracting I(Z), split each doubled block k~K, K<=Z,
into O(K^(1/8)) intervals of length at most 2 K^(7/8).
Freeze I(Z/k)-I(Z) once per interval at cost O(K^(-1/24))
over the whole block, by this modulus and the harmonic weights.
The frozen values are O(1+log K) by section 3. Partial summation
and RH Mertens give O(K^(-1/4)) for the sum of mu(k)/k on
each interval. The block total is therefore
  << K^(-1/24) + K^(-1/8) (1+log K),
summable on doubled scales. Together with sections 1 and 2 this
gives the claimed O(X) bound. No estimates for the G_ab core
are added by this improvement.

