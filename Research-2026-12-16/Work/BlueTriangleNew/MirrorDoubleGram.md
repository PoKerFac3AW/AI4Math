# A second Gram estimate on the mollifier: an unconditional hybrid density lemma

Paper argument. This is a separate analytic input, not needed for the
19/24 peak cutoff. No novelty claim is made. Use Q>=4,
sigma=1-delta, 0<=delta<=delta0<1/4. Count zeros beta>=sigma,
|gamma|<=Q/d, with multiplicity, of primitive Dirichlet characters
of conductor d. One has the following uniform bounds with loss
Q^epsilon, NOT log-free:
 * for all d<=Q combined, << Q^(A2(delta) delta + epsilon),
      A2(delta)=2(2/3+1/(3(1-4delta)))/(1-2delta);
 * at any fixed d<=Q, << Q^(B2(delta) delta + epsilon),
      B2(delta)=2(1/2+1/(6(1-4delta)))/(1-2delta).
The constants may depend on delta0,epsilon only.
For delta=.1 these exponents before multiplying by delta are
55/18 and 35/18; as delta tends to zero they tend to 2 and 4/3.
The epsilon loss remains and cannot be discarded in that limit.

## 1. Parameters and two Gram estimates

Keep the detector construction of MirrorWeylDetector (MWD), based
on the contour idea of Pintz https://arxiv.org/pdf/1804.05552
and the hybrid Weyl bound of Petrow--Young
https://arxiv.org/pdf/1908.10346 Theorem 1.1. First take d>1.
Let C=2 for a group D<d<=2D<=2Q, D>=1, in the combined case,
and C=1 for just one fixed conductor. The conductor-height
product for a single row is O(Q), for any quotient character
at the difference height O(Q^C) (at fixed d the modulus is d).
Let J be the number counted in this group. Put
 u=C/(3(1-4delta)),
 z=(1/3+C/6+u/2)/(1-2delta),
 U=Q^(u+h),   Z=Q^(z+3h),
where h>0 is a sufficiently small fixed number. Note
             z-(1/3+u)=2delta/(3(1-2delta))>=0.
All Q^o(1) notation here means losses bounded by C_eta Q^eta
for every fixed eta>0; the other parameters are fixed as above.

For rows indexed by all J zeros, the MWD tail Gram argument
gives, with a_n=sum_{m|n,m<=U}mu(m),
 sum_rho |sum_{n>U} a_n chi(n) n^(-rho) exp(-n/Z)|^2
     << Q^o(1) [Z^(2delta)+J Q^(C/6) U^(-1/2+2delta)].              (1)
Indeed with the same smooth cutoff on the rows all terms below
U disappear against the coefficients. On each dyadic N>=U/4
the shifted Gram entry is O(Q^(C/6+o(1)) N^(-1/2+2delta))
apart from poles and with rapid decay beyond Z. Identical primitive
characters alone give poles; here use O(N^(2delta)) times rapid
decay in ordinate difference and the unit-interval zero count.
Summing such terms over N may cost O(log Q) even at delta=0,
which is allowed. The coefficient norm squared is log-power bounded.
This proves (1) uniformly in delta.

The additional point is that for EVERY real v,
 M(s,chi)=sum_{m<=U} mu(m) chi(m) m^(-s)
satisfies on the same set of rows
 sum_rho |M(1/2+i(gamma+v),chi)|^2
     << Q^o(1) [ U + J Q^(C/6) sqrt(U) ].                          (2)
To see this take coefficients mu(m) 1_{m<=U} m^(-1/2-iv), with
squared norm O(log(2U)). Take rows
      chi(m) m^(-i gamma) W(m/U)
where W=1 on [0,1] and is smooth supported on [0,2] on the
nonnegative half-line. Thus the common shift v is entirely in
the coefficients. The Gram entries have a smooth cutoff W^2,
not an abrupt one. Partition dyadically from N~1 to N<=4U.
For rho_i,rho_j the sum at scale N is
  sum_m (chi_i conjugate(chi_j))(m) m^(-i(gamma_i-gamma_j))
              W_N(m/N)
with smooth weights supported on [1/2,2], uniformly bounded
derivatives of every fixed order. Shift its Mellin integral to
1/2. Petrow--Young gives a nonresidue bound
O(Q^(C/6+o(1)) sqrt(N)), also for an imprimitive quotient by
bounding the omitted Euler factors by the divisor function of
its modulus. The height displacement along the integral costs
a polynomial absorbed by the rapid Mellin decay. As in (1),
there is a pole only for identical primitive characters and it
costs O(N/(1+|gamma_i-gamma_j|)^2); its absolute row sum is
O(N log(2Q)). Dyadic summation and the Gram row bound prove (2).
Both statements are valid for multiple copies of any zero.

## 2. Absorption

Write B(rho) for the full sum in (1), now INCLUDING n=1 and
all n>=2. The intervening 1<n<=U terms vanish. Shifting the
detector contour to 1/2-beta exactly as in MWD (3) gives
 |B(rho)| << Q^(1/6+o(1)) Z^(-1/2+delta)
         int_R exp(-|v|) |M(1/2+i(gamma+v),chi)| dv.
Gamma has no pole on the new lines, and the zero cancels the
pole at zero on shifting. By Cauchy in v and (2),
 sum_rho |B(rho)|^2
    << Q^(1/3+o(1)) Z^(-1+2delta) [U+J Q^(C/6) sqrt(U)].           (3)
Now B(rho) minus its tail equals exp(-1/Z), so J is bounded by
a constant times the sum of (1) and (3). The two J coefficients
are power-saving:
   Q^(C/6) U^(-1/2+2delta) = Q^(-h(1/2-2delta)),
   Q^(1/3+C/6) sqrt(U) Z^(-1+2delta) = Q^(h/2-3h(1-2delta)).
Choose the o(1) allowances smaller than both fixed savings. The
other term Q^(1/3) U Z^(-1+2delta) is at most Z^(2delta), by
z>=1/3+u. Hence J<<Q^(2delta z+O(h)+o(1)). Taking h small and
summing the O(log Q) groups if needed proves the stated bounds
for nonprincipal primitive characters.

## 3. The zeta conductor, without RH

For d=1 and |gamma|<log^2 Q the unit zero count alone suffices.
Above this height repeat the fixed-conductor argument with
C=1, retaining only rows there. The Gram estimates hold by the
same reasoning (zeta on the critical line obeys the needed Weyl
bound). The extra pole encountered in the detector shift is at
s=1-rho. Its residue is bounded by
     O( Z^delta (1+log U) exp(-|gamma|) ),
using Stirling and |M(1,1)|<=1+log U. This is negligible even
after summing trivially over all such zeros. Thus the fixed-
conductor bound holds for zeta as well. Since B2<=A2 this also
covers its contribution to the combined statement. No Riemann
hypothesis or principal-character cancellation was assumed.

