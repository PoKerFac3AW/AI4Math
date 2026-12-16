# Mixed signed Gram: only moderate amplitudes are needed

Ordinary RH; paper proof, not Lean. In DirectVaughan take the positive
part of phi supported in [1,2]; reverse signs and conjugate for the
negative half. Let K^delta<=M<=K^(1-delta), H=K/M, L=log K.
Use lambda,U0,U1 of VaughanWholeFirst. Require fixed margins xi>0,
 U1<=H K^(-xi),    Y=U1 V<=K^(1/2-xi).
This includes h=log_K H at and above 1/3 with a fixed gap below 1/2.
Take alpha=lambda*Lambda_{<=V}, c=alpha*1, f=Lambda-1 and
C_b=sum_{b|d} alpha(d)/d. The first term I differs from -c by negligible
shell transform by Poisson (U1<<H), so the same statements apply to
B(f,I) after changing its sign.

## 1. Formula at the zeros

Write b1,b2 for the smooth interior masks on f,c and F(x)=b1(x)b2(1-x).
If Y<H/2, S_c is rapidly small by Poisson; otherwise H<=2Y.
Freeze the profile of the second side as in MixedConductor section 1:
the shift n+dj-K contributes O(K^epsilon H^2) in the error. Its
Schwartz weight W(u)=integral phi(v)e(vu)dv allows Poisson in j.
The constant in f was negligible before freezing. Hence
 B(f,c)= H sum_{d<=Y} alpha(d)/d sum_{k>=1} phi(H k/d)e(-K k/d)
                sum_n Lambda(n) F(n/K) e(k n/d) + O(K^epsilon H^2).

For positive t put u=t/M, v=Hk/d. In the explicit formula for n
only zeros 1/2-it with c0 M<=t<=C0 M survive up to rapid errors:
the other transforms are nonstationary, including the pole, and the
contour can be shifted to an arbitrarily negative half-integer.
The phase is 2 pi M v x-t log x, with critical point x0=u/(2 pi v).
Define
 A(u,v)=phi(v) sqrt(2 pi/u) sqrt(x0) F(x0),
 Omega(t)=exp(i pi/4+i t(1-log(K u/(2 pi)))),
 Q(t)=H sum_{(a,b)=1,b<=Y,a>=1} C_b e(-K a/b) (H a/b)^(it)
                                           A(t/M,H a/b).
Stationary phase as in VaughanLongCofactor and combination of equal
frequencies k/d=a/b give
 B(f,c)=-sqrt(H) sum_{c0 M<=gamma<=C0 M} Omega(gamma)Q(gamma)
          +O(K^(1-kappa))                                             (1)
for some fixed kappa>0. Gamma is a positive ordinate with multiplicity
by symmetry. The uniform remainder per zero and fraction before its
arithmetic coefficient is O(sqrt(H)/M). Total absolute arithmetic
weights are O(K^epsilon Y) since each contributing d has O(d/H)
admissible k. Thus the total remainder costs O(K^epsilon sqrt(H) Y L),
a power saving. The negative sign comes from the explicit formula.

## 2. Only a moderate band survives

On the same ordinate range
  sum_gamma |Q(gamma)|^2 << M H L^2.                                  (2)
Separate u,v in A by a smooth Fourier expansion on a larger fixed
box with compact cutoffs and summable weights. The rational box in
VaughanSignedSampling has product of side lengths O(Y^2/H)
<< M K^(-2 xi). The squared coefficient mass in each normalized mode
is O(H sum b |C_b|^2)=O(H L) by VaughanWholeFirst and the O(b/H)
count of numerators whenever nonempty. Sum the sampled norms,
not the thresholds. This proves (2) for the FULL Q.

The contribution to (1) from |Q|<=sqrt(H) costs O(K L) by counting
zeros. For |Q|>=sqrt(H)L use |Q|<=|Q|^2/(sqrt(H)L) in (2) to obtain
O(K L) again. Thus, still on the specified height interval,
 B(f,c)=-sqrt(H) sum_{sqrt(H)<|Q(gamma)|<sqrt(H)L}
                           Omega(gamma) Q(gamma) + O(K L).             (3)
The unrestricted Cauchy estimate is O(K L^(3/2)). The unresolved
task here is a signed estimate of moderate values, not an upper
bound for a few exceptional peaks.

## 3. Power gap from maximal coherence of the real coefficients

Uniformly on this height interval |Q(t)|<<Y K^(-tau) for some tau>0.
This need not reach the moderate range. To see it open d=xr, x<=U1,
r<=V, with lambda(x)Lambda(r). For d~D, D>>H, fix x and k~D/H.
The r length R=D/x is >>K^xi. The phase in radians is
 -2 pi K k/(x r) - t log r,
with reciprocal parameter comparable to M. The smooth factor after
extracting H/D has bounded total variation. We verify a uniform
O(R K^(-tau0)) Lambda-weighted sum on arbitrary subintervals of r~R.

Use Vaughan at R^.1 on Lambda(r), as in lane1/LowProductAnnulus
section 2. In Type II with r=mn and both lengths >>R^.1, take
Cauchy in m. The m logarithm cancels exactly upon differencing
n,n'. Pairs closer than their length times K^(-delta/4) cost a
power-saving fraction; otherwise the differenced reciprocal phase
has parameter >>K^(3 delta/4) and O(K). The elementary reciprocal
estimate of that section applies since m has length a fixed power.

For the free Type I variable z~Z, Z>>R^.8, the phase has the form
 -A0 Z/z - t log z,  A0 comparable to M.
When M<=Z^1.5 discard the interval where |t-2 A0 Z/z|<M K^(-delta/8);
it has length O(Z K^(-delta/8)). On the complement split the scaled
second derivative into dyadic ranges. The second derivative test costs
 O(log K (sqrt M + Z K^(delta/16)/sqrt M))
besides discarded points, giving a power saving.
When M>Z^1.5 set j=ceil(2 log M/log Z). For orders i+2 with i=j,j+1
the scaled derivatives, up to signed factorials, are
 t-(i+2) A0 Z/z.
Their difference has size comparable to M. By monotonicity split
into O(1) intervals, choosing on each an i for which the derivative
has modulus comparable to M/Z^(i+2). Use i successive differences
with shifts up to R0=floor(Z (Z/M)^(1/i)); R0 lies between constant
multiples of Z^.5 and Z^.95. Excluding shifts below R0 Z^(-1/(4i))
costs a power-saving fraction. The resulting absolute second derivative
is between constant multiples of Z^(-5/4) and Z^(-1), by integrating
the derivative of order i+2 on each valid intersection interval.
The normalized van der Corput iteration and second derivative test of
the cited section now give a power saving. Absorb a log weight by
partial summation. The orders are bounded in terms of xi and delta.

Finally restore H/D, sum O(D/H) k values and sum R=D/x over x,
absorbing logarithms into a smaller power saving. This proves the
claim. Formula (3) explains why this gain alone does not establish
the desired mixed bound or address the full Type II square.
