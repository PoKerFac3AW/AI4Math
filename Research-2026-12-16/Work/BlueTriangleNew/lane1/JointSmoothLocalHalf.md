# Joint d,e summation: the smooth local term to the half exponent

Under ordinary RH the smooth product version of SmoothLocalFifth has
a stronger conclusion, with no restriction on D1 D2 other than the
individual 1<=D_i<=K. Require K^delta<=M<=K^(.5-delta), 0<delta<1/4.
Take the full sum over d,e>=2, (d,e)=1, with coefficient one, and
 F_de(u)=integral b(v) b(u-v) chi1(D1 v/d) chi2(D2 (u-v)/e) dv,
with smooth cutoffs as there. Then the local term on the left of
SmoothLocalFifth (1) is
 O_eps(K^(.5+eps) M).
There is NO absolute value inside the d,e summation in this result.
The two complete smooth cofactor sums are essential here.

## 1. Euler factors at the correct joint contour

Use the exact series Z_A(s) of SmoothLocalFifth §1, A=de. Separate
 Z_A(s)=zeta(s) zeta(1+s)/zeta(2+2s) R_A(s).
For sigma=-1/2+eta, 0<eta<1/10, we claim that
 D(s,w,z)=sum_{d,e>=2,(d,e)=1} R_de(s) d^(-w) e^(-z)
extends from Re w,Re z>2 to Re w,Re z>=1+eta and satisfies
 |D(s,w,z)| <<_eta (2+|Im s|+|Im w|+|Im z|)^(2 eta).             (1)
Here e as a summation index denotes the second positive cofactor.
First allow d,e>=1. For p>2 and x=p^(-1-s), the factor in R_A
when p does not divide A is
 U_p=(1-1/(p-1)^2)(1+p x/(p-2))/(1+x);
when p divides A it is
 V_p=(p/(p-1))(1-p^(-s))/(1+x).
At 2 the two factors are 2^(1-s)/(1+x) and 2(1-2^(-s))/(1+x).
Thus the Euler product has local factors
 U_p + V_p [p^(-w)/(1-p^(-w))+p^(-z)/(1-p^(-z))].
On the indicated half-planes U_p=1+O(p^(-3/2)) and
V_p=-p^(-s)+O(1), uniformly, since |p^(-s)x|<=1.
Consequently dividing each local factor by
 (1-p^(-w-s))(1-p^(-z-s))
leaves 1+O_eta(p^(-1-eta)) for p>2, and a bounded factor at 2.
No division by U_p is made. The remaining product converges absolutely
and uniformly. The two extracted inverse zeta functions satisfy the
claimed bounds by RH, since Re(w+s),Re(z+s)>=1/2+2 eta.
The cases d=1 or e=1 have precisely the one-variable version of the
same product; d=e=1 is bounded. Subtraction proves (1).

## 2. Contour order and normalization

First shift s separately for each pair as in SmoothLocalFifth §2,
now only to sigma=-1/2+eta. There are at most K^2 pairs, all profiles
have uniform seminorms, and the residues at 1 and 0 remain rapidly
small by the frequency gap. On this line the common zeta quotient
is O_eta((2+|Im s|)^(1+eta)), by the functional equation, RH and
absolute convergence of the inverse zeta on Re(2+2s)>1.

For u on the fixed compact support of the convolution put
 L(u,s)=sum_{d,e>=2,(d,e)=1} R_de(s) F_de(u)/(de).
We have for every fixed j>=0
 |partial_u^j L(u,s)| <<_{j,eta} K^(2 eta)(2+|Im s|)^(2 eta).       (2)
Indeed let C_i(w)=integral_0^infty chi_i(x)x^(-w) dx/x.
It is holomorphic on Re w>0 and rapidly decreasing in vertical strips
strictly inside it, by repeated integration by parts. Mellin inversion
for both cutoffs, initially on Re w=Re z=2, gives a double integral
with factors
 C_1(w) C_2(z) D1^w D2^z D(s,1+w,1+z)
 times integral b(v)b(u-v) v^w (u-v)^z dv.
Both bases are positive and bounded away from zero on the support.
All initial exchanges converge absolutely. Move w,z to real part eta
using (1), with no poles crossed; the formula for D is holomorphic
throughout these strips. Derivatives cost only polynomial vertical
growth, absorbed by the cutoff transforms. This proves (2).

Finally the remaining Mellin integral in u against W(u)u^(s-1)
is bounded by
 O_{B,eta}(K^(2 eta)(2+|Im s|)^(2 eta) M^-1 (1+|Im s|/M)^(-B)),
by integration by parts in log u using (2) and the Schwartz envelope
of W. The common factor K^(1+s) costs K^(.5+eta). Integration in
Im s and choosing eta sufficiently small in terms of eps complete
the claim. Nothing here estimates the true prime-pair discrepancy.

## 3. Exact mixed cutoff version

In particular one may instead use the physical envelope
 F_de(u)=theta(d/D) integral b(v)b(u-v) eta0(K(u-v)/(e P')) dv,
where theta is smooth, one near zero, zero beyond a fixed constant,
and eta0 is smooth zero near zero, one beyond a fixed constant.
Take D1=D, D2=K/P' in [1,K]. Simply define chi1(x)=theta(1/x).
The argument of chi1 is now D1/d, independent of v. Thus v^w is
replaced by 1 in §2 and every estimate is unchanged. Likewise both
factors can be pure smooth cofactor cutoffs if required. There is no
crossing of Re(1+w)=1 or Re(1+z)=1, and the only extracted inverse
zeta factors always remain strictly to the right of the critical line.
