# Cross-dilation cancellation: exact small masks and a power-saving large-gcd tail

Paper proof. Section 1 is unconditional. Sections 2-4 use only ordinary
RH. This treats the actual signed forward packet, not the much harder
unsmoothed whole triangle. Follow lane1/ExactWeightDilation.md and
lane1/EqualDilationContraction.md. In particular S_m(X) has a fixed
smooth envelope b supported compactly inside (0,1), and
   B(X,Y)=integral h(m) e(-m) S_m(X) S_m(Y) dm,     e(t)=exp(2 pi i t).
The two factors have the SAME orientation, without conjugation.

## 1. Exact masks on the common divisors

Use R0 for the length of the Selberg coefficients lambda_r of
EqualDilationContraction, G0>=1 a second parameter, R=R0 G0,
D=8 R V. Require R V^2<=K^(1-delta), G0 V<=R0^.01,
K^delta<=|m|<=V for a fixed delta>0. Write
   z_d=sum_{r|d,r<=R0} lambda_r,   a_d=chi(d/D) z_d.
The contraction sum_{2<=d<=D} a_d^2/d < .99 still holds by that proof,
since D=8 R0 (G0 V). All frequency identities use this same D.

For every integer 2<=j<=G0 we have uniformly
   sum_{2<=d<=D, j|d} a_d S_m(K/d) = O_A(K^(-A)).
Expand z_d; each lcm(r,j)<=R and so the identity is exactly the
r-multiple formula (1) of ExactWeightDilation applied to lcm(r,j).
The d=1 term is absent. For j=1 the sum is -S_m(K)+O_A(K^(-A)).
Thus for any integer P<=G0 one may restrict either or both independent
variables to (d,P)=1 without changing the packet, by inclusion-exclusion.
Squaring the identity for j>1 with no conjugation also gives
  sum_{d,e>=2,d!=e,(d,e,P)>1} a_d a_e B(K/d,K/e)
      = -sum_{d>=2,(d,P)>1} a_d^2 B(K/d,K/d) + O_A(K^(-A)).             (1)
Here (d,e,P)=gcd(d,e,P), all upper cutoffs D are understood, and
the errors allow a polynomial L1 norm for h. The common-mask identity
is distinct from restricting each variable individually. Neither
constructs the indicator of all gcd<=G0. The rest of the note uses
the ORIGINAL weights, not the individually restricted ones.

## 2. Genuine big common dilations

Take an actual signed smooth shell h(m)=psi(m/M)/m for positive m,
with psi fixed smooth compactly supported in (1/2,2) and supported
frequencies inside the stated band. The negative shell follows by
conjugating b and the profile. Finite sums over dyadic shells are
allowed. For fixed smooth W supported compactly in (1/2,2), define
  C_G=sum_{2<=d,e<=D,d!=e} W(gcd(d,e)/G) a_d a_e B(K/d,K/e).
For 4<=G<=2D and every epsilon>0,
  |C_G| << K^(1+epsilon) (D/G) (sqrt(M) G^(-1/4) + M^(-1/2)).             (2)
In particular R0=K^.90, G0=K^.001, V=K^.008, delta=.001 is admissible,
and all the smooth portions G>=D K^(-.00025) together cost
O(K^(1-.0001)), even after summing the admitted dyadic m bands.
This assertion uses a smooth partition at the lower end: for example
W(g/G) may be summed with dyadic G above the threshold, giving a
function equal to one above twice the threshold. It does not assert
the same estimate for a hard cut exactly at the threshold. It removes
a power-sized interval of the top common dilations with the actual long
Selberg weights. Intermediate gcd and coprime terms remain unresolved.

## 3. The twisted Selberg correlation

Uniformly for A,B<=2D/G positive integers, |t| comparable to M and
smooth W0 supported as W with bounded seminorms,
  |sum_g W0(g/G) z_(Ag) z_(Bg) g^(-1-it)|
        <<_epsilon K^epsilon (G^(-1/4)+1/M).                             (3)
We detail the contour argument. Put sigma=1+4/log R0 and write
C0=sum_{n<=R0} mu(n)^2/J(n) as in EqualDilationContraction.
Take c=1/log K, R'=floor(R0)+1/2. The Dirichlet series whose
partial sum through R0 equals C0 z_d has Euler factors
  A_p(v)=1+p^(-v)/(p^sigma-1)     when p does not divide d,
  B_p(v)=1-p^(-v)                 when p divides d.
Indeed C0 z_d sums over r|d, rj<=R0 the terms
r^sigma mu(j)mu(rj)/J(rj). At p|d the two allowed choices p|r or
p|j give (1-p^sigma)/(p^sigma-1)=-1, proving the assertion.
Denote this series by F_d(v). For Re v=c its absolute series is
at most 2^omega(d) times a fixed power of log K, by the Euler
product at sigma+c. In particular it is K^o(1) for d<=4D.
Truncated Perron to height H=K^50 for F_d(v) R'^v/v thus has error
O(K^(-40)): the reciprocal distance |log(R'/n)|^(-1) is O(K) since
R' is half-integral. The standard Perron error follows also by
integration by parts in the vertical-line tails for exp(v log(R'/n)).
The truncated integrals themselves have absolute norm K^o(1).

Keep v,w on these finite lines and Mellin-invert W0 on Re s=1+c.
The sum in (3), prior to the Perron integrations and C0^(-2), is
  (2 pi i)^(-1) integral Wtilde(s-1-it) G^(s-1-it) Z(s,v,w) ds,
  Z=sum_{g>=1} F_(Ag)(v) F_(Bg)(w) g^(-s),
  Wtilde(z)=integral_0^infty W0(x) x^(z-1) dx.
For p not dividing AB the local factor of Z is exactly
 A_p(v) A_p(w) + p^(-s)/(1-p^(-s)) B_p(v) B_p(w).
At p|A or p|B replace the corresponding initial A_p by B_p.
Consequently
 Z = zeta(sigma+v) zeta(sigma+w)
       zeta(s) zeta(s+v+w) / (zeta(s+v) zeta(s+w)) times E(s,v,w).
For Re s>=3/4, Re v=Re w=c, the unexceptional local factors of E
are 1+O(p^(-3/2)) by expansion and cancellation of the linear terms.
The O(1) factors at p|AB cost K^o(1) in total. This argument multiplies
by local zeta factors only where their denominators are nonzero; it
never divides by A_p or B_p.

Under RH shift s to 3/4. The only residues are at s=1 and s=1-v-w,
which are distinct since Re(v+w)=2c. On the new line and at these
residues the other zeta factors and reciprocals cost
K^epsilon (1+|Im s-t|)^epsilon for any epsilon. For precision,
zeta(sigma+v), zeta(sigma+w) cost O(log K) each. Away from the pole,
the classical subpower bound for zeta and 1/zeta in Re s>=3/4 follows
directly under RH: center an analytic logarithm at 2+iT, |T|>=4,
on a disk of radius 1.45. Its real part is O(log(2+|T|)) from above
by polynomial growth; Borel-Caratheodory on radius 1.4 gives that
bound for its modulus. On radius .9 it is bounded by the absolute
Dirichlet series for log zeta. Three circles at radius 1.25 gives
o(log(2+|T|)), sufficient after exponentiation. Larger real parts
outside that disk use absolute convergence. On bounded heights the
pole separation where needed is at least 2c at the residues, and
reciprocals are regular there. The rapid Mellin decay justifies
the shift, including horizontal edges, and the truncated v,w heights
are polynomial, so arbitrarily small powers absorb the losses.

The new line gives O(K^epsilon G^(-1/4)) after the two Perron
integrations (each costs logarithms). The residue at 1 is negligible
by rapid decay at t. For s=1-v-w we have G^(-2c)<=1. Writing
u=Im v, y=Im w, the remaining integral is majorized, up to K^epsilon,
by
  integral_{|u|,|y|<=H}
      (1+|t+u+y|)^(-4) du dy / ((c+|u|)(c+|y|)).
On |t+u+y|>=|t|/2 use the decay directly. Otherwise one of
|u|,|y| is >=|t|/4; bound its denominator by O(1/|t|), integrate
that variable against the decay, and pay one logarithm in the other.
This proves (3). In this proof a loss K^epsilon can be made as small
as desired by decreasing the intermediate exponents.

## 4. Applying (3) before taking absolute values

Write d=Ag, e=Bg, (A,B)=1, A!=B. Absorb
chi(Ag/D)chi(Bg/D) into W0(g/G); its seminorms stay uniform as
A,B<=2D/G. For X=K/(Ag) or K/(Bg) on the nonzero support,
X>=K/D>=K^delta V/8. The smooth explicit formula, RH and Poisson
subtraction as in lane2/AdditiveSaddle.md simplify here to
  S_m(X)=-sqrt X sum_{gamma in J} X^(-i gamma) I_gamma(m)+O_C(K^(-C)),
  I_gamma(m)=integral b(u) u^(-1/2-i gamma) e(mu) du,
where e(mu) here means exp(2 pi i m u), J contains positive ordinates
in a fixed [c_b M,C_b M], with multiplicity. Indeed b is compact
away from zero, so all other ordinates are nonstationary with
logarithmic derivative of size >> M+|gamma|. Repeated integration
and the unit zero count suffice since M grows by a fixed power of K.
The rational correction of the explicit formula is also nonstationary
on this support. The unweighted lattice minus integral has arbitrary
power saving by Poisson since m/X=o(1). This uses the actual prime
powers with their original weights.

Uniformly for gamma,gamma' in J,
  |integral h(m) e(-m) I_gamma(m) I_gamma'(m) dm| << M^(-3/2).
For example put m=M v. One-dimensional stationary phase in u has
positive curvature gamma/u^2 comparable to M and saddle gamma/(2 pi m).
The leading term is M^(-1/2) times a smooth amplitude in v with bounded
derivatives and phase gamma log v plus a constant, with uniform error
O(M^(-3/2)), since the support is fixed away from zero. The same
applies when the saddle lies outside the support by using the smooth
zero extension. The product's main phase in v is
(gamma+gamma')log v-2 pi M v, with curvature of magnitude comparable
to M. A second derivative estimate gives the claimed bound, and
the first-stage errors cost O(M^(-2)).

The remaining g phase is g^(i(gamma+gamma')), times g^(-1)
from the two square roots. It is essential that gamma+gamma' is
comparable to M, not a difference. Apply (3) with t=-(gamma+gamma')
and keep the factor K/sqrt(AB). There are O(M log(2M)) choices per
ordinate. Taking absolute values only now yields
  << K^(1+epsilon) (AB)^(-1/2) sqrt M (G^(-1/4)+1/M)
per ratio. Finally sum (AB)^(-1/2) over A,B<=2D/G for O(D/G).
This proves (2), with all polynomially many earlier negligible errors
absorbed. Neither the cancellation in (3) nor (2) uses a GRH assumption.

