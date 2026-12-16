# Large-prime-variable end of the actual averaged Vaughan tail

This is a paper estimate under ordinary RH. Use the masks, M,K,L,E,
U0,U1,V and z=lambda*1 of VaughanWholeFirst. Write D=log(U1/U0)~L.
Select 1<=J<=min(D, log(U0)/10), X=U0 exp(J)<=M, VX=o(K).
On the interior support the piece of the actual Type II coefficient
with complementary divisor y=n/r<=X is exactly

   T_end(n)=-sum_{ry=n, 1<y<=X} z(y) Lambda(r).

Indeed (mu-lambda)*1=delta_1-z vanishes at 1, and r>V automatically.
There is no sharp or smooth restriction on r imposed after this choice.
Since z(y)=0 for 1<y<=U0 this removes the extreme large-r region
r >= K/X on the support n<K, retaining a small overlap below K/X by
the exact condition ry<=K. More precisely, the remainder has r<K/X.

We prove E(T_end) << K (1+J)^2. Hence J=sqrt(L) reaches the desired
K L budget on the whole end region at once, despite U1 r much larger
than sqrt K. For fixed J the bound is K. The proof also works for
any bounded multiplier on the y coefficients. This does not cover
the interior residual, or by itself remove the mixed signed terms.

## 1. A complementary divisor second moment

For 1<y<=X one has
 D z(y) = -sum_{m|y} mu(y/m) log_+(y/(m U0)),
where log_+(x)=max(log x,0). This follows by subtracting mu*1 and
using y<=U1. Then
 sum_{1<y<=X} |z(y)|^2/y << (1+J)^2 / D^2.                           (1)

Here is a proof retaining the signs. Set R=exp(J). In the expanded
square write m=g a, m'=g b with (a,b)=1, y=g a b d. The two Mobius
factors multiply to mu(a)mu(b) mu(d)^2 1_{(d,ab)=1}. Only g a,g b<=R
occur, and d>=U0/R because both logarithms must be positive. Uniformly

 sum_{d<=Z,(d,q)=1} mu(d)^2
    = Z / zeta(2) prod_{p|q} p/(p+1) + O(tau(q) sqrt Z).

Expand mu(d)^2 as a square-divisor sum and count the remaining integers
coprime to q by inclusion-exclusion to see this. By partial summation
replace the d sum with its density integral, with measure dd/d, in
D^2 times the left of (1). The logarithm product is bounded by J^2
and nondecreasing up to the cutoff X/(gabd)>=1. The error is
 O((1+J)^2 sqrt(R/U0) sum_{g,a,b<=R} tau(ab)/(g a b)) = o(1)
by the harmonic divisor bound. With t=log(gabd/U0), the main integral
is 1/zeta(2) times

 integral_0^J sum_{g<=exp(t)} H(exp(t)/g) /g dt,
 H(W)=sum_{(a,b)=1} mu(a)mu(b) prod_{p|ab} p/(p+1)
                  log_+(W/a) log_+(W/b)/(a b).

In fact H(W)=O(1). The bivariate Dirichlet series for its coefficients
before division by a b has local factor 1-c_p(u+v), where c_p=p/(p+1),
u=p^(-s), v=p^(-t'). Divide by (1-u)(1-v). The resulting local factor
differs from 1 by [(1-c_p)(u+v)-uv]/[(1-u)(1-v)], whose absolute
coefficient sum weighted at Re s=Re t'=1 is O(p^-2). Thus the quotient
has absolutely summable coefficients at (1,1). Convolving against the
two remaining Mobius factors costs O(1), by the uniform elementary
bound sum_{n<=W} mu(n) log(W/n)/n=O(1) in VaughanSharpEnergy section 3.
The integral is O((1+J)^2), proving (1).

## 2. A zero-sampling inequality with no differentiation loss

For any coefficients c_y supported on y<=M set P(t)=sum c_y y^(-it).
Under RH, for fixed 0<c<C,
 sum_{c M<=|gamma|<=C M} |P(gamma)|^2 << M log(2M) sum |c_y|^2.         (2)
Ordinates count multiplicity. Use the Guinand-Weil formula, for instance
Carneiro and Chirre, Lemma 4, https://arxiv.org/pdf/1702.04099, with
 h(t)=W(t) P(t) conjugate(P(conjugate(t))),
 W(t)=((t^2+1/4)/M^2) sinc(epsilon t/M)^8,
where sinc(x)=sin(x)/x and epsilon is a sufficiently small positive
constant depending on C. W is positive and bounded below on the target
shell, annihilates the poles and has angular Fourier support within
[-8 epsilon/M,8 epsilon/M]. It is entire and decays as (1+|t|/M)^(-6)
on horizontal strips. The archimedean term is bounded by integrating
W(t) log(2+|t|) |P(t)|^2: dominate the first two factors by
O(log(2M)) sinc(epsilon t/M)^4 plus its two translates by
+/- pi M/(2 epsilon) with the same coefficient. This nonnegative
majorant has Fourier support narrower than the minimum distinct
log y spacing, hence only diagonal terms remain and the total is
O(M log(2M) sum |c_y|^2).

In the prime term only exact ratios y'=ky survive: for unequal integers
ky and y'<=M the absolute log ratio is >=log(1+1/M), larger than
8 epsilon/M. Since the transform of W is O(M) this term costs at most
 O(M sum_{ky<=M} Lambda(k) |c_y c_{ky}| / sqrt(k)).
The inequality 2|c_y c_{ky}|/sqrt(k)<=|c_y|^2/k+|c_{ky}|^2
and sum_{k<=M} Lambda(k)/k << log(2M), sum_{k|n} Lambda(k)=log n
prove (2). No sample-spacing conjecture on zeros is needed.

## 3. Physical transfer

Apply the smooth explicit formula to the r sum for each y with
test b(ry/K)e(mry/K). The pole and trivial-zero contributions are
rapidly small for |m|~M, as is the sum over nontrivial zeros outside
cM<=|gamma|<=CM, by repeated integration by parts in log(ry/K)
with c small and C large depending on the mask. Equivalently shift
the Mellin contour to Re s=-A-1/2 for arbitrarily large fixed integer
A and use K/y>=K/M>=K^delta to absorb the remaining polynomial
factors, crossing only finitely many trivial zeros. With
c_y=z(y)/sqrt(y) for 1<y<=X (zero elsewhere), the shell transform is
therefore, up to arbitrary power savings, the ordinary Fourier integral

 sqrt(K) integral b(x) x^(-1/2) e(mx)
        sum_{cM<=|gamma|<=CM} P(gamma) (K x)^(i gamma) dx.

Apply Plancherel on the full m line to this truncated expression.
In log x the Gram kernel of the smooth compact weight decays rapidly
in gamma-gamma'. Its absolute row sums are O(L) by the standard
unit-interval zero count. Dividing by M and using (2) gives
 E(T_end) << (K L/M) sum |P(gamma)|^2 + O(K^-10)
          << K L^2 sum_{1<y<=X} |z(y)|^2/y + O(K^-10).
Now (1) proves the claim. In particular, at J=1 even the mixed signed
term against f costs O(K L), by the same transfer with c_1=1 for f
(the constant background is negligible). At J=sqrt L the square is
within budget but the mixed term still needs additional control.

No Lean verification of the analytic argument is claimed.
