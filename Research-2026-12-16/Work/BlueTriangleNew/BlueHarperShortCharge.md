# Removing long divisor charges in the actual coprime Harper norm

Paper result assuming ordinary RH and the estimate of VaughanHarperGram.
Use the original X, b_q, W, Zq, smooth doubled shell m=X alpha~T and
signed phase of VaughanHarperWindows (VHW). Fix rho,delta,kappa>0,
X^rho<=T<=X, q<=T^(1-delta), q>=2. Put L=log(2X), P=X^kappa and

 H=exp(C L^(2/3) (log L)^(1/3)).

Write a squarefree q=b x with b the full product of its primes >P.
Allow any mask
    w(q)=gamma(b) 1_{x in I(b)},    |gamma(b)|<=1,
with an arbitrary interval for each b, including the overall cuts
in that interval. Define
    J(w)=sum_{q squarefree} |w(q)|^2/phi(q) *
                   #{d|x : d<=H}.
Then for two independent masks of this class and any fixed A>0
the actual signed integral with (q,q')=1 costs
        << X L sqrt(J(w)J(w')) + X L^-A.                         (1)
The constant C can be chosen depending on A and the fixed parameters.
No positivity of the integral is claimed. In applications to
BlueMirrorAssembly take q,q'>sqrt(X L), so the lcm test is automatic.
For all q in a doubled interval without further conditions we obtain
J << log H: indeed sum_{x in [B,2B],d|x} 1/phi(x) << 1/phi(d)
by phi(dm)>=phi(d)phi(m) and the bounded doubled sum. Thus the
coprime slice costs X L^(5/3) (log L)^(1/3) instead of X L^2 per
shell. This is NOT the desired X L on every full doubled interval.

There is a new range with the full X L bound. For example if each
I(b) is contained in a doubled interval, then
 J << log(2H) sum_{b active} |gamma(b)|^2/phi(b).
One arbitrary prime register b may consequently vary over
O(L^(1/3)/(log L)^(1/3)) doubled prime intervals at fixed positive
exponents, with independent moving x interval for each prime;
no factorization or smoothness is required on x inside it.
For a concrete application take T>=X^.91, kappa=.1, b in such
prime intervals near T^.29 and I(b)=[T^(4/7)/b,2T^(4/7)/b].
Here x has all prime factors <=P, and b is unique. The old
tau budget pays up to L times the b mass, not log H times it.

## 1. Exact separation of the short charges

In the two gcd conditions (x,x')=1, (b,b')=1 insert Mobius
on d|x,x' and e|b,b' respectively. On d<=H apply VHW section 1
to the vector of all d,e. The total squared norm on one side is
bounded by J times a constant since tau(b)<=2^(1/kappa).
The small additive errors summed over distinct de are harmless:
de<=T^(1-delta) and the splitting is unique. Cauchy on d,e,m
proves the first term of (1). It remains to estimate d>H without
discarding mu(d) or the carrier e(m)=exp(2 pi i m). In what
follows the arithmetic variable e is written as E.

On the d>H part we may make two replacements, as justified here
in the full VHW vector norm (its proof works on any subset of d,E).
First replace b_q by mu(q)/phi(q). Indeed for Y=3X/q>=X^delta,
 sum_{n<=Y,(n,q)=1} mu(n) log(Y/n)/n
      = q/phi(q)+O(Y^(-1/4) X^o(1)).
For q=1 extend both sums with and without log n to infinity using
RH Mertens with exponent .6 and the zero and derivative of
1/zeta(s) at 1. For general q convolve with the indicator of
q-smooth integers (prime support dividing q); summing their
negative .75 powers costs X^o(1), including the extension tail.
Thus the coefficient change is power saving in the weighted
norm, where sum tau(q)/phi(q)<<L^2 over squarefree q<=X.

Second, smooth the interval in log x at relative width L^-B,
B sufficiently large for A, by convolution with a smooth probability
bump. On this part x>=d>H. The edge cost in squared vector norm
is O(L^(2-B))+O(H^(-1/3)). Indeed for x near any endpoint Z>=H/2
the sum of tau(x) over the edge is O(L^(1-B) Z+sqrt Z)
by the divisor hyperbola bound. Use 1/phi(x)<<L/x there.
Sum tau(b)/phi(b) over all rough b at bounded cost by the Euler
product over P<p<=X. Choose B to pay all cross terms with the
full VHW norm O(L). Enlarging the upper q limit by a fixed
factor is allowed by length slack. We may take every interval
inside [1,2X] before smoothing.

## 2. The reciprocal estimate needed after removing rough primes

For G>=H, G<=2X, l squarefree and P-smooth, and any fixed compact
range of z>0, uniformly on subintervals of d~G,
 |sum_{l|d, d P-smooth} mu(d) e(T z G/d)|
               << G l^(-3/4) L^-J                                (2)
for any prescribed J by choosing C large. If l>G^.1 count
multiples. Otherwise d=l n and n~M=G/l. The exact expansion
  mu(n) 1_{(n,l)=1} 1_{n P-smooth}
    = sum_{a b c=n} mu(c) 1_{a supported on primes of l}
                           1_{all prime factors of b > P}
follows by convolution at each prime. For b=1 apply the proof
of BlueCoprimeRegulator section 2: the tail a>sqrt M costs
O(M^.75 l^.25), the shorter a terms use its Mobius reciprocal
estimate with variable length >=G^.45. Here T>=X^rho and all
upper scales are bounded by powers of X.

For b>1 write b=b0 p with p its largest prime, allowing repetitions.
Fix a,b0,c. The p range is an interval in a doubled interval
of scale R=M/(a b0 c)>=P/2, with p>=largest prime factor of b0.
The reciprocal parameter is comparable to T R. By Suzuki
https://arxiv.org/pdf/1811.02556 Lemma 6, after discarding higher
prime powers and partial summation, its sum is O_J(R L^(-J-4))
uniformly: log(T R) is comparable to L, the relative second term
is O(T^(-1/2) L^5), and R is at least a fixed power of X.
Summing 1/(a b0 c) costs O(L^3). This proves (2).
A multiplier with bounded variation and bounded sup is harmless
by partial summation, with linear dependence on those bounds.

## 3. Mellin variables and the arithmetic flags

Split d>H in doubled intervals d~G. Write q=d r, q'=d r'.
For r and r' squarefree impose E|r,r' and (d,r)=(d,r')=1.
The rough parts of r,r' are b,b' and hence independent of d.
Write s=1/2+it and
   B_n(s)=mu(n)/phi(n) prod_{p|n}(p^(1-s)-1)
for squarefree n. On each side the Mellin polynomial in VHW is
a sum of B_d(s)B_r(s) times its weight. Invert the smoothed
log intervals in log(d/G); for each r the Fourier coefficient
of w(d r) is bounded by
    U(v)=C_B L^(3B+3) (1+|v|)^(-3).
This follows by taking three derivatives on the bounded log
support, length O(L); translations depending on r cost nothing.
Restrict r<=3 T^(1-delta)/G before inversion. The resulting
pure d twist costs at most 1+|v| in variation on d~G and
integrates against U at polylogarithmic cost. Both sides have
independent Fourier variables.

Expand each coprimality by j|d,r and j'|d,r', both P-smooth.
For the product of the two B_d factors the Mobius signs inside
cancel, leaving the original mu(d). Factor out d^(-s-s') and
expand the remaining product over p|d of
      (1-p^(s-1))(1-p^(s'-1))/(1-1/p)^2
as a sum over k|d of the products of the corrections to 1.
Each local correction is a sum of separated height characters
with absolute coefficient sum O(p^(-1/2)). Let c(k) denote the
resulting absolute weight; set l=lcm(j,j',k). The joint cost
  sum_{E rough} 1/phi(E) *
   sum_{j,j',k P-smooth} c(k) l^(-3/4)/sqrt(phi(j)phi(j'))
is bounded, with squarefree indices <=2X. Indeed the rough sum
is bounded by Mertens on P<p<=2X, and each nonempty subset in
the smooth Euler product costs O(p^(-5/4)) or less.

For clarity, on one side the separated polynomial is
   C_{E,j,v}(s)=sum_{Ej|r} c_v(r) B_r(s),   |c_v(r)|<=U(v).
It may include r=1. On T/L^4<=|t|<=100T, HarperGram gives
 ||zeta(s) C_{E,j,v}(s)||_2 << sqrt(T) L^C U(v)/sqrt(phi(Ej)).
The G norm squared is exactly sum |c_v(r)|^2/phi(r) by VHW,
bounded by O(L U(v)^2/phi(Ej)). This uses (E,j)=1, and the
length slack is fixed. The presence of r=1 causes no pole:
shift and truncate the ORIGINAL q polynomial with q>=d>1
as in VHW BEFORE performing this separation. Use smooth taper
interpolation and delete the negligible tails once on the d,E
vector there; the total errors are power saving by length slack.

## 4. Keeping the true reflected carrier

For completeness put m=T z G/d and change the Mellin physical
variable on each side from x to (d/G)y. In VHW's integral
  X^s d^-s int a(x)e(-m x) x^s dx/x
this leaves
  (X/G)^s int a((d/G)y) e(-T z y) y^s dy/y.
Thus the OUTER phase is e(T z G/d), and z stays in a fixed
compact subset of the positive axis. The smooth shell test,
the normalized W and Jacobian, and both a((d/G)y) can be
expanded separately in Fourier series of d/G on a fixed
enlarged interval with smooth envelopes. Absolute coefficient
sums weighted by one plus the index cost L^O(1) by four
derivatives, uniformly in z or y. The y supports stay in
[c/L^2,C] and the outer normalized multiplier is bounded.
This is exactly the reflected change of MirrorCoprimeParity
section 2; the Fourier expansions are made BEFORE taking norms,
so no derivatives of an oscillatory input are needed.

For a separated input, Plancherel first in z then in log y gives
an L2(dz) bound, after extracting sqrt(X/G), of
 T^(-1/2) L^C ||zeta(s) C_{E,j,v}(s)||_2.
The separated height characters do not alter this bound.
Now apply (2) at each z, including the log twists and the three
Fourier indices by variation, then Cauchy in z. The two inputs
cost X/G, the kernel costs G l^(-3/4) L^-J, and the remaining
arithmetic factors sum as in section 3. Indeed W(m/X) dm/X
has bounded normalized density in z since m~T. All other costs
are fixed log powers, including the number of doubled bins;
choose J after B and finally C. This proves (1).

