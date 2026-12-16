# Log-frequency carrier: avoid the spacing loss altogether

Paper argument under ordinary RH in the continuous mirror of
BlueMirrorAssembly. Use q=gu<q'=gv, (u,v)=1, q'>Q, guv>X and bins
g~G,u~U,v~V,a~Y, and set F=XY/(GU), A=Y/U. Here Y is the
first numerator scale. For every fixed delta>0 there is eta>0
such that all boxes with

      G>=X^delta,     F>=X^delta,     A>=X^(-eta)                  (1)

together cost O_delta(X^(1-eta)), decreasing eta if needed.
In particular the later cell with G,F at fixed powers has NO
F versus U^2 restriction or FX versus U^3 V restriction. E.g.
exponents G=.25,U=.6,V=.65,Y=.6 give F=.75, below U^1.5 and
with FX<U^3 V in ordinary multiplicative notation. The same
proof allows the two mixed global cuts and fixed monomial cuts
as in MirrorDirectFirst. This does not settle small G, small F,
or much smaller Y/U.

More generally, after the direct Ramanujan opening g=d r, the
part r~R costs, for any F>=X^delta and without (1),

       X^(1+o(1)) [1/R+1/sqrt(R A)].                              (2)

Thus in a hybrid proof it suffices to handle small R or R A.
The proof keeps both signs of the original phases. It is the
actual product mu(r) mu(u) that supplies the missing estimate;
arbitrary bounded signs are not allowed.

## 1. Normalization and separation

Start with MirrorDirectLater §1 and MirrorDirectFirst, writing
g=d r, t=r u~T=RU, d~D=G/R, v=b k, n=d m, b|m. On the
squarefree coprime support the product of the signs from the
first coefficient and the second Ramanujan expansion is exactly

     mu(d r u) mu(d r) mu(r) mu(b) mu(k)^2
        = mu(d)^2 mu(r) mu(u) mu(b) mu(k)^2.

The two remaining arithmetic phases are e(Xa/(d t)) e(-m a/t).
The outside size is X^o(1)/(YR) after suppressing the harmonic
k,p,p1 weights and the integral in y=X(alpha-a/q), |y|<<L^3.
Removing the second narrow tail is legitimate as in that note.
All the denominator cuts, including dyadic V, lcm and ordering,
and numerator cuts such as a<u are separated into pure imaginary
powers of their variables with total L^O(1) cost, by the exact
integer-gap Fourier construction of MirrorDirectFirst. It applies
also to an interval on a/(dt) at fixed y, including the translated
alpha cut. Truncate all these Fourier series at a sufficiently
large fixed polynomial frequency with negligible error by smooth
interpolation on the integer gaps and repeated integration by
parts. No mathematical condition on the real threshold is needed.

The first W weight after extracting 1/Y is a smooth function of
a/(d t) times Y/a. Indeed F>>L^3, so the translation y/X does
not alter comparability; use smooth dyadic envelopes in log
coordinates, with all fixed logarithmic derivatives bounded by
powers of L. Separate by Fourier inversion on the compact log
interval. The real weights R/r,Y/a are harmless. The two log_+
weights separate by integrals of interval tests as in the cited
notes, and V(d m)=chi(d m) exp(-d m/X)e(-d m y/X) separates
in d,m by two-variable Abel as in MirrorDirectFirst. Equivalently
its integer interpolation on |beta|<<L^3/X from the transform
K has negligible error and derivatives O_j(L^C X^(-j)) for
fixed j as in BlueMirrorPastNumerator §3. Thus all nonarithmetic
weights are separated, retaining only fixed interval tests and
monomial twists bounded in frequency by X^C, besides the two
displayed phases. Free intervals on r,u can be kept in what follows.

Expand the five coprimalities by squarefree divisors as follows:

    (b,t)=1: l|b,t,       (b,d)=1: h|b,d,
    (a,t)=1: i|a,t,       (d,t)=1: j|d,t,       (d,a)=1: k0|d,a.

Temporarily retain (r,u)=1, and all other exclusions against fixed
parameters. Let L1=[l,i,j], L2=[i,k0], L3=[h,j,k0] denote lcms.
One may keep (h,l)=1 by performing the (b,t),(b,d) expansions
before the (d,t) expansion, since initially (d,t)=1. With m=l n1
the second polynomial is
     
     P(beta)=sum_{1<=n1<<M} c(n1)e(-n1 beta),   M=X/(D l),
     |c(n1)|<=X^o(1) 1_{h|n1},           beta=l a/t.

Indeed the remaining b weights are summed over divisors of l n1,
including the condition h l|b. Coefficients are independent of
d,r,u,a. Nonempty ranges imply M>>h. The d sum at fixed beta is

     B(beta)=sum_{d~D,L3|d} mu(d)^2 d^(i tau)
                         1_{(d,E)=1} e(X beta/(d l)),             (3)

on a possible subinterval, E fixed of polynomial size, |tau|<=X^C.
The letter i in imaginary powers is the imaginary unit.
All summation variables here have polynomial size.

## 2. Mellin bounds for the actual samples

For any real w of polynomial size, the r,u sum with twists
r^(i tau1-i w) u^(i tau2-i w), restrictions L1|ru,(r,u)=1,
and fixed coprimalities, weighted by mu(r)mu(u), is

                         << X^o(1) sqrt(T/L1).                    (4)

For clarity, split L1 into the two coprime divisors forced into
r,u, then remove them, requiring the residual variables to be
coprime to L1. For residual variables the Dirichlet series in
two complex variables s,z has local factors 1-p^(-s)-p^(-z)
away from finitely many forced or excluded primes. After factoring
1/(zeta(s) zeta(z)) the remaining product there converges
absolutely on Re s,Re z>=1/2+epsilon, since the adjustment
differs from 1 by O_epsilon(p^(-1-2 epsilon)). The exceptional
Euler factors together cost X^o(1) by ordering the primes dividing
the fixed exclusion integers. RH gives the reciprocal-zeta
subpower estimate on these lines as used in
SharpMirrorSmallNumerator §1. Insert smooth log intervals with
transition in the half-integer gaps, Mellin invert initially on
real parts 2, and move both to 1/2+epsilon. The transforms divided
by the scale to the real part are
 O_j((1+|v|)^(-1)(1+|v|/X^C1)^(-j)) by integration by parts,
for fixed C1 large enough. Thus the shift costs only an arbitrarily
small power, absorbing also all choices of divisors of L1. This
proves (4) for sharp intervals. No RH for Dirichlet L-functions
is used.

The first numerator polynomial has coefficients of modulus <=1
on multiples of L2. Its L2 norm on |w|<=F X^nu is
     
                    << X^(nu/2+o(1)) sqrt(F Y/L2),                (5)

by the Dirichlet polynomial mean value bound (or integration of
each ratio with the harmonic sum), since F>>Y as GU<=O(X),
up to fixed constants. Here nu>0 is arbitrarily small.

## 3. A short Fourier transform, without the spacing term

Put J=l Y/T, so M J=F. Choose a fixed smooth envelope Phi on
a compact subinterval of the positive axis equal to 1 throughout
the possible beta/J. Take the ordinary Fourier transform in x of

            H(x)=Phi(exp x) B(J exp x) P(J exp x).

If |B|<=B0 on this range, Plancherel, period one of P, and
Parseval give

     ||Hhat||_2 << X^o(1) B0 sqrt((1+1/J) M/h).                  (6)

Indeed dx=d beta/beta and H uses a real interval of length O(J),
not a reduced interval modulo one. The tail |w|>F X^nu of
Hhat has arbitrarily small inverse polynomial L1 norm by repeated
integration by parts, as each exponential in (3) and P has
logarithmic derivative scale at most O(F) on the support.
The derivatives here act on x only; none act on d^(i tau).
Since all sums are polynomially bounded, the tail costs negligibly.

Insert Fourier inversion at x=log(l a/(t J)). The pure powers
on r,u,a now separate. Bound the signed r,u sum by (4), and
apply Cauchy in w to (5),(6). Including 1/(YR), the result is

 X^o(1)/(Y R) sqrt(T/L1) sqrt(F Y/L2)
                       B0 sqrt((1+1/J) M/h),

where nu was arbitrary. With B0=D/L3 up to constants, this becomes

     X^(1+o(1))/(R l) sqrt(1+T/(Y l))
           * sqrt(l/(L1 L2 h)) / L3.                             (7)

Here we used F=XY/(D T) and M=X/(D l). Taking absolute values
of individual samples BEFORE (4) would invalidate the saving.

For any fixed 0<=sigma<1/4 the final arithmetic factor in (7),
even multiplied by L3^sigma, sums over h,i,j,k0 to X^o(1)
uniformly in l. To see this, use the finite Euler product over
primes of polynomial size. Outside l, a prime dividing any of
h,j,k0 pays at least 1-sigma in the exponent from L3 and at
least 1/2 from h,L1 or L2. A prime dividing i alone pays 1.
Thus these factors cost powers of log. At primes dividing l the
local sum is bounded by a fixed constant, costing X^o(1) since
l is polynomially bounded. Summing (7) over l proves (2).

## 4. Small R, using the reciprocal carrier

Suppose D>=X^(delta/2) up to fixed constants. Then (7) gains
a fixed power depending on delta, after summing the arithmetic
factors. Indeed if L3>X^(delta/10) this follows by the preceding
weighted estimate. Otherwise (3) saves a power against D/L3
uniformly on the beta range. To verify this, discard impossible
gcd conditions, write d=L3 n, N=D/L3, and expand squarefreeness
of n and coprimality to E L3. The resulting progressions are
multiples of w=[b^2,c] with c|E L3. Terms w>N^.5 cost
O(X^o(1) N^.75), since the number of positive multiples is
O(min(N^.5,N/b^2)) and one sums over b and divisors c.
For the rest the variable n/w has size K=N/w>=N^.5 and the
phase, using radians, is

               f(x)=C/x + tau log x,        C/K comparable to F.

Here K and F are bounded below by fixed powers, and all parameters
are bounded above by fixed powers. For completeness choose a
fixed k>=3 large enough that Q0=max(F,|tau|)<=K^(k/2).
On a bounded number of subintervals of x comparable to K one
can use either j=k or j=k+1 with
 |f^(j)(x)| comparable to Q0 K^(-j), of constant sign.
Indeed after scaling it is proportional to j C/x - tau, and
the two successive expressions differ by C/x comparable to F;
if |tau| dominates, both suffice. The intervals can be chosen by
monotonicity.

Here is a direct derivative-test justification. Put E0=min(sqrt(K),
sqrt(Q0)), and H=floor(K (E0/Q0)^(1/(j-2))) with a small fixed
constant multiplier inside the floor. This is at least a fixed
positive power of K if k is chosen with k>4 (and enlarged if
necessary). Apply j-2 ordinary van der Corput differences with
shifts up to H on the indicated subinterval. The elementary shift
inequality iterated and divided by K^(2^(j-2)) bounds that power
of the normalized sum by O_j(1/H) plus a constant times the
average of the final normalized absolute sums, with zero extension
outside the interval. This follows by Cauchy at each iteration;
the repeated intersections remain intervals. By integration of
f^(j), the final second derivative has magnitude comparable to
Q0 product(h_i)/K^j with fixed sign. The second derivative bound
and the average of product(h_i)^(-1/2) give
 O_j(sqrt(E0)/K+1/sqrt(E0)), a fixed power saving. This proves
the estimate for all twists, including near the second-derivative
zero. Summation over progressions costs only divisor factors
since sum_b 1/b^2 is bounded. This establishes the claimed gain.

Finally R>=X^(delta/3) saves directly by (2) under (1) if eta
is sufficiently small. Below it, D>=X^(delta/2) and the gain
just proved pays the factor X^(eta/2) in (2). Choose eta smaller
than one third of all fixed savings. Summation over the missing
dyadic and harmonic indices costs only X^o(1). This proves (1).


## 5. Completion for all numerator sizes via MirrorConvolutionEnergy

The short-arc estimate of MirrorConvolutionEnergy (MCE) upgrades
(2) to

                 X^(1+o(1))/R                                  (8)

for every F>=X^delta, and in (1) REMOVES the condition on A.
Thus the actual oriented mirror q<q', with either first side,
is power smaller throughout G>=X^delta, F>=X^delta, including
the small numerators. This remains a paper estimate, not the
full triangle; G or F below fixed powers are not disposed of.

Here are the precise changes and order. In §1 separate all
monomial cuts and logarithms but leave V(d m) intact. After
the five coprimality openings write b=l h b1 and n1=h n.
A nonzero term requires squarefree l h, and the remaining
coefficient apart from a bounded scalar is

    c(n)=sum_{b1|n,b1 in I,(b1,E1)=1} mu(b1) b1^(i tau1),

where E1 contains l h k p and any other fixed exclusions.
In particular E1 is independent of d,t,a because (b,d) and
(b,t) have been opened; k,p are fixed. The interval I is common
by the monomial and logarithmic separations. There is no sharp
independent cutoff on the cofactor n/b1 or on n. The scale is
N=M/h, the additive variable theta=h beta comparable to h J, and
N h J=F up to fixed constants. If h J is smaller than a sufficiently
small absolute constant, subtract from c(n) the exact constant
c0 of MCE BEFORE separating V. Its contribution for each d,t,a
decays to arbitrary order by MCE §2, since theta is away from
all nonzero integers and F>=X^delta. This also applies after
the coprimality removals: no reducedness of theta is required.
For larger h J retain c(n) itself.

Now apply the earlier two-variable Abel separation of V. The
intervals on n are now admissible in MCE (1). Substitution in
the proof of (6) gives

      integral_{beta~J}|P(beta)|^2 d beta/beta
                            << X^o(1) M/h,

by MCE when h J is small, and by complete periods in h beta
when h J is bounded below. The dyadic beta range here includes
the widened smooth envelope. Coefficients remain divisor-bounded
up to logarithms so the high Fourier tail estimate is unchanged.
Hence (7) loses the entire square root of 1+T/(Y l). The same
arithmetic summation proves (8), and the same weighted summation
and reciprocal estimate of §4 give the power saving at small R.
No local energy estimate is applied to the unsubtracted pole on
a short frequency arc.

