# Removing the first frequency threshold with global cutoff averaging

This is a variant of the ENTIRE BlueMirrorAssembly decomposition
under ordinary RH. It is not an estimate of a selected sum with
the old fixed logarithms. The integer taper and its edge positions
are unchanged, as are the original sharp triangle and X=N.
Let L=ceil(log(2X)), P=GUV/X. Use a smooth dyadic partition
of unity in g, with G/2<=g<=2G. Keep ordinary dyadic u,v,a
with indices U,V,Y and q=gu<q'=gv, gcd(u,v)=1. For fixed
0<delta<.01, the sum over any set of large-large boxes satisfying
       P>8,     G>=U X^delta,     U^3<=X^(1-delta),
                  (GU)^2>=X^(1+delta)                            (A)
is O_delta(X^(1-eta)) for some eta>0. There is no Y condition.
In particular the GU^3>=X part in SharpMirrorTwoPhases needs
only the first three tests of (A). Ranges crossing D=X are NOT
included in this extension. The power-saving for G>U concerns
the stated boxes together with all other conditions in (A), not
all G>U. All assertions are paper estimates.

## 1. The global variant

Take a nonnegative Gevrey-2 weight of integral 1 compactly
supported in (5/2,3), and on BOTH sides replace b_q with
    b*_q=mu(q)/q sum_{m<=3X/q,(m,q)=1} mu(m)/m B(qm/X),
    B(t)=int W0(r) log_+(r/t) dr .
Here Gevrey-2 means j-th derivatives bounded by C^(j+1)(j!)^2.
Such cutoffs are obtained from exp(-1/t) on t>0, extended by
zero to t<=0, using products, integration and scaling; the bound
follows by Cauchy's formula on disks of radius t/2. One may use
a difference of dilations of a smooth step for the partition
in g, and Gevrey-2 steps for the middle support w of W.

For every r in that support and 1<n<=2X,
    sum_{d|n} mu(d) log(r X/d)=Lambda(n).
Expand divisibility by reduced fractions as usual. Consequently
the assembly identity still holds with b*, from the start,
by averaging each side independently over r (not one common r).
All middle-tail and lower/upper taper errors are unchanged.
The small-square and diagonal arguments use |b*_q|<<1/phi(q)
by the original uniform bound with rX in place of 3X. The
D<=X large-large estimate uses exactly the same absolute and
variation bounds, since the arguments rX in the two logarithms
may vary independently through a constant factor. For any
other sector requiring completion one must still sum the FULL
second support before applying a collapse identity; with b*
the corresponding log_+(3X/(ge f)) in MirrorCollapsed (2)
is replaced by B(ge f/X) by linearity. Other estimates at
individual parameters can be averaged whenever uniform in both
cutoffs. No peeling of a hard g subinterval from (A) is permitted.

In (A) the lower large-denominator cutoff is redundant, D>X
holds throughout, and u>1 since gv<=3X. A hard upper limit
q,q'<=3X can be dropped due to the support of B. The first
numerator restrictions a>0 and a<gu cause no boundary at the
upper end: once the first narrow kernel restricts the displacement
t=X(alpha-a/(gu)) to O(L^3), the middle support implies
a/(gu)<2/L^2. The first real phase parameter T=XY/(GU)
is at least c L^8 on all contributing boxes. For j>=1, derivatives
in the log coordinate of B up to order j are O(C^(j+1)(j!)^2),
by differentiating twice first. The zeroth order is O(L)
on our ranges.

## 2. A smooth interpolation without moving an integer

Write chi for the very same integer taper in BlueMirrorAssembly,
before multiplication by exp(-n/X), and H(t) its finite Fourier
sum using e(-nt). Put
       chi0(x)=int_{-1/2}^{1/2} H(t) e(xt) dt .
This is exact at EVERY integer by orthogonality. Differencing the
two ramps and using the L short boxes gives
  |H(t)| << min(X,1/|t|) min(1,C L^3/(X |t|))^L
on this interval, as in that file. Integrating at orders
0<=j<=L/2 gives
  X^j |chi0^(j)(x)| << L (C L^3)^j .
Multiply by a fixed Gevrey-2 cutoff equal to one on [0,2X]
and supported on [-X,3X], scaled from the unit scale. This
preserves all integer values and the derivative bounds up to
enlarging C. This interpolation is needed only within the
short-step integrals below. In the interval-maximum estimates
one can retain the original mixed-variation proof unchanged.

## 3. Application to the short steps only

Apply SharpMirrorTwoPhases through section 5. Large S F is
unchanged, since its argument was absolute. In the c',w''
sum used there split after c' coprimality and square expansion
at m0=lcm(l,n^2)=c0 R/T, R=C/E, with c0 a sufficiently small
constant. Here m0 is the c' step, unrelated to the e-smooth
variable m from section 2 of that file. For the LONG steps
m0>c0 R/T use that file's proof unchanged (including Abel
summation and Cauchy), obtaining as squared multiplier
    X^o(1) [1/C + T/(CYZ)] ,                                     (B)
with Z=U/(dh). The estimates concern maxima of sums of long
steps taken together: Cauchy over l|the fixed sample product,
then weighted Cauchy over n, precedes the tree inequality as
in (9) of that file.

For SHORT steps do NOT apply Abel summation. Fix w'' as well
as the other parameters, and sum directly over the progression
c'=m0 k with the smooth g partition in place. Use v dyadic and
the original parameters, in particular no artificial hard
c' interval or cutoff on ell depending on c' is inserted.
Set x=c'/R. Up to polynomial prefactors the inner sum takes
the form
   sum_{k in Z} A(m0 k/R) e(T b/(m0 k/R)),   b=(a/Y)EZ/(e z).
The expression is defined as zero off the compact x support
inside (0,infinity), and b is bounded above and below by
positive constants. On this support, for 0<=j<=floor(L/4),
   |A^(j)(x)| <= X^O(1) (C1 L^3)^j,                               (C)
where the polynomial prefactor is independent of j. Indeed,
the two B factors, the g partition, and W(a/(gu)+t/X) after
scaling satisfy this by their Gevrey bounds. For W, on its
support alpha is comparable to a/(gu), and its denominator
has the usual analytic scaled derivative bounds j! C^j/alpha.
The remaining taper is evaluated at c d w ell=O(X) linear in
x, with exp(-c d w ell/X) and e(-t c d w ell/X); section 2 and
|t|<<L^3 suffice. In taking compositions with reciprocal and
log coordinates one uses that an analytic inner map has Taylor
coefficients O(C^j) for positive orders in these scaled variables:
the j-th derivative of a composite is bounded by the sum over
1<=i<=j of j!/i! times the outer i-th derivative times
binom(j-1,i-1) C^j. As j!/i!<=L^(j-i), this preserves (C).
The integer kernel in t is fixed and needs no derivatives.

Poisson gives integrals with phase T b/x-h R x/m0, h integral.
The phase derivative has size comparable to D0=T+|h| R/m0,
since R/m0>=T/c0. Its reciprocal is analytic on a fixed complex
neighborhood of the support with absolute bound O(1/D0)
(use the strict separation for h nonzero). Repeating integration
by parts j=floor(L/4) times therefore bounds the integral by
    X^O(1) (C2 L^4 / D0)^j.
For instance distribute j derivatives on the original amplitude
and j reciprocal factors. The Leibniz coefficient for each
distribution is at most j! divided by the product of the
derivative-order factorials; the analytic bounds cancel the
factorials on reciprocal factors. There are at most 4^j such
distributions, proving the displayed bound. Summing h and
multiplying by R/m0 is smaller than every inverse power of X,
since T>>L^8. This allows completely trivial treatment of all
other integer and displacement sums in this branch.

## 4. First coefficient and summation

For the second coefficient in (6) of SharpMirrorTwoPhases
use (B) exactly as before. Its squared cost apart from the d,h
denominators is bounded by
       X^(kappa+o(1)) (U^3/X + (U/G) d h),  kappa=delta/10.
These terms are summable with the existing d^(-3/2) h^(-2).

For the first coefficient, s>=X^(delta/4) or E>=X^(delta/4)
suffices by the original trivial c' bound on the FULL sum before
step splitting. One can also use this bound for the long-step
part alone with X^o(1) loss: each integer carries at most
subpower divisor multiplicity. For s,E smaller, R>>X^(delta/2).
If T>=X^(delta/8), the original reciprocal derivative estimate
applies to the full c' interval sums, giving a uniform extra
power as in SharpMirrorTwoPhases section 4. Here to combine both
coefficients rigorously apply this derivative estimate to the
long steps by subtracting the sharp-interval short-step sum
bounded by O(X^o(1) R/T) in that file's section 5. Finally for
T<X^(delta/8) the long-step c' interval sums are small even
absolutely: every nonempty step satisfies m0<=O(R), and
   sum_{l|the sample product} sum_{n:m0>c0 R/T} R/m0
        << X^o(1) R (T/R)^(1/4).
Indeed m0>=n^2 and summing n^(-3/2) costs a constant.
This proves the first-coefficient saving uniformly in d,h.
Harmonic sums cost only subpowers, finishing (A).

