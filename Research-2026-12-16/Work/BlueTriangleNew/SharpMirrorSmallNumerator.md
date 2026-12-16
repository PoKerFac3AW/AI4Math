# Small first numerators beyond the mirror lcm threshold

Paper argument under ordinary RH. This extends MirrorBeyondProduct and
MirrorBeyondTaper to ALL numerator sizes in their unbalanced sector.
Use the continuous sharp setup of BlueMirrorAssembly, X=N. For any
fixed 0<delta<1/10 the large-large contribution of every collection
of complete doubled boxes with
    q=gu<q'=gv,    P=GUV/X>=X^delta,   G U^3<=X^(1-delta)           (1)
is O_delta(X^(1-eta)) for some eta>0. As before both denominators
exceed sqrt(XL) and the size restrictions (1) are on boxes.
In particular the former exception Y~a<P is included. This does
not include all large-large boxes, nor the small-large term.

## 1. Local Fourier energy for the actual Mobius coefficient

Let B,D0 be at most a fixed power of X, B>=1/2, varphi a smooth
cutoff on a fixed compact subinterval of (0,infinity), |t|<=X^C,
and write
   S(beta)=sum_{(n,D0)=1} mu(n) n^(it) varphi(n/B) e(beta n).
Under RH, uniformly for 1/B <= Delta <=1,
   integral_{-Delta}^{Delta} (|S|^2+B^(-2)|S'|^2) dbeta
                    << X^o(1) B Delta.                            (2)
Fixed constant modifications of these ranges are allowed.
The derivative follows by replacing varphi by its product with the
normalized argument. All smooth functions here are fixed with bounded
seminorms.

Here are details. For fixed small epsilon>0 and sigma=1/2+epsilon,
the Mellin polynomial on the sigma line with those coefficients
satisfies
  |sum a_n n^(-sigma-iu)| <<_epsilon X^epsilon
                                (2+|t|+|u|)^epsilon,
 a_n=1_{(n,D0)=1} mu(n) n^(it) varphi(n/B).
Indeed use Mellin inversion of varphi on Re z=0 with the Dirichlet
function zeta(s)^(-1) prod_{p|D0}(1-p^(-s))^(-1), at
s=sigma+i(u-t)+z. This follows by shifting from the absolute
half-plane under RH using the classical Littlewood consequence
1/zeta(s)<<_{epsilon} (2+|Im s|)^epsilon for Re s>=1/2+epsilon.
The finite Euler product is X^o(1) by the elementary divisor
bound. Fixed powers of X here can always be absorbed by choosing
the input epsilon smaller.

Mellin Plancherel therefore gives, for 0<b<=1,
  integral_{x~B} |sum_{x<n<=(1+b)x} a_n|^2 dx
               <<_epsilon B^(2+2 epsilon) X^O(epsilon) b^(1-2 epsilon),
since the Mellin multiplier is bounded by min(C b,C/(1+|u|)).
Indeed on the full line use dx/x with weight x^(-2 sigma),
then restore the weight on the displayed interval.
For 1<=H<=c B with c small fixed, bound the additive window
(x,x+H] by the difference of (x,x+y] and (x+H,x+y], averaging
over H<=y<=2H. After the change b=y/x or b=(y-H)/(x+H) the
Jacobian divided by H is O(B/H) and 0<=b<<H/B. Thus
  integral_R |sum_{x<n<=x+H} a_n|^2 dx << X^o(1) B H.
For smaller H this follows from the disjoint intervals of length H.
Taking H a small fixed multiple of 1/Delta, ordinary Plancherel
on R for this moving sum gives (2): the interval transform is
bounded below by a constant times H throughout the specified arc.
For Delta>=1 the periodic full-circle estimate is sufficient.

The corresponding statement for sums on w~B with e'|w and weight
 mu(d w) 1_{(d w,D1)=1} w^(it) varphi(w/B)
has right side
        X^o(1) B min(Delta,1/e')                                    (3)
for 1/B<=Delta<=1, using derivatives normalized by B. Indeed either
the coefficients vanish or w=e'n reduces this to a Mobius polynomial
of length B/e' with a coprimality condition. Dilate the arc by e'
and average over full periods if e'Delta>=1. The full-circle cost
is O(B/e'). These statements include the case of bounded B/e'.

They also suffice for squared interval maxima over separated samples.
Take a smooth envelope equal to 1 on the desired doubled w range,
and cut its subinterval at half-integers. In log(w/B) any such
cut has a smooth extension with transition widths c/B away from
all sampling integers. Its Fourier transform is bounded uniformly
by C_j (1+|t|)^(-1) (1+|t|/B)^(-j) by smoothing a step.
The envelope has integral O(log(2+B)), with tails past X^C
negligible to any required power for C large. Consequently the
supremum of interval sums is bounded pointwise by the integral
of the absolute twisted sums against this SAME integrable envelope,
independent of the interval endpoints and the sample. Minkowski
in the sample norm then applies (3) uniformly. In particular this
is a maximal estimate at the sample stage, not an assertion that
one may take a supremum over t inside (2).

## 2. The local replacement for the frequency sieve

Keep exactly the opening and notation of MirrorBeyondProduct,
including g=s c, v=f b_0, u=d h z, b_0=d w, ell=h y,
J=X/(GV)=U/P, and the sharp-taper adjustments of MirrorBeyondTaper.
The first numerator a~Y is at least 1. Put
    B=V/(fd),     Z=U/(dh),     Delta=Y f d/P.
The nonempty lengths are bounded below up to absolute constants.
The actual frequencies satisfy
    0<a y/(s z)<<Delta,
since y<<sfJ/h. Also
    B Delta=VY/P>=V/P=X/(GU)>=U^2 X^delta.
Here and below any harmless endpoint constants can be absorbed.
Their spacing modulo one and multiplicity remain respectively
   >>1/(s Z^2),      <<X^o(1)(1+Delta),
exactly as in (4) of MirrorBeyondProduct, BEFORE using e'|w.
For any fixed e' allowed in (3), the squared interval maxima in
that formula (4) are now bounded by
  X^o(1) (1+Delta) (B+s Z^2) B min(Delta,1/e').                    (4')
For Delta small use disjoint neighborhoods of the distinct
frequencies of radius a small constant times min(1/B,1/(s Z^2)).
They lie in a fixed multiple of the initial arc because B Delta>>1.
Local Sobolev on each neighborhood, with the B-normalized derivative,
and (3) give (4'). For Delta bounded below use the full-circle
bound. The envelope construction above handles interval maxima.
The coprimality exclusions in the w weight are fixed in z,a,y:
they are precisely those listed in sections 2-3 of MirrorBeyondProduct.

For e'=1 use (1+Delta)min(Delta,1)<=2 Delta. Inserting (4')
in the identical Cauchy argument of (5) gives, relative to VJ,
  X^o(1) [1/(sqrt(s) f d h) + U/(sqrt(V f) d^(3/2) h^2)].
Summing as there up to f<<P L^3 yields
            X^o(1) [s^(-1/2) + U sqrt(P/V)].                       (5')
Since PU^2/V<=X^(-delta), s>=X^(delta/8) saves a power just as
before. For smaller s this estimate by itself is insufficient;
we keep the genuine signed first phase below.

## 3. The mixed coprimality at small s

For s<X^(delta/8), leave c~C=G/s and w variable. Use precisely
the original double Abel summation and the expansion
 sum_{e|c,d w} mu(e).
Take e'=e/gcd(e,d) in (4'). In (5') the same estimates for each
f,d,h acquire at most the additional factor
      min(1,1/sqrt(e' min(Delta,1)))
up to an absolute constant. All the mixed variation and the
interval restrictions are as in MirrorBeyondTaper, and we
sum c separately for each e. In particular no Mellin twist of
the c reciprocal phase is introduced.

Set E=C X^(-delta/8). For e<=E the c interval maximum, including
mu(c)^2 and all c-only coprimality exclusions, is
          << (C/e) X^(-rho)                                         (6')
for some fixed rho>0, uniformly in e. Indeed on a nonempty box
  X^delta << V/P <= O(F),   F=X a/(s C u)<<X^2,
where the first inequality uses V/P>=U^2 X^delta and a>=1.
For squarefree e write c=e n. The remaining variable n has
length H=C/e>=X^(delta/8), carries mu(n)^2 and a coprimality
condition including e, or the whole sum is zero. Expand squares
l^2|n and the coprimality by divisors p, numbering X^o(1) for p.
For l>X^kappa the total trivial cost is
O(X^o(1)(H X^(-kappa)+sqrt(H))). For l<=X^kappa and
m=lcm(l^2,p)>X^(delta/16) the cost per pair is O(H X^(-delta/16))
if nonempty. Otherwise n/m has length >=X^(delta/16).
Apply the reciprocal kth derivative test exactly as in
MirrorBeyondProduct section 3 with k>80/delta, phase parameter F
unchanged. It saves a fixed power for all interval cutoffs.
Choose kappa sufficiently small after that saving. This proves
(6'), and summing 1/e pays only a logarithm.

For e>E use the trivial c bound C/e. Since GU>>sqrt(X) and
GU^3<=X^(1-delta), we have G/U>>X^delta; hence
 E>>U X^(3 delta/4),     P<=3U.
If Delta<=1, then e'Delta>= e Y f/P >> X^(3 delta/4),
so the extra factor in (5') saves a fixed power, even after the
harmonic sum over e. If Delta>1, use instead
 sum_{e>E} e^(-1) sqrt(gcd(e,d)/e)
   <= E^(-1/4) sum_{l|d} sqrt(l) sum_{l|e} e^(-5/4)
   << E^(-1/4) X^o(1)
as in the original argument. This treats even e sharing large
factors with d. Summing over the small s gives the same power
saving because sum_{s<=X^(delta/8)} G/s<<G log X.
All remaining costs in the opening, the Fourier envelope and
the doubled boxes are X^o(1). Thus (1) holds for the entire
indicated signed sector under ordinary RH.
