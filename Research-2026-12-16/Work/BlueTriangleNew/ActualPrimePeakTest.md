# Pointwise deletion of the lower zeros before the amplitude test

The following consequence for the genuine P does not require the
arc energy of the low zeros. It improves the global large-value
threshold of ActualConductorAmplification. Work on the original
middle support L^8/X<alpha<1/L^2. Under ordinary RH,
  int_{|P(alpha)|>X^(5/6+epsilon)} |P(alpha)|^2 d alpha/alpha
                <<_epsilon X L^2.                              (1)
No Dirichlet GRH is assumed. The stronger cutoff X^.8 L^4
on the small-H range of ActualHybridPrimeSieve is separate.
The low-amplitude remainder is not bounded by (1).

Take theta<1/3 fixed sufficiently close to 1/3,
R=X^theta. Outside the noncentral rational arcs U as defined
in ActualPrimeMajorArcs the Vaughan bound X^(1-theta/2)L^4
and the ordinary RH bound for the central approximant
sqrt X (1+R)L^2 suffice, both <X^(5/6+epsilon)/4.
Inside, write alpha=a/q+h/X with |h|<=2R/q. In the induced
character expansion retain the pole and the zeros beta>.8.
Call the result G(a,q,h), including the Gauss coefficients.
For this part alone the proof of ActualConductorAmplification
sections 1-3 gives
    sum_{a,q} int |G(a,q,h)|^2 d alpha/alpha << X L^2,          (2)
since for any theta<t<1/3 and Q=X^t the high-zero strips there
cost exp((-2+(6+o(1))t)j), with o(1) an arbitrarily small
fixed allowance. Use the same individual cutoff |gamma|<=Q/r
at primitive conductor r. Formula errors, nonunit prime powers
and the background cost O(R L^C) pointwise after recombination:
the primitive errors are O(L^C) per character by the left-line
shift, and each Gauss coefficient is O(sqrt q/phi(q)).

For the remaining zeros put Y=1+|h|, Z=qY<=3R. In the
notation of ActualPrimeMajorArcs the normalized zero transform
    int A(x) x^(beta-1+i gamma) e(-h x) dx
is O(L^C Y^(-1/2)) uniformly for 0<=beta<=.8. This follows
by taking log x and the second derivative test: for |h|>=1
the absolute second derivative is >>|h|/L^2 on the support,
and the variation and sup of the amplitude cost log powers.
When |gamma|>Y X^u for any fixed sufficiently small u>0,
repeated integrations by parts in log x permit discarding
the transform to arbitrary power accuracy (in all sums).
All constants may depend on u.

We can count all the remaining zeros for the characters
induced to the SAME modulus q, rather than opening the
sum over conductors separately. The primitive inducers
give distinct characters, and imprimitive extra Euler factors
do not remove any zeros in the open critical strip. For
beta<=.5 the crude total count is O(Z X^u L); for
sigma<=beta<=.8, .5<sigma<=.8, use the fixed modulus bound
   <<_u (Z X^u)^((7/3)(1-sigma)+u)
from Chen-Gupta-Li, https://arxiv.org/pdf/2507.08296
Theorem 1.2. The larger of 2 and Y X^u can be used throughout.
Splitting the beta range into fixed strips of width <=u
(and treating the first by crude counting) proves a pointwise
bound for the sum of all omitted zero contributions of
   <<_u X^O(u) max_{.5<=sigma<=.8}
           X^sigma Z^((7/3)(1-sigma)-1/2)
       <<_u X^(.8+O(u)).
Indeed the Gauss bound supplies q^(-1/2) up to log powers,
and the transform supplies Y^(-1/2). Since Z<=3X^(1/3),
the expression increases in sigma and at .8 its exponent
on Z is -1/30. Even the classical fixed modulus 12/5 would
suffice, giving -1/50. Thus the omitted part is less than
X^(5/6+epsilon)/4 for small enough u and sufficiently large X.

On the tested set |P|<=2|G| pointwise. Apply (2) there to
obtain (1). Note that this argument estimates the genuine
large values without asserting that the entire major arcs
at radius exponent 1/3 have small positive energy.

## 2. A larger region for the exponent 4/5

For every fixed 0<d<2/15 and epsilon>0 we have unconditionally
  int_{alpha>=X^(-d), |P(alpha)|>X^(.8+epsilon)}
        |P(alpha)|^2 d alpha/alpha <<_{d,epsilon} X L^2          (3)
on the same middle support. This is a large-value test, not
a bound on the complete arcs for this d. In particular one
must not simply remove the d restriction of ActualHybridPrimeSieve
(1). We combine the pre-sieve in that file with a second
pointwise deletion and short character sums.

Use theta=.4, R=X^.4. Vaughan pays outside U (the central
approximant is absent). Inside, set Z=q(1+|h|) as above.
For Z<=X^(1/3-v), v>0 a sufficiently small fixed constant,
use (2) and the preceding low-zero pointwise proof with
theta=1/3-v: the pointwise low-zero exponent .8+O(u)
is below the test threshold after choosing u sufficiently small.
These smaller arcs are indeed included in the U of that proof.
Thus from now on Z>X^(1/3-v). Keep only the pole and zeros
beta>.9, up to height X^t/r, with t>.4 sufficiently close
to .4. Formula errors are still negligible. The previous
pointwise deletion through .8 applies unchanged, since
Z<=3X^.4 and (7/3)*.4<1. For .8<beta<=.9 use Jutila
(1.7) at the common modulus q, with height (1+|h|)X^u,
giving the bound
   <<_u X^O(u) max_{.8<=sigma<=.9} X^sigma Z^(2(1-sigma)-1/2)
   <<_u X^(.8+.3v+O(u)).
The maximum is at .9, using Z<=3X^.4, and the last inequality
uses the lower bound on Z. Take v and then u small enough
in terms of epsilon. The discarded sum is again less than
one half the test threshold.

For the retained terms repeat ActualHybridPrimeSieve sections
2-4 with the following specific changes.
* The aggregate squared norm of primitive pole and beta>.9
  inputs is still O(X^2) by (3) of that file. Indeed for the
  complement use the identical Gram proof with beta<=.9;
  the saving in the exponent of X is now .1(2-4.8t)>0
  before arbitrarily small losses. No X^d factor is needed
  in this diagonal estimate.
* Choose b0 with 3d/2<b0<1-2t, possible by d<2/15.
  For q<=X^b0 keep the small-conductor proof intact. For
  book-keeping one can first define the retained sum on the
  whole h interval, and extend each squared integral to
  |h|<=2R/q before expanding, regardless of Z and the
  amplitude test. The a range can be enlarged to all
  q X^(-d)/2<=a<=q in this extension.
* On q~X^b>X^b0 replace Polya-Vinogradov by the classical
  Burgess estimate with parameter 3 for arbitrary modulus
  (Burgess, On character sums and L-series II, Proc. London
  Math. Soc. 13 (1963), 524-536). For a nonprincipal
  character mod q and a length A<=q the bound is
  O_e(A^(2/3) q^(1/9+e)). For an imprimitive character
  use inclusion-exclusion on extra primes and the primitive
  estimate, removing complete periods if necessary, absorbing
  divisor factors in q^e. Summing dyadic A>=q X^(-d)/2
  with weight 1/a by partial summation thus costs
                 <<_e X^(d/3) q^(-2/9+e).
  The identical-character diagonal still uses (3) there
  and the two rebates. For the distinct terms, the squared
  gcd norm in section 4 now only needs the strips up to .1L,
  hence its exponent is max(0,.1(4t+2b-2))+O(e).
  The combined exponent relative to X is therefore
           d/3-2b/9+max(0,.1(4t+2b-2))+O(e).
  This is decreasing in b, since .2<2/9. At b=b0 the max
  vanishes and d/3-2b0/9<0. Choose e sufficiently small.
These estimates prove (3). The stated original Burgess source is
https://academic.oup.com/plms/article-abstract/s3-13/1/524/1531374 .
For d<.1 the earlier Polya-Vinogradov argument alone suffices,
taking 2d<b0<1-2t.
