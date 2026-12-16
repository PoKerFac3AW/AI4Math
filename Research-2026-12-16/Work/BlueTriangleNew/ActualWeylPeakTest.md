# Using the Maynard-Pandey-Radziwill minor arcs with the Weyl detector

Paper consequence under ordinary RH. The symbols are as in
ActualJointPeakTest (AJPT) and MirrorWeylDetector (MWD).
For all fixed epsilon>0 the original middle integral satisfies
  int_{|P(alpha)|>X^(c+epsilon)} |P(alpha)|^2 d alpha/alpha
           <<_epsilon X L^2,   c=(26+sqrt(7))/36 < .79572.      (1)
This is not a bound for the whole triangle.

## 1. Change of rational radius; uniformity in the taper

Take R=X^.41 and use U in ActualPrimeMajorArcs with this R.
For alpha outside U and larger than 2R/X use Theorem 1.1
of Maynard, Pandey and Radziwill,
https://arxiv.org/pdf/2608.14777 (preprint, p.2).
For each length N on the taper, X/(2 L^2)<=N<=3X, take its
OWN Dirichlet approximant a/q with q<=sqrt N and
|alpha-a/q|<=1/(q sqrt N). Necessarily
    B=max(q,qN|alpha-a/q|) >= R/(4 L^2).
Otherwise q<R and qX|alpha-a/q|<=R/2, contrary to the arc
or central exclusion. The theorem therefore bounds the true
von Mangoldt prefix by
   << X^o(1) (X L/sqrt R + X^(19/24)) << X^(.795+o(1)).
Partial summation with the original bounded variation taper
preserves this; the background is O(X/R), and the central
interval is O(sqrt(XR)L^C) by AJPT. All are below (1)'s test.

## 2. Rational arcs

Set s=log_X(q(1+|h|)), so s<=.41+o(1). On s<=.25 the full
energy is already paid by ActualConductorAmplification (take
radius exponent .26). On s>.25, beta<=.8, the fixed modulus
7/3 estimate in ActualPrimePeakTest gives pointwise exponent
at most, apart from arbitrarily small fixed losses,
   max_{.5<=beta<=.8} beta+s((7/3)(1-beta)-1/2)
               = .8-s/30 <= .8-1/120 < c.
Here .41<3/7, and we explicitly use Chen-Gupta-Li
https://arxiv.org/pdf/2507.08296 Theorem 1.2, not 12/5.
The pole and beta>=.96 use the energy proof of AJPT:
at .96 the Pintz exponent plus the fixed modulus 2 is
<4.8, and 4.8*.41<2 (take t just above .41). All errors
in replacing characters by primitive inducers are O(R L^C)
pointwise as before.

On .8<=beta<=.96 the local pointwise test is still
J(beta,s)=beta+(1.5-2beta)s using Jutila. For the combined
count use
    A(beta)=min(4,2(4beta-1)/(3(4beta-3)(2beta-1))).
This is Jutila up to b0=(8+sqrt(7))/12, the larger root of
96 beta^2-128 beta+38=0. On [b0,.96] apply MWD (2):
its proof in section 1 remains unchanged for .04<=delta<=.12,
since .5-2delta>=.26>1/5 in the U estimate, the Gamma shift
remains separated from its poles, and all power margins are
uniform. In particular this is NOT a log-free estimate and
the lost Q^e is used only on strips bounded away from 1.

Thus the energy test, on each fixed sufficiently narrow strip
with lower endpoint b, holds through s<S(b)=2/(A(b)+2)
with a fixed margin. As in MWD section 2 first fix the margin
in s, then choose the strip widths and all exponent losses
small compared to that margin; there is no requirement to
use exactly the same small parameter at both steps.

## 3. Checking the interface

For beta<=b0,
    J(beta,S(beta))=.5+beta/3<=.5+b0/3=c.
For beta>=b0 the sign of J(beta,S(beta))-c is the sign of
   -24 beta^3 +(70-24 c) beta^2 +(26 c-55) beta +13.5-8 c
after multiplying by 24 beta^2-26 beta+8>0. This vanishes
at b0. Its second derivative is negative on [.887,1] and
its first derivative at .887 is <-.65 since .79571<c<.79572.
Hence the pointwise exponent is at most c at every interface.
The finite partition and triangle argument of MWD give (1).

For clarity, a concrete implication of (1) is that for
T=X alpha on a doubled shell T>=X^(2c-1+eta), eta>0 fixed,
any family of at most X^(eta/2) intervals of length 1/X
per shell is harmless in aggregate. Indeed (1) already pays
the larger amplitudes globally. Below the threshold, the
absolute energy per shell on those intervals is
O(X^(2c+2epsilon+eta/2)/T), summable well within X L^2
when epsilon<eta/8. Neither a test on heights with smaller
T nor an upper bound for more diffuse concentration follows.

## 4. Endpoint 19/24 interface for an improved detector

The following parts of the same argument already reach
19/24+epsilon independently of any improvement in the
intermediate zero detector. Set R=X^(5/12).

* Off U and outside 0<alpha<=2R/X the argument of section 1
  gives O_e(X^(19/24+e)), since 1-5/24=19/24. On the central
  interval the AJPT ordinary RH estimate costs exponent
  1/2+5/24=17/24 before logarithms.
* All s<=.27 cost O(X L^2) in energy by
  ActualConductorAmplification with exponent .275. For
  s>.27, as 5/12<3/7, the pointwise low-zero bound
  in section 2 is <=X^(.8-.27/30+o(1))=X^(.791+o(1)).
  The original taper and primitive replacement errors are
  below the desired amplitude threshold.
* For beta>=.96 apply AJPT with a fixed t strictly between
  5/12 and .418. The Pintz exponent A(.96) is <2.757,
  and .418*(2+2.757)<2; this proves the required pole and
  high-zero energy estimate.
* On beta in [.8,.875] use Jutila for both counts as in AJPT.
  For s<=1/3-v the energy test costs O_v(X L^2). For
  s>1/3-v the pointwise test is at most
        X^(.5+.875/3+O(v)+o(1))=X^(19/24+O(v)+o(1)).
  Choose v sufficiently small in terms of epsilon.

Consequently to reach the new large-value threshold it suffices
to provide the same finite pointwise/energy split on beta
in [.875,.96]. The pointwise test on that interval remains
J(beta,s)=beta+(1.5-2beta)s from Jutila since s<=5/12+o(1).
No estimate for the diffuse remainder is implied by this interface.
