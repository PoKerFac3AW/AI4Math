# Fourth moment of the Weyl detector and the 19/24 transition

Paper proof, ordinary RH (used to ignore the zeta conductor).
Companion to MirrorWeylDetector (MWD). Improves the all-conductor
detector for the real prime peak test; the complementary minor-arc
estimate and beta<=.8 are separate. This does not estimate the
small-value remainder of the triangle.

## 1. Strengthened hybrid count

For .04<=delta=1-sigma<=1/8 set
    u=2/(3(1-4delta)),   z=(1/3+max(1,u))/(1-delta),
    A4(delta)=2 z.
The number of zeros with multiplicity of primitive characters
of conductors d<=Q at beta>=sigma, |gamma|<=Q/d is
                  <<_e Q^(A4(delta) delta+e).                     (1)
This strengthens (2) of MWD on the portion where the fourth moment
beats the trivial mollifier estimate. The constants are uniform
on this fixed compact range. It does not claim log-free bounds
as delta tends to zero.

Fix small h>0, U=Q^(u+h), Z=Q^(z+2h), and take one conductor group
D<d<=2D as in MWD, with D>=1, T=Q/D. We have Z>U for h small.
Keep the coefficients a_n, row matrix V, cutoff and c of that file.
Write M(s,chi)=sum_{m<=U} mu(m) chi(m) m^(-s).
For each zero rho call the full left side of MWD (3) B(rho).
The same contour motion and Petrow--Young bound give
 |B(rho)| << Q^(1/6+o(1)) Z^(-1/2+delta)
               int_R exp(-|v|) |M(1/2+i(gamma+v),chi)| dv.
The critical line after shifting is essential: no beta dependence
remains in M. The factor exp(-|v|) absorbs the polynomial growth
from the Weyl estimate because Gamma decays with rate pi/2.

For each fixed chi, the unit zero count bounds the sum over
|gamma|<=T of exp(-|w-gamma|) by O(log(2Q)), with exponential
decay beyond T. By Holder in v followed by summation over all
the zeros, we obtain
 sum_rho |B(rho)|^4
    << Q^(2/3+o(1)) Z^(-2+4delta)
       [1+sum_{d,chi} int_{|w|<=T+100 log Q}
                           |M(1/2+iw,chi)|^4 dw].
Beyond the displayed interval the trivial O(sqrt U) bound suffices.
Apply BlueMirrorHybrid (2) (the elementary multiplicative hybrid
large sieve) to M^2, of length U^2 and coefficients bounded by
tau(n)/sqrt n. Their squared sum costs at most O(log^4(2U)).
Splitting into doubled n ranges and using Cauchy costs only log
powers. This gives
 sum_rho |B(rho)|^4
    << Q^(2/3+o(1)) Z^(-2+4delta) (Q^2+U^2),                     (2)
since D^2(T+100 log Q)<<Q^2 log Q. The same hybrid sieve proof
covers D=1 by the ordinary single-character integral estimate.

The zeros with |B(rho)|>1/4 are counted using (2), multiplied by
4^4. Their number is <=Q^(2delta z+O(h)+o(1)), by the identity
    2/3+2 max(1,u) = (2-2delta)z.
Every other zero has tail of modulus >=1/2 since a_1=1 and
a_n=0 for 1<n<=U, so the argument of MWD section 1 from its
coefficient vector onwards applies unchanged to just these rows.
In particular the nonresidue Gram entries are bounded by
 Q^(1/3+o(1)) U^(-1/2+2delta) << Q^(-h/5)
since 1/2-2delta>=1/4. The pole row contribution is
O(Z^(2delta) log(2Q)). The same absorption therefore gives
<<Q^(2delta z+O(h)+o(1)) such rows. Choose h sufficiently
small in terms of e and add the O(log Q) groups, proving (1).

## 2. The peak criterion for .8<beta<.96

In AJPT and MWD notation let s=log_X(q(1+|h'|)) at displacement
h'=X(alpha-a/q), and J(beta,s)=beta+(1.5-2beta)s.
For .8<=beta<=.875 the previous log-free tests use S=1/3,
so J(beta,S)=.5+beta/3<=19/24. Fixed positive slack in the
peak threshold covers boundary losses here.

For .875<=beta<=.96 use S=2/(2+A4(delta)) in the MWD energy test.
Its reconciliation with the pointwise J test is now
                       J(beta,S)<19/24.                         (3)
Indeed this is equivalent to
            (5-24delta)(2+A4(delta)) < 24(1-4delta).
On [.04,1/12], multiply the right minus left by 3(1-delta);
the result is 2+6delta+144delta^2. On [1/12,1/8] multiply by
3(1-delta)(1-4delta); the result is
          12-170delta+696delta^2-576delta^3,
decreasing there (its increasing derivative is -23 at 1/8)
and equal to 1/2 at 1/8. Thus there is uniform room in (3).

More explicitly, on a fixed sufficiently narrow strip [b,b']
in [.875,.96] choose s1 just below S(b) and t strictly between
them. On s<=s1 cut at X^t/d and apply (1) with Q=X^t in the
two-conductor gcd bound of ACA, keeping the exponent 2+e of
Jutila at fixed modulus. The normalized energy cost before the
two Euler rebates is at most log powers times
       X^(-2(1-b')) Q^((2+A4(1-b))(1-b)+O(e)),
a power saving by choosing strip width and e after the fixed
margin in s. The extra tails are negligible by the usual
nonstationary argument. On s>s1 use the common induced modulus
and Jutila at common height X^epsilon1(1+|h'|) exactly as in
AJPT. This gives X^(19/24+epsilon) for arbitrarily small fixed
epsilon by the strict inequality and compactness. Only finitely
many strips are used. One can always use the energy estimate on
the whole relevant strip if the cutoff lies beyond it.

