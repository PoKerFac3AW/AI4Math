# Reaching the 4/5 peak exponent on the actual middle band

Paper proof under ordinary RH. Completes the small gap left by
ActualJointPeakTest (AJPT) in its LARGE-VALUE threshold, not the
small-value part of the triangle. For the genuine P of BlueMirrorAssembly
and each epsilon>0,
 int_{L^8/X < alpha < 1/L^2, |P(alpha)|>X^(4/5+epsilon)}
                  |P(alpha)|^2 d alpha/alpha <<_epsilon X L^2.             (1)
No GRH is imposed. The proof below does not claim (1) with epsilon=0.
The new input is a hybrid zero count only a fixed distance from 1.
In this range the logarithm-free difficulty disappears and the direct
Weyl detector below suffices. Its motivation is the contour method in
Pintz, https://arxiv.org/pdf/1804.05552 section 3, with Petrow--Young
in place of the older 3/16 estimate. We give the detector proof.

## 1. Hybrid Weyl detector

Let Q be large. For .9<=sigma<=.96, delta=1-sigma, the zeros
beta>=sigma, |gamma|<=Q/d, of all primitive characters of conductor
d<=Q, counted with multiplicity, number at most
       <<_e Q^(A(delta) delta + e),
       A(delta)=2(3-4delta)/(3(1-4delta)(1-2delta))                         (2)
for any e>0. Conductor one has no such zeros under RH.
The only subconvex estimate needed is Petrow--Young, The fourth
moment of Dirichlet L-functions along a coset and the Weyl bound,
https://arxiv.org/pdf/1908.10346 Theorem 1.1:
 |L(1/2+it,chi)| <<_e (d(1+|t|))^(1/6+e)
for primitive characters, unrestricted conductor. For an induced
character the omitted Euler factors on that line cost at most the
divisor function of the inducing modulus's multiple (the actual
modulus of the imprimitive character), hence Q^o(1) below.

Work in one doubled conductor interval D<d<=2D, 1<=D<=Q.
Thus all ordinates are bounded by Q/D, and the product of
one character with the conjugate of another is a character modulo
the lcm, at most 4D^2, of analytic conductor O(Q^2) at the difference
height. Arbitrarily small losses Q^o(1) below mean a bound by
C_eta Q^eta for any fixed eta>0. Fix a small margin h>0 and set
  U=Q^(2/(3(1-4delta))+h),
  Z=(Q^(1/3) U)^(1/(1-2delta)) Q^h,
  a_n=sum_{m|n,m<=U} mu(m).
Then a_1=1 and a_n=0 for 1<n<=U. For every counted zero rho of chi,
  sum_{n>=1} a_n chi(n)n^(-rho) exp(-n/Z)
    = int_(2) L(rho+s,chi)
         (sum_{m<=U} mu(m)chi(m)m^(-rho-s)) Gamma(s) Z^s ds/(2 pi i)
    << Q^(1/6+o(1)) sqrt(U) Z^(-1/2+delta) = o(1).                          (3)
Shift to Re s=1/2-beta. The pole of Gamma at zero is canceled by
the zero, and the character is nonprincipal. The new line is bounded
away from Gamma poles, the finite sum is O(sqrt U), and the Weyl
bound integrates against exponential decay, giving (3). Thus
the portion n>U has modulus >=1/2 for large Q, uniformly.

Choose a smooth real cutoff w, zero on [0,1/2], one on [1,infinity).
Use the coefficient vector
       c_n=a_n n^(-1/2) exp(-n/(2Z)),
and the rows indexed by the J counted zeros in this group,
       V_{rho,n}=chi(n)n^(1/2-rho) w(n/U) exp(-n/(2Z)).
The squared norm of c is log-power bounded by |a_n|<=tau(n)
and the standard divisor second moment. Each row applied to c
is exactly the tail in (3). We bound the row sums of |V V^*|.

Insert a smooth dyadic partition on n~N with N>=U/4. For a pair
rho_i,rho_j set b=beta_i+beta_j-1, t=gamma_i-gamma_j. The sum is
   sum_n (chi_i conjugate(chi_j))(n) n^(-b-it) W_N(n/N)
with W_N smooth supported in [1/2,2] and each fixed-order derivative
O_A((1+N/Z)^(-A)) for each A. Mellin inversion and shifting the
argument of the associated L-function to real part 1/2 give a
nonresidue term
   <<_A Q^(1/3+o(1)) N^(-1/2+2delta)(1+N/Z)^(-A).
Indeed the Mellin transform decays rapidly uniformly, and the
modulus-height product is O(Q^2(1+|v|)) at displacement v. Summing
the doubled ranges costs
   << Q^(1/3+o(1)) U^(-1/2+2delta) << Q^(-h/5)
for sufficiently large Q. This holds also for a principal product
after separating its pole, since the critical-line estimate for
zeta is included in the Weyl bound.

A pole occurs only for identical primitive characters by uniqueness
of induction. Its contribution summed over N is at most
    << Z^(2delta)(1+|t|)^(-2),
since the residue is bounded by one, the Mellin argument is
1-b-it and sum_N N^(2delta)(1+N/Z)^(-3)<<Z^(2delta) uniformly
for delta>=.04. By the usual unit-interval zero count with
multiplicity for this one character, its row sum costs
O(Z^(2delta) log(2Q)). Therefore the Gram bound gives
  J/4 <= ||V c||_2^2 << (log(2Q))^C (Z^(2delta) + J Q^(-h/5)).
Absorb the last term. The exponent of Q in Z^(2delta) equals
A(delta) delta + O(h); summing the O(log Q) groups and choosing h
sufficiently small proves (2). Only fixed positive margins are
used. In particular (2) is not being used as a log-free estimate
as sigma tends to 1.

## 2. Applying both tests

Keep AJPT's alpha=a/q+h'/X, s=log_X(q(1+|h'|)), and R=X^.4.
The central approximant and the Vaughan complement, and all
beta<=.8, obey the O(X^(.8+o(1))) pointwise tests in AJPT section 1
and ActualPrimePeakTest. The pole and beta>=.96 are paid in energy
on the whole arc union by MirrorThreeFifths section 2: the argument
there also applies at R=X^.4 since 4.8*.4<2, with height exponent
slightly above .4. This is the only use of that section; it needs
no restriction on X alpha beyond the noncentral arc condition.

For .8<=beta<=.9 the two tests of AJPT already give .8+epsilon:
the second-norm energy test covers s<1/3 with a fixed margin, and
the pointwise exponent J(beta,s)=beta+(1.5-2beta)s is decreasing
in s with J(beta,1/3)=.5+beta/3<=.8.

For .9<=beta<=.96 put delta=1-beta and
            S(beta)=2/(2+A(delta)).
Here the fixed-conductor exponent remains Jutila's 2+e. In the
all-conductor count replace AJPT's exponent by (2). The extra Q^e
is harmless since delta>=.04. Precisely, on a strip [b,b'] inside
this interval and subregion s<=s1<S(b), fix a t strictly between
s1 and S(b), take Q=X^t and keep heights <=Q/d for conductor d.
The remaining tails are negligible by nonstationary phase. All
conductors contributing in the subregion are <=Q. The squared
sparse gcd norm of the vector of primitive second norms, divided
by X before taking that norm, is bounded up to log powers by
  X^(-2(1-b')) Q^((2+A(1-b))(1-b)+O(e)).
This follows exactly as in ActualConductorAmplification sections
1 and 3: maximum count times total count, and the support-size
spectral bound. Thus one can pay the energy provided the strip
width and e are sufficiently small compared to S(b)-s1. The
same pointwise estimate J applies on the remainder by Jutila
at the common modulus as in AJPT.

Throughout this compact range J(beta,S(beta))<.8 strictly.
Equivalently
       (.2-delta) A(delta) < .6-2delta.
After clearing positive denominators, the difference is
   .6-9.2 delta+42.4 delta^2-48 delta^3,
which decreases on [.04,.1] and equals .056 at .1.
Choose a fixed small margin in s, then a sufficiently fine finite
partition in beta and sufficiently small exponent losses. This
makes the energy test valid on the lower side of each cut, and
the pointwise exponents at most .8+epsilon/2 on the upper side.
The same order of choices works on [.8,.9], allowing epsilon there.
All frequency cutoffs on a strip may be chosen separately, since
the same original zero transforms are used and the discarded
tails are uniformly negligible. On the set in (1) the pointwise
pieces total less than |P|/2 for large X. Cauchy over the finitely
many energy pieces proves (1).

