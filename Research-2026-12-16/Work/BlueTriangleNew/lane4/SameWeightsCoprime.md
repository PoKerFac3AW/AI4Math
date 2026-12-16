# Keeping the actual two identical Selberg weights: only exact gcd one remains

Paper proof under ordinary RH. Use CrossDilation.md and JointCofactor.md
including the same smooth shell h. Assume in addition G0>=V K^nu for
some fixed nu>0. One example is
  R0=K^.90,  G0=K^.005,  V=K^.004,  delta=.001,  D=8 R0 G0 V.
Then G0 V=R0^.01 and R0 G0 V^2=K^.913. These parameters keep the
actual equal-dilation contraction (<.99) and the **same** weights
on both sides. We prove, with some c>0 depending on delta and nu,
  B(K,K)=sum_{d,e>=2,(d,e)=1} a_d a_e B(K/d,K/e)+O(K^(1-c)).               (10)
Equivalently the mixed contribution with gcd>1 is minus the full
diagonal to this accuracy. This does not bound the coprime sum.
It differs from SeparatedCoprimeTransfer: no input weights are changed
relative to the selected symmetric expansion above. The smooth h and
the additional dilation room G0 are essential to this proof.
There is no retroactive claim for V=K^.008 with G0=K^.001.

## 1. A signed cutoff in the divisor variable

Take a fixed smooth function f on the nonnegative axis equal to one
through 1/2 and zero from 1 on, and define
  P(g)=sum_{j|g} mu(j) f(j/G0).
For g<=G0/2 this equals 1_{g=1}. By CrossDilation §1,
  sum_{d,e>=2} a_d a_e P((d,e)) B(K/d,K/e)
    = B(K,K)+O_A(K^(-A)).
Indeed every j>1 in this expansion is <=G0, so the corresponding
multiple sum vanishes on both sides. Now the excess over (10) is
supported on g>G0/2. Insert a smooth dyadic partition on the entire
positive axis. A nonzero excess requires G>=G0/4; for large K these
blocks have g>1 throughout. On them we need to bound the *weighted*
P(g) sum, including A=B=1 in JointCofactor notation; using the
unweighted estimate on this signed tail without proof would not suffice.

## 2. The weighted joint series

Mellin invert f on Re l=4c0 with c0=1/log K. Use Re v=c0, Re w=2c0
for the two Perron variables in JointCofactor. Their earlier errors
are unchanged. The new multiplier is
  ftilde(l) G0^l prod_{p|g}(1-p^(-l)).
Its absolute integral costs at most a power of log K times 2^omega(g).
Indeed integration by parts on the fixed derivative support gives
rapid decay with only the usual simple pole at zero. In the local
Z3 factor replace S by S(1-p^(-l)). Thus, besides the old zeta factors,
one obtains
   zeta(s+l+v) zeta(s+l+w) / [zeta(s+l) zeta(s+l+v+w)].
The linear coefficient in p^(-s) changed by
 -p^(-l) (1-p^(-v))(1-p^(-w)),
as required. All higher products still converge absolutely in the
error factor for real parts of s,u,u' at least 1/2+eta, with fixed
small eta>0. Neither shifted denominator can vanish by RH.
The new Mellin integral can run over the whole vertical line; polynomial
growth in Im l is absorbed by ftilde. Initially all series converge
absolutely. The finite Perron replacements precede the new inversion,
so g was originally on its compact dyadic support at that step.

Proceed as in JointCofactor §3. The two new s poles, in addition to
1 and 1-v-w, are 1-l-v and 1-l-w. All four are separated in real
part: their offsets from 1 are 0,3c0,5c0,6c0. Therefore other pole
losses are at most logarithmic, even at coincident imaginary heights.
The s=1-v-w residue still gets the double Perron factor 1/M up to
K^epsilon. At s=1-l-v, integrating the rapidly decaying alpha,beta
and l heights leaves
   << K^epsilon (1+|t+Im v|)^(-4)
apart from the small real powers already allowed in JointCofactor.
This follows by convolution of the three transform majorants there
with that of ftilde. Integrating dv/|v| now costs O(K^epsilon/M),
by separating |Im v|>=|t|/2 from its complement. The other Perron
integral costs only logarithms. The pole 1-l-w is identical with w.
The line estimate is unchanged, so the weighted version of (8)
holds, now including all cofactor pairs as desired.

Using the same two actual zero saddles as in CrossDilation, the error
per dyadic G is therefore
   << K^(1+epsilon) (sqrt(M/G)+1/sqrt M).
Since G>=G0/4>=V K^nu/4 and M is between constant multiples of
K^delta and V, this proves (10), for instance with any fixed
0<c<min(nu,delta)/2 by making the intermediate epsilons small.
The same result holds after summing O(log K) such smooth shells.
No application to an arbitrary frequency profile of only bounded
L1 norm, or to unsmoothed gcd thresholds within the large tail,
is intended.

