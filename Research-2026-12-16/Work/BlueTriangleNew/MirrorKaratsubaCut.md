# Uniform reciprocal twists and a smaller subpower cutoff

Paper refinement under ordinary RH of BlueMirrorSubpower, with its
same two conclusions and conventions, but now one can take
  L=ceil(log(2X)), l=log L, H0=exp(A L/l^(1/3)), E=exp(L/l),
where A is a sufficiently large fixed constant. This is a smaller
common-factor threshold, not a claim about bounded common factors.
The following proves the quantitative substitutions, including the
logarithmic twists in the sharp-separation argument.

## 1. Quantitative RH inputs

Use sigma=1/2+1/l. On this line, for |t|<=X^B with fixed B,
  |zeta(sigma+it)|+|1/zeta(sigma+it)| <= exp(O_B(L/l)).          (1)
For exp(sqrt L)<=|t|<=X^B this follows directly from Carneiro and
Chandee, Bounding zeta(s) in the critical strip, Theorems 1 and 2,
https://arxiv.org/pdf/1008.4970 , in their first ranges:
 (sigma-1/2) log log |t| is bounded above and bounded away from zero.
In particular the denominator 1-(log |t|)^(1-2 sigma) is bounded
away from zero. For 4<=|t|<=exp(sqrt L) the Borel-Caratheodory
argument of BlueMirrorSubpower section 1 gives O(l sqrt L) for
the logarithm of either modulus, more than sufficient. Bounded
heights are treated by finite-order isolation as there. At larger
heights |t|>=X^B the same three-circle argument with e0=1/l
alone would NOT suffice for a .01 exponent. Instead, (1) extends
with log |t|/log log |t| in the exponent up to exp(L^2) by the
same first ranges. Beyond exp(L^2) one may use the same theorems:
along any sequence with (sigma-1/2) log log |t| unbounded pass
to a subsequence tending to infinity, where their third ranges
give o(log |t|) since sigma stays below 3/4. Bounded subsequences
use the first ranges as above. This gives the required .01 exponent
uniformly for sufficiently large X. Alternatively one can truncate
at a large fixed power of X using ordinary polynomial bounds from
the same theorems. The contour shifts only require fixed X at
infinite height. The divisor and local product bounds in section 1
of BlueMirrorSubpower are now exp(O_B(L/l)) altogether: the shift
costs X^(O(1/l)) and the absolutely convergent product logarithms
are O(l) by comparison with all integers. Write C_B for the fixed
constant accumulating all of these losses. It does not depend on A.

## 2. A twisted Karatsuba estimate

Take the parameters of BlueMirrorSubpower section 2. On a dyadic
range n~M with M>=H0^.25, |a|/M>=H0^.4,
 Q=max(|a|/M,|beta|)<=X^B,
the sum of exp(i(a/n+beta log n)) over any subinterval is
  << M exp(-c_B A³ L/l)                                        (2)
for fixed A and all sufficiently large X. Here c_B>0 is independent
of A. Put z=log Q/log M. If z<1/2, use the ordinary second or third
derivative test. On a bounded number of intervals one of |2a/n-beta|
and |3a/n-beta| is comparable to Q and has fixed sign, by subtraction.
In the second derivative case the normalized bound is
 O(sqrt Q/M+1/sqrt Q). In the third derivative case difference once
with shifts up to floor(M/sqrt Q); the averaged normalized second
derivative estimate is O(Q^.25/M+Q^(-.25)), and van der Corput adds
O(sqrt Q/M) before taking a square root. Both save a fixed positive
power of H0, more than required.

For z>=1/2 apply Karatsuba's lemma as reproduced by Y. Suzuki,
https://arxiv.org/pdf/1811.02556 , Lemma 1, pages 6-7. The phase
for e(.) is f(x)=(a/x+beta log x)/(2 pi), with
  |f^(j)(x)|/j! = |a/x-beta/j| x^(-j)/(2 pi).
Cover [M,2M] by O(1) windows [x0,x0+P], P=M/100, starting anywhere
needed for the subinterval in question; the last partial sum can
use the full derivative window extending slightly to the right.
Choose k=ceil(32 z), with candidate integer derivative ranges
  4z<=j<=6z   or   8z<=j<=10z.
On each window at least one entire range has |a/x-beta/j|>>Q/(1+z)
uniformly: if the two terms have opposite signs this is immediate;
otherwise beta x/a varies by a relative factor <=1.01 and cannot
come within relative distance .05 of both separated j ranges.
More explicitly, away from that relative neighborhood their
difference dominates a constant times max(|a|/x,|beta|/j).
Each range contains at least z integers (for z in [1/2,1) at least
one), and k<=34z. On the selected orders
   P^(-.94j) <= |f^(j)(x)|/j! <= P^(-.50j).
Indeed the effective exponent on M is -1+z/j between -.90 and
-.75, and all constants exponential in j and the factor 1+z
are swallowed by the margins. At order k+1 the upper bound
P^(-.96(k+1)) follows since z/(k+1)<=1/32.
The lemma therefore applies with c0=1/40,c1=.96,c2=.94,c3=.50;
its constant and gamma are independent of k. It gives
 O(M exp(-c (log M)^3/(log Q)^2)),
which proves (2) by the displayed hypotheses. No bound for a pure
reciprocal was directly substituted for a logarithmically twisted one.

## 3. Transfer to the actual common-factor weight

Use sections 3-4 of BlueMirrorSubpower with (1) in place of its
loss D0. The outer dyadic rectangles are still summable by the
.01 bound above. For the divisibility index l0>H0^.1 and the
progressions w>N0^.5 (N0=G/l0) with l0<=H0^.1 the old fixed
power of H0 absorbs all exp(C_B L/l) factors. Otherwise the
remaining M=N0/w>=H0^.45 and reciprocal parameter comparable to
T>=sqrt H0 satisfy (2), after absorbing harmless fixed constants.
The sum over b,c of 1/lcm(b²,c) contributes only the original
divisor loss. First fix all height and separation exponents, then
choose A so large that c_B A³>C_B+3. This gives the claimed X/E
bound for the high-frequency common-factor sector. For the low
frequency sector of the same global averaged variant, sqrt(T/G)
<=H0^(-1/4) pays all these losses, while the edge P<=8 is exactly
the same small fixed-margin case of MirrorLowEdge. The proof
does not assert small-g cancellation for the complementary part.

