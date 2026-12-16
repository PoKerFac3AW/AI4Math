# Actual peak test below 0.787 up to rational scale X^0.47237

Paper under ordinary RH, not GRH. Put
   d0=(7-sqrt(13))/24,   c=(53+sqrt(13))/72=0.786188212...,
   s0=6(c-5/7)=0.431414987...,  s1=2(c-11/20)=0.472376424....
Use the genuine P of BlueMirrorAssembly and the usual middle band
L^8/X<alpha<1/L^2. On the portion admitting a reduced a/q with
              q(1+X |alpha-a/q|) <= X^s1,
one has for every fixed epsilon>0
     int_{|P|>X^(c+epsilon)} |P(alpha)|^2 d alpha/alpha
                         <<_epsilon X log^2 X.                     (1)
This includes the central fractions with numerator zero. The
statement outside the displayed rational range is still the 19/24
test of ActualWeylPeakTest and MirrorWeylFourth. This is NOT a
bound for the lower values, nor a global 0.787 claim.

## 1. From s0 to s1

Write s=log_X(q(1+|h|)), h=X(alpha-a/q). All noncentral arcs
are disjoint for large X because 2s1<1. The central case a=0
throughout s<=s1 costs O(sqrt(X(1+|h|)) L^C) pointwise by
ActualJointPeakTest (AJPT), below (1). For a>=1, alpha is
comparable to a/q and the untwisted background costs O(q) by
bounded variation. Suppose s0<=s<=s1.

For the tapered Mangoldt input use partial summation on prefixes
up to 2X, split into O(log X) intervals x<n<=2x. For x>=X^.99
the same q is eligible in Kumchev's estimate as stated in
Maynard-Pandey-Radziwill https://arxiv.org/pdf/2608.14777
Lemma 4.1, since q<=X^s1 and q|alpha-a/q|<=X^(s1-1).
With B_x=max(q,q x |alpha-a/q|), we have
   X^s min(1,x/X)/2 <= B_x <= 2X^s.
Thus x/sqrt(B_x)+x^(11/20) sqrt(B_x)
  << X^(1-s0/2)+X^(11/20+s1/2) << X^c.
For x<X^.99 use that paper's Theorem 1.1 with its own Dirichlet
approximant a'/q', q'<=sqrt x, error <=1/(q' sqrt x), applying
to the two prefixes separately with x denoting their length up
to a constant factor (or take dyadic prefix endpoints as the
parameter). When the approximant agrees, the first term costs
O(X^(1-s0/2)). Otherwise 1<=q' X^(s1-1)+q/sqrt x forces either
q'>=sqrt x/2 or q' x |alpha-a'/q'|>=x/(2q): indeed subtract the
two fractions to get
  1<=q' X^(s1-1)+q q' |alpha-a'/q'|.
The latter alternatives give x/sqrt(B'_x)<<x^(3/4)+sqrt(x q).
The other term x^(19/24) is O(X^(.99*19/24)), below X^c.
Use the large-x estimate for all dyadic intervals down to X^.99,
and the small-x estimate once for the remaining prefix (of length
at most 2X^.99). This proves the pointwise test with arbitrary
small power losses. The minor endpoint conventions cost O(log X).

## 2. Up to s0: low zeros

Use the induced primitive expansion of ActualPrimeMajorArcs with
initial exponent slightly above s0 but below .435, and its
pointwise and energy conventions as in AJPT. All s<=.27 are
paid by ActualConductorAmplification with exponent .275. For
.27<=s<=s0, cut the zeros for the pointwise tests at common height
(1+|h|)X^u, u>0 arbitrarily small, by nonstationary phase.
Each contributes O(X^(beta-s/2) L^C). All relevant characters
of conductors dividing q induce distinct characters modulo q,
with all critical-strip zeros intact. The low heights and unit
counting bound suffice at beta<=.5+u, giving exponent
.5+s/2+O(u).

For .5<beta<=5/7 the classical Ingham-type fixed modulus count
as stated on p.3 of the same Maynard-Pandey-Radziwill paper gives
exponent
     beta + s(3(1-beta)/(2-beta)-1/2)
for the total on a narrow strip, up to arbitrarily small powers
by choosing strip width and u sufficiently small. The derivative
in beta is 1-3s/(2-beta)^2>0 here. For 5/7<=beta<=.8 apply
Chen-Gupta-Li https://arxiv.org/pdf/2507.08296 Theorem 1.2,
first inequality with q1=q. The density exponent per (1-beta)
is at most 4/(1+beta): this dominates all of
  3/(2beta),  (3-10beta/3)/(1-beta),  15/(3+5beta)
on this interval, by direct cross-multiplication. Thus the
total exponent is at most
      beta + s(4(1-beta)/(1+beta)-1/2).
This is convex in beta. The two endpoint upper bounds are
5/7+s/6<=c and .8-s/18<=.785. The estimates include every
fixed positive slack; all partitions are finite.

## 3. Higher zeros

The pole and beta>=.96 cost O(X L^2) in energy on all these arcs
by MirrorThreeFifths section 2 with the density slack there made
smaller: Pintz's two exponents sum to <4.55, so one may use 4.58
with height exponent <.435 since 4.58*.435<2. No fourth-moment
argument or imposed lower frequency is needed here.

On .8<=beta<=1-d0 the AJPT energy interface s=1/3 (Jutila)
suffices since J(beta,1/3)=.5+beta/3<=c. On 1-d0<=beta<=.96,
put d=1-beta, A=A2(d) from MirrorDoubleGram and S=2/(2+A).
Use the same Jutila fixed-modulus bound and that paper's
all-modulus count, just as in MirrorWeylFourth section 2.
The non-log-free loss is harmless since d>=.04. We check
                  J(beta,S)=1-d-(1-4d)/(2+A)<=c.
Indeed set D=6-26d+24d^2, positive here. The derivative in d
multiplied by 2D^2 is
   P(d)=30-384d+1576d^2-2496d^3+1152d^4.
For v=1-7d>=0,
  2401 P(d)=1222+25072v+31720v^2+12864v^3+1152v^4.
Hence the maximum occurs at d0, where A2(d0)=4 and the result
equals c. A fixed small margin to the left in the energy tests,
then sufficiently narrow strips and small power losses, give
the pointwise threshold c+epsilon/2 on the complementary pieces.
The same finite summation as in AJPT gives (1). Errors from the
Gauss replacements and the taper are below the threshold.

