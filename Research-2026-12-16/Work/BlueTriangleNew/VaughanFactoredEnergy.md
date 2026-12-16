# Reaching the factored 3/5 threshold for the actual Type II energy

Under all setup conditions of VaughanPhysicalEnergy except the old
upper bound on Y, fix eta>0 and assume
 U1 <= M^(.2-eta),   R1 <= M^(.4-eta),   R0>max(U1,V).
In particular Y=U1 R1 may reach M^(.6-2eta). Then for the full interval
I subset [R0,R1], J0=1+log(R1/R0), one has

  integral_{M<=|m|<=2M} |S_{T_I}(m)|^2 dm/M << K J0.                  (1)

This covers, in particular, the whole interval of VaughanSharpEnergy
for which the full Mellin norm was larger by one logarithm. The bound
is for the physical arithmetic sum at fixed center, not its Mellin proxy.
For any two such intervals on the two sides, Cauchy gives the signed
bound K sqrt(J0 J0'), hence O(K log K) for their full mixture. The
remaining larger r values are not covered. No RH input is needed.

## 1. Reduction

If Y<=sqrt K use VaughanPhysicalEnergy unchanged. Otherwise M>K^(5/6)
and H<K^(1/6), so the weight freezing of VaughanPhysicalBeyond, section 1,
costs O(K^epsilon H^2), a power saving. The l=0 and D=0 terms of its
equation (2) cost O(K J0) by the same argument: U1^2 R1<=M^.8,
so the local Selberg bound used there remains valid. Only l D nonzero
needs a new estimate. We keep notation from that equation with i,j
the reduced coprime indices, and call the unscaled first index d=g i.

## 2. Keeping the Vaughan factorization on one side

For each fixed g write d=x r with coefficient lambda(x) Lambda_I(r).
Set g1=(x,g), g2=g/g1. The condition g|xr is equivalent to
 x=g1 v, r=g2 w, (v,g2)=1, i=v w.
This enumeration is exact, including shared prime factors of x and r.
The other index j is left unsplit with coefficient alpha(g j).
The inverse phase is exactly
  e0(l D inverse(v w)/j),   (j,w)=(j,v)=1.
Localize j,w,v on doubled intervals with upper lengths L,J,V*
respectively. Cutoffs on x,r,j and (v,g2)=1 are individual. We use V*
to avoid confusion with the original Vaughan lower cutoff V. Then
 L << M^(.6-2eta),  J << M^(.4-eta),  V* << M^(.2-eta).
Lengths near one may be set equal to one. The prefactor of the
sum in (2) is O(K/(g L J V*)) after removal of smooth factors.

Exactly as in section 3 of VaughanPhysicalBeyond, restrict to
 |l|<=K^s H/g,    |D|<=C K^s g L J V*/K,
for small s>0, combine u=|lD| into a variable of length
 U* <= C K^(2s) L J V*/M, and split the sign.
Outside the displayed ranges the omitted tail is arbitrarily small.
If the upper bound on U* is below one, no nonzero product survives.
Separate the smooth factor including Fhat(KD/(g j v w)) and the
reciprocal prefactor in the three scaled variables j/L, w/J, v/V*
by a Fourier series on a larger fixed box, with uniform summable
mode bounds by Schwartz decay. For each mode the coefficients of j
and w are bounded by K^epsilon and can be taken outside the inner
sum in absolute value. All remaining coefficients in u,v, including
the sum over lD=+/-u and the v cutoff, are O(K^epsilon) after the
summable mode factors, by the divisor bound. These are independent
of j,w. This separation is needed before taking the absolute value.

## 3. Numerical margins for the four-variable bound

Apply Deshouillers--Iwaniec as stated in Bettin, Chandee and Radziwill,
https://arxiv.org/pdf/1411.7764, Proposition 2 on page 6, rho=1.
Their ell,j,u,v are respectively our j,w,u,v. The sign is harmless by
conjugation. Enlarge the outer j,w ranges after taking absolute values;
inner v is supported on its block by setting its coefficients to zero
elsewhere. After restoring the prefactor, the result per block is
at most K^(1+epsilon)/g times

 (U*/(L J V*))^(1/2)
 [ (LJ)^(1/2)
   +(U*+V*)^(1/4) { L J (U*+V*) (L+V*^2) + U* V*^2 J^2 }^(1/4) ].

The first factor is O(K^s M^(-1/2)). We have U*<<K^(2s) M^(.2-4eta).
Taking s sufficiently small in terms of eta and M>K^(5/6), and ignoring
harmless fixed constants, gives the following powers of M:
 LJ <= M^(1-3eta),
 U*+V* << M^(.2-eta), L+V*^2 << M^(.6-2eta),
 (U*+V*)^2 L J (L+V*^2) << M^(2-7eta),
 (U*+V*) U* V*^2 J^2 << M^(1.6-6eta).
Consequently the bracket is O(M^(.5-eta)), so this term saves a
fixed power on taking s,epsilon sufficiently small. Summing over the
divisors g1|g, over g with the harmonic factor 1/g, over smooth modes
and doubled blocks preserves a power saving. This proves (1).

## 4. Consequence and limits

An example outside the earlier trilinear range has H=K^.10, M=K^.90,
U0=M^.14, U1=M^.19, r in [M^.30,M^.39]. The endpoint Y=K^.522
exceeds sqrt K even by a fixed power. All J0 comparable to log K
consecutive doubled prime-power intervals are handled at once.
The bound in (1) is O(K log K), where the raw Mellin bound at these
same parameters is O(K log^2 K) and has a matching lower bound on
that global norm. No conclusion follows for the entire original
triangle without handling all remaining blocks and the sharp cutoff.

This paper argument does not assert any imported analytic theorem in Lean.
