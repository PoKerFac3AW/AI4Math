# Arbitrary one-offset cuts of the concordant quadrants

Paper theorem under ordinary RH. Use ActualConcordant (AC)
and its notation and two measures on n. In particular
 d=a-a', e=b-b', H=A^2, B=f^2, A=Pf, P inclusive prefix.
For ANY interval I of real numbers fixed independently of n,
with arbitrary endpoint conventions, we have
       |E_n R_n(de>=0,d in I)| << X^2 L^4.                        (1)
The constant is uniform, without a bound on the length of I.
This estimates a signed mean, NOT a mean absolute value.
Consequently combining AC and ActualFourOffset, with matching
weights on their intersection, one obtains the precise new tail
   E_n S(n)^2 = 2 E_n R_n(d>X/L,e<0) + O(X^2 L^4).                (2)
Only one offset was cut here. No unrestricted double hard
offset projection or full-triangle RMS bound is claimed.

## 1. The single shifted prefix factor

For a fixed integer 0<=D<=X put
       C_D(a)=f(a) A(a-D),       G_D=P C_D.
We show
            sum_{z=1}^X |G_D(z)|^2 << X^3 L^6.                    (3)
Use t=exp(-1/X), the BMA upper-only taper polynomial P0 with
sign e(-a alpha), and K(alpha)=1/(1-t e(-alpha)).
On each shell |alpha|~T/X, doubled 1<=T<=X, with the first
shell including zero, one has ||P0||_2(shell) << sqrt(T) L
as in ActualSharpWindow. Put
 F_D(alpha)=int P0(alpha-beta) P0(beta) K(beta) e(-D beta) d beta,
over the unit circle. Its coefficient at 1<=a<=X is
                t^(2a-D) C_D(a)
since the geometric prefix of the damped f is t^s A(s) at
0<=s<=X and vanishes at negative s. No value at index zero is
added. All coefficients at nonpositive indices are zero.

The key bound is
                 ||F_D||_2(shell T) << sqrt(X T) L^3.              (4)
For beta on a shell V<=4T, integrate first its absolute
|P0 K|, costing O(sqrt X L) per shell. The shifted P0 in
alpha has L2 norm O(sqrt T L) on the enlarged central range
by the same shell estimate and geometric summation, including
wrap-around if T is a constant fraction of X. Minkowski gives
the claim on these O(L) shells. On V>4T, pointwise in alpha
the two P0 factors cost O(V L^2) by Cauchy since the translated
band stays within distance O(V/X) of zero. Multiply by X/V
and sum O(L) shells for O(X L^3), which has exactly the
required shell norm. This preserves the sign of the original
prefix before taking norms. Now multiplying by
K2=1/(1-t^2 e(-alpha)) produces coefficients t^(2z-D) G_D(z)
up to X. Its total squared integral is at most
          C sum_T (X/T)^2 X T L^6 << X^3 L^6.
The coefficients' damping costs at most an absolute constant
on the desired domain. This proves (3).

## 2. Signed mean on ordinary integer intervals

Since the smaller triangle is automatic,
   2 R_n(d>=D,e>=0) = (C_D*H)(n) + (G_D*B)(n).                    (5)
This follows by expanding 2 f A=Delta H+B on the b side.
It holds also at D=0; the strict or non-strict e condition
uses -B or +B respectively. For center weights of supremum
plus total variation O(1/X) on [floor(X/2),X], the second
term costs O(X^2 L^4) in absolute mean: use
sum B << X L and sum_{z<=X}|G_D(z)|<<X^2 L^3 by (3).
For the first term, C_D*H=Delta(G_D*H). By (3) and AC (5),
  max_{m<=X} |(G_D*H)(m)| << X^3 L^3.
Partial summation gives O(X^2 L^3) in signed mean as required.

## 3. Fourier cost for the rounded measure

Use (4) to avoid an unacceptable power of X in the quadrature
transfer. In (5) represent the first damped term by the product
of F_D and the transform of t^(2m) H(m) cut to 1<=m<=X.
The shell L2 norm of the latter is O(X^(3/2) L^4/sqrt T):
at T=1 use AC (5). For larger T take h comparable to X/T
so that |1-e(-h alpha)| is bounded below on the shell
(use h=1 on the last bands). The squared increments are
O(X^2 h L^8) as in AC section 3; the exponential contributes
at most O((h/X)^2 X^3) extra. Thus the product has absolute
Fourier cost O(X^2 L^7) per shell.

For the second term use F_D K2 times the transform of t^(2m) B(m)
cut to 1<=m<=X. We need the elementary shell bound
       ||B_damped_hat||_2(shell T)
              << L^3 sqrt T + L sqrt(X/T).                         (6)
Indeed for positive m,
 B(m) = (log m-2) f(m) + (log m-1) + E(m),
where E is supported at prime powers of exponent >=2 and
sum_{m<=X}|E(m)| << sqrt X L^3 by trivial counting. This pays
the first term of (6) for E. The smooth background has variation
and supremum O(L), so costs the second term by the geometric sum.
For the f term, ANY prefix through z<=X has its undamped
transform bounded in shell L2 by O(sqrt T L^2). Multiply
by a geometric sum of length h comparable to X/T, modulus
>>h on the shell (first shell choose h~X/8). Parseval before
dividing by h^2 gives O(X h L^2) for internal prefix windows
by BMA (2) with a larger taper, and the O(h) right-end windows
cost O(X h L^4) by the RH pointwise bound for A. Hence the
prefix estimate. Partial summation with the damped logarithm,
of supremum plus variation O(L), proves (6).

By Cauchy the absolute Fourier cost of the second term per
shell is therefore at most
 C sqrt(X T) L^3 (X/T) (sqrt T L^3 + L sqrt(X/T))
                 << X^2 L^6.
In both products the coefficient extracted at n<=X is exactly
t^(2n-D) times the desired convolution. Restore by the weight
exp((2 floor(X/v)-D)/X), v in [1,2], of uniformly bounded
supremum plus variation. ActualRoundedTransfer (1) gives total
quadrature error O(X^2) for sufficiently large sampling constant,
and the continuum weights are precisely of the type of section 2.

## 4. Projection and intersection

An interval on d>=0 is the difference of two upper tails (5),
using the zero tail for D>X. Reflect both pairs for d<=0,e<=0;
the double point d=e=0, if selected, subtracts P(B*B)(n) once
as in AC. This proves (1). For the positive offset interval
0<d<=X/L, ActualFourOffset with lambda=1 pays the FULL e range.
Subtract (1) on the SAME interval, leaving e<0. Inserting
this into AC (2) proves (2) here. No cancellation for e<0
has been inferred from a bound on a different signed weight.

