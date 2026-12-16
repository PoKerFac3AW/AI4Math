# Completion of the repeated numerator before summing the d phases

Paper theorem in the sharp continuous setting of MirrorBeyondSquare.
Use the same dyadic G,U,V,Y, q=gu<q'=gv, D_lcm=guv>X. Set
 F=XY/(GU), A=Y/U, P=GUV/X, lambda=U²/F.
The combined contribution has a power saving under
   X^delta U <= F <= U²,   F X >= U³ V X^delta,
   Y² >= U X^delta,   G Y >= U X^delta,   Y >= lambda X^delta.   (1)
There is no comparison of Y with U; second-denominator and lcm cuts of
MirrorDirectFirst are permitted. For Y>=U all three last tests follow
up to constants from the first two (reduce delta if necessary), using
G>=lambda P X^delta and P>>1. Thus one reaches F>U instead of
F>U^(3/2) in later cells. Example in exponents:
 G=.415, U=.32, V=.33, Y=.19 would fail Y>=lambda X^delta;
an example within the new later-cell range is G=.61,U=.28,V=.29,
Y=.28,F=.39, where .39<.42 and .39+1>.84+.29.

## 1. Opening

Apply the preliminary inclusion restriction of MirrorBeyondSquare:
u>1 by (1), so only R K<=P X^kappa remains for kappa=delta/10
(r~R,k~K, d~D,g=dr,v=b k,u=t/r,t~T). In particular
    lambda R/G <= X^(kappa-delta).
After restoring the full second residue the MirrorDirectFirst opening
applies. Use l|b,t, h|b,d, (h,l)=1. The first arithmetic exclusion
against the numerator will below be denoted by b0|a,d, NOT by b.
Separate the joint monomial cuts by log Fourier series as there; remove
the V(dm) weight by two-dimensional Abel. The n1 polynomial at a/t',
t'=t/l, is then independent of d,r,t,a. Its squared norm is at most
X^o(1) X/(D l h) from support h|n1 and length O(X/(D l)).
All first amplitude factors apart from the phase e(Xa/(dt)) and
coprimality in a can be taken of size and variation X^o(1)/(YR)
in a with other indices fixed. This includes any interval restrictions
of the earlier notes; for J<1 use only their usual d variation.

If J=Y l/T<=1, apply (2) in MirrorBeyondSquare. Since A l<=O(R),
the contribution of its R/G product is
 O(1/G+1/(AG)+lambda R/G), that of 1/F is O(1/F+1/(AF)+lambda/F).
For l/Y use l<<R/A, giving O(1/(AY)+lambda/Y). For l/(RU)
use l/(RU)<<1/Y, giving O(1/Y+1/(AY)+lambda/U).
All these terms save powers by (1). This treats J<=1.

## 2. Finite numerator completion for J>1

Fix a doubled l~L1. Throughout replace J by Y L1/T within fixed
factors. For fixed t,r and unit residue c mod t', group a=c mod t'
before Cauchy; the second polynomial is constant on this class.
Thus (a,t')=1 automatically, but we still require (a,d l)=1.
IMPORTANT: since (l,t')=1, the varying coprimality is to d l, not d.
Open it with b0|a,d l and write a=b0 k0, b0<=2Y. The condition on
k0 is k0=inv(b0)c mod t'. Expand this indicator into additive
characters mod t'. For each d,b0 the resulting coefficient at
frequency n inv(b0) mod t' in c is
  1/t' sum_{k0} weight(b0 k0)
       e((b0 X/(d l)-n) k0/t'),
up to choice of sign, after factoring 1/(Y R) out. Choose representatives
n with |n-b0 X/(d l)|<=t'/2 (choose one endpoint). By geometric summation
and bounded variation its absolute value is <=X^o(1) times
  W(d,l,b0,n)=min(J/b0, 1/|n-b0 X/(d l)|).
Indeed Y/b0>=1/2. The formula, including the coefficient weights,
extends the class sum to nonunits c: keep this very Fourier polynomial
as the chosen extension. At units it equals the desired expression
since (a,t)=1 follows from (a,t')=(a,l)=1. The weights inside the
completion must not include the primitive indicator already expanded.
The factor r|t, the d-only restrictions, the Abel interval, Mellin
twists, and other arithmetic signs can depend on t and d but have
modulus bounded by X^o(1); the first numerator has no further arithmetic
tests. We use only absolute majorants on the completed coefficients.

Allow all n in the larger common range |n-b0X/(d l)|<=2T/l
and set S_h(l)=sum W over these n, d~D with h|d, and b0|dl, b0<=2Y.
The average we need is
     sum_{l~L1} sum_h S_h(l) << X^o(1) D L1.                   (2)
Here and below l is restricted to l|t for some t in range, dl<=3X
for some contributing term (or delete terms violating this bound).
Indeed all except the nearest integer cost O(log X) per d,l,b0;
the nearest costs at most min(J/b0,1/||X b0/(dl)||). Use precisely
(3) in MirrorDirectLater, since J<<D L1 by a<q and h|d has only
X^o(1) choices. The common range of n includes negative and zero
integers without exception.

## 3. Orthogonality after grouping all d

Let Z_h(l) denote the squared norm of these class sums, normalized
with 1/(YR) removed, summed over t~T with l|t and over unit c mod t'.
The divisor choices r|t are summed inside the class coefficients.
By extension from units to all residues and character orthogonality,
  Z_h(l) << X^o(1) (T/l)
      [ S_h(l)² + (T/l) (J+D² l/(h X)) S_h(l) ].             (3)
To prove it, expand the square. At fixed t the orthogonality test is
   t' divides n b0' - n' b0.
For a NONZERO right hand side only X^o(1) choices of t' exist, since
all integers are polynomially bounded. Each t has only X^o(1)
divisors r and r', giving the first term in brackets. This use of the
divisor estimate is legitimate even though original coefficients may
depend on t: we have replaced each by the common W majorant.

For a zero right hand side fix the rational number x=n/b0=n'/b0'.
Group the second coefficients by
   |x-X/(d' l)| <= C B/J
with B running over dyadic sizes >=1 (use the corresponding lower
cut when B>1). Then W'<<J/(b0' B); the possible d' multiples of h
in this interval number O(1+B D² l/(J h X)) by differentiation.
For each d', b0' has X^o(1) choices, and n'=b0' x is fixed.
Thus the sum of W' for any x is at most
   X^o(1) (J+D² l/(h X)).
Allowing all O(T/l) values of t' proves the second term in (3).

## 4. Final estimate

Apply Cauchy over the distinct reduced classes c/t'. The polynomial
factor by the additive large sieve is
  X^(1+o(1))/(D l sqrt h) * sqrt(1+lambda A R/l)
since (T/l)²D l/X is comparable to lambda A R/l.
The other factor is sqrt(Z_h(l))/(YR). Sum over h,l~L1, with h
unrestricted up to D. For the first term of (3) use (2) directly.
For the second term use
 sum_{l~L1,h} sqrt(S_h(l)/h) << X^o(1) L1 sqrt D
by (2) and the harmonic sum. After dividing by X^(1+o(1)), the
squares of these two costs are at most constant multiples of
  (1+lambda A R/L1) T/(Y² R² L1),
  (1+lambda A R/L1)/(R² J²) * (J/D+D L1/X).
The first is O(U/Y²+lambda/Y). In the second use D L1/(X J)
comparable to 1/F and J>=1 to bound it by
 O((1+lambda)(1/D+1/F)).
Both save fixed powers as required by (1) and the preliminary
restriction. This proves the assertion for true integer X.

