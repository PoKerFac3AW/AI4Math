# No second denominator restoration: the supercritical noninitial cell

Paper estimate for the sharp physical mirror of BlueMirrorAssembly.
Use g=(q,q'), q=gu<q'=gv, g~G,u~U,a~Y. For fixed delta>0 let
      Y/U>=X^delta,       XY/(G U³)>=X^delta.                 (1)
All such doubled boxes together contribute O_delta(X^(1-eta)) for
some eta>0. One may restrict v to an arbitrary interval depending
on g,u (but not a), including any lcm interval. Smooth alpha-shell
restrictions of the usual variation are allowed. No requirement that
g>=q²/X, nor that GU<=sqrt(X L), remains. In terms of a shell
T0~X alpha, the tests up to constants read g alpha>=X^delta and
T0/U²>=X^delta. Thus e.g. exponents G=.32,U=.35,Y=.61,T0=.94
are covered even with q~X^.67, g<q²/X and v~X^.39. Neither
a positive LF energy estimate nor a bound for g=1 is asserted.

## 1. Direct Ramanujan opening

Keep the first numerator cutoff. Remove only the K tails at the second
denominator, which costs a negative power as in BlueMirrorAssembly.
For fixed y=X(alpha-a/q) the restored sum for v in the requested interval
is a Fourier polynomial with coefficients b_{gv} c_g(n)c_v(n), with
(g,v)=(u,v)=1 and g,u squarefree coprime. Indeed c_{gv}=c_g c_v and
all coefficients are supported on squarefree denominators.
Open c_g(n) by d|g,n and put g=dr,n=dm,t=ru,q=dt. Next write
 v=b k, b|n (the divisor in c_v), so b|m since (d,v)=1.
Then b_{gv} c_g(n)c_v(n) after opening has scalar
   mu(g)mu(r)mu(b)mu(k)^2 /(r k)
times the usual harmonic sum over p with (p,gv)=1 of
 mu(p)/p log_+(3X/(g b k p)).
Here mu(g) becomes part of the d-independent or d-dependent scalar
as needed; in particular the first coefficient b_q multiplies it by
mu(q), giving mu²(d) as in MirrorFirstMean. The second-side restrictions
are precisely (b,k d t p)=1, (k,d t p)=1, (d r,p)=1, plus interval
cuts. The condition (p,gv)=1 is already included in those tests.
All k,p sums cost only harmonic factors (and the first b_q has its own
harmonic variable). Recall that Y here denotes first numerator size.

As in MirrorFirstMean take dyadic d~D,r~R,t~T (DR comparable to G,
T comparable to RU) and put H=X/(G U²), A=Y/U. Expand (b,t)=1 with
l|b,t and put m=l n1, t=l t'. Retain (b,d k p)=1 inside the n1
polynomial. For fixed d,k,p,l and an interval I of b, this polynomial
has coefficients
 V(d l n1) sum_{b|l n1, l|b, b in I, (b,d k p)=1} mu(b)
at frequency a/t', where V(x)=chi(x)exp(-x/X)e(-xy/X).
The positive-part logarithm can be removed by one Abel summation on b,
giving an interval maximum independent of a. The b range depends on
g,u,k but not a. There is no need to retain r in the coefficients.
The remaining scalar including K, W, Jacobian and first coefficient
has modulus and variation in a bounded by X^o(1)/(Y R), suppressing
harmonic factors. Permitted first-side cuts are bounded unions of
intervals in a for fixed g,u.

## 2. Maximal sieve and the two repetition bounds

The polynomial length is O(X/(Dl)), its coefficients X^o(1). Maximal
large sieve over b intervals costs only X^o(1) since at each level
of a dyadic tree the sum of the squared coefficient norms is bounded
by X^o(1) X/(Dl) (for each n1 use the total count of its divisors).
The reduced frequency a/t' has spacing >>l²/T² between distinct
classes. As in MirrorFirstMean the sieve cost relative to the length
is O(1+R/(Hl)). Sum the choices of r|t before Cauchy, losing X^o(1)
in the scalar, not R. Put J=Y l/T comparable to A l/R.

If J<=1 the number of samples is O(Y T/l) with O(1) repetitions,
so the cost at fixed d,l is bounded by
   X^(1+o(1))/(d l) * sqrt(1+R/(Hl))/R * sqrt(T/(Y l)).
The relative factor squared is O(1/(R A l)+1/(H A l²)).
Thus (1) saves a power, even when H is very small.

If J>=1, sum a first on each progression modulo t'. Both the b
interval maximum and its original polynomial are constant as functions
of a along the class. With z=d l, (z,t')=1 by squarefreeness, the
moving restriction is (a,z)=1. Summing geometrically with Abel,
as in MirrorAllLater, costs
 F(z)=sum_{b0|z} min(1+J/b0,1/||X b0/z||),
since the step of the reflection phase is X/z. The number of distinct
classes is O((T/l)²). Thus the cost at fixed d,l is at most
   X^(1+o(1))/(d l) * sqrt(1+R/(Hl))/R * F(d l)/J.             (2)

## 3. Exact harmonic mean of the progression factor

For a dyadic l~L1 we have J comparable to J0=A L1/R, z comparable to
Z=D L1, with J0<<Z since a<q. Moreover z<=q<=3X. In contrast to the
long-repeat argument using only an exceptional-set cutoff, one has
   sum_{z~Z, z<=3X} F(z)/z << X^o(1),                          (3)
where one can use a fixed upper multiple of J0 in defining F.
For b0>J0 the bound follows from the divisor function. Otherwise
write z=b0 j. Now j<=3X so X/j>=1/3; for thresholds B>=4, the
condition ||X/j||<=1/B forces the nearest integer to be positive.
For j comparable to W=Z/b0 there are <<X^o(1)(1+W/B) solutions,
by divisibility of X+k, |k|<<W/B. Here X+k is nonzero by positivity
of that nearest integer and O(X). Summing dyadic thresholds up to
O(1+J0/b0)=O(1+W) gives a weighted count O(W X^o(1)), also covering
the bounded thresholds. After division by Z and summation of 1/b0
this proves (3). The multiplicity of the representation z=d l
costs X^o(1) as well.

Summing (2) over d and l~L1 therefore costs, relative to X^(1+o(1)),
    sqrt(1+R/(H L1))/(A L1).
Its square is O(1/(A² L1²)+1/(A H L1²)) because R<<A L1.
This again saves a power by (1), giving the stated bound after all
dyadic and harmonic sums and integration in y. The integer center X
and the sign of the reflected exponential are essential to this proof.

