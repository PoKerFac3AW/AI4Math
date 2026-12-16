# Joint short translates and supercritical products

Continuation of SharpTranslateAmplification.md. No extra zeta hypothesis.
Paper proof, for the same actual sharp signed residual on whole boxes.
Let rho=max(0,a+b-1) and t=b-a>=0. For AB>=N^(1-o(1)) we obtain
a fixed power saving whenever, with fixed positive margin,
 28h+27 rho+5t < 1.                                               (6)
Thus all logarithmically many boxes in this region may be summed.
In particular balanced boxes can reach AB=N^(1+1/30) provided
h<1/280 with a fixed margin. This is not a bound for all products.

Proof. Take Y=N^(h+rho+3 eta), truncate to 0<|D|<=N^(rho+eta)
and |r-N|<=H N^eta. Rapid decay, with orders depending on eta,
makes the remaining tails negligible even when P grows polynomially.
The smooth two-prime amplitude again has the same summable majorant
uniformly in D,r. Thus use the single amplifier proof with the r
index replaced by pairs (D,r), of cardinality at most Y, and phase
coefficient c=D r. No cost is incurred by summing D at the end.
Take
 z=h+rho+t+tau,    X=4ZA/B,
with fixed small tau and then much smaller eta. Since
  (7/2)(h+rho)+t/2 < a/4
with a fixed margin by (6), the earlier size relations continue
to hold on replacing h by h+rho. In particular each retained D
is smaller in absolute value than Z; primes l dividing any r
can be removed as before. All c are distinct: the error
|D(r-N)| is less than N/4 so c recovers its nearest multiple DN
and then r. In (3), for two different c,c' the exceptional
p dividing c-c' cost O(B) per p instead of a Weil estimate;
there are O(1) such primes for each pair. Their total normalized
additional cost is O(N^o(1) B Y^2/(A^2 Z)), already included in (3).

The real phase after reciprocity has variation
 O(1+N^(1+rho+eta) X/(Z A^2)) << N^(2 eta)
for sufficiently large N by the size assumption on AB. Nonzero
differences of rational coefficients still have polynomial
numerators and O(1) exceptional prime divisors of scale A.
The only multiplicity issue concerns
 g=d(D1 r1 l1-D2 r2 l2)/(l1 l2).
Its denominator is reduced as before. Recover the ordered l1,l2
up to permutation and d by divisibility of the nonzero numerator.
The resulting integer D1 r1 l1-D2 r2 l2 determines D1 l1-D2 l2
by rounding after division by N, since
 |D1(r1-N)l1-D2(r2-N)l2| << N^(h+rho+z+2 eta) = o(N).
Indeed 2(h+rho)+t<a/2 follows from the displayed inequality,
so the exponent is below 1. The two D are then uniquely determined,
because l1,l2 are distinct primes and their permitted D ranges
have diameter smaller than Z. Finally solve for r1,r2: the step
in r1 is |D2|l2/gcd(D1 l1,D2 l2)>=l2 as both |D|<Z. This is
longer than the r interval. The asserted N^o(1) multiplicity
therefore remains true. All remaining estimates (3)-(5) apply
with the new Y, giving (6).

