# Joint amplification of both sharp translates in the short-factor dispersion

This paper estimate strengthens SharpDistinctAliases section 19.
Keep that notation: p~A=N^a, H=N^h, eta=2a+h-1>=0,
D=N^b, X=N^(1-b+o(1)), m~X, n~D in the convolution against
the prime packet in (34). Both coefficient sequences are arbitrary
of subpower size, and all original smooth masks may be retained.
We obtain a power saving over N provided, with fixed positive margins,
 b>max(h,eta),        14h + 16b + 14eta < a.                       (1)
For example a=.498, h=.005, b=.020, eta=.001 qualify, whereas
(37) fails. In the limit h,eta tending to zero, b can approach
1/32, versus 1/72 in (37). These are genuine signed blocks, not
a bound for all other arithmetic factors. No Dirichlet GRH or
additional conjecture is used in this block estimate.

## 1. Joint shifts and parameters

Follow SharpDistinctAliases 19a-b exactly through the second-moment
expansion. The p=p' contribution H/D+H^2/A and the equal-quotient
contribution (H/D)(1+K/D) save a power by (1), since
 K=A^2/X=N^(kappa+o(1)),  kappa=b-h+eta>0.
In the latter estimate H K/D^2=N^(eta-b+o(1)). The other size
requirements X/A large, D H=o(N) and D=o(A) hold as well.

Now fix n,n'~D, and denote F=n n'. Use p,q for the two distinct
primes on scale A. For an index i=(k,t,t') put
 c=N+t,  c'=N+t',  theta=c n'-c' n,  xi=k theta,  lambda=-k c'.
Retain theta!=0, 0<|k|<=K N^epsilon, |t|,|t'|<=H L^4, where
epsilon is arbitrarily small and L=log(2N). Reciprocity gives
 k Phi = xi inv(F q)/p + lambda inv(p q)/n' + k c'/(n' p q) mod 1.
This is the intermediate equality before (38), valid also when n,n'
have a common factor. The final real term has bounded scaled
derivatives up to N^O(epsilon) since K N/(D A^2)=N^o(1).
The same is true for the cutoff transform and A^2/(pq).
Use an absolutely summable Fourier expansion in p/A,q/A as in
SharpArithmeticTranslate, with common majorant N^(O(epsilon)+o(1))
before taking the sum over the index i. In particular no p,q
sequence is allowed to depend arbitrarily on i.

After this separation, and the original factor X/A^2, it suffices
to show that the following T divided by A^2 saves a fixed power
on average over n,n' (normalization D^2):
 T=sum_{p,q distinct primes ~A} alpha_p beta_q
       sum_i w_i e(xi_i inv(F q)/p + lambda_i inv(p q)/n').
All weights may be complex of modulus at most 1. Write
 y0=kappa+2h=b+h+eta,  Y=N^(y0+2epsilon),  Z=N^z,
 z=y0+tau,
with tau a sufficiently small fixed positive number and epsilon
much smaller still. The cardinality of the index set is <=Y.
The second inequality of (1) says 14y0+2b<a.

## 2. Recovering a joint index

Put R=1+H gcd(n,n')/D. Suppress N^o(1) factors from logarithms
and divisor counts. Each xi occurs at most R N^o(1) times: if
n!=n', rounding xi/N recovers k(n'-n) since K H D N^(2epsilon)=o(N).
This gives k, then the value j=t n'-t' n. Each fixed j admits at
most R N^o(1) pairs by the spacing of solutions. If n=n', factor
the nonzero integer xi/n=k(t-t') and choose t freely, at most
H N^o(1) possibilities.

Choose amplifier primes l~Z dividing none of the nonzero theta.
Their number U is >>Z/log N: only O(H^2 L^9) primes were removed.
Each |k| is also below Z. For distinct such l1,l2 and fixed B,
 the number of index pairs with xi1 l1-xi2 l2=B
 is at most R^2 N^o(1), and B=0 is impossible.                       (2)
Indeed if n!=n', round B/N; the errors have size at most
O(K H D Z N^(2epsilon))=o(N), using (1) and z=y0+tau.
We recover k1 l1-k2 l2 and hence both k's uniquely because the
k interval has diameter <Z. The remaining value
 k1 j1 l1-k2 j2 l2
determines j1,j2: reduce modulo l2 and l1 respectively and use
|j|<=4HD L^4=o(Z). This proves the count. If n=n', instead
recover the integers k1(t1-t1'), k2(t2-t2') directly by reduction
of B/n modulo l2,l1; they have magnitude <=2K H L^4 N^epsilon=o(Z).
The preceding divisor argument suffices. Nonvanishing also follows
from l1 not dividing xi2 l2. Finally
 D^(-2) sum_{n,n'~D} R << 1+(H/D) log(2D) << 1
by summing common divisors. This is why large gcds are harmless.

## 3. First amplifier and diagonal

Apply (2) of SharpTranslateAmplification to p,q, with q the outer
variable and l p the class mod q. After Cauchy over q and its
classes extend q to all integers in the doubled interval coprime
to F, keeping the unit conditions. The outside factor in
|T|^2/A^4 is N^o(1)/(A^2 Z^2). Equal amplifiers force equal p
since |p1-p2|<A<=q, and conversely. For equal xi use absolute
values, giving normalized contribution O(N^o(1) Y R/Z).
For unequal xi the O(1) exceptional p dividing the difference
cost O(A) each. For remaining p, fix q modulo F, removing multiples
of l by one subtraction (or substituting q=l q0). This freezes
the lambda phase. Weil completion modulo p costs O(sqrt A log N)
per class since p is prime to F l. Thus the normalized total
for unequal xi is at most
 N^o(1) Y^2 F/(Z sqrt(A)).
Both terms save a power on average by (1).

## 4. Distinct amplifiers: one common small modulus

Write r=p1, s=p2 and d q=l1 r-l2 s, 0<|d|<=4Z.
As before d is coprime to l1 l2 r s. The xi phases in the square
are, modulo one,
 -d xi1 inv(F l2 s)/r - d xi2 inv(F l1 r)/s
 = d xi1 inv(r)/(F l2 s) - d xi2 inv(F l1) inv(r)/s
                         - d xi1/(F l2 s r).
The real correction has variation N^(O(epsilon)+o(1)), using
|xi|<<K N D N^epsilon. The coefficient at s is the reduction of
 g/F,   g=d(xi1 l1-xi2 l2)/(l1 l2).
There is also a phase
 (lambda1 inv(r)-lambda2 inv(s)) inv(q)/n'
with all inverses there taken modulo n'.

Apply the second Cauchy over r,s as in SharpTranslateAmplification,
extending r to integers, retaining s prime. Use the same constraints
on coprimality of r with s,l1,l2 and additionally (r,F)=1,
(q,F)=1. For two tuples the d congruences give one progression
r=r0+m v with m=lcm(|d|,|d'|), or none. On it both q,q' are
integer affine functions of v. Fix s and put R0=F l2 l2', allowing repetitions.
Split each inverse phase into its s component and the remaining
component by CRT. On the progression, ALL the latter components
together with both lambda phases are a single function of v modulo
R0 of modulus at most one. Indeed the remaining inverse moduli
divide F l2 or F l2', n' divides F, and both q values as well as
r are integer affine functions of v. Include the unit conditions at
all these moduli by setting the function to zero on excluded classes.
The extra restrictions (r,l1 l1')=1, when not already included,
are imposed by at most four inclusion-exclusion terms, producing
subprogressions whose steps still are coprime to s. The normalized
Fourier l1 norm of the periodic function is at most sqrt(R0)
by Parseval, even if some of its actual periods are shorter.

If g!=g', all but O(1) possible s see a nonzero inverse component
modulo s. For each Fourier mode complete only modulo the prime s,
on a progression with invertible step, with an arbitrary linear
twist in the progression parameter. This costs O(sqrt(A) log N):
the prime Weil bound applies since the inverse coefficient is
nonzero, and the normalized sum of geometric bounds on a shifted
grid of spacing 1/s is O(log N) for length O(A). The same bound
holds on every subinterval. The periodic-function cost above
gives in all
 N^(O(epsilon)+o(1)) A^(3/2) Z D
summed over r,s for each pair, including the exceptional s by
trivial bounds. The total number of tuples is O(Z^3 Y^2).

If g=g', the reduced denominator recovers the two amplifier primes
up to order, then d is a signed divisor of the nonzero numerator.
By (2) the multiplicity is at most R^2 N^o(1). The trivial bound
for a pair summed over r,s is O(A^2/|d|), retaining the first
progression only. Thus all these pairs cost
 N^o(1) A^2 Z^2 Y^2 R^2
before the second Cauchy square root.

After that square root, the outside A from the prime pair count
and the normalization 1/(A^2 Z^2), the off-diagonal part of
|T|^2/A^4 is bounded by
 N^(O(epsilon)+o(1)) [Y R/Z + Y^2 Z^(3/2) D^(1/2) A^(-1/4)].
Average in n,n' and take one more square root. The second exponent
before epsilon losses is 2y0+1.5z+.5b-a/4<0 by (1), while
Y/Z saves by the choice of tau. This proves the asserted bound.

