# Squarefree composite amplifiers and an exact factor selector

This extends SharpFactoredAliases.md, including its signed kernel,
normalization and arbitrary independent bounded weights. It applies to
AB=N^(1+rho), rho>=0, and also to AB=N^(1+o(1)) with rho set to zero.
All assertions below are paper arguments; no Lean check of the estimates
is claimed.

## 1. Result and a tensor selector

Let t=b-a as there. Fix 0<u<v such that for every z in [u,v]
 z>2rho+t,   3z>h+4rho,   h+(3/2)z+2rho-t<a/4                     (1)
with fixed positive margins. Fix any ordering of a subset of the primes
up to 4N, independent of p,q,l. For a positive alias l, take the distinct
ordered primes dividing l from this list and multiply them until their
product first reaches N^u. Keep l if this step occurs and the first
crossing product is at most N^v. The true signed contribution from all
such l is O(N^(1-c)) for some c>0.

One useful list puts primes in [N^u,N^v] first and then all remaining
primes <=N^(v-u). Thus in one estimate we keep all l having a prime in
the former interval OR having product of distinct small prime factors
<=N^(v-u) (meaning the individual primes are <=N^(v-u)) reaching N^u.
Indeed before crossing we are below N^u and a new small factor cannot
cause overshoot. This is a joint union, not a separate sum with overlaps.
No assumption on repeated prime powers is made. Primes l above N^v and
other l without a qualifying crossing are not counted by the assertion.

Write l=m w, m the crossing product. To enforce this exactly require
m squarefree, supported on the list, N^u<=m<=N^v, and m/r(m)<N^u,
where r(m) is the last prime of m on the list. The remaining condition
is that all listed primes of w strictly earlier than r(m) divide m.
For fixed w sort its distinct listed factors by their ranks. Split into
possible prefix lengths j=0,...,O(log N); the j-th rank must be smaller
than the rank of r(m), the next rank at least as large, using sentinels
for empty endpoints. These two comparisons separate in m and w at cost
O(log^2 N) by cyclic Fourier expansion, as in SharpFactoredAliases.
For that prefix S_j(w) the exact indicator of containment is
 E [ product_{p|m} (1+xi_p) product_{p in S_j(w)} xi_p ],
where xi_p are independent uniform signs. Indeed expectation of a
single unmatched sign vanishes and E[(1+xi_p)xi_p]=1. The first
factor is bounded by tau(m)=N^o(1), and the second by 1. This is a
finite tensor decomposition, not a randomness assumption on primes.
It remains to handle (2) of SharpFactoredAliases with arbitrary
squarefree m in [Z,2Z) and w of scale V=B/(HZ), where Z=N^z
for exponents in (1) up to negligible endpoint corrections.

## 2. Common factors and the reciprocal phase

Use the first Cauchy in q,w as there, extending q to integers prime
to D and keeping (m p,q)=1. The diagonal is unchanged; if x=y the
condition q | m1-m2 implies m1=m2, and the converse holds as well.
For unequal m1,m2 write m1=g U, m2=g V1, where g,U,V1 are pairwise
coprime and squarefree. We have
 d q=U x-V1 y,  0<|d|<=X/g,  X=4ZA/B,
 (d,U V1 x y)=1.
We require (q,gD)=1. The other unit restrictions follow at the
original primes x,y by coprimality, since all factors of m are
smaller than both x and y. Poisson in w gives exactly one translate
 r=-N(m1-m2)+s,  |s|<=Y=HZ N^eta,
and phase -D times r inv(g U x)/q, as in the prime argument.
Modulo 1 the latter expression before -D is
 r/(g U x q) - r inv(q U x)/g - r inv(g q)/(U x)
 = r/(g U x q) - r inv(q U x)/g
     + d r/(g U x V1 y) - d r inv(U x)/(g V1 y).
For modulus 1 take the corresponding term as zero. This uses
q=-V1 y/d modulo U x. Since |d|<=X/g and U,V1 are comparable
to Z/g, both real terms after multiplication by D have size and
total variation O(1+|D|/P) in x on the permitted interval. The
component at y has rational coefficient -d r/(g U V1) before -D.
The remaining inverse phase in x has modulus dividing g V1=m2,
apart from the term with q in it, which is handled next.

## 3. Second Cauchy and completion

Fix g for the moment. As in SharpFactoredAliases, apply Cauchy over
x,y and extend x to all integers with the same unit and interval
constraints. For each tuple impose (q,D)=1 by inclusion-exclusion
over e|D. If gcd(e,U)>1 the congruence e|q forces a common prime
of U and V1 y and is impossible. Otherwise x is restricted to
one progression mod |d| e. Refine it to at most g classes to fix
x mod |d| e g, so q mod g and x mod g are fixed, allowing both
(q,g)=1 and the extra inverse term to be handled exactly. In the
square this costs at most g^2 classes per pair. No step contains
y as a factor: |D|<A, X<A, g<A. Conditions (x,m1 m2)=1 are
enforced by at most N^o(1) inclusion-exclusion terms on primes
not already in the active inverse modulus, as in the prime case.
Primes fixed by a step have constant phase and can be removed;
discard any nonunit class. The surviving inverse modulus is
squarefree and divides y lcm(m2,m2'), bounded by 8 A Z^2.

For unequal rational coefficients, outside O(1) exceptional primes
y per pair, the y-component is nonzero (the numerator after clearing
denominators is polynomially bounded). Thus the same completion as
in SharpTranslateAmplification costs
 N^(O(eta)+o(1)) g^2 A^(3/2) Z
summed over x,y per pair. For the fixed g there are at most
O(Z^2 X Y/g^3) tuples. Consequently after the square root summing
the unequal-coefficient bounds over g costs at most the g=1 bound
times a constant, since sum 1/g^2 converges.

## 4. Reduced denominator collisions

Put M0=g U V1 and c=gcd(M0,|d r|). In the inner sum before the
second Cauchy split c into doubled ranges C<=c<2C. There are
O(log N) ranges. For fixed g and C, each rational coefficient
-d r/M0 has at most N^o(1) C possible representations. Indeed
choosing the lost factor c recovers M0 from the reduced denominator,
then U,V1 by divisor choices, then d by divisibility of the recovered
nonzero integer d r and r uniquely. Here r!=0 since m1!=m2 and
HZ N^eta=o(N).

For fixed m1,m2 sum over possible c|M0 in the range, using the
weight 1/|d|. For c|d r, some factorization c=c1 c2 has c1|d
and c2|r. Thus the sum over d of 1/|d|, counting choices of s
as well, is at most
 N^o(1) sum_{c1 c2=c} (1/c1) (1+Y/c2)
 << N^o(1) (1+Y/C)
per c. The number of such c is N^o(1). The x,y count for a
degenerate pair is at most O(A^2/|d|), retaining just the first
congruence; no CRT refinement is needed here. The total degenerate
pair contribution before square root is at most
 N^o(1) A^2 (Z/g)^2 (Y+C)
 <= N^o(1) A^2 (Z/g)^2 (Y+4Z^2).
Summing the square roots over g and C loses only logarithms against
the bound of section 5 of SharpFactoredAliases. Hence all three
conditions (1) suffice after the sum over D. This proves the stated
union estimate.

