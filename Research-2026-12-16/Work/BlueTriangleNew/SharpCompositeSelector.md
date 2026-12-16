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

## 5. All squarefree divisors in a window, with no order restriction

In fact the estimate holds for the exact union
 {l : there exists a squarefree m|l with N^u<=m<=N^v}.
This is stronger than any single preassigned ordering.

Choose a fixed 0<kappa<v-u. Label primes at least N^kappa large
and the others small. Each l<=4N has at most C_kappa distinct large
prime factors, with C_kappa fixed. First choose M as the largest
squarefree product of large primes dividing l that is at most N^v;
include 1 as a possibility. If M>=N^u take m=M. Otherwise multiply
M by the distinct small primes of l in increasing order until it
reaches N^u, or reject if this is impossible. There is no overshoot
above N^v since each last multiplier is below N^kappa. Whenever a
qualifying squarefree divisor exists this construction succeeds:
its large part is no larger than M and its small part divides the
product of all distinct small primes of l. The converse is immediate.
The selected m is unique.

It remains to verify separability for this particular rule in l=mw.
The large part M of m is determined from m alone. Test maximality by
listing distinct large primes of m and w separately in increasing
order and splitting according to the two list lengths and which
entries coincide across lists. Such cases are bounded in number in
terms of kappa only. Equality and inequality indicators of two list
entries on opposite sides are separable at logarithmic cost by the
same cyclic comparison expansion; a nonequality may also be written
as one minus an equality. In a fixed pattern discard the repeated
entries on the w side. Each subset of the resulting union gives
a product F(m)G(w). Maximality says that no such product satisfies
 M < F(m) G(w) <= N^v.
This is a Boolean combination of two separated comparisons, e.g.
compare G(w) to floor(M/F(m)) and floor(N^v/F(m)). All entries are
bounded by a fixed power of N. There are at most 2^(2 C_kappa)
comparisons up to fixed factors; even after multiplying the finite
expansions their total cost is polylogarithmic with exponent depending
only on kappa. When M>=N^u impose m=M; otherwise impose the greedy
crossing and the tensor prefix condition of section 1 restricted
to the small primes, starting from M. Thus (2) of SharpFactoredAliases
again applies with squarefree m. All subsequent bounds are unchanged.

## 6. Ordinary divisors in a slightly narrower window

If v-u>2rho, take 2rho<delta<v-u fixed. We may additionally cover
the union of the set in section 5 with all l admitting an arbitrary
integer divisor n in [N^(u+delta),N^v]. Indeed if this second test
passes but the first does not, n/rad(n)>N^delta. The integer
b=product_{p^e || n} p^floor(e/2) then satisfies b^2|l and
b>N^(delta/2), because 2 floor(e/2)>=e-1. There are at most
 O((B/H) N^(-delta/2))
such l by summing the count of multiples of b^2. For each p,l,D
one has q|lp+D with nonzero lp+D (|D|<A); hence at most N^o(1)
possible q and k is fixed. The absolute alias bound per pair
including both prime weights is O(N H L^2/(AB)). Summing this,
with 0<|D|<=N^(rho+eta), costs O(N^(1+rho-delta/2+eta+o(1))).
This saves a power. In particular at the transition rho=0 the
inner window can approach the original one with any fixed positive
margin. No density assertion for the entire remaining set is used.

## 7. Entire ordinary divisor window, including supercritical P

We can remove the loss delta of section 6. Under exactly (1), the
actual union of all aliases l having ANY positive divisor in [N^u,N^v]
saves a power. This replaces the squarefree selector when desired.
It still does not cover aliases with a gap in their divisor set.

### 7a. Exact choice

Use the maximal large-factor product followed by small-prime crossing
of section 5, now listing prime factors WITH multiplicity. The number
of large entries including repetitions is still bounded by C_kappa.
All large entries of m and w may be used without removing any
duplicates, so testing maximality by subset comparisons is immediate.
In the small step the factors of m must precede those of w in the
weak numerical order. When a small step is needed impose the crossing
inequality after deleting the largest small factor of m, and compare
that factor to the least small prime of w, or a sentinel if absent.
Equal primes across the boundary cause no ambiguity in the numerical
product m. The same proof gives existence and uniqueness and the
total separation cost is N^o(1). We must now allow every integer m
of scale Z in the argument after (2) of SharpFactoredAliases.

### 7b. Separate the part supported on the common primes

Write m1=g U, m2=g V1, with g their gcd and U,V1 coprime.
Write U=W u0 and V1=W' v0, taking ALL powers of primes dividing g
out into W and W'. Then u0,v0,G=g W W' are pairwise coprime.
For each fixed g there are only N^o(1) options for W,W'. Indeed,
for any sigma>0 the number of n<=4N supported on primes dividing g
is at most
 (4N)^sigma product_{p|g} (1-p^(-sigma))^(-1).
The product is exp(O_sigma(omega(g)))=N^o(1) uniformly by
omega(g)=O(log N/log log N), and sigma may be arbitrarily small.
Here omega counts distinct prime factors; the elementary bound
follows from the factorial lower bound on their product.

Take the same d as in section 2, so d q=W u0 x-W' v0 y.
Before -D the reciprocal phase becomes, modulo 1,
 r/(g W u0 x q) - r inv(q u0 x)/(g W)
   + d r/(G u0 x v0 y) - d r inv(u0 x)/(G v0 y).                  (7)
Indeed q is congruent to -W' v0 y/d modulo u0 x, and gW is a
unit there. The y coefficient is still -d r/(g U V1). The
factor at G in the last inverse and the second term in (7)
are fixed by choosing x mod |d| e G in the inclusion-exclusion
step of section 3. This costs at most G classes per tuple, leaving
a component on v0 and another at y. The real terms in (7) have
the same variation as before. The remaining modulus in a pair
divides y lcm(v0,v0'), still at most 8 A Z^2.

### 7c. Completion on a general progression

For nonexceptional y first reduce the single inverse coefficient
of the paired phase as a fraction, obtaining a unit b modulo Q,
where y|Q. Any missing unit restrictions are imposed by ordinary
inclusion-exclusion with N^o(1) terms. For a progression x=x0+s n
of length T<=O(A/s+1), no coprimality between s and Q is needed.
Completion in x with the full transform on Z/QZ costs at most
 tau(Q) sqrt(Q) * (1/Q) sum_{k mod Q} |sum_{n in interval} e(k s n/Q)|
 << tau(Q) sqrt(Q) (log(2Q)+T gcd(s,Q)/Q)
 << N^o(1) sqrt(A) Z.
The middle bound follows by grouping the geometric sums modulo
Q/gcd(s,Q); the final bound uses Q>=A. The complete transform
uses the classical Kloosterman bound |S(b,k;Q)|<=tau(Q)sqrt(Q)
for (b,Q)=1. For completeness, prime powers beyond the prime
Weil estimate may be treated with an absolute constant per prime:
for Q=p^(2j), split a unit x=a+p^j n; orthogonality forces
k a^2=b modulo p^j, at most four unit roots and cost <=4 p^j.
For Q=p^(2j+1), j>=1, first sum the lifts modulo p^(j+1);
the same condition modulo p^j remains. Over a fixed root mod p^j
the p lifts a+p^j n give a quadratic Gauss sum with unit leading
coefficient b/a^3 modulo p by the inverse Taylor expansion.
It costs sqrt(p) for odd p and <=2 for p=2. At most four roots
suffice also at 2 (for unit roots x,y one uses
(x-y)(x+y)=0 modulo p^j). CRT then gives N^o(1) sqrt(Q), which
is all that is used here.

### 7d. Sum over the common part

In each fixed group g,W,W' there are at most
 O(Z^2 X Y/(g^3 W W'))
tuples. In the unequal-coefficient estimate after the square root
the extra factor G=g W W' therefore leaves at most 1/g^2 of
the original bound, up to N^o(1). The sum over W,W',g is harmless.
For equal coefficients, M0=g U V1 need not be squarefree, but
the argument of section 4 used only the divisor bound and the
implication c|d r => c=c1 c2 with c1|d, c2|r. Both remain valid
with repetitions, so we may use the same bound per fixed g,W,W'
and sum. The prime-box diagonal of section 2 is unchanged since
the m are still smaller than q and their differences smaller
than q. This completes the ordinary divisor extension.

## 8. Product localization enlarges the entire admissible window

Use a different localization in the first Cauchy. In sections 5 and 7
the full divisor-window conclusion continues to hold when (1) is
replaced by the following conditions, with fixed positive margins,
at every z in [u,v]:
 z>t+2rho,  3z>h+4rho,  3h+8rho-2t<a/2,
                       h+z+3rho-t/2<a/4.                         (8)
At a=b=.5 and h=.04, for example, the upper exponent endpoint may
now approach .085 instead of .05666. A factor of the alias is still
required. The entire ordinary-divisor selection in section 7a is
made before splitting m into doubled blocks.

For each m block choose lambda>=0 and delta=N^(-lambda) such that
 lambda<z-t-2rho,   lambda<3z-h-4rho,
 2h+3z-2t+4rho-lambda<a/2                                        (9)
with uniform margins; these are possible by (8). We still have
z<a/2 and h+z<a/2 by the last inequality of (8) and t<z.
In particular the original truncations and unit conditions hold.
Partition the product m p into intervals of length delta Z A,
keeping the bin index together with q,w in the first Cauchy.
This multiplies its cost by O(1/delta). On expanding the square,
sum the bins immediately; the new restriction is simply that the
two products m1 x,m2 y have the same bin. It is independent of w
and hence does not change Poisson. For fixed y it cuts x to one
interval of length O(delta A). It forces
 |d| <= delta X/g,  |m1/m2-y/x| << delta,
where d q=U x-V1 y as before. The original diagonal normalized
square therefore costs O(B/(delta A Z)) up to subpowers.

For degenerate pairs in section 4 the first congruence now leaves
 O(A (1+delta A/|d|)) << delta A^2/|d|
choices of x,y, since |d|<=delta X and X<A. This improves the
degenerate estimate before the square root by delta.

For unequal pairs in each fixed g,W,W' group use the same completion
as in section 7. The number of tuples is down by delta from the
shorter d range. In addition the two pairs of multipliers must satisfy
 |m1/m2-m1'/m2'| << delta.
For fixed m1,m2,m2' this cuts m1' to an interval of length O(delta Z).
Its allowed multiples of gW number O(1+delta Z/(gW)). Consequently
the earlier bound for the number of tuple pairs in that group may
be multiplied by
 O(delta^2 (delta+gW/Z)).

For large gW we use a saving omitted deliberately in section 7:
both tuples are in the SAME g,W,W' group. Impose the two base
progressions first. Their intersection is one class modulo
m0=lcm(|d|e,|d'|e') or empty. Refine it to at most G classes
modulo m0 G, not G^2. This fixes x mod G and BOTH q values mod G
since |d| and |d'| divide m0. Every CRT component previously
handled is fixed and no new factor contains y. Thus after the
square root the extra cost from CRT is only sqrt(G). The resulting
relative factor per group compared to the original ungrouped
estimate is
 O( delta/g^2 * sqrt((delta+gW/Z)/G) )
 << delta^(3/2)/g^2,
since gW<=G and 1/Z<=delta. Summing over the groups gives the
claimed saving, including arbitrarily high prime powers in m.

Collecting the normalized square, before the sum over D, gives
up to N^(O(eta)+o(1))
 B/(delta AZ) + sqrt(H)/(sqrt(delta) Z^(3/2))
  + 1/(sqrt(delta) Z) + sqrt(delta) H Z^(3/2) (A/B) A^(-1/4).
The third term is absorbed by the first. Multiplying by N^(2rho)
as in SharpFactoredAliases section 5 and using (9) proves the
assertion. Product localization is not a smooth approximation to
the original sharp kernel: it only partitions an intermediate
finite sum in the proof of an upper bound.

