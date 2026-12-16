# Four rough arithmetic groups without completing the free variables

Ordinary-RH sharp framework, actual character expression (34) in
SharpDistinctAliases. The estimate below for the block itself uses
no zero hypothesis. It is not an estimate for the full Lambda sum.

Let L=log(2N), J=log(2L), A the smaller prime scale, M=N/H,
H>L^2. Assume A>=N^c, H^2 L^3<=A, A<=sqrt(M) and choose
fixed c0>0. Consider any product of four coefficient sequences b_i
supported on 1<=r<=R_i with R_i^3<=A^2, only on integers with
no prime factor below N^c0 (including 1). Assume |b_i|<=1 after
extracting at most one total factor of L. The variables can occupy
ENTIRE power intervals; neither dyadic localization nor smoothness
of the b_i is required. In particular take all four near exponent
1/4 whenever a=log_N A>3/8 by a fixed margin. Insert their Dirichlet
convolution in place of Lambda(n) in (34).

With ordinary multiplicative large sieve the nonprincipal cost is
 O(A sqrt(N H) L^(5/3) J)                                        (1)
including the one allowed L. With the prime-modulus large sieve
estimate (P) specified below and R_i^3<=A^(2-delta) for fixed
delta>0, this improves to
 O(A sqrt(N H) L J^(5/3)).                                       (2)
Without the extracted logarithm divide both by L. In particular
(2) fits the full O(N L^2) budget after summing dyadic A geometrically
through sqrt(M)/J^(5/3), then over all allowed shells. Both bounds
are intended for a fixed finite number of product groups, not an
arbitrary sum of logarithmically many such groups. Constants can
depend on c,c0,delta.

## 1. Correct arithmetic scope

To apply this to a subfamily of actual HB terms, first remove prime
powers at n on the support of w0. If N^c0< N/(2L^2), the omitted
Lambda values whose n has a prime divisor below N^c0 consist only
of such powers. On a fixed shell and A box the error is at most
 O(H sqrt(N) L^C):
for |t|<=H L^4 the support forces N+t-n>0, and the sum of log p
over its prime divisors is O(L). The remaining t tail is rapidly
small. Here H^2 L^3<=A<=sqrt(N/H) gives H<=N^(1/5).
Now multiply the ENTIRE finite HB identity of SharpDistinctAliases
15b by the rough indicator on n. This is an exact multiplicative
cut on every factor. There is no claim that the modified long factors
are smooth or still admit the earlier Poisson argument.

Group the bounded number of factors in a term into four groups
whenever each product is bounded by the indicated length. One may
first cut each factor into a fixed number of exponent intervals
and assign qualifying blocks deterministically, counting each once.
The rough support gives a bounded number of prime factors with
multiplicity for each product, hence O(1) possible factorizations
per coefficient. This justifies the bounded coefficients, with one
L for the unique logarithm. For example, take the HB term with the
three zeta factors and one log factor each in
[N^(.25-epsilon),N^(.25+epsilon)], Mobius factors all equal to 1,
and restrict to the rough support before evaluating the term.
It is a legitimate four-group block for small epsilon and a>.375
with sufficient margin. The rest of the HB terms can cancel such
a block algebraically: no positive contribution to Lambda, or
freedom to use smooth Poisson on roughened complementary terms,
is being asserted.

## 2. True mask, principal and shifted character terms

Denote the convolution including the logarithm by B(n). Then
|B(n)|<<L on its rough support. Its total absolute mass up to 2N
is O(N) by the elementary rough count
  # {r<=X: all prime factors >=N^c0} << 1+X/L,   X<=N^C,
where for r>1 one singles out a prime factor and bounds the others
by the harmonic product product_{N^c0<=p<=N^C} (1-1/p)^(-1)=O(1).
In particular sum_{r<=N^C, rough} 1/r <<1 uniformly.
Since R_i<A, all four inputs are units at p in [A,2A).
Freeze the reflected mask as in SharpConditionalSeam by absolute
counting over n=N+t mod p, with total error O(H^2 L^3).
Write F(x)=w0(x)w0(1-x), where w0 is the actual scale-dependent
mask of SharpDistinctAliases. The principal character contribution
is O(N) by the progression argument in SharpConditionalSeam: W has
total t sum zero and O(1) absolute mass on any one residue class.

Let dmu denote the measure (log p)/(p-1) on all nonprincipal
characters of primes p in the box. It has total mass O(A). Write
 T(chi)=sum_t W(-t/H) conjugate(chi(N+t)).
Then
 integral |T|^4 dmu << A H^2.                                    (3)
Indeed truncate to |t|<=H L^4 at negligible cost. Add the principal
characters and use orthogonality. For exact equality of two products
(N+t1)(N+t2)=(N+t3)(N+t4), the sums agree by rounding after division
by N, since H^2 L^8=o(N), then products of shifts agree and the
pairs coincide up to order. This costs O(A H^2). Otherwise the sum
of log p over prime divisors of the nonzero difference is O(L),
so the total cost is O(L H^4), using the O(H) absolute t mass.
The size hypothesis on H suffices.

## 3. Whole-power Mellin separation and rough sixth moments

The Mellin transform f(s) of F satisfies
 integral |f(1/2+it)| dt << J
by the two-derivative estimate in SharpConditionalSeam, which is
purely deterministic and independent of its GRH hypothesis.
Mellin inversion separates all four inputs with a joint factor
sqrt(N) and cost O(J). For each fixed frequency form
 B_i(chi)=sum_{r<=R_i} b_i(r) chi(r) r^(-1/2-it).
Its cube is a character polynomial of length R_i^3 with coefficient
square mass O(1), by bounded factorization and the rough harmonic
bound of section 2. The ordinary multiplicative large sieve gives
 integral |B_i|^6 dmu << (L/A)(A^2+R_i^3) << A L.
Alternatively use the following explicit external input from the
parallel prime-modulus estimate:
 (P) integral |sum_{r<=X} a_r chi(r)|^2 dmu <<_delta
               A J sum_r |a_r|^2,   X<=A^(2-delta).
This gives A J instead of A L. No claim of removing the J by
assuming that prime conductors behave like independent samples is
used. Apply Holder with four exponents 6, one exponent 4 for T,
and 12 for the constant. By (3) the total bound including all
smooth and logarithmic factors is
 O(sqrt(N) L J (A R)^(4/6) (A H^2)^(1/4) A^(1/12)),
R=L or J respectively. This gives (1) and (2). The only J in the
Mellin factor is the cost of the actual shrinking reflected endpoint;
with a fixed smooth interior profile this one J is absent.

