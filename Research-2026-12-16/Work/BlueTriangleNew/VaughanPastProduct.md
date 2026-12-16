# Removing the U^2 loss for the same true matrix at small h

Paper result. Use VaughanTrueFrame and VaughanTrueProduct, with
H=K^h, fixed delta<=h<=1/45-delta. There exist a0(delta)>0 and
eta(delta)>0 such that, if the grid exponent a<=a0 and 20a<delta,
every signed matrix entry with
                   Y Z >= K^(1-eta)                                     (1)
is O(K^(1-c)) for a fixed c>0. Thus the whole region is power saving
for the actual all-ones vector at the SAME s. There is no U^2 loss,
no change of Mobius cutoffs, no product-dependent choice of s, and
no Dirichlet GRH. The remaining region Y Z < K^(1-eta) is not
controlled by this result. The proof below uses a composite-modulus
adaptation of SharpDistinctAliases sections 4-5 and the trilinear
bound of DirectVaughan section 3.

## 1. Set-up and the balanced branch

Write R=K/Y<=S=K/Z after swapping inputs, t=log_K(S/R).
The active R,S are >> H/U, U<=K^(2a). Set a small fixed beta>0
in terms of delta. All epsilon losses below may be made arbitrarily
small. The coincident aliases have a power saving by VaughanTrueProduct
section 3, including after restricting d,e to arbitrary doubled blocks.
Here d,e<=U are the two Mobius indices. The nonzero determinant
 n=k e r' - l d r
can be restricted to 0<|n|<=K^nu with nu=4a+eta+epsilon (up to a
fixed factor), by (1) and Schwartz decay, with arbitrary power-saving
tails. Equivalently, when the multiplied index sizes dr~A, er'~B
satisfy AB<K^(1-epsilon) all nonzero terms are negligible. Thus
 R S >> K^(1-4a-epsilon).
We take beta first and then a,eta,epsilon sufficiently small, so
K^nu=o(R), U=o(R), and all fixed margins below hold.

If t<=h+beta, group the multiplied indices as A<=B up to swapping.
Treat them as general subpower coefficients. The dependence of the
smooth masks on r/R,r'/S can be separated by Fourier expansion in
these two scaled variables: each mode has the corresponding divisor
sum as coefficient at dr or er', of subpower size, and the remaining
profile seminorms decay summably in the modes by uniform smoothness.
For that expansion extend on a fixed larger positive box and retain
individual support cutoffs, independent of the other index.
Invoke the nonzero-determinant argument of DirectVaughan section 3,
using Bettin--Chandee Theorem 1, https://arxiv.org/pdf/1502.00769.
In its notation with alpha=log_K A, b=log_K B, w=log_K G, the two
exponents relative to K, apart from adjustable epsilon losses, are
 h+17(alpha+b-1-w)/20 -3(alpha+b-2w)/20 +(b-w)/4,
 h+(alpha+b-1-w) -(alpha-w)/8.
Both decrease with w. Here alpha+b<=1+4a+eta+o(1),
alpha+b>=1-epsilon and b-alpha<=h+beta+2a+o(1).
As beta,a,eta,epsilon tend to zero, the upper bounds tend to
 h-1/40+h/8 and h-(1-h)/16,
strictly negative uniformly up to h=1/45-delta.
This proves that branch with margins. No primality of dr is used.

## 2. Progressions on the unbalanced branch

Now t>h+beta. Work with fixed d,e,n and the smaller side r~R.
The normalized prefactor is K H/(d e R S). The relevant positive
numerators have k comparable to d R/H, in particular 0<k<r.
The other numerator l is determined uniquely whenever
                  k e r' = n mod d r.                                  (2)
As in DirectVaughan section 2 translate the smooth integration variable
by K k/(dr). Extract e(-K k/(dr)). The remaining amplitude has
bounded scaled variation in r/R, r'/S, k H/(d R), uniformly in n:
the shift between the transforms is Delta=K n/(d e r r'), and
differentiating produces powers of Delta absorbed by Schwartz decay.
This applies also to the factors R/r,S/r'. Insert a smooth k cutoff
one on the shell and leave l unrestricted; omitted terms are rapid.
A smooth Fourier expansion in r'/S alone yields a common sequence
c_m supported on m~S, with |c_m|<=Lambda(m), and remaining r,k
amplitudes of bounded scaled variation with summable mode constants.
The m sequence does not depend on p or k; in the character branch
below it is Lambda times a smooth weight with fixed derivatives
up to polynomial mode costs paid by faster Fourier decay.

The higher powers on the r side are negligible. There are
O(sqrt R L) of them; for fixed k the progression (2) has at most
O(1+S |n|/(d R)) solutions, since gcd(ke,dr) divides n if soluble.
After charging log weights and O(d R/H) choices of k, this costs
 O(K L^C R^(-1/2) (1+|n|))
per d,e,n since R<=S. For the remaining r=p prime, p does not divide
d e k n. Condition (2) is equivalent to the TWO conditions
    k e r'=n mod d,          r'=n inverse(k e) mod p.                   (3)
The first, crucially, is independent of p for fixed k. The second
class is nonzero and pairwise distinct as k varies for fixed p.

## 3. R>=K^.30: additive large sieve plus the small modulus

Split r'=m by its residue b mod d, retaining k e b=n mod d.
For that b let E_p(v) be the sum of c_m 1_{m=b mod d}
times (1_{m=v mod p}-1/p). Discrete Parseval and the additive
large sieve at distinct fractions j/p, exactly as in
SharpDistinctAliases section 5a, yield
 sum_{p~R} sum_{v mod p} |E_p(v)|^2 << (S+R^2) S L^2/R.
Use Cauchy over the O(d R^2/H) pairs p,k and distinctness in (3).
After summing the d residue classes and restoring the prefactor the
cost per d,e,n is
 O(K L^C sqrt(d)/e sqrt(H/R+H R/S)).
Both ratios save a fixed power independently of a,eta once beta
is fixed. The remaining main expression replaces the second
condition in (3) by 1/p and keeps the first condition exactly.
It will be estimated in section 5.

## 4. R<K^.30: use the character mean only on the short modulus

Here S>>K^(.70-4a-epsilon). First discard prime powers m sharing
a factor with d or with p, both in (3) and in the 1/p approximation.
There are O(L^2) per p, costing O(K L^C R/S) per d,e,n. On units,
expand the first condition in characters psi mod d with individual
Fourier coefficients <=1 in modulus (at most d characters). The
second condition gives characters chi mod p, with factor 1/(p-1).
Its principal term can be replaced by 1/p at cost O(K L^C/R)
using the trivial m sum. For each fixed psi and smooth mode F,
   (1/R) sum_{p~R} sum_{chi nonprincipal mod p}
        |sum_m Lambda(m) psi(m) chi(m) F(m/S)|
    << K^epsilon (S/R+S^.95+R sqrt S).                                (4)
Indeed use Vaughan at S^.1 for Lambda(m). The free Type I variable
has length >>S^.8, whereas chi psi has period p d and mean zero,
since p is prime coprime to d. Completion as in AllShellMixed
section 2 gives arbitrary power saving by S^.8/(R d)>>K^.2
for small parameters. The isolated small term vanishes. For Type II
factor psi by complete multiplicativity and absorb into the two
sequences. Separate the smooth weight by Mellin inversion on doubled
rectangles with lengths X,Z>>S^.1, X Z comparable to S.
The ordinary multiplicative large sieve for primitive characters and
Cauchy give K^epsilon sqrt(S(X+R^2)(Z+R^2))/R as there, proving (4).
The smooth mode derivative costs are summable as above.
Charge the k choices absolutely and sum at most d characters.
After the prefactor, (4) costs at most
 K^(1+epsilon) (d/e) (1/R+S^(-.05)+R/sqrt S)
per d,e,n. The bracket saves a fixed power by R>>K^(delta-2a)
and R<K^.30. Only the same 1/p main expression remains.

## 5. The retained small-modulus projection

For each k this expression has an m sum independent of p, of size
O(S L), retaining the condition k e m=n mod d. In the separated
amplitudes the p sum now has weights (log p)/p times a smooth scaled
factor, with phase e(-K k/(d p)). Its reciprocal parameter K k/(d R)
is comparable to M and R>=K^(delta/2) for large K. Thus
lane1/LowProductAnnulus section 2 plus partial summation saves a
fixed K^(-kappa), kappa depending only on delta, versus the trivial
O(L) bound. Summing O(d R/H) choices of k and restoring the prefactor
costs O(K^(1-kappa) L^C/e). This keeps the real center K fixed;
no assertion about arbitrary coefficients on the smaller prime
variable was used.

Finally all estimates outside section 1 have fixed power gaps
in the limit a,eta,epsilon ->0 at fixed delta,beta, including the
reciprocal gap just obtained. There are at most O(K^(4a+nu)) triples
d,e,n; extra displayed losses from d,|n|,epsilon vanish in that
limit. Take a,eta,epsilon sufficiently small in that order, or all
bounded by a sufficiently small constant depending only on delta,beta,
to preserve a positive power. Sum the logarithmic number of box pairs.
This proves (1) with the original U and s. No claim of a full triangle
bound or analytic Lean verification is made.
