
# Fourth moment of the true signed translate, with no logarithmic cost

Use e(x)=exp(2 pi i x), primes A<=p<2A, and the measure
 dmu=(log p)/(p-1) on nonprincipal characters, summed over these p.
Let W(y)=integral psi(v)e(-vy)dv, with psi smooth supported on
1/2<=|v|<=2 as in SharpVaughanBridge, and
 T(chi)=sum_{t in Z} W(-t/H) conjugate(chi(N+t)).
For A^2<=N<=A^3.2, H>=sqrt(A) and A large we prove
          integral |T|^4 dmu << A H^2.                             (1)
The integer N is fixed throughout. In particular (1) applies for
1/5<=h<=1/3, A between sqrt(N/H)/log^C N and sqrt(N/H),
H=N^h, including when H is a constant multiple of A.
This proof uses the true shift phase, not just a count of
multiplicative coincidences. It is an analytic estimate, not Lean.

## 1. A reciprocal-phase prime sum

Uniformly in any subinterval I of [A,2A] and any real F with
 A^.9 <= |F|/A <= A^2.8,
 we have
       sum_{p in I} (log p) e(F/p) << A^(1-c)                     (2)
for an absolute c>0. Here and below smooth weights of bounded total
variation may be reinstated. We give details to specify the full
parameter range.

For y~Y with Y>>sqrt(A), the sixth-derivative estimate in
D.R. Heath-Brown, A new kth derivative estimate for exponential
sums via Vinogradov's mean value, Theorem 1,
https://arxiv.org/pdf/1601.04493 , gives on every subinterval
 sum_y e(G/y) << Y A^(-c1)
if A^.3<=|G|/Y<=A^2.85. Indeed after changing sign if necessary,
lambda comparable to (|G|/Y) Y^(-6) is the derivative lower bound,
with a fixed upper ratio. The three relative terms at length Y are
 lambda^(1/30), Y^(-1/30), (|G|/Y)^(-1/90).
All save fixed powers since Y^6>>A^3. For a shorter interval the
three absolute terms are nondecreasing in its length with lambda
fixed. Translation of the interval is harmless, and epsilon in
the theorem can be chosen sufficiently small. All Y here are O(A).

Replace primes by Lambda at cost O(sqrt(A) log^2 A), and use the
finite identity from SharpDistinctAliases 15b with N there replaced
by A. Use ordinary (not smooth) dyadic blocks. The product of the
lengths is comparable to A up to fixed constants. If a factor has
length >=sqrt(A) it is free or logarithmic, since the Mobius
variables have length at most A^.01. Freeze all other factors,
then the sixth derivative bound applies, using partial summation
for one logarithm. Otherwise partition the factors in two parts
with products M<=Y and M>>A^.1, MY comparable to A. To see this,
accumulate factors to reach A^.1; the weight reached is <=A^.6
so the complement is >>A^.4; swap if needed. Group coefficients
are A^o(1) by the fixed divisor bound. The sum to estimate is
 sum_{m~M,y~Y; my in I} alpha_m beta_y e(F/(m y)).
Enlarging the fixed multiplicative intervals here by dyadic
subdivision costs an absolute constant. Cauchy in y and expanding
the square gives after removal of beta the inner phase G/y with
G=F(1/m-1/m'). The equal terms cost relative O(A^o(1)/M)
in the square. Otherwise |G|/Y is comparable to
(|F|/A)|m-m'|/M, between A^.3 and A^2.85 because M<<sqrt A.
Both interval conditions on y have interval intersection.
The same sixth derivative estimate applies, giving the desired
power saving in (2) after summing the polylogarithmically many blocks.

## 2. Completion and the nonzero multiples

Put K=A/H. Poisson in t gives, up to a character-dependent unit,
 T(chi) = H/sqrt(p) sum_k psi(kH/p) chi(k) e(kN/p)
with at most simultaneous sign reversal on the frequencies.
Indeed write n=N+t and expand the shifted function of n at k/p.
Every retained k satisfies K/2<=|k|<=4K and is nonzero mod p.
If K<1/4 the sum is empty. In the fourth power replace the character
average by the sum over all characters for an upper bound, keeping
the displayed polynomial even for the adjoined principal character.
Orthogonality imposes
          k1 k2 - k3 k4 = w p.
Since K<=sqrt A, w ranges over an absolute finite set. If w is
nonzero then g=gcd(k1,k3) divides w (p is prime larger than |k_i|).
For each k1,k3 the integer solutions k2,k4 run along a line with
step (k3/g,k1/g); this gives O(1) choices in the box, uniformly.
Thus each p costs O(K^2) in this case before the H^4/p^2 factor.

## 3. Zero multiple, but nonzero additive shift

For w=0 the additive phase is e(N Delta/p),
 Delta=k1+k2-k3-k4. If Delta=0 the products and sums agree,
so the two unordered pairs coincide, giving O(K^2) terms.
All remaining quadruples with w=0 number O(K^2 log^3(2+K)):
group by the nonzero signed product and use sum tau(n)^2.
Here the indexing is independent of p after extending psi by
zero outside its support. For each such quadruple with Delta!=0
the prime-dependent amplitude
 (A/p)^2 psi(k1 H/p) psi(k2 H/p)
   conjugate(psi(k3 H/p) psi(k4 H/p))
has bounded variation on [A,2A], uniformly. Since
 A <= |N Delta|/A <= 16 A^2.7,
equation (2) with F=N Delta removes the entire divisor logarithm.
Combining with Chebyshev on all other terms gives
 integral |T|^4 dmu << (H^4/A^2) A K^2 = A H^2.
No uniform distribution of N mod p was assumed.

## 4. The narrow transition just below sqrt(A)

The bound O(A H^2) for H^2 L^3<=A follows directly by expanding
before Poisson as in SharpRoughFour. For H<sqrt(A) but H^2 L^3>A,
the same proof gives O(A H^2 L): the exact products cost O(A H^2)
and all unequal products O(H^4 L) by summing log p over divisors.
In the application A=sqrt(N/H) times a factor between log^(-C) N
and 1, this transition meets only O_C(log log N) dyadic H shells.
Thus even paying L^(1/4) in Holder there does not exhaust the
O(N L^2) budget if the ordinary per-shell cost is O(N L).


## 5. Every fixed higher even moment, including the equality edge

Keep A^2<=N<=A^3.2. For every fixed integer s>=2, let K=A/H and
assume K^s<=C A for a fixed C. Then
             integral |T|^(2s) dmu <<_{s,C} A H^s.                 (3)
The case H so large that K<1/4 is empty by Poisson. For all others
we may use the same completed formula as in section 2, with positive
polynomial moments including the adjoined principal character to
bound the actual nonprincipal contribution. The congruence becomes
  prod_i k_i - prod_i l_i = w p,   K/2<=|k_i|,|l_i|<=4K.
Only O_{s,C}(1) values of w occur. It is enough to prove an
O(A K^s) bound before the common factor (H^2/A)^s, including log p.

If w!=0, necessarily K^s comparable to A with constants depending
on s,C. Fix all variables except k_s and write d=|prod_{i<s}k_i|.
The possible p lie in at most one class modulo d/gcd(d,w), by
solving the linear congruence for w p. This class is a unit whenever
it occurs since d<<_{s,C}K^(s-1)<A and p is prime. Each p determines
k_s uniquely. By Brun-Titchmarsh, with log p restored, the cost is
 O_{s,C}(K d/phi(d)),
because the ratio of the interval length to the modulus is comparable
to K and log A/log K is bounded. The average of d/phi(d) over the
s-1 factors is bounded: majorize it by the product of the individual
ratios and use
 sum_{r<=x} r/phi(r)
  = sum_{v<=x} mu(v)^2 floor(x/v)/phi(v) << x
by convergence of prod_p(1+1/(p(p-1))). This gives O(K^(2s)) as
required. The argument is uniform for K^s comparable to A and does
not require the literal absence of nonzero multiples.

For w=0, put Delta=sum k_i-sum l_i. The number of all product
equalities is O_s(K^s log^(s^2-1)(2+K)) by the divisor-square bound.
If Delta!=0 use the prime cancellation (2) exactly as in section 3:
 |N Delta|/A is between A and 8s C^(1/s) A^(2.2+1/s),
and the smooth weight has uniformly bounded variation. This pays
the logarithm. It remains to count the simultaneous product and
sum equalities. Their number is O_s(K^s), as follows.

Cancel all entries that coincide as SIGNED integers on opposite
sides, charging O_s(K) choices per matched pair. For r>=1 unmatched
entries write their absolute values as row and column products of
an r-by-r matrix of positive integers. Such a matrix exists by
distributing each prime exponent with the prescribed row and column
sums (successive greedy transportation, possible because the totals
are equal). Fix signs and a location of a largest entry x, so
x>=(K/2)^(1/r). With the other entries fixed the equality of signed
sums is a LINEAR equation in x. Its coefficient is nonzero: otherwise
the row and column through x would already have identical signed
products, excluded by construction. Hence at most one x is possible.
The remaining r^2-1 entries have product O_s(K^(r-1/r)), since
the whole product of entries is at most (4K)^r. For r>=2 the number
of choices is O_s(K^(r-1/r) log^(r^2-2)(2+K)) by elementary
divisor summation, which is O_s(K^r). For r=1 there is no unmatched
solution. If all entries were matched, the earlier bound directly
gives O_s(K^s). Matrix representation need not be unique; the count
is an upper bound. This proves (3).

In particular, for A<=sqrt(N/H), a=log_N A near (1-h)/2,
the condition for (3) holds if h>= (s-1)/(3s-1), equivalently
H^s >= (sqrt(N/H))^(s-1). For s=3 this gives h>=1/4,
for s=4 it gives h>=3/11. No uniformity in growing s is claimed.


## 6. A sixth moment with a variable number of nonzero multiples

Keep A^2<=N<=A^3.2 and K=A/H. For each fixed 0<eta<1/6, if
K<=A^(.5-eta), then
       integral |T|^6 dmu <<_eta A H^3 (1+K^3/A).                (4)
For K^3<=A apply section 5. Otherwise the product-equality
contribution there is still O(A K^3) before normalization: the
same signed-matrix count works and |N Delta|/A<=24 A^2.7, within
the range of (2). It remains to count nonzero multiples
 k1 k2 k3-l1 l2 l3=w p,   1<=|w|<=W=128 K^3/A.
Fix k1,k2 and the three l variables, write d=|k1 k2|,
g=gcd(d,|w|). Necessarily g divides l1 l2 l3. As in section 5
Brun--Titchmarsh costs with log p
                 O_eta((A/d) g d/phi(d))
for this choice: d<=16 K^2<=A^(1-eta) for A large, and the
one unit progression has modulus d/g. Each p determines k3.

For any g the number of triples with g dividing their product is
O(K^3 tau_3(g)/g), by assigning the prime powers of g among the
three variables and counting multiples. Similarly
 sum_{k1,k2: g|d} d/phi(d)
       << K^2 tau_2(g) (g/phi(g))^2 /g.
Indeed split g=g1 g2, majorize d/phi(d) by the individual ratios
and for each gi|ki bound the sum by O((gi/phi(gi)) K/gi) using
the mean estimate from section 5. All variables are nonzero, so
these bounds hold also for gi>K, with the same absolute constants.
There are O(W/g) multiples w. Summing over g, even dropping the
requirement that it be the full gcd after charging its value, gives
 O_eta( (A/K^2) K^5 W
     sum_{g>=1} tau_2(g) tau_3(g) (g/phi(g))^2/g^2 )
        <<_eta K^6.
The series converges by its Euler product. Restoring (H^2/A)^3
gives (4).

## 7. Upper seam of the five-slot transition

Consequently VaughanJointPacking extends on its lower side to
               H>=N^(1/4)/log(2N)^(3/2),     A<=sqrt(M)/J
in the aggregate O(N log^2(2N)) under precisely its assumptions.
It is enough to add the shells below N^(1/4) down to this limit,
and the critical A window of that note. There
 h=1/4+o(1), a=3/8+o(1), log_A K=1/3+o(1), 1/a=8/3+o(1).
The same packing with s=3 works, since 8/3<3-1/4 by a fixed
margin. The sixth norm costs an extra (1+A^2/H^3)^(1/6)
by (4), with eta=.1. Therefore the per-box cost in the main
estimate is at most
      O(A sqrt(N H) log(2N) J (1+A^2/H^3)^(1/6)).
Sum geometrically in A through sqrt(N/H)/J. The result is
 O(N log(2N) [1+(N/H^4)^(1/6)]).
There are O(log log(2N)) added shells, and the second term is
geometric in H, dominated by O(log(2N)) at the lower limit.
The original principal and endpoint errors remain unchanged.
This proves the stated seam extension; it does not cover the
open power interval below that endpoint.

