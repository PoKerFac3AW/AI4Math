# Full smooth-band extension and a barrier to absolute character bounds

Date: 2026-12-12. Paper proof, not Lean. This note uses notation and
explicit preliminary formulas in the enclosed Shifted28.md. The older
DirectTail.md baseline enters only in passing from the unconditional
cross estimate to the conditional RH residual. No new RH consequence
or assumption on primes in progressions is needed for the cross.

## 1. The two ranges (all floors are taken after division)

Write L=log N. Fix 0<eps<1/6, N sufficiently large. Put
  N^eps <= H <= N^(1/6)/L^18,    P0=floor(sqrt(N)/(H L^16)),
  P6=floor(min(sqrt(N)/H^(3/4), N^(2/3)/H^2) / L^32).
Then for any subset of primes P0<p<=P6 the band cross of X with Y is
  |[X,Y]| << N(1+log(P6/P0)).                                     (A)
Consequently DirectTail.md can use P6 in place of P0, preserving
  [X,X]=[R6,R6]_{p!=q}+O_eps(N L).                                (B)
In particular this is an improvement throughout that whole band:
up to asymptotically negligible floor effects the ratio is
  min(H^(1/4),N^(1/6)/H) / L^16,
whose two arguments after division tend to infinity. At the top
endpoint the gain is at least asymptotic to L^2. The version in
Shifted28.md is stronger for H<=N^(1/32): use there
P28=floor(sqrt(N)/(H^(7/13) L^32)). On the rest use P6.
For H=N^(1/10), the old exponent 2/5 becomes 17/40; this case was
outside the range of the original 28th-moment argument.

No claim is made for the residual pairs p,q>P6, for unsmoothed bands,
or for H outside the specified interval. The balanced long-long pairs
near sqrt(N) require an estimate going beyond generic absolute character
bounds; see Section 5 below.

## 2. The exact centering, and a different treatment of Type I

As in Shifted28.md, [X,Y] equals
  sum_p log p sum_n (Lambda(n)-1) G(n/N)
              sum_{h == n-N mod p} w(h) + O(P6 H L^4+1),
where w(h)=Vhat(-h/(4H)), G(s)=F(s)F(1-s).
Indeed P6<sqrt(N), K=N/H >= N^(5/6), and P6 H L^4=o(N);
all the Poisson, cutoff, and freezing estimates used there remain
valid. In particular P0>=c N^(1/3)L^2 and H=o(P0).
Use the full, untruncated sum_h w(h)=0 first. As in Section 1 there,
centering costs O(P6 H), terms with p|n force n a power of p and cost
O(P6 L), and the principal character costs O(N(1+log(P6/P0))).
In that last bound the sum over unit shifts equals minus the sum
over the SINGLE residue class h == -N mod p, of weight O(1);
there is no loss of H. Remove the principal character of the complete
Lambda sum, not separately for any chopped Type I term.

From now on truncate to |h|<=N^(1/4) in all nonprincipal terms;
Schwartz decay makes the total error smaller than any power of N
because H<=N^(1/6). Set C(chi)=sum_h w(h) conjugate(chi(N+h))
over this truncated interval. The expression to bound is
  sum_p log p/(p-1) sum_{chi != chi0 mod p}
             C(chi) sum_n Lambda(n) G(n/N) chi(n).               (C)
No absolute values are taken yet. Use the exact Vaughan identity
from Shifted28.md with D=floor(N^(1/3)). The Lambda_{<=D} term
vanishes. For the third term -mu_{<=D} * 1 * Lambda_{<=D}
collect d*l=s, with coefficient
  b_s = -sum_{d*l=s,d<=D,l<=D} mu(d) Lambda(l).
All s<=D^2 and |b_s|<=log s by the exact prime-power identity.

Treat mu_{<=D} * log and the portion s<=D of the third term by
summing the nonprincipal characters BEFORE taking absolute values.
For either of these pieces an inner sum is over m with smooth weight
  f_s(m)=G(sm/N) or G(sm/N) log m,
and the fixed s coefficient is at most O(L). For a given p,h it
vanishes if p|s or p|N+h; otherwise the exact kernel is
  (1/(p-1)) sum_{chi != chi0} chi(sm) conjugate(chi(N+h))
  = 1_{m == (N+h)/s mod p} - 1_{p does not divide m}/(p-1).
The first progression here is a unit progression and division is in
the residue field. The sum of f_s on ANY progression equals
(1/p) integral f_s + O(L) uniformly in the residue, by comparison on
successive length-p cells and the L1 norm of f_s'. The subtracted term
is the average of these sums over all p-1 unit progressions, so the
integrals cancel exactly. Finitely supported f_s is smooth away from
zero and extended by zero; the log derivative costs at most O(L)
uniformly on this support. Thus these pieces of (C) together cost
  O(D L^2 H sum_{p<=P6} log p) << D L^2 H P6
   << N^(5/6) H^(1/4) L^(-30) = o(N).
This step does not invoke a pointwise bound for the primorial or
an unproved cancellation between primes. It also avoids a Type I
Pólya--Vinogradov loss.

## 3. Large s and Type II, including dyadic boundaries

For D<s<=D^2 in the third term use the TWO factors s and m, with
coefficients b_s and 1. We have m<=N/D, since G is supported on
[0,1]. Do not use any extra sharp product truncation: impose the
individual bound m<=N/D once, and keep G(sm/N) unchanged. Cases
with m<=D are allowed. The last Vaughan term also has two factors
d>D and m>D and coefficients mu(d), sum_{l|m,l>D} Lambda(l),
each bounded by O(L); both variables can be restricted to <=N/D.
These statements include prime powers in Lambda without approximation.

Use dyadic boxes [M,2M), [B,2B), ordering the two scales M<=B
by relabeling. Individual endpoints, D<s<=D^2, and other single-variable
restrictions are included in the coefficients. Empty boxes and MB>N
can be omitted since G vanishes there. Hence MB<=N, M<=sqrt(N),
B<=C N^(2/3). The prime blocks (R,2R] start at R=P0, and the last
one can be truncated to P6; R>=c N^(1/3)L^2, so B<<R^2.
Separate G by Fourier inversion of G(exp(u)) exactly as before,
with L1 cost O(L^2). No sharp product endpoint is separated by
this procedure. Uniformly in the Mellin parameter write A,B' for
the two character polynomials. The prime character large sieve in
Section 3 of Shifted28.md and the divisor-square calculation give
  sum* |A|^2 << R^2 M L^2,       sum* |B'|^2 << R^2 B L^2,
  sum* |A|^4 << (M^2+R^2) M^2 L^7 << N M^2 L^7,
where sum* denotes all p in the block and nonprincipal chi modulo p.
All estimates apply also to arbitrary subsets of these primes.

## 4. Sixth moment with both diagonal and off-diagonal retained

We need
  sum* |C|^6 << R^2 H^3 + R H^6.
As before enlarge to all characters, then use exact orthogonality
and upper bound by absolute weights. For integer equality of two
triple products of N+h, the differences of elementary symmetric
coefficients are bounded by 2 binom(3,j) N^(j/4)<N (1<=j<=3).
Compare successively modulo N and divide by N, allowing shifts of
BOTH signs. Only identical multisets survive. This gives O(R^2 H^3).
Each nonzero difference has modulus at most 2(2N)^3 and only O(1)
prime factors >R, giving O(R H^6). We do NOT absorb this second
term into the first at the upper H endpoint.

Put W=sqrt(N)/(R L^10). After removing the factor log p for now,
the sum over |C|<=W costs by Cauchy
  << R sqrt(N) W L^2 = N L^(-8).
On the complementary set the fourth moment is at most
  O((R^2 H^3 + R H^6)/W^2).
Apply Hoelder to A,B',C with exponents 4,2,4 and include 1/(p-1):
  << N^(3/4) L^(11/4) (R^(1/2) H^(3/4) + R^(1/4) H^(3/2)) / sqrt(W)
   = N^(1/2) L^(31/4) (R H^(3/4) + R^(3/4) H^(3/2)).
The two terms use the two different P6 caps. They are respectively
O(N L^(31/4-32)) and O(N L^(31/4-24)).
Restoring log p, the Mellin cost, and three dyadic sums costs O(L^6).
The small contribution is O(N L^(-2)); both large contributions
are smaller. This proves (A).

For (B) reuse the exact Section 6 argument from Shifted28.md. To check
all changed endpoints explicitly: P6<N/L^2, so the singleton r=1
vanishes, P6^2<=N/L^64 gives disjoint retained packets across distinct
labels and against the original A0, while every higher prime power >P0
has total coefficient mass jointly O(N L^2/sqrt(P0)).
Since H/sqrt(P0) << L^(-19) at the top endpoint and less below,
the smoothed kernel multiplies this by O(H L) at acceptable cost.
Equal-prime terms cost O(N H L^2/P0)=o(N), and the log-minus-one
piece is negligible by smoothness. Thus the additional removal is
fully justified on the whole band, subject only to the old reduction.

## 5. Why taking absolute values cannot suffice near sqrt(N)

This is a method limitation, not a counterexample for Lambda.
Assume V is not identically zero and G equals 1 on [1/4,4/9],
as for a standard plateau. More generally fix a compact interior
subinterval on which |G| is bounded below uniformly and choose a
corresponding product box. Take R=sqrt(N), R<p<=2R. Let I consist
of integers in [sqrt(N)/2,2sqrt(N)/3]. For independent signs alpha_m
and beta_n in {-1,1}, define the genuinely balanced polynomial
  T_chi=sum_{m,n in I} alpha_m beta_n G(mn/N) chi(mn).
With the same C as above, there exist choices of signs such that
  sum* log p/(p-1) |T_chi C(chi)| >> N sqrt(H),                   (D)
while simultaneously
  |sum* log p/(p-1) T_chi C(chi)| << sqrt(N) H L.                 (E)
These are bounded coefficient examples with the actual translated
smooth weights and the actual prime moduli. The signs can be chosen
once for the entire collection of characters, not per character.

Proof. Since Vhat is continuous and not zero everywhere, its squared
modulus has a fixed positive lower bound on some interval. Thus
sum_h |w(h)|^2 is comparable to H, using Schwartz decay for the upper
bound. The shifts are distinct modulo p for large N, and omission
of at most one nonunit shift costs O(1). Orthogonality removes at
most O(H^2) per p from the principal character. The prime number
theorem on (R,2R] therefore gives
  sum* |C|^2 comparable to R^2 H / L.
By exactly the fourth-moment analogue of Section 4,
  sum* |C|^4 << R^2 H^2/L + R H^4 << R^2 H^2/L.
Here the factor 1/L on the diagonal is the prime count; the second
inequality uses H^2 L=o(R). Interpolating by Hoelder and applying
Cauchy for the upper bound yields
  sum* |C| comparable to R^2 sqrt(H)/L.

For each character all m,n are units. Random independent signs give
E |T_chi|^2 comparable to N by orthogonality of the sign monomials and
E |T_chi|^4 << N^2. For the latter, condition on the beta signs and use
E |sum_i alpha_i c_i|^4 <= 3(sum_i |c_i|^2)^2 by pairings; average
the square of the resulting sum using Cauchy between rows and the
same fourth moment on each row. Hence E |T_chi| >> sqrt(N).
Let Z denote the left side of (D). We have E Z >> N sqrt(H)
and E Z^2 << N^2 H by Cauchy on each pair of characters followed
by the sum of |C| above. Cauchy on the event Z>=E Z/2 gives this
event probability bounded below by an absolute positive constant
(depending at most on the fixed cutoffs).

In the signed sum, first sum over characters. For each pair m,n,
the coefficient of alpha_m beta_n is bounded by
  O(sum_h |w(h)| sum_{R<p<=2R} log p
          (1_{p divides mn-N-h}+1/(p-1))) = O(H L).
Indeed mn<=4N/9, so the difference is nonzero and has O(1) prime
divisors >sqrt(N). The principal subtraction costs O(1) per h by
Chebyshev. Thus the signed sum has expected squared modulus
O(N H^2 L^2). Markov with a sufficiently large fixed constant gives
(E) simultaneously with (D) for some choices of the signs.

It follows that an absolute character bound uniform over bounded
bilinear coefficients cannot give the O(N L) target near sqrt(N)
on polynomial H. One must use actual arithmetic or preserve signs
across characters. This does NOT exclude a more specialized absolute
bound for genuine Vaughan coefficients, and does not prove the
long-long Goldbach residual.
