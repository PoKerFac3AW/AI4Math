# Group before cutting: a reduced cofactor Haar estimate (paper proof)
For the completed top square under RH. The cutoff in this note is on
n=gcd(B,q), not the old u, so it is a replacement reduction rather than
a disjoint contribution. Notation from CompleteTopRH4H.md and
AllScaleSmallDivisors.md. Throughout U is the upper edge of (N/2,U],
theta=U/N, and V<=N is a positive real threshold.

## Exact arithmetic regrouping
In P(B) write B=b u, q=s u squarefree, (u,s)=1, and then
t=gcd(s,b), s=a t, b=j t, n=u t. Thus B=j n, q=a n, (a,B)=1,
n=gcd(B,q). Conversely at fixed n|B and squarefree q=a n with
(a,B)=1, all t|n occur, each exactly once. Since
  sum_{t|n} mu(n/t)/t = mu(n) phi(n)/n
for squarefree n, grouping first gives
  P(B)=sum_{n|B} mu(n) phi(n)/n L(N/n;B).
The signed sum over t has already been performed. Subtract the same
density D(B)=I rho(B) inside L as before, obtaining the harmless term
  D(B) sum_{n|B} mu(n)phi(n)/n = D(B) prod_{p|B} 1/p.
Its l1 norm through N is O_eps(N^eps) by inserting (N/B)^eps and
taking an Euler product as before. The remaining n<=V portion is
  G_V(B)=sum_{n j=B,n<=V} mu(n) phi(n)/n E(N/n;nj).
We prove for 1<=h<=N/2 an integer that
  sum_{2h<i<=N} |H_h G_V(i)|^2 <<_eps V h N^eps.             (1)

## Transform the common coprimality exactly
For complex z write chi_z(a)=prod_{p|a}(1-p^{-z}) and
  rho_z(n)=rho(n) prod_{p not dividing n}(1-p^{-z}/(p+1)).
The latter product converges absolutely in Re z>0. Define
  L_z(Y;n)=sum_{Y/2<a<=theta Y,(a,n)=1}
                    mu(a)^2 chi_z(a) log(Y/a)/a.
The Dirichlet series of G_V in Re z>1 is zeta(z) J_V^*(z), with
  J_V^*(z)=sum_{n<=V} mu(n) phi(n)/n n^{-z}
                 [L_z(N/n;n) - I rho_z(n)].                (2)
Indeed summing j^{-z} over (j,a)=1 gives zeta(z) chi_z(a),
and at primes not dividing n the normalized j-series of rho(nj)
has factor 1-p^{-z}/(p+1). Hence the inversion retains the full
B-dependent coprimality. The right side continues to Re z>0
apart from the usual zeta pole; J_V^* is bounded in each fixed
right half-plane for this finite V,N.

For z on Re z=1/2+c, 0<c<1/10 fixed and |Im z|<=N^8, we claim
  |J_V^*(z)| <<_{c,eps} sqrt(V/N) N^eps.                    (3)
Here are details so the apparent two small-prime denominators are
not assumed invertible. First in w set
  R_n(w,z)=sum_{(a,n)=1} mu(a)^2 chi_z(a)/a^{1+w}
          =prod_{p not dividing n}(1+(1-p^{-z})p^{-1-w}).
Initially Re w>0. Extract zeta(1+w); the remaining factors are
1-p^{-1-w} at p|n and
  (1-p^{-1-w})(1+(1-p^{-z})p^{-1-w})
at the others, giving absolute convergence in Re w>=-1/2+c'
for any fixed c'>0 and size O_{c,c',eps}(n^eps) there. The
residue at w=0 is precisely rho_z(n). No individual local factor
has been divided out at p=2.

On a block D<n<=D'<=2D, D>=1, use outer Perron on na, w initially
at real part 2 and height N^16, endpoints m+1/2 and floor(N/2)+1/2
for floor(N/2)<=m<=U. As in estimate (B) of ResonantSmallDivisors,
move w to -1/2+c' and subtract its residue; before restoring the
logarithm this is the density rho_z(n) times the logarithm of the
ratio of the endpoints. On that line use an independent Perron
variable x for the finite n sum. The Dirichlet series in x for
mu(n)phi(n)R_n(w,z)/n (n^{-x} yet to be summed) equals
  zeta(1+w)/zeta(x) times an absolutely convergent product,
whose local factor is
  [1+(1-p^{-z})p^{-1-w}-(1-p^{-1})p^{-x}]
                     (1-p^{-1-w})/(1-p^{-x}).             (4)
To see this, first multiply in Re w>0 and Re x>1 and continue in w
using the bound on R_n. Then continue in x. The local deviations
are absolutely summable for Re x>=1/2+c', Re w>=-1/2+c' and
Re z=1/2+c, since only products of two strictly half-power terms
or smaller remain. This calculation never uses a reciprocal of
1+(1-p^{-z})p^{-1-w}.

The inner Perron at floor(D')+1/2 and floor(D)+1/2 has height N^24,
starts at Re x=2 and moves to 1/2+c'. Incorporate the imaginary part
of z+w by a vertical shift of x in (4). Under RH the zeta quotient
is O_{c',r}(N^{O(r)}) at these heights, for any fixed r>0; on this
w line Re(1+w)=1/2+c', so it is far from the pole. The absolute
coefficient norm at 2 is O_{c,c',r}(N^{O(r)}) by the bound on R_n.
Consequently partial summation in n for n^{-Re(z+w)} gives
  |sum_{D<n<=D'} mu(n) phi(n)/n R_n(w,z) n^{-z-w}|
      << D^{1/2+c'-Re(z+w)} N^{O(r)} log N
       = D^{1/2-c} N^{O(r)} log N.
The outer vertical integral now gives
  O(N^{-1/2+c'} D^{1/2-c} N^{O(r)} (log N)^2).
Both Perron truncations and horizontal integrals are negligible:
spacing of the logarithms from integer cutoffs is >>1/N. The outer
absolute series at 2 uses |chi_z(a)|<=tau(a); on the horizontal
sides the individual R_n estimate and the subpower zeta bound suffice
even after a trivial sum over n, by the N^{-16} factor. In the inner
Perron one similarly has the N^{-24} factor and the stated absolute
norm at 2. Real-weight restoration by partial summation of log(N/(na))
uses its bounded variation across the selected shell; replacing the
rounded endpoints by the continuous ones costs O(D^{1/2}/N) since
rho_z(n) is uniformly bounded. For n=1 one uses the same outer
integral with R_1 alone. Summing the blocks and taking c',r small
independently of the fixed c proves (3).

## The full clipped conclusion
At |Im z|>N^8 on Re z=1/2+c, we have |J_V^*|<<sqrt(V)N^eps by
|chi_z(a)|<=tau(a) and the elementary divisor bound (or harmonic
divisor sums). The double-difference Mellin argument in (1) of
AllScaleSmallDivisors therefore applies verbatim: zeta(z)J_V^*(z)
satisfies its (3),(4), and the linear residue cancels. This proves (1).
Consequently for fixed 0<delta<1, up to O_delta(N^{1-delta/4}) on
the completed whole dyadic triangle, we can keep on both sides only
  sum_{n j=B,n>N^{1-delta}} mu(n) phi(n)/n E(N/n;B).
This follows by the same two mixed Cauchy bounds with V=N^{1-delta},
including every common clip and all three shifts. Now j<N^delta,
and in L the remaining a satisfies a<N^delta and (a,B)=1.
This removes every term with a small **actual** gcd(B,q) in the
density-subtracted representation. It does not establish a bound
for the surviving signed short-ratio correlations or a termwise
bound for the uncentered physical subbox.
