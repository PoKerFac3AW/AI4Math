# A two-conductor amplification of the true major-arc bound

This replaces the restriction theta<1/6 in ActualPrimeMajorArcs
by any fixed
                    0 < theta < 30/107.                          (1)
In particular, under ordinary RH, the whole signed contribution
where |P(alpha)|>X^(92/107+epsilon) is O_epsilon(X L^2).
The simultaneous noncentral major-arc energy (A) itself uses
neither RH nor GRH. This is an analytic paper argument. It does
not bound the smaller actual amplitudes on complementary arcs.

## 1. Keep two conductors in the quadratic form

Use the earlier notation R=X^theta, Q=X^theta', with
theta<theta'<30/107, and f_r as defined there. In section 3 of
that note square the sum of norms over conductors directly
instead of taking its Cauchy bound. For each pair r,s put
u=lcm(r,s). If both induced Gauss coefficients are nonzero
then q=u l with (l,u)=1: at each prime of u the exponent in
q is forced to equal the one in the corresponding conductor.
Relax all other compatibility restrictions. In (3) this gives
the cost
  << X sum_{r,s} f_r f_s sqrt(rs) u/phi(u)^2
         sum_{l<=R,(l,u)=1} l/phi(l)^2 sum_{a<=R,(a,u)=1} 1/a,
retaining u<=R. The same two Euler-product rebates now apply
to u. Since sqrt(rs)/u=gcd(r,s)/sqrt(rs), the cost is
  << X L^2 sum_{r,s} f_r f_s gcd(r,s)/sqrt(rs).                  (2)
After the rebates extend to all pairs by positivity. The errors
from removing bad primes and the background still cost only
O(R^2 L^5). The explicit formula errors of the earlier section 1
still have aggregate o(X): theta<.281 gives 2.5 theta<1.

Here is a short sufficient spectral bound. On ANY M distinct
positive integers this gcd matrix has operator norm O_e(M^e)
for every fixed e>0, independent of the maximum integer.
For M>=2 discard entries <1/M at operator cost <=1 by row
sums. For the symmetric remainder take the trace of the
2k-th power. Each step has reduced ratio a/b with ab<=M^2,
and matrix entry 1/sqrt(ab). In a closed walk the products
of all a's and all b's coincide, say with n<=M^(4k). There
are at most tau_{2k}(n)^2 walks per starting point for each
n since the ratios determine the entire walk, and each has
weight 1/n. Thus the trace is
   <= M sum_{n<=M^(4k)} tau_{2k}(n)^2 / n <<_{k,d} M^(1+4kd)
for each d>0 by the fixed divisor bound. Take the 2k-th root,
then choose k large and d small. The original gcd matrix is
positive semidefinite by gcd(r,s)=sum_{d|r,d|s} phi(d), so
the square root of its quadratic form obeys the triangle
inequality across independent contributions to f.

## 2. Counting the zeros that actually contribute

Let N_r(sigma) count all zeros beta>=sigma with |gamma|<=Q/r
of primitive characters of conductor r, with multiplicity.
For .8<=sigma<1 and arbitrary fixed e>0,
   max_r N_r(sigma) <<_e Q^((2+e)(1-sigma)),
   sum_r N_r(sigma) <<_e Q^((4+e)(1-sigma)).                   (3)
Use Jutila, On Linnik's constant, Math. Scand. 41 (1977),
https://journals.msp.org/mscand/article/download/1943/1942/1974
p.46, Theorem 1 (1.7) and (1.8). The fixed modulus bound
uses r*(Q/r)=Q. For the combined bound cover r<=Q by
Q^((i-1)/k)<r<=Q^(i/k) for i=1,...,k, including r=1 in
the first. The modulus limit squared times the height limit
is at most Q^(2+1/k). Take k sufficiently large and reduce
the epsilon in (1.8). Crucially the number of groups is
fixed in Q, avoiding a log loss at sigma close to 1.

For .5<sigma<=.8 we use
   max_r N_r(sigma) <<_e Q^((7/3)(1-sigma)+e),
   sum_r N_r(sigma) <<_e Q^((24/5)(1-sigma)+e).                (4)
The first is Chen-Gupta-Li, https://arxiv.org/pdf/2507.08296,
Theorem 1.2, p.3, all-moduli case of the fixed q estimate,
with q=r and T=max(2,Q/r). The second follows from the
classical Montgomery-Huxley hybrid estimate as stated, with
its original references, in Koukoulopoulos,
https://arxiv.org/pdf/1405.6592, (1.2) and the paragraph
immediately following it. For r~D use modulus limit 2D and
height max(2,Q/D); their squared-modulus times height is
O(Q^2); log losses are harmless in (4). The case beta<=.5
uses instead max_r N_r(all)<<Q L and sum_r N_r(all)<<Q^2 L
by unit zero counting. The fixed-modulus exponent 12/5
instead of 7/3 would give the slightly weaker theta<5/18
without the recent preprint.

## 3. Summation and transfer

For 1-beta in [j/L,(j+1)/L) with beta>.8, the corresponding
nonnegative vector contribution to f is bounded coordinatewise
by O(exp(-j)) times the counts from (3) with
sigma=max(.8,1-(j+1)/L). Its squared Euclidean norm costs
at most O(exp(-2j)) times the maximum count times the total.
The support size is at most the total count. Applying the
spectral estimate of section 1 on that support, the squared
gcd norm costs
  <<_e exp(-2j) Q^((6+O(e))(j+1)/L).
The square roots are summable since 6 theta'<2. This is
why a loss depending on support SIZE rather than maximum
conductor is needed.

For .5<beta<=.8 partition into finitely many strips of
sufficiently small fixed width d with lower endpoints sigma.
One can include .5<beta<=.5+d with the trivial counts instead.
Using (4) the squared gcd norm per remaining strip is at most
  <<_e L^2 X^(-2(1-sigma-d)) Q^((107/15)(1-sigma)+O(e)).
Since (107/15)theta'<2, choose d,e small in terms of the
margin and use 1-sigma>=.2 to save a power. For beta<=.5+d
the bound is O_e(L^4 X^(-1+2d) Q^(3+e)), also saving a power.
The pole contributes at r=1 only. The formula errors have
bounded l1 after normalizing by X, hence bounded gcd norm.
This proves (2) costs O(X L^2) as required.

Finally the complementary Vaughan bound and the RH central
bound of ActualPrimeMajorArcs section 4 both fit X^(1-theta/2)
times log powers since theta<1/3. This proves (1) and the
amplitude cutoff. No comparison of two different Mellin
regularizations, or absolute lcm estimate, was used.
