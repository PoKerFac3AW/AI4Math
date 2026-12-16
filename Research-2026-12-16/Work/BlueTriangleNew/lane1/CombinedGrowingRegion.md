# Joint use of MellinJointMixed and SecondConvolution without overlaps
Paper corollary under RH. Use H, lambda, Y and M from MellinJointMixed.md.
Set delta=1/4, V=N^{3/4}, alpha=1/3. Thus j<N^{1/4}, d<=j^{1/3}
imply jd<N^{1/3}<=sqrt(N)/lambda^4 for all sufficiently large N.

## 1. The small-gcd terms for the two continuous weights
For ell=1,2, write E_ell and w_ell as in MellinJointMixed and put
  A_ell(B)=sum_{n j=B,n<=V,(n,ell)=1} mu(n) phi(n)/n E_ell(N/n;ell B).
We have, for every eps>0,
  sum_{2h<i<=N}|H_h A_ell(i)|^2 <<_eps h V N^eps.           (1)
Here are the precise modifications to ReducedCofactor.md. For Re z>1
the Dirichlet series is zeta(z) times
  sum_{n<=V,(n,ell)=1} mu(n)phi(n)/n n^{-z}
     [sum_{(a,ell n)=1} mu(a)^2 chi_z(a) w_ell(an/N)/a
        - I_ell rho_z(ell n)],
with chi_z(a)=prod_{p|a}(1-p^{-z}) and
rho_z(k)=rho(k) prod_{p not dividing k}(1-p^{-z}/(p+1)).
There is no restriction on j even for ell=2. In the variable w
of ReducedCofactor use R_{ell n}(w,z) instead of R_n(w,z).
Its pole at zero has residue rho_z(ell n). In the joint n,a product
(4) of that note all primes p not dividing ell are unchanged; at p|ell
both n and a are excluded, so the local factor in the remainder
after extracting zeta(1+w)/zeta(x) is simply
  (1-p^{-1-w})/(1-p^{-x}),
uniformly bounded on the specified lines. This entails no division
by a possible zero of a small-prime factor.

The centered partial sums with 1/a weight are needed for
N/3<an<=m, floor(N/3)<=m<=N. The same two Perron integrals apply:
use floor(N/3)+1/2 in place of floor(N/2)+1/2; the endpoints are
still comparable to N, the log spacing is unchanged and the density
main term is rho_z(ell n) times the log ratio. For continuous real
endpoints undo the half-integer rounding with error O(1/N) in that
ratio. Partial summation against w_ell on [1/3,1] costs bounded
variation and gives the integral I_ell in the main term, exactly.
Thus (3) of ReducedCofactor holds unchanged; its Mellin difference
argument gives (1). In particular both A_ell have clipped norm
O(sqrt(Nh)) by taking eps<1/4. Their pairings need not be charged
a second time.

## 2. Exact bookkeeping
In the notation of MellinJointMixed let
  L_ell = D_ell + A_ell + W_ell + R_ell,
where R_ell is (D) there with ALL pairs in (A) for our alpha,delta.
In SecondConvolution.md let S and T denote its R2 and W2 respectively:
these names here denote the **second convolution of ell=1 only**,
not the first convolution of ell=2. They are inside d>j^{6/5},
hence outside d<=j^{1/3}. They use precisely w_1, g_a and g'_j,
and only n=dv>V. W_1 is the first drift before d is selected, while
T is the later drift on the indicated d range of the centered branch.
There is no overlap. Put
  L_total = L_1 - L_2/2 + S + T.
The optional stronger of several simultaneous first-branch choices
has been used, not a sum of those choices.

Indeed f(B)=Lambda(B)-1 agrees on queried inputs with
  -1 + sum_q (1-chi(q/N)) b_q c_q(B) + P_1(B)-P_2(B)/2.
Each P_ell is D_ell plus A_ell plus the n>V discrepancy. Apply the
first logarithmic identity only to the latter, giving W_ell plus
its centered d sum. Delete its first branch R_ell. For the ell=1
remainder only, on j>=lambda^{300} and d>j^{6/5} apply the second
identity, deleting T and S there. Concretely the leftover sequence is
the constant -1, the complementary polynomial, the ell=2 centered
terms with d>j^{1/3} times -1/2, and the following ell=1 terms:
* the first centered terms with d>j^{1/3} outside the second-identity domain;
* within that domain the second centered terms where e>j^{1/10}
  or t<=j^{6/5} or v<=j^{6/5}, counted as a single union.
This list uses every original d, n, and coprimality condition once.
The constant contributes zero in the queried Haar windows.

By (1) and the two cited notes the clipped Haar norm of L_total is
O(sqrt(Nh)). With the actual prime variance bound for f, the exact
difference
  C_Y(f,f;M)-C_Y(f-L_total,f-L_total;M)
   =C_Y(L_total,f;M)+C_Y(f,L_total;M)-C_Y(L_total,L_total;M)
is O(N h lambda). This is uniform for the three shifts and all common
Y and costs O(N lambda^2) after all normalized dyadic layers. The
remaining square is not bounded by this argument.
