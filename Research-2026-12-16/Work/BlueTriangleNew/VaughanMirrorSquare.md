# A genuine large–large mirror square beyond lcm X

Paper result under ordinary RH, in the exact continuous normalization of
BlueMirrorAssembly. Uses Pascadi's 2026 preprint, not Lean. The same
mechanism gives a slightly narrower version by Bettin–Chandee alone.
No assumption on the distribution of zeros or other L-functions.

Use a bounded-overlap smooth dyadic partition of the middle support
in T ~ X alpha, with the usual scale-invariant derivative bounds.
Let L=ceil(log(2X)), Q=sqrt(X L), theta0=207/389. For each shell put
                B=B(T)=T^(theta0-eta),
where 0<eta<theta0-1/2 is fixed. From the large–large sum in (1)
of BlueMirrorAssembly remove, on each shell, the entire square
              Q<q,q'<=B,     q!=q',     lcm(q,q')>X.              (1)
The sum of the moduli of the resulting shell integrals is O_eta(X L^2).
Here the absolute value is OUTSIDE the denominator sums, NOT inside.
The identical assertion holds with the lcm cut >X L^.05 from
BlueMirrorTransition. For example T~X^.99 and q,q'~X^.52 with
gcd(q,q')<=X^.01 are inside (1) for eta=.002. The result removes
the full indicated square at once, not arbitrarily selected subregions
inside it. In particular no symmetry or size restriction on the gcd
is imposed; this includes the comparable small-gcd first cells.

## 1. A full simultaneous energy estimate

Assume B>Q (otherwise nothing is needed), so T>X^.93 and
H=X/T<X^.07. Write a(n)=chi(n)exp(-n/X), exactly the taper of
BlueMirrorAssembly. The physical Ramanujan sum of interest is
  C(n)=sum_{Q<q<=B} b_q c_q(n)=sum_{d|n,d<=B} A_d,
  A_d=d sum_{Q<q<=B,d|q} mu(q/d)b_q.
Here c_q(n) is the usual Ramanujan sum; the b_q are exactly those
of FixedRationalClusters. In particular
  sum_{v|d} A_d/d = b_v 1_{Q<v<=B},                              (2)
where the sum is over d multiples of v. This uses
sum_{v|d|q} mu(q/d)=1_{q=v}. Both |A_d| and |C(n)| for
1<=|n|<=X^O(1) are X^o(1) by the divisor bound and |b_q|<<1/phi(q).

We prove
   int phi(m/T) |sum_n a(n) C(n) e(-mn/X)|^2 dm/T << X L,          (3)
for a fixed smooth nonnegative phi supported away from zero majorizing
the shell. The cutoff theta in the Zq may be dropped by the uniform
kernel tail of BlueMirrorAssembly. Thus (3) bounds the modulus of
the original signed full-square integral on that shell: the multiplier
has size O(X/T), d alpha=dm/X and |P^2|=|P|^2. No positive bound
for an arbitrary lcm submatrix is inferred this way.

Let W be the negative-sign Fourier transform of phi. Expanding (3)
gives W((n-n')/H). Replace a(n)a(n') by a(n)^2 at cost
O(X^o(1) H^2) using |Delta a|<<L^2/X and Schwartz decay. To justify
the smooth transform in what follows, extend the samples a(n)^2 to
a smooth F(n/X) supported inside (0,3) with
 |F^(j)|<<_j L^O(j+1) and |F(n/X)-a(n)^2|<<L^2/X.
To obtain the derivative bounds, start by distributing
discrete differences: the j-th difference of a is O_j((L^3/X)^j)
by placing one difference on each of j distinct uniform boxes in
the ramp and using its l1 difference norm 2/length, with the ordinary
product rule for the exponential and square. For explicit interpolation use a linear combination of translates
of the cardinal B-spline of degree J0 on the grid 1/X, with sample
values as coefficients, then convolve with a fixed smooth probability
bump of width 1/X. The derivative of order j<=J0 is then the blend of
j-th differences with bounded overlap after multiplication by X^j,
and the approximation is O_{J0}(L^2/X). Here J0 is sufficiently large;
only finitely many derivatives (depending on eta) are needed.
The resulting additional error is O(X^o(1) H). Both variables may
now be summed over all integers by the divisor expansion, even at
zero (use the finite divisor cutoff); far tails are negligible.

For d=g i,e=g j, (i,j)=1, Poisson in n/d on the class
              n/d = l inv(i) mod j,       n-n'=g l
gives the main expression
 X sum_{d,e} A_d conjugate(A_e)/[d,e]
   sum_{l,D in Z} W(g l/H) Fhat(X D/[d,e]) e_j(l D inv(i)).        (4)
Here [d,e]=g i j, e_j(x)=exp(2 pi i x/j) and Fhat has negative sign.
The harmless j=1 exponential is 1.

## 2. The two axes: the cutoff does not cost another logarithm

Take all D=0, including l=0. The function
 h(g)=sum_l W(g l/H)=(H/g) sum_k phi(k H/g)
is uniformly bounded by compact support away from zero. Hence the
Dirichlet coefficients J(v) of g h(g)=sum_{v|g}J(v) satisfy
|J(v)|<<sigma_1(v). Inserting (2), these terms cost
  << X sum_{Q<v<=B} sigma_1(v)|b_v|^2 << X L.                      (5)
Indeed sigma_1(v)/phi(v)^2 <= v^(-1) prod_{p|v}(1-1/p)^(-3);
expand the product by squarefree divisors to obtain O(L).

For l=0 and D!=0 it is NOT legitimate to bound the off-zero Fourier
sum absolutely by B^2 and absorb it. Instead, uniformly for r<=X^3
and any subinterval I of [A,2A], we have under RH
                   |sum_{i in I} A_(r i)| << X^o(1) sqrt(A).      (6)
To see this set q=r i m. The expanded weight is
 mu(m) mu(r i m)/m times
    sum_{n<=3X/(r i m),(n,r i m)=1} mu(n)/n log(3X/(r i m n)).
Fix m,n. Apart from constants and a monotone logarithm it leaves
mu(i) with (i,r m n)=1 on an interval. The RH Mertens bound
M(x)<<_eps x^(.5+eps) holds with this coprimality at subpower
cost by convolving with integers supported on primes dividing r m n:
prod_{p|r m n}(1-p^(-1/2))^(-1)=X^o(1) (split off finitely many
primes and use p^eps for the rest). Partial summation and the two
harmonic sums prove (6). No RH input for progressions is used.

Fix g and dyadic i~A,j~B1. Write M0=max(A,B1). In (4) truncate
|D|<=X^s g A B1/X for arbitrarily small fixed s>0, with arbitrary
fixed power saving by taking sufficiently many derivatives. Separate
the weight (A B1)/(ij) Fhat(X D/(g i j)) in i/A,j/B1; its scaled
derivatives have only log costs by integration by parts. Two Abel
summations and inversion of (i,j)=1 now bound the double sum after
removing X/(g A B1) by
 X^o(1) sum_{r<=2 min(A,B1)} sqrt(A/r) sqrt(B1/r)
                 << X^o(1) sqrt(A B1).
Indeed apply (6) with g r on the multiples of r. Summing D therefore
costs O(X^(s+o(1)) sqrt(A B1)) for this block, zero if the cutoff
is below 1. Since sqrt(A B1)<=B/g, summing also over g and the
dyadic blocks is O(X^(s+o(1)) B), a power saving.

## 3. Off both axes and return to the signed square

Now l D!=0. Take |l|<=X^s H/g and the same D cutoff as above.
The coefficient of each positive |l D|<=Z=X^(2s) A B1/T after
smooth separation is X^o(1) by the divisor bound. More explicitly
Fourier-expand the last scaled smooth weight of section 2 with a
fixed compact extension. For each harmonic pair the coefficients
may still depend on D, but have an absolutely summable majorant
in the harmonics, uniform in D up to log powers; the oscillation
e_j(l D inv(i)) is not expanded. We apply Corollary 4.10 of
A. Pascadi, https://arxiv.org/pdf/2611.34917 p.45, with multiplier
+1 or -1, lengths O(M0), O(Z), and the three l2 norms bounded in
product by X^o(1) sqrt(A B1 Z). This is exactly the case treated
in VaughanPascadiEnergy. For clarity the four costs after restoring
the prefactor are bounded by X^(1+o(1))/g times
           (A B1)^(-1/2) M0^(1-a) Z^(1-b),
  (a,b)=(1/12,1/3),(25/286,79/286),(3/28,79/700),(1,-1/2).
Since 1/2-b>0, each is at most
     X^(3s) B^(2-a-2b) T^(b-1)
before the prefactor. The minimal threshold (1-b)/(2-a-2b)
is 207/389. Thus s sufficiently small depending on eta gives a
power saving after all g and dyadic sums. This proves (3).
Using instead the Bettin–Chandee estimate from VaughanPhysicalBeyond
section 3 gives the same conclusion for theta0=17/33.

Sum over shells to get O(X L^2). The omitted equal-q diagonal costs
O(X L^2) by the individual-q estimate of BlueMirrorAssembly since
we may use the positive kernel majorant and bounded overlap. To
remove distinct q,q' with lcm<=X (or <=X L^.05), use BlueMirrorG,
BlueMirrorAssembly and BlueMirrorTransition. Here are details on
the compatibility with shell-dependent cuts. In the absolute boxes,
first take absolute values and drop the new upper bounds, summing
the smooth shell partition by bounded overlap before the old absolute
estimate. In the boxes with arbitrary log savings, fix a shell.
The new upper bounds q,q'<=B are separate interval restrictions in
the denominators, hence intervals also in the variable of partial
summation in those proofs. The scaled derivatives of the new shell
mask are bounded as required in the old W estimate. The O(L) extra
shell count is absorbed by increasing the prescribed log saving.
Consequently the subtracted terms fit the same budget, proving (1).

This estimate does not control the cross term with a still larger
denominator, or the region where T^(207/389-eta)<=Q.

## 4. Power accuracy of the Hermitian calculation

The D=0 calculation actually gives an asymptotic. For g>=H
rapid decay gives h(g)=W(0)+O(H/g), and the same formula holds
for g<H by boundedness. Therefore
      J(v)=W(0) phi_Euler(v)+O(H tau(v)).
The error in (5) is O(X^(1+o(1)) H/Q), a power saving. With two
possibly different denominator intervals I_1,I_2 in (Q,B], use
their respective A coefficients in (4); every estimate was
uniform on such intervals. This proves
 int phi(m/T) P_{I_1}(m/X) conjugate(P_{I_2}(m/X)) dm/T
    = W(0) [sum_n a(n)^2] sum_{q in I_1 intersect I_2}
                 phi_Euler(q) |b_q|^2  + O_eta(X^(1-c_eta))
for some c_eta>0, where P_I is the corresponding Ramanujan sum
in (3). Replacing X Fhat(0) by the displayed discrete sum costs
only log powers by bounded variation and the interpolation error.
In particular different disjoint intervals have a power saving
in the Hermitian form. The reflected form with e(m) and no
conjugate is bounded via its energy in (3), not asserted to have
this same asymptotic or power saving.
