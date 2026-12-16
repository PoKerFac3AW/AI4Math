# Full first-numerator factor in the mixed conductor condition

Paper result under ordinary RH for the continuous mixed mirror.
This supplements BlueMirrorHybrid and uses its notation throughout.
Fix 0<epsilon<1/20. At the first side take complete dyadic bins
g~G,u~U,a~Y, q=gu<=Q, a<u, such that

             Y>=X^epsilon,     G U^3 <= Y X^(1-epsilon).         (1)

Sum over ALL v with q'=gv>Q, D=guv>X, keeping the original
coprimality, amplitudes, and the two global cuts of MirrorAllLater.
The total over these bins is O_{epsilon,H0}(X/L^H0) for any fixed
H0. **There is no Y>=sqrt(U) or Y>=P requirement.** The use of
ALL v matters: independent sharp interior cuts on v are not
asserted here. The result is a sufficient sector, not a proof at
G U^3>=X Y or a proof of the whole triangle.

## 1. Sharp edges and remaining setup

Use a fixed smooth dyadic partition of unity in v (so v~V here
allows a fixed enlargement on either side). This does not change
the theorem's sharp physical cuts. Repeat sections 1 and 3 of
BlueMirrorHybrid unchanged: the large-s additive argument and
the small-conductor argument do not require Y>=sqrt(U), only
the two product bounds there and GU^3<=XY X^(-epsilon).
The same is true of the setup of section 4 and its twist estimate.
Here U>=Y/2; if necessary decrease epsilon by a fixed factor to
dispose of absolute constants. Put kappa=epsilon/100. It remains
to treat s<X^kappa, R>X^(4 kappa). In particular

 R << s0 Z <= X^kappa U,  R<=X,    M=W0 T1,
 M Y >> s0 Z^3 h^2 X^epsilon/L^2,   M>>s0 Z^2 X^epsilon/L^2,
 M Y >= R^3 X^(90 kappa)                                        (2)

for all sufficiently large X, decreasing constants in the last
exponent if epsilon was reduced. These are raw product lengths;
in particular no length of the y variable has been suppressed.
Use lower-case y for the integer in the opening, not the first
numerator.

When P=GUV/X<=X^kappa, the y slot already has length
 T1 >> s0 Z f/(P L^2) >> R/(X^kappa L^2).
Thus T1>=X^kappa max(1,R/Y), so the single free-factor case
of BlueMirrorHybrid section 4 applies, including all sharp cuts.
This case has no dependence on Y>=sqrt(U). In the remaining
case P>X^kappa the inequalities D>X and q'>Q are automatic:
GV=P X/U >> P sqrt(X/L). Also v>u. The upper support q'<=3X
is exactly enforced by log_+(3X/(g f w m2)). No sharp cut in w
or y is now needed. Use a smooth dyadic partition in y and smooth
dyadic partitions in every free w slot of the finite convolution
identity. The V partition is taken BEFORE truncating f on each
box. The truncation f<<P L^3 can always be made with a fixed
enlarged constant for that box, as in MirrorConductorSieve.

## 2. Which fourth moments are immediately sufficient

Put t0=log(Y)/log(R). When t0>=1/2, the former proof in
BlueMirrorHybrid section 4 works verbatim: the only use of
Y>=sqrt(U) there was H^2<<R X^(3 kappa) for
H=X^kappa max(1,R/Y), now immediate. Thus assume
 epsilon<=t0<1/2. For each slot of the convolution, including
y, write v_i=log(length)/log(R), taking lengths at least 1
and absorbing fixed multiplicative constants. Their sum is
log(M)/log(R)+o(1). The number of slots is bounded in terms of
epsilon only. Let tau=kappa.

If a subproduct B has exponent in
          [1-t0+tau, 1+4 tau],                                  (3)
use the composite fourth-moment case of BlueMirrorHybrid:
the direct fourth norm after division by B is
X^o(1) max(1,sqrt(R/B)). In (5) there, the term without R/sqrt(C)
saves by B>=R^(1+tau)/Y and Y>=X^epsilon. The term with R/sqrt(C)
loses at most R^(2 tau) compared to the square-root norm and is
covered by (2). Here and below a gain R^(-tau/2) is a fixed
power of X since R>X^(4 kappa). If any SINGLE slot has exponent
>=1-t0+tau, it is free (the truncated slots are <=X^(kappa/2))
and its individual hybrid fourth norm gives the same conclusion,
even above the upper end in (3). For this single-slot application
one can use H'=R^tau max(1,R/Y) as the lower threshold on B
in the free-slot calculation; the actual gain is R^(-tau/2).

## 3. The dual fourth norm for two smooth free slots

Suppose two free slots have lengths B1,B2<=R and B=B1 B2>R.
They too provide the normalized fourth norm X^o(1) sqrt(R/B),
after the smooth weight integrations. Here are details allowing
the two slots to have different Mellin twists and common
coprimality exclusions. Use section 3 of MirrorConductorSieve,
but on the smooth V partition do NOT first take an interval
maximum in w or y. The remaining mixed weight (including
the t translation) is a function of log(w y), and the second
positive-part logarithm is a function of log w. On the enlarged
compact log rectangles insert smooth envelopes; their Fourier
transforms are bounded by
          O(L^C)/(1+|t1|)^2,     O(L^C)/(1+|t2|)^2,
respectively. This follows by two integrations by parts in the
bounded-variation sense, using MirrorBeyondTaper on the product
range and the single corner of the logarithm. Envelope cutoffs
in w or y can also be included in the corresponding functions
or integrated separately with rapid decay. Thus each free slot
has twist beta_i=t1 or t1+t2. One may truncate all Fourier
integrals beyond a sufficiently large fixed power of X with
negligible error by absolute bounds. All factors not in the pair
are handled by the ordinary second moment at each fixed twist.

For each primitive source modulo r~R expand the additional
coprimality exclusions on each slot by divisors l_i. This costs
X^o(1) terms; lengths become H_i=B_i/l_i. If H1 H2<=R,
use the ordinary large sieve on the square of the product,
giving fourth norm O(X^o(1) sqrt(R H1 H2)) BEFORE dividing
by the original B. Otherwise Poisson-sum both smooth slots as
in BlueMirrorHybrid section 2. With T_i=1+|beta_i|,
each dual sum has length at most
             N_i = X^nu R T_i/H_i
and amplitude bounded, up to X^O(nu), by H_i/sqrt(R T_i).
Here nu>0 is arbitrarily small. To see that the amplitude can
be removed, for T_i>X^nu use the stationary rescaling in that
section and extract the pure factor |m|^(-i beta_i); the
remaining smooth function of m/N_i on the actual stationary
dilate has sup plus total variation of the indicated order.
For T_i<=X^nu truncate by integration by parts and use the
trivial differentiated integral: integrating its derivative
over the indicated dual range loses O(X^(2 nu)), harmless.
All other tails are negligible. Thus Abel summation leaves
interval maxima of two dual polynomials with constant-modulus
twisted coefficients independent of r. Both dual characters have
the same orientation. The ordinary large sieve applied to the
square of their product gives fourth norm
     << X^o(1) sqrt(N1 N2) max(sqrt(R),sqrt(N1 N2)).
The two interval maxima cost only subpowers, by a dyadic tree
in each variable: products of nodes at fixed levels count disjoint
pairs, and the squared coefficient norms after squaring the
products sum to at most X^o(1) (N1 N2)^2 by divisor counting.
After restoring both amplitudes this costs at most
 X^O(nu)+o(1) times sqrt(R H1 H2) * (1+sqrt(T1' T2')),
where T1',T2' denote these two twist sizes, NOT the bin length
of y. Indeed H1 H2>R, so N1 N2/R<=X^(2 nu) T1' T2'.
The extra factor is <=C(1+|t1|+|t2|); it costs only logarithms
against the two preceding Fourier envelopes on polynomial ranges.
Taking nu sufficiently small proves the asserted usable norm.
Consequently if any two free-slot exponents sum to at least
1-t0+tau, the portion above 1+4 tau is also covered. This is the
only place that needs smooth interior v partitions.

## 4. Packing the remaining short slots

Assume none of the preceding choices is possible. Select a subset
of maximal exponent sum <=1+4 tau; by (3) its sum is <1-t0+tau.
All unused slots have exponent >t0+3 tau, hence are free, and
their total exceeds 2 by (2) for large X. Each is less than
1-t0+tau, and every two sum to less than 1-t0+tau by section 3.
For t0>=1/3 this is impossible. For t0<1/3 discard the at most
one unused exponent larger than 1/2. The rest still sum to more
than 1. Sort them in decreasing order v1>=v2>=...; take the
shortest prefix of j terms for which
              v1+...+vj >=1-t0+tau.
Thus j>=3. Put m=floor(1/t0), k_i=floor(2/v_i). Then
                 1/m + sum_{i<=j} 1/k_i <=1.                    (4)
For clarity, if j=3 and m>=4 this follows from k_i>=4.
If m=3 then t0>1/4 and j<=3 since each v_i>t0+3 tau.
Here v2,v3<.375+tau/2<.4, so the sum on the left is at most
1/3+1/4+2/5<1. Finally if j>=4, m>=4 and
 1/k_i <= (5/8) v_i  (since k_i>=4 and v_i>2/(k_i+1)).
Minimality of the prefix gives
 sum 1/k_i <= (5/8)(1+1/(j-1))(1-t0+tau)
             <=(5/6)(1-t0+tau).
For t0>=.11 this is <.75; for t0<.11 one has m>=9,
so (4) holds in both cases.

Use the normalized fourth-moment argument now with Holder
exponents 2m on a, 2k_i on the selected slots, and 2 on
the residual product C (including the earlier maximal subset
and any discarded factor). Inequality (4) is exactly the
condition that the reciprocal exponents sum to at most one.
At fixed primitive modulus r the normalized 2m norm of the
a sum divided by Y is O(X^o(1)/sqrt(Y)): Y^m<=R, so after
orthogonality of all characters, products congruent modulo r
have O_m(1) possible integer values per residue in this range,
and each has X^o(1) factorizations. The additive twist and the
coprimality tests only reduce the absolute majorant. For slot i
of length B_i, the ordinary large sieve on its k_i-th power gives
the corresponding normalized bound X^o(1)/sqrt(B_i), since
B_i^k_i<=R^2. Explicitly, use the measure R^(-2) times counting
measure on all primitive sources r~R; it has bounded total mass.
All these estimates hold for each Mellin twist; the remaining
sharp cuts, if any, may use the previous Fourier majorants.
The normalized second norm for C is O(X^o(1)(1/R+1/sqrt(C))).
These are fixed moments as epsilon is fixed. Restore the factor
R^2 and the summed Gauss bound 1/sqrt(R) of BlueMirrorHybrid.
Writing B=prod B_i gives total cost at most
       X^o(1) [ sqrt(R/(Y B)) + sqrt(R^3/(Y M)) ].
Both terms save a fixed power by the prefix threshold and (2).
The remaining divisor and harmonic summations are exactly those
of BlueMirrorHybrid. This proves (1), with the low-conductor
range responsible for stating a logarithmic rather than a uniform
power saving.
