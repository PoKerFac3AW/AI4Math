# Logarithmic seam for the full mixed first numerator

Paper refinement of BlueMirrorFullNumerator (BFN), under the same
ordinary RH setup. Take exactly its mixed first cell, all v together,
both global cuts of MirrorAllLater, G,U,Y dyadic, a<u, gu<=Q<gv,
guv>X. For every fixed H0>0 there exists a fixed B0 such that

                G U^3 <= X Y / L^B0                               (1)

suffices for a total O_{H0}(X/L^H0). There is no lower power
threshold on Y, nor any fixed-power slack needed in (1).
This is not a bound for GU^3>XY and is not Lean formalization.
The key new step is to put a varying divisor of g back into
the conductor ensemble. It avoids the subpower RH-local estimate
in the large-s argument. All constants below may absorb fixed
absolute dyadic enlargements.

## 1. Setup, low conductors and the threshold choices

Let K0 be a sufficiently large fixed number, to be set last before
B0. We can assume U>=X^.20: otherwise GU^3<<sqrt(XL) U^2 and
MirrorConductorSieve (MCS) already applies. Likewise Y<=L^(10 K0)
is covered by MCS on taking B0 larger than 10 K0 plus its required
exponent. We now assume Y>L^(10 K0). Use the opening in MCS
sections 1-2 for EVERY s, on BFN's smooth V partition. Keep the
notation

  g=s c,  s=b s0,  u=h z,  z=d z1,   v=f w,   ell=h b y,
  Z=U/h,  J0=X/(GV),   W0=V/f,   T1~s0 f J0/h within L^2,
  M=W0 T1 >> s0 X/(G h L^2),      W0 >> sqrt(X)/L^4.

Here y is the dual integer, Y the first numerator scale. Fix the
coprimalities and weight conventions of MCS. The outside cost,
in units X/G, apart from powers of L and harmonic m1,m2 sums, is
1/(h f b). We use a finite Heath-Brown expansion in w with truncated
Mobius slots <=X^.001 and a fixed number of slots (e.g. parameter
3000). These are fixed constants independent of K0 and B0.

Write d~D0, lambda|s0, r=lambda z1 primitive conductor of the Gauss
expansion, R=lambda Z/D0 up to dyadic constants. The squarefree
relations imply (lambda,z1)=1. For R<=L^(2A0) use MCS (6) as there.
For L^(2A0)<R<=X^.01 use MCS (8), first forming two groups each
>=X^.03. This is possible by direct selection or accumulation unless
one slot exceeds a constant times M/X^.03. In that case this slot
is free and the direct Polya--Vinogradov bound in MCS §4 gives
O(L^C tau(g f m2 h d) R^2/(s0 B)) at slot length B, averaged over
d, saving a power. Here M>>X^.49 and MCS (8) in the two-group case
costs O(L^C /sqrt(R)), as lambda<=s0. These estimates require no
restriction s<=X^kappa. The same fixed divisor averages as MCS §5
pay for the logs on taking A0 sufficiently large. For these low
conductors, Y is summed trivially.

## 2. Absorbing lambda in the ensemble

Now R>X^.01. Dyadically fix lambda~F, s0~S0 and use R=F Z/D0.
The original sum over g divided by G is performed jointly with
the conductor sum. Fix
       
      c, b, j=s0/lambda, h, f, d, m1, m2,

so g=c b j lambda, and c b j is of size G/F. For this triple
(c,b,j) the G denominator may be written up to constants as
(1/F)/(G/F). The Gauss weight is << L sqrt(R)/(S0 Z).
After the O(D0) choices of d with their average retained and
the 1/F just extracted, this is

                          << L /(S0 sqrt(R)).                      (2)

At fixed d, each r determines at most tau(r) factorizations
lambda z1. Crucially, the w restriction (w,g f m2 h d)=1 from
MCS may now be written (w,c b j f m2 h d)=1 because lambda
is part of the primitive conductor. Likewise (y,s0 d)=1 becomes
(y,j d)=1. Thus the arithmetic coefficients are common for all
factorizations and all r at fixed d. Sharp cuts and weights are
separated as below. First-side factors can depend on the entire
factorization. In absolute estimates write the first polynomial
as the sum of its absolute values over the admissible factorizations
(with coefficients of magnitude <=1 outside that polynomial).
In a fixed 2m norm, at fixed r, this costs at most tau(r) by
Minkowski. On averaging over r, any fixed power of tau(r)
costs only powers of L. No uniform maximum-divisor estimate is
used. The number of triples (c,b,j) with c b j~G/F divided by
G/F is O(L^2), or O(L^C) with any fixed divisor powers on those
variables. This is also valid for G/F of constant size.
The remaining exclusions below cost at most fixed divisor powers
in c,b,j,f,m2,h,d, paid by these averages, the d average, and the
harmonic sums, with no divisor loss depending on lambda.

Use counting measure normalized by R^2 on primitive sources
r~R with dyadically normalized Mellin integrals where necessary.
The product length estimates are now
     
     R^3/(S0^2 M Y) << L^2 GU^3/(XY),
     R^2/(S0^2 M)   << L^2 GU^2/X << L^(2-B0),                    (3)

using F<=O(S0), D0,h,S0>=1 up to constants and Y<<U.
These replace the small-s estimates in BFN.

## 3. Logarithmic moment estimates

Suppress fixed powers of L and the fixed divisor powers listed in
section 2. Polynomials below are divided by their own lengths.

(a) For Y^m<=R, the first numerator has 2m norm <<Y^(-1/2) for
fixed m, by orthogonality at each r. There are boundedly many
possible products per residue and the sum of squared multiplicities
is O_m(Y^m L^C) by the fixed divisor-square estimate. The twist and
intervals can be arbitrary at fixed factorization; the triangle
inequality over factorizations is taken only after orthogonality.

For all Y its fourth norm is <<Y^(-1/2)+R^(-1/2), with the actual
linear twist. Here is the log-accurate variant of BlueMirrorTwisted
(2). For an interval of H<=sqrt(r)/4 integers, count pairs of units
x,y with x=k y mod r for each unit k. Differences lie in a lattice
of determinant r. Two differences have determinant <r in magnitude,
so they are collinear. If the shortest nonzero difference has sup
norm in [J,2J), this line gives O(H/J) points. The number of k with
such a difference is O(J^2 tau(r)): for |v|,|u|<=2J and v nonzero
the congruence u=k v has at most (v,r) solutions; sum this using
sum_{1<=v<=2J}(v,r)<=2J tau(r). A nonzero difference must have
v nonzero. Singleton classes contribute at most H^2. Hence the
energy is O(H^2 tau(r) L); the estimate extends by a bounded split
to H<=sqrt(r). For longer intervals use the same completion as
BlueMirrorTwisted (2): dyadic distances J from the shifted center
have weight O(min(Y,r/J)/sqrt(r)), with O(1) innermost points
charged Y/sqrt(r). Up to sqrt(r) use the previous estimate and
above it split into O(J/sqrt(r)) pieces. This costs in unnormalized
fourth norm over probability measure at fixed r at most
O(L^C tau(r) (sqrt(Y)+Y/sqrt(r))). First remove the extra
coprimality on a by divisor expansion: any shorter interval in
multiples has another linear twist, and the cost tau(gu) is
bounded by tau(c b j h d) tau(r). Smooth variation is handled as
in BlueMirrorHybrid. This proves the claim after averaging in r.

(b) For an arithmetic subproduct length C, the second norm is
<<1/R+1/sqrt(C), and its 2k norm is <<1/sqrt(C) if C^k<=R^2
for fixed k. Use the ordinary primitive large sieve on its k-th
power and the divisor-square estimate. For a composite fourth norm
at any C the bound is <<1/sqrt(R)+1/sqrt(C). The Mellin twists
have unit modulus; coefficients are independent of r by §2.
Dyadic interval maxima, when needed on dual variables, incur only
logs: decompose into dyadic nodes, apply the sieve to each product
of nodes, and sum squared norms over disjoint tuples at fixed levels
as in BFN §3. The sum is dominated by the unrestricted divisor-square
estimate, not by a pointwise divisor bound.

(c) A single smooth free slot of any length B has fourth norm
<<1/sqrt(B) in its normalized hybrid integral, including polynomial
Mellin frequencies from sharp cuts. Two smooth free slots each of
length <=R with B their product have the same usable fourth norm
when the smooth interior partition of BFN §3 applies, allowing
a factor 1+|t1|+|t2| before the Fourier integration there.
For precision, the subpower Poisson truncations in those arguments
may be entirely removed. For a single slot, after any extra
coprimality divisor is extracted write H for the effective length,
T>=1 for the dyadic size of 1+|beta|. For H^2<=R^2 T use
BlueMirrorHybrid (2) on the square, with divisor-square losses.
Otherwise Poisson gives natural dual length D=RT/H, amplitude
H/sqrt(R T). On the stationary dilate |m|~D remove |m|^(-i beta)
and use the same rescaling as BlueMirrorHybrid §2: the residual
has sup plus variation O(H/sqrt(R T)), also for T=O(1) by
differentiation. On |m|<<D off that dilate use one interval for
each sign and repeated integration by parts in the defining
integral, without removing a Mellin phase. On |m|~2^i D above
the stationary dilate use the same estimate with rapid decay
O_A((2^i T)^(-A)) relative to H/sqrt(R T), by taking A+3
integrations to cover a derivative. In these off-stationary
ranges a hybrid estimate is not even needed: the ordinary fourth
norm of the unnormalized dual sum of length E is
<<sqrt(E)(1+sqrt(E/R)), and D<R sqrt(T) in this case. The
stationary range uses the hybrid fourth estimate, giving
<<sqrt(D) since D^2<=R^2 T. Empty ranges are omitted and a
nonempty doubled range has upper length at least one. Restoring
the amplitude gives <<sqrt(H) before division by B, as required.

For the pair use these same intervals, with the ordinary sieve
only, exactly as in BFN §3. Either H1 H2<=R and (b) applies,
or D1 D2/R<=T1' T2', where Ti'=1+|beta_i|. The unnormalized
joint fourth norm is therefore
<<sqrt(H1 H2)(1+sqrt(T1' T2')), including the summable off-
stationary tails. This is paid by the two Fourier envelopes
of BFN §3 on polynomial ranges. All extra divisor costs from
the smooth slots are as in §2. Thus the preceding bounds contain
only fixed log and averaged divisor losses.

## 4. Packing with the shifted threshold

Set Y'=min(Y,R) and D*=L^K0 R/(S0^2 Y'). The first target is a
product B>=D* with usable fourth norm <<1/sqrt(B). Indeed by
Holder 4,4,2 on the first numerator, B and the rest C, restoring
R^2 and (2), the cost is

    << sqrt(R/(S0^2 Y' B)) + sqrt(R^3/(S0^2 Y' M)).                (4)

This saves L^(K0/2) before fixed log powers by (3) if B0>5K0+10.
An empty B suffices when D*<=1. A single slot of length >=D*
is usable: up to R by (b), above R it is free by R>X^.01 and
uses (c). The smooth dyadic implementation is exactly that of
BlueMirrorHybrid §4 including interval cuts on the product.
If Y>=sqrt(R), accumulate slots to first reach D*. The product
exists by (3), and is at most (D*)^2<=R L^(2K0) unless already
done. For B>R use (b), paying <<1/sqrt(R) instead of 1/sqrt(B);
the first term of (4) becomes 1/(S0 sqrt(Y')), and only the
second term needs the extra L^K0, covered by (3).

Assume Y<sqrt(R). For P<=L^(2K0), the y slot has length
>>S0 Z f/(P L^2)>>R/L^(2K0+2) hence suffices since Y>L^(10K0).
Otherwise q'>Q and guv>X are automatic, and we can use BFN's
smooth v partitions and original positive-part logarithm without
a sharp interior cut. Any two free slots of product >=D* now
suffice by (c). The smooth mixed taper depends only on log(w y)
and fixed c,d-independent parameters (specifically c h b w y
is its integer argument), while the second logarithm can vary
with lambda; its Fourier majorant is uniform, so its coefficients
are absorbed on the factorization side before taking moments.
At fixed Mellin variables all arithmetic polynomials remain common.

Write t=log_R Y, eta=K0 log_R L=o(1), z*=log_R D*<=1-t+eta<1.
Take a subset of maximal exponent sum <=1+4 eta among the slot
exponents v_i. A composite B above R up to R L^(4K0) costs at
most L^(2K0) on the second term of (4), and the first term is
still 1/(S0 sqrt(Y')). Unless already done this sum is <z*, so every
unused exponent exceeds t+3 eta, and their sum exceeds 2 by (3),
since M/D* >> R^2 L^(B0-K0-2). All are <z*. At most one
exceeds .5, since two such are free and suffice by (c).
When t>=.11 every unused exponent is free (the truncated
slots have exponent <=.1). Thus every two then sum to <z*.
If t>=1/3 this is impossible, since 2(t+3 eta)>1-t+eta.

Discard any one exponent >.5. The rest still sum to more than
1. Sort them decreasingly and take the shortest prefix reaching
z*, of size n. Necessarily n>=3 since two at most .5 would
otherwise suffice by (b). For t>.25 we have n=3 since
3(t+3 eta)>1-t+eta.

For t>=.11 set m=floor(1/t); otherwise use m=9. Put
k_i=min(floor(2/v_i),C0), where C0 is a fixed integer greater
than 1000 times the number of slots. Then

                1/m + sum_{i<=n} 1/k_i <=1.

Indeed the cap costs at most .001 and does not occur when
t>=.11. For n=3,m>=4 use k_i>=4. For m=3 the second and
third exponents are <(.75+eta)/2<.4 by the free-pair condition,
so 1/3+1/4+2/5 suffices. For n>=4, m>=4, the uncapped sum is
<= (5/8) sum v_i <= (5/6)(1-t+eta) by minimality and decreasing
order. For t>=.11 this is <.75; for t<.11 add .001 and 1/9.
No assertion that tiny unused slots are free is necessary.

Finally use the 2m norm in (a), the selected 2k_i norms in (b),
and the remaining second norm in (b). This gives (4) with B the
selected product. All moment orders and divisor exponents are
fixed independently of K0 and B0; choose K0 large enough to pay
for fixed logarithms, dyadic counts and the requested H0, then
B0 large enough also for the initial MCS reductions. This proves
the stated logarithmic seam. It applies only to the sum over all
v, not to arbitrary interior v selections.

