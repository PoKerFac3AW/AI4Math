# Signed folding theorem for the regularized g=1 mirror

Paper proof under RH, in the normalization of BlueMirrorRegulator.
Let L=ceil(log(2X)), X a large integer. Take B,C sufficiently large
fixed constants as in that file and BlueCoprimeRegulator and set
H=exp(C L^(2/3)(log L)^(1/3)). Define
  S_uv(Y) = sum_{a,b>=1, ua+vb<=Y} (Lambda(a)-1)(Lambda(b)-1).
Write G1 for the g=1 term of the regularized middle integral,
including 2 exp(1) Re, with the global choices in section 1 below.
Then, with real, X-independent coefficients c(u,v),
 G1 = sum_{d<H} mu(d) sum_{u,v<=L^100} c(u,v) S_uv(floor(X/d))
           + O(X L^2).                                            (1)
In particular the argument of S has a genuine sharp cutoff. The
floor is not a new averaged or smoothed cutoff. No assertion that
the right side of (1) is O(X L^2) is made. In particular c(1,1)
equals 1/zeta(2), not zero. The gain in this note is that ALL
noncentral folds are within budget together, by antisymmetry;
bounding their original weights separately would exceed the budget.

## 1. Global choices

In BlueMirrorAssembly and BlueMirrorRegulator start with lower physical
ramp Y0=floor(X/L^6), upper physical ramp unchanged; w zero below
L^B/X and above 1/L, one on [2L^B/X,1/(2L)], using smooth transitions
with the stated symbol bounds. The lower and upper transitions may
be chosen independently with uniformly bounded total variation.
Replace L^3/X in the definition of K0 by L^7/X, and the support
bounds L^3 there by L^7. These choices apply globally, not to a
single part of an already fixed g expansion. Indeed the short boxes
have length comparable to X/L^7, hence give the same O(X^-60)
decay at a sufficiently large constant times L^7/X. All fixed-order
bounds in the ratio operator proofs are still fixed powers of L
independent of B,C when B>20; just increase B,C in the Suzuki
estimates. In the initial removal of the physical end use
sqrt(X Y0)L^3=O(X). The low-frequency cost stays O_B(X(log L)^3)
by the RH dyadic estimate of BlueMirrorAssembly; the discarded high
band needs only h<<L there. These changes do not alter the original
sharp triangle by more than its allowed error.

## 2. Separating a genuine common dilation

Use the variables s,w and the analytic regularizers z,r of
BlueMirrorRegulator. Put a=p^(s-1-z), b=p^(w-1-r),
D=(p^(-1-z)-a)/(1-a), D'=(p^(-1-r)-b)/(1-b). Factor
 prod_p (1-DD') = zeta(2-s-w+z+r)^(-1) C(s,w;z,r),
 C = prod_p (1-DD')/(1-ab)
   = sum_{u,v>=1} c_{z,r}(u,v) u^(s-1) v^(w-1).
Take c=c_{0,0}. Thus c(1,1)=prod_p(1-p^-2). For z,r on the
Cauchy disks of radii 1/(8L), there is a uniform bound
 sum |c_{z,r}(u,v)| (uv)^(-.4)
       [max(u/v,v/u)]^.1 << 1,                                    (2)
and also
 sum |c_{z,r}(u,v)| (uv)^(-.5)
       [max(u/v,v/u)]^.46 << 1.                                   (3)
To see this use the two separate multiplicative weights corresponding
to the two directions of the ratio. In the local absolute coefficient
norms |a|,|b| then have majorants p^(-alpha+1/(8L)),
p^(-beta+1/(8L)) with (alpha,beta)=(.3,.5),(.04,.96) or swaps.
Since D=-a+O(p^(-1+1/(8L))+|a|^2) in this norm and similarly
for D', the terms remaining after subtraction of ab have exponents
at least min(2,1+alpha,1+beta,2alpha+beta,alpha+2beta)-O(1/L)>1.
Geometric denominators are bounded uniformly. This proves both
estimates. The first mixed or individual derivatives at zero obey
the same estimates at extra cost L^2 or L by Cauchy.

The reciprocal zeta factor gives a single common d with coefficient
mu(d)d^(s+w-2-z-r). Discard d>=H at cost O(X L^-10) after the mixed
derivative: use BlueCoprimeRegulator section 2, (2) there, now with
l=1 and no extra coprimality constraint. Indeed (2) above separates
the other factors with bounded coefficient norm at the displaced
lines; the u,v characters cost nothing in BlueMirrorRegulator
section 5. The implied log costs including the wider K0 are fixed.
This application of the Mobius cancellation is before returning
to the original physical sequence.

For each surviving d expand C. Mellin inversion against chi_FE(s)
times m^(s-1) gives k_m e(-m alpha)+k_{-m} e(m alpha), with
k_m as in BlueMirrorRegulator. Indeed chi_FE(s) is the Mellin
transform of 2cos(2 pi x) at 1-s in its conditional strip,
and the test function K0(alpha-x) is smooth and supported on a
compact subinterval of x>0. With R_z(s,0) the same formula sums
over m n with weight Lambda(n): shift to Re s<0 first and use
the absolutely convergent logarithmic derivative series. At s=0
the zero of chi_FE cancels the potential simple pole. There is
no other pole crossed under RH. For this step one may alternatively
apply the single cosine identity on the original line to each
individual n after shifting that individual integral back. The
return is justified by the rapid decay in n of the test transform.

Thus an undifferentiated input with m=du is simply the single
frequency pair at m; a differentiated input is the tapered Lambda
field on multiples of m. The first is negligible for du below Y0.
Here are details to discard large u,v and to justify all tails.
For m<=2X each input on the entire band in L2(d alpha/alpha)
has norm O(sqrt(X/m)L^2). The single frequency case is immediate.
Replace k_n by its physical counterpart using the uniform O(X^-60)
error to X^3 and rapid decay thereafter. If m alpha>=1/4 split
into periods of length 1/m and use Parseval with sum of harmonic
weights O(L). For m alpha<1/4 put Y=X/m, beta=m alpha; the taper
on the new variable j is chi(mj)exp(-j/Y), with two ramps at Y
and Y/L^6 and the corresponding rescaled Lipschitz bounds. Thus
the centered part costs O(Y L^3) in squared norm by (2) and the
dyadic argument of BlueMirrorAssembly, and the constant part is
negligible. Indeed Y beta>=L^B and the two sampled ramps have
j0=floor(L/4) differences of L1 norm at most
 C Y (C L^7/Y)^j0 :
write Delta_m as Delta_1 times a sum of m translations, use one
short box per difference, including the exponential by the product
rule, and count O(Y) points. The support of the sampled sequence
is extended by zero. Dividing by |1-e(beta)|^j0 proves arbitrary
power decay. For m>2X the same norm bound is immediate from
the error to X^3 (all physical coefficients vanish) and the rapid
decay |k_n|<<_j L^7 (X/|n|)^j with, say, j=50 beyond X^3.

For derivatives hitting d or C use log d<=L and (2). Cauchy in
alpha and (2) bound the u or v >L^100 tails by
 O(X L^6 L^-10 sum_{d<H}1/d).
In the remaining range du,dv<Y0, so every term in which at least
one derivative missed its R factor is negligible. This proves that
up to negligible or admissible errors the desired integral is a
sum with weights mu(d)c(u,v) of the signed products of two
tapered Lambda fields supported on multiples of du,dv.

## 3. Antisymmetry of the nonzero folds

Fix d,u,v, let Y=X/d (real), and put
 A_u(beta)=sum_{j>=1} Lambda(j) chi(duj) exp(-uj/Y) e(-uj beta).
Use the two-sided real integral, extending w evenly, and fold
d alpha=k+beta, |beta|<=1/2. The fields become A_u(beta),A_v(beta).
The multiplier besides e(Y beta) and the outside exp(1) is
 sum_k e(Y k) w((k+beta)/d) / [d (1-exp(-1/X)e(-(k+beta)/d))].
One may extend the folded sum by zero where |k+beta|>d/2.
For k nonzero the multiplier summed over k is O(1) UNIFORMLY.
Indeed replace the displayed denominator inverse, including 1/d,
by 1/(2 pi i k). The error per k in the support is
 O(1/d + (|beta|+1/Y)/k^2), with bounded sum. Replace w by w(k/d)
at cost O(1) by total variation on overlapping intervals. Pairing
positive and negative k leaves the sine sum with weights w(k/d)/k.
Every prefix of sum sin(2 pi k Y)/k is bounded independently of
Y and of the length: split at k=1/||Y|| then use the geometric
sum and partial summation; for Y integral it vanishes. Apply
partial summation once more to w. Therefore Parseval bounds all
noncentral folds by O(Y L/sqrt(uv)) using the Chebyshev estimate
sum_{n<=Z} Lambda(n)^2 << Z log(2Z). The total is
 O(X L log(2H)), within budget. This antisymmetry is lost by
taking absolute values before folding, which gives an extra log H.

## 4. Central fold and removal of all tapers

For k=0 replace the multiplier by
   w(beta/d) / (1-exp(-1/Y)e(-beta)).
The difference is uniformly bounded by removing the common polar
part 1/(Y^-1+2 pi i beta) from both terms; use Parseval as above.
Replace e(Y beta) by e(floor(Y) beta) at the same cost. Write
M=max(u,v). On |beta|>=1/(L M) both the uncentered and centered
fields on side u have squared norm against d beta/|beta| at most
  C (Y/u) [L log(2LM)+LM/u].                                      (4)
Indeed dyadic lengths h<<LM suffice. On h<u the h translates are
disjoint, at cost O((Y/u)h L) before dividing by h. For h>=u,
group by the u residue classes of the starting point. The
corresponding short intervals have length at most 2h/u, so the
shifted upper sieve of BlueMirrorAssembly gives
 O((Y/u)h(L+h/u))
for the sum of their squares. Here h/u<=O(L^101), admissible for
the same elementary upper sieve (all shifts are polylogarithmic,
and the small integers up to sqrt(Y/u) cost only sqrt(Y/u)
times fixed powers of L). Taper and centering are dominated by
Lambda+1. For the uncentered norm in (4) restrict also to w
support when using the earlier O((Y/u)L^3) bound; the centered
norm has that bound without w by periodic folding on u beta
and the RH estimate near zero. Interpolating (4) with that bound,
with respective exponents .9 and .1, gives a product cost
 O(Y/sqrt(uv) L^1.2 log(2L) (M/min(u,v))^.45).
This sums by (3) to O(X L^1.2 log(2L) log(2H))=O(X L^2).
Thus on the retained band |beta|<1/(L M) we can center both
fields, since u|beta|,v|beta|<=1/L and Y|beta|>=L^B there
when w is nonzero, so the constant fields have arbitrary power
decay by the sampled ramp estimate of section 2.

For the centered fields restore w to one. The upper omission
lies inside (4). At |beta|<=2L^B/Y the scaled variable u beta
requires only dyadic lengths >=c(Y/u)/L^B in the RH estimate
for the upper ramp, costing O_B((Y/u)(1+log L)^3); the lower
ramp's full budget is O((Y/u)L^-3) up to its own scale and
O((Y/u)L^-6) above it by the second estimate in (2) of
BlueMirrorAssembly and a geometric sum. Finally remove the
lower ramp altogether. Its squared cost over the whole circle
in measure d beta/(Y^-1+|beta|) is O((Y/u)L^-3), by the
same RH estimate on the central u beta period, and by Parseval
times log(2u) on the others. Its product with the other field
costs O(Y/sqrt(uv)) by Cauchy. All these errors are summable
in (1). Fourier extraction now gives precisely
 exp(1-floor(Y)/Y) S_uv(floor(Y))
since the upper ramp is identically one for all relevant
terms. Replacing the scalar by one costs at most
 O(L^3/sqrt(uv)) by the full centered norm estimate, negligible
even summed over d<H. This proves (1).

In particular the central sine quadrature has NOT been bounded:
writing each rotated centered field as C_u+i S_u about floor(Y)/2,
its signed part contains C_u S_v+S_u C_v, which is symmetric
under interchange of the two inputs. It is not permissible to
apply the noncentral k,-k cancellation to this term.


## 5. Sharper error, without another change of global parameters

In (1) the error is in fact O(X L log(2H)). Keep section 3 as is.
In section 4 respectively discard the uncentered high band with w
and restore the centered high band without w starting instead at
   |beta| >= min(1/(4M),d/(2L)).
On its complement centering works as before since u|beta|,v|beta|
are now at most 1/4. This still includes every omission caused by
the upper w transition. For the new high band the proof of (4)
uses h<<max(M,L/d), so with Z=Y/u its cost in squared norm is
  O(Z [ L (1+log M+log^+(L/d)) + M/u ]).
Intersect this with O(Z L^3) by replacing just M/u with
  min(M/u,L^3) <= L^.3 (M/u)^.9.
Thus the product bound by Cauchy is
  O(Y/sqrt(uv) L (1+log M+log^+(L/d)) (M/min(u,v))^.45).
The additional log M costs nothing: interpolate (2) and (3)
with exponents .01 and .99, leaving an absolute moment .4564
on the ratio and a surplus (uv)^.001. Finally
 sum_{d<H} (1+log^+(L/d))/d << log(2H)+(log L)^2 << log(2H).
The other errors already meet the improved bound. In particular
this part costs O(X L^(5/3) (log L)^(1/3)), not merely O(XL^2).

The exact paired-harmonic bound in section 3 is formalized in
BlueMirrorSignedFold.lean, theorem signedFold. This does not
formalize the analytic estimates in the other sections.

