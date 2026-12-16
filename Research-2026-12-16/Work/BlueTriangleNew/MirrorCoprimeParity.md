# Coprime mirror: an all-prime physical cancellation on a power shell

Paper result under ordinary RH, for the **regularized g=1** of
BlueMirrorRegulator and BlueCoprimeRegulator, not the full triangle.
Write X alpha=T z, take X^delta <= T <= X^(1-delta) with fixed
0<delta<1/4, and apply a fixed smooth shell mask supported at
1<=z<=2 with uniformly bounded derivatives. Use the original W,
carrier e(X alpha) and taper a(n/X)=chi(n) exp(-n/X).
Take K=T X^rho with 0<rho<delta/4, and the smooth w in
MirrorParityProjection section 5. We obtain **two** physical
formulas for this same integral with error O_A(X log^(-A) X)
for any fixed A. To display them, keep the taper and both additive
phases e(-km alpha),e(-jn alpha) inside the integral and sum over
positive k,m,j,n with coefficient

       log k w(k/K) log j w(j/K) B(k,m;j,n).                   (1)

In the first version
 B=mu(m)mu(n) 1_{(m,n)=1} prod_{p|mn} [p/(p+1)] / zeta(2).
Thus this physically coprime square avoids an absolute lcm bound.
It is a reparametrization, not a size estimate for the result.

In the second version define b(k,m)=lambda(m) 2^omega((k,m)),
lambda being Liouville, and let
 t_p(k,m)=
   1/p                if p does not divide m,
   (1+1/p)/2          if p divides both k and m,
   1                  if p does not divide k and v_p(m) is odd,
   1/p                in the remaining case.
Then
 B=b(k,m)b(j,n) prod_p (1-t_p(k,m)t_p(j,n)).                  (2)
In particular if p divides both m and n to odd multiplicity and
does not divide kj then the entire coefficient vanishes, for
EVERY p, without cutting the local product at small primes.
At a squarefree cofactor with no common primes with its own
logarithmic slot the local structures agree in the two versions.
The second formula retains nonsquarefree cofactors.

## 1. The small divisibility range

Use arithmetic convolution, writing V_p for multiplication of
indices by p, and
  D_d=prod_{p|d} (1/p-V_p)/(1-V_p)
for squarefree d. As an arithmetic function its coefficients
on v supported on primes dividing d equal
  d^(-1) prod_{p|(v,d)}(1-p),
and vanish otherwise. Write Z_b for the tapered additive transform
of coefficients b. BlueCoprimeRegulator (1) begins with
  sum_{d<X^kappa} mu(d) Z_{c_d}^2,                               (3)
at the stated accuracy for any fixed kappa>0: its cutoff can
be raised since the proof there estimates the dyadic d tails
uniformly with interval cuts and smooth shell masks. The exact
identity
  c_d=D_d * (Lambda - sum_{p|d} sum_{j>=0} log p delta_{p^j})
follows on writing each argument as a d-smooth part times a
part coprime to d. Here delta_v is unit mass at v.

We may replace c_d in (3) by D_d * b0 where
  b0(r)=sum_{km=r} log k w(k/K) b(k,m),
using either b(k,m)=mu(m) or the b in (2). We give uniform
error details. In this paragraph eta=rho/4; choose kappa>0
sufficiently small in terms of rho. For v supported on primes
of d, Rankin gives
   sum_{v} v^(-u)=prod_{p|d}(1-p^(-u))^-1 = X^o(1)
for every fixed u>0 uniformly for d<=X^100: each large prime
factor costs <=p^epsilon. Thus the d-smooth correction in c_d
costs only X^o(1) pointwise on the support of the taper.

Without the cutoff w the sum defining b0 is exactly Lambda in
the first version, and Lambda restricted to odd prime powers
in the second by MirrorParityProjection section 5. Even powers
higher than squares cost O(X^(1/4+o(1))) pointwise after D_d.
For squares, for each v<=X^eta the frequencies v p^2/X on the
taper are spaced by >>1/(sqrt(X) log X). Expanding the squared
norm in dz on [1,2], integration and the harmonic series give
  << X^o(1) sqrt(X) (1+sqrt(X)/T)
for the squared norm at each v. Summing norms over these v
costs X^o(1); larger v are covered next.

For v<=X^eta the omitted 1-w terms are negligible by differences
except possibly the square tail described below. In the first
version km=r, v r is on the taper and k>=K. The progression
step v m has v m alpha << T/K. In the second version expand
k=c i, m=c j, with coefficient mu(c)lambda(j) and c^2 i j=r
as in MirrorParityProjection (4) after swapping the slots.
For c<=X^eta the step v c^2 j has v c^2 j alpha << X^eta T/K.
In both cases at each fixed order l the differences of the
cutoff, logarithm and taper along the progression, summed
absolutely, are <<_l (X/step) (step/X)^l log^O_l(1) X.
This follows from the ramp difference bounds and the product
rule since vr >= X/(2 log^2 X) on support. Thus sufficiently
many differences give arbitrary power saving after summation.

For v>X^eta, or in the second omitted sum c>X^eta, take
Mellin transforms. A smooth interpolation of the taper accurate
to O(X^-50) with fixed derivatives bounded by log powers follows
as in MirrorParityProjection section 3 (increase the fixed
Fourier cutoff constant there). It is supported in
[1/(2 log^2 X),3]. On Re s=sigma=.5+3e, e>0 fixed sufficiently
small, the d factor has absolute Dirichlet norm X^o(1);
its v>X^eta tail costs only X^(-eta/4+o(1)) by Rankin.
For the large-v terms it suffices to compare D_d times Lambda
and b0 separately. For b0 Mellin-invert log(Kx)w(x) at x=k/K
on Re u=e. The remaining Dirichlet series are respectively

  K^u zeta(s+u)/zeta(s),
  K^u zeta(s+u) zeta(2s) / (zeta(s) zeta(2s+u)).                (4)

For the c>X^eta omitted terms instead use log(Kx)(1-w(x)) on
Re u=-e and in the second display replace 1/zeta(2s+u) by
sum_{c>X^eta} mu(c)c^(-2s-u). Ordinary RH bounds that tail
by O_e(X^(-eta/2)(2+|Im(2s+u)|)^e) by partial summation
as in MirrorParityProjection (7). All u transforms decay to
arbitrary order with one log loss. The two other zeta factors
off the critical line and their reciprocals where present cost
O_e((2+|Im s|+|Im u|)^(3e)) on this line under RH. For Lambda
alone use -zeta'/zeta. On shifting from Re s=2, the s=1 or
1-u residue is negligible by integration by parts in the taper
against e(-Tzx), first restricting |Im u|<=X^(delta/4) by rapid
decay. Heights |Im s|>10^3 T have negligible contribution by
fixed-order nonstationary phase in log x, since x<=3.
Plancherel first in Tz, then log x, bounds the norm in dz
by X^sigma times log powers times the supremum of the Dirichlet
factors there after u integration. Hence the tails save a fixed
power relative to sqrt(X) upon choosing e small enough.
The same argument without a tail gives ||Z_{D_d * b0}||_2
<<_epsilon X^(.5+epsilon) for any fixed epsilon>0. All savings
in the replacements are independent of kappa for kappa<=1.
Choose kappa below half the weakest saving. Cauchy and
|W(alpha) d alpha| << dz now prove the asserted replacement.

## 2. Completing the d sum without losing a logarithm

It is essential to prove the large d bound for the NEW inputs:
one cannot distribute an incomplete Mobius sum prime by prime.
For d>X^100 the absolute bound
 |(D_d*b0)(r)| << X^o(1) (r,d)/d   for r<=2X
suffices by summing squares. Consider therefore
 X^kappa <= d <= X^100, split into doubled intervals d~G.
In (4) take e sufficiently small depending now on kappa.
On the line Re s=sigma the operator D_d has factor
  mu(d) d^(-s) prod_{p|d} (1-p^(s-1))/(1-p^(-s)).
For both copies the mu(d) factors cancel each other and the
original mu(d) in (3) remains. Expand the product of the two
local corrections as 1 plus its nonconstant correction at each
p|d, using geometric series in the phases of Im s and Im s'.
This gives coefficients indexed by squarefree l|d, of total
absolute phase weights b_l with
  sum_l b_l l^(-3/4) << 1,
since each correction costs O(p^(-1/2+3e)). Each term separates
as a product of unimodular twists on the two heights.

The required bound, uniformly for b in [1,4] and any subinterval
of d~G, is
  |sum_{l|d} mu(d) (G/d)^(2 sigma) e(T b G/d)|
       << G l^(-3/4) X^(-c)                                    (5)
for some fixed c=c(kappa,delta)>0. We justify the power here.
If l>G^.1 use the trivial count. Otherwise d=l n, M=G/l, and
expand mu(n)1_{(n,l)=1} as in BlueCoprimeRegulator section 2:
write n=a m with a supported on primes of l and coefficient
mu(m). The terms a>sqrt M cost O(M^.75 X^o(1)) by Rankin.
On m~P=M/a >=G^.45 use mu=2b0'-b0'*b0'*1+c'*c'*1 with
b0'=mu 1_{[1,P^.2]}, c'=mu-b0'. In the b0'*b0'*1 term,
the final free variable has scale >=P^.6 up to constants
and the phase is a reciprocal with parameter comparable to T.
The fixed high derivative test gives power saving on each
interval, since the variable length scale and T are between
fixed positive powers of X and X^101. Here is a self-contained reduction to the usual
second derivative test. For R>=X^u, X^u<=Q<=X^101 and fixed
small u>0, choose k large enough that Q^(1/k)<=R^.5. Difference
k-2 times with shifts h<=R/Q^(1/k) (integer part). Discard
h<R/Q^(1/k) X^(-u/(3k^2)) at power cost in each normalized
van der Corput inequality. The second derivative of the final
phase, by the repeated integral formula for differences, has
constant sign and size comparable to Q prod(h/R) / R^2 on
the surviving interval. Thus the remaining parameter Q prod(h/R)
is between X^(u/k) and R. The second derivative test saves a
power uniformly, including incomplete intervals. The finitely
many roots in differencing preserve a positive power.

In c'*(c'*1) the two factors have scales R,S>=P^.2/2 and
divisor-bounded coefficients. Apply Cauchy in the R variable
and expand the other square. Pairs |s-s'|<=S X^(-u) have
relative density O(X^(-u)+1/S). For the others the inner
R sum has reciprocal parameter comparable to T |s-s'|/S,
hence saves a fixed power by the preceding argument, decreasing
u in that argument if necessary (first take u smaller than
both delta/4 and kappa/100). The product cut is an interval
after fixing the pair. Dyadic subdivision and all divisor
losses are X^o(1); summing over a and partial summation proves (5).

For completeness the operator keeping (5) intact is as follows.
For each input, Mellin inversion in the positive physical
variable x gives X^s times the Dirichlet series and the integral
  int a(x) e(-T z x) x^s dx/x.
Keep |Im s|<=10^3 T, with negligible tails and residues as before.
For both copies put x=(d/G)y and z=bG/d. The d^(-s) factor
combines with x^s to give G^(-s)y^s. The remaining phase is
  e(T b G/d) e(-T b y) e(-T b y'),
where y' is the second variable. Expand all smooth amplitudes
depending on d/G, namely the taper a((d/G)y) in each input
and the scaled shell weight including the Jacobian in b, in
separate Fourier series in d/G on a fixed enlarged period
with a smooth envelope. For each series the sup norms of
coefficients times 1+|index| sum to log powers, by four
derivatives. The y supports stay in [1/(5 log^2 X),4],
the b support in [1,4]. Apply (5) to the combined series
phases by partial summation, paying at most one such index
factor. No derivatives of the oscillatory inputs are taken.

For each separated input, Plancherel in b, then in log y,
bounds its L2(db) norm after removing (X/G)^sigma by
  << log^C X T^(-1/2) ||F||_{L2(|Im s|<=10^3 T)},
where F is (4) times the separated twist, with the rapidly
convergent u integration understood by Minkowski. The norm
on the right before T^(-1/2) is <<_e sqrt(T) X^(5e).
Thus the dyadic contribution after Cauchy is
  <<_e (X/G)^(2 sigma) G X^(-c+10e) log^C X.
Taking e<c/100 proves the needed power saving. Approximating
the original discrete taper throughout by the smooth one
causes negligible error: sum using (r,d)/d and
sum_d (r,d)(r',d)/d^2 <= r r' zeta(2), not by counting all d.

## 3. Local evaluation

In the completed physical sum fix k and let V count one further
power of p in m. The local series before D_p equals 1-V for
the Mobius model, 1/(1+V) for the Liouville model if p does
not divide k, and (1-V)/(1+V) if it does. Multiplication by
(1/p-V)/(1-V) gives respectively 1/p-V,
(1/p-V)/(1-V^2), and (1/p-V)/(1+V). Taking coefficient
ratios gives exactly the factors in (1)-(2), including
v_p(m)=0. The sum over squarefree d now factors absolutely
for each fixed tuple, since p outside kmjn costs 1/p^2.
In the first case any common prime of m and n kills the
coefficient; each prime in precisely one cofactor contributes
(1-1/p)/(1-1/p^2)=p/(p+1) after removing 1/zeta(2).

This does not dispose of coprime products m,n with sizes
at least X/(O(K log^2 X)). It isolates their actual signed
Mobius correlation with two free short logarithmic slots and
gives a distinct Liouville variant with a precise parity veto.
Neither estimate is a Lean proof of the frozen theorem.
