# Single-sided divisor tests: localizing to two simultaneously rough cofactors

This is a paper argument, not Lean. It uses ordinary RH via the smooth
block energy estimate specified in DirectTail.md; that precise input is
displayed below. No GRH, prime-pair hypothesis or stronger RH error is
assumed. Read after CoprimeWheel.md. The prime threshold is CHANGED,
not enlarged: take P=N^(3/10) throughout this note.

## 1. Result and scope

Set L=log N, fix 0<eps<1/6 and take
 N^eps<=H<=N^(1/6)/L^18, theta=eps/400, R=N^theta, K=N/H.
Use F,G(x)=F(x)F(1-x), V, w, B, S, T, I as defined in Shifted28.md
and LongPairLocal.md. Write Delta(m,n) for the sum over |h|<=B with
the complex weight w(h) of T_mn(N+h;P)-I_mn(N+h;P) S_mn(N+h).
Allow m or n to be 1 by these same definitions. We prove
 sum_{2<=d<=R} |sum_{m,n>=2, d|m, gcd(m,n)=1} Delta(m,n)| << N/L^8.      (1)
The symmetric assertion also holds. Put W=product of primes <=theta L/2.
Then the smooth centered block of the earlier reduction satisfies
 [X,X] = sum_{m,n>=2, gcd(m,n)=1, gcd(mn,W)=1} Delta(m,n) + O(N L).       (2)
Both cofactors now avoid every wheel prime. The cutoff on those primes
is logarithmic, not N^theta. The thin residual in (2) is not estimated.
The result concerns this band only and does not settle the frozen problem.

The smooth block input used here is that of DirectTail.md:
 X(k)=sum_u F(u/N)(Lambda(u)-1)e(ku/(4N)),
 (1/K) sum_{K<=k<=2K}|X(k)|^2 << N L^2.
A fixed larger log exponent here would also suffice. This is the only
place an RH energy input is needed. The pairing uses
 [A,B]=(1/K)sum_k V(k/K)e(-k/4) A(k)B(k).
With coefficients of polynomial size and F support as above it equals
the signed convolution with w(u+v-N), |u+v-N|<=B, up to arbitrary
inverse powers: the other aliases are at distance >=K/2 and B/H is
a positive power of N. The letter B denotes the shift cutoff where
not used as the second argument of the pairing.

## 2. Reduction to one isolated prime

The proof of CoprimeWheel.md gives
 sum_{1<=d<=R} |sum_{m,n>=1,d|m,gcd(m,n)=1} Delta(m,n)| << N^(1-2theta).
Indeed set e=1 there and allow d=1. The lower restrictions m,n>=2
were used only to ensure that a=b=1 is allowed after scaling, now
automatic. All estimates cover D=1 and E=1. For d>=2 the only term
to remove is n=1, automatically coprime. It therefore suffices to prove
 sum_{1<=d<=R} |sum_{a>=1} Delta(da,1)| << N/L^8.                       (3)
Including d=1 is useful in (2). For (3) take arbitrary |lambda_d|<=1
and bound the weighted sum. All sums below are signed before this
final duality step.

On the true side write u=da p and v=q. The u coefficient is
 sum_{d<=R} lambda_d 1_{d|u} A_P(u/d),
with A_P as in AllNoncoprime.md, and the other coefficient is
1_{v prime,v>P} log v. Replace the latter by Lambda(v), since
F(v/N) implies v>P and prime powers of exponent >=2 cost
O(H sqrt(N) N^o(1)) using the divisor bound for the first coefficient.
As before use Q=N^(3/8). Replacing A_P by A_0 in AllNoncoprime.md (5)
costs O(N H L^3 (1+log R)/sqrt(Q)) by counting multiples on the first
side and bounding Lambda by O(L) on the other. The terms
 1_{d|u}(log(u/d)-C)
are negligible: their additive frequencies have denominator <=R,
including zero, far outside [1/(4H),1/(2H)] modulo one (up to reflection).
Poisson on the u sum against F at k/(4N) gives arbitrary power decay
by smoothness since N/H is large and R=o(H). This leaves on the first
side sum_{t<=RQ} b_t c_t(u), where j_d(t)=t/gcd(t,d) and
 b_t=-sum_{d<=R, j_d(t)>1} lambda_d B_{j_d(t)}/d,
with B_j the prime-power coefficient of AllNoncoprime.md. This is
exactly the lift (5) of CoprimeWheel.md. In particular
 |b_t| << L^2/t.                                                       (4)
For each j=p^i|t put b=t/j. Then d=b l with l<=R/b and
B_j<=2 log p/j, costing O(L log p/t). Sum using
sum_{p^i|t} log p=log t. There is no power loss in the number of d.

## 3. Removing high prime powers

Set T0=N^(31/100); R P<T0. If b_t is nonzero and t>T0, then
t=b p^i with b<=R and p^i>T0/R>P, i>=2. Therefore
 sum_{t>T0} t |b_t|^2 << L^4 sum_{b<=R} 1/b sum_{p^i>P,i>=2} 1/p^i
                     <= N^(-3/20+o(1)).
The discrete band energy of this part is at most a constant times N
times the left-hand sum, plus negligible errors. Here is a direct proof.
Expand c_t(u) with negative additive frequencies. By Poisson only
fractions a/t in [1/(8H),1/H] matter, the other frequencies being
separated by >>1/H on the circle, with arbitrary power decay.
There are O(t/H) retained fractions per denominator (no +1 needed).
For these frequencies, enlarge the k-square sum to a full period
of length 4N. Parseval leaves 4N times the sum over u of
 |F(u/N)|^2 |sum_{a/t} b_t e(-au/t)|^2.
The diagonal costs O(N sum_{a/t}|b_t|^2) before the 4N factor;
off-diagonals are negligible by smooth Poisson since distinct fractions
are separated by at least (RQ)^(-2), and (RQ)^2<=N^(4/5).
Dividing by K gives the assertion. The Lambda side has band energy
O(N L^2) by the displayed input (the constant 1 is negligible by
smooth Poisson). Cauchy thus discards this whole part with power saving.

## 4. Frozen low frequencies and exact principal comparison

For t<=T0 replace F((N+h-v)/N) by F(1-v/N) in the true convolution.
The cost is O(H^2 N^o(1)): use ||F'||_infty<<L^O(1), Lambda(v)<=O(L),
and sum_{u<=2N}|c_t(u)|<<N tau(t) by the divisor formula, together
with (4). Extend the h sum to all integers only after freezing.
The resulting expression is
 4H sum_{2H<t<=T0} b_t sum_{a mod t}* V(4Ha/t)e(-Na/t) S(a/t),          (5)
where representatives are in [0,t), S(alpha)=sum_v Lambda(v)G(v/N)e(v alpha).
This follows by Poisson in h as in LongPairLocal.md (8). In particular
zero frequency is not present.

On the model side the same folded expansion of CoprimeWheel.md (3)
applies, with the second harmonic coefficient replaced by
c_t(1)/phi(t)=mu(t)/phi(t), since n=1. The condition r-x>P is
automatic on the F support. At t>Y=N^(1/4) the model tail costs
O(N H R N^o(1)/Y), by (7) of LongPairLocal.md and the coefficient
bounds of CoprimeWheel.md. For t<=Y replace the first harmonic
coefficient by Z_{j_d(t)}(x,d;C0)/d from CoprimeWheel.md. Its error
after summing d and h costs O(N H R N^o(1)/Mmin), where
Mmin>=N/(2R P L^2), by that same weighted divisor estimate.
When t|d this coefficient has a smooth log term. Freezing the second
F at h=0 costs O(H^2 R N^o(1)) for all these terms together, by
translation or differentiation, |c_t(r)|/phi(t)<=1 and the restricted
count sum_{t|d}1=tau(d). Their remaining
sum vanishes up to negligible errors because t<=R<2H.
For t not dividing d the coefficient is constant. Replace
-Lambda(j_d(t))/(d phi(j_d(t))) by -B_{j_d(t)}/d at cost
O(N H R N^o(1)/Q) as in CoprimeWheel.md. The translation error on
these terms is also negligible by the divisor bound. Extend this
constant model up to t<=T0 using (4) and the same Y-tail estimate;
then extend h to all integers. Writing I=N integral G(x)dx, the result
is precisely (5) with S(a/t) replaced by I mu(t)/phi(t), up to
power savings. All quoted errors are power savings since theta<1/2400.

Remove the terms (v,t)>1 from S at cost O(L^2) per frequency, since
only powers of primes dividing t occur. The principal character
contribution is mu(t)/phi(t) times the weighted unit sum of Lambda.
By PNT and bounded variation that sum is I+O_A(N/L^A) for every A.
The total principal error in (5) is <<_A N L^(3-A) by (4), the
O(t/H) numerator count and sum_{t<=T0}1/phi(t)<<L; hence (5)
matches the model at this precision. The actual nonunit removal
costs O(T0 L^4). This computation does not assume an equidistribution
law for individual prime pairs.

## 5. Nonprincipal term at all composite moduli

For a primitive character chi modulo r inducing a character modulo
t=r m, (a,t)=1, the unit additive expansion has numerator a Gauss
sum of magnitude sqrt(r) when m is squarefree and (m,r)=1 and zero
otherwise. Indeed expand the restriction (v,m)=1 by inclusion-exclusion.
For a divisor b|m coprime to r the remaining sum modulo t/b is zero
unless m/b divides a, forcing b=m. Divisors sharing r contribute zero.
The surviving Gauss sum is a constant times a character of a modulo t.
Thus squarefreeness of t itself is unnecessary. Replacing induced
Lambda sums by primitive ones costs O(L^2) per character. Bounding
all these errors by the trivial numerator count, sqrt(r)<=sqrt(t)
and the number of characters <=phi(t), costs O(T0^(3/2)L^4).

For each surviving conductor complete the sum over a as in
CompletedCross.md. In detail w_t(a)=V(4Ha/t)e(-Na/t) on [0,t)
has unnormalized finite Fourier L1 norm <<t by Poisson (the bound
is t/(4H) times a sum of Schwartz weights over all integers with
spacing 1/(4H)). The induced character transform is bounded by
m sqrt(r) at every frequency by CRT. Hence the weighted numerator
sum is <<min(t/H,m sqrt(r)). Including (4) and the Gauss coefficient
sqrt(r)/phi(t), its prefactor is << L^2 min(H,sqrt(r))/phi(t).
Summing m costs O(L)/phi(r), using phi(rm)>=phi(r)phi(m).
Partial summation with G of bounded variation leaves
 L^3 sum_{2<=r<=T0} min(H,sqrt(r))/phi(r)
                    sum_{chi mod r}* max_{y<=2N}|psi(y,chi)|.
For r<=L^40 use Siegel-Walfisz with sufficiently high log exponent
(e.g. 120 after treating y<sqrt(N) trivially). For the rest use
Akbary and Hambrook, Theorem 1.2 (1.1), https://arxiv.org/pdf/1309.2730.
On D<r<=2D its four terms give
 << L^(13/2) [N/sqrt(D)+H(sqrt(N)D+N^(2/3)sqrt(D)+N^(5/6))].
Here sqrt(N)H T0 and H N^(2/3)sqrt(T0) both save fixed powers,
while H N^(5/6)<=N/L^18. After O(L) dyadic blocks this is O(N/L^8).
This proves (3), and then (1). The log saving stated here is only
for the specified H window.

## 6. The new residual, and what remains

First sum over both cofactors >=1, without the coprimality filter.
The CRT proof of AllNoncoprime.md with s=1 alone applies verbatim
because the singleton cofactors are included; the zero mode cancels
by Poisson. The full discrepancy there is power-small. Subtract the
two mixed singleton discrepancies using (3) at d=1, then add back
Delta(1,1). Thus the original discrepancy over both m,n>=2 equals
Delta(1,1)+O(N/L^8). The true part of Delta(1,1) equals [X,X] up to
power savings by removing higher powers at O(H sqrt(N) N^o(1)) and
the constant 1 by smooth Poisson. Its model has coefficients
mu(t)^2/phi(t)^2. By (7),(8) of LongPairLocal.md it is O(N L):
truncate at Y as above, freeze the integral with BV translation,
then use |J_t|<<t and sum_{t<=Y} t/phi(t)^2<<L.
This proves the comparison to the original block at the NEW P.

Remove noncoprime cofactors by AllNoncoprime.md. Within the coprime
part, the set gcd(m,W)>1 is removed by (1) and the exact weights
-mu(d) for d|W,d>=2; likewise on n. Their intersection is covered by
CoprimeWheel.md, since all contributing d,e have de|W<=R. This gives
(2) by inclusion-exclusion. In particular W contains 2 for large N,
so the surviving shifts have N+h even. This is not a bound for the
remaining two rough sides: large prime cofactors and products of large
factors are still present. No almost-all statement in N would suffice.

