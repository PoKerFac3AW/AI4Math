# All mixed noninitial cells after two global cuts

Paper argument under ordinary RH. Use BlueMirrorAssembly notation (X=N an
integer, M=3X, L=ceil(log(2X)), Q=sqrt(X L), t therein replaced below by a
denominator variable). Before separating by gcd, remove from the MIXED
integral, in this order:
  (i) alpha>=exp(-sqrt L);
  (ii) q<=exp(L^.70) AND a<=exp(3 sqrt L),
where q<=Q<q', a is the q numerator. These two entire pieces cost O(X L²).
Then all remaining mixed terms with a>=u=q/g, g=gcd(q,q'), cost O(X L²),
with no lcm restriction. Thus what is left of the mixed integral is exactly
the surviving first cell a<u. Claims for separate lcm ranges must respect
the two initial cuts. This is not a claim on the large-large square.

## Global removals

On alpha>=1/H in the middle support, 2<=H<=exp(2 L^.70), the weighted
square with measure d alpha/alpha costs O(X L² log(2H)) for P, by (2)
in BlueMirrorAssembly with dyadic h<=H. For the small family it costs
O(X L log(2H)): in its section 2 use these same h, with uniform
sum_a |D_h(a/q)|² << q h over reduced 0<a<q, D_h the interval transform.
Indeed for h>=q reduce h mod q and apply orthogonality. The large sieve
for q<=sqrt X costs O(X), with sum q|b_q|²<<L. Each dyadic block
B<q<=2B above sqrt X costs O(B²) with sum q|b_q|²<<1 (the bound
|b_q|<<1/phi(q) as in FixedRationalClusters); the square roots sum
geometrically to O(sqrt(XL)). This works also for a numerator subset.
Thus the large family P minus the small one costs O(X L² log(2H)).
For (i) apply Cauchy with H=exp(sqrt L). For (ii) all retained small
fractions have disjoint narrow supports since their denominators are
<=H0=exp(L^.70); alpha>=1/(2H0) there. Their weighted square costs
 << X sum_{q<=H0} q |b_q|² sum_{a<=exp(3 sqrt L)} 1/a << X L^1.20,
by the K decay. Pair with O(X L^2.70) using H=2H0. Both cuts are allowed.

## Arithmetic and cost conventions

For a>=u, alpha<exp(-sqrt L) gives g>=exp(sqrt L)/2 on the support.
So MirrorCollapsed sections 1-2 restore the full q' family at this gcd:
distinct small fractions cannot meet, and q'=q costs O(X L²) by the
single-denominator diagonal estimate of BlueMirrorAssembly (for fixed q
only the identical a can meet). No coprimality test is discarded in the
restored sum. Write g=d r, t=r u, q=d t, n=d m, expand c_g(n) by d|g,n.
Fix y=X(alpha-a/q), |y|<<L³. On dyadic d~D, r~R, u~U, t~T, a~Y,
we have T comparable to RU, Y>>U, DT<<sqrt(XL). D here is NOT lcm.
The summand for d,r,t,a and e|u, suppressing harmless signs, consists of
  * a scalar of size << L^C/(Y R e) and e(Xa/(dt));
  * the polynomial at a/t
   sum_{m<=2X/D} chi(dm) exp(-dm/X) e(-dmy/X) e(-ma/t)
      sum_{f|m, (f,dt)=1} mu(f) log_+(M/(dre f)).
Indeed d/(ge)=1/(re), and K(y/X) W(alpha) b_q/X << L/Y.
The two Mobius factors mu(q), mu(ge) give mu²(d) times factors independent
of d if (d,t)=1; mu(r) from c_g is independent of d too. When oscillating
in d open b_q exactly as mu(q)/q times
 sum_{p<=M,(p,dt)=1} mu(p)/p log_+(M/(dt p)).
Thus p costs only a harmonic sum. Outside these arithmetic factors the
scalar has the same polylog bound for its total variation in d or in a
separately (log cutoff monotone, |W'|<<alpha^-2); all interval cuts above
are finite unions of intervals in either variable individually.
All powers denoted L^C below are fixed, independent of any desired log
saving. Dyadic decomposition, y integration, sum_e 1/e and sum_p 1/p
cost only such factors. Bounds saving any power of L are therefore enough.

## The large r range

Keep d fixed. Split (f,t)=1 by l|f,t and keep (f,d)=1. Separate r from
log_+ via integral over 0<=s<=log M of 1_{r<=exp s}1_{f<=M exp(-s)/(de)}.
The polynomial coefficients are now independent of r,t,a and bounded by
tau(m)1_{l|m}. Their squared norm is <<L³ X tau(l)²/(Dl).
Rational frequencies reduced a/t have spacing >>1/T² modulo one except
for O(1+Y/T) repetitions for fixed t. Bound the possible r by tau(t).
Cauchy's first factor is << L^C tau(l) sqrt(YT/l) by summing tau(t)²
over l|t, and the polynomial factor by the large sieve is
 << L^C X tau(l) sqrt(1+Y/T)/(D sqrt l),
since T²<<XL/D. Multiply by 1/(Y R e), sum d and sum tau(l)²/l.
The cost is
 << X L^C sqrt(1+T/Y)/R << X L^C /sqrt R.
Thus R>L^B is settled for a sufficiently large fixed B. Hereafter fix
r<=2L^B individually, so D>=exp(.5 sqrt L) and T/Y<<L^B.

## Two elementary divisor bounds

For n<=X^4 positive, the number of divisors <=V is
 << V^.75 exp(O(L^.25)).
Use Rankin with the Euler product over p|n and sum p^(-.75)<<L^.25
by the number of distinct factors. Next take H=exp(c sqrt L) with c>0
fixed and H<=Z<=2sqrt(X L). Then
 #{z~Z: ||X/z||<=1/H} << Z H^(-.1).                         (A)
In fact z divides n=X+k, |k|<=2Z/H. Remove prime factors of z until the
removed product y first reaches H, taking primes > H^.1 first. If only
large primes were used, at most 11 were taken, with O(L^11) choices
as factors of n, counting repeated primes. Otherwise y<=H^1.1 and Rankin
gives <<H^.825 exp(O(L^.25)) choices. The leftover x=z/y<=2Z/H;
summing its possible divisibilities x|X+k over all k costs O((Z/H)L)
by the elementary harmonic sum. This proves (A).

## Very long numerator repetitions

Expand (f,t)=1 with l|t,f as above. Put t'=t/l, m=l n. For fixed d,r,e,l
the polynomial now has frequency a/t', spacing >>l²/T² for distinct
reduced classes; coefficients bounded by L tau(l) tau(n), length O(X/(Dl)).
The large sieve norm for distinct classes is << L^C tau(l) X/(Dl).
Let J=Yl/T, z=dl. When J>=exp(.05 sqrt L) we sum by progression in a
mod t' before Cauchy. The phase step is X/z; the moving coprimality
test is (a,z)=1 (the test with t' is constant). Squarefreeness gives
(t',z)=1. Thus the repetition factor in amplitude is bounded by
 F(z)=sum_{b|z} min(1+J/b,1/||X b/z||)
by geometric summation and variation of the scalar. There are O((T/l)²)
classes over all t, giving cost for fixed d,r,e,l at most
 X L^C tau(l)/(d l) * F(z)/J.
Here z<=Q and J<<z. Take H=exp(.01 sqrt L). Terms b>H contribute
O(tau(z)/H) after normalizing; for b<=H the same holds unless
||X/(z/b)||<1/H. For these exceptions z/b>>J/H>=H, so by (A)
 sum_{z<=Q} 1/z sum_{b|z,b<=H} 1_{z/b>>J/H, ||X/(z/b)||<1/H}
   << L² H^(-.1)
where the lower bound may simply be relaxed to z/b>=2H. All additional
divisor weights from z=dl, tau(l), or tau(z) are harmless by Cauchy
and fixed moments sum_{n<=Q} tau(n)^k/n <<_k L^(2^k). This closes
the long repetitions, even if t itself is small.

## Short repetitions: separating d

Now J<exp(.05 sqrt L), Y>=T/O(L^B); hence l<=exp(.06 sqrt L).
Split (f,d)=1 as well with h|f,d. We can restrict to (h,l)=1.
Use the same s integral but with d<=exp s and f<=M exp(-s)/(re).
Separate chi(dm) exp(-dm/X)e(-dmy/X) on the d,m rectangle by
two-dimensional Abel; its total mixed variation is polylog. In detail
linearly interpolate chi: ||chi'||_infty << L²/X and total variation
of chi' << L²/X since each ramp has a long box factor. For the resulting
function V(x)=chi(x) exp(-x/X)e(-xy/X) one has int|V'|+X int|dV'|<<L^C.
The mixed derivative of V(dm) is V'(dm)+dm V''(dm) as a measure,
giving the asserted bound by changing variable m to dm and integrating
dd/d over the dyadic d interval. Edge variations satisfy the same bound.
Thus after partial summation there is only an interval sum over d and
one over m. The m interval is common, or can be maximized by the dyadic
interval tree with O(L) loss in norm. Cauchy and the large sieve on a/t
with repetitions as before, using coefficients <=tau(m)1_{hl|m}, give
the following cost for fixed h,l,r,e,p (s and cutoffs uniform), with
harmonic factors in e,p suppressed:
 X L^C tau(hl)/l * sqrt(1+T/Y) /sqrt h * E,                  (B)
 E² = l/(YT D²) sum_{t~T,l|t} sum_{a~Y} |S(t,a)|²,
 S(t,a) = max_I |sum_{d~D,d in I,h|d,(d,t p a)=1}
                    mu²(d) e(Xa/(dt))|.
Here the interval absorbs q, alpha cuts and the scalar variation by
one last Abel in d. The remaining arithmetic signs are independent of d.
We extend the nonnegative second moment over all t,a as displayed.
The bound E<<1/h pays for h>L^A for sufficiently large A after summing
tau(h)/h^1.5 and tau(l)/l. For smaller h it suffices to save arbitrary
powers in E (or its harmonic p average).

## Many t

If T>=exp(sqrt L), then l<=T^.06. Expand (a,d)=1 by b|a,d.
For b>L^P the normalized d sum costs <<tau(a)/L^P in absolute value,
hence negligible in E by the divisor second moment for P sufficiently
large. Fix b<=L^P and restrict a=b k. Remove the maximum over intervals
by the dyadic tree in d, paying O(L) scales in the squared sum. At each
scale d,d' occur in at most one common block. The d weights may depend
on t,p but no longer on k. Summing k after squaring gives the geometric
bound at frequency bX(1/d-1/d')/t. Unless
 || bX(1/d-1/d')/t || <= L^F/Y
this saves L^F relative to Y. In the exceptional case t divides
 floor(bX/d)-floor(bX/d')+v, |v|<=2+2L^F T/Y << L^(F+B+1).
Nonzero integers here have << T^.75 exp(O(L^.25)) possible divisors
in this range by Rankin, negligible even relative to T/l. Zero requires
|d-d'|<<L^(F+B+1)D²/X, so only O(D L^(F+B+3)) pairs as D²<<XL.
Since D>=exp(.5 sqrt L), the zero case is also negligible. Choose F
arbitrarily large after P to finish.

## Few t

If T<exp(sqrt L), then Y<exp(1.05 sqrt L) by the repetition cutoff.
Global cut (ii) therefore ensures D>=exp(.9 L^.70). Expand (d,tpa)=1
by b|tpa,d and mu²(d)=sum_{v²|d} mu(v). First discard the v>L^P
tail before expanding coprimality, costing <<D/L^P. Then discard
b>L^(2P) for retained v at cost << D tau(tpa)/L^P. The factor tau(tpa)
is harmless in E and harmonic p average by submultiplicativity and
sum_{l|t,t~T} tau(t)² << (T/l) tau(l)² L³; the additional tau(l)
costs polylog in the harmonic l sum.
For retained terms w=lcm(v²,b,h) is polylog. Put d=w n and apply
Y. Suzuki, https://arxiv.org/pdf/1811.02556 , Lemma 3 (p.7), to
  sum_{n in I/w} e(V/n), V=Xa/(t w), n~P0=D/w.
The bound, by differencing two prefixes, is
 << P0 exp(-c (log P0)^3/(log V)^2) + P0²/V.
Here log V is comparable to L, log P0>=.8 L^.70, P0/V<<X^(-.4).
This saves every fixed power even after the polynomial number of retained
terms. This proves the asserted bound for all noninitial cells after the
two global removals. The first cell and large-large interactions are not
settled here.

## Compatibility with the smooth transition

For both this note and MirrorAllLater, implement global cut (i) using
a fixed smooth function rho(s) equal to zero on s<=1/2, equal to one
on s>=1 and between zero and one elsewhere. The removed multiplier is
rho(alpha exp(sqrt L)); the survivor uses 1-rho(alpha exp(sqrt L)).
Use H=2 exp(sqrt L) in the global Cauchy argument. All derivative estimates
for the surviving weight W persist: its k-th derivative is O_k(alpha^(-1-k))
by the product rule and the support of derivatives of rho. This also preserves
the smooth freeze in BlueMirrorTransition. The lower support and the bound
alpha<=exp(-sqrt L) for the surviving family are unchanged. The q,a
cuts are sharp on integer indices only and introduce dyadic interval
subdivisions, not cutoffs in alpha.

