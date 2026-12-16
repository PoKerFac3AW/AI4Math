# Mixed mirror D <= X: swapping small prime parts of a and v

Paper proof under ordinary RH, building on BlueMixedSmallG and
BlueMirrorAssembly. This closes the remaining first cell (1) of
BlueMixedSmallG, WITH ALL determinant k, at cost O(X L^1.95).
Together the mixed D<=X terms thus cost O(X L^2). This does not
cover D>X. In particular it is not a proof of the whole triangle.

Use exactly the notation and freezing through (3) of BlueMixedSmallG.
In (1), at fixed g,k,U,V and A<=a<2A, the summand is
 t^X mu(g)^2 eta(g)^2 mu(u)eta(u) mu(v)eta(v) u/(a k)
    * w_0(a/(gu)) H_0(k/(guv)) e(Xa/(gu)),                 (4)
with all previous size and primitive tests. Here eta(n)=n/phi(n)
is O(log L) throughout. The dyadic bins have
 X/L^3 << GUV <= X, G<L^B, U>=X^.31, V<=U^2 L^(2C),
 V/U>L^C, A<=2U, 1<=|k|<<L^3.
Uniform absolute cost per fixed g,k,U,V,A is
 O((log L)^4 UV/|k|), by v=k/a mod u, (a,u)=1.
At fixed G,U sum GUV geometrically over V; this costs O(X).
There are O(log L) G and the harmonic k sum costs O(log L).
Discard A<=exp(L^.90) and V/U<=exp(L^.90) at cost
 O(X L^1.90 (log L)^O(1)): in the former case only O(L^.90)
bins A occur, in the latter only O(L^.90+log L) bins U for
each G, since GUV is fixed up to a polylogarithm. In each case
the other index A or U contributes at most O(L) bins.

## Smooth decomposition and exceptions

Put y=exp(L^.74), R0=exp(L^.75). Write a=b p, v=w d with p,d the
FULL y-smooth parts (all prime factors <=y), b,w y-rough (all prime
factors >y); p,d need not be primes nor coprime. The terms p>R0 or
d>R0 have negligible cost even absolutely. Indeed there is then
a smooth divisor h of a or v with R0<h<=R0 y, by multiplying one
small prime at a time. Such a condition on a costs O(A/h) choices;
on v, in a reduced class modulo u (necessarily (k,u)=1), it costs
at most O(V/(Uh)) by CRT since V/U>exp(L^.90) and (h,u)=1
whenever h divides v. The saving follows by summing
 sum_{h smooth, h>R0} 1/h
 <= exp(-log(R0)/log y) prod_{l prime<=y} (1-l^(-1+1/log y))^(-1)
 << exp(-L^.01) (log y)^O(1)
using the elementary Mertens estimate for reciprocal primes.

## The determinant is invariant under reallocating the smooth factors

Fix dyadic p~P, d~S with p,d<=R0, and m=p d. Now b is in
[A/(2P),2A/P], w in I=[V/(2S),2V/S]. For fixed b,m,u,w
the congruence and the second numerator are
 w=k/(bm) mod u,   a'=(bmw-k)/u.
These are INDEPENDENT of how m is split. Retain (u,bmk)=1.
The congruence gives (u,v)=1, and (a',v)=1 iff (k,v)=1.
Also 0<a'<gv automatically in the retained first cell since
a<u and v>|k|. The tests (g,u v a a')=1 are just the separate
tests against u,w,d,b,p,a'. In particular (g,a')=1 is independent
of the allocation, as is (w,k)=1. The factor mu(v)eta(v)
equals mu(w)eta(w) mu(d)eta(d), since (w,d)=1. These observations
leave inside the allocation sum only (p,g)=1, (d,gk)=1 and the
coefficient mu(d)eta(d) as arithmetic restrictions/weights.

Remove the outside factor O((log L)^4 U/(A |k|)) after taking
the absolute value of this inner sum; discard all further outside
arithmetic tests except the reduced progression and roughness
of b,w. Let J be the number of eligible factorizations m=p d
in the bins with p,d<=R0 (counting even those failing gcd tests).
For real w in I, define
 F(u,w)=sum_{p d=m} c_p 1_size (u/U) (A/(bp))
       w_0(bp/(gu)) H_0(k p/(g u w m)) e(X b p/(g u)),
where c_p includes the bin, cutoff and arithmetic conditions above,
|c_p|<<log L. Size tests include A<=bp<2A, bp<u, wd~V,
the original z location, q<=Q<q', D<=X, determinant strip,
and the bound on a from (1). They each give a bounded number of
intervals with the other variable fixed. By the derivative bounds
after (3), the sup plus variation of |F(u,.)| on I is O(L^8 J):
bound differences by the sum of differences of the individual
terms. Likewise in u at fixed w each individual amplitude with the
carrier removed has sup plus variation O(L^8). This works with
sharp bin edges throughout.

## Upper sieve before u orthogonality

For fixed u,b,m, majorize the rough w indicator in its reduced
progression by even Bonferroni inclusion-exclusion over primes
<=y not dividing u, through the next even integer r>=100 log log y.
Each squarefree h appearing gives one progression mod uh, so its
weighted sum is (uh)^(-1) integral_I |F(u,w)| dw + O(L^8 J)
by discrepancy on intervals and bounded variation. There are at
most y^r such h. The main coefficient is at most
 C eta(u)/(u log y),
since the Euler product is bounded by this after dividing by u,
and the omitted tail before division is at most
 sum_{j>r} (sum_{l prime<=y} 1/l)^j/j! << (log y)^(-10).
Thus the total error per u is O(y^r L^8 J), absorbed by
 O((V/(S U)) exp(-.5 L^.90) J). The same sieve with modulus 1
counts at most O(A/(P log y)) rough b, since A/P is also very
large. Crucially the absolute value is taken AFTER summing over p.

In the integral, bound eta(u) by O(log L), then extend the
nonnegative u sum to the entire bin. For every real w in I,
 sum_{u~U} |F(u,w)|^2 << U J (log L)^2.                    (5)
Indeed diagonal terms are immediate. For p!=p' the phase is
 X b(p-p')/(gu), of scale F0=X b |p-p'|/(gU) between
 U^.98 and U^3.1: use X/(gU)>>V, X/(gU)<<V L^3,
 bP<<A<<U and V<=U^2 L^(2C). The twice-differenced second
derivative argument at the end of BlueMirrorG applies uniformly
on any subinterval. With H=floor(U^.8/F0^.2), H>>U^.18, the
fourth power of the normalized sum is
 << 1/H + sqrt(F0) H/U^2 + U/(sqrt(F0) H) << U^(-.09).
Partial summation costs O(L^16); J<=2R0=U^o(1), so the total
off-diagonal cost is negligible. This proves (5) without requiring
that the v progressions for different a be statistically independent.

## The log gain

Cauchy in u gives O(U sqrt(J) log L) for the first moment.
Including b and the integral in w, the bound for fixed g,k,U,V,A,
P,S,m, up to powers of log L, is
 U/(A |k|) * A/(P log y) * 1/(U log y) * (V/S) * U sqrt(J)
 = UV/(|k| (log y)^2) * sqrt(J)/(P S).
The preceding exponentially small sieve error also fits this
bound since J<=2R0. For each m, PS is comparable to m and each
P allows at most three bins S. Thus at most O(log R0) bin pairs
arise, and their J sum is at most tau(m), the divisor function.
Sum sqrt(J) by Cauchy over these bin pairs. Finally
 sum_{m smooth} sqrt(tau(m))/m
 = prod_{l prime<=y} (1+sqrt(2)/l+O(l^(-2))) << (log y)^sqrt(2).
The saving in the original absolute estimate is therefore
 (log R0)^.5 (log y)^(sqrt(2)-2)
 = L^(.375+.74*(sqrt(2)-2)) = L^(-.05848...).
This beats all the fixed powers of log L, including the harmonic
sum over determinants. Sum over g in its bin and then V,G,U,A,k
as at the beginning. This proves the claimed O(X L^1.95).
The retained carrier e(Xa/(gu)) is essential to (5).

