# Adjoining a genuine small-prime cofactor to deep mirror packets

Paper estimate under ordinary RH. This uses the same telescope, Fourier
normalizations, and unaltered N of VaughanMirrorRough. It is not a new
estimate for an unrestricted HB free slot. Its point is an actual
small-prime-bearing subfamily with a sharp harmonic budget, and a
partition that stays compatible with the 4/7 result.

Use squarefree q=x p_1 ... p_k, k fixed positive, x<=X^.02,
all p_i>=X^.05, hence the representation is unique up to order.
There is NO lower bound on primes of x. Use the weight
        ω(x) W(log_X x, log_X p_1,...,log_X p_k)
with W fixed smooth, symmetric in its last k arguments and supported
where the total exponent lies in [.5+δ,1-δ], all last k coordinates
>=.05. Let |ω|<=1, Hω=sum_{x<=X^.02} |ω(x)|^2/φ(x).
On every physical shell T~Xα with T>=X^.55 the simultaneous positive
energy for the exact b_q packet is
                        O(X L (1+Hω)).                            (1)
All constants are allowed to depend on δ,k,W. With the global
independent averages b*_q of SharpMirrorSmoothGlobal the identical
argument works for T>=X^τ with 0<τ<.55 fixed if the upper limit
X^.02 for x is replaced by min(X^.02,T^.1). In that variant the
cut on x is part of ω, not differentiated in the proof.

In particular Hω=O(1) for any one doubled x interval, uniformly in
its location. Indeed x/φ(x) has bounded mean by squarefree divisor
expansion. This includes arbitrary small prime factors inside a
growing cofactor, not just integers with all prime factors at fixed
power scale. More generally no decomposition into intervals is
needed for (1). The lcm subtraction below is stated for interval
weights, not general arbitrary signs. This distinction matters.

## 1. A stable version of the twisted-zeta input

Write l=log X and use a short Dirichlet polynomial
                     B(s)=sum_{n<=Z} b(n) n^(-s),
where Z<=T^.2, |b(n)|<=X^o(1). This b is a generic polynomial
coefficient, not the denominator weight b_q. Give it coordinates
       F_v(B)=sum_{d:v|d} b(d)/d,
       ||B||_G^2=sum_v φ(v) |F_v(B)|^2.
On the band T/L^4<=|t|<=100T, s=1/2+it, one has
       integral |ζ(s) B(s)|^2 dt
             << T L ||B||_G^2 + T^.8.                             (2)
To check this apply Bettin, Chandee and Radziwill, Theorem 1,
https://arxiv.org/pdf/1411.7764 pp.2-3, on positive doubled
intervals with a smooth nonnegative majorant (conjugate coefficients
for the other sign). On a doubled interval of scale T1 the main
term is bounded by T1 times the absolute quadratic forms with
kernel 1/[d,e] and multiplier
            log(T1)+O(1)+2 log gcd(d,e)-log d-log e.
Here O(1) is a scalar independent of d,e after integration. The
error T1^(3/20+o(1)) Z^(33/20)+T1^(1/3+o(1)) summed over bands
is <T^.8. The leading form is exactly ||B||_G^2 by expanding gcd.
For the log gcd term the corresponding divisor coefficient is
 φ(v) [log v + sum_{p|v} log p/(p-1)],
by differentiating the Jordan totient at 1, so its size is
<=2φ(v) log v.

For the log d term use Cauchy in the G norm after multiplying
b(d) by log d/l. Its new coordinates are
      sum_{p^a<=Z} (log p/l) F_[v,p^a](B).
The part p^a|v is diagonal with bounded multiplier. Otherwise
j=a-ord_p(v)>=1 and [v,p^a]=v p^j. Cauchy with weights
(log p/l)/p^j costs a bounded factor since
sum_{p<=Z} log p/(p-1)<<log(2Z). The remaining weighted square
summed over v has terms
             φ(v) (log p/l) p^j |F_{v p^j}|^2.
Use p^j φ(v)<=2 φ(v p^j). At fixed n=v p^j, each p^j|n is
charged at most once, since j and v determine a. The total weight
is <=2 log n/l. This proves the bounded-operator assertion and
hence (2) after summing T1 geometrically. All polynomial lengths
are much shorter than the theorem's limiting exponent.

A second bounded operation is multiplication by a short polynomial
P(s)=sum c(p^a) p^(-a s), with |c(p^a)|<=C log p/l.
The coordinates become
      sum_{p^a} c(p^a) p^(-a) F_{v/gcd(v,p^a)}(B).
For p not dividing v the total scalar cost is O(C) by Chebyshev.
Otherwise Cauchy with weights log p/l on the indices a<=ord_p(v)
and (log p/l) p^(-(a-ord_p(v))) above that threshold again costs
O(1). With j=min(a,ord_p(v))>0 the residual contribution is
    << C^2 φ(v) (log p/l) p^(-a-j) |F_{v/p^j}|^2.
Set w=v/p^j and use φ(v)<=p^j φ(w). For fixed w,p^a there are
at most a possible j. Now sum a(log p/l)p^(-a) over prime powers
of the polynomial; this is bounded as before. Thus
                       ||B P||_G << C ||B||_G.                   (3)
Here all polynomial lengths, including products, are bounded by a
fixed power of X. The proof does not need positivity of b.

## 2. Long primes with that same short cofactor

For k fixed, take Z<=T^.1 initially. In section 2 of
VaughanMirrorRough use the narrow second test with prime-power
length <=T^(1/(20k)). Its output is |P_long(t+v)|<<1+|P(s)|
where P is as in (3), uniformly for |v|<=T/(4L^4). Thus
 integral |ζ(s) B(s)|^2 |P_long(t+v)|^(2k) dt
               << T L ||B||_G^2 + T^.8,                          (4)
by (2) applied to B and B P^k and (3) iterated k times, the
total length being <=T^.15 and the coefficients still subpower.
Hölder gives the same estimate for squared products of up to k
possibly different long packets, with the common positive
measure |ζ B|^2 dt. This step is why applying only an ordinary
mean-value bound with absolute divisor weights would lose logs.

## 3. Connection to the actual angular packets

Use the Mellin transfer and the residue plus vertical integral
of VaughanMirrorRough sections 1 and 3. The normalization A(1)=0
holds since all q>1. The real multiplier (3X/q)^(-1/4) of the
shifted line can still be incorporated in the smooth profile;
its derivatives of each fixed order stay bounded due to δ.
Fourier-expand all coordinates, including log_X x, retaining
the short x cutoff separately. For a fixed mode and z=-1/4+iu
(or z=0 at the residue), the small part is exactly
 B(s)=sum_x d_x prod_{p|x}(p^(1-s)-1),
 d_x=ω(x) x^(i b/l-iu) μ(x)/x prod_{p|x}(1-p^(-1-z))^(-1)
with the residue using u=0. Consequently F_v(B)=d_v by ordinary
divisor inversion. At z=0 we have |d_x|<=|ω(x)|/φ(x). On the
shifted line the product in d_x need NOT be bounded uniformly
when x has many small primes; it is however X^o(1) by
prod_{p|x}(1-p^(-3/4))^(-1)<=C_ε x^ε. Retain half of the saving
X^(-δ/4) in the smooth profile outside the Fourier integration
to absorb this loss. More precisely factor out X^(-δ/8) before
expanding the shifted profile; its remaining derivatives are
still bounded. Thus ||B||_G^2 after this scalar is <=O(Hω)
and the ordinary Dirichlet coefficients are X^o(1), by the
divisor bound and sum_{v<=X^.02,d|v} d/v << L.

Since x is smaller than EVERY p_i there is no missing
coprimality correction. The large-prime factors, repeated prime
terms and Fourier separation are precisely as in VaughanMirrorRough.
Apply (4) inside that separation. The large vertical frequencies
are estimated BEFORE separating variables, as in that proof.
For the averaged version use the extra rapid vertical decay of
its section 5. This proves (1) including the α cutoff tails.

## 4. A disjoint choice beside the 4/7 and 3/5 pieces

Example with all inequalities separated: take X^.91<=T<=X,
δ=.01 and x in one doubled interval [D,2D), 1<=D<=T^.009.
Use smooth 22 or 211 packets in log_T coordinates supported
within .002 of (2/7,2/7) or (2/7,1/7,1/7), respectively, and
keep a smooth factor supported on
                 .572<log_T q<.585.
All these masks may be 1 on strictly smaller compact interiors.
The profiles have uniform bounds in log_X coordinates. Both packets
are disjoint from q<=T^(4/7-η), from each other, and from the
distinguished-prime piece q=y p of VaughanMirrorFactored: if
p>T^.2 is one of the designated primes, q/p exceeds T^.28,
so y<=T^.2 is impossible. No smaller prime can play its role.
For an explicit 22 instance take log_T p_i close to 2/7,
D~T^.006. Allowing x to vary throughout that doubled interval
does not require roughness, primality or a bounded divisor count.
The exact remainder multiplier is 1 minus the sum of those
disjoint masks and the earlier indicator union. Products between
the removed sides are controlled by Cauchy; products of a removed
side with the remainder are NOT asserted to be controlled here.
This partitions real denominators, not artificial HB labels.

For precision on the shallow lcm subtraction, every shallow
off-diagonal involving a new packet has g>>X^.01/L^.05 and
u,v>>X^.01/L^3 on the overlap. The other side may be either
new packet or either earlier set. As in VaughanMirrorRough
section 4 the Fourier modes for the large primes distribute over
the coprime factors g,u (or g,v) independently. For the small
cofactor select the full part of q supported on primes <X^.05.
It is exactly x on the support, and factors into x_g x_u when
q=g u and (g,u)=1. Thus the only additional joint restriction
is D<=x_g x_u<2D. In the g sum for fixed u this is an interval
on x_g; with two new packets the two intervals merely intersect.
Together with the ordinary g size cuts, the required maximum
is therefore over rectangles in (g,x_g). For the older factored
set the distinguished prime can only lie in u or v, not in g:
the other numerator-free factor of that denominator is >=X^.01/L^3
but this alone is not enough. In this particular example a sharper
bound follows because EVERY selected denominator is <=X^.6;
therefore u,v>>X^.4/L^3. A distinguished prime in g would force
the complementary u or v to be <=T^.2. The interval tests are
then as in VaughanMirrorFactored.

The dyadic interval tree in (E) of BlueMirrorG works identically
with two coordinates. Each integer g belongs to one node per pair
of levels, every rectangle decomposes into O(L^2) nodes, and the
numbers of near and far pairs summed over the nodes of one pair
of levels are at most their unrestricted counts. No monotonicity
of x_g as a function of g is needed. The remaining proof of
VaughanMirrorRough section 4 now gives the required fixed power
saving for these shallow terms. The equal-q diagonal is unchanged.

The limitation is quantitative: summing (1) naively over all
doubled bins of x up to T^.009 is not a solution. Even applying
(1) once with ω=1 throughout gives Hω of order log T, not a
constant. The new estimate genuinely covers an arbitrary one
of those bins (or bounded harmonic mass), not their full union.
