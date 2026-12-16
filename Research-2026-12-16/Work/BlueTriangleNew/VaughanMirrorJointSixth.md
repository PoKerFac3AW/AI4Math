# Recovering the missing log by a joint sixth moment before coprimality

Paper theorem under ordinary RH. This is not the independent
G-cost inequality ruled out in VaughanMirrorCoprimePrice. The
small factor is kept with ζ, and both other factors are put in
true sixth moments before the common-divisor sum. The original
physical center, b_q and full determinant window are retained.

## 1. An explicit enlarged coprime family

Use BlueMirrorAssembly on X^.91<=T<=X, with L=log T, also
comparable to log X. On each side independently take
                    q=x u v
squarefree, with a multiplier
            F(log_T x) α(u) β(v).                                (1)
Here F is fixed compactly supported Gevrey of order 1+b/4
with b from VaughanMirrorMovingMoment, supported below .01.
It can equal one for the entire range 0<=log_T x<=.009.
The two registers u,v are in [T^.28,T^.31], have all prime
factors >=T^.05, and have bounded coefficients with
       sum_u |α(u)|²/u << 1/L,   sum_v |β(v)|²/v << 1/L.          (2)
One can take disjoint prime alphabets for the two registers.
Otherwise (1) denotes a sum over ordered representations with
(u,v)=1; color each eligible prime red or blue independently,
requiring all u red and all v blue and multiplying α,β by
2^omega(u),2^omega(v). Taking expectation restores exactly
the disjoint representations at bounded cost, since the
numbers of prime factors are bounded. This step applies
separately to each side. All constants allow fixed uniform
bounds on F and the register coefficients.

The two-sided signed integral over g=(q,q')=1 with masks (1)
is O(X L) per shell. Both denominators exceed T^.56>sqrt(X L)
and their product exceeds X, so no shallow or equal term is
included. This result is for the whole k window at once, not a
determinant partition.

Examples at the balanced point:
 * A register can be a prime in [T^(2/7),2 T^(2/7)].
 * It can instead be a product p1 p2 in this SAME doubled
   interval with p1 in any fixed log-exponent interval around
   1/7, for example [.14,.142]. The other prime then lies in
   a doubled interval DEPENDING on p1. The bound (2) follows
   by summing 1/p2 at cost O(1/L) and 1/p1 at cost O(1).
 * Hence 22, 211 and 1111 can be used in either combination,
   including TWO independently varying short prime exponents
   in 1111. Joint arbitrary bounded coefficients within each
   pair are allowed. All small x are included simultaneously,
   with smooth upper cutoff, no roughness or divisor restriction.

Important tradeoff: here the doubled carrier is u=p1 p2, NOT
x p1 p2. For x up to T^.01 the resulting q can therefore range
a fixed small exponent past 4/7. The conclusion applies equally
with a smaller fixed positive cofactor exponent, but cannot be
silently projected onto a sharp x-dependent dyadic register.
This does not solve all equal-scale denominators.

## 2. Sixth moment of a smooth small-factor sieve with d forced

Use normalized dt/T on the band T/(log X)^4<=|t|<=100T,
s=1/2+it. Write
        C_n(s)=μ(n)/φ(n) prod_{p|n} (p^(1-s)-1),
        B_d(s)=sum_{x:d|x} F(log_T x) C_x(s).
We claim
      sum_{d<=T^.01} ||ζ(s) B_d(s)||_6² << L³.                   (3)
For d nonsquarefree it vanishes. Invert F using
     F(log_T x)=(1/(2πi)) int F*(w) x^(-w/L) dw,
     F*(w)=int_R F(r) exp(w r) dr
on Re w=L. The series converges absolutely there. Put z=w/L.
In the forced squarefree Euler product let
             U_p=(p^(-s)-1/p) p^(-z)/(1-1/p).
The unrestricted local factor is 1-U_p; the forced one is -U_p.
On Re z>0 the unforced product outside finitely many primes
factors as
           ζ(1+z)/ζ(s+z) times bounded corrections.
Indeed (1-U_p)(1-p^(-1-z))/(1-p^(-s-z))=1+O(p^(-3/2))
uniformly there. At primes p>=17, |U_p|<=1/2 and forcing
costs at most p^(-1/2)(1+C/sqrt(p)) relative to that factor.
At p<17 use the forced or unforced factor DIRECTLY, and divide
only by (1-p^(-s-z))/(1-p^(-1-z)), which stays away from zero.
Thus for Re z>0 the product has an analytic continuation by RH
and has absolute value bounded by
     C w_d |ζ(1+z)/ζ(s+z)|,
     w_d=prod_{p|d,p>=17} p^(-1/2)(1+C/sqrt(p)).
In particular sum_{d<=T^.01,squarefree} w_d²<<L by the Euler
product, since the local factors are 1+1/p+O(p^(-3/2)).
This is why the forced corrections cost one, not two, logs.

Deform to w=(1+|v0|)^a+i v0, |v0|<=L^(1+b/2), a=1-b,
with horizontal joins to Re w=L and unchanged outer tails.
For detail, repeated integration by parts in the compact
support gives
   |F*(w)|<= C exp(C Re w-c |w|^(1/(1+b/4)))  (Re w>=0),
by using the whole complex w in the denominator of each
integration by parts. This decays faster than exp(-C1 L log L)
at the joins for any fixed C1. On those joins 1/ζ(s+z)
is at most exp(O(L log L)): integrate the standard partial
fraction logarithmic derivative from Re=2, the O(L) nearby
zeros each costing O(log L) since the distance is >=1/L;
the remaining derivative is O(L). The height there is
comparable to |t|. On Re w=L the Euler series is bounded
absolutely, including the distant tails. Thus all joining
and tail errors after multiplication by ζ(s) are negligible
even after the d sum. On the new arc |dw/dv0|<=2 and
|ζ(1+z)|<=ζ(1+Re z)<<L. VaughanMirrorMovingMoment (1)
now gives, by Minkowski,
   ||ζ(s) B_d(s)||_6 << w_d L int_R
                exp(C(1+|v0|)^a - c |v0|^(1/(1+b/4))) dv0
                +O(T^(-10)) << w_d L,
because 1/(1+b/4)>a. This proves (3).

## 3. Sixth moment of a register, including forced divisors

For a register put P_f(s)=sum_{u:f|u} α(u) C_u(s). Then
                  sum_f ||P_f||_6² << 1/L.                      (4)
More generally, this holds if each u is additionally twisted
by an arbitrary complex scalar of bounded modulus. For the
proof write P_f=sum_n a_n n^(-s). By expanding the prime
factors and using bounded omega(u),
        |a_n| << sum_{u:f|u,n|u} |α(u)|/(u/n).
The sum of 1/(u/n) here is bounded uniformly: u/n is made
of boundedly many primes between T^.05 and T^.31 and their
reciprocal sum is bounded by Mertens. Hence Cauchy and divisor
counting give
    sum_f sum_n |a_n|²/n
             << sum_u tau(u)^2 |α(u)|²/u << 1/L.
To pass to sixth moments apply the ordinary mean square to
P_f^3, of length <=T^.93. Every product n1 n2 n3 has only
boundedly many ordered representations among these indices,
by the bound on the number of prime factors with multiplicity.
So ||P_f||_6² << sum_n |a_n|²/n. This proves (4), including
the coefficients from omitted prime factors and n=1.

## 4. Exact b_q and the original integral

Proceed as in VaughanMirrorCoprime211 sections 2 and 4. For
each D|q split D=d f g0 over x,u,v by their disjoint prime
alphabets; small x factors are below T^.05. In the Mellin
coefficient A_D(s) there, the residue b_q=μ(q)/φ(q) gives
exactly B_d P_f P'_g0. Hölder WITHIN each component, then
summation over D, gives
   sum_D || ζ(s) B_d(s) P_f(s) P'_g0(s) ||_2²
          <= (sum_d ||ζ B_d||_6²)(sum_f ||P_f||_6²)
                              (sum_g0 ||P'_g0||_6²)
          << L³ L^(-1) L^(-1) = L.                              (5)
The alphabet separation is made before forming components;
a missing component contributes zero.

For the remaining coefficient integral on z'=-1/4+i u0
of VaughanMirrorRough section 3 extract the common scalar
              (T^.63/(3X))^(1/4) << T^(-.0925)
in modulus. Its remaining real factors on x,u,v are respectively
 (x/T^.01)^(1/4), (u/T^.31)^(1/4), (v/T^.31)^(1/4);
all twists have modulus one. The correction from changing
1/(1-1/p) to 1/(1-p^(-1-z')) at the long registers is
uniformly bounded, so (4) persists even for unbounded u0.
For x use the crude bound
        sum_{x<=T^.01} x^(-1/2+o(1)) << T^(.005+o(1))
for EVERY forced d; the small Euler corrections cost only
x^o(1). By RH, |ζ(s)|<<T^o(1). Thus the analogue of the
first factor in (5) is at most T^(.02+o(1)) before restoring
the scalar, and the scalar squared beats it by a fixed power.
Minkowski passes through the remaining integrable vertical
factor 1/(z'^2 ζ(1+z')) as in VaughanMirrorRough. This avoids
using a moving-ratio bound for large u0 on that line.

Now (5) proves (4) of VaughanMirrorCoprime211 in its own
notation. The same physical argument applies: at most T^.63
divisor components are present, so interpolation errors in
the squared norm fit the X L budget. All q exceed one, so
the Mellin pole is absent. The exact identity
1_{(q,q')=1}=sum_{D|q,D|q'} μ(D) and Cauchy in D,m finish
the claimed signed integral, with the same X on both sides.

## 5. Where the recovered logarithm entered

For the three-prime example compare a single moving doubled
p2 band with p1 over a fixed exponent band. The short product
register has harmonic mass 1/L rather than 1/L². The separate
G argument treating x u as a single short register and using
a bounded smooth majorant on the remaining prime pays
   L (sum_x tau(x)/φ(x)) / L  of order L²
on full squarefree x with smooth cutoff one up to T^.009.
Equation (5) gives L instead. The new input was to use the
actual small sieve together with ζ in (3) and the actual
second register's sixth moment in (4), rather than an
order-one pointwise majorant for it. This comparison concerns
upper-bound costs, not a lower bound for the true integral.
