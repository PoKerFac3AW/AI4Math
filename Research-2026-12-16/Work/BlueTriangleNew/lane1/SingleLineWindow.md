# Single-window version of the compensated line test

This note sharpens LineOneTriangle.md under ordinary RH: only one filter
and one prime scale need be tested at a given N, not a family of dilates.
It is an implication and pointwise obstruction, not the missing inequality.

Let L=log N, K=ceil(exp(12)N). Take a fixed smooth step h with
0<=h<=1, h(x)=0 for x<=0 and h(x)=1 for x>=1. Put
  W_N(w)=exp(w/4) h(11-w) h(w+11+2 log L).
Thus W_N(w)=exp(w/4) throughout [-10-2 log L,10].
With this W_N replace x by N in the definition of R_x(t) of
LineOneTriangle, writing the resulting prime-minus-integral as R(t).
Define the line-only quantity
  Z(t)=2 integral_R D/(2 pi) G_hat(Dv) log|zeta(1+i(t-v))| dv
          - integral_0^infty y^(-1/2-it) W_N(log(y/N)) dy,
  D=log K,   G(u)=D u exp(Du/2) W_N(Du-log N).
Then for every real t,
  Z(t)=R(t)+O(1),            |Z(t)|+|R(t)| << log(2+|t|).            (a)
All primes in R(t) satisfy sqrt(K)<p<=K. For the actual triangle,
  |A(N)|/N << L^2 + integral_1^(2N/L^2) |Z(t)|^2 dt/t,              (b)
and the same holds with R in place of Z.

To check this, every fixed-order derivative of W_N has uniformly
bounded L^1 norm by the exponential decay to the left and the right
support constraint. Hence W_N_hat(v)<<_a (1+|v|)^(-a) with uniform
constants. The prime powers in G's transform cost O(1): split log(y/N)
into unit intervals and apply the prime powers estimate of LineOneTriangle
§1 on each, summing the geometrically decreasing weights on the left.
The trivial correction is O(1) as well by y>=N exp(-11)/L^2.
Thus (3) there holds with Z(t) or R(t) and W_N, proving (a).

Write J_{T,N}(w)=sum_{T<=gamma<2T} exp(i gamma(log N+w)).
The Plancherel and endpoint-leakage proof of (4) there gives
  integral_R |W_N(w) J_{T,N}(w)|^2 dw
    << T Q(T),     Q(T)=1+(1/T) integral_T^(2T) |Z(t)|^2 dt.
Indeed the only filter dependence in that calculation is through
uniform decay of its transform. For 0<=j<=2 log_2 L,
J_{U,N/2^j}(w)=J_{U,N}(w-j log 2) exactly. On |w|<=9,
W_N(w-j log 2)>=exp(-9/4) 2^(-j/4). Thus the squared local input
for this second gamma multiplier is at most C 2^(j/2) U Q(U).
Keep the error in the localization of GammaResonances (A) estimated
with unit zero counts, as before. With U=T/2^j the resulting bound is
  |B(T,U;N)| << 2^(-j/4) sqrt(Q(T) Q(U)) + O(T^(-3)).
Cauchy in T and the geometric sum over j give (b) by MellinPairs (R),
since sum_{T dyadic<=N/L^2} Q(T) << L + integral_1^(2N/L^2) |Z(t)|^2 dt/t.
No other scale of the prime test was used.

In particular any actual peak |A(N)|>=B N L^2 with B sufficiently
large forces |Z(t)|>>sqrt(B L) at some height with log(2+t)>>sqrt(B L).
More quantitatively for the same N,
  integral_{1<=t<=2N/L^2, |Z(t)|>=c sqrt(B L)} dt/t >> B
for a sufficiently small absolute c: the complementary part contributes
at most c^2 B L^3/L=c^2 B L^2, and |Z(t)|^2<<L^2 pointwise.
This simultaneous logarithmic measure lower bound is a necessary
consequence of a peak, not a proof that such a set is empty.
