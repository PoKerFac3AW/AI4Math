# Localizing the entire Vaughan interval before taking its energy

The Mellin lower bound in VaughanCrossSign does not apply after physical
localization. The following fixed-center result saves the missing log for
the whole indicated part of the real Type II sum. It allows an endpoint
at sqrt(K log K) and does not assume RH. This is a paper argument.

## 1. Statement

Let L=log K, K^delta<=M<=K^(1-delta), H=K/M, with delta>0 fixed.
Let K^delta0<=U0<U1, U1/U0>=K^delta0, delta0>0 fixed.
Use the logarithmic average in VaughanSharpEnergy for U in [U0,U1],
and take r in an interval I contained in [R0,R1], R0>U1 and R0>V.
Suppose R1<=K^(1-delta0), and define
 J=1+log(R1/R0),    Y=U1 R1.
In the notation of that note, with a fixed compact smooth interior b,

 integral_{M<=|m|<=2M} |S_{T_I}(m)|^2 dm/M
      << K J + Y^2 1_{Y>sqrt K}.                                        (1)

In particular the whole J~log K interval gives O(K log K) all the
way through Y<=sqrt(K log K). The signed bilinear B(T_I,T_I') with
two independently chosen such cutoffs and intervals is at most the
geometric mean of the two bounds times the profile constant. The
full block with itself is NOT obtained by summing absolute values of
individual pairs of doubled intervals.

For example take H=K^.10, U0=K^.12, U1=K^.17, R0=K^.27,
R1=K^.33 sqrt(log K). This covers a whole family of cross-products
at once. This is not the Type I power saving of DirectVaughan section 6
below K^(.5-tau); (1) treats the ACTUAL absolute square and reaches
the endpoint. If Y is much larger, the Y^2 term need not be affordable.

## 2. Grouping rational aliases exactly

Write alpha=lambda*Lambda_I, supported on d<=Y. Then on the support
T_I=-alpha*1 since Lambda_I itself vanishes. With
C_v=sum_{v|d} alpha(d)/d, Poisson in the free variable gives exactly
 S_{T_I}(m)=-K sum_{v<=Y} C_v sum_{a in Z,(a,v)=1} b-hat(Ka/v-m).        (2)
Every k/d has a unique reduced expression a/v, including 0/1. It is
essential to sum the coefficients in C_v with their signs.

For a group of denominators v<=D restrict first to positive m in
[M,2M] and centers in [M/2,3M]. All other centers together have
negligible contribution to any fixed power by Schwartz decay, since M
is a fixed power of K and the number of centers per unit interval
is polynomial. Negative m works by reflection. Distinct reduced
fractions give separation >=K/D^2. The unweighted Gram matrix of
the translated b-hat functions on the full real line has operator
norm O_b(1+D^2/K): take absolute row sums using the rapidly decreasing
correlation kernel. For each v there are at most (5/2) Mv/K+1 candidate
integers a; if any exist Mv/K>=1/3, hence the count is O(Mv/K).
Consequently this group costs in normalized energy at most
 C K(1+D^2/K) sum_{v in group} v |C_v|^2 .                              (3)
The weight is v, NOT phi_E(v): a short numerator interval can fail
to sample reduced residues with their average density.

## 3. Controlling the v weight, including higher powers

For the Mobius cutoff, F_l in VaughanSharpEnergy (4) obeys
 |F_l| << 1/(phi_E(l)L).
Since sum_{l<=U1} l/phi_E(l)^2 << L, one has sum_l l |F_l|^2 << 1/L.
Indeed (l/phi_E(l))^2 is a product over p|l of 1+O(1/p); expand it
as a squarefree divisor sum with positive weights, then sum against
1/l using convergence of product_p(1+C/p^2).

For prime r the gcd with each d/r in the convolution is 1, since
r>=R0>U1. Write B0=sum_{p in I} (log p)/p << J. The coefficient
C_v from prime r is F_v B0 for v<=U1, and F_l log p/p for v=lp,
l<=U1, p in I. These latter representations are unique; all other
coefficients are zero. Hence
 sum_v v |C_v(prime)|^2
    = (B0^2 + sum_{p in I} log^2 p/p) sum_l l |F_l|^2
    << (J^2+JL)/L << J.                                                (4)
For the higher powers let c_d be their convolution with lambda.
The bound sum_{d:c_d nonzero} 1/d << (1+log U1)/sqrt(R0) follows
by the geometric argument of VaughanSharpEnergy section 4.
Using sum_{v|(d,e)}v <= tau((d,e))(d,e) and |c_d|<<K^epsilon,
 sum_v v |C_v(powers)|^2
   << K^epsilon sum_{d:c_d nonzero} sum_{e<=Y} 1/[d,e]
   << K^(2epsilon) (1+log U1)/sqrt(R0).
This saves a fixed power. Equations (3) and (4) prove the K J claim
for all denominators up to sqrt K.

## 4. The top tail

If v divides d=x r with x<=U1, r<=R1, then x>=v/R1.
The precise cutoff weight satisfies
 |lambda(x)|<=log(U1/x)/log(U1/U0)<=log(Y/v)/log(U1/U0).
Since sum_{r|d} Lambda(r)=log d and Lambda is nonnegative, for each
multiple d of v this gives |alpha(d)|<<log(Y/v), including powers.
Thus |C_v| << (1+log(Y/v))^2/v.
Split sqrt K<v<=Y by Y/2^(j+1)<v<=Y/2^j=D. By (3) the normalized
L2 norm on this group is << D(1+j)^2 since D>=sqrt K. Summing the
NORMS over these groups costs O(Y). Combine with the bound on the
lower denominators, proving (1).

## 5. Remaining obstruction

For Y=K^(.5+c) the denominator density in a unit interval in (2)
can be of order K^(2c), and the Gram row bound pays that full factor.
The Mellin argument gives a complementary upper bound K J L on
its own stated range, with a matching obstruction only for the global
Mellin energy. Neither argument bounds the complete r tail at K log K.
This proof covers the U-averaged Type II pieces, not the original
sharp triangle or a theorem formally checked by Lean.
