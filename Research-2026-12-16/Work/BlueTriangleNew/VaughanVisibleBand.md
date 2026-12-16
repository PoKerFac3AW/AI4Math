# Fixed-center signed mixed term beyond the empty-alias cutoff

Ordinary RH, paper result. Use the normalized physical shell E and
the signed B of VaughanWholeFirst. Let L=log K, H=K/M, and use
K^delta<=M<=K^(1-delta), U0>=K^delta0, U1/U0>=K^delta0.
Keep the SAME linearly averaged Mobius cutoff lambda as there.
Assume, for fixed xi>0,
  U1<=H K^(-xi),    H<=Y=U1 V=H exp(J)<=sqrt K,    J>=0.
For c=lambda*Lambda_{<=V}*1 and I=lambda*log-c-1,
  E(c)+E(I) << K (1+J)^2 / L.                                         (1)
For f=Lambda-1, T=(mu-lambda)*(Lambda-Lambda_{<=V})*1 this implies
  |B(f,I)| << K sqrt(L) (1+J),
  |B(f,f)-B(T,T)| << K [sqrt(L) (1+J)+(1+J)^2/L].                       (2)
In particular J<=sqrt L removes the FULL signed mixed correction
at the K L budget, even for 1/3<=log_K H<1/2 whenever Y<=sqrt K.
This crosses the Y=H empty-alias threshold for one fixed averaging
profile. It does not save a fixed power or reach Y>=H K^c, c fixed
positive, at that budget. The remaining square has not been estimated.

## 1. Use only the visible reduced denominators

By Poisson the lambda*log and constant transforms are negligible since
U1/H<=K^(-xi); split log(n/d) into log(n/K)+log(K/d) as before.
Equation (3) of VaughanPhysicalEnergy and Y<=sqrt K give, up to rapid
errors,
  E(c) << K sum_{H/3<=b<=Y} b |C_b|^2,
  C_b=sum_{b|d} (lambda*Lambda_{<=V})(d)/d.
Indeed centers in [M/2,3M] require b>=H/3, and the other centers
are negligible by Schwartz decay. The restriction b>=H/3 is crucial.

Write d=x r with x<=U1 and r a prime power. In this range
 r>=H/(3U1)>=K^xi/3. For r=p prime, necessarily p|b: if not,
b|x, impossible. Thus the prime contribution is exactly
  C_b(prime)=sum_{p|b,p<=V} (log p)/p F_{b/p},
where F_l=sum_{l|x} lambda(x)/x. No coprimality of p and b/p or of
p and x is required. Nonzero summands have p>=H/(3U1); there are
O_xi(1) by b<=sqrt K. By Cauchy and VaughanSharpEnergy (4),
  sum_{b>=H/3} b |C_b(prime)|^2
   << sum_{H/(3V)<=l<=U1} l |F_l|^2 sum_{H/(3l)<=p<=V} log^2(p)/p
   << (1+J)/L sum_{H/(3V)<=l<=U1} l/phi(l)^2 << (1+J)^2/L.
Here Chebyshev bounds the prime sum on each doubled block by O(L);
both ranges use O(1+J) such blocks. For any doubled block [Z,2Z],
sum l/phi(l)^2=O(1) there: expand (l/phi(l))^2 as a squarefree
divisor sum with positive prime factors O(1/p) and count multiples.

For r=p^a,a>=2 the lower bound r>=K^xi/3 does not imply p>U1.
Keep all such powers, setting R=K^xi/3. Their total reciprocal weight
without logarithms is O(1/sqrt R): for bases <=sqrt R start the
geometric sum at the first admissible exponent; for larger bases
start at exponent two. Hence the support of their convolution
coefficients beta_d satisfies sum_{d in supp beta} 1/d << L/sqrt R.
Their contribution to the b-weighted sum is bounded by
 K^epsilon sum_{d in supp beta} sum_{e<=Y} 1/lcm(d,e)
 << K^(2 epsilon) L/sqrt R
using sum_{b|gcd(d,e)} b <= tau(gcd(d,e)) gcd(d,e), divisor bounds
on beta and the usual divisor expansion for gcd. This is power saving.
This proves (1).

## 2. Signed assembly

On the support f=I+T exactly. Ordinary RH gives E(f)<<K L^2 by
the transfer in VaughanExtremeTail section 3 with c_1=1. Apply
Cauchy to B(f,I) and use
 B(f,f)-B(T,T)=2 B(f,I)-B(I,I)
for identical input profiles, or the corresponding two mixed products
for separate profiles. This proves (2) with no appeal to cancellation
between different reduced aliases. No Lean verification is claimed.
