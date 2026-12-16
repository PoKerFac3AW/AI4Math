# Two large free variables: terminal bound for the full active height range

In the notation of SharpRoughBands section 5, suppose .19<=h,
H<=4A, sqrt(N/H)/L^C < A <= sqrt(N/H) and e<10^(-6).
Thus a=(1-h)/2+o(1), h<=1/3+o(1).
All terminal branches with two free exponents >=a-4e contribute
O(N^(1-delta)) together for absolute delta>0. No GRH is used.
This replaces only the terminal estimate: the packing need not
have succeeded at earlier stages. The argument below uses a
completion observation also suggested independently by the exact lane.

## 1. Third transform

Keep the original masks and the dyadic partitions of section 5.
The cofactor m has N^o(1) representations; let m~R. If the
two nonzero dual modes u,v survive, the support gives
 A N^(-4e) << S_i <= A L^6,
 H N^(-o(1)) <= R <= H N^(8e+o(1)).
The second bound uses N/L^O(1) << R S_1 S_2 << N. Put c=u v;
0<|c|<=N^(8e+o(1)). For p not dividing m(N+t), character
orthogonality gives
 (p-1)^(-1) sum_{chi nonprincipal} tau(chi)^2 conj(chi(c(N+t)/m))
 = sum_{z nonzero mod p} e_p(z+c(N+t) inv(z m)) - 1/(p-1).
Here e_p(x)=exp(2 pi i x/p) and inv is the modular inverse.
The constant after summing t costs O(H/A) per p,m. Extend the
Kloosterman sum also to p|N+t where it is -1; the correction
costs O(1+H/A) by Schwartz decay. After both mode sums and their
prefactor S_1 S_2/p^2 these errors cost at most
 N^o(1) A R << N^(2/3+8e+o(1)).
For p|m omit the pair throughout.

Now W(-t/H) is the integral of psi(x)e(tx/H). For integer d,
 sum_t W(-t/H)e_p(td) = H sum_{k=-d mod p} psi(H k/p).
With d=c inv(z m), the change z=-c inv(k m) gives exactly
 H sum_{|k|~A/H} psi(Hk/p) e_p(-N k-c inv(k m)).             (1)
In particular k is nonzero with |k|<p. This step uses the full
signed shift, not a supremum over N+t.

Set K=A/H. At fixed k,u,v it remains to save a power over AR in
 sum_{p~A,m~R,(p,km)=1} alpha_p beta_m e_p(-c inv(k m)).     (2)
The phase e_p(-Nk) is absorbed in alpha. All other weight
dependence on p, apart from log p and the prime support, can be
separated by Fourier expansion in p/A on a fixed larger interval
with a smooth redundant cutoff. Its first two derivatives cost
L^O(1) uniformly: the dual arguments u S_1/p,v S_2/p are O(L^6),
the normalized spatial variables have compact support, and Hk/p
is bounded. Thus after summing the representations of m the
product of the two sup norms costs at most
 N^o(1) (1+|frequency|)^(-2).
Take both norms <=1 in (2). Even accounting for the prefactor,
both mode ranges and the factor H, the trivial total is at most
 N^o(1) H K A R <= N^(1+8e+o(1)).
All extra dyadic subdivisions are absorbed in N^o(1).

## 2. Completion for .19<=h<=.313

Cauchy in p, extending the outside square to all integers x~A,
gives A times the sum over m_1,m_2 of the absolute correlations.
Write g=gcd(m_1,m_2), m_i=g r_i. By additive reciprocity,
the correlation is a sum over (x,Q)=1 of
 e_Q(b inv(x)) e(-b/(Q x)),
 Q=|k| g r_1 r_2, b=sign(k)c(r_2-r_1).
The real correction has bounded variation since |b|/Q<<|c|/(|k|R).
For m_1=m_2 use A. Otherwise completion on every subinterval
and the classical Weil bound give
 N^o(1) [sqrt(Q)+ A gcd(b,Q)/Q].
Indeed the zero Fourier coefficient is a Ramanujan sum, and
sum_{1<=j<=Q} gcd(j,Q)^(1/2)/j <= tau(Q)(1+log Q).
Since (r_2-r_1,r_1 r_2)=1, gcd(b,Q)<=|c k|g.
For the zero coefficient one also needs the average
 sum_{m_1,m_2~R} g^2/R^2 << R,
by summing over divisors g<=2R. Hence the squared relative
cost of (2) is at most
 N^o(1) [(1+|c|)/R + sqrt(K) R/A].
Here sqrt(K)R/A<=N^(-.0155+8e+o(1)), a fixed power saving.

## 3. Sparse trilinear estimate for h>=.313

Use Bettin--Chandee, Theorem 1, (1.2),
https://arxiv.org/pdf/1502.00769 , with first variable |k|m~X,
X=|k|R, modulus p~A, third variable 1, parameter -sign(k)c.
The first coefficient has l2 norm O(sqrt R), the second O(sqrt A).
We have A N^(-o(1)) <= X <= A N^(8e+o(1)). Dividing by AR gives
 N^o(1) sqrt(|k|) [(AX)^(-3/20)(A+X)^(1/4)
                  +(AX)^(-1/8)(A+X)^(1/8)].
The phase prefactor is bounded because |c|<<AX. The first
exponent is at most (a-h)/2-a/20+2e+o(1) <= -.001925+2e+o(1);
the second is smaller. Thus both sections cover the earlier
8e loss, proving the terminal claim. This is a paper estimate;
it gives no assertion that every multi-factor branch packs.

